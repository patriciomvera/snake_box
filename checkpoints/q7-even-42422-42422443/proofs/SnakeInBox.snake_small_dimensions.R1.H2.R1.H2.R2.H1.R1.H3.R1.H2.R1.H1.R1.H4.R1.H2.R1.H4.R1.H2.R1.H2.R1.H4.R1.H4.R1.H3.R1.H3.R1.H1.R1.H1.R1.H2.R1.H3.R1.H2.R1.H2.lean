import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s22976 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9059942428) (lf 155653) (lf 155653)) (node (lf 3154485291) (lf 112162266251316) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114947084) (lf 16845865020) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1085498367919587504)) (node (node (lf 80999653353768227677749252) (lf 15033171973) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7010555477762724118670) (lf 139652607492186) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1777863) (lf 114358605185036) (lf 1777863) (lf 1777863)) (lf 136905641238713)) (node (node (lf 83573018345606) (lf 1144013269854748700) (lf 83573018345606) (lf 83573018345606)) (node (lf 136901614280857) (lf 1022399588180606988) (lf 136901614280857) (lf 136901614280857)) (node (lf 15101206689) (lf 7305631311597431685142) (lf 15101206689) (lf 15101206689)) (lf 3490077)) (node (node (lf 10625756950164884619280) (lf 12482723870) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13624713411) (lf 1022413883174158368) (lf 13624713411) (lf 13624713411)) (node (lf 1941707) (lf 108862389141536) (lf 1941707) (lf 1941707)) (lf 3244369))) (node (node (node (lf 1597603) (lf 94567060045854) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 14630469686) (lf 1417261) (lf 1417261)) (node (lf 44535523106831) (lf 124808529150032) (lf 44535523106831) (lf 44535523106831)) (lf 2023669)) (node (node (lf 81605370651179753903570950) (lf 1144026464598868044) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 797232803100295312) (lf 138554572243056) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 2040025) (lf 6789095451536813932558) (lf 2040025) (lf 2040025)) (lf 2056379)) (node (node (lf 14563942553) (lf 15033171996) (lf 14563942553) (lf 14563942553)) (node (lf 103916399583387) (lf 1022399588314824718) (lf 103916399583387) (lf 103916399583387)) (node (lf 9003074085041039229092) (lf 7969849206241004863510) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3309863)) (node (node (lf 55528894341157) (lf 1135019264605519902) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736542807803314182) (lf 1022425978070679588) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7584194605) (lf 855775194840023078) (lf 7584194605) (lf 7584194605)) (lf 3408225))) (node (node (node (lf 335889) (lf 138547525812254) (lf 335889) (lf 335889)) (node (lf 97318390243469) (lf 125356808634426) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843434573) (lf 639588119074684940) (lf 62127843434573) (lf 62127843434573)) (lf 16980582645)) (node (node (lf 3288604689) (lf 1117018060974129252) (lf 3288604689) (lf 3288604689)) (node (lf 837768498751226002) (lf 9371954907919625748556) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 137453651968154) (lf 91268994875406) (lf 137453651968154) (lf 137453651968154)) (lf 1720444884832075838)) (node (node (lf 51129505521691) (lf 981897974504865820) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723570810925) (lf 1022401787874983958) (lf 68723570810925) (lf 68723570810925)) (node (lf 57731273498697) (lf 720660608948895770) (lf 57731273498697) (lf 57731273498697)) (lf 3424567)) (node (node (lf 88859811084653856798556166) (lf 8264979109117012951084) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512069) (lf 1044959919260631078) (lf 13490512069) (lf 13490512069)) (node (lf 15906480301) (lf 103366441533496) (lf 15906480301) (lf 15906480301)) (lf 3506539))) (node (node (node (lf 1812045835) (lf 927840488345157684) (lf 1812045835) (lf 1812045835)) (node (lf 26941189316623) (lf 113263388508236) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709085556881) (lf 7674566187574735667212) (lf 123709085556881) (lf 123709085556881)) (lf 7986798647)) (node (node (lf 1237139) (lf 139646432690204) (lf 1237139) (lf 1237139)) (node (lf 34638441930791) (lf 8855464099248444571744) (lf 34638441930791) (lf 34638441930791)) (node (lf 17114603727) (lf 972855591012335630) (lf 17114603727) (lf 17114603727)) (lf 3227913)) (node (node (lf 34636831121423) (lf 1144039658134208540) (lf 34636831121423) (lf 34636831121423)) (node (lf 34638576082975) (lf 1022413882771505178) (lf 34638576082975) (lf 34638576082975)) (node (lf 9150666052579048063144) (lf 127553684439066) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3195205)) (node (node (lf 3825541157) (lf 981880382318624814) (lf 3825541157) (lf 3825541157)) (node (lf 13758980235) (lf 1022431476971077688) (lf 13758980235) (lf 13758980235)) (node (lf 16040911055) (lf 936853182272372798) (lf 16040911055) (lf 16040911055)) (lf 3187075)))) (node (node (node (node (lf 548875) (lf 112159246352412) (lf 548875) (lf 548875)) (node (lf 3959808043) (lf 131953475846196) (lf 3959808043) (lf 3959808043)) (node (lf 112713566560397) (lf 16845881406) (lf 112713566560397) (lf 112713566560397)) (lf 1085497268139327664)) (node (node (lf 112709673787531) (lf 16912539772) (lf 112709673787531) (lf 112709673787531)) (node (lf 8781505959783715618958) (lf 138553498501216) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 2023623) (lf 127552744914956) (lf 2023623) (lf 2023623)) (lf 1121531563521802424)) (node (node (lf 5972893719) (lf 131948911968284) (lf 5972893719) (lf 5972893719)) (node (lf 136351858360472) (lf 1022408384273760268) (lf 136351858360472) (lf 136351858360472)) (node (lf 843875) (lf 87970996813846) (lf 843875) (lf 843875)) (lf 3178785)) (node (node (lf 15033704600) (lf 13825064990) (lf 15033704600) (lf 15033704600)) (node (lf 55530505183301) (lf 1022421579755667488) (lf 55530505183301) (lf 55530505183301)) (node (lf 1958091) (lf 10738171936) (lf 1958091) (lf 1958091)) (lf 3211609))) (node (node (node (lf 565253) (lf 102263641554974) (lf 565253) (lf 565253)) (node (lf 33538393350157) (lf 16107044918) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027448523) (lf 124809066020952) (lf 14027448523) (lf 14027448523)) (lf 2056439)) (node (node (lf 927820697673220230) (lf 1135020364855738446) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1080961228892078224) (lf 139654889193596) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 15101272265) (lf 84671925010446) (lf 15101272265) (lf 15101272265)) (lf 14020088513050675347516)) (node (node (lf 50029859676187) (lf 16643981340) (lf 50029859676187) (lf 50029859676187)) (node (lf 9224227824150620029082) (lf 1022408384407977998) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 57731273252903) (lf 7674728322658879438870) (lf 57731273252903) (lf 57731273252903)) (lf 3522861)) (node (node (lf 99517413499043) (lf 1080987063388209182) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486430125394151096454) (lf 1044959919126413348) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389501005) (lf 828759094633889840) (lf 8389501005) (lf 8389501005)) (lf 3391845))) (node (node (node (lf 1253511) (lf 95666571755566) (lf 1253511) (lf 1253511)) (node (lf 130304007577741) (lf 138550948364346) (lf 130304007577741) (lf 130304007577741)) (node (lf 62127843418129) (lf 675616916093714444) (lf 62127843418129) (lf 62127843418129)) (lf 16980549861)) (node (node (lf 10805715087) (lf 1135033558995271782) (lf 10805715087) (lf 10805715087)) (node (lf 11363716799950966136882) (lf 9372081008709192351820) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 68725718605901) (lf 7010609502809062080526) (lf 68725718605901) (lf 68725718605901)) (lf 1148555360443678910)) (node (node (lf 51129505521677) (lf 1135020364117164060) (lf 51129505521677) (lf 51129505521677)) (node (lf 139100906021045) (lf 1022420479572934678) (lf 139100906021045) (lf 139100906021045)) (node (lf 108807751456828358694338600) (lf 792718202986954778) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3227961)) (node (node (lf 127005338427555) (lf 123156845821996) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564270277) (lf 1022420481317765168) (lf 14564270277) (lf 14564270277)) (node (lf 7584211023) (lf 12348784696) (lf 7584211023) (lf 7584211023)) (lf 3408241))) (node (node (node (lf 9597722763) (lf 113258757996598) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169894) (lf 136353133035596) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8855446076609906966728) (lf 7010555458514021908492) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 17114783975)) (node (node (lf 12013723795) (lf 918828887084204060) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 9372026976508780085344) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2089167) (lf 127552879132686) (lf 2089167) (lf 2089167)) (lf 3178765)) (node (node (lf 34636696838159) (lf 1135043453861691420) (lf 34636696838159) (lf 34636696838159)) (node (lf 69823216672815) (lf 1022421579353014298) (lf 69823216672815) (lf 69823216672815)) (node (lf 9150666052578913616040) (lf 828750298540867616) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3162439)) (node (node (lf 7046897705) (lf 113261375242286) (lf 7046897705) (lf 7046897705)) (node (lf 14698504387) (lf 16845832248) (lf 14698504387) (lf 14698504387)) (node (lf 16040714415) (lf 1044939574134669374) (lf 16040714415) (lf 16040714415)) (lf 3416479)))) (node (node (node (node (lf 1138823) (lf 119855827861532) (lf 1138823) (lf 1138823)) (node (lf 11611234467) (lf 9371927873127721943092) (lf 11611234467) (lf 11611234467)) (node (lf 130305886822541) (lf 1022431477910601798) (lf 130305886822541) (lf 130305886822541)) (lf 958515)) (node (node (lf 112159850864778) (lf 927853682484691020) (lf 112159850864778) (lf 112159850864778)) (node (lf 11215841098488869093392) (lf 136354743648356) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1777753) (lf 6789077437138304417806) (lf 1777753) (lf 1777753)) (lf 2056315)) (node (node (lf 1253527) (lf 12482723868) (lf 1253527) (lf 1253527)) (node (lf 94905178124558541550665770) (lf 1022421578413490188) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1859747) (lf 7010591492808599076886) (lf 1859747) (lf 1859747)) (lf 3178789)) (node (node (lf 2617548835) (lf 15435874334) (lf 2617548835) (lf 2617548835)) (node (lf 13758931139) (lf 1022435873407041568) (lf 13758931139) (lf 13758931139)) (node (lf 2056395) (lf 828752497564123172) (lf 2056395) (lf 2056395)) (lf 3359067))) (node (node (node (lf 319495) (lf 112159246352414) (lf 319495) (lf 319495)) (node (lf 90673421238059478307651596) (lf 1008918473160097846) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040730831) (lf 127558583386204) (lf 16040730831) (lf 16040730831)) (lf 1859763)) (node (node (lf 1187857) (lf 1080983766396960858) (lf 1187857) (lf 1187857)) (node (lf 3557187619) (lf 8265123241897275113548) (lf 3557187619) (lf 3557187619)) (node (lf 1794139) (lf 7010483402019495477262) (lf 1794139) (lf 1794139)) (lf 139105000128748)) (node (node (lf 120409073868939) (lf 981896874993221660) (lf 120409073868939) (lf 120409073868939)) (node (lf 1548349) (lf 1022425976594284558) (lf 1548349) (lf 1548349)) (node (lf 9076870068535266394310) (lf 1044917583902113814) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3522863)) (node (node (lf 810742502202319010) (lf 1117018059967332382) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 5973286983) (lf 1022420480646676518) (lf 5973286983) (lf 5973286983)) (node (lf 16980517101) (lf 855780692398161968) (lf 16980517101) (lf 16980517101)) (lf 3539301))) (node (node (node (lf 1384593) (lf 981880385338818606) (lf 1384593) (lf 1384593)) (node (lf 8707709976289488486564) (lf 8043708259921224646714) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123709085573325) (lf 6936669403027247153164) (lf 123709085573325) (lf 123709085573325)) (lf 16443547829)) (node (node (lf 11879456909) (lf 3624124444) (lf 11879456909) (lf 11879456909)) (node (lf 12416622771) (lf 9150566958536455831630) (lf 12416622771) (lf 12416622771)) (node (lf 53332555702301) (lf 855762000700489742) (lf 53332555702301) (lf 53332555702301)) (lf 3293443)) (node (node (lf 85837127663781805736280076) (lf 1135026961187029020) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1135011022429913260) (lf 124804636835862) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 132506789404841) (lf 7010609509406131847194) (lf 132506789404841) (lf 132506789404841)) (lf 3391803)) (node (node (lf 1035923583082487942) (lf 138550008840236) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15638143177) (lf 124806381666352) (lf 15638143177) (lf 15638143177)) (node (lf 8523735119) (lf 108864268189756) (lf 8523735119) (lf 8523735119)) (lf 3506545))) (node (node (node (lf 10403045515) (lf 139647037456438) (lf 10403045515) (lf 10403045515)) (node (lf 97318524510351) (lf 131955220676686) (lf 97318524510351) (lf 97318524510351)) (node (lf 8855446076609906933904) (lf 101164465455116) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 66527500640313)) (node (node (lf 1482899) (lf 1144008871808172060) (lf 1482899) (lf 1482899)) (node (lf 31339772813353) (lf 9371981942711529554020) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332555800609) (lf 7010456384819777716246) (lf 53332555800609) (lf 53332555800609)) (lf 3211535)) (node (node (lf 18144022470681) (lf 11677319198) (lf 18144022470681) (lf 18144022470681)) (node (lf 12819316910) (lf 1022435873004388378) (lf 12819316910) (lf 12819316910)) (node (lf 909387) (lf 846764697050382368) (lf 909387) (lf 909387)) (lf 3391821)) (node (node (lf 15637749927) (lf 131953073193006) (lf 15637749927) (lf 15637749927)) (node (lf 51132727140421) (lf 1022431477239513148) (lf 51132727140421) (lf 51132727140421)) (node (lf 13577312605488510992432) (lf 13154091076) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3539325)))) (node (node (node (node (lf 1335435) (lf 136348502523932) (lf 1335435) (lf 1335435)) (node (lf 12550791339) (lf 12482723894) (lf 12550791339) (lf 12550791339)) (node (lf 1062963875027697804) (lf 15235334214) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 811091)) (node (node (lf 1171471) (lf 1026932874287022156) (lf 1171471) (lf 1171471)) (node (lf 97318524526737) (lf 136354877866086) (lf 97318524526737) (lf 97318524526737)) (node (lf 12691900407449987383320) (lf 675618015605342222) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 1007675)) (node (node (lf 1319065) (lf 1080966172666970140) (lf 1319065) (lf 1319065)) (node (lf 94905178124557991190806554) (lf 124803965747212) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 107598678076773038304280612) (lf 846759199492243478) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162407)) (node (node (lf 12013854883) (lf 17046683678) (lf 12013854883) (lf 12013854883)) (node (lf 1026932878649893058) (lf 15235022880) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1941613) (lf 96768163708966) (lf 1941613) (lf 1941613)) (lf 3490139))) (node (node (node (lf 1368199) (lf 125353386082334) (lf 1368199) (lf 1368199)) (node (lf 103915728511147) (lf 1144052852273938486) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040714383) (lf 16846225512) (lf 16040714383) (lf 16040714383)) (lf 8121131061)) (node (node (lf 5435957263) (lf 1080987064931844192) (lf 5435957263) (lf 5435957263)) (node (lf 12148170915) (lf 8412724216084984234060) (lf 12148170915) (lf 12148170915)) (node (lf 12765696388745191309338) (lf 8560009904213916385294) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 2089087)) (node (node (lf 119859250946186) (lf 1080976068271767580) (lf 119859250946186) (lf 119859250946186)) (node (lf 33539064438813) (lf 124804099964942) (lf 33539064438813) (lf 33539064438813)) (node (lf 9076870067985174806694) (lf 6493974574551758274586) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309873)) (node (node (lf 1368103) (lf 98967589650476) (lf 1368103) (lf 1368103)) (node (lf 7047028805) (lf 1022425978204897318) (lf 7047028805) (lf 7047028805)) (node (lf 15906676941) (lf 114361021104176) (lf 15906676941) (lf 15906676941)) (lf 3309929))) (node (node (node (lf 1646761) (lf 1116988374160179246) (lf 1646761) (lf 1646761)) (node (lf 8707709976289488437388) (lf 8855446063959214129210) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132505178595473) (lf 6493974566855176880140) (lf 132505178595473) (lf 132505178595473)) (lf 8121147495)) (node (node (lf 14027202705) (lf 123151745007644) (lf 14027202705) (lf 14027202705)) (node (lf 12685090997) (lf 8855446081551400173658) (lf 12685090997) (lf 12685090997)) (node (lf 15101288655) (lf 7674737325460087685134) (lf 15101288655) (lf 15101288655)) (lf 3547567)) (node (node (lf 18144022454287) (lf 1035953265466703900) (lf 18144022454287) (lf 18144022454287)) (node (lf 1564735) (lf 1022405086678351898) (lf 1564735) (lf 1564735)) (node (lf 136904835899593) (lf 104463939911706) (lf 136904835899593) (lf 136904835899593)) (lf 3522875)) (node (node (lf 3288670247) (lf 9371954890327439704108) (lf 3288670247) (lf 3288670247)) (node (lf 6107553867) (lf 11812167728) (lf 6107553867) (lf 6107553867)) (node (lf 17114734831) (lf 12617220156) (lf 17114734831) (lf 17114734831)) (lf 3424633))) (node (node (node (lf 13624369291) (lf 13825531982) (lf 13624369291) (lf 13624369291)) (node (lf 105015240155279) (lf 125358956118106) (lf 105015240155279) (lf 105015240155279)) (node (lf 16443449541) (lf 855760901188861964) (lf 16443449541) (lf 16443449541)) (lf 113643491687329514818043960)) (node (node (lf 30238650343447) (lf 12080021532) (lf 30238650343447) (lf 30238650343447)) (node (lf 66524279136281) (lf 9372026979807314968678) (lf 66524279136281) (lf 66524279136281)) (node (lf 1585320401323032608) (lf 6125039690877872898070) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3277079)) (node (node (lf 53328528793617) (lf 1144009971319816222) (lf 53328528793617) (lf 53328528793617)) (node (lf 17047216302) (lf 15234973722) (lf 17047216302) (lf 17047216302)) (node (lf 109412288176133264657432618) (lf 104464342564896) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3408207)) (node (node (lf 12416589993) (lf 8265060175009817395246) (lf 12416589993) (lf 12416589993)) (node (lf 51132458639373) (lf 1130531062436134972) (lf 51132458639373) (lf 51132458639373)) (node (lf 132507057856689) (lf 1044949469739319376) (lf 132507057856689) (lf 132507057856689)) (lf 3441023))))) (node (node (node (node (node (lf 548869) (lf 9060139036) (lf 548869) (lf 548869)) (node (lf 3020251171) (lf 119858847760436) (lf 3020251171) (lf 3020251171)) (node (lf 100344827939107644646129676) (lf 1022431477373730878) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 8892402629997261095088)) (node (node (lf 81000833945388945089052676) (lf 15033491552) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8781505959783715651750) (lf 125359358771296) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 2023641) (lf 118756651761676) (lf 2023641) (lf 2023641)) (lf 136904835801273)) (node (node (lf 1253401) (lf 102258474139676) (lf 1253401) (lf 1253401)) (node (lf 101716906541208) (lf 1022401787203895308) (lf 101716906541208) (lf 101716906541208)) (node (lf 123709622460577) (lf 7674566193072293806102) (lf 123709622460577) (lf 123709622460577)) (lf 3522845)) (node (node (lf 10625756950164750401552) (lf 1008908577555300382) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1017924579749298371) (lf 1022418281220735008) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 1941675) (lf 936836689597956128) (lf 1941675) (lf 1941675)) (lf 3260753))) (node (node (node (lf 873787397950750854) (lf 95666571690014) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 26941055131661) (lf 15033172022) (lf 26941055131661) (lf 26941055131661)) (node (lf 12322920481182758551622) (lf 1044959922079203408) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 2056437)) (node (node (lf 81605370723237347941498886) (lf 1008919575289135182) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1080961229026328744) (lf 139654083887216) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1777817) (lf 7010456380421731205134) (lf 1777817) (lf 1777817)) (lf 2072701)) (node (node (lf 14564139161) (lf 15301640220) (lf 14564139161) (lf 14564139161)) (node (lf 105015911276699) (lf 1022401787338113038) (lf 105015911276699) (lf 105015911276699)) (node (lf 9003056068993060733092) (lf 855766398747000854) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3326247)) (node (node (lf 88253503491431971867082756) (lf 1080977167783411742) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13893165251) (lf 1022431475628900388) (lf 13893165251) (lf 13893165251)) (node (lf 8389501029) (lf 104464745218086) (lf 8389501029) (lf 8389501029)) (lf 3490145))) (node (node (node (lf 598033) (lf 139647037456414) (lf 598033) (lf 598033)) (node (lf 130304007577765) (lf 126456320278586) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192783) (lf 78074720927756) (lf 62128917192783) (lf 62128917192783)) (lf 16712114405)) (node (node (lf 5436088337) (lf 1135032459483644004) (lf 5436088337) (lf 5436088337)) (node (lf 1482805) (lf 8486529206778466173004) (lf 1482805) (lf 1482805)) (node (lf 53332555817037) (lf 7010555459613533536270) (lf 53332555817037) (lf 53332555817037)) (lf 14093884496544902529086)) (node (node (lf 51129237069837) (lf 1026933971449659420) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570810909) (lf 1022405086409916438) (lf 68723570810909) (lf 68723570810909)) (node (lf 66528037642343) (lf 8560009910810986151962) (lf 66528037642343) (lf 66528037642343)) (lf 3522871)) (node (node (lf 88859811120682653817520134) (lf 112161729380396) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14027399367) (lf 15235072038) (lf 14027399367) (lf 14027399367)) (node (lf 1957999) (lf 855785090444673080) (lf 1957999) (lf 1957999)) (lf 3539307))) (node (node (node (lf 2885787659) (lf 1144013269854748677) (lf 2885787659) (lf 2885787659)) (node (lf 34637904994319) (lf 119860458373196) (lf 34637904994319) (lf 34637904994319)) (node (lf 132505178579089) (lf 720652912367501324) (lf 132505178579089) (lf 132505178579089)) (lf 17114800375)) (node (node (lf 1269907) (lf 94561624227868) (lf 1269907) (lf 1269907)) (node (lf 34638441930775) (lf 9298185957018279116896) (lf 34638441930775) (lf 34638441930775)) (node (lf 1794255) (lf 118756785979406) (lf 1794255) (lf 1794255)) (lf 3260681)) (node (node (lf 17044242358287) (lf 1080990361923141660) (lf 17044242358287) (lf 17044242358287)) (node (lf 69823216705583) (lf 1022418280818081818) (lf 69823216705583) (lf 69823216705583)) (node (lf 8855486620552901755048) (lf 7010555469509138186272) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3260741)) (node (node (lf 7046766629) (lf 1135002771930923054) (lf 7046766629) (lf 7046766629)) (node (lf 13893198019) (lf 1022435875017654328) (lf 13893198019) (lf 13893198019)) (node (lf 16040911023) (lf 114361960628286) (lf 16040911023) (lf 16040911023)) (lf 3219847)))) (node (node (node (node (lf 286739) (lf 113258757996572) (lf 286739) (lf 286739)) (node (lf 3959775267) (lf 136351522422836) (lf 3959775267) (lf 3959775267)) (node (lf 130306155323589) (lf 1022425980218163268) (lf 130306155323589) (lf 130306155323589)) (lf 974965)) (node (node (lf 112711552835723) (lf 17046683653) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959233624260750) (lf 139653010145376) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1630359) (lf 5682272792713718054926) (lf 1630359) (lf 1630359)) (lf 9187586568371679461560)) (node (node (lf 3825475609) (lf 136347495350300) (lf 3825475609) (lf 3825475609)) (node (lf 1116994424494424216) (lf 1022413881831981068) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1876195) (lf 91269531746326) (lf 1876195) (lf 1876195)) (lf 3211553)) (node (node (lf 15033704592) (lf 14630469662) (lf 15033704592) (lf 15033704592)) (node (lf 11953832472922519257092) (lf 1022424878290599968) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1958059) (lf 127554087092256) (lf 1958059) (lf 1958059)) (lf 3227993))) (node (node (node (lf 1105927) (lf 245765) (lf 1105927) (lf 1105927)) (node (lf 33538124849165) (lf 16643981366) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912858300559) (lf 1044959922616074328) (lf 114912858300559) (lf 114912858300559)) (lf 2023651)) (node (node (lf 7600842263877932630150) (lf 1144027564110495822) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466419) (lf 8043708269816829296716) (lf 1466419) (lf 1466419)) (node (lf 16711950553) (lf 6125039686479826386958) (lf 16711950553) (lf 16711950553)) (lf 14020088513050675216444)) (node (node (lf 50031738724379) (lf 16912449564) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227824150619963546) (lf 1022413881966198798) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 108203214782563847118798918) (lf 891795195766030358) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359023)) (node (node (lf 125906229436579) (lf 1135030259721961502) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646665) (lf 15235055652) (lf 1646665) (lf 1646665)) (node (lf 8389500973) (lf 101166881374256) (lf 8389500973) (lf 8389500973)) (lf 3424613))) (node (node (node (lf 1384583) (lf 11677319173) (lf 1384583) (lf 1384583)) (node (lf 103915460010125) (lf 139650460008506) (lf 103915460010125) (lf 103915460010125)) (node (lf 101553310987325458780586000) (lf 82472767504396) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2072821)) (node (node (lf 11879456911) (lf 1135039056553410672) (lf 11879456911) (lf 11879456911)) (node (lf 11363716799950764785700) (lf 8265123242996786741326) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 51133398229021) (lf 846754801445732366) (lf 51133398229021) (lf 51133398229021)) (lf 3162371)) (node (node (lf 51131384602653) (lf 1008926169741606940) (lf 51131384602653) (lf 51131384602653)) (node (lf 139100906021037) (lf 1022425977131155478) (lf 139100906021037) (lf 139100906021037)) (node (lf 132506789404901) (lf 96767358402586) (lf 132506789404901) (lf 132506789404901)) (lf 3277113)) (node (node (lf 783718705347707014) (lf 125355869110316) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638012101) (lf 1022425978875985968) (lf 15638012101) (lf 15638012101)) (node (lf 7584210991) (lf 855787289467928636) (lf 7584210991) (lf 7584210991)) (lf 3441009))) (node (node (node (lf 10403029131) (lf 119855827861558) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122169870) (lf 139651667968076) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8265082710607389065360) (lf 792710506405560332) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 2089207)) (node (node (lf 12013756563) (lf 1008900880973791260) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 9372081019704308629600) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139653010899150) (lf 5903651740395191353366) (lf 139653010899150) (lf 139653010899150)) (lf 3195149)) (node (node (lf 10551816850933027127310) (lf 1144052852273938460) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 69823216672799) (lf 1130507970409906202) (lf 69823216672799) (lf 69823216672799)) (node (lf 909421) (lf 101165807632416) (lf 909421) (lf 909421)) (lf 3211591)) (node (node (lf 11342766245) (lf 119858445107246) (lf 11342766245) (lf 11342766245)) (node (lf 14698504331) (lf 1022421581634715708) (lf 14698504331) (lf 14698504331)) (node (lf 1974385) (lf 12751437886) (lf 1974385) (lf 1974385)) (lf 3441021)))) (node (node (node (node (lf 1204359) (lf 125351036682247) (lf 1204359) (lf 1204359)) (node (lf 12550774955) (lf 9371972909123995729972) (lf 12550774955) (lf 12550774955)) (node (lf 1062963875027697860) (lf 1022435875957178438) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 974947)) (node (node (lf 918828891648401546) (lf 981896878013235276) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11216124826914795094032) (lf 138553766936676) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 66526963769417) (lf 7010438366023221690382) (lf 66526963769417) (lf 66526963769417)) (lf 1024123)) (node (node (lf 10805780631) (lf 918836583665713180) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124558541550665754) (lf 1022425976460066828) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876069) (lf 828744800982728726) (lf 1876069) (lf 1876069)) (lf 3195173)) (node (node (lf 2886000675) (lf 16107044894) (lf 2886000675) (lf 2886000675)) (node (lf 15369543875) (lf 124805307924512) (lf 15369543875) (lf 15369543875)) (node (lf 2056363) (lf 103365099356196) (lf 2056363) (lf 2056363)) (lf 3391835))) (node (node (node (lf 581639) (lf 113258757996574) (lf 581639) (lf 581639)) (node (lf 90673421238057828838834188) (lf 1135020364117164086) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027448463) (lf 1859676) (lf 14027448463) (lf 14027448463)) (lf 1126035163149254834)) (node (node (lf 1140973581) (lf 1117012563415990362) (lf 1140973581) (lf 1140973581)) (node (lf 3557187603) (lf 8412697194487219961932) (lf 3557187603) (lf 3557187603)) (node (lf 50033349713947) (lf 7305631307199385174030) (lf 50033349713947) (lf 50033349713947)) (lf 1139548161054703804)) (node (node (lf 102264984453258) (lf 1008918473160097820) (lf 102264984453258) (lf 102264984453258)) (node (lf 33539064504365) (lf 936826794463068174) (lf 33539064504365) (lf 33539064504365)) (node (lf 9076870068535266394278) (lf 10067083286) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3178801)) (node (node (lf 1026915284316102818) (lf 1135032458745249822) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 7047028807) (lf 1130506871703568422) (lf 7047028807) (lf 7047028807)) (node (lf 16175177933) (lf 104465416306736) (lf 16175177933) (lf 16175177933)) (lf 3359079))) (node (node (node (lf 1646737) (lf 1008901983103090734) (lf 1646737) (lf 1646737)) (node (lf 8707655931444491223180) (lf 9150512904345811009594) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 132505178595533) (lf 7010456379322219577356) (lf 132505178595533) (lf 132505178595533)) (lf 2007221)) (node (node (lf 14026940557) (lf 102258473943068) (lf 14026940557) (lf 14026940557)) (node (lf 12685058227) (lf 9298140911126400680014) (lf 12685058227) (lf 12685058227)) (node (lf 68725987057693) (lf 104463134605326) (lf 68725987057693) (lf 68725987057693)) (lf 3326211)) (node (node (lf 10478164998020038606860) (lf 1026943867054456860) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 138551150198964) (lf 1044959918186889238) (lf 138551150198964) (lf 138551150198964)) (node (lf 136905372803301) (lf 846761398515499034) (lf 136905372803301) (lf 136905372803301)) (lf 3440955)) (node (node (lf 1035923583015338118) (lf 139649520484396) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 1044959919931719728) (lf 1663051) (lf 1663051)) (node (lf 8523735087) (lf 936852082760745020) (lf 8523735087) (lf 8523735087)) (lf 3424627))) (node (node (node (lf 11476787339) (lf 12483354682) (lf 11476787339) (lf 11476787339)) (node (lf 105015240155303) (lf 138552290541646) (lf 105015240155303) (lf 105015240155303)) (node (lf 8855446076609772716176) (lf 7674692288364302270476) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 13872496543863466164312)) (node (node (lf 1482905) (lf 11677319196) (lf 1482905) (lf 1482905)) (node (lf 31339772813337) (lf 9372026978707803340900) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332555735073) (lf 7305604289999667413014) (lf 53332555735073) (lf 53332555735073)) (lf 3244303)) (node (node (lf 18144022470673) (lf 1008901980485435422) (lf 18144022470673) (lf 18144022470673)) (node (lf 139650796044462) (lf 124804905271322) (lf 139650796044462) (lf 139650796044462)) (node (lf 909355) (lf 103364830920736) (lf 909355) (lf 909355)) (lf 3457357)) (node (node (lf 11879653541) (lf 136351119769646) (lf 11879653541) (lf 11879653541)) (node (lf 44535388872717) (lf 124807186972732) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312605488510795824) (lf 1044943972181180486) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3359103)))) (node (node (node (node (lf 1597579) (lf 138546786828293) (lf 1597579) (lf 1597579)) (node (lf 11745452171) (lf 1008908577555300406) (lf 11745452171) (lf 11745452171)) (node (lf 1062962225558880396) (lf 16845946950) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 811059)) (node (node (lf 43433863553039) (lf 1035940073541779532) (lf 43433863553039) (lf 43433863553039)) (node (lf 132503030849709) (lf 138553901154406) (lf 132503030849709) (lf 132503030849709)) (node (lf 12691900407449987383320) (lf 82472901722126) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 2072827)) (node (node (lf 1515673) (lf 13690830876) (lf 1515673) (lf 1515673)) (node (lf 105016045559987) (lf 1044959917515800588) (lf 105016045559987) (lf 105016045559987)) (node (lf 107598678076771388835266596) (lf 103364159832086) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211559)) (node (node (lf 1351717) (lf 927853678659469342) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 16845635616) (lf 1630279) (lf 1630279)) (node (lf 7584194661) (lf 101166210285606) (lf 7584194661) (lf 7584194661)) (lf 3539291))) (node (node (node (lf 1630343) (lf 126452897726494) (lf 1630343) (lf 1630343)) (node (lf 97318390292621) (lf 112162668904506) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781587041621250719886) (lf 5903597691702104670220) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 8389566565)) (node (node (lf 2214731789) (lf 1144037459715145824) (lf 2214731789) (lf 2214731789)) (node (lf 12148170899) (lf 8486511192379956658252) (lf 12148170899) (lf 12148170899)) (node (lf 104576584816600607743361050) (lf 87970459942926) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 1720444884832141422)) (node (node (lf 981886983751221386) (lf 1117004865827602460) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 68723570860077) (lf 1044959917650018318) (lf 68723570860077) (lf 68723570860077)) (node (lf 1908841) (lf 6789122479731647971354) (lf 1908841) (lf 1908841)) (lf 3424565)) (node (node (lf 56628003282983) (lf 9371756731943835041836) (lf 56628003282983) (lf 56628003282983)) (node (lf 5973352521) (lf 1022431475763118118) (lf 5973352521) (lf 5973352521)) (node (lf 15906676909) (lf 118759067680816) (lf 15906676909) (lf 15906676909)) (lf 3359083))) (node (node (node (lf 900812294652559494) (lf 1135002772669693998) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 1433647) (lf 9298167921729048674362) (lf 1433647) (lf 1433647)) (node (lf 123709085556937) (lf 6789122472035066576908) (lf 123709085556937) (lf 123709085556937)) (lf 8121147447)) (node (node (lf 7674638256168252850316) (lf 131948911771676) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416622757) (lf 9298167939321234718810) (lf 12416622757) (lf 12416622757)) (node (lf 17114603739) (lf 108861181181966) (lf 17114603739) (lf 17114603739)) (lf 3383707)) (node (node (lf 34636831121435) (lf 1080989262411497500) (lf 34636831121435) (lf 34636831121435)) (node (lf 34638576148527) (lf 1130491477735243802) (lf 34638576148527) (lf 34638576148527)) (node (lf 136905372803273) (lf 114359544709146) (lf 136905372803273) (lf 136905372803273)) (lf 3350935)) (node (node (lf 3825541159) (lf 9372080991117006307372) (lf 3825541159) (lf 3825541159)) (node (lf 13893214411) (lf 16845766704) (lf 13893214411) (lf 13893214411)) (node (lf 16175194319) (lf 127555966140476) (lf 16175194319) (lf 16175194319)) (lf 3449251))) (node (node (node (lf 7453250302387237781643) (lf 14630469637) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131404458762415) (lf 131956025983066) (lf 131404458762415) (lf 131404458762415)) (node (lf 1777861) (lf 107761535320076) (lf 1777861) (lf 1777861)) (lf 136905775456473)) (node (node (lf 84022336846697872777953286) (lf 1026919677798285340) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11511025036863824265240) (lf 9298276032309361573990) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12986944727638820388896) (lf 6493974572352735019030) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3293463)) (node (node (lf 53328528777241) (lf 12080021534) (lf 53328528777241) (lf 53328528777241)) (node (lf 139650796044462) (lf 16845586458) (lf 139650796044462) (lf 139650796044462)) (node (lf 1958125) (lf 7674728328156437577760) (lf 1958125) (lf 1958125)) (lf 3457359)) (node (node (lf 15637815465) (lf 9298077843139431333934) (lf 15637815465) (lf 15637815465)) (node (lf 59929625468941) (lf 12617277500) (lf 59929625468941) (lf 59929625468941)) (node (lf 132507057660081) (lf 13959397456) (lf 132507057660081) (lf 132507057660081)) (lf 3473791))))) (node (node (node (node (node (lf 155659) (lf 102263641554972) (lf 155659) (lf 155659)) (node (lf 3959791659) (lf 123157382692916) (lf 3959791659) (lf 3959791659)) (node (lf 100344827939109294114897932) (lf 1044959920871243838) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1085498367919390896)) (node (node (lf 81000834017446539126980612) (lf 15436144742) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781442908838841073806) (lf 131956428636256) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1777815) (lf 1044912086343974924) (lf 1777815) (lf 1777815)) (lf 1121531563521933528)) (node (node (lf 2214797335) (lf 442396) (lf 2214797335) (lf 2214797335)) (node (lf 136351858458792) (lf 1022405085738827788) (lf 136351858458792) (lf 136351858458792)) (node (lf 123709555343520) (lf 720658409925640214) (lf 123709555343520) (lf 123709555343520)) (lf 3359007)) (node (node (lf 10805772432) (lf 1080966172666970142) (lf 10805772432) (lf 10805772432)) (node (lf 1613893) (lf 1022420480244023328) (lf 1613893) (lf 1613893)) (node (lf 1958115) (lf 114359947362336) (lf 1958115) (lf 1958115)) (lf 3293521))) (node (node (node (lf 106501) (lf 98965106622494) (lf 106501) (lf 106501)) (node (lf 33538393350181) (lf 15301640246) (lf 33538393350181) (lf 33538393350181)) (node (lf 12322920481182758551566) (lf 15235416144) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 2007267)) (node (node (lf 96216999387275) (lf 1026933973798649934) (lf 96216999387275) (lf 96216999387275)) (node (lf 1080961229026328720) (lf 138555109113976) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16711950553) (lf 7305604285601620901902) (lf 16711950553) (lf 16711950553)) (lf 68727329366109)) (node (node (lf 1269787) (lf 15435874332) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 1022405085873045518) (lf 105015911211163) (lf 105015911211163)) (node (lf 9003074083391570215076) (lf 8560145016600784257046) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375405)) (node (node (lf 88255274378863047984037892) (lf 1008926169741606942) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503777987) (lf 1022435873675477028) (lf 15503777987) (lf 15503777987)) (node (lf 7315693645) (lf 1044926379995136038) (lf 7315693645) (lf 7315693645)) (lf 3514795))) (node (node (node (lf 79791760605869320014184452) (lf 11543830572) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 103915728511117) (lf 131953878499386) (lf 103915728511117) (lf 103915728511117)) (node (lf 62127843418185) (lf 7010438364923710062604) (lf 62127843418185) (lf 62127843418185)) (lf 2040053)) (node (node (lf 5436219409) (lf 1144039658738401380) (lf 5436219409) (lf 5436219409)) (node (lf 33538930286629) (lf 9150611993433217990732) (lf 33538930286629) (lf 33538930286629)) (node (lf 68725987057755) (lf 96766553096206) (lf 68725987057755) (lf 68725987057755)) (lf 17114783983)) (node (node (lf 51131384569883) (lf 1035941170838618140) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570745373) (lf 1022407285433204758) (lf 68723570745373) (lf 68723570745373)) (node (lf 66528037642341) (lf 87971265249306) (lf 66528037642341) (lf 66528037642341)) (lf 3178809)) (node (node (lf 88859811120685952352403462) (lf 113261241024556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15638012103) (lf 16845684774) (lf 15638012103) (lf 15638012103)) (node (lf 7584211047) (lf 104465953177656) (lf 7584211047) (lf 7584211047)) (lf 3285391))) (node (node (node (lf 5033271307) (lf 1105974) (lf 5033271307) (lf 5033271307)) (node (lf 34637770743823) (lf 123158993305676) (lf 34637770743823) (lf 34637770743823)) (node (lf 132506252353737) (lf 87970325725196) (lf 132506252353737) (lf 132506252353737)) (lf 16712130791)) (node (node (lf 1466515) (lf 837764092583575580) (lf 1466515) (lf 1466515)) (node (lf 31339772698647) (lf 9371972933313251541088) (lf 31339772698647) (lf 31339772698647)) (node (lf 2089179) (lf 1044913185855602702) (lf 2089179) (lf 2089179)) (lf 3293449)) (node (node (lf 34636696870935) (lf 1117019159478976540) (lf 34636696870935) (lf 34636696870935)) (node (lf 69823216705567) (lf 1022420479841370138) (lf 69823216705567) (lf 69823216705567)) (node (lf 9150634525732254580904) (lf 792721501521838112) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3293509)) (node (node (lf 3825606697) (lf 102266258800686) (lf 3825606697) (lf 3825606697)) (node (lf 14698537163) (lf 124806918537272) (lf 14698537163) (lf 14698537163)) (node (lf 17114718415) (lf 972881979291402302) (lf 17114718415) (lf 17114718415)) (lf 3375485)))) (node (node (node (node (lf 548883) (lf 119852807454725) (lf 548883) (lf 548883)) (node (lf 3959775243) (lf 138550545711156) (lf 3959775243) (lf 3959775243)) (node (lf 114912724033677) (lf 15235317828) (lf 114912724033677) (lf 114912724033677)) (lf 958563)) (node (node (lf 112711552868493) (lf 17046683655) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450033) (lf 126459138850916) (lf 1450033) (lf 1450033)) (node (lf 2023575) (lf 5903633721598635327502) (lf 2023575) (lf 2023575)) (lf 1121531562716496056)) (node (node (lf 5972959257) (lf 138546787041308) (lf 5972959257) (lf 5972959257)) (node (lf 1531963) (lf 1022418279878557708) (lf 1531963) (lf 1531963)) (node (lf 1892579) (lf 7010555464011580047382) (lf 1892579) (lf 1892579)) (lf 3244321)) (node (node (lf 123156108083344) (lf 15033171998) (lf 123156108083344) (lf 123156108083344)) (node (lf 11953940559313576148996) (lf 1022425977802244128) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1859787) (lf 792723700545093668) (lf 1859787) (lf 1859787)) (lf 3277145))) (node (node (node (lf 122887) (lf 245767) (lf 122887) (lf 122887)) (node (lf 90671650296583557193433100) (lf 16912449590) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027448519) (lf 15235481688) (lf 14027448519) (lf 14027448519)) (lf 2023603)) (node (node (lf 927837190414786694) (lf 1026940570868416602) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 3691421747) (lf 9150512914241415659596) (lf 3691421747) (lf 3691421747)) (node (lf 16711884953) (lf 6493974567954688507918) (lf 16711884953) (lf 16711884953)) (lf 14020088513050138345532)) (node (node (lf 50031738740763) (lf 17046683676) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224218816401005428890) (lf 1022418280012775438) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 108203214782563847118798886) (lf 936831192039817238) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457327)) (node (node (lf 99517413531813) (lf 1144037459110920222) (lf 99517413531813) (lf 99517413531813)) (node (lf 4899528773) (lf 1022413883576811558) (lf 4899528773) (lf 4899528773)) (node (lf 7315497005) (lf 846773493143404592) (lf 7315497005) (lf 7315497005)) (lf 3457381))) (node (node (node (lf 1646727) (lf 11677319175) (lf 1646727) (lf 1646727)) (node (lf 130304812884109) (lf 8265060181606887161914) (lf 130304812884109) (lf 130304812884109)) (node (lf 101553901350691461298454544) (lf 6493947545257412608012) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 16980549813)) (node (node (lf 14026940559) (lf 1135043454599921784) (lf 14026940559) (lf 14026940559)) (node (lf 11363716799950966136868) (lf 8412697195586731589710) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 68725718605853) (lf 103363622961166) (lf 68725718605853) (lf 68725718605853)) (lf 3195139)) (node (node (lf 51131384569869) (lf 1080983764853276700) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100905971885) (lf 1022431474689376278) (lf 139100905971885) (lf 139100905971885)) (node (lf 136904835916005) (lf 828747000005984282) (lf 136904835916005) (lf 136904835916005)) (lf 3309881)) (node (node (lf 8486285992611741450374) (lf 131952938975276) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564335817) (lf 1022431476434206768) (lf 14564335817) (lf 14564335817)) (node (lf 8523735143) (lf 104466221613116) (lf 8523735143) (lf 8523735143)) (lf 3457393))) (node (node (node (lf 11476770955) (lf 123154362794038) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943849737030778894) (lf 119860592590926) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8855378520966094717072) (lf 96766418878476) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 2023655)) (node (node (lf 12147957907) (lf 1080958476085461020) (lf 12147957907) (lf 12147957907)) (node (lf 93696104730988573316399126) (lf 9150621013826612281444) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1843297) (lf 6493947550754970746902) (lf 1843297) (lf 1843297)) (lf 3244301)) (node (node (lf 10551816850933027094542) (lf 783720896249823262) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 69823216607263) (lf 1022425977399590938) (lf 69823216607263) (lf 69823216607263)) (node (lf 893003) (lf 7010609512704666730528) (lf 893003) (lf 893003)) (lf 3260743)) (node (node (lf 11879653543) (lf 123156980039726) (lf 11879653543) (lf 11879653543)) (node (lf 8043708269824413548682) (lf 1022425979681292348) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129454063665) (lf 127556100358206) (lf 62129454063665) (lf 62129454063665)) (lf 3473789)))) (node (node (node (node (lf 1597575) (lf 125353386082332) (lf 1597575) (lf 1597575)) (node (lf 11611234443) (lf 9371981916323250487348) (lf 11611234443) (lf 11611234443)) (node (lf 936861435992506508) (lf 124807858061382) (lf 936861435992506508) (lf 936861435992506508)) (lf 974931)) (node (node (lf 112161729912970) (lf 1008918473160097799) (lf 112161729912970) (lf 112161729912970)) (node (lf 11216124826914660876304) (lf 139653278580836) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1549291054346862616) (lf 7305586271203111387150) (lf 1549291054346862616) (lf 1549291054346862616)) (lf 1040507)) (node (node (lf 12416393367) (lf 1008908577555300380) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550600218) (lf 1022431474018287628) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 57731139018789) (lf 101165136543766) (lf 57731139018789) (lf 57731139018789)) (lf 3309861)) (node (node (lf 11208532131) (lf 16643981342) (lf 11208532131) (lf 11208532131)) (node (lf 13758963909) (lf 137999447457824) (lf 13758963909) (lf 13758963909)) (node (lf 1663147) (lf 855774095328395300) (lf 1663147) (lf 1663147)) (lf 3440987))) (node (node (node (lf 1171591) (lf 119855827861534) (lf 1171591) (lf 1171591)) (node (lf 90673421238059478307602444) (lf 1080987063388209206) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 131405666967695) (lf 2056284) (lf 131405666967695) (lf 131405666967695)) (lf 8389599349)) (node (node (lf 2214731791) (lf 1026943869403299936) (lf 2214731791) (lf 2214731791)) (node (lf 3959873587) (lf 8855419052257054507084) (lf 3959873587) (lf 3959873587)) (node (lf 12765696388745191374922) (lf 7674566188674247294990) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 139105000128700)) (node (node (lf 119857170497674) (lf 1026932871938015260) (lf 119857170497674) (lf 119857170497674)) (node (lf 33539064504349) (lf 1022431474152505358) (lf 33539064504349) (lf 33539064504349)) (node (lf 8781695141208057757862) (lf 127553416003606) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3211569)) (node (node (lf 1026919682362613922) (lf 1117019159478976542) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 5436416069) (lf 1022421580158320678) (lf 5436416069) (lf 5436416069)) (node (lf 16175177901) (lf 107763951239216) (lf 16175177901) (lf 16175177901)) (lf 3408231))) (node (node (node (lf 1384601) (lf 1026916381612605486) (lf 1384601) (lf 1384601)) (node (lf 8707709976289488486540) (lf 8265123232001670463546) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858316945) (lf 693631314603229196) (lf 114912858316945) (lf 114912858316945)) (lf 2023543)) (node (node (lf 11879587985) (lf 245788) (lf 11879587985) (lf 11879587985)) (node (lf 12148170917) (lf 8412724217184495861838) (lf 12148170917) (lf 12148170917)) (node (lf 68725718491165) (lf 7674728318260832927758) (lf 68725718491165) (lf 68725718491165)) (lf 3416479)) (node (node (lf 10478164998020239958028) (lf 1135030259721961500) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 138551150198956) (lf 15234940950) (lf 138551150198956) (lf 138551150198956)) (node (lf 132506789388489) (lf 103364428267546) (lf 132506789388489) (lf 132506789388489)) (lf 3473723)) (node (node (lf 1384489) (lf 8265060173910305767468) (lf 1384489) (lf 1384489)) (node (lf 5302231115) (lf 11811971120) (lf 5302231115) (lf 5302231115)) (node (lf 7449731119) (lf 114361826410556) (lf 7449731119) (lf 7449731119)) (lf 3252619))) (node (node (node (lf 13624270987) (lf 918836587625283642) (lf 13624270987) (lf 13624270987)) (node (lf 97318524477583) (lf 139651802185806) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107586627) (lf 846753701934104588) (lf 6107586627) (lf 6107586627)) (lf 13872496543863466164280)) (node (node (lf 12080840850) (lf 927837185984806940) (lf 12080840850) (lf 12080840850)) (node (lf 66524279136309) (lf 9298276031209849946212) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287299617) (lf 693636812161368086) (lf 53332287299617) (lf 53332287299617)) (lf 3162391)) (node (node (lf 53328528793629) (lf 1116988373152940062) (lf 53328528793629) (lf 53328528793629)) (node (lf 17047216314) (lf 137999044804634) (lf 17047216314) (lf 17047216314)) (node (lf 811051) (lf 7674701306558673305632) (lf 811051) (lf 811051)) (lf 3490125)) (node (node (lf 12416524453) (lf 138550143057966) (lf 12416524453) (lf 12416524453)) (node (lf 51132727140365) (lf 138001326506044) (lf 51132727140365) (lf 51132727140365)) (node (lf 132507192074417) (lf 13288308806) (lf 132507192074417) (lf 132507192074417)) (lf 3383707)))) (node (node (node (node (lf 1335443) (lf 138546786828295) (lf 1335443) (lf 1335443)) (node (lf 12550758563) (lf 1135009369000722486) (lf 12550758563) (lf 12550758563)) (node (lf 1062963875027648652) (lf 1022435876628267088) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 679987)) (node (node (lf 43433863667727) (lf 1080976069815566412) (lf 43433863667727) (lf 43433863667727)) (node (lf 132503030849681) (lf 139653412798566) (lf 132503030849681) (lf 132503030849681)) (node (lf 1843417) (lf 5903651735997144842254) (lf 1843417) (lf 1843417)) (lf 2089211)) (node (node (lf 1777817) (lf 13825064988) (lf 1777817) (lf 1777817)) (node (lf 105016045559963) (lf 15234859020) (lf 105016045559963) (lf 105016045559963)) (node (lf 128108474179749) (lf 7231979443291280621590) (lf 128108474179749) (lf 128108474179749)) (lf 3227943)) (node (node (lf 29140078338083) (lf 1008918473160097822) (lf 29140078338083) (lf 29140078338083)) (node (lf 12027628456416746422278) (lf 1022408385884373028) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 8389533805) (lf 7010609516003201613862) (lf 8389533805) (lf 8389533805)) (lf 3318163))) (node (node (node (lf 139271) (lf 131950455947294) (lf 139271) (lf 139271)) (node (lf 103915460059277) (lf 119859250413626) (lf 103915460059277) (lf 103915460059277)) (node (lf 1712209) (lf 6493893502061884063756) (lf 1712209) (lf 1712209)) (lf 8389566517)) (node (node (lf 3288473613) (lf 1035953267681312868) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 8855446073854818779212) (lf 12550824099) (lf 12550824099)) (node (lf 12765696388194831515674) (lf 90169483231246) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 14093884496544902529086)) (node (node (lf 18143888236557) (lf 1135019264605519900) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723570860061) (lf 15234875406) (lf 68723570860061) (lf 68723570860061)) (node (lf 62129454243941) (lf 7010483408616565243930) (lf 62129454243941) (lf 62129454243941)) (lf 3473717)) (node (node (lf 56628540203047) (lf 11543167020) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047094345) (lf 1022435873809694758) (lf 7047094345) (lf 7047094345)) (node (lf 16980484301) (lf 11811913776) (lf 16980484301) (lf 16980484301)) (lf 3391851))) (node (node (node (lf 1138699) (lf 12080701492) (lf 1138699) (lf 1138699)) (node (lf 26941189349391) (lf 9298185936127558189114) (lf 26941189349391) (lf 26941189349391)) (node (lf 132505178579145) (lf 7010483400919983849484) (lf 132505178579145) (lf 132505178579145)) (lf 8523800679)) (node (node (lf 1204243) (lf 136347495153692) (lf 1204243) (lf 1204243)) (node (lf 12685058213) (lf 9298185953719744233562) (lf 12685058213) (lf 12685058213)) (node (lf 1843407) (lf 936826793993306126) (lf 1843407) (lf 1843407)) (lf 3178761)) (node (node (lf 18144022421519) (lf 1117018059967332380) (lf 18144022421519) (lf 18144022421519)) (node (lf 34638576148511) (lf 1022407285701640218) (lf 34638576148511) (lf 34638576148511)) (node (lf 136905372803241) (lf 118757591285786) (lf 136905372803241) (lf 136905372803241)) (lf 3547567)) (node (node (lf 7046766631) (lf 98967723868206) (lf 7046766631) (lf 7046766631)) (node (lf 13758980291) (lf 1022420481854636088) (lf 13758980291) (lf 13758980291)) (node (lf 16175194287) (lf 882809986743828542) (lf 16175194287) (lf 16175194287)) (lf 3473785))) (node (node (node (lf 1155085) (lf 14630469639) (lf 1155085) (lf 1155085)) (node (lf 131403519221903) (lf 136354072559706) (lf 131403519221903) (lf 131403519221903)) (node (lf 2007257) (lf 108861046964236) (lf 2007257) (lf 2007257)) (lf 136905775456441)) (node (node (lf 10256524826167014998022) (lf 1035926877187244060) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11511308765289616048152) (lf 9372063008604333998182) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 15101272273) (lf 6789122477532624715798) (lf 15101272273) (lf 15101272273)) (lf 3326231)) (node (node (lf 10625473221738958618640) (lf 442398) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 4765294659) (lf 1022407286104293408) (lf 4765294659) (lf 4765294659)) (node (lf 1941731) (lf 882793494069411872) (lf 1941731) (lf 1941731)) (lf 3490127)) (node (node (lf 15637881001) (lf 9298167915131978907694) (lf 15637881001) (lf 15637881001)) (node (lf 100344827939109294114947140) (lf 15235252284) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789224625) (lf 14496268376) (lf 132506789224625) (lf 132506789224625)) (lf 3506559))))) (node (node (node (node (node (lf 286731) (lf 1105948) (lf 286731) (lf 286731)) (node (lf 3020251147) (lf 125356405981236) (lf 3020251147) (lf 3020251147)) (node (lf 114912724082829) (lf 15235268670) (lf 114912724082829) (lf 114912724082829)) (lf 1085498367650955440)) (node (node (lf 81000834017453136398098436) (lf 16912449541) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8781505959783715651726) (lf 136354475212896) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16577667223) (lf 9395994636) (lf 16577667223) (lf 16577667223)) (lf 1121531563521933496)) (node (node (lf 3825410071) (lf 112155286749212) (lf 3825410071) (lf 3825410071)) (node (lf 136351858458776) (lf 1022407284762116108) (lf 136351858458776) (lf 136351858458776)) (node (lf 827491) (lf 8560009908611962896406) (lf 827491) (lf 827491)) (lf 3490079)) (node (node (lf 123156108083344) (lf 13690830878) (lf 123156108083344) (lf 123156108083344)) (node (lf 55530505150531) (lf 1130506871300915232) (lf 55530505150531) (lf 55530505150531)) (node (lf 2056431) (lf 118757993938976) (lf 2056431) (lf 2056431)) (lf 3178841))) (node (node (node (lf 303109) (lf 9060139038) (lf 303109) (lf 303109)) (node (lf 26941055082509) (lf 15435874358) (lf 26941055082509) (lf 26941055082509)) (node (lf 12322920481182758518798) (lf 16846028880) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 2007219)) (node (node (lf 783705509597364358) (lf 1117005966346223694) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1080961229026295952) (lf 139654620758136) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 16711884953) (lf 693632414114856974) (lf 16711884953) (lf 16711884953)) (lf 14020088513050675347548)) (node (node (lf 32437673631771) (lf 16107044892) (lf 32437673631771) (lf 32437673631771)) (node (lf 9224227824150620029098) (lf 1022407284896333838) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892455) (lf 104463671476246) (lf 1892455) (lf 1892455)) (lf 3457325)) (node (node (lf 88255274414891845003001860) (lf 1135026961187029022) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15503843527) (lf 124805576359972) (lf 15503843527) (lf 15503843527)) (node (lf 7315693613) (lf 11140825126) (lf 7315693613) (lf 7315693613)) (lf 3375461))) (node (node (node (lf 1187975) (lf 1008900883591462956) (lf 1187975) (lf 1187975)) (node (lf 130304812916909) (lf 136351925076026) (lf 130304812916909) (lf 130304812916909)) (node (lf 62128917192781) (lf 7674521151578461880332) (lf 62128917192781) (lf 62128917192781)) (lf 16712114357)) (node (node (lf 9731956877) (lf 1117019160485757030) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025198314593337380) (lf 9150621000632472748108) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332555816989) (lf 101164599672846) (lf 53332555816989) (lf 53332555816989)) (lf 17114783935)) (node (node (lf 33537319477261) (lf 1080977167783411740) (lf 33537319477261) (lf 33537319477261)) (node (lf 103916399665325) (lf 1022418280549646358) (lf 103916399665325) (lf 103916399665325)) (node (lf 66528037642281) (lf 90170288537626) (lf 66528037642281) (lf 66528037642281)) (lf 3211577)) (node (node (lf 127005338443943) (lf 119858310889516) (lf 127005338443943) (lf 127005338443943)) (node (lf 14027399365) (lf 1022418282294476848) (lf 14027399365) (lf 14027399365)) (node (lf 8523751535) (lf 114361557975096) (lf 8523751535) (lf 8523751535)) (lf 3375473))) (node (node (node (lf 1812062219) (lf 112159246352438) (lf 1812062219) (lf 1812062219)) (node (lf 34637770711055) (lf 131955086458956) (lf 34637770711055) (lf 34637770711055)) (node (lf 132506252353681) (lf 738667310877016076) (lf 132506252353681) (lf 132506252353681)) (lf 2040055)) (node (node (lf 10403111059) (lf 11543085084) (lf 10403111059) (lf 10403111059)) (node (lf 34638307581975) (lf 8855473106447699329120) (lf 34638307581975) (lf 34638307581975)) (node (lf 17114554575) (lf 9530212366) (lf 17114554575) (lf 17114554575)) (lf 3326217)) (node (node (lf 34636696870927) (lf 1117024657037197340) (lf 34636696870927) (lf 34636696870927)) (node (lf 34638307647519) (lf 1130506870898262042) (lf 34638307647519) (lf 34638307647519)) (node (lf 9150666052579047833768) (lf 96767761055776) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3342661)) (node (node (lf 7046832169) (lf 112161863598126) (lf 7046832169) (lf 7046832169)) (node (lf 13893197963) (lf 15235219512) (lf 13893197963) (lf 13893197963)) (node (lf 17114718383) (lf 118760007204926) (lf 17114718383) (lf 17114718383)) (lf 3391869)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119852807454727) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745468587) (lf 139650057355316) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323533) (lf 16845930564) (lf 130306155323533) (lf 130306155323533)) (lf 958547)) (node (node (lf 94567664820362) (lf 17046757502) (lf 94567664820362) (lf 94567664820362)) (node (lf 62125695688749) (lf 131956697071716) (lf 62125695688749) (lf 62125695688749)) (node (lf 135254427353238) (lf 6493929531958414721038) (lf 135254427353238) (lf 135254427353238)) (lf 1121530463204868280)) (node (node (lf 5973155865) (lf 139646432886812) (lf 5973155865) (lf 5973155865)) (node (lf 34638710399003) (lf 1022420478901846028) (lf 34638710399003) (lf 34638710399003)) (node (lf 1859779) (lf 96767089967126) (lf 1859779) (lf 1859779)) (lf 3277089)) (node (node (lf 123156108083344) (lf 15301640222) (lf 123156108083344) (lf 123156108083344)) (node (lf 11953940561512800755716) (lf 1022431475360464928) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1859755) (lf 96768029491236) (lf 1859755) (lf 1859755)) (lf 3342681))) (node (node (node (lf 188423) (lf 1105950) (lf 188423) (lf 188423)) (node (lf 90673421238059478307651620) (lf 17046683702) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912858267791) (lf 16846094424) (lf 114912858267791) (lf 114912858267791)) (lf 2056419)) (node (node (lf 927837190347636870) (lf 1035947770123173978) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 3959857203) (lf 9298086866831360507980) (lf 3959857203) (lf 3959857203)) (node (lf 136904298930329) (lf 6789122473134578204686) (lf 136904298930329) (lf 136904298930329)) (lf 114852565098911132447113276)) (node (node (lf 120409073868947) (lf 927853678659469340) (lf 120409073868947) (lf 120409073868947)) (node (lf 9224227823600260169882) (lf 1022420479036063758) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 131407277777063) (lf 114359276273686) (lf 131407277777063) (lf 131407277777063)) (lf 3506479)) (node (node (lf 125906229502117) (lf 1035953265466703902) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436416071) (lf 1022418281623388198) (lf 5436416071) (lf 5436416071)) (node (lf 16175177957) (lf 103365904662576) (lf 16175177957) (lf 16175177957)) (lf 3506533))) (node (node (node (lf 1253521) (lf 11678048302) (lf 1253521) (lf 1253521)) (node (lf 6936768500368374268044) (lf 9298077849736501100602) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 101553901350691461164236816) (lf 6789095450437302304780) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 2007269)) (node (node (lf 10805715085) (lf 1144052852877934716) (lf 10805715085) (lf 10805715085)) (node (lf 103916265447603) (lf 8486484171881704013902) (lf 103916265447603) (lf 103916265447603)) (node (lf 68725987057741) (lf 7674701296663068655630) (lf 68725987057741) (lf 68725987057741)) (lf 3227907)) (node (node (lf 10478164998020239958042) (lf 1117012562409111580) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 103916332548268) (lf 1022435872735952918) (lf 103916332548268) (lf 103916332548268)) (node (lf 136905372803303) (lf 101165404979226) (lf 136905372803303) (lf 136905372803303)) (lf 3359035)) (node (node (lf 1035920284480454790) (lf 136350985551916) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638077641) (lf 1022435874480783408) (lf 15638077641) (lf 15638077641)) (node (lf 7449927727) (lf 107764756545596) (lf 7449927727) (lf 7449927727)) (lf 3482023))) (node (node (node (lf 13624254603) (lf 125353386082358) (lf 13624254603) (lf 13624254603)) (node (lf 105015240155307) (lf 123159127523406) (lf 105015240155307) (lf 105015240155307)) (node (lf 8855446076609906966672) (lf 828739303424589836) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 2039929)) (node (node (lf 1253523) (lf 1116987273641295900) (lf 1253523) (lf 1253523)) (node (lf 1515577) (lf 9298194966416557129828) (lf 1515577) (lf 1515577)) (node (lf 53332555800657) (lf 6789095455934860443670) (lf 53332555800657) (lf 53332555800657)) (lf 3162383)) (node (node (lf 1318945) (lf 11543085086) (lf 1318945) (lf 1318945)) (node (lf 140200551866543) (lf 1022431474957811738) (lf 140200551866543) (lf 140200551866543)) (node (lf 892971) (lf 7674692299359418548256) (lf 892971) (lf 892971)) (lf 3342663)) (node (node (lf 12416524455) (lf 125356003328046) (lf 12416524455) (lf 12416524455)) (node (lf 1679437) (lf 1130512370738184252) (lf 1679437) (lf 1679437)) (node (lf 13577312605488510992464) (lf 114362363281476) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3506557)))) (node (node (node (node (lf 1204363) (lf 126452897726492) (lf 1204363) (lf 1204363)) (node (lf 11745452195) (lf 9372080995515052818484) (lf 11745452195) (lf 11745452195)) (node (lf 8707800064226900869260) (lf 1044959921408114758) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 974899)) (node (node (lf 112161729937549) (lf 1008918475777507404) (lf 112161729937549) (lf 112161729937549)) (node (lf 97318524526761) (lf 131956831289446) (lf 97318524526761) (lf 97318524526761)) (node (lf 1549304248486395928) (lf 7674521152677973508110) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 1007707)) (node (node (lf 14563877015) (lf 1026922976333217820) (lf 14563877015) (lf 14563877015)) (node (lf 94905178115550791936065562) (lf 1022435872064864268) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 107598678076773038304280644) (lf 7010609507207108591638) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3326245)) (node (node (lf 11476967587) (lf 16912449566) (lf 11476967587) (lf 11476967587)) (node (lf 15369609413) (lf 1044959918857977888) (lf 15369609413) (lf 15369609413)) (node (lf 9224444023323630321834) (lf 11006607396) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3473755))) (node (node (node (lf 1237127) (lf 123154362794014) (lf 1237127) (lf 1237127)) (node (lf 97318390292645) (lf 1035953265466703926) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893197967) (lf 15571116136) (lf 13893197967) (lf 13893197967)) (lf 8121131109)) (node (node (lf 3288473615) (lf 1035951068658057312) (lf 3288473615) (lf 3288473615)) (node (lf 12550840499) (lf 9298140910026889052236) (lf 12550840499) (lf 12550840499)) (node (lf 12765696388745191374874) (lf 720654011879129102) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 139105000063164)) (node (node (lf 119859250946194) (lf 1035940071326973980) (lf 119859250946194) (lf 119859250946194)) (node (lf 68723570860085) (lf 1022435872199081998) (lf 68723570860085) (lf 68723570860085)) (node (lf 9076843046387410583718) (lf 6125039693076896153626) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3244337)) (node (node (lf 1026919682631049378) (lf 1144046255204073502) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 5973286981) (lf 1130507971215212582) (lf 5973286981) (lf 5973286981)) (node (lf 16980484325) (lf 108863462883376) (lf 16980484325) (lf 16980484325)) (lf 3457383))) (node (node (node (lf 1646745) (lf 1080959577141149742) (lf 1646745) (lf 1646745)) (node (lf 8707709974640019669132) (lf 9150566947541339553850) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132506252353743) (lf 84671790792716) (lf 132506252353743) (lf 132506252353743)) (lf 8523817079)) (node (node (lf 14027071633) (lf 112155286552604) (lf 14027071633) (lf 14027071633)) (node (lf 103916265447589) (lf 8412724223781565628506) (lf 103916265447589) (lf 103916265447589)) (node (lf 1843419) (lf 107761669537806) (lf 1843419) (lf 1843419)) (lf 3514795)) (node (node (lf 18144022454295) (lf 1144037459110920220) (lf 18144022454295) (lf 18144022454295)) (node (lf 138551150149804) (lf 16845553686) (lf 138551150149804) (lf 138551150149804)) (node (lf 132506789388457) (lf 855768597770256410) (lf 132506789388457) (lf 132506789388457)) (lf 3506491)) (node (node (lf 2751782949) (lf 9298167914032467279916) (lf 2751782949) (lf 2751782949)) (node (lf 6107537483) (lf 15235153968) (lf 6107537483) (lf 6107537483)) (node (lf 16175194343) (lf 118759872987196) (lf 16175194343) (lf 16175194343)) (lf 3375481))) (node (node (node (lf 11476885643) (lf 927843786880041018) (lf 11476885643) (lf 11476885643)) (node (lf 131403519221927) (lf 123159932829786) (lf 131403519221927) (lf 131403519221927)) (node (lf 6107586579) (lf 103363488743436) (lf 6107586579) (lf 6107586579)) (lf 13872496543863466033208)) (node (node (lf 1237015) (lf 837768490630152220) (lf 1237015) (lf 1237015)) (node (lf 66524279136297) (lf 9372063007504822370404) (lf 66524279136297) (lf 66524279136297)) (node (lf 1585320401323098192) (lf 84672461881366) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3227927)) (node (node (lf 53328528793625) (lf 1135002771930857502) (lf 53328528793625) (lf 53328528793625)) (node (lf 139650796044462) (lf 1044959918455324698) (lf 139650796044462) (lf 139650796044462)) (node (lf 614443) (lf 855771896305139744) (lf 614443) (lf 614443)) (lf 3359055)) (node (node (lf 15637749925) (lf 139649654702126) (lf 15637749925) (lf 15637749925)) (node (lf 59929625468997) (lf 1044959920737026108) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507191877809) (lf 118761215164496) (lf 132507191877809) (lf 132507191877809)) (lf 3408255)))) (node (node (node (node (lf 1597587) (lf 139647037456412) (lf 1597587) (lf 1597587)) (node (lf 12550758539) (lf 13690830902) (lf 12550758539) (lf 12550758539)) (node (lf 1695823) (lf 114355853819984) (lf 1695823) (lf 1695823)) (lf 111830139851395718072385586)) (node (node (lf 81604190059559036492267526) (lf 1117004866834595916) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 132503030833321) (lf 136355548954736) (lf 132503030833321) (lf 132503030833321)) (node (lf 1777865) (lf 6493947546356924235790) (lf 1777865) (lf 1777865)) (lf 2056411)) (node (node (lf 12416458905) (lf 14630469660) (lf 12416458905) (lf 12416458905)) (node (lf 103916399648923) (lf 16845471756) (lf 103916399648923) (lf 103916399648923)) (node (lf 9003074085041039229124) (lf 7674701301061115166742) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3260711)) (node (node (lf 55528357437477) (lf 1080976068271767582) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217785703672605851654) (lf 1022418281489170468) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584194637) (lf 103365233573926) (lf 7584194637) (lf 7584194637)) (lf 3375457))) (node (node (node (lf 204817) (lf 136348502523934) (lf 204817) (lf 204817)) (node (lf 103915728511141) (lf 123157785346106) (lf 103915728511141) (lf 103915728511141)) (node (lf 53331750412365) (lf 7010402336126691033100) (lf 53331750412365) (lf 53331750412365)) (lf 7852564533)) (node (node (lf 5435957261) (lf 1080989263955099748) (lf 5435957261) (lf 5435957261)) (node (lf 12550824083) (lf 9298167931624653324364) (lf 12550824083) (lf 12550824083)) (node (lf 14698504347) (lf 7674593210272011567118) (lf 14698504347) (lf 14698504347)) (lf 1720444884832141374)) (node (node (lf 33537319477275) (lf 1144026463994478620) (lf 33537319477275) (lf 33537319477275)) (node (lf 33538661785629) (lf 16845488142) (lf 33538661785629) (lf 33538661785629)) (node (lf 66527500755045) (lf 7305631313796454940698) (lf 66527500755045) (lf 66527500755045)) (lf 3522869)) (node (node (lf 88858040197222780681601030) (lf 102266124582956) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047159881) (lf 124805710577702) (lf 7047159881) (lf 7047159881)) (node (lf 16980484269) (lf 7010609525898806263864) (lf 16980484269) (lf 16980484269)) (lf 3457387))) (node (node (node (lf 1006739467) (lf 918833289090400308) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994343) (lf 9372026955618059157562) (lf 34637904994343) (lf 34637904994343)) (node (lf 132506252353741) (lf 7231844329804901122060) (lf 132506252353741) (lf 132506252353741)) (lf 8523800631)) (node (node (lf 1812127763) (lf 138546786844700) (lf 1812127763) (lf 1812127763)) (node (lf 9002857885867424759972) (lf 8486529217773582450784) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2089185) (lf 114358739402766) (lf 2089185) (lf 2089185)) (lf 3211529)) (node (node (lf 34636831121431) (lf 1135032458745249820) (lf 34636831121431) (lf 34636831121431)) (node (lf 69823216705591) (lf 1022408385213284378) (lf 69823216705591) (lf 69823216705591)) (node (lf 9150666052579048063176) (lf 10335518746) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3178821)) (node (node (lf 3288670245) (lf 11677384750) (lf 3288670245) (lf 3288670245)) (node (lf 14698520779) (lf 1130506872911527992) (lf 14698520779) (lf 14698520779)) (node (lf 17114718439) (lf 891817185998585918) (lf 17114718439) (lf 17114718439)) (lf 3539321))) (node (node (node (lf 42334217805837) (lf 14630838362) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015105872015) (lf 138553095848026) (lf 105015105872015) (lf 105015105872015)) (node (lf 16376332484) (lf 936825694481678348) (lf 16376332484) (lf 16376332484)) (lf 136905641238745)) (node (node (lf 10256632912558071889926) (lf 1080962874132037660) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 136901614280873) (lf 1022395190134030348) (lf 136901614280873) (lf 136901614280873)) (node (lf 15101272225) (lf 7010483406417541988374) (lf 15101272225) (lf 15101272225)) (lf 3473693)) (node (node (lf 87046200935750735069642768) (lf 112155286749214) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13356277955) (lf 1022408385615937568) (lf 13356277955) (lf 13356277955)) (node (lf 2056429) (lf 891800693324169248) (lf 2056429) (lf 2056429)) (lf 3178833)) (node (node (lf 1400875) (lf 102266661453876) (lf 1400875) (lf 1400875)) (node (lf 100344827885064449117683724) (lf 12617474108) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1085498367919587536) (lf 15570108508) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3539327))))))
set_option maxRecDepth 524288 in
private def p22976 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16c736803b0a662224439888515660cec19b8845035e2172559cbf9176614a45f74a5d8c52161c311855b0bfe0f343424a4181ae016a503c2d71802281c3508a40940f2a4c19e892292a70b5c31486a10c46048c6008f170aa62a4c2a98952824718a4311868502461a1a4a9ca07066e290216bc6290c463c44344895305ae04845cd42d792a6188c3148f110d0e156c2ae868905ae29745cd8ab30b22161c3028c2701aa016c72d8035183610ec59f84211149254e31186291e221a1c34482d714ba3c5478c8ad51e3618a431186890d0e153c198869f09562b7c56b85cd0cba3b4c4a94f1b984e13cc61a4ad58ab61574559cc350d3e12ac55984c515aa2b92559c8ad15ae118c2678ab29e33188c3148f111e2f12b43444f1585ae1a7454a48ad915a016a572c8b500b52b5634f869d08b2118c2338ad515ca2ae47568ad69e27126c371c0450dc61e32788c6a105b20d4a786cf0d0dc13c3e1dd810d09ea126c227878b1e1b1f543c04f0b8d420d521a8c5930b0e39b402d803505150b5e31785870d42188c2a982d70c02148411f83509e13048c02d4a5d8d3e2b743508a5d12be04ac5bd81398d3e1a8409bc139002e04da16bc62f0c52191c2a9868705ae1482783c5dd050d3c1618a8eff09793c0e2698f0182ea13e2758c69d0bce3ac277fc7590eba1e6a77ec69d0cd2177c3644e2f8d320d7c760479189f238bc3c84e8d8d3e3a3277dc69b1d193b4676886c89df31e943be4ef7824607e406c805a9c831a6409584cb1c813bd63ae87588f6f1f3c3db4e8f8d320d7c74747f38fe61d3c35ec6950d7a185c1884ef39c6e1f92778c699025a12e2777c0d908e601641544eed9d3e165a3d0c7e90f413bae3f287778fea1dda774c65d0b9a1aea773c0cb01513b962c684c09d431e8c7504ee38c4e0af423f8ee18722008a76fc45308753b761ed84129db70f2c02d4ed98e1e3b5e37180448e931f543a4474d8f3a1d3236dc6db0e493b562d985fe9da73a4435d4ed18c5a0c9a767c5c70d751efe3df85789d7b16d41f28ebc8dab1b543f34e91899a1a5c3f987f70db61b543f287931d2215b43564e978d2e0f5c2d48e969d9b08642cb4ecb872e104a764c7f50f213a8634b84b9096e15c475046c18d2a1b02763c7a109f13b162e886c09d87176c7384ec18cbe1afa3d1c6930fe61fdc36d86d50fca1e4c76046d78dae1e8a3a5c0450e960bf2760c4b9096e15b430786a6854b171c32f86ba85470a9402882a29d7f174c34a865f06d21af275ec5db0b2d0f9e1f383e300453aee34a86a71d731cc475bc6950cba173435e4eb58a1a17841d3866d0a713ace1ed8e989d630dbc3644eaf8a1a14440e647bb8db61eec2bc47998dae1e62756c5a90992389634a8ead0d4e1f9436d87910fe63892756c3d90ba21a54305860f0d7611bc25a4eab8fd21e4a1f5c3eb07d2008a1f0c3e107ba008a237c46f0f253aa600f81349d4f0d2c2df82509d4b09cc1534ea38a7a14b2750c6150d753a7e287851100451dce3e787729d3b1f9c3f487c89d37380c3e34e998b8239c274bc7f70daa1e4c3f986db0fca1324353860f09693a5634a86bc8c93142c32485b70a411cc674587f28db31b643984e93841209a2183c3070af13a4634b84cd096a183c3554e8f856a0c4235dc6950d753a3632586b09d171fd43f2472d8f9e1cb2744c1cb0bc6073a3a5c74b0dc71f14371452f86fe0ea213bc0390a5e09dc0e64e8783d606540da4e8581aa063a741c245011d3a0605d817c9cff03943194e7d856e0c9a73dc5dd012e023c2d9806f0436165a73cc4830c6539de08d805a9ceb06540d94e7387820f0c2094e718d42084c2cb4e6f8bc20f6c2cb4e6d807207bc02d4e6b81c603d2734c1e505f5399e0998135064a399625f85969cc7038c730c11b01e9397e1ef85969cbb12243194e5b80760f1402d4e599b1617b46c24e578d420dd272ac50d0d3a19a43194e538496023a728c0e305b603d2727c08f012217041284e4d863a04ca725c0cf03091c4e3f187129c8f07ac7234a078602154c5034e49823e0632723c039032a073a722c273007207b40e847698fc21da222dc45b00b5390e349874f0eae1b6c36b87e50f3212dc25c860f0ada1aba720c3170c3a12ea71fc0d1012138f634d85b70c921aca71dc6950cbe0dac3614e39879e016a711c69506ca38cc7114e378fea1d3a71ac695056a197c18c8e339c2a1af2718ce1d09ed38be3fa879e88df1b543fb446988d2014c2374e2d887e0f5420047518d2a1d443ab86d50dae1fdc3cc86bb0ae212e2707c5ad1c1d38ae34a83630ba608243608e1506293836283863f0b4e3832714c50b0a3d08be0cd828d045d389e34f83df0981389634a85d107b21aec30a84b49c471a541b281270672081418a4e2187921a1270fc12d06313876701879e9c3706bc70cc50b072e149270bc63d0b560d043544e118d2a049c2698e110db61f94355860b0c221afc1898e158fee384e3f487509c231a543a787f30626185c35f4e0f80fe08ca157c2af062138360d0851a9c1710fc27b47bd8d2a1e443c986db0daa1f943fb86a70ad61aea183c7e90f790c1618380550609382631a85a90d51381e15a83169c0b1a5c09683149c071fd43f94e018dae1ff20c5c07f02a106260c4804f0315158602780550551157e2af80590ac1) (q (ReplayFast.packedGroup 6 0xe7235fc6950d7d14b6284852c8ee31fa43b847a58fd21ea23c1c7f50f651c163fa87048ec71f143b1471f8f8a1c7a3b6c7c50f051d763e2876c8d9f1f54367471d8faa1c7237bc7d50ded1d0e3ae87428e7f1d7439f47298eba1ca2381c75d0e051dd63d287748e0f1e9438347018f4a1c023dcc7cf0f7d1eae3e787cc8f3b1f6c3ec473b8fb61cea3b3c7db0f551d6e3ad87668f1f1d6c3c7476f8eb61dba3b0c79d0f711ce63ce87388e431e7439047158f3a1c52366c7e30d991c663f187608d971f8436546e78fc21c622bcc7c30af11b963e08578808b1b9c02246df8dca011236ec6df00891b4e36e8044801f1b4c00746d18da2003a367c6cf001d1b36366800e8eb31d643ae87ff1d291e4e2e285091d45185e1b2812d0626187434a83150aee185c2b98e950fee1fa43c984bc9d8b1a5476243118d320c4218cc69906310c4e34c8312862f1a6418b46a78d261a9a357c6930d5d1ab634986ac9c131a4c70444b98d2e12e225ec697097912d634b84b4896f1a5c25b44bb8d2e12ea28cc5070a31146e283851a9e3700d478d4ad5806e2b5272bc69d1cad21ae34e886a9dcf00d4773478b8a1a1e2a736c5b31cd9048e34d812284ef07b413b4e8980723a22741c0d11d0514be01d852e9d4f084c7534e7d8d4239f273ac1eb1ce9394e0358e52839700e40e541cd807207320e7c039039d074e01c81d2875300ec1d446c98d3a1b220e8c03903a10cbe350832e89831a7c26046b58d361ad21c1c50f070502ae01a80aa815f00d405745398a1a14e2056c0350159029e01a80a6815300d40544101806e0402290c50b0a41148e28585228a6f143429b45358a1a14d2299c50d0a6514c62868530864f1a8419343298d420ca2195c6a106550cb6350832c9c2f1a4c70b45258a16149235bc69b0d6d1ace34d86b28d631a6c3584ee5806a3c82757c69f1dc9380601c8eae8d971b2c007477d814e01cc03a859680f7163c2c6807b1d3d1b0e34a85d1084a1b0c700877c9e4303342158f1a9e3f083c06680d3050a391c1294f1d8c4a18ac3424f1b80ea02a278cc03500720a1278bc6430aa61a122e7c5cf0cba1b0a78ac3d5087e1092788c6451e2d388666982611b45147e3218e210a3d0fb622f84d707d91a3e333864509421a22346c68d0c421a3a786c121031d3b4e32286329a8335046828163196d3ae6008801302693a2e4cb8a8902ea24aa736c5db08a6181222cc5db08b218123f9cee90fcf380c3d346618a12173c33087f289f713ec3d0c7a10fcd1fce0de852c8e9f1a4c3f946db8db61d3a72dc63b0b461aa634986a89837143460d4e578cc621aa719c6631d611c9e3e78726985f13fc0c646ab8d261aaa157c209055d306e2a786650f15303e11c859697df2fa40dc828d04d12fa62a785d70c011fce3548e8b0fe51dee3e7877a978b1a4c75c86a885830b0431947ad8d3208241ad83108e7b0b1c3d687cf0e792ece2c58604963f1cb43aa472b8fea1caa56bc1d7178129761388279065d21b614d835690d71764364478b8bae14ca377c7cf0f591b8601687e10dde0282314c69d0d4209e41bb44ad930212661b58a1886a31f54370804485af11340c0cf0d0089048e24c86230c522974091855d0b0e12b430282d706a221ac34885eb17361e2c341818115ad21763d587db0fd506065f4810b184e030c06880cb053a2c7c59f805f005a217405086ef0fc21c2478d818090bb1a74350816110b91e2e61386230c521a445cd80c30cde30bc1dd810d09ea11343c087d50f16126a24cc6230c522974091855d0b0e12b430282d706a221ac348854f0bd619bc6138b9b01862ecc3448c2f021a13d46138c2f0776107c31484990f161f543c0844f178a21b424780cb022a016a5e2c3ef075214bc00d8c0f07e638fc58f4bb3894e016c065848110d9211613981cc8d232114348868890e31e1c37ac7e10de91a4608f869090d7168c435868317dd21b66138c1b08422cfa435c591006a161c01d843b006e1a7c34e86290c461a244358b5710da0b945f4486d80722f12435c86b10d21294438886d098a3892256c1230aba29742568bb317de18a43118e770d11302660489bf066e26e2604c33b068227fa5fcc0450dc21f5439b829290cb05fc43286f697df18a45dbc0370076123a5d9ca5d024612b42a7866f008e02c406980d708b22e6c58f8c35185e043431184f1029211fc2978c1b0762126c3c587d510931c340c144ad895a119c22c869f0d3a13aa256c6830bfa1574256805b0b0e00d42c98039050a00dc5f48bdb16ae2cfc5e282e504c2212256bc4ad00b52b5608b8100895f12bc3e9c46700b50d463e9869d0d420d4455447418fb61d023e9cc090d3a395a30fc7db0fa6187a559c7d50f15281e38489538fc21bba439c78b10cb1f54386485d86e630221a8c35114911bae3f186ea908b0484348c0d500b50d461af8a2c8247297431786290b0e188c30085ff0d0e048c0fc80d906a2016c736803b0a661a44464435181b2188c314868702460d42348cc39178a14a460d43518b0e18bc3148e6d0a6607e402d869d0d221a844478873110a173432e885d05360d444228359040a0cec4328e331d1d217634e888f0d4221cc427836306e621940de8bb685af297431786290b0e1a8431182d712a6281c2a986010bfe1a1c29081f901b2) (ReplayFast.packedGroup 6 0x3d5c35d46078c1215ec303504f8b66117c2ff4ee388860f642e4859d098a1a9c3f687e50fde1dec76486d7084a3b8c25c4f4f8f3216747a7504d8c823c3a825c7830fc921261a88848a09315143395047858a1462737c50d1cdd38663fc879d0ce51cd63278e18852302f414880810dd61cd2822ce950ae60c42821c51707fa1dd43d750418a9a1a2a81fc5c70b3e111c2f7503d8a760a342f8503b8b8e195c2a2902d1d29386e2e08e1a9e8f1fec3fc86ef0f3a146433a819b1e8d40e61cb85b905ba149281bc1af0b7609423d2c7a50f911f763ee87f8a06b151428b503382423c12818c63d066e1aa2817ce9b0d753e562dd8f94a05b3a6c2f7467f8aba016a33dc67f0cf618ca074c0e90c6540ae03480c7011e024480080a71f4f0f6c2f48fa6883b03240c24415883a160420a421d857a087419650298a520702813c0c30f02112c20f90008e471dbc39146e78dce06fc12d80a6a04b194429246fd8ede1bf2323c3cf079a016402b83090606191c342502381b211ca810c0d308e13f0e02a8fc2a03f03ec00581bea03b15ec2c484189f4f17047d3501b89da063a370c0670dc140660738ad4a02f033c78642a780b20a9a80ac5810b2a0942809c5bf1f594046203840f0b2d11e623c8632a01f03ac319500d85aa03d2805c1eb039540260a18d76a00f01ac048500580ee04d2388c6e70e21400e37586f0a00301a406380a88d7b1a6480087b90eaa1fec35e50018c26186c7ffce951ffb38541884ffb899213344994ff981aa39227fbc15d020a3fbc06f86f30dee03f27faced7008a1be43b780ff001a0e727f9ca0d13a20ccc52447dd8f3a19d23ebc6370cae19d43ee87d70dde380c28b856b1d293fc642e85168617046c16c830a9fdf019c0504fed8776308a7f5c05706113fa60c881a29fcf09040d94fe5867223e27f1cfe306660cd44734fe3937e0cfc4884fe18c763aea7efc34311cd3f7632f8f9e9fb71b0470e84f89fb3299c21f8a7086530cb47b3832885630d142d586ac833b0ac40ce82ca9faf03240564fd580d604d27e9c19b1c1d3f4603881349f9f031c04b4fcd8ba63a52658c16319613f2e3268349056e3f26359858306593f1e0f18ed69f8b0ca4195862d0b161b227e1c04f054d3f061eb84029f7f3b5c3c6849694bb141c52e4fbd8c821a127ddc5bf06961aca175c2ad05d53ee6100826a9f6f195c7cf4fb58ca618ca7d9c5e10cda0e9c2984fb1834218fc28c47c186d61f027d7c36d1f5d0abe19b82ae9f5f174c3604fad8c9a1aca3edceed0fb61aca7d5c6410d111f561b082090fa93ea610782549f4f083c2cb4fa5825a0c5a7d1c31f0c653e860ba89268e930f5c778473787ce165a17ec7370e920bf2799c6511e653e7e35387310d7d3e0e19e812b1f053e7633686329f3701a40114f498c7a3d2271dc5d11c753e663de8ea09f2f04440804f95835e14827c9c2b70651297e1ae8a5e9f2304a43d186be94bb175452e4e1b8c9e386a7c7c3430c7a1aaa33bc79d0ced09ae04e85d504d53e362b786a69db33b640be4f8b86a21bca7c4c6351e513e1e1ec809d0baa10927c2c2b506253e0e72183128fb715ec2c187da9ddb188431386c90b160c9a192c131025e0c947764f8180a606327bfc39108fd3df602784729ef7049c1894f79863a04da7bbc11302013dae2e88ec5087e3dac78a4f75835e3dce2dd85249ee317a42cb47d986ca1f627b7ce27026221127b6c213064d3dae0b084f89ed30adc3194f6784320de27b2c5a30c761a9a7b1c073015d3d861098e7c9ebf01b404741a9835209427aec4cb09713d6e0c48d789eb312443394f578e621aa2769c4cf1e5210fc76987ee9eab0274663421b82ae349a052c21b014a0a1a7a9c39908fd3d460f881ca9e9f1fbc3534f4d9cfe3d2e16880f49e930d0c357455987161d6c022451f8ab2147a7a3c2ef05bd3d1603880a69e87039c7a0c11502013cfe0fe85629e7b18dc29f86749e7708641934f3980e202ba79bce7f01e93cd66c58d870ce235aa799c1af05bd3cc61cb847e9e5f1bd43694e358cce0154253868d1c6a1a22796c397093a193c23f4ecb8b723b2a773c0711dcd3cae03880a8831705d40c54f29899e3c9e2d486a69e4b16e432783971c513c861048f209e4716dc77d4f21867a1abc77983149e3f03340564f0f8b7a1ac2782c0d7030d3b8e0ac84f89da71b5c27b4ed19976057c64d4ec183f6158a751c3d90969394607381009c9b1b7c39c82949c8316a42678eba9c6b190c2b14e1f84120c62708c1fb0acd381e06580ac94bb08043dc46cb8d961b4a422c2bf1dc51fd634c8f048efb00d43be47e985323c7a1f6c42907d912be23284ae8fc70f5c720451f8a16147a3f0c0c31e1d1f6e34e8ed08fb30cf470847d58d32387a3e7c35f1c69173e34a85ce8f9b1a7c76947c58d422972157c699055d1f0e01c88448f831a5476047bf823639423d9c06b1c990c5634c83148a2f141c28b452b8a1214aa0d2c0270349069e01381a68347009c0d1438b80520e2a1c6c029071902160128084810300940404083804a020a043c025010d03fe01780fe81fb00bc07e40fb805e03ea04fc02d013d028e01680a2814300b405041c1806207020e1c031038506fe01881be838b00c40e2438f80520e3a3d4c6991c0d0e7e019839e874300cc1d0439d8066))) (q (ReplayFast.packedGroup 6 0x3847cb50398ca240e27c1c4cd1f0538d602b8e3486230ad418850578b8e415a891c3bf2291044e01b8112a1cf02e48734235817a08d21cfc3b9073d42e608480fc87d30fa48915029821a42e27f2c1dd20510cce1998fe49ff713147fd4fdf86823f7a79ec6591e793fd60fb8ff49e3f10cc78f512b83ee4542858c3cf227940d61a4912a9fd3075c7f44fe78b3640d2798c1f31fcd1f0e3278f308e6707b43e14293816e0a4c8588732a1c301a487040ab819602aa837c02d20dd430606390c09eeb19447ba513b8b7a1ada091c57f024514be1e0852e8eb30d7c3ac8e8e862308141af83109fff0aec89d4fa985363ea2237c4b908de3a522b5c56b0ade3ffa784c1f91e11456e2f18534a27313bc89c515981a6025a291c64f0a4544162de86b29feb0f2c88245378cda14da001cff50006000437c80fea2af00bc0848350834b077428a81910349455606684331e55454e2f4843aa2a314740da514f83d245360878350a29716d43015149821e19c424d514781a2447a8a2c70b02f9437e0ac90dea28715ec2c582509c7307ec71c514180f201dc2cb513f81ae11ca89ec5fd1c214426069910881130224011513b8572008a805c195201529062d985968227044c5205139876a0fc43b1c763071544de335886a9ed31a847b4513581961df2899c3d507f944c61e183a8a25f04640c2512d88fe194c73542898b623bea140c2890b160a02895ce7d0c9a160c3594f858fee384c7c25119a232104a894c33b12291c1e15e802282d71c1c0b551278cbe2432892c0c91e551c1e38387fca247006c00f813309814486067911f80d6023a88ec5b303f617f476d8412a23718d430447cf84121f3a88cc5c1011e105288bc05f222d1cd62dc8734a22f02cc041511580aa01440c25113a0220242888c37d075a0e2a887c013023a0f3402d50e780ce439a76cc1051db144360b390e6a21714040c35109881a0242883d01b20e909663378304849f093c2c18258a20b14742b247638ec61252881c06101052196082815710ca03f23a6c74d0df544062a985af0c0143fe3858182a1fb0fc41c550f980d2031c04847198dd61c6487c50fb9086016a87cc3f902920e2c0048082a1ef004c02d50f58022016a879c3f901050b3e0278051059e0c0a76cc02f02ae3b6256ac0e915a90e061c08398a1e300cc1be8558a1df07f42b250ed85b23982875c2d91cc543a6036806f0b2d41ae0f5906aa1cf1084050491782c63fba47dc91711f60cdc4af439f86fa14a41cf50e5848e0a8a871c64b0d694386063808ea027033c02d442b885610d42cb476b8e321daa13ec34d202509c6138827d0b2d08d61138084845b08b42b7823490e705fc43984949f8f1b7c17dc74d05f53c6e0138109005e0efc7e3475d886e3c6a1cec1e105c60bea0d3c1d70322069a001c75d1dae000c1ce40ab80e609c40554e3981b238e286fc067013d38fe1288e3f04ad43760388e9ea1b714f44924ff7816a3fda256c4ad149628bc86cc35d133112b6256835f06ca25f286bc0b516694356285850d15222a3c865c54315192b1e29e8ac695af432c56b8ba88017002c0d150d3818e01a405350d18b7e1ada867c0c5016e2cd2866c0d512cd063e067818e9fd7143428581fd1fd61592184c11b0611432e0f181dd1739432605d80c3162924de49b853f1269431e0088047012107d616d81f4a18b07e418450c3806200b459450c180d202aa85fd0bf17a607645e050bf83ce07745d650bd8bfa3cfa85dc26116752f462f68bd0a077166c81d50b9820a41c45a750b78e021d5a85ac53d153d21c607e887109292a6629e8a9892b3150c2a28958a1671e3424d49659cd60124841495b92b62592838c11120e142c64a9809ea15f0bd448250ad8b7e3bea0fac50b0a2207d2573cbe50ce230a2570cae115be15145734ae18a7e150c57050ab85ea288a854c413002e02425c5c5151715256e286895b0a862492853c10501f94296019802f169539360608e4ca147189423f49638c561434287848f085a0ea24adc50b0a1a258c29f895a9f433e844c950a18a1a14440e7509fa13e13d42798c28a13f30842788c1ca13b142c28881f70369426e2199000a1331bac0404c2d985a309427a8b98a12f0f1c1cc509585ca2d0a4b3c119031d2596285850d11ff25744b3853d12c90e3e022875b071d23f6285850d11fe23f429e88faa1270f1c069840d08e50c4e3fb8e1306254246285850d009a012c2b1508f98622e5c0a0908516ee0124735508da11a2e4c58c813d20c22dca846d08d160a05048308b02a11b05240a1906116b1421661881412109422e069846a83eb07d40da508985361802843c6250d6142165bb8c3102922c6c841c0e3210301ac74f507f8a16143402b80550ac541f61ec84b8a0f70f3c2fe907981b211c283bc5c70cae3a527cac6511f2941be017906f193541d63718494a0e715ec2c18286a0e3038407a506f8066122c66d47638ec61e32836c1ef039d41ae0ca81b0a0d3192c7874f5181a2023a29cc5391ea214c2833c52503ee38a2831d0631c4d41962e08256a0c70adc7b79061823a39aa81ac6372069105e06880d9082d417e2d9846320bb033c20c505b8bf617dc2cb505981aa3c3233bc6770ff1415e32f8e94a0ab19047dd50538a1a19b47da50518b623eb61a48fac8c13) (q (ReplayFast.packedGroup 6 0x27d40ff856f0ae61e2c54986370fee384c49591e313a20e4c30b87cf13ea29fc44382b50cb60d7c23787f90e8247fc18987fb0f56482418c81ff0ade15cc3c58a9315121274105820d0aea194c16186ef0d3206e430f82f708ea11dc36887150346146c54dc38508fd1e2e81e903705362a821c9c39309ae2a221c9c4ed0d723d6a10ac1af1eea16ec70d83931e663bcc15d8fff07d608548bd84c083731e743a0865b05d219d40dc853b1f2a2a4c79e915f15361e2c5505209856a283449582f50c723f32903c37f0731371e6e48dc709e635aa844c5b50bba4222902c5db0875480e22185f2a08b171c2f741ad841e177478c85c104a206b412a808d23e21244339853b208a452a900d0f90bba180c14280d31c8e024428690e8a08b11748224f598c9e3c941cb853b1eb211fa39bc5db0e6d40ee83b87f90f3a40ec277904890e3042443851ff806200bc17651998bde46641ff503d9f2a40f481b51f18ca611fc1ca90449f9b1fe439d8335059112ce15a86991f9a1f3c3fd84b30ff144ae0ca912a8967187c25991f0a3fb16a42648f9ea3b308248f883d323b147ee19d8e8ea3ef1e748f551f18d32174c10487b8a29f193435a47518c72453a237c12b098e1d4423751eb9fce41241c2849108fd35de6bb814d029631726bbcd77028e31e2824c6372091474631b91ea88df0c642b9857708dd4116079805a8a3318dc2d285188c2f474449543138626185c27686b906623a3c7adc35f061a0dd47458f5a8feb10fc26891f71c59185e18983311d1e2a24198835f1d1e0c4c82284d914fe265c30b8e150fe947460958a7ea08b0c4c19882b50cb63a3c1988a73125647444cb4e8f8cb618d42b54313862618dc8f88e8f069a3c8c4e54e8fa3e20c4c31c91fa86270cc41af82b50cb6411439d831305ea0b22189c33123e247ec1a688e70cb638bc3fb8e131d1e15cc18951fba15a26e28fbc13d09f147c619883111dea1ffc7174313856a1d64189820512dd1f4e10291f68ad70ad41af856b0d5247c43e951f9841e0a128fbc5c70eb147d62c085890c0114ce87c8284848719b42f18532846f08dc12185968a6b175c29a47cf8ba61f3a8f9c39b08453ee61478fb885d70bd417547d38ad61f4a8f8c7e50ae638dc7474325897e0c927cec50d1f3947be09589a48a63175c336854b0a6147b615a8318a39b175c8e647a58a8a1e928f5c5450449479e2bd91e6a3d3167435351e7a03a106c1e38470a3cb0e8c1c14fcd86d23f328f1c339062147661af82b5098204948ec86bea3c308143ac51dfa1f2094a8eed00122aa10628e6c5af2399476e1e7846aa3b3385418c51d7837a14b28eac6571d9d474e286855f186d47462e88312a39f45040994313824e0d941898e94a39b152c30047bb8baa0f543dd46f987b21be28e5c58b04a947262da8252a38f16ac88d51c58ba21aea8e1c5b504a92b7e2a28adea38313a453751bf819202a28decdd71bb619c46e051bb812a45ac03784c0a37319ac31951b78b621ac2686c19b058d330e6b18d0d02ba330a8dac3051b9146ce3f78f26a33b114c8ce917e839b07ac0e651b18b8e16743e950458ea61fe482251af8b8e446a766c5dd1d99021602f80b3010945462ee9150a35b1a742f38ecc854f014c15351ab8c9a3c3a8d4c3210b2d45fe2d9845322fd14e66688d2302ba35da1d2c3a50a71469e1a58f6c9e770dbc79d45df8bbe14c28d2c5b323470f7c20c51a18ee60ff2117c6510b5e180c1178520a33f17741bc519da1c210ea8cdd0e901290cae197832b056e0d5a3f1c6430fc5466629d83851c51465e33285308e3f189c316868a8df317543dc46598b2a094a0dfc1bf0e3e1be2296c5c50a86196429645718ae210028caca0702fd0b062e485f08043007c01082c0a327110489951918b4e145a8c7c5c9230946362f483e50b2d04ee035813aa317030c432518980ae01542b44dad9b5a35c463a51878b3615142f75185888217ba3d2cfe70f4a17ba8c1c6990f2a1e6c30f8ef50aea0c628c0c45122ff0f6c20c4e5f8b66397a3c5c66d0f153d8603f85ad0461024e06880929ad30ab41644d4d84260adc1a3832c95f70d1c7b044118a8a2bea204c4090822165a637cd4d1ad204f4637517d89ae04d28bdce3f00d6095a6b8c0d1012d34666658d7102ba3462754c01b1d5145e6029805703090e9601d83a5004545de069911ea2eb03540c242a983f60aa2578c54315e145ce03c806b083145c606c82a8a2df0c7c260516da0ce159c71447e38a4a419c0d8457987ae15e43dc8ef50f2e1f8a8b5c06b012945a63dd87c6842316d430241a9842206a2112c6ef0f56146411285f0a2cf14ec1778674a2cb168c31d8518a2c7170420d4e9987be3a62230c30905bd116e230845a9d4313340948ea0a2c3084c128515f8a8a1f7483b515d8b6221ac31086b2983714fc3304bef97de306a8a8c20f0b6a165a3fac12d0d821afc2b985710c2a1fd2818c6a90e621f02761c5b507ca3b0a0b5c5d3013a05ac74a4f578032007409a4ef38032084471f47d39eae3a52232c4650fa50abe8188ef3055d453e17a865b0ce919fe2ad867e800700bc00143258d420c923b1c3b70ec543c61d690f0831713440c547598cbe1d628a4c3bf229d219606f8864873b04141ce510d8172443288dc65722351c6605d8718a27b) (ReplayFast.packedGroup 6 0x2a742a191d70f9e3e9c4fb422f89a613341638a8a841b0544551859d0c6a1a9c3f5879d0e761fb43d58151154617240c58a4b05ae274c109859d041a08bc3a88331141e40f413442d7868a08ba164c2191ee108be0a88aa30b3a18d435487eb0f3a055432d822f0ce612443e18269952a1fac3ce8151154605541178751141e194c32d87ed04631bbc8fb422f8a763c94105415582a22a8c2ce863514d6135479387ed0ee61c9c3d581551516111c11789d3068a01fc2008405046215dc1c2853b0416383c0cd8522845f08bc535415582aa29aa118c5710bdd05562768151154618d426a8f270fda1c9c3b9859d111a222c717822f13a60d1403f840308020e14224844502aa14ec10585ed0a46066c11641558c6a135479387ef0e021fac3ce865b0ce619d40aa82f720e908be31a84d51e4e1fac3ce873b0fda1bbc0c58a4b0cb608343a88675141e0bbc15b8653068e0b7c799819b0a322a52106c1510c6a14ec1058a930b76193c2838a0f0a420ab41a18d0c82a3062c52586a1041a0adc0a890531539080e15b86a120a5067e3cc91b282a308c4106818b1496149c0a889d3068e35342da821322f6066c0d78e47152a14cc29f916513ee1e9c3c18c1a82a308c453584d50b520b24276818b149608342f58635111e2234445865b068a01fc35787ed0fd61fbc37787730e4e1edc3ce8701082e29d422b85db045e27dc1018a950a7e45940cf91910712136454083d70802055416b80c304d205420aac65b05f219e408681548407086403f85eb0d42142c2d786510f5a0f4c2018401070a0ed48128e29033606ac29d822d1c1e1cdc0628573040e080c06e844d0a561e041be86ce882f08c453584d50c6a16a41a286af0fda1dcc03f83d508060e14164820d0ca6105624e847e84d304a44cc42318ea618d4337818b149608c4164422f8402306c3308a950a7608ba118c9d3068a16ac22f86930d4610542c585c30bb617742eb8a7513ee2a741008509037a407411886070a7619843da830707b20b1a118c07d04020a348a3823106561c941ac872b04d110564e983450b5616cc22f86a1111e413c302853b082e0a7423a858d1cf6217435787ed0dde10541c2839714b911d62d9845f0c0a0a7482781fb0f5a1434285856500ae11d220bc1fb0a76274c1a285ab0b661a4c4fb82a101a2217435787ed0dde1edc3ef86610b2a2a7420b854b070a29768c88a9490bb133420c83df15011f7e29d85b30f6e198454e850d1cde152c2cb8a75152a0f4c52e47538b660b2422f820d0316292c57d87530c0a0a6c1bc47538316292c8cf8afa88ef459442e8f6485932a2c2698a8b031226640ba8d88841b19bc1828507041a2a2c2698dc8841b083426682c789ae2a02106ca0f06860ab42838635041a29ac2d486af0fd61cec164420d86860ab4164873b0fd63d242d18f2d1529062e0d1892d03162aa419e8635041a2a8c2ce87530d5108360d1892d03162aa431a8af313a60cf415a830d0cb619bc70983050a0e283c1a9820d17ba2f7c4fb9151053640540cd82c70e761cfc3f587df1cb6382433a84771529384e0d1892d03162aa431a8af313a60cf43a98e5b1c122a5470d8a6a95e70cf42d586a90fca38dc7094a938a763e5410547538fca38dc549418b834624b457989d306721d4c545906914d6062c4cc4e2f87ae0f5454084d914e91d4e0d182891546192c496830d0cb62bcc4e98339040a384c3aa87530dde1dcc39387ab23ee2a542db8e3d069e38bc29d8e5f207229aa72fc5a100fe383c0cd8525070a397c54084d9231e29d272fc4cb1f8138be79286491fa629aa709c33915252bce0d182891546192c15a865b0b7e09f435b8507141e0cc431c8af30eaa1d4c377873b0f3a47dc1638751152a066c29d864895e7068c2df86b7066224b4549c3131331221e2ee820f0536221a299c5dd041e0a6c2998254910f477c14244778a763c9453542af8b6611da106c35b034618d432d8887141e083415787530b4616a43ce8a951eb229aa443c337141d1f3e28591d28f5b1a8476647958d3e46323c5c69f1cbd1cf6033910c8e5f005483146d18d3e3e72326c5a71f61187e31b8f468c2f169c7d881a10e79177e2d986008aeb152c792456f8a7e2bca28dc35b12e1141e17a8a0e896719a42ef447788be181218bc7950f36187c77a8575062d11d62d985ff223a1812213c057084d0c661ae83188317049c18990b7031511be3d58310884f013c236439382ea35e2189c2b506ba3dea188c5c9088617ba10ac4271df21cba106c2b50f59082e54a8545154507fe2e48443230d06e62c086b68347068c71741ad90ba1a9a0d1c1ad03461fdc7098313037218dc71e89cb23c6248a0dcc1a30372193418986b4837306b43fb8e1303fe239c0dc89b883ff0ccc18841b9856a0bd47e641ad862643440d1c1a31d1e47ec19e88e703463a3c19b833d0c6a1fe43ce87fb0dde0c4c1af865b11f2194c0dc89230a0e168c8fb892703fe247c8fe84b3123623cc14d81ac83ff3a3c19e865b0ff20d7c189879d066e23e40dc89230ca61fec37791f7124e16d431a85070b461a7c8ec88f3041e0a6c1288255035a066c900853b22c906e640386351c3606e448d91fd123d06e67ca91670429068e3fb8e131256478c4e892090ff61eac189835f056a0e4c30b87cf0632)))) (q (q (ReplayFast.packedGroup 6 0x2ddc179802d06ae061476f8a9d152a08845ac8541111639325b4cbb116d209fc5fe4bb18a22143c03880e300452cbe2c2858f05060bc46024a158b0a15f430082af213a0bc44434a1384d227da154cee30551218e2be908685e3143428881f1039d066e1348c0703360bc45f545c5941e3bdc54a42f18b8a0bc412b8bdd0c62142c28685110c4a00bc17281071762073c0e9827f1c8a391c0ea81f1165e2f2416f8bf7016e218c5098a150a822fe2178c25717ba143428882c305e23d6c5d881cf03a609fc722805503e22cbc5e48bf71eba2d247b88e6b16c93dc603381631dbe0a4a7aec0e102013d6e12b8bdd05ca171689e8b488337066c2e290ad141e274c19f892c8b8b283c55483431259066e603826904ae163c318850b0afa144431282df033627dc54a8f1d0a761ed48568aa90b463dc48b282550e4e1d9c1468aa30f9617142f84f1d8c560c0412b862509421a2a5fecb5f16820b945b14bb5a12a2dfa134c50d0a22096c0e9826906f22ed257ec4ab1e3915be2b78c3695f344f42474af195fa2a8a2adcbfd1719095e2ad847b0ab6095c61b8f1d0ade3d74184456f95e2142c2868a9f0ade2be2616c1f90b1a15f420c80d11ced0ef661683bf077a3072616cfed1855301e2868a9c97fb2dfc2948b9697572eac61b4bb78a1a14448364bab978614a460c455b83ea156a553cc37181a14545d5472597162e5a2adc2570a1630dc6068bab0a2a2a52180c151154d095e0fe830120fe0c0c2ad82db04ad191e52587251551095e312857d0d662ff42c7857d15523dc44968257068a274a2adc30103fa41fc5ef43019fd61a0c18084678c562eda180c4671fd6156c0fe862b0c4a1a442338feb0c8e0c04341850484d309a451744679fd6156c180868303fa16142be860508ce30b214ec5850b1e15f414e8285019a1812180c3011515191e285850d079e42f2180c3010b1e1614286851103fa073c3238c070bfa0a140668feb0ab61a0c616c963022a43dc7a04c078c8e3fac3418c2d1ff23d6a323cfeb0d061434315850b1e7e3b8c3238e4918590c065458feb0d06143428881fd039e142c08d8303180e27dc1808c2d17860f3c12f8f3f0bfa2f5a7d8ca4b06b628ba603c379180d0c062c2850b0afa14347d88f3f0602181406b8e488603142c2868f3f1fd60c0406a888f0cfd3ec60298e489f5343d40474fa587a23dea7cec1fd1c5d3dee0fd874e9d1f142c2888e8e9ee3223c2c7863121060cb43928a4a9ebb1614285850f00b207e42ef83989eb716142be86049e932c145c0822716f93d1e5ae8b61044e2c0a162cb7d17060b145c24f3d87a21d3a799c05300a21d3a586cbc7173e089c5864f27881a0e6278bc4cf0d593c0e0ba892c97172e2c5be4a158a161434509853d142906b60d6851697a32f446184ef78342274a779c1f11c013b8e285850d00a601442b14af18a1a2bc276fc50b0a1a2a5429e8a9c95fb27dc14789d295ef18ac28686250d0e30dc578caf10a8a14f457e4af18a1614345788af69dab17b45eb4ecd8a16144411f8e8f83e606ca737c68907a23b02605cba1182e14546054e5f81ce43725e0d0bb178138de1e684709c5f0f3c3a744639c4e0f7c2d984130836118c88f4e139c2635140a18c649c2705040a48c569c1f27ac14789c69c0b36246fe84f51bf537de0a48c769a1b13cc2788df6983712843424bdf85b20c0a58fc5db007600d41ed8ede889b1744226446f8b463ba429e846f0ff52bd60ae8d7f0842360a579c42119312a4e2ed8581085217fa53ac54f232d05ae1b6816a94bb024404b85b521d128662df86b2936b10fc2678dfa911b0f5c7ae485d860a37123efc4c91e4d09ae104826b163e38123eecef50fe21ab218ac20906291d3e286850b0ac918463a787dd0c223ff23eece950c161d3a3eac35f20ad1aa62ce86a88f6b07dc0d947a79a36057466647839eae06da3aac5a31fc11d4e34f86328d97151429f8a968cf3331c68a815d1ad518760ba891e897b1a6425e438787120e1c36544b7825a3e9430e84b6897b04b41ec86790eaa1e5c3ea861d09791bfe2e486fe8e570f141d447278b6a3ea2392c33d12591c76269871d1e0505460a88a2e8e3b1e847b2470186c60da450c46ff8a8a461237cc07f190d1b3e1b6836911a11b0607181328ae7174c2b9431586c20c5233cc2090df119ce8c184bc8cc316d48a186048ca31dcc37f46178a7a26d22e5c65f145515ce1b186c08ae3171c360456ba3e612ca2a5c65f0ad508562e5809d1f72110c10a45338bba1e2a296c59d0a5a412c353452b8cae1f748ea45278a8614f457a45238956147e32286888a33199c34545098862165a283c63d1dc511d62d7855322023c5c28f85ff1dee1a1a22bc229190d113632b86ba888b13147b244178c1e1a9a202c6f70e3a407a201c05f013d0f4e122914685f3190435842ad823239aa117c2bf065d082e1ed8453082505460a88aa90316292c1178507141e0ab4144820a85ef142c73c87c2841724b41058f2315290bbe04a916b043e0cb216bc095012e005c163c04f01e909a60de8a9c841718dc289820b04d2274c1a590d084d30cfc30b422f8692438a106c3791cf905460a8892c82ab114c2ed8ed482a318d40c58a4b0d4219bc0a88aa30b3a055416b89d30426170411786a7041a1fb453a87b71cde) (q (ReplayFast.packedGroup 6 0x189422f85030abe3cfc3444235879616142c6858f08762c54405812111ea08d480944978796125a157c3cb04b63bcc1578bbb04c2125c5e642af84b63bcc1e58a95125e0abc0128b0904c22c2a497c50b0a1a2522157c92f01ae096c779850f0a160f2c1cc802d175a0abc5d781e514a22aa45de42af81ae1614285850d023e3cfc157818c925f035c285850f07960e640168261125e117c2fe8a9d1c922f1a54ec1db14a23c345e74a5187624532497c50b079618ac28686250abe3cfc23d86888dd3142c286850f171e0f1c54a8399160a0fbc012805f0166020c37686e912a6028c12d892f1de62dfc1308b81129317f4760492f972e24bc23d8b90925f0ecc0169149170607d45be81e322ae44f45a143c980f60f2239ec92f012e13248568948879316341cd8585013210f421d891c846b07c4142407b813230342c2858d0a16143411a807b16b20f2454a8b8f01722e4c2608145170a11ec5c884ef07762a741f786e108762e34210844b0efe254c873873d024e04a41348a5115962b3456790710692137c0b68ad30b4618ec5e246e181720264286852f083e112c245877f04d21b8254eca95171e02642c2858d0a16143c1cc80530782025c21d8b8d215a2a721e4cb59160a050c5c9407b846a3034555807a822730dc76a8c2480f702642868aad0a5e0484089804d07560f1c1e4807b01ba03847c084ed0afa163420c86250d622adc619814316022c5c0b18870956f16342608b6d16de2dcc54ec4211539044e2c6850b0afa143c1cc841901ae044c554c5031e19044e2be858d0a16143c1cc841901ae04842868aad0a5e00b404c81130096075403d80dd01c22aa45b88b0316da2d041d88025016604248834aa981ae2aa40a18b0116262c5c0b183b1203621c2554c02d182a2c646148b51004a02cc1d8816302123cbc85c41138afa1634285850f0732106408989628243142c287805700aa0124027812115520e62556c0990b0a1634285850f155e10ec1e380d707322adc0908aac956f16342c28099155e10ec2808f04955f1634285857d0a1e0f041cc842d08312ab602a8049155347c45544aab819e44ba554c395023243dc07a4a9d953a2abc2668aaa953b132c26a8ad2952b142c28783c71e4d06b631d85a3035928be01b80e721011a4627e9032892f18ac31281fb1ef61a440249174846b0264606862b0b0a1634285857d0a1e189423d80e3046a125c5c88b93171e119c74f908322e62c141cc814d07ea0f2c1e08b85172e10ec5c690eb08422e0c34586711559125e2c6850b0afa143c08c91790732392c20c423588f6142c286850f078e0e642068a2f0a5e0fbc016862b152a19fc5c88b0517262e34247802500be02cc0a683b120e22e1416e90eb16fa2e0c0f0810f06a20114376878f046a125c5c0867120f62e5a54ac501173128be23d842d01c618ac7cb848e942b400c04048af915e22dc26288c8942700d47cd4a0f9e3642ca4e9c50b0a1a2b82481c0e11d3d21b67fd890310d924de285850d126d24c627981491265240e26384cb157d21b67fd892a8f8b0c3c17389028e0b03c474f46af92a2133c498468389a2134c55b467f82323c122e2c035176115be0f682751c01157608f91748a8307f43418e2e895f01a4741422b84563fa2193c35f13c90bc605a80c116550a760f88e2e850714fc85a42698e0a095e0ab8159164105b62a0816d06b209a44fb8257053a28bc2c2858f0c620a0c4cc835d14960c9c43684ae855300d401c828a84d328bc134816c84af28bc0b6825704d30d9c4cc425793ee05b41ac85850b1e143412b8e4705063a3c14d84ae84af28bc0b6835904ae2bec86c8a4a84af095c318862505be0a740b683590b0a163c134803905e60a1c5d8832f06a909a612b86310c4a0b7c14e816d06b216142c78283051600d4134429d945e05b41ac82570c5616142c78625215a1574525835b111e0c044fb868705e20a0c14582a901960a722aec511215a142c0b68359206a06dc3128a2f04ae18ac18085c50d0e14ec5cf8ba905c20bc45ce429d8c5618942ae426997621f141aa416d945e0c0413489f702da223c25782f3053a18ac31282570abb1a1c344811d0cfd12be12b850b0a1a12bc2af856e895f18ac285850d0c4a39bc34342f38a1a14440f681ce83372ed45c1416d94262aa4597837514262aa459782f30b1e161478c819b063a283c4cc8347125a274c0b684af0d5e16142c7850b0a220bc43da8ee320fe0a140c290e1227a2a747a3416d925a28542858a950c76284c2c7858513322aa4545818902ea2e5c1788285013205b2257c30104ae18ac2c2857d0c4a1abc34486050aba12ba554c53b0d5d2a767a48157027a2c0250ac8631551222e064912e8e0b2d0c0b18b248d5f095c31585850afa189434386010add0bce2c7858514260bcc142854185e23c72179c50b152a0b0c431819b142615041ab827f013218fc179888b02db0624431819b0662095c4cc8aa9125a2a2c2d184d302ea1abc5c18b7f0fca0b94382816c91170b0c50a8aa285e70b0c431819b05e60d5c09282570b1e15f457b909d04a643e44cc892d0252389c540454185e6049416188630336163c318832f06a50bce161858f0b0a284c78c88630336095c285850d0a2241c45b48285039e0bc4028805503aa39ac5b18b2316c2) (ReplayFast.packedGroup 6 0x1c160fc90a08dc707e4286851116ee2dc45ae810d03c61b840e78b5e8dc3009c37142ff839a07d46068a9501120ef403d909f0a1a14443708b7716e22d744ad810d004e078c17f81cf16be1b8e01888488dc307340fa8103181a2a54044807b213e143428885ff12b619bc17f81cf15ae1b8c37489430e0a00d401586e08dd300dc48146e395ae303454a807b002e01a486186e10202250a370c3bd10062cdc59380271e2517fe6068a95077a01ec288850f18561ba4086803701c2200c0118069167507366068a9501120ef403d909f0c56142c28685110a1e189434588f50f0217fc37089d312b600dc0708b77004601a459d87a51006096c7988bd3039a2f02370c07b11ea303454a83bd0b0a18c4285857d0a2218942f586031e620b7c741824500d235c41f787850f0e228a2ffc7810112303454a807b0b0a18c4285857d0a2218942ff85eb0c063cc416f8e83048a00446b8908507de1ce43c2814118421f8461445ff8f0201ec47a8c0d152a02241de85ff028204fc6108c3117ca2fcc37081e905ba3a0c1228ba700d20a8c0138b3904b600b47c590de8bff1e0403d88f50c560224312868b181a2a541de909f16ee2dc45b78b7316c617fc0a581e9153e2d942f682dd16c22d74741802700d22c8c01686e322451e0603d88f50c560224312868b0206303454a83bd213e142c288907101ea25244e98781141e06dc1258a2f96e6052c5b24949802e2a542c2858f0a1615f4288860312923a0c7988f51072a38fa507c07b11ea303454a8089077a427c28585110f02050409f81b704962fca4e9c95b0dd1252600b80130b0a15f43018f5101a20a7c02d46e98dd201ea081cc0d152a02241de807b213e142c288850f00ae0154024804f02060e648f880ef07de41c47308965036a008c03487810f0e2ddc451c80316751e1e31586250d160ef403d895b0bd61e144018b35166e2cb433887e08f0b2dc45b785ff0fc11e0603d816f211e1ce43bf814116e22d745078b408eff30a45d38a0f16a11ce62ff814115cd0226606862b0796022402a811b1e221d3a044c50b0a1e30341e5839907de01ec54a909f0a1a1ce40868089007614bc841841f08be30845b7814110ca122c5a6445f87761e04225408980f61ce4086850b0a1e30341e5839907de2a5484f8089182230541dd877f009607540f881f721062ee45d08b6d0062009c0a0884881131ce4285850f181a0f2c1cc83ef00f62a5484f862b0112117c3bf8b6f145e123a22fc3b10066043402581d503ee420c5ae802720e9022639c83b1006601ec086850b0a1e30341e5839907de2a5484f8089028204fc6108bf308be2e9c013877f03aa41d23bfc50b0a1a1d3c2b1866f0bd61f82044c125076200cc03d810d0a16143c60683cb07320fbc54a850d0a221dfc3c2874f0ac619bc2f58949006e03840448eda8f0b07540fb878517451dfe1d8807b021a142c2878c0d07960e641f7877f0bd6113c3c0c781156612523bfc3b100660434285850d0ac6157c0ea81f70cde126c3c3878d1566254c76b902713a6009c59347398a16143c60683cb073201ec54a909f02de143460e8c291146420c5b881410efe304c01983af0e72158c79f81d503ee23d45d28785804e21223bfc07b18520504432848b169d1ce62f58c0d00f605bc54a909f0796142c28783991146420c5b88c1d07de16341d7844f0efe1e144a9873913a62cdc06390e11db6447411081d5052a2f3a4e9c15921cd228e60e80350076424458f8b371826108428288a292931f845b78865169920164028b1b162e2c64583810d09e2078c83a494782ae04824a2c0c101762c2a4a1c10d020a2d3a47ac10d02162f8a402c027004a2c1a401c02d00f6303428681590f4a05fc12d87090e1e254c7f7841f0a5e200c76b80271746439c5d0480383aa380456b47a582b2465486f46f18186435a374cb771846462c5a946e18c5618943458ae717a22a7a2ffcb7116ee19c45b1412181be21c203dc07b02422e6224bc1fd1ced117e16e909c8243303459e812108390a0e4e98a8680f73034141807a8793166c3d242af900a20640d188028507143420f852f0c56028e23d8af880f701ec60680a305062e34157850b0a1e0f041cc83ef00762e3c2408b910776125c5c9908309de1b845ac42af87922e32141cc0d0a1615f4286850f055e0f1c06b8a9507320f24528918108be25244a2894315fa0a0c60b43c98a1a14bc54a8aae855f30341e4858d0b0a026421d8c0d055e17fc0908c0d0796142c28685631016143c1cc858d20be3b6a2ffc0990b0a163c0fd81f117962ee4142826111e90abe04c85850b1a142c2be850d079210ec1578c16892f16342be841887931634286852f0a16143c1e0839909ba15f482e8a50814701ec04c8c0d0b0a1634285857d0a1a0e6c1e486e9014608d421d8c23055f25144a1853d0bfe251a11ac5010cfd028e1cd83cb014602cc05b8235152a24bc58540a38a16143c1e5839907de0e6c05186ed222e1bc411ac3cb013216142c6843b162a0484405901303f607c411a8bcd04c22eea051c50f0a160f2c1cc839b01320abc24b80a300be08d4378c0d712922942051c0990736125c157850b0a1e0f2c1cc83ef0c56143405186f10dd6020c11a80d7129239240c680551e221592528c121030d2526315850b0a1a))) (q (q (ReplayFast.packedGroup 6 0x185476742579c0647520e0c59d0d59069e7788577096d066e69e8cb119fd045e02f80b3142a100a053c039006a16542c4828a80cf0334033409b8782481a033c3c3085e11b2021c36513c900fe34d86a106a500f623e8632802f15142e385a30cae3b3c3fd911b0a561bbc823400f802e040c00781171685005e081800f168600fc03d83850b1a15f42808b4d0172005c590400f801e00f42808117001d010600980f4807b003c01f803d0afa163403d8385016242a408c807b070a1634318850b0afa144431281a701ea010479882df048a104c6b8403d801e046401f80b100f60e14312803d034e01040fc8e4908fe01ec1c2858d0afa12a420990f5012101068678b2b01722f3201ec03f016201ec1c2858d0afa42a2007c03f020601ec1c2858d0afa003c5c780b9164a005e20990f8801f040c01f8043014e2d6406f800f0d46005c5c080b721362c9200bc01717262d6403d83850b1e18c428585111e6207347418725170a0cb40a280f111f5003e0818b59007e142c28881a7164a02dc0338b811e6207345be82f304ae01ec0818b8d06fa2e5c01e804100522dfc2ad8191001e1b343b7871b073e026c0e040a7807e040c03d83850a16143428880a7171e038c84081a7007200ec59280b717023cc40e687250ab622f2053c1030335010e0818043014e2e3c0cdc0b90b8a2c92053c03f0162010c88f90ad01c6040c2869081034e013401c803b11922c942ad80b7125e2e02021c03f020601ec1c2850b0afa144431280a70086069c59280b717023cc40e687250d6209a2021c58d007e029c00b84c102062e4c058808f215a004c5ac807b070a142c312847f01e2443c1788043049607d47438b85033605144864043816200fc04883ef011e040c021804100f60e145be82c5048a2e0405b8b2504b22e341be838b0ebe1c942a081f103362dfc0c886e685e3142c4af8add098e13f457142c5879a02c404781030b1e393c5c281cd1e120a7c0a28b97058a23f2053c10316b200fc058858f0c622e3c05c80c5164a2e042b790e1095e2dfc8568b85065a029c5c482e7061e2872134cb5904d2142c4d941a78a22143c509403f807e0bfc31581a7091d00fe178803f017e040c0588967171d0bfe05882f11e1a040c5cc42f1807e070c27e80bf1849070e03d8385214500fe01f8b1300f60e14312848108fd069e1e18962822f0464058818c807f01ec1be8117162a040c5828119007e02c403d8b19227230bc58b411782062c1405881192215040e021807b017602d4081811721922bfc0e6856f16362c2412c8b1306fa14a40d38b0122aa2c0c06f815707421bf485341a78176045c05a8aff006a397c08b80bb020602d457f856f161243240e68b1b04b22c4c294858f0c62143458181c3161e0cb4521830f034d070e08b80bb020602d457f856f161243240e68b1b04b22c4c294807b0a1614347668b070a2a2a320d3cb1104f23c7a08bc1170de200d403490830dd2030c08b8b4d02061bc42b78bbb095e2fc4058858f0c622dbc196813f014e1f1460140a780d2029a08bc10305e602d484d811704ae2cc403d8103039a2cec288850b1e622c9c28a862b0a1a18945948529034e070c3428aec838707e43378308834f2cdc59d862b0a161434312868b165a19c45764117816a426c12b8b3100f6040c0e68b3b0a22142c7988b270a2a02c428683cd022e2c841798b290a5222f47848b2d05ca28da08bc3cd00f602d484d825716620df408181cd167614442858f31164e145402180b1006e045c784805b165a07b45948529034e1d941c641a78322010c02087210e2a1d840e181a705ea152212bc42d04ad096621782578a1a143c89841cd879e24ba0dfc1bf01f5040e060894505e2030c84d8bcc80f7303423d807a814f09e405340ef8a16144485f8f3115ad022609e910280f7303403d83c7227a258a03dc08900f605bc2c6857d083203bc0818c29162e0fd42828930820701ec07780c3181a142c287857d0112163420c839907820f2c1d58057213e043424a878d15661c3408181cd04ae05240a0814b16262c0c58780331cd60b74402425796323054012813d028e00cc5b98bf31dae43ac0f48be4839b030c0c1410380f6030c606850b0a1e15f42c6841907320f2c0269085030503be606850b0a1e15f4044858d08320e641e083cb075601ec84f8c1d162a308c608810d004a02ec019907503d2078c5f081f51745022603d8c0d152a022405880c301821bc46108bcd006a01a474f8e8317e2052c0818a95184600d40348e9f21f22a54315862501de0e544a48c2d0d16256a081c1fb01de3b6a044c08908ce420a044c103181a2a5404483bd00f6427c0e681f505fe40a483880f5129209644e9866f04ae1b8c5bb4257981a2a541de807b0bfe095c559849b169e2e94017802703c60d4212bc70d02fe055c12b8b4d21f20fbc813425980f640a41de909f02de423c371814104b21dfa371cb7116ba2d0401381e3005e41d217fc1cd00f60b6417f86e1945e050409f8bf285ff15f40e681f50b1a13046068a9501120ef403d909f0b0a0bfc30181f901a21b8c370810d1286307461480370dd239dc8f8806907822cdc21d8c1308421cf44a046e18b0a15f46068a950c0603440fc81f500f6200c3828ad70dc200d487c83951ced1b8659386e11651) (ReplayFast.packedGroup 6 0x134c40b4003905e220c001801509c60634449881109a20aba0c6c88300060054271828b03190e666998ce702ba3622157c049008e00d401b8175030e3ae46a0418d8092011c01a8037031a3ae46a08175100d0a2e26184c7101106ee699816319cd064e0ac8c9880071c3400a83db1d96064c01d8035087617842e1804308260e148a98b1f111e107c0018839107a20ec41f87f31fcd000e38680030376216442a81c5a3aa1f9c7f341bb8e1a013402585651f5e1fec37781bb117a3f9c46341bb9f5e1fec3d587b70dde1c3401a865d038a06ec46041c58b3614f43c985f104c233920ddcfe723ae21ba001c04d0096159401d8039006a00dc42b8a97117e2a7c1b6853f1be633946fc8da51a621f5c1d780b9037a06ec08380028327005401d803507b610ec2f0804308260e148a98b1f111e064c41b88b910a622dc1b685cf0ff61bbc024804700960134765870d15ca3f9c5434193802a00ec01a83db087617848a98b1f09c6223c0c982a1115e1974765870d0092011c025804d051613144588851115a0714459428b90b6230c46588cd038b0db481d4193802a0f6c01a803b00861064024804700260044047827d01e9010e2bd85810875005600a88ab108622ec2758043119e064c45083df038a3b2c46241c5802a22ec42188ab0086233c0248047030e207c38e817509a61b9c1fb4193887e133c3984043802a010c29888a0808700544558843117610fc39884d1103d00560218883002a01341578193038a20c41cc845308ea1c34248828b107d114e41884d110010716021819310720abc44185311082071441e846f107600ec01c804b009a14dc3868568838b010c0c988390a6221042d1863b09d60f7c157803b007216cc20983850e1a20fc22687fb0dde145c29d853f0a6a20ea0c9c2af0076071422981930e0a10846c04705806a32ea373c0350e09064e44182af038a13ac0218443032614c41ef84c108a60fdc34f803b0026004401a84f302ba057c27a8b3919c23b1437384830fee1b5439085b3082611e419181328e43232c7b288be87ef0fdc279803b006a00dc64684211a010fde01d8035006e2bcc69541938326220c15781c5088622740268043002a0e641fb88988e0b1c9465b43f7807600e43868475113e124431b87050a7614fc29a889a860f05840b48d02838b07140248047006e061c3908d2e838b00d466f419391060abc2e880430d2a00ec01c8015006a01341f7843f07aa0e6439887391e2a336465f8b3319aa1de43bd83f706fa0eb418387fb032638ec7d78ee907421c8c0e24739887e1cc41f780370e7234a41fc90c7188d1ce621f873107de0124023815d218e1ce41fc818d1af51ce60248047031a3182398c035006e1ce2157c043110600540268833114a0abc4548531073222444198049008e061c40590c702ea134438acc631b060fcc6be453189d6011c009801107be16f426091a322760f4c72981331d4e023a157c7150fee1b547b284d31015010e44184eb00860abc298883310c218f438a87f70daa3ca438d88908e2b1f044344531808613ac38a88830a62134c38d88088a631cc438a8883055e010c2758035006e14c439ccd2d0e4a3372298c5310e36217a298c44300761c6c44e853111363ba43fb86d51f1e2022398c71509d61c6c41847258092011c01d8738855f220c0218725055e26d441942af80861c9444184cf055e0124023803b006a00dc398843f1a5a337439cc18d15e91cc643b87d910151c9615784eb0e3621d443381a30e1a227a157c88300860124023803b006a0abc39888911062061c40484d302ea1c946bf8421196d1cc615b88830086142c27584cf0b521c5441986530ea621a432a866706d63e7c31a88a68e4b01240238035006e34b466e815d030e360a38ac043136a220a157c4eb008e00442dc91a31c36023a021c0411112220c2758049008e004c0088715030e04cc260870d002600440998375014e0abc0218725107e20a40d188268e4b00d401b81750335010e380804310451c860ae8d8480830124020471b87be3b2a38ac3491c791c3601d80370942199c24747058cae38648e24475807600dc23f8621091d114e024804703190a8641a84c5108105560aa8e6d03f6114c2d985db07b645fc20980d1070a01ec75987ad054104562ee8e470cca153c844906b1cea194c23a4101887210dc2cb40e9822a040424680e888d73be43e840739dca02b4054847108d601cc2ee8a408dfb21b4260894a810f02ec0a4808681fb055c07e46f19fbe23e21c6c37d075a0e32374c11b1e951b9e6ef8cd108423782044c0bb01111b8e26688d48d9b0f542e484228d2f1a5c57584d112d51a5e26784d512ad1a2e333864518351846329834705bd17fe035917c836b1d5c77a87990fe212ec2b686ac832f16fc1278255032e06d22e2c05b1e1207ec34345a581b238e478486868af3378463c83f31bb915be01483f3076a15622a4c3711cad14ae2bd86c8896f05840b48cfa895f1ac42df834e89531a5c2bc449ba3d2182c7674467899e111c6fd410f821e41d2217c5d714e90f0e19d861087833b3c39891e8877b1fec3d59044873f171c2f843958b620be2187c6650a9e1a1217fc63b1e510bc61438e8905010b1622687311f110a2e7058e1d089909a62d285c70a8a111c81691d484b3)) (q (ReplayFast.packedGroup 6 0xb9400248938ebe33d2448c247181d223e46a888793020cf44cb4883930205d451f44fb8822209c2ce84fb0d59216642c86168db705240a08c50807b1b6c01e46698d3a14343348e550db70b4c42b41fb83f61b6a43bc929215e23e243ac14718a921ce0cd882e866b0cd41a18a48901721b448f45f18be2134c405474b82161d2a292c64f0a1611ec433852490df08ec124859690d315f42c7825490cf047473f900d007921862bd91ca90bf15142a18ac290b717ac4ac88fe90b305d44134857823a3cda20cc5c10831126642b89ce821f043c4f7436586ca126242bc9bd031626fa32cd1a10fd9149e2c08658870727a414789c484bb0e0c01142238446097408b44118a4e10445774855820a11d2429c23f054521460af815d199d15662ac90cb1521213619186328fc3110c2238a608c2f185c4d88543135d066e3f0819a8c2f151430b40218752143c01045598a8a2a62183c83b1319098664b83071a3d066e0cd8261193a05a4675438f863618ca04fc05f02ba3a0404f870b051e4262004c02906a21bb41fc90f300121562013c0270a2a0ee41c7484b998a352c0b18d0e9087359c662815d1a1d21066b381571a1d20fe3788cd31af20574693483d817e02cc66f4827904e2a1a418c0c310611b6e01a86da8fc309843f0816102be322a40fc81f195a02cc62c483b888e110c4cd4833906632d241acd451976058c6844833860e35d2201c105080520c605a8cde905337ac2798de2904f150c56f482393020d7c4cc481f817602d461e481189e636e2405ca65099229da2a6c3cb06fe026c2a683a8900b396c31d8ff0800f001c4e148039ab636140ab8d2e9003110453747f58cda391a3f9cd3102be37a23f5c0b7017a30ea3f3cd3502ba33a23a3c15d02c234923a2c9c9051e27b213fc27f2015100e0ae84028deb034c23946ef81be1bba2ddc1bf13ed082e2d9820a873b16ec3218e288483194c16a863281270904049417d82fa36a40ef8d9082fb07840f28d8c81f70f9c275409f82fa281c04f400b83c20b8c1ce87450e8e1bd4389800b01f51f866788d3d02ba328a130c26102ce056c0b28c8c84c3066c0ac81571925001613080048fbf244446a812d123d1f664bd8a0502ea23e2167c1890cc6190434d86b10d6a15f427f8689023e0614167863287e71f641f98c8707e231ea1f9c3f307ea37c23eccdef19020fe46fd474983c207946c744c389861d223ebc9270b62189c35847d59236130c48f47c584b60dc23dbc91b0f533c9449147a5888617241ec84c508463bac8f447a18f2223543c9c35d12091e4615b89108f1b0b4473147879b1205346324785841e142c2dd8596878708141e1478181c63f523bfc62708fd161e1be90fc8a3b161c2c8843a88db01c403b828687030434439427781b217f41e7846c846f065413b80390796147473a823707c20e023b7cc9f1a72057467641998332073a3b3c907127e0d7c489476186b6243a3afc0f71a82055c0ae8ca68eaf35ec1fc8c608e9b015c07a47019d1a160426046fd8c8212ac23f46db8196016a352c67511b247bc4c146758cea24540948a548ceb049c096894a83e300e40f8805a8c6f08148f645638db61ea22a5c6650ac5144e6a58d5b0bda3582254c33909510aa62c1857b055112a610285ad095112e62b6860f0d4a12d223bc63d066e152a224c4f90f421ab2202c63308fe0e1403d439f9f0a1f52181c04f06050e260718134864f04a40ba8791097109a602b8f7c846343a4889421d90da2ac41f786fd09aa17c20d6c32d043a18c415f8736821f043c4fb823120d2279c8ea8e9b0d05043e0d684db021d08c64f484dd035b27b431b81ad13ea09a44f484e913ee195c00b8ecf13ba1fec3fc8653046109a60ff87c90f8e1b547018f65089a131413489f6835b0c9c0d689e8864f138c087c10f13d509a627289ea835b27b40ff87cb0f3a1d9c325832723d5043e289810f20d2279a087c10f099623ca087c9ef0a8a166c31b884d109609a44fa87df08ee06b43f687eb07121eac3ce868313d210144f684e113ee195c822839f0cea412422481df021d1016223904509d227da134c9ef080a27b41eb859b04d227dc27489e903fe1f243e88eab0ee21b5c47987f5097110164f785450b3618dc24e8405088213744f444058c960f5c54d9042864f196c4ef41bf8e020c9c4ef400794ce0a3c4f3400583b21014379809f000a001c0df440381664654201473d8c5a0bde34f82f68e7307cc16f47318c8a12ac392c6630d111c8e2a98f948e4301ac099471d878e11b20c6c33d031906be2dd8213068e35340d78e1b22f51bbe0b2810705c61bbc3a68e688be321b42f88ada85fb132448f4295820e0bf414a47058bb2467a37fc69d23711bc6768816902c23422377c10701f51b9e084842108bd1b362d391d0822b0454805468d87ea24c2135c36104d51a0e2cd86fe85ef193c17b461f8b6a221a28bc5db0a2d184622086cc85931a8416445f1898e1a0a296c6350a59178615b8610880702cc20145cf8ca63da216fc65305bd14f608d811d0d1914de329861e844b166c1124535a282399a298c58923cd145e1ed919c88eb00a4878446f8b3e464a229c241228d0fde4cb8981067625ba18ac34506822402189c6f1068a0d0c4dc42af8cce3ed2145c33d062506360938314802b) (ReplayFast.packedGroup 6 0x1434285807b070a02ac82c84a1122a22a445880cb172e1c543ab40cb80f60e14454850b0a1a15642c88c308157001404f8ecd039a01ec1c285eb186e2a9c86a81cd0a1614343128169047a00ec5d588bc813f120c04f869b1171027e00280ab093e128c04f803503f63ecc2418439086e032c14b83570b9e0d5204fc0ab013e120c240851d1171097e6738d331abe3fdc6c440cb819600d42f58fc310a60a9c15181fb048e097c44840ab800a127c25180ab090612140029059013e09bc41f830b027222e2185c5eb0616389c27586c910824072137c26f1ef20c74272837484df120c242800520b2027c41a826f06170c1c61388b884df120c71384eb0d3a22e2055c035117e02ac773826e84f700fc1c7835284df381c14b832a84c7185c13c409f8bd600141e6902320d2027a0f6c26f04f6165a04fc4850bd600141e69079066207b42749033090600f4271883f013e128425188df1286240c735423d8cce129c2d241ed8d2217ac00283cd20f203640f68eb5090a107c811843d0662124413184a1122a3c942718f7904f2209c11e42799a6a362c4d78d6084c709e4314843521ca44d212fc62318721714290855882d318ac3128bb70d0d059e710825f04c633020b2c30b02d205940b38c9a82d332a40b48cf68617334c69381631ab106fe0df8fb10b750a663b483a085070a0c6598d0102c634fa141c283194a0574679428382b2055c64a423d89f6216a089c6eb228903f606f80fc800b17ac002850d0a1608f408984a10abd08f6002807b070a17ac1e684a1047a405c453913e847b218c03d850b0a1a17ac5eb8c3317321f3c0f381030506185c2088177099e11d42408c18813f121406990210dea103c01e841f09c60f6c21888fd047a2dec5cd8b571fee2cfa01ec43312610016242847d0afe12840c48005013e266c23e85eb06160a644a190f908ce086c34f84c10b0200f2233c8351b1234cc6fd8d5f19ce0c1c20f8ff685330624185847d08f617ac1988467106a19a487c83f305310c2e28985ed08cd027e002847b08fa22ea002c189094217ac4cd809f08d2224c27180510162033410d830b186a36244ac8d331b9236f467388b91d160574002866d132214b44ca409f813e1a7c46e409f88fa027c2bfc13912c5027e25083cd023a11f423d899b031217ac04f84550afe103c4978e291f6626c44678859104e3622497c92f03e23ad24d8c41f1c523ecc42d8c391a6a362c6b0902b135f3fdc674457f88f615fc46e409f879a266c0c485eb204224c44a1885f013d266e34d88dd890622e2469cdeb1a6605a4673403d88f600f4336892e91a3237447088d30346234227dc85909f507b60f68ea4900b168c402451b86ba146a4c1c0710d81045601c81148dd3039437440fd820a03f2188c59d0621235e07588d691df04640c743e387c64792472c59f233116961e685a48adf02fc2b740178c72005a1d2c66d0749089e62b82271a8d12de66184b7191e057c65647eb828204f458c468d920204da11ed0e904790dce18e8372813f1fac04f459198461a3458d457f8afe164420d48e391de23940d188e29177120c45d4963890600f249ecdb31a1e0b8c6d54931819a38da480c6a11f45217e490891f098a24aa11ec23d011d1d5e42f89308e2b1c544808756853324fc2e3893d127e24ec2ce911a852f0a6414b805a92b3042c0828d1291bf237c47088dd129316748d748bb915200f42bf8591082522ae455813f02962dd2455cbf502822d9a451c3db0086104a400c8a3115622ea3f0c7e11001251681785f29287384c6c48c87027a357a4a0cc091fe524c65638ac4925f0f448b6855e922b0f44708491381720314662409f9b12027c6de4907817a02fc6dc481f895e192c1a944af895e0d4a3f5c7eb103d027e04f8d328883110448e49038b9e04da480c3f507e2317a47fc339067a27423d3c7a71ae51b16362863291fb45dc2e08e71026d1f9e3f38d8a91f7343c0af8db291eb31946c483f51b092136363884c91b302d405d8c4291af01ac18f8132919f37fc6b081411b1521061228840847b170411e8596919b30cc5cc814116f11fae06087ea84ab170412a4827904e216a465c2e705ca3712170cd271a160b8468a480190022992463ccb91a86058c68348c582c63552461c6410d69230666f8d5b02c634ba0ddc1bb1abd22fe13c8e06917731840a68d6e8a271abc289814111651b6e36d87871ae5200e6c48dd9027e357a233c8df11ae119c46c45ed8d5e144c0ab88030ebe17b469a415b82b6351468481651af122e623e803c8cd30f44334856703ee1a7401e86690d8e157c8338f730b060caa405cc6d191217b4640421b8be2202a0adc15b1ab2057c67b415b82b6086a04fc105190e027c67348b39bf636f42f68dfe916309146b84835906a21b4654815d19ed224e1e6847290db05640ab8c9a8edf1dbc436815902ae323a436ccad02c633ea420c2a31d620d523afc8411a95064e449875f03263502195c32b06a91abe72c8d66843b17c443686af043922be2e78856915b34140b48cb690eb041c00246db90ea1b6c63a813d1aa521d609f814b10e922ae0a5814918e5209e41384d3082122a62be858d0825229e2be858d083522961f08ee104b9228e6c18dd3028e31fa44ec31d06a90a3e473828f11e51f763ee828a800b))))) (q (q (q (ReplayFast.packedGroup 6 0xd5c89e856301c639ac731805700aa013c03c87950fb212e477e8a870ace22b44678f3480f301e425f81348fb3013c02b8357066206243ca84b9150e1e1c7a28f2b0bd2462479a87d91d161f865458a83002e2a121c4c077063a0e243f083890b6201dc4028eb91eae098c275889301c60f9a402c3890e6f16c4746438980ee1a841ab85b50e6e17644499141097e0e2239bc3570b6a01dc19086a101c639ac02488051eae1cdc2754805831239ac02780551cc644f42b183570b6a01dc18e832106621a8476184bf1e561eb4449883f0bae07443c282d7a0b612e480e82d68f0b062441f8785132e134c4c64405a11a1012352c6a509a2134c4d04787950e20fc28ec9a9135625244d642d7950e0b5c4ce89ab0a3a26b2352c99d09aa26aa28ec5d30a390b5e4fc89fd12e6135429c40778d4a2014870834f066601dc0c48d731aaa41c416b888310da2382352c0770312207c3c388cb215a0cd45b28b850d4a220c0ba88e09197232c40f90d091ff220c470c12b1315232e4028077103e1e1c838833511961a74815818911c1232e0c484eb180235cc6aa8d1b083e40ac7fb8ccc900b207c03b81890db51e1e40f807703720cd403b81890f0d099e6d188cb1a4d01de03b834f066606246ec8d730e4237da03bc137097e04e40c4907101c639ac73190610e4204cc02b804f080a01c403b881f21a20cd4133879509de1e9c4c64267826601dc09c8267238517e623a8bec8beb2a244028a8284cf01dc82d84b904ce17d42fc91408f2b11c4239850922c51a0683488fe89df37646eb84ef1ba9027e3ca809e854f25dc4b68979238e25d20b4ca9f02d20a9c3408de6922b332468b81631aa1243e30286070bae15923c2c8d30f0923fe3258f231ea523f6654813d18850b5e71382d68e43038c39048eba26e13aa131c5d90bb613aa0d1c26303450ea673983a891c320d438a880284c7157c131425f883e20d438a825e91bf10c433441a3953e28a44db81a313091c5638a84c709a6269a46ec47d0fa9065e71e81968b97172c18048d9863a0d3a173c2e71b35233e6e4814918e122fe5528a0d05ea28b225dc281037d10de6b58d4f02823722133ca87086e46f20b3c1671b6636641338cc486730ce425d48bb8b062eca3c2cd331b4e37246de878519cd00862448020917341a416b409b891e026c23f402783c6009a42bc48310ad22be63481491ac508c60698230915b2a1c8558a0491271a848d445cb8cae172a448c9e3099a278243ac5bf0b7a45aa3b4cdbf1992345c3c28d9c8ab315643b446cb877641d2010c3c500410a5e14b86ca8607014418142338342169c11948698a8647a474e831090bf195c31a83c086673f8c19989fe90b3383c53d433f89a6131c53f4335866a27fc19e8a0c862b0cfc18a83431375214e42988590292050462648599a9204f463548539a7235940a18c58908331bc42081490282313a420cd3b0286316a41dc07f10151af65018a2105ea29f2254c63d14150cfe50b833f13b5085e1eb84a90672085a087c9f1021e27ca2b1d061128512be32084ae862f08241b186bc842f183418b41c9842e072225dc2050ac63d8218bc6190c26186c18b84ba8fc321ac31091b685f3198c364857b05f11a668348a308d1318b4344464d8c9611fa321c5450c990c5e34c8316895f12bc46144058c561012209ce911dd110263328643208101be04b808f0cd210242d9806f08251f5635088ae8f9f177414d82108e8b1d1454246cf98ee1b3c6ec46299c2a18a23c3cd551ae605046ec4785816e21d2052ce8901491da63f08a848ddf37ac6998dc91b7a1bbc6af46cb95b2132c55e40b391b202cc65d45598fc23f62127c559151e1b2c54f424190d2090412744058c4a18c4202455780ae013c238409f9076027a2aac5570aaa016a340cde309de37aa22bcdd908ae36f20f6c1ed06ed19f6340867d0c651d5e82d84688e2b26ac26689a48deb151429b46878d0e1bd41a2833d13811bd64eb833914b514e60af88ad0a711b3e0a48d728d5718d4818468792aa44a447545098816142233bd1f1012119a606991591ebe4042314c3631c3d06e60dc84c08c47389c8dd45c58f0e051c0a58c8689f713ec6f545bb91e61b3c2dd416982d21712304c96b062a23c22f4c5e90f090ef61de85708bdb034c80345c59452297c4db45bb91c20d9c48741c983920a122d2c6351f6d168e2c182848b23372c0a48d6c8b131f5426884c714c50cce7f18333137105a60b48a44897312e4702457f8b461822296c64508fd148610b85328a3b16a488d4513862624ac4e8833f14190cee19d88ff137e0d14524433b9222239c19d892a89f7379c2788d78897334346c384ef1b09129e3228f7e89471a7c75e449f8c761822233c46714fe131c42f446789a6131448f438f871e248221cc4cd124110de5448a3f066e281221ac5810b121812208c07b004e11d45d0438f94ee13345444353922224a40d1890486570c0451e8a21034629f2185d0110c090a9e5748a59034628d214bc4c709a22ad2137c07b07f20fc458a4073819a01ca11ec835086613aa0b0ccef1942057469d415f82c2057c0ae8cd082c3348c0b08c9883f701ec1dc83ad182d073632b86390f820bd433b416986be28a2065c4d31f1d02ae35684b90d55027e4cf843f134500162f58005013e) (q (ReplayFast.packedGroup 6 0x373207dc8ab172a2d6c0a28b86808740ac32985dd05c6000c07d8e7b0c46014427581a30b06010c1428e5d074e066207dc5b5035245441f580fa85c71774069866914ba3e9c1a542d780ee194c16b86a1056e023473c806b08fe442400182e3228e034414f867685c7023403582d700ee194c35082b71cf211fc884800b117609343828e7c85af1c8404642a78b621aca14ed13b067508e654388b50a7e22da046c5630017062489e800b011a1e520b6c04d00961d3a046c00b10c608e400585110c560234435850d0e663b340b683d3119905b603d83850b1a15f420d816d113a0c7414e416d80f60e142be858d08363abc0b685f117250a7630f83708473002c315808d10d616142be86010c0a38bc02581f710c6002c11c9083119908e6005858f0afa094c44e88cc811b01dc16c808c82db1fac5b9814916050236005816d05e60cc4046416d82da002a0e9c1d31706041c5a141d3820a042c5a3416d8b0a15f419886010c0a0a747ce808d90c6172c0b6850b0a1a2d545f38bc305ca28ac5138a2d144a18d42e6857e80170624046800b0d363c2a0d1c653000613ac13181a321d239741d18ffe834713ac13185172335055609481271479002e00580770cd60b4c7da400b80ee05541a4800b0ca61ac479185b10e0213ac4a1841f05a6068a0b4c48d0b9d055603b808d06aa0adc00583310ca6250c73c8e5d02d205541a54169a27a250c870883505ae1a9425c823882ab0554173400b81c601dc16c808d227a002c27284e90cd63de47e881371eae23ac7588efd06920a8c0e98784801744f403b865305a639e40058349026e260c39091ab09c61ac41ba85b108d220fc293830702d1002e03b82d320a602341aa8321113a038c89e86531cba39e416e82d9066211fc0058735054e43848bb883f09722632153c07905c613ac1a684fb09724554205883f0d6e170c1b38533054e0da4180434d89d60e141a691a50be90d368aa883f13190b8e27185091fa2407421d400b80ee0b0c8b5834d0972455441f86a51bd6321c6e48d3300160b8c03f8a1e86cf20fc1e089950c6a265a1a6ca8914ca272426a86f8867f18d443442e7a27a43841a588df106a147425c847b0902228a170c43308d10b5e8ac894285770b8417182e684bf0d9c1b08a1a848f22bc6d84245857607b40cd8037091622920f6c97d0a36260204fc33f071d023604688ef00ee0d34046809f068e1a74390913d205620d427287151b1223fc6af41a3a27a40ac82988350345027e0c48077069a0234122834705b2027c0f642399b12357c6fa8dfd1a660ec44a341ed847e01dc0f68238847f2dec5cd8141186908e6275913d2056097a0f6c2c30d3e389c89e902b06ea20d435286ee813f01dc04683470e4102360c4808d048e027c03b83470ca60b4c4a180e30d3a1b148e7408d8312250c03b8347013e038c0f68347026e023427385c108d2156429341ed8d3a17642da91ce813f06241c48239048e08fc16b8077069a0d1c198894321d6260c4a180e3024a088403b82c3027204dc89e8079239e07b441f878708621064293809f0d9d10c606c84310a621d5a1c4c4370711149e6fd8d850292320221bc07705ae06241a682dd0a4e10dc20c8347130643ac092822106620b0c046913d06ea1e1c41f90730d9d002e0058dc8886f0b5c03b8347026e02342e084e308d10b5e1c48077086e08e414d85b5069a0d1c198898305a60b5a367c4b91b8e11ec1f9800b09a6293c5648e2b13f5002e6cb8d331b1237ac082800a8d6f1a7c73242d78312038c03b865302720ddc89e8079239e20fc73c82d6886f0e2403b85b5011905860df84fa811b0d1c09c82dd01c6094c2c591ce80ef023403b843702c218c42c78965065910de21b8863011910de1ab8161011a09140c485850afa1e5430286011c5e015473588cc861716cc350830b0c0a084c334408d82c201dc0c4808d0d4240ac1829071106a1f6421b434b9c4e13aa046c161011a21d403b86b7069641a48b5408d831205840358077011a1b3c735878120c2015c024804f200e447c4228f6d100a20ec4c646cfa0c202340b080771cd61e04024804f200e447c74c8f6f0e0a3db2126c605042216cc8b541d18d4245dc2f68213202102360c4816100d601dc350902b06620c741ab824b10da02340e888930d9e093425c87351dfa06244c6883f01ce01e488c83850beb093c2fa46cf82c201dc350902b03a2224c43683570496062412684b90e6a2a1c50287e1151109360b0807703a20d5c12686cf0aae39aa449c077063a062480c883f000a264a1e0c189107e264c4cb89950f0e26642698657078107460b080770d4240ac18e83d306423c1c1ab824d10da0c2c2eb90711cd6398c02a81d10f090da61b4897c90db0584803804f1cd520ee27184710971147628e8a86900b058403b86a120560c7419190711cd6398c3c090610f4e015c02a804f0732401c271814b05ee11c42b484b91e6a2a1a3ecc97b132a0bd44be43898312250a0b0c1890712250a0acc16102b232bc0b18cfc82b305640ab8c90871301dc3508189080a0e223cac50b0a1a157c1278c368d9f10a42188892871306241c485638b8a1b3a1c4c077063e0c741c48795234e062479185631cd615848c4906904d212e44e48a6510762a123cac38900ee0c7419081890d42) (ReplayFast.packedGroup 6 0x19a21bbc00909450dc600491ce84f7002413d436980121a321b3c00912010d960048902869b00244334237801208da074c00901d104060048100859300241644073801201ca193c0090dfd0abe00482ae863300243a9431780123aca185c0090f590c260049140860f00248d642f380123e9a177c00922a10b9e00485ce85c7002487442d7801210aa138c00904e10b560048ad48573002480742a78012416a150c0091f690a7e004902a8533002433d4297801211e2149c0090ef90a2e00487cc8503002472e426f801239e2131c0091ce1094e004853484a300242cb424d801218ca125c33d148d09160d781ac836f04a40db87a30f8228aa11cc343140508761be83a0842f195c32f890a825704ac10b41fb81f60cba0fac00909ba199c347868b01d2153424741f186ba3e0a0e9c0090d3a21320aac15511c226020e4c5d102063a520c5c9291222062c48241c382061afa0dbc6570c6a1ef475041ad92de0d144cb40318b6a084c01841a39e9e41f20cfc0e31fa10666004811b1e9a19f20c0c0090d42173c79b417b9c860a2a0b6ceb111e5029604b8d7100a20292085c33d1489029687c8095012e0a0400c80a4820723541b5890481f7189c34440ef932e0d0c4bd40d98ba60c5a059c07d0165034615a831880f7178c0e4403d89fa00f2019c4c91d2e3b3c30583d70c2a067c25a40318d4206b2015c0b90dcd00562d583c2801f131c1934009849a062407d807b070a142c2868511049a00240258039007605b40078b930ab62e5c45b88bd171606cc85680151191003e00480fb0a161434018800f102a206429f8816801f002401c80fb02da01ec1c2824d005600c4286850b047200cc45380ef07de00dc007803b029605ec00585f88067011c01d8039002201ec2868263012213441fc8b09162614a440b4031801200dc00780fb02da00ec01c807b070a2d4c60b810500620fbc45380ef08e900c600480fb049a00ac0b68047002201ec0488b1b03020fe4404402b81f605b401d81fb006e003c01c802b00f600a45a88bbf182a30c408281dd06fa14a414c86d280132e640e1848500661434004857d0b1a143c03d838501f600c412688a72106070c45483cd023a034c02d81d5053e256c10583a90772040c1f7802901a2074c23a8b4b1db22db2068d0a50b1e420c318832d0c4a15f435983cd01a6047402d81d5020607d406c841104a2041419d8b4880671434004857d0b1a143c03d838501f600c412688a72106070c45483cd023a034c02d81d5053e256c10583a90a76040c1f781a300661044082848500f6142c0cc8b448063040c03d8385001222a445380d303860f341f7811d00b607540188481090a305c42a8b528063040c03d8385001222a41f781c301f61634285857d0a1a143c2af854104162f9c1d4810b08ea3062004c24d1866002407d807b01a200c40f88b0507f206dc14941f1849a30cc00480d1006201ec0c0829307f22c720c0c0fb029605240058b0e81a3002461981c3049a03ec068826f054e0a4c0c08b05036f05340058b84830313cc0a48b1481a314ec07d85850afa18948418eaf043642b43598d710c06001414b895a8013002461b4031a106456475790ad043500261268009186609148ed886309c6086a004c1c3186609340048b9703860a840fb850b01f614341e890ef00f630cc5c783f11f4a09342c786310c5e15f40688f4904a623a4202800b05bd002603d8009210a308c1f884f31265002615081f703aa142c07d850d07a243bc2af85eb023a09140f88fa5020601ec068818109e62eec5f08b15090200c40858149036e00220c0c58f0afa094c137810300f600a444a893313aa05245868b1502160ed40c0824a81a3091407d850d0a16157c2c6908301a2025c856821c854f03ec543850b0a1a2ae429f8aba854303ec79e429f81f6002c3704293926e03ec49d426381f6142c286889f113614fc44c424d893a070a125c3f1089d0346757807b070a22a42c291bb200e03448a5824581f63cca06cc0d9079a3c220f6c53f0a6d07460ad88d0836f01ec1d683b51821068e28585110496068a019c07b070a142c0198c0b1025068e16e81b683331454491417d86ca235207dc4a1038502362ac8800811707dc16f406f90ea1aca036d13d0087002c03b808d0086176407d806f056e353419682ef00da3d44185406f811a010c07d80770ca6002c15385d90d3a40ac03780d114ba16cc8748f51053608ec437878b07ba19ac7da837105723ffc122819b106e0a844438dca80df010c03b869d00de19ac1688fb480df01bc021869d011a40ac03b865300160a9c272866b1f6a0ae42ec807d0bd618143038211226e16cc2d7833b012a0dc404f87b500ba096c6d68ccb1a3205f4149406f80ee010c34e85d9011a19a40698a5d081a3dd4808820f08ba022c00585b50352194c078847f074a01bc02585650bbd03ee03b85d90e4207442ec824d228e114c14f83090bc101be03b800b035203c4329848108f639e416a901504a201b412e404385ae023400580770ca6010c35082b71a9a0cb481582ef0b161654713866909d63974902404385ae023400580770ca603ec815804301a20dd40cd806f053628640f6819880df188c7af826300dd010e03b82d7001603ec046902b01e2194c0218377037e1ad40cd8199910e))) (q (ReplayFast.packedGroup 6 0x47b7403b80020f9a01cc00107c1008e0008022806f000402d403581aa44ba009c2b70ca60c9a008c4430891000e4148d78800320bc0088003014e0124023803b030e00d401b801303363ae427380008027000c008804900261b1c02040038076011c026803900863ae400184e308e1004600980110266010a01dc03b0087060c154403b89ae3ae201cc1830026004401c813509ae00ea020c2e701e900ee40380370e1a010a01cc2d50082201c0248047006a00dc025804d007243ec16488a109aa064a01cc035006e00e4417819b06b20104403803b0506010c21788b71d6e1fdc36a82c9112e032c26a82b1108d0b2614182d5163e0d2a141c4d7006a00dc41781930082201c266887e81970b5416483788073201c01b84ed00860b540248047006a00dc025804d007220d487d4039860e0d6417e88070082134c16a8035006e19742e687551d2a1fdc36a80cb05620c6c141817500720de429482c9118e154c4e5431b907220943918820860f00d401b887285fb201c2768037008600ec217888485ab01240238035006e137c4178187106a201c26f80370092011c0c380431cae198c009801102663ae4191828a807300e401a803705a9010644480130082004409980470092061401a8037106a20ba020d05100810bee2e3894485cb38c435d42d599f232ac0b18d368593083c14d85dd1e31029e1b780a6800300d4417884f000221e2154c035086d029e05382a9060d0a0e01d8035006e0a0a000c09d00010b06188846b0c210af62e49202855f198c7d5427f8cc63ef213cc0eb0e0e04ca125c92904962a92132c4df151109863c882a084b30bf448d4065866a24ac19a806504b1045e2d485d10d26133c79487ed0fca1fbc3b9877b1c061b5c7168f151d8a3dac35d811704ca184c3dd4259866a23e211ec7970ff6096425a41b58c1e06d2115c83310a209820fac12d09863bfc31b41d1a09a192c24e847f0d3607d2051c18900d9006e8718efb0b7e028c00d869b03120d3c16982af227a0dd400581d0820303244b340a38c961ad4325840b0cd641a479180a30942001400587d6814744f404d401b8c96006c335840b0d6a0c6c29586b080371c04275841f0c961a6c7e5801b049a0fc4137866d091a01dc7e4833112420624051832f020216c42de85b70abe12e4170823d04f2185c46d410186f2062403b84eb059204041ed88d50b120c72051c5830d61006e051801b057e3f2c13f874d09021a02051c2bd057e18b438084eb0456008c1f183a3014509fe316864b074a2be2115c64b009206020f1c00b0315075e151805c8283121c16a412b8b622a1207fc92101ef002c87140b3899604aa048c14110c9018e310847e8003201c0008ccd00c632ec0a58ce680c72aac03140018002331c00990ec80c700046638c4300c632ec403814711fa43ac66640639886000466380391982004c73082c305b60b6465e8ccd04561c5c389878f0eb600e46608001198e004c73082db197a075c01d8cdb01ee00dc64d80471c92018c0848ce30a0611ec21d40638002331c0238e4909da009483786dd107a1a4424a8ce2800302cc01c803705ca33040ed8c9b020e00ec66d8047002241bc04880f707de018c37d876501fe000400686df07162aac66b8cbb221220c2031c063007200dc1728cc103b6326c08382fa816700ec66d8049008e310c07b81850165060e0248047030902ce0128063007200dc1728cc103b6326c083906f01663f1a07bc3ad0762335c23d8ce280c70b0c020405d80c601746b340e789e22632070c0e11e8101ce219807280bb062402e8460810f039c7bb405d810e14046dc8bdb00ba244c483848a80bb13b428081831b7a13fc6dd8db9077604246a580df01ee2f6c438884b00ba0fd4245405d877612543c486eb08be107c80091bf18da0174041c1430105077620f8916830736f44458cc503ba36d42808db909da11ec6dd8aab18da0fd40158db709ae12240c1413b857204ea0eec385023213fc896418386ca0ab2043c0631acd019619b891080c7019403188d480cb36f4031814b028205246d78d4b18da43ac071913d0f6624f44be406382de2f6c89e884300c60a7c63681491b79018e0b7913d0ebe210c2518d0f22aa36e41d7807108f200bc47d847517b22f546de8811109211740c181dd18da1c2c38783f50dd61db404380830896113c2d0806500c60b042e4916883bb078c0ee8d8f04fe366222ed13d02de117442144a397b60094245c29f18d90ebe1dd83af1b7612046db44798162030c05484331b7111d60828461a27a343a22ecbdb053d10ee6738cd719be0ed42c3401f803e1a0218ec193063a34621c7c68b0cce10ea171c5b307b6176c73682e3071e3d4221dc1230c8a06642914437806e20d21b1c3630ec110c62f386c8885b208c1b5835d14950b9666082e5193510ae2169130882304dc41a440b8c960c9a18cc6670631101631a86572361069e32b86f520ed02be26281a680eb3d8c03a80ae87e3199c322824c87d714943e142eb8e820baa1eec65308c1098e2da826285d7196c17543d18cce0b9a03ac07504a10f0e0738e511e8238d20b4c0cd1e55002600481688463002411840438012010a036c00900d90f0600488dc8753002442b43a780123cda1d2c0090fa90e860048520871f002443743898012) (q (ReplayFast.packedGroup 6 0x11ec14c82c31a3a1d1c1dc874a80fb324c016806b1e260eec1db822b22123472013c117227a062409e802f01c604e44c6892100f235e40a3807d004a038c0b98171029214e48aa8fd1130637848b7817720c211ec14c82dd1bba15e43f980271b2905de8758dc301c637941dd8de502e205cc337852d1e2607940ed81e903c2091c6d087f3046e36520a3c07d1aee164209ec92119fe05246914117831204f489e8921131a34f408b819b053e314c0a48d56827b26344908147031244f409e900918b904f60ab813d1889051e4c68117053e44f4477819a822f1a8434f8116824f1914074868e822f19d45b5409d92421a74335898d024e096c04e80ff09ca045c0bb807700160b9c12f86751aa21a1c6a8913d02f234f40cd814721a6314a0bcd0cd11de09020bbc66b02ee04da08bc09d0cd6248408b817785ce01da08bc7c5024d027627281270cd61a7404e81170c8a0b2434782e71cc1045e3e28e56813b049c12d892102ee05e453b817b026e02743a2827d095d027632082cf09d2096c4c681171a72381c64e809d14dd045e4c6888314de0c741358599022d05ee0938177059e096c4c6892120aa1d14151817b1f960b520bdc6410cd61a740bd83670fb505ee19183f082f326340bd892082ef2634490817b15122a144908a77024e2634266859d02f228fc0c6833d06c206d47904127931a24840d189ed09ca05dc7198127147d05de27281a302ee2634335869d124201dc15082e70556028c56c8a3503e229620d1c9ed04ca03fc719828282ef13944f6818902ee26344908187110619d409b8d44830f19ac758417b825229da0bcc66b2382068c31e82e7140905de4908177067a1674351898d09ca027c3ee8a22824f0cf4351812714ee027c0bd8a2282ef0c341418a88822f0cc419e86b31511038614789268137172431a859d01c224b408b83130d521fb43bd87ab0bde14ec2a1809b1249045e2e486350b3a1a8c00a85eb1236045c2f787c90daa1aa4198833b056e3cec14781d6822f14ec2a287a881c3005407081170a7615147ca8922822f194c2e486350b3a17bc3e486d523d2131448d89211c36248c1e48385082903862e4859d01c217bc3e5879d11f21d4448240e18a7615143db409b87b215aa00ac91d0362071c00a892b02ee24b200ac1b11256026c49480e1022e00540bc87f70daa0c4c7044015822e038404d891d0b92110400a89250cae167c2a190450f8e380c0e440158d3e194c161866d0da2080c14987a1002a238a0bcc44d1239045e26b891d01c218d41108117124103860e3892c8137071c04d892c81b30b9c1ba409b87de110448e83d501b2167c0d880e1013605de756891e813712ac04d40e18cce12ac32285c902ee1fec3bd87ab084641141cd853b091e038428c4177a24e1aea06cc4a101b1043626782e50c163b4a06cc0d9038e06c448e8441021a1a5c4ab83d50b3e05dc1cd8667091e41c417381790fda191c35641798c8a167c3b9818682ef0f542e4859f08460b043bc87770a761dc436a87c708de100417f86ad0be60e144b08229073a23c2086c0d90c8a0fbc04d891d03623ab41ea859f07de086c407880d1296061c08687731c061fb424d40d98362071c1f785eb08d224741ea844112d6248434a84a101b2307c0bb8223047a026c4a840d983620fbc10d83ef0942026e34f86450cce0fc489e809b01b21ba420441779036207433785c90b3e0c6c81f85f303ce243432f836b05ca3f6c1df817902ee3efa0e3c1c7043b128433186450d0a147c34e8198838f071c0d8891d0bd625a41f784df08d226d454341c7836224ac48e83d50b9211042cf8635038e133c7c48ed3067e1fb424987730ef61eac899842303fe08743b5838c838f137c49041b1a1c6192c03d40d988fe14bc247407b84fe247422080d9066201ec26f866b06d2006a06cc441123a09fc198807b07de17ac26d8469124200140c484b880f724a4496865707aa17242cf844d05f61fec14680d90ee61dec3d5825b084a108c341904501320e6c491853b0a86151c2db864911ca249402f915b00f60a440e3818b04423eb40d8427f8c8209fc35840d9851e23cc7dd80d91221088e1ea85c90b3e1dcc3bd87ab0f72100478a8223057909fe13f81d109d609fc2c08641098224b4220859f02060ef418c84a10a761e3438f427f87de17ac167834b094a230c13f82af0a0a07f42138bde86970fbc2f5846912420cde16788c3000a12e2192cc4b18860574632431d86c20f6409684bd0c321834309861b0ce50c5e2f28316821b133c42f84470b3e171c3cf87c709ee13e42f985ef077e043406081e71f7d0c6e3e387d11c061ddc36b8f6a860f0a6c10791c885fb45e47e5849d0232007e00f80f485ab214c83890e10edd0b2615f824c856304a444642a989a23c02149c26111ed0086347868b09420fc4074848f05a20082055c4c501550a0e2728137003509e6314857284c721640eb403b8bba0adc32982190d4216d4131829b0e4e45840d4803b200209343fa828484bb2bec42e40cd8b16160c066829281ab199c06a868a8327389c098872f0001061e223818395360ff206ac64503321a3a065c10d1f7d000600082788063000401840a78002155202dc00104b9013600084968097000419240498002116a023c00108c9010e00090128083) (ReplayFast.packedGroup 6 0xd248d5827d14ce024c01e8a7a812729144e680b309be2a8c2e884dd14e101ee01e869b04fa46ac32986b10af6000c24e8093000e16c48a7833106923c8c03d81d105a6102c829832b0abe093c04b807f0996321204bc3010b8e28ec8f08a1e81270e2404b80cf0a0901ee001914f069209f426f81d1093100f68a7834900060fa48d586531e46127423f8681212e45e42824007a356246c003914f0ca601ec13e83310692239c4888205007a24b42e38759120900f62708002800f194c35885b1124d000e01e8003000e194c35885b1235606247d08d8909a2299a01ec0030ca604ac3584003807a000c8a783490ca60dd400282d90e49001e01e86530d6216c48a7834923561a6c49080a50cc60b3c46a8093000a0cdc39280e9000d024e32986b10b62453c1a491ab04fa242449c891911da1f5c049828b1299029632986b10b62249c8a78349066209f449688e7011324143e98910807b453c1a481e3229e002c32986b10b620624490914f23561a6c2748469097200143eb826e800f11a417084e70821000e32986b10b62453c1988349235609f4054803d000e0a342b08eef11623a144a18125000623d41f9847b09722a145118883067202244ec400384fa194c35885b1000e158401e8e85229e46ac4588943024a02a4198834900061a6455e8ac101122932001c27d0ca61ac42d880070ac23a148a791ab11623bbc05483490d3612e405a800302821bc4216897e800f00f405486530d6216c48a78349235609f402e80a5037e1d146f584d1000d029601e86530d6215ec8a78349235609f40528189128611b436040b5807a453c1a481891306250a01ec03d04fa46ac8a783490ca61ac42bd85830b6202a44908189016a3bbc45880030ece11ec1f9403d84fa46ac8a783490ca61ac42bd85830b6202a44908189016a01740708287007a12b400140b589723bbc170828702c102a632986b10af619ac36440a189da119a049c35d03e9024618a860881130d7c1cf408384fa065a040c13906e101ce0aa87de80d3164c06640678576099a030cdc51bce19c46f6405f872e3b2c2dc9067009100861878020808b011461a829e808b222c4a1402f823e0b64014c303030900360068029005e0114156865308fd01166aa80291b9e00bc6eb83b7227a346c084800d00be13b424a80450f1231dc375806080bf355489e8d1b01be00a46e7802f1bae0edc006807310e219fc277402f8052373c2408dd106fa11f4600826f0906127489e8d1b07520d341688d931b82041c0f0800d227a346c017823511de37542b78c76805311ec89e8d1b1bae0424006802f005231dc012805f09da14046ea83bb017e1b2c24a80930f121574375805d00c2077c6aa87bf1b25017e0148c77001a019c02f898c80cf375c89e8d1b00ce02046aa816300d23332040c025227a346c084800d005e0ab411a8dd5219a02fc365805d0126077c16d8d9280e7003489e8d1b02c6259c0648ccc80d30404006406180c214046ea8dd907ea02fc04140299bae00a40338045808a003408c913d1a3604844388d5501ba031a033c00d00bf04642768116808b0034067913d1a3630044b3829f09ae33343c088c480530034067811907560eec1df83b1015200dc6ea8ddb1ba210ac2808551212500360398dd708f6373c00683ad010100360398dd7023a017c6b98dd900ce13cc6ea80d3079a00dc0ea847b1b9e00a4034913d1a3604140178351008a1bcc3ad800d07de4444040c4811ba100360398dd71ae6376403384f31baa0f34034805f001a44f468d90f90bda422c66681dd1aa9019e033800d131901ce0338d73001a039c6ec406780be44f4600829f0f4d017e6b9800d1bb2158c05a8dd9001a35cc89e8c0108f6373c02f84f31baa0f3403380730f4d019e6b98dd909e6375463b83f90ac644f468d80671aaa022437686f701f9019e6b980bb227a346c0829155199a044c88b405f8ac62484006d13d1a3635cc08284ed00ce37640068c770ac6017c23d84fd1b9e37541da871921fd017e6ec8d7300ce13b489e8d1b1bae141421e805f22aa02446aa405fa27a346c6b9810517fe2fec66687a70806017c0bf87090e16254c37580a1222e02041ea85d507f608043728ef908460ec41c0400d801a030624e8504801b37646b9806709da44f468d8105180213f46eb80911aaa0a7c03585ed0f4e44241f78dcf0ec60edc0068870816b375c278892080cf030c6ea80c1017602d40998daf18ee333422880668267300406080bb016a36bc63b8ccd21f24304203840f04e1045e78284ee818f17fc0c740939b82078408b8d9280d3030c05d80b51baa31dc84d8ccc80cf3f3c1108069018e3004049823b0492364c16b90c104ee096c14d82751bb61c740338d9f1b9e37440c881a50e223f9208bcdc11802076c0f281e91b3e36bc6ed912b01e208da054c3b1076e37441bf8dce811f0f3c22a8036803316e4327839720ce3c941ed841b1dba082c069808f079e3ea400c856701e61f8a03ec98d131613144cb4027831235e44c68117227a062401380e3124201f40ae81330cce04f47e8807109c60b9c16380a8827b04cc0af814b199219141b3413381c61c840998071187d01f6490898d02e205cc09c8c45053e057c0a58d1707a6235c87584b71a2207944408c93005a19bc03e8d2120c2)))) (q (q (ReplayFast.packedGroup 6 0x394410c80691e0a01f2051d1151f26008c728821900d201f641f80208047028c7c9807d043201a4088811901da401441f802281473d9c03ec20d056e0cb402a83d10d420f7401d807d0bba455414285fb21620a9c1848a93097e13ac75483ec80fb177475a824302d217f4142403b856e0cb473e86530d4209cc0ca8e47239a19b40d982b90075010e15b86530d4209ba020c1ef03d60b7a01fc1f90e7100a614f8834804300843338645007e264c347868b02460662010c021132a195c03e80231316010c4cb86351f3204940398029132e235401080231316080c6a68991035a104a010c999007e264c010804080531f648da4021807e264c26f86a30cd6008446a8189016201b433586451cae09ec006402189d2028c01f89930ca6137c33582e7005219ac34e80208147028c276803f132623540c484a100d9028e24e898c80fb010c03e403f808600fc03ec02313161b8c4cb403f807e010c4cb859d0046262c03e89891c4a137c4cc407d89ba00fe0518043132e008c4c5882d1056263403e803f0fda1f943f7877b0f56380c36b80bb131213a40598998817716741ec85c90622110c15e8425084613dc27c81e7016e0ecc065403f804601f44cb859d007e1ab2051c043132e008c05e87ed0fca1eac05d80bf131a01f405184e91311028e31a802313161e94188833f073614ec05140bf808602f43f284df017502f64cb86350b3a008c4c586e30d4d02ee12b899881670a944be402389ca008a058c8d501de0b9c44740a389662642011c0230086264c4cc869f09ae26344cb88d509a6217c06a89948087010c83489868087007c46a403f9eca263c46a803f111d008e01180418512265a011c0230082261c02184d7132a26644c4844d0fee1b5431a86570ff21e747ac898f1eca263426988d480871a7c059404189c6008c4ca899913120b1426b898c80470e544cb84e31312266434f8023130e010c02083f08087174424884ab131a10fc08640418c5a1dfc1c28041071e2632020c3d50b5210fc26786590085008e4cc869f1c4e16cc09284a107e2129c02082ab01d6260413c8971074217741848022808716a43518f291e2e0bfc31e898f12f61c8c17383f6807f091407740298146235200ec01d22f244540218029055a00fc05887d918e2050c6e440b18fb2353a01fd179031241c4156818501ae03240589115008613b40149175007e41bc02e88c119ee353c62b810703ca009427f80838d96357201fc03f02c641c40dd8143188500fe8388d330286312a00ec18900521cc40c280c922f24454021802922ea0ab483880f501ca191400e803f07e1007600e832906ea020c6d780bb03963a240e782870cca164c12640bb897624543b44083866a020c19940b58af6168a057c0151235012612a906508323a140f980488153096449540a580ce28e4519816b13c5020606280bd1901001679283970b723b2c20d83cf20410006473891f000a02a4713846312420004040840d224212e2040d1a509ca1a7c05988d50b660f7c71391dd01c644f411a883f04a617742fb80a506e60032000c5b307be389c34f80b323ba118c1c884e520322354057819301d6000404091730bba1a441bd883e81670b8c8bf40af89060a5a054c4d7123d0296192822900b9001648f84d7000902261aa800c800b247c4938005001a0a7405284e52276064c044828b0caa19944968ecf0ff624ac2e3863b21b60892052c92301231a7c39e85b907d5022689d84e5001a02240c982f7125a0b9c32a800d1d9e1fec49185c70d9a24a2044c4e511f202444a083410b8e064c4b482f723aa257c36687fa800b249c48f84e5000a247c19884e5011224b2002d069125a064c17b800500fe195449185c7066202a449540058b8e064c17b8e2702620cc42d080af09c600140528385038a24a2057c95f22362572054c5a7093d029671383df225a013c2ab91188137110c04d40979c861f9476480ae80ff064c1454063889a3a6c0ff405794fa1134536401fa15a000c45c801f02de015c4a140078c96000c34d83a7000e0f1c031405787de007c0b790e300fe000c73590610c96015c02786b10b62025c4c684730971025e001864b0d6216c473583ef003e05bc06084dd084d01fe00188b9012e007c0ba816f00063c8c05280c113922814541807f034202a453b84cb0252319c3c18c548153192c35885b100063c8c07f8701025e39ac1b3874d00aa152c29e40a58662007c0b9817102ea0fbc0018f23087a02940548efb0b3202cc2658149138e21f453c8a0310f6068431f80b50f5e1ec43ba87290e7e08cc116819d05960b342bb820703ca0acc1c383fe816b0a2453d8a030c86383453e83850df902ce001801f093a3bec2cc864b07de029421e9071016601fc4e383d705621e5c3b98182816731240ae81571882455462a40a9939229dc2d6807f09960f5c09481530ca21002052c1750006029407f839504d239ac38040a5800613641448701084e39aa04bc003069d007e00f807f0126000c45c8c648127000c03dc189055a01ea00fc00301260ab4049801f099613441f780031cd64184027864b0d6216c44e389c909b2193438e85048127000c04988b91285007e6c4801f0127062403dc00321c60bf440f401f9b12000c1564007803e000e03d80070006194c35885b1229e) (q (ReplayFast.packedGroup 6 0x10e34e80428107139433186c90bca3bf47768fc51d521284342872b091d01e63cd87f1015501162628eab0daa105c75140418b3a166c0224007800e010403c8548808316d4110891100f223cc104866f0bd60d8c0258905125a197c75f85d308ee1fec3ff872d00822fbc0de892480f3048c2ee80070b6a0a6c3e782ef00f22fa408a87e90eba47e2040c66b02d9004654f859d002101f675586d5015501ee40181450296351202dcf43045e3d0201bc03700b6003203cc5dd0b6a083c3e78231060d01c62698d8880df13643ae8f2b0981000e00180a880d7000c050406580060192034c003117d019e001824a80c3000c04f405b8006144a02cc003104d015e001821a80ab000c745404d80062742025c003125501260018a72808f000c55040458006257a01ec003154900de0018356805b0e6c247402ba2aa449428240258cae0dac71d86c30ff20574175401f89be137426b84ed003e008401680370a0213fc89e803d006e44948378f57026e00ac6998dfd19ce37ec08480b90f02321c1568119004a080c8ba86cb00ba07540ec81cf1b4d00ae0069125026e132c0a687811886312c6408c83055a04640158203225a14bc63e403d806e021c7bc91251eae04dc46984cd00060c8418f912502de04e409282ad023243ac10182a122ea195488a82f1039e029201bc02f001a3de489e819f107d00b600184d7005a29fa017c7810b8900b601084d7003e04dc016802f0012080c0cf80e300f2000c071900501e61e0426a8f57006e00347bc82d9107e44548ba81cf05e2059c0338890806f0cc41a285c514c601244e3402f89ae08e426e801f0272135c01680d5005e015c3fb86d509aa396c53c8f2d14c500be26b84df150100b601084d7003e137c01b802d14220d0c0068f79005d00b601b802d09ba135c02b87f70daa3e3c5014037805a008426b801f09be2a0426b8137056e04e4329826f1bfa0a046fa83b1001234cc08484dd09da067c24a839911a6339c3c080f30f1214041ac8f79190e45d43758dfb08ae021421085a90b4a2b42017d13d01c63f44469402d803e04e406a401f804244f400f80450375007e89e84df09ba13b400f8e130a0213fc016802f1c2604640a1841d188500be7098119083a32a2016ce13023245d402e8081013200b40b288c1006e00940a68143001a33dc00e802f05ba353c1ba87490bc2089c4de80f9010500de625816318ad007e8008aab1069006e26681b6800f00dc001c0030036007c01e8137000e1a6c03b804700870c7c1f8401b800e006a00fc01f000623e201ec4e3000e0084025803d00b21cdc2ac8469008629ac0c4892d1e0613446c140438e6e0164025802109c60154003818900b6138c025873708d2156401e804d008635d433380d880b7012c27180070e6e156402c8021003e010c5008a090ae21ff436b82a9015d0166003803d1516138c53785d10042012c532801f140a01341ca827d0ab211a454289c9144606c432f81892376388c4008349147d00f6026804b003e138c003803d140a007c0038395000611a419b8a08809b012c2718289009a001c07b405582ea02bc7d0404b800e4134025865304fa4414258800b0001012e003904d0095010e02184ad06b20be400380550016010c46a87931221010e02a800706920164005804280b3190400380550cce0d9c00d4055808e194c882835909c6001c0c481b9206a01bc35980550b6211a40464055808e194c882835909c605f4057892d22ba249a025c0770085011e0038043118601da021c01f11f101061ad82b504121b643a1826d1d260ba417680b703ca0a5201dc83f1e72056a00fc01f000e00ec33386410d361a3c0cc868a80770b0c03b8928803f007c01d804109d20054834891a80830a2401d8926803f0544010866f0586007c02087f90f822412020c0410c721cec32586b5066235a4482404185ea241401dc66f0586007e03b8007812641a400f84e1018212741448043000d007e00f8003008d007e325849d0d6216fc35a91b71e1e0744001801f1e46001c2808055084e046c8c49171086641c42df84b10096008401d8f79008241cc030810f06da2bc2023c49d00f6141200fc047003e41a4531401f803e247a026c0af124d012e494801f14d1011e001828920d21c0426c82ad1cd6010e21380c0808341c446c8e6b01c604d42b08071096d00fe00a893a807720d4010403786760222002c005011e3b2a011c0f3056e008c01d8607006e0f4401f82b7004622ec1968607086a06bc2da82110cc221840d485d71fea01ac2b280f1078a016a01fc023056e00ec3038037007e080c011804307a200ec30386530aca0f2c23f403f807e0adc011803b11760cb430384350b5e029c22c830b1e72036c15b8023007622ec196806b0086141404a871b09d500fe15b8023007622ec196803f1cf900de02c8051006d00fe32981d2806f00dc026808a80770f440218023056e141425c89210076353419686db043e3d4201dc0230972141449082b7007e158c22983dc80470adc329832700460f4415b803b00820b7c1ee90c503fa47d2020c03b0b020adc034832d0046455473e83790e0a1a848298e47050a10a4025803f008e13aa01dc6a100d20a9c15b832d1cfa0f44382837904a2455405a804100760f72034c21906f2008c05180471f26) (ReplayFast.packedGroup 5 0x19401b80038012000c00b8009060a006c00180210d4201dc83880150cf239ac071804f002500560108159053e2102009c06f1fa1000e00984df00120c1400d86a11b920074479801505e6000a00ac0130012006c1828021002a008c6a790711a2a055c4458d6a8047002400d8305002a127401540158042331c00a90710cf100561568d4f02c641c468a40138012084c0098015001e0c5c02e801b060a008a00ac6a10026007447982f3001223e4109801b060a008c1f2805d0bd20054180402380ae372200ec00904b6006c2dd837904b9004e00483050036248447c86a1004206246b580550026241400e8929004624b40078049030e020402380751ea9008e01081cd020613c427a8fdd0ada009200ec91d02ea29ba00bc119003900560258929002e248a004c009006a0d1c00682131cfa002488a818922f20d6415b81af0a02008c007804511662aac12a880b029a0054001c4d90005008e023806c80130d1c0118021056e06bc6a686530d4209bc004803f040600ea01fc29f22aa158c28284b9124100ee01d87e7007e007c42d403f80760e6402c87e6802b0054020803f126a069c49f4065903e01940064043812e070200dc01b09be010a00dc87700ee01a418087d910ee006c26b86bc808701dc43b400f8bd6003a002c5eb000900462f58010800f001c021406d921e010a011c023008501ae1c78042806300c4021406180da010a02fc575008501761bb804280b7048c021404d8a9e010a024c5d90085011e2da8042808b17ac2b4403b8bd6157a009c6350951003e0c384e509d2004c479800f09be27b2007c01313d6010c00989e907b2110c00780208073110c0228ec6805b018403589208027137c04e80130cd61a842728039004200ec1ac804309d2011c024804d042a1284093802c808f096c15180430b3a098c02e8383088601143bc8f868073004c010804704b6353427486a10d1e049c1818e490071011e33582e70026398c33583c10a3d004e26f84e5008e004c03b4047813a13a4021866b0d420c3413088d5031221dc18288f91ad6015430e85071239010e02d8aa309be2a140108043124e04a402384df00e2017c0ba80790e06053a038c4c50871017e49380470686016c02f8aa30026282202fc10b008d016e49380211452197c1b58043008e13347c8404394f6135c5428047124e06247d08070807302b441a40058e6a06ac79281f70c9e03c4079803900be001201dc02109ca010c02d866308621b242f2803b1fae04dc0b2405b8d3a049a021c043090a198c364858b1cae3bf41e1805b03f5010e04180430106128433186c90b160cbc15f90ed01f5))) (q (q (ReplayFast.packedGroup 4 0x24840078005000224a400386670c8a1284173807f0d0a23e448d804d0c7a16a4267892502063aea000c011123e135c490800f0d7219bc31a80090316000c1018001124a246c0818e408023003c00884b10d720014009892100e2006c0e187f71d2e1e8c36a807d123604942228331124613ac02f80310031006e007865f1209004e007800500d6085c008800500d6000c473800f0042070c008830d0fee1b5470b88f90f223a5c2d58203000a01ac0078929123624944828f2d0d56248c19881ec8023003c002800706a5003e496800f1222001400384df09ca00b448f89290c6a008403984e9123a41f43cd87991dea1fbc4828f8d01a1003e007892d0cd60c343c8869d0541003e496821d00110016002800f003604dc0398b7b01a9003e00e8005801e004c02580330b8e0044001821711ce1aec3fd87f70daa385c47c81031252246c20280050d9a248a007c011001e24b2009c01b123d00460c5804b00361ae427480110026247c04d891c803b1a8406a401b8036138c26b89210d3e02bc48e80911246035403189288037139449640178e42000c88f4015a27a00a44a1401389be0272008c021007a003c27484df150e004c00a894f15a205d4269833d00210056010800f098a04b403380428027167452b891114a613140ba80388013) (ReplayFast.packedGroup 2 0x260058007804200240c4800680130024875868e80131a3c004811b0c8a199c0c04009801a1a3c03282d10c8a0624007813f0296002434e86630516158c09d8d5e80130624004400f8d1e019416886450312199c5cd824c8013008425683750726009a003c23f0029001639085628003012c008891f09ae)) (q (ReplayFast.packedGroup 1 0xc00485628007001c005800f02720a7c0108007001a0014017800322d644f400b914722ee0f7c1cc805300a23b2c0a580450d5d003e004807b0019) (ReplayFast.packedGroup 0 0x40038003000a007c03040078006016c06a4005803e0622001c01f0312))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22976 : (runProg 6 (evenMask 217) (s22976,get4 s22976 0) p22976).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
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
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h64 h74 h78 h79 h91 h96 h106 h107 h110 h111 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have good : Claims4 f s22976 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3976 u78 78) u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u53 Z1027 53),(R (R Z5340 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1948,(R (R Z6568 u64 64) u128 128),Z1948,Z1948⟩,(R Z2907 u128 128)⟩,⟨⟨Z249,(R (R Z4441 u32 32) u96 96),Z249,Z249⟩,⟨Z1176,(R (R Z5631 u32 32) u96 96),Z1176,Z1176⟩,⟨(R u111 (R u107 Z2220 107) 111),(R (R Z6873 u64 64) u128 128),(R u111 (R u107 Z2220 107) 111),(R u111 (R u107 Z2220 107) 111)⟩,Z3093⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4798 u78 78),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1436,Z5962,Z1436,Z1436⟩,⟨(R u111 Z2489 111),Z7195,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3456⟩,⟨⟨(R Z783 u32 32),(R (R (R Z4966 u32 32) u79 79) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u65 Z1692 65),Z6302,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2740 117),(R (R Z7473 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4052 u79 79),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1076,Z1076⟩,⟨Z1984,(R Z6658 u110 110),Z1984,Z1984⟩,(R u121 Z2930 121)⟩,⟨⟨Z303,Z4512,Z303,Z303⟩,⟨(R Z1229 u96 96),(R (R Z5648 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u107 (R u106 Z2271 106) 107),Z6921,(R u107 (R u106 Z2271 106) 107),(R u107 (R u106 Z2271 106) 107)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4831 u32 32) u78 78) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1481,Z6034,Z1481,Z1481⟩,⟨Z2608,Z7260,Z2608,Z2608⟩,Z3505⟩,⟨⟨Z882,(R Z5000 u79 79),Z882,Z882⟩,⟨(R Z1789 u43 43),Z6374,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u53 Z2757 53),(R Z7601 u110 110),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3759⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4116 u79 79),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1114,(R (R Z5515 u32 32) u96 96),Z1114,Z1114⟩,⟨Z2033,(R Z6727 u110 110),Z2033,Z2033⟩,(R u121 Z2973 121)⟩,⟨⟨(R u4 Z351 4),Z4684,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1282 u91 91),Z5692,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2346 u105 105) u110 110),(R (R Z6970 u64 64) u128 128),(R (R Z2346 u105 105) u110 110),(R (R Z2346 u105 105) u110 110)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z656,(R Z4851 u78 78),Z656,Z656⟩,⟨Z1518,Z6170,Z1518,Z1518⟩,⟨Z2669,(R Z7303 u110 110),Z2669,Z2669⟩,Z3575⟩,⟨⟨Z940,Z5108,Z940,Z940⟩,⟨(R u68 Z1848 68),Z6442,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2789 117),(R (R Z7696 u64 64) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3808⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4272,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1135,(R (R Z5587 u32 32) u96 96),Z1135,Z1135⟩,⟨Z2071,Z6787,Z2071,Z2071⟩,(R u57 Z3014 57)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z4750 u78 78) u79 79),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1346,Z5839,Z1346,Z1346⟩,⟨(R u111 Z2435 111),(R Z7027 u110 110),(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3353⟩,⟨⟨Z713,(R Z4893 u78 78),Z713,Z713⟩,⟨Z1567,Z6246,Z1567,Z1567⟩,⟨Z2714,(R (R Z7397 u64 64) u128 128),Z2714,Z2714⟩,Z3633⟩,⟨⟨(R u4 Z984 4),(R Z5214 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1907 117),Z6510,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2844 117),(R Z7783 u110 110),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4004 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1038 53),(R (R Z5348 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1957,(R (R Z6600 u64 64) u128 128),Z1957,Z1957⟩,(R Z2911 u128 128)⟩,⟨⟨Z258,(R (R Z4464 u32 32) u96 96),Z258,Z258⟩,⟨Z1180,(R (R Z5636 u32 32) u96 96),Z1180,Z1180⟩,⟨(R u111 (R u107 Z2232 107) 111),(R (R Z6883 u64 64) u128 128),(R u111 (R u107 Z2232 107) 111),(R u111 (R u107 Z2232 107) 111)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u4 Z555 4),(R (R Z4809 u78 78) u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1445 u91 91) u96 96),Z5978,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7201 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3469⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z4980 u32 32) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1724,Z6314,Z1724,Z1724⟩,⟨(R u117 Z2744 117),(R (R (R Z7485 u64 64) u110 110) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4068 u79 79),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1090,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1090,Z1090⟩,⟨(R u111 Z2005 111),(R Z6674 u110 110),(R u111 Z2005 111),(R u111 Z2005 111)⟩,(R u121 Z2935 121)⟩,⟨⟨(R Z329 u79 79),Z4548,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R Z1234 u96 96),(R (R Z5652 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u106 Z2279 106),(R (R Z6931 u64 64) u128 128),(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R Z3180 u64 64)⟩,⟨⟨Z603,(R (R (R Z4835 u32 32) u78 78) u96 96),Z603,Z603⟩,⟨Z1496,Z6050,Z1496,Z1496⟩,⟨Z2623,Z7266,Z2623,Z2623⟩,Z3534⟩,⟨⟨Z895,(R Z5038 u79 79),Z895,Z895⟩,⟨Z1814,Z6394,Z1814,Z1814⟩,⟨(R u53 Z2761 53),(R Z7639 u110 110),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4196 u91 91),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1118,(R (R Z5519 u32 32) u96 96),Z1118,Z1118⟩,⟨Z2046,(R Z6760 u110 110),Z2046,Z2046⟩,(R u121 Z2977 121)⟩,⟨⟨(R u68 Z365 68),Z4704,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1311 u10 10),Z5707,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2356,Z6992,Z2356,Z2356⟩,(R Z3259 u128 128)⟩,⟨⟨Z667,(R Z4857 u78 78),Z667,Z667⟩,⟨Z1533,Z6194,Z1533,Z1533⟩,⟨Z2690,(R Z7339 u110 110),Z2690,Z2690⟩,Z3583⟩,⟨⟨Z956,(R (R Z5120 u32 32) u96 96),Z956,Z956⟩,⟨(R u68 Z1859 68),Z6454,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2809 53),(R (R (R Z7729 u64 64) u110 110) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4328 u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1151,(R (R Z5595 u32 32) u96 96),Z1151,Z1151⟩,⟨Z2077,Z6820,Z2077,Z2077⟩,(R u121 Z3036 121)⟩,⟨⟨(R u65 Z427 65),(R Z4756 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1363,Z5849,Z1363,Z1363⟩,⟨(R u111 (R u107 Z2444 107) 111),(R (R Z7036 u64 64) u128 128),(R u111 (R u107 Z2444 107) 111),(R u111 (R u107 Z2444 107) 111)⟩,Z3372⟩,⟨⟨Z722,(R Z4901 u78 78),Z722,Z722⟩,⟨Z1571,Z6258,Z1571,Z1571⟩,⟨Z2718,(R Z7440 u110 110),Z2718,Z2718⟩,Z3642⟩,⟨⟨(R u4 Z990 4),(R (R Z5236 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1914 117),(R (R Z6532 u64 64) u128 128),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2848 117),(R Z7792 u110 110),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4020 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1056 117),Z5396,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1969,Z6630,Z1969,Z1969⟩,(R u57 Z2918 57)⟩,⟨⟨(R (R Z276 u66 66) u78 78),Z4472,(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨(R Z1203 u32 32),(R (R Z5640 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2242,Z6906,Z2242,Z2242⟩,Z3105⟩,⟨⟨(R u74 (R u68 Z574 68) 74),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u74 (R u68 Z574 68) 74),(R u74 (R u68 Z574 68) 74)⟩,⟨Z1469,Z5994,Z1469,Z1469⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7239,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3488⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4986 u32 32) u79 79) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 Z1743 106),Z6330,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2749 117),(R Z7518 u110 110),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4076 u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1100,(R Z5447 u91 91),Z1100,Z1100⟩,⟨(R u111 Z2011 111),(R Z6694 u110 110),(R u111 Z2011 111),(R u111 Z2011 111)⟩,(R u121 Z2943 121)⟩,⟨⟨Z334,Z4636,Z334,Z334⟩,⟨(R u57 Z1244 57),Z5680,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2295,Z6937,Z2295,Z2295⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨Z645,(R Z4841 u78 78),Z645,Z645⟩,⟨Z1500,Z6074,Z1500,Z1500⟩,⟨Z2660,(R Z7288 u110 110),Z2660,Z2660⟩,Z3543⟩,⟨⟨(R Z911 u66 66),(R Z5044 u79 79),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R u4 Z1827 4),Z6410,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2781 117),(R Z7656 u110 110),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3783⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4224,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1124,Z5534,Z1124,Z1124⟩,⟨Z2058,Z6769,Z2058,Z2058⟩,(R u121 Z2981 121)⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4736 u78 78) u79 79) u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u74 Z1317 74),Z5729,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2363,(R Z7005 u110 110),Z2363,Z2363⟩,Z3325⟩,⟨⟨Z676,(R Z4881 u78 78),Z676,Z676⟩,⟨(R Z1548 u96 96),(R Z6218 u110 110),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2699,Z7353,Z2699,Z2699⟩,Z3591⟩,⟨⟨(R Z968 u91 91),(R (R Z5125 u32 32) u96 96),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1864 68),(R Z6478 u110 110),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2820 53),(R (R Z7753 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4368 u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1158,(R (R Z5604 u32 32) u96 96),Z1158,Z1158⟩,⟨Z2081,(R (R Z6838 u64 64) u128 128),Z2081,Z2081⟩,Z3072⟩,⟨⟨(R u106 (R u74 Z476 74) 106),(R Z4767 u78 78),(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,⟨Z1396,Z5856,Z1396,Z1396⟩,⟨Z2467,Z7179,Z2467,Z2467⟩,Z3384⟩,⟨⟨Z759,(R (R (R Z4924 u32 32) u79 79) u96 96),Z759,Z759⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z6274,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R u53 Z2728 53),(R Z7449 u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3672⟩,⟨⟨(R u68 Z1006 68),(R (R Z5243 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1935,Z6546,Z1935,Z1935⟩,⟨(R Z2881 u64 64),(R (R (R Z7814 u64 64) u110 110) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4040 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1064 117),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1974 u110 110),(R (R Z6650 u64 64) u128 128),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u57 Z2926 57)⟩,⟨⟨Z281,Z4492,Z281,Z281⟩,⟨Z1211,(R (R Z5644 u32 32) u96 96),Z1211,Z1211⟩,⟨(R Z2267 u43 43),(R Z6913 u110 110),(R Z2267 u43 43),(R Z2267 u43 43)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u74 (R u68 Z583 68) 74),(R Z4822 u78 78),(R u74 (R u68 Z583 68) 74),(R u74 (R u68 Z583 68) 74)⟩,⟨Z1473,(R Z6014 u110 110),Z1473,Z1473⟩,⟨Z2582,(R Z7253 u110 110),Z2582,Z2582⟩,Z3498⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4990 u32 32) u79 79) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1761 u66 66),(R (R Z6346 u64 64) u128 128),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2753,(R (R Z7577 u64 64) u128 128),Z2753,Z2753⟩,Z3739⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4100 u79 79),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1104,(R Z5508 u91 91),Z1104,Z1104⟩,⟨(R u111 Z2023 111),(R (R Z6712 u64 64) u128 128),(R u111 Z2023 111),(R u111 Z2023 111)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u4 Z341 4),Z4660,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1270 121),Z5687,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2319 u47 47),Z6944,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3211⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4845 u78 78),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1508,(R Z6086 u110 110),Z1508,Z1508⟩,⟨Z2665,Z7295,Z2665,Z2665⟩,Z3550⟩,⟨⟨Z917,(R (R Z5075 u32 32) u96 96),Z917,Z917⟩,⟨(R u4 Z1834 4),Z6422,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2785 117),(R (R Z7677 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4244,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1128,Z5568,Z1128,Z1128⟩,⟨Z2066,Z6781,Z2066,Z2066⟩,(R u57 Z3001 57)⟩,⟨⟨(R u68 Z379 68),(R (R Z4744 u78 78) u79 79),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u74 Z1326 74),Z5819,(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨(R u111 Z2429 111),Z7016,(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3339⟩,⟨⟨Z707,(R Z4889 u78 78),Z707,Z707⟩,⟨Z1553,Z6234,Z1553,Z1553⟩,⟨Z2706,(R (R Z7369 u64 64) u128 128),Z2706,Z2706⟩,Z3596⟩,⟨⟨(R u4 Z976 4),Z5177,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1885 53),(R (R Z6491 u64 64) u128 128),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2834 117),(R (R (R Z7765 u64 64) u110 110) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z4428 u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1163,(R (R Z5626 u32 32) u96 96),Z1163,Z1163⟩,⟨(R u106 Z2176 106),(R Z6852 u110 110),(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3076⟩,⟨⟨Z499,(R (R (R Z4786 u32 32) u78 78) u96 96),Z499,Z499⟩,⟨Z1404,Z5865,Z1404,Z1404⟩,⟨(R (R Z2478 u47 47) u64 64),Z7189,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,Z3427⟩,⟨⟨Z767,(R Z4936 u79 79),Z767,Z767⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R Z6290 u64 64) u128 128),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨(R u53 Z2736 53),(R (R Z7460 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3682⟩,⟨⟨(R u68 Z1013 68),Z5251,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1942,Z6564,Z1942,Z1942⟩,⟨Z2898,(R Z7838 u110 110),Z2898,Z2898⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3992 u78 78) u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u53 Z1030 53),(R (R Z5344 u32 32) u96 96),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1949,Z6578,Z1949,Z1949⟩,Z2908⟩,⟨⟨Z250,(R (R Z4444 u32 32) u96 96),Z250,Z250⟩,⟨Z1177,(R (R Z5632 u32 32) u96 96),Z1177,Z1177⟩,⟨(R u111 (R u107 Z2221 107) 111),(R (R Z6877 u64 64) u128 128),(R u111 (R u107 Z2221 107) 111),(R u111 (R u107 Z2221 107) 111)⟩,Z3098⟩,⟨⟨Z546,(R (R Z4799 u78 78) u91 91),Z546,Z546⟩,⟨(R (R Z1441 u91 91) u96 96),Z5966,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2498,Z7196,Z2498,Z2498⟩,Z3458⟩,⟨⟨(R Z784 u32 32),(R Z4972 u79 79),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1706 u105 105),Z6306,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R u117 Z2741 117),(R Z7475 u110 110),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3692⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4056 u79 79),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1079,(R (R (R Z5436 u32 32) u91 91) u96 96),Z1079,Z1079⟩,⟨(R Z1998 u47 47),Z6666,(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u121 Z2931 121)⟩,⟨⟨Z304,Z4528,Z304,Z304⟩,⟨(R Z1230 u96 96),(R (R Z5649 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u107 (R u106 Z2272 106) 107),Z6923,(R u107 (R u106 Z2272 106) 107),(R u107 (R u106 Z2272 106) 107)⟩,Z3158⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1485,Z6038,Z1485,Z1485⟩,⟨Z2610,(R Z7261 u110 110),Z2610,Z2610⟩,Z3506⟩,⟨⟨Z885,(R Z5008 u79 79),Z885,Z885⟩,⟨(R u107 Z1802 107),Z6378,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u53 Z2758 53),(R (R Z7604 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4120 u79 79),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1115,(R (R Z5516 u32 32) u96 96),Z1115,Z1115⟩,⟨Z2038,(R (R Z6730 u64 64) u128 128),Z2038,Z2038⟩,(R u121 Z2974 121)⟩,⟨⟨(R u4 Z352 4),Z4688,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1288,Z5693,Z1288,Z1288⟩,⟨Z2350,Z6973,Z2350,Z2350⟩,(R Z3237 u47 47)⟩,⟨⟨Z661,(R Z4853 u78 78),Z661,Z661⟩,⟨Z1519,Z6174,Z1519,Z1519⟩,⟨Z2671,Z7305,Z2671,Z2671⟩,Z3579⟩,⟨⟨Z941,(R (R Z5115 u32 32) u96 96),Z941,Z941⟩,⟨(R u68 Z1851 68),(R (R Z6446 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2806,(R Z7701 u110 110),Z2806,Z2806⟩,Z3809⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4309,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1137,(R (R Z5590 u32 32) u96 96),Z1137,Z1137⟩,⟨Z2072,(R Z6789 u110 110),Z2072,Z2072⟩,(R u121 Z3026 121)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z4753 u78 78) u91 91),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1347,Z5841,Z1347,Z1347⟩,⟨(R u111 (R u107 Z2438 107) 111),(R (R Z7030 u64 64) u128 128),(R u111 (R u107 Z2438 107) 111),(R u111 (R u107 Z2438 107) 111)⟩,Z3355⟩,⟨⟨Z716,(R Z4894 u78 78),Z716,Z716⟩,⟨Z1568,Z6250,Z1568,Z1568⟩,⟨Z2715,Z7425,Z2715,Z2715⟩,Z3637⟩,⟨⟨(R u4 Z986 4),(R Z5220 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1909 117),Z6514,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2845 117),(R (R Z7786 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4008 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1041 53),(R (R Z5349 u32 32) u96 96),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1962,Z6602,Z1962,Z1962⟩,(R u57 Z2914 57)⟩,⟨⟨Z264,(R (R Z4465 u32 32) u96 96),Z264,Z264⟩,⟨Z1181,(R (R Z5637 u32 32) u96 96),Z1181,Z1181⟩,⟨(R u111 (R u107 Z2233 107) 111),Z6901,(R u111 (R u107 Z2233 107) 111),(R u111 (R u107 Z2233 107) 111)⟩,Z3102⟩,⟨⟨(R u4 Z563 4),(R (R Z4810 u78 78) u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1446 u96 96),Z5982,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7226 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3470⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z4983 u32 32) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R Z1734 u42 42),Z6318,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2745 117),(R (R Z7488 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3727⟩⟩,⟨⟨⟨Z88,(R (R (R Z4069 u32 32) u79 79) u96 96),Z88,Z88⟩,⟨Z1093,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1093,Z1093⟩,⟨Z2007,Z6682,Z2007,Z2007⟩,(R u121 Z2936 121)⟩,⟨⟨Z330,Z4552,Z330,Z330⟩,⟨Z1235,Z5655,Z1235,Z1235⟩,⟨(R u106 Z2280 106),Z6933,(R u106 Z2280 106),(R u106 Z2280 106)⟩,(R Z3181 u64 64)⟩,⟨⟨Z609,(R (R (R Z4836 u32 32) u78 78) u96 96),Z609,Z609⟩,⟨Z1497,Z6054,Z1497,Z1497⟩,⟨Z2634,(R Z7274 u110 110),Z2634,Z2634⟩,Z3536⟩,⟨⟨Z899,(R Z5040 u79 79),Z899,Z899⟩,⟨Z1818,(R (R Z6398 u64 64) u128 128),Z1818,Z1818⟩,⟨(R u53 Z2762 53),(R (R Z7642 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4201 u32 32) u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1119,(R (R Z5520 u32 32) u96 96),Z1119,Z1119⟩,⟨Z2052,(R (R Z6763 u64 64) u128 128),Z2052,Z2052⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u68 Z366 68),Z4716,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1313 u10 10),Z5725,(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2357,(R Z6997 u110 110),Z2357,Z2357⟩,Z3317⟩,⟨⟨Z668,(R Z4876 u78 78),Z668,Z668⟩,⟨Z1535,Z6206,Z1535,Z1535⟩,⟨Z2693,(R (R Z7342 u64 64) u128 128),Z2693,Z2693⟩,Z3585⟩,⟨⟨(R Z964 u91 91),(R (R Z5121 u32 32) u96 96),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1860 68),Z6466,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2810 53),(R Z7737 u110 110),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4340 u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1153,(R (R Z5597 u32 32) u96 96),Z1153,Z1153⟩,⟨Z2078,(R Z6825 u110 110),Z2078,Z2078⟩,(R u121 (R u107 Z3037 107) 121)⟩,⟨⟨(R u65 Z430 65),(R Z4761 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1364,Z5852,Z1364,Z1364⟩,⟨(R u111 (R Z2451 u79 79) 111),Z7173,(R u111 (R Z2451 u79 79) 111),(R u111 (R Z2451 u79 79) 111)⟩,Z3373⟩,⟨⟨(R Z729 u47 47),(R Z4903 u78 78),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1572,Z6260,Z1572,Z1572⟩,⟨(R u53 Z2721 53),(R (R Z7443 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3644⟩,⟨⟨(R u68 Z999 68),(R (R Z5239 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1917 117),Z6534,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2859,(R (R (R Z7793 u64 64) u110 110) u128 128),Z2859,Z2859⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4027 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1058 117),Z5407,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1971 u110 110),Z6634,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u57 Z2920 57)⟩,⟨⟨(R Z277 u66 66),Z4484,(R Z277 u66 66),(R Z277 u66 66)⟩,⟨(R Z1207 u32 32),(R (R Z5641 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2259,Z6908,Z2259,Z2259⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z577 68),(R Z4814 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1470,Z6002,Z1470,Z1470⟩,⟨Z2560,(R Z7244 u110 110),Z2560,Z2560⟩,Z3489⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4987 u32 32) u79 79) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u106 Z1746 106),(R Z6334 u110 110),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2750 117),(R (R Z7530 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4080 u79 79),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1101,(R Z5462 u91 91),Z1101,Z1101⟩,⟨(R u111 Z2012 111),(R (R (R Z6698 u64 64) u110 110) u128 128),(R u111 Z2012 111),(R u111 Z2012 111)⟩,(R u121 (R Z2945 u105 105) 121)⟩,⟨⟨(R u4 Z335 4),Z4640,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1245 57),Z5681,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2313,Z6939,Z2313,Z2313⟩,(R Z3206 u128 128)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4842 u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1505,Z6077,Z1505,Z1505⟩,⟨Z2661,(R (R (R Z7289 u64 64) u110 110) u128 128),Z2661,Z2661⟩,Z3545⟩,⟨⟨(R Z913 u66 66),(R Z5045 u79 79),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u4 Z1828 4),Z6412,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2782 117),(R (R Z7659 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4228,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1125,Z5539,Z1125,Z1125⟩,⟨Z2059,Z6770,Z2059,Z2059⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R u68 Z373 68),(R (R Z4737 u78 78) u79 79),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u74 Z1320 74),Z5730,(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨Z2364,(R (R Z7008 u64 64) u128 128),Z2364,Z2364⟩,Z3327⟩,⟨⟨(R Z677 u10 10),(R Z4883 u78 78),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨(R (R Z1549 u78 78) u96 96),Z6226,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2703,(R Z7358 u110 110),Z2703,Z2703⟩,Z3593⟩,⟨⟨(R Z969 u91 91),(R (R Z5126 u32 32) u96 96),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1871,Z6486,Z1871,Z1871⟩,⟨(R u53 Z2821 53),(R Z7755 u110 110),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4372 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1160,(R (R Z5606 u32 32) u96 96),Z1160,Z1160⟩,⟨Z2082,Z6842,Z2082,Z2082⟩,(R Z3073 u64 64)⟩,⟨⟨(R u106 (R u74 Z482 74) 106),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,⟨Z1397,Z5859,Z1397,Z1397⟩,⟨Z2469,Z7181,Z2469,Z2469⟩,Z3385⟩,⟨⟨Z760,(R Z4930 u79 79),Z760,Z760⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z6278 u110 110),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u53 Z2729 53),(R (R Z7452 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3675⟩,⟨⟨(R u68 Z1008 68),(R (R Z5244 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1937,(R Z6554 u110 110),Z1937,Z1937⟩,⟨(R Z2883 u64 64),(R Z7828 u110 110),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4041 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1065 117),(R Z5424 u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1975 u110 110),(R (R Z6652 u64 64) u128 128),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u57 Z2927 57)⟩,⟨⟨Z291,Z4496,Z291,Z291⟩,⟨Z1212,(R (R Z5645 u32 32) u96 96),Z1212,Z1212⟩,⟨(R Z2268 u42 42),(R (R Z6916 u64 64) u128 128),(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u74 (R u68 Z586 68) 74),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u74 (R u68 Z586 68) 74),(R u74 (R u68 Z586 68) 74)⟩,⟨Z1474,Z6022,Z1474,Z1474⟩,⟨Z2585,(R (R Z7256 u64 64) u128 128),Z2585,Z2585⟩,Z3500⟩,⟨⟨Z864,(R Z4991 u79 79),Z864,Z864⟩,⟨Z1765,(R (R Z6348 u64 64) u128 128),Z1765,Z1765⟩,⟨(R u53 Z2754 53),(R (R Z7587 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4104 u79 79),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1105,(R (R Z5509 u32 32) u96 96),Z1105,Z1105⟩,⟨Z2026,Z6716,Z2026,Z2026⟩,(R u57 Z2951 57)⟩,⟨⟨(R u4 Z345 4),Z4672,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1271 121),Z5688,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2320,(R (R Z6945 u64 64) u128 128),Z2320,Z2320⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R Z650 u78 78),(R Z4846 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1509,Z6094,Z1509,Z1509⟩,⟨Z2666,Z7296,Z2666,Z2666⟩,Z3566⟩,⟨⟨Z924,Z5087,Z924,Z924⟩,⟨(R u4 Z1836 4),Z6426,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2786 117),(R (R Z7681 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),Z4248,(R u68 (R Z174 u66 66) 68),(R u68 (R Z174 u66 66) 68)⟩,⟨Z1129,Z5570,Z1129,Z1129⟩,⟨Z2067,Z6782,Z2067,Z2067⟩,(R u57 Z3003 57)⟩,⟨⟨Z384,(R (R Z4747 u78 78) u79 79),Z384,Z384⟩,⟨(R u74 Z1328 74),Z5821,(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R u111 Z2430 111),(R (R Z7021 u64 64) u128 128),(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3341⟩,⟨⟨Z708,(R Z4890 u78 78),Z708,Z708⟩,⟨Z1564,Z6236,Z1564,Z1564⟩,⟨Z2709,(R (R Z7387 u64 64) u128 128),Z2709,Z2709⟩,Z3613⟩,⟨⟨(R u4 Z978 4),Z5192,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1900 117),(R (R Z6492 u64 64) u128 128),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2835 117),(R (R Z7768 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3861⟩⟩,⟨⟨⟨Z225,(R (R Z4437 u32 32) u96 96),Z225,Z225⟩,⟨Z1164,(R (R Z5628 u32 32) u96 96),Z1164,Z1164⟩,⟨(R u106 (R u74 Z2177 74) 106),(R (R Z6862 u64 64) u128 128),(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,Z3086⟩,⟨⟨Z514,(R Z4793 u78 78),Z514,Z514⟩,⟨(R Z1415 u32 32),Z5866,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2480 u64 64),Z7190,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3428⟩,⟨⟨Z771,(R (R (R Z4939 u32 32) u79 79) u96 96),Z771,Z771⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z6292 u64 64) u128 128),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u117 Z2737 117),Z7462,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3684⟩,⟨⟨(R u68 Z1015 68),Z5256,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1944,(R (R Z6565 u64 64) u128 128),Z1944,Z1944⟩,⟨Z2901,(R (R (R Z7839 u64 64) u110 110) u128 128),Z2901,Z2901⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3996 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1032 53),(R (R Z5345 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1950,Z6594,Z1950,Z1950⟩,(R Z2909 u128 128)⟩,⟨⟨Z251,(R (R Z4452 u32 32) u96 96),Z251,Z251⟩,⟨Z1178,(R (R Z5634 u32 32) u96 96),Z1178,Z1178⟩,⟨(R u111 (R u107 Z2222 107) 111),(R Z6879 u110 110),(R u111 (R u107 Z2222 107) 111),(R u111 (R u107 Z2222 107) 111)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u4 Z551 4),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1442 u91 91) u96 96),Z5970,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z7198 u110 110),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3460⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4975 u79 79),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1712,Z6310,Z1712,Z1712⟩,⟨(R u117 Z2742 117),(R (R Z7478 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3694⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4060 u79 79),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1087,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1087,Z1087⟩,⟨(R Z2001 u47 47),(R (R Z6670 u64 64) u128 128),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u121 Z2932 121)⟩,⟨⟨Z310,Z4532,Z310,Z310⟩,⟨(R Z1232 u96 96),(R (R Z5650 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u107 Z2274 107),Z6925,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3175⟩,⟨⟨Z599,(R (R (R Z4833 u32 32) u78 78) u96 96),Z599,Z599⟩,⟨Z1487,Z6042,Z1487,Z1487⟩,⟨Z2611,Z7263,Z2611,Z2611⟩,Z3527⟩,⟨⟨Z887,(R Z5029 u79 79),Z887,Z887⟩,⟨(R u107 Z1805 107),Z6382,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u53 Z2759 53),(R Z7628 u110 110),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4140 u32 32) u96 96),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1116,(R (R Z5517 u32 32) u96 96),Z1116,Z1116⟩,⟨Z2042,Z6755,Z2042,Z2042⟩,(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨(R u4 Z353 4),Z4692,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1299,Z5695,Z1299,Z1299⟩,⟨Z2351,(R (R Z6981 u64 64) u128 128),Z2351,Z2351⟩,(R u111 Z3254 111)⟩,⟨⟨Z662,(R Z4854 u78 78),Z662,Z662⟩,⟨Z1520,Z6178,Z1520,Z1520⟩,⟨Z2677,(R (R Z7306 u64 64) u128 128),Z2677,Z2677⟩,Z3581⟩,⟨⟨Z943,(R (R Z5116 u32 32) u96 96),Z943,Z943⟩,⟨(R u68 Z1854 68),(R (R Z6448 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2807 53),(R (R Z7704 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R (R Z4320 u32 32) u91 91) u96 96),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1143,(R (R Z5591 u32 32) u96 96),Z1143,Z1143⟩,⟨Z2073,(R (R Z6792 u64 64) u128 128),Z2073,Z2073⟩,(R u121 Z3027 121)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4754 u78 78),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1349,Z5842,Z1349,Z1349⟩,⟨(R u111 (R u107 Z2439 107) 111),(R Z7032 u110 110),(R u111 (R u107 Z2439 107) 111),(R u111 (R u107 Z2439 107) 111)⟩,Z3357⟩,⟨⟨Z717,(R Z4895 u78 78),Z717,Z717⟩,⟨Z1569,Z6254,Z1569,Z1569⟩,⟨Z2716,(R Z7430 u110 110),Z2716,Z2716⟩,Z3639⟩,⟨⟨(R u4 Z987 4),(R (R Z5222 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1911 117),(R Z6518 u110 110),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2846 117),(R Z7787 u110 110),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4017 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u53 Z1043 53),(R (R Z5350 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1963,(R (R Z6626 u64 64) u128 128),Z1963,Z1963⟩,(R u57 Z2916 57)⟩,⟨⟨Z270,(R (R Z4467 u32 32) u96 96),Z270,Z270⟩,⟨Z1182,(R (R Z5638 u32 32) u96 96),Z1182,Z1182⟩,⟨(R u111 (R u107 Z2234 107) 111),Z6902,(R u111 (R u107 Z2234 107) 111),(R u111 (R u107 Z2234 107) 111)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u4 Z564 4),(R (R Z4811 u78 78) u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1447,Z5986,Z1447,Z1447⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7229,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3471⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R (R Z4984 u32 32) u79 79) u96 96),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R Z1736 u42 42),Z6322,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2747 117),(R Z7508 u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4071 u32 32) u79 79) u96 96),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1097,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1097,Z1097⟩,⟨(R u111 Z2008 111),(R (R Z6686 u64 64) u128 128),(R u111 Z2008 111),(R u111 Z2008 111)⟩,(R u121 Z2938 121)⟩,⟨⟨(R Z332 u79 79),Z4628,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u57 Z1239 57),Z5660,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2284 106),Z6934,(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R Z3182 u64 64)⟩,⟨⟨Z615,(R (R (R Z4837 u32 32) u78 78) u96 96),Z615,Z615⟩,⟨Z1498,Z6058,Z1498,Z1498⟩,⟨Z2635,(R Z7279 u110 110),Z2635,Z2635⟩,Z3540⟩,⟨⟨Z901,(R Z5041 u79 79),Z901,Z901⟩,⟨(R u4 Z1822 4),Z6402,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2763 53),(R Z7648 u110 110),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4203 u32 32) u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1122,Z5525,Z1122,Z1122⟩,⟨Z2055,Z6767,Z2055,Z2055⟩,(R u121 Z2979 121)⟩,⟨⟨(R u68 Z367 68),Z4724,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1314 u10 10),Z5726,(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨Z2358,(R (R Z7000 u64 64) u128 128),Z2358,Z2358⟩,Z3319⟩,⟨⟨Z672,(R Z4879 u78 78),Z672,Z672⟩,⟨Z1544,Z6210,Z1544,Z1544⟩,⟨Z2694,(R Z7349 u110 110),Z2694,Z2694⟩,Z3586⟩,⟨⟨Z966,(R (R Z5123 u32 32) u96 96),Z966,Z966⟩,⟨(R u68 Z1862 68),Z6470,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2817 53),(R (R Z7740 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4344 u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1155,(R (R Z5600 u32 32) u96 96),Z1155,Z1155⟩,⟨Z2079,(R (R Z6828 u64 64) u128 128),Z2079,Z2079⟩,(R u121 (R u107 Z3039 107) 121)⟩,⟨⟨(R u74 Z469 74),(R Z4764 u78 78),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨Z1367,Z5854,Z1367,Z1367⟩,⟨Z2454,Z7176,Z2454,Z2454⟩,Z3375⟩,⟨⟨(R Z730 u47 47),(R Z4904 u79 79),(R Z730 u47 47),(R Z730 u47 47)⟩,⟨Z1573,Z6266,Z1573,Z1573⟩,⟨(R u53 Z2724 53),Z7444,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3647⟩,⟨⟨(R u68 Z1002 68),(R (R Z5240 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1919,Z6542,Z1919,Z1919⟩,⟨Z2878,(R (R Z7796 u64 64) u128 128),Z2878,Z2878⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4028 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1059 117),Z5411,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1972 u110 110),(R Z6638 u110 110),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u57 Z2921 57)⟩,⟨⟨(R (R Z279 u66 66) u78 78),Z4487,(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨(R Z1208 u32 32),(R (R Z5642 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R Z2264 u42 42) u43 43),Z6910,(R (R Z2264 u42 42) u43 43),(R (R Z2264 u42 42) u43 43)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z580 68),(R Z4819 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1471,Z6006,Z1471,Z1471⟩,⟨Z2576,(R (R Z7247 u64 64) u128 128),Z2576,Z2576⟩,Z3495⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4988 u32 32) u79 79) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u106 Z1749 106),(R Z6336 u110 110),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u117 Z2751 117),(R Z7535 u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4092 u79 79),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1102,(R Z5490 u91 91),Z1102,Z1102⟩,⟨Z2013,(R (R (R Z6700 u64 64) u110 110) u128 128),Z2013,Z2013⟩,(R u57 Z2947 57)⟩,⟨⟨(R u4 Z339 4),Z4652,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1248 57),Z5683,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2316 u47 47),Z6940,(R Z2316 u47 47),(R Z2316 u47 47)⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4843 u78 78),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1506,Z6078,Z1506,Z1506⟩,⟨Z2662,(R (R Z7292 u64 64) u128 128),Z2662,Z2662⟩,Z3546⟩,⟨⟨(R Z914 u66 66),(R Z5048 u79 79),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R u4 Z1831 4),Z6414,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2783 117),(R (R Z7666 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4232,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1126,Z5559,Z1126,Z1126⟩,⟨Z2060,(R Z6775 u110 110),Z2060,Z2060⟩,Z2999⟩,⟨⟨(R u68 Z377 68),(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u74 Z1322 74),Z5732,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2368,Z7010,Z2368,Z2368⟩,Z3331⟩,⟨⟨(R Z678 u10 10),(R Z4887 u78 78),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z6230 u64 64) u128 128),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2704,(R (R Z7361 u64 64) u128 128),Z2704,Z2704⟩,Z3594⟩,⟨⟨Z970,Z5131,Z970,Z970⟩,⟨(R u53 Z1874 53),(R (R Z6489 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2822 53),(R (R Z7758 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z214 65),Z4376,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1161,(R (R Z5607 u32 32) u96 96),Z1161,Z1161⟩,⟨(R u57 Z2100 57),(R Z6844 u110 110),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R Z3074 u64 64)⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u78 78),(R Z4773 u78 78),(R (R u74 (R Z487 u66 66) 74) u78 78),(R (R u74 (R Z487 u66 66) 74) u78 78)⟩,⟨Z1398,Z5860,Z1398,Z1398⟩,⟨Z2472,(R Z7184 u110 110),Z2472,Z2472⟩,Z3422⟩,⟨⟨Z762,(R Z4934 u79 79),Z762,Z762⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z6280 u110 110),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R u53 Z2732 53),Z7455,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3677⟩,⟨⟨(R u68 Z1010 68),(R (R Z5245 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1939,(R Z6556 u110 110),Z1939,Z1939⟩,⟨Z2892,(R (R (R Z7829 u64 64) u110 110) u128 128),Z2892,Z2892⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4043 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1067 117),(R Z5429 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1976 u110 110),Z6654,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u57 Z2928 57)⟩,⟨⟨Z301,Z4500,Z301,Z301⟩,⟨Z1218,(R (R Z5646 u32 32) u96 96),Z1218,Z1218⟩,⟨(R u107 (R u106 Z2269 106) 107),Z6917,(R u107 (R u106 Z2269 106) 107),(R u107 (R u106 Z2269 106) 107)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u74 (R u68 Z587 68) 74),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u74 (R u68 Z587 68) 74),(R u74 (R u68 Z587 68) 74)⟩,⟨Z1476,(R (R Z6026 u64 64) u128 128),Z1476,Z1476⟩,⟨Z2602,Z7257,Z2602,Z2602⟩,Z3501⟩,⟨⟨Z869,(R Z4995 u79 79),Z869,Z869⟩,⟨(R Z1787 u43 43),Z6350,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u53 Z2755 53),Z7588,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4108 u79 79),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1110,(R (R Z5513 u32 32) u96 96),Z1110,Z1110⟩,⟨Z2030,Z6719,Z2030,Z2030⟩,(R u57 Z2953 57)⟩,⟨⟨(R u4 Z346 4),Z4676,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1279 121),Z5689,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2321 u47 47),(R (R Z6958 u64 64) u128 128),(R Z2321 u47 47),(R Z2321 u47 47)⟩,(R Z3233 u64 64)⟩,⟨⟨Z654,(R Z4847 u78 78),Z654,Z654⟩,⟨Z1510,(R (R Z6098 u64 64) u128 128),Z1510,Z1510⟩,⟨Z2667,Z7298,Z2667,Z2667⟩,Z3568⟩,⟨⟨Z935,(R (R (R Z5089 u32 32) u91 91) u96 96),Z935,Z935⟩,⟨(R u4 Z1837 4),Z6430,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2787 117),(R (R (R Z7684 u64 64) u110 110) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3803⟩⟩,⟨⟨⟨Z175,(R (R Z4264 u32 32) u96 96),Z175,Z175⟩,⟨Z1132,Z5575,Z1132,Z1132⟩,⟨Z2068,Z6784,Z2068,Z2068⟩,(R u57 Z3010 57)⟩,⟨⟨Z387,(R (R Z4748 u78 78) u79 79),Z387,Z387⟩,⟨(R u74 Z1331 74),Z5826,(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨(R u111 (R u107 Z2432 107) 111),(R Z7023 u110 110),(R u111 (R u107 Z2432 107) 111),(R u111 (R u107 Z2432 107) 111)⟩,Z3351⟩,⟨⟨Z710,(R Z4891 u78 78),Z710,Z710⟩,⟨Z1565,Z6238,Z1565,Z1565⟩,⟨Z2710,(R (R Z7391 u64 64) u128 128),Z2710,Z2710⟩,Z3620⟩,⟨⟨(R u4 Z980 4),(R (R Z5195 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1903 117),Z6494,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2836 117),(R Z7772 u110 110),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3862⟩⟩,⟨⟨⟨Z228,(R (R Z4439 u32 32) u96 96),Z228,Z228⟩,⟨Z1165,(R (R Z5629 u32 32) u96 96),Z1165,Z1165⟩,⟨(R u106 (R u74 Z2178 74) 106),(R (R Z6868 u64 64) u128 128),(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,Z3087⟩,⟨⟨(R Z515 u43 43),(R Z4794 u78 78),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1420 u32 32),Z5867,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u111 Z2485 111),Z7191,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3430⟩,⟨⟨(R Z779 u32 32),(R (R (R (R Z4953 u32 32) u79 79) u91 91) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u1 Z1663 1),Z6294,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2738 117),(R Z7464 u110 110),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3686⟩,⟨⟨(R u68 Z1016 68),Z5296,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1945,(R (R Z6566 u64 64) u128 128),Z1945,Z1945⟩,⟨Z2904,(R (R (R Z7845 u64 64) u110 110) u128 128),Z2904,Z2904⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1033 53),(R (R Z5346 u32 32) u96 96),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1954,(R (R Z6598 u64 64) u128 128),Z1954,Z1954⟩,(R Z2910 u128 128)⟩,⟨⟨Z254,(R (R Z4461 u32 32) u96 96),Z254,Z254⟩,⟨Z1179,(R (R Z5635 u32 32) u96 96),Z1179,Z1179⟩,⟨(R u107 Z2225 107),(R (R (R Z6880 u64 64) u110 110) u128 128),(R u107 Z2225 107),(R u107 Z2225 107)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u4 Z554 4),(R (R Z4801 u78 78) u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1443 u91 91) u96 96),Z5974,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7200,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3465⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R (R Z4979 u32 32) u79 79) u96 96),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1718,Z6312,Z1718,Z1718⟩,⟨(R u117 Z2743 117),(R (R Z7482 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3725⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4064 u79 79) u91 91),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1088,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1088,Z1088⟩,⟨(R Z2002 u47 47),(R (R Z6672 u64 64) u128 128),(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z328 u79 79),Z4544,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1233 u96 96),(R (R Z5651 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u107 Z2278 107),(R Z6928 u110 110),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R Z3179 u64 64)⟩,⟨⟨Z602,(R (R (R Z4834 u32 32) u78 78) u96 96),Z602,Z602⟩,⟨Z1495,Z6046,Z1495,Z1495⟩,⟨Z2613,(R (R Z7264 u64 64) u128 128),Z2613,Z2613⟩,Z3531⟩,⟨⟨Z888,(R Z5034 u79 79),Z888,Z888⟩,⟨(R u107 Z1808 107),(R Z6386 u110 110),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u53 Z2760 53),(R (R (R Z7629 u64 64) u110 110) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4164,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1117,(R (R Z5518 u32 32) u96 96),Z1117,Z1117⟩,⟨Z2044,Z6758,Z2044,Z2044⟩,(R u121 Z2976 121)⟩,⟨⟨(R u68 Z361 68),Z4700,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1310,Z5699,Z1310,Z1310⟩,⟨Z2352,(R (R Z6991 u64 64) u128 128),Z2352,Z2352⟩,(R u111 Z3256 111)⟩,⟨⟨Z666,(R Z4855 u78 78),Z666,Z666⟩,⟨Z1531,Z6190,Z1531,Z1531⟩,⟨Z2684,(R (R Z7319 u64 64) u128 128),Z2684,Z2684⟩,Z3582⟩,⟨⟨Z950,(R (R Z5119 u32 32) u96 96),Z950,Z950⟩,⟨(R u68 Z1857 68),Z6450,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2808 53),(R (R Z7722 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4324 u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1146,(R (R Z5594 u32 32) u96 96),Z1146,Z1146⟩,⟨Z2076,(R Z6802 u110 110),Z2076,Z2076⟩,(R u121 (R u107 Z3028 107) 121)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1358,Z5843,Z1358,Z1358⟩,⟨(R u111 Z2441 111),(R (R (R Z7033 u64 64) u110 110) u128 128),(R u111 Z2441 111),(R u111 Z2441 111)⟩,Z3359⟩,⟨⟨Z719,(R Z4898 u78 78),Z719,Z719⟩,⟨Z1570,Z6256,Z1570,Z1570⟩,⟨Z2717,(R (R Z7433 u64 64) u128 128),Z2717,Z2717⟩,Z3641⟩,⟨⟨(R u4 Z989 4),(R (R Z5235 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1913 117),(R (R Z6530 u64 64) u128 128),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2847 117),(R (R Z7790 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4019 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1053 117),(R (R Z5351 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1966,(R (R Z6628 u64 64) u128 128),Z1966,Z1966⟩,(R u57 Z2917 57)⟩,⟨⟨(R (R Z275 u66 66) u78 78),(R (R Z4468 u32 32) u96 96),(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨Z1186,(R (R Z5639 u32 32) u96 96),Z1186,Z1186⟩,⟨(R u107 (R Z2239 u105 105) 107),Z6905,(R u107 (R Z2239 u105 105) 107),(R u107 (R Z2239 u105 105) 107)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u4 Z566 4),(R (R Z4812 u78 78) u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1450,Z5990,Z1450,Z1450⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7237 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3472⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R (R Z4985 u32 32) u79 79) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R Z1738 u42 42),Z6326,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u117 Z2748 117),(R (R Z7511 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3732⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z4072 u32 32) u79 79) u96 96),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1098,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1098,Z1098⟩,⟨Z2010,(R (R Z6688 u64 64) u128 128),Z2010,Z2010⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z333 u79 79),Z4632,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u57 Z1242 57),Z5661,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2287,Z6935,Z2287,Z2287⟩,Z3183⟩,⟨⟨Z644,(R Z4838 u78 78),Z644,Z644⟩,⟨Z1499,Z6062,Z1499,Z1499⟩,⟨Z2646,(R (R Z7282 u64 64) u128 128),Z2646,Z2646⟩,Z3542⟩,⟨⟨Z908,(R Z5042 u79 79),Z908,Z908⟩,⟨(R u4 Z1825 4),Z6406,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2780 117),(R (R Z7651 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4204 u32 32) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1123,Z5530,Z1123,Z1123⟩,⟨Z2056,Z6768,Z2056,Z2056⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u68 Z371 68),Z4732,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1315,Z5727,Z1315,Z1315⟩,⟨Z2362,Z7003,Z2362,Z2362⟩,Z3321⟩,⟨⟨(R Z675 u10 10),(R Z4880 u78 78),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨(R (R Z1547 u78 78) u96 96),Z6214,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2697,(R (R Z7352 u64 64) u128 128),Z2697,Z2697⟩,Z3589⟩,⟨⟨(R Z967 u91 91),(R (R Z5124 u32 32) u96 96),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1863 68),Z6474,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2819 53),(R (R Z7747 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4348 u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1157,(R (R Z5601 u32 32) u96 96),Z1157,Z1157⟩,⟨Z2080,(R Z6835 u110 110),Z2080,Z2080⟩,Z3052⟩,⟨⟨(R u106 (R u74 Z470 74) 106),(R Z4765 u78 78),(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,⟨Z1394,Z5855,Z1394,Z1394⟩,⟨Z2465,Z7177,Z2465,Z2465⟩,Z3382⟩,⟨⟨Z758,(R (R (R Z4908 u32 32) u79 79) u96 96),Z758,Z758⟩,⟨Z1594,Z6270,Z1594,Z1594⟩,⟨(R u53 Z2725 53),Z7447,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3651⟩,⟨⟨(R u68 Z1004 68),(R (R Z5241 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1924,Z6544,Z1924,Z1924⟩,⟨(R Z2880 u64 64),(R (R Z7807 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4032 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1062 117),Z5417,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1973,Z6646,Z1973,Z1973⟩,(R u57 Z2922 57)⟩,⟨⟨(R (R Z280 u66 66) u78 78),Z4488,(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨Z1209,(R (R Z5643 u32 32) u96 96),Z1209,Z1209⟩,⟨(R (R Z2266 u42 42) u43 43),Z6911,(R (R Z2266 u42 42) u43 43),(R (R Z2266 u42 42) u43 43)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z581 68),(R Z4820 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1472,Z6010,Z1472,Z1472⟩,⟨Z2581,Z7248,Z2581,Z2581⟩,Z3496⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4989 u32 32) u79 79) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z1755 106),Z6342,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2752 117),(R (R (R Z7563 u64 64) u110 110) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4096 u79 79),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1103,(R Z5494 u91 91),Z1103,Z1103⟩,⟨(R u111 Z2018 111),(R (R Z6710 u64 64) u128 128),(R u111 Z2018 111),(R u111 Z2018 111)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u4 Z340 4),Z4656,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1268 121),Z5685,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2318 u47 47),(R Z6942 u110 110),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4844 u78 78),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1507,Z6082,Z1507,Z1507⟩,⟨Z2663,Z7294,Z2663,Z2663⟩,Z3547⟩,⟨⟨(R Z915 u66 66),(R Z5053 u79 79),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u4 Z1833 4),Z6416,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2784 117),(R (R Z7672 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4240,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1127,Z5563,Z1127,Z1127⟩,⟨Z2064,(R (R Z6778 u64 64) u128 128),Z2064,Z2064⟩,(R u57 Z3000 57)⟩,⟨⟨(R u68 Z378 68),(R (R Z4739 u78 78) u79 79),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1325,Z5817,Z1325,Z1325⟩,⟨(R u111 (R u107 Z2428 107) 111),(R (R Z7015 u64 64) u128 128),(R u111 (R u107 Z2428 107) 111),(R u111 (R u107 Z2428 107) 111)⟩,Z3337⟩,⟨⟨Z706,(R Z4888 u78 78),Z706,Z706⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z6232 u64 64) u128 128),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2705,(R Z7366 u110 110),Z2705,Z2705⟩,Z3595⟩,⟨⟨(R u4 Z973 4),Z5176,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1879 53),(R (R Z6490 u64 64) u128 128),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2833 117),(R (R Z7762 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z218 65),Z4380,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1162,(R (R Z5625 u32 32) u96 96),Z1162,Z1162⟩,⟨(R u57 Z2102 57),(R (R Z6847 u64 64) u128 128),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R Z3075 u64 64)⟩,⟨⟨Z493,(R Z4785 u78 78),Z493,Z493⟩,⟨Z1403,Z5861,Z1403,Z1403⟩,⟨(R (R Z2475 u47 47) u64 64),(R (R Z7187 u64 64) u128 128),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3425⟩,⟨⟨Z765,(R Z4935 u79 79),Z765,Z765⟩,⟨(R (R Z1603 u79 79) u96 96),Z6286,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u53 Z2735 53),(R Z7457 u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3680⟩,⟨⟨(R u68 Z1012 68),(R (R Z5246 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1941,Z6562,Z1941,Z1941⟩,⟨Z2895,(R (R Z7836 u64 64) u128 128),Z2895,Z2895⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4048 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1069 117),(R (R (R Z5431 u32 32) u91 91) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1977,(R Z6657 u110 110),Z1977,Z1977⟩,(R u57 Z2929 57)⟩,⟨⟨Z302,Z4504,Z302,Z302⟩,⟨Z1221,(R (R Z5647 u32 32) u96 96),Z1221,Z1221⟩,⟨(R u107 (R u106 Z2270 106) 107),Z6920,(R u107 (R u106 Z2270 106) 107),(R u107 (R u106 Z2270 106) 107)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1479,(R (R Z6028 u64 64) u128 128),Z1479,Z1479⟩,⟨Z2607,Z7259,Z2607,Z2607⟩,Z3503⟩,⟨⟨Z877,(R Z4998 u79 79),Z877,Z877⟩,⟨Z1788,Z6358,Z1788,Z1788⟩,⟨(R u53 Z2756 53),(R (R Z7596 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3758⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4112 u79 79),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1113,(R (R Z5514 u32 32) u96 96),Z1113,Z1113⟩,⟨Z2032,Z6722,Z2032,Z2032⟩,(R u57 Z2955 57)⟩,⟨⟨(R u4 Z347 4),Z4680,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1280 121),Z5691,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2336 111),Z6965,(R u111 Z2336 111),(R u111 Z2336 111)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z655,(R Z4848 u78 78),Z655,Z655⟩,⟨Z1517,(R (R Z6100 u64 64) u128 128),Z1517,Z1517⟩,⟨Z2668,Z7300,Z2668,Z2668⟩,Z3570⟩,⟨⟨Z938,(R (R Z5102 u32 32) u96 96),Z938,Z938⟩,⟨(R u4 Z1838 4),(R Z6434 u110 110),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2788 117),Z7688,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4268,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1134,Z5583,Z1134,Z1134⟩,⟨Z2070,Z6785,Z2070,Z2070⟩,(R u57 Z3012 57)⟩,⟨⟨(R u1 Z398 1),(R (R Z4749 u78 78) u79 79),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1336,Z5838,Z1336,Z1336⟩,⟨(R u111 (R u107 Z2433 107) 111),(R (R Z7026 u64 64) u128 128),(R u111 (R u107 Z2433 107) 111),(R u111 (R u107 Z2433 107) 111)⟩,Z3352⟩,⟨⟨Z711,(R Z4892 u78 78),Z711,Z711⟩,⟨Z1566,Z6242,Z1566,Z1566⟩,⟨Z2713,(R (R (R Z7394 u64 64) u110 110) u128 128),Z2713,Z2713⟩,Z3632⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1905 117),Z6496,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2843 117),(R Z7778 u110 110),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3864⟩⟩,⟨⟨⟨Z248,(R (R Z4440 u32 32) u96 96),Z248,Z248⟩,⟨Z1172,(R (R Z5630 u32 32) u96 96),Z1172,Z1172⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u110 110),(R Z6870 u110 110),(R (R u106 (R Z2183 u105 105) 106) u110 110),(R (R u106 (R Z2183 u105 105) 106) u110 110)⟩,Z3092⟩,⟨⟨(R Z517 u43 43),(R Z4795 u78 78),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1435,Z5954,Z1435,Z1435⟩,⟨(R u111 Z2487 111),Z7193,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3455⟩,⟨⟨Z780,(R (R Z4954 u79 79) u91 91),Z780,Z780⟩,⟨(R u65 Z1689 65),Z6298,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2739 117),(R Z7470 u110 110),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3689⟩,⟨⟨Z1023,(R (R Z5327 u32 32) u96 96),Z1023,Z1023⟩,⟨Z1947,(R (R Z6567 u64 64) u128 128),Z1947,Z1947⟩,⟨(R Z2906 u128 128),(R (R (R Z7851 u64 64) u110 110) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩,Z3886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22976 ok22976)
