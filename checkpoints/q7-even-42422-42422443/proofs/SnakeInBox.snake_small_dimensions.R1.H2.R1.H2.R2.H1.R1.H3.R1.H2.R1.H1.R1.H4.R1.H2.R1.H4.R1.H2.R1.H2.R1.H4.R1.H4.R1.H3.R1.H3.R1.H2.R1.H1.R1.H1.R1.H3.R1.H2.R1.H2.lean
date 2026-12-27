import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s23025 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441023) (lf 90117) (lf 90117)) (node (lf 7046897705) (lf 131955086458956) (lf 7046897705) (lf 7046897705)) (node (lf 14698520779) (lf 1153024868095590412) (lf 14698520779) (lf 14698520779)) (lf 17114734831)) (node (node (lf 10403029131) (lf 1105998) (lf 10403029131) (lf 10403029131)) (node (lf 105015105904783) (lf 1144031961552699470) (lf 105015105904783) (lf 105015105904783)) (node (lf 12544308436063285182484) (lf 1044953867785797652) (lf 12544308436063285182484) (lf 12544308436063285182484)) (lf 7986667575)) (node (node (lf 12282159251) (lf 139647037456480) (lf 12282159251) (lf 12282159251)) (node (lf 105015777091735) (lf 124805575901204) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825498701903) (lf 7969822192339821985828) (lf 69825498701903) (lf 69825498701903)) (lf 3162383)) (node (node (lf 14966513807) (lf 102266661453876) (lf 14966513807) (lf 14966513807)) (node (lf 12819325103) (lf 140749300326448) (lf 12819325103) (lf 12819325103)) (node (lf 66527500738601) (lf 1153043563148984382) (lf 66527500738601) (lf 66527500738601)) (lf 3293511))) (node (node (node (lf 1335443) (lf 11678031918) (lf 1335443) (lf 1335443)) (node (lf 3959775243) (lf 126458199326806) (lf 3959775243) (lf 3959775243)) (node (lf 936861435992506508) (lf 8191075022739054264334) (lf 936861435992506508) (lf 936861435992506508)) (lf 132506789224625)) (node (node (lf 7527046280383705464964) (lf 16107233392) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11216124826914795094032) (lf 1135024762164019286) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 118211661586583) (lf 1153029266813255702) (lf 118211661586583) (lf 118211661586583)) (lf 2072827)) (node (node (lf 12416458905) (lf 8043600165833586163756) (lf 12416458905) (lf 12416458905)) (node (lf 66524279119897) (lf 1022418280549646358) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332690018337) (lf 8191210143922015158310) (lf 53332690018337) (lf 53332690018337)) (lf 3162395)) (node (node (lf 1335331) (lf 102266795671606) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 1044959920737026108) (lf 1613893) (lf 1613893)) (node (lf 811083) (lf 8560262142076933308496) (lf 811083) (lf 811083)) (lf 3244383))) (node (node (node (lf 581639) (lf 981883683873701940) (lf 581639) (lf 581639)) (node (lf 33538124849165) (lf 16912449632) (lf 33538124849165) (lf 33538124849165)) (node (lf 62128917192783) (lf 8191327224318187470862) (lf 62128917192783) (lf 62128917192783)) (lf 2007219)) (node (node (lf 5435957261) (lf 1135019265209892940) (lf 5435957261) (lf 5435957261)) (node (lf 12148170915) (lf 1022401787203895308) (lf 12148170915) (lf 12148170915)) (node (lf 103972048137830297584074776) (lf 7674593220167616217120) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 14093884496544902398014)) (node (node (lf 14698373275) (lf 1026915279751987244) (lf 14698373275) (lf 14698373275)) (node (lf 94905178124557991190806554) (lf 1022418281220735008) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1876069) (lf 7674737344151785357360) (lf 1876069) (lf 1876069)) (lf 3309863)) (node (node (lf 8412490009117514285188) (lf 963870383869182006) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821732469624815622) (lf 1044959921408114758) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1941613) (lf 3359083))) (node (node (node (lf 1646727) (lf 1135007170581987382) (lf 1646727) (lf 1646727)) (node (lf 26941189349415) (lf 139654889193596) (lf 26941189349415) (lf 26941189349415)) (node (lf 680003) (lf 140748494503956) (lf 680003) (lf 680003)) (lf 1024117)) (node (node (lf 1812111379) (lf 1026938371710943318) (lf 1812111379) (lf 1812111379)) (node (lf 103915996995749) (lf 1022407284896333838) (lf 103915996995749) (lf 103915996995749)) (node (lf 794715) (lf 7969930276531855818784) (lf 794715) (lf 794715)) (lf 3195139)) (node (node (lf 10805797007) (lf 131953073193006) (lf 10805797007) (lf 10805797007)) (node (lf 12685107373) (lf 1022435873675477028) (lf 12685107373) (lf 12685107373)) (node (lf 108203214782563847118798886) (lf 8191291218610912624696) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178809)) (node (node (lf 127005875364007) (lf 12483231802) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047159881) (lf 738667307118788620) (lf 7047159881) (lf 7047159881)) (lf 15906676909) (lf 3375481)))) (node (node (node (node (lf 548875) (lf 100064484048903) (lf 548875) (lf 548875)) (node (lf 15637749927) (lf 14362001486) (lf 15637749927) (lf 15637749927)) (node (lf 1679437) (lf 1153029266142167052) (lf 1679437) (lf 1679437)) (lf 17114718383)) (node (node (lf 11476787339) (lf 14362402902) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715651750) (lf 138546787385422) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48934106488855) (lf 6789122477532624715798) (lf 48934106488855) (lf 48934106488855)) (lf 16577781975)) (node (node (lf 1677910037) (lf 1135032459349426276) (lf 1677910037) (lf 1677910037)) (node (lf 135801968320663) (lf 124807186710548) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825364418639) (lf 1153024869706203172) (lf 69825364418639) (lf 69825364418639)) (lf 3326223)) (node (node (lf 999887088542466190) (lf 117659824472116) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 140200551833775) (lf 1022421581366280248) (lf 140200551833775) (lf 140200551833775)) (node (lf 132506789404901) (lf 1153035866970128452) (lf 132506789404901) (lf 132506789404901)) (lf 3457359))) (node (node (node (lf 1089541) (lf 981880385338818606) (lf 1089541) (lf 1089541)) (node (lf 11611234443) (lf 139652339056726) (lf 11611234443) (lf 11611234443)) (node (lf 1062963875027648652) (lf 7305658328797149446158) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 8892402629997261095088)) (node (node (lf 81605370723237347941498886) (lf 16912449541) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 797232803100295312) (lf 1144034160576036954) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8191327264458147414166) (lf 1153035863883120662) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2072701)) (node (node (lf 50031738707987) (lf 117659287601196) (lf 50031738707987) (lf 50031738707987)) (node (lf 101717107974313) (lf 1022435872735952918) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510223393) (lf 1153043561538371622) (lf 6510223393) (lf 6510223393)) (lf 3178785)) (node (node (lf 12013838499) (lf 119858981978166) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 972881979761164350) (lf 125907840311491) (lf 125907840311491)) (node (lf 1941731) (lf 1153049061915164752) (lf 1941731) (lf 1941731)) (lf 3514795))) (node (node (node (lf 1630343) (lf 1144013270459334708) (lf 1630343) (lf 1630343)) (node (lf 90673421238059478307602444) (lf 15301804132) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 101553901283135817486237712) (lf 720658405899026452) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 2056419)) (node (node (lf 9731956877) (lf 117656804573262) (lf 9731956877) (lf 9731956877)) (node (lf 12282388627) (lf 1022420478901846028) (lf 12282388627) (lf 12282388627)) (node (lf 119311374549144) (lf 8191147090228696973344) (lf 119311374549144) (lf 119311374549144)) (lf 141304358756543)) (node (node (lf 14698373275) (lf 1135001672419835948) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150619963546) (lf 1022431475360464928) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 107598678076771388835266596) (lf 8191291214212866113584) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3457327)) (node (node (lf 1368103) (lf 8855464076158700388406) (lf 1368103) (lf 1368103)) (node (lf 1035937878814244998) (lf 140751447810128) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 7584194605) (lf 3375473))) (node (node (node (lf 1646725) (lf 12483354682) (lf 1646725) (lf 1646725)) (node (lf 34637904994319) (lf 112158239735884) (lf 34637904994319) (lf 34637904994319)) (node (lf 14430134467) (lf 999895880608120852) (lf 14430134467) (lf 14430134467)) (lf 16980549861)) (node (node (lf 10403111059) (lf 117656670634070) (lf 10403111059) (lf 10403111059)) (node (lf 1098981675520925874) (lf 1022421578547707918) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1024091) (lf 8191327234213792120864) (lf 1024091) (lf 1024091)) (lf 3514795)) (node (node (lf 12819112087) (lf 918829986730311726) (lf 12819112087) (lf 12819112087)) (node (lf 139100905971885) (lf 1022418281623388198) (lf 139100905971885) (lf 139100905971885)) (node (lf 131407143297191) (lf 1153025970828460092) (lf 131407143297191) (lf 131407143297191)) (lf 3359035)) (node (node (lf 8486322024707362447494) (lf 1026922976333381690) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 15638012103) (lf 6493974566855176880140) (lf 15638012103) (lf 15638012103)) (lf 1957999) (lf 3473785)))) (node (node (node (node (lf 1204357) (lf 810742499852582956) (lf 1204357) (lf 1204357)) (node (lf 12416589993) (lf 15435874382) (lf 12416589993) (lf 12416589993)) (node (lf 44535388872717) (lf 792711602964168718) (lf 44535388872717) (lf 44535388872717)) (lf 13577312605488510992432)) (node (node (lf 9887652990688889487364) (lf 1089632) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8781505959233624260750) (lf 138546787582030) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511405016791359471638) (lf 7674593214670058078230) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 13872496543863466164312)) (node (node (lf 2214797333) (lf 1144052852743716988) (lf 2214797333) (lf 2214797333)) (node (lf 9076626847213796245654) (lf 124809065988116) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967070935) (lf 7674638259462424887334) (lf 14967070935) (lf 14967070935)) (lf 3277077)) (node (node (lf 999903581216882830) (lf 126455917625396) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 1597507) (lf 972878681226281016) (lf 1597507) (lf 1597507)) (node (lf 8855486620552901755048) (lf 1153049061109858372) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3359063))) (node (node (node (lf 565253) (lf 1144009971790233646) (lf 565253) (lf 565253)) (node (lf 12550758563) (lf 131956025983066) (lf 12550758563) (lf 12550758563)) (node (lf 43435743043599) (lf 1153018271159943182) (lf 43435743043599) (lf 43435743043599)) (lf 958515)) (node (node (lf 783705509597364358) (lf 17046741118) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1080961229026295952) (lf 1144052852273938528) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 9076798001593970114710) (lf 1153018271965249562) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1153060609606975724)) (node (node (lf 1269907) (lf 126455380754476) (lf 1269907) (lf 1269907)) (node (lf 833265998702641304) (lf 140754333909014) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 827491) (lf 8560118009296671146032) (lf 827491) (lf 827491)) (lf 3293473)) (node (node (lf 1351717) (lf 131953610063926) (lf 1351717) (lf 1351717)) (node (lf 1026930679425286276) (lf 1022431477776384068) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1958115) (lf 3457381))) (node (node (node (lf 598023) (lf 12214919222) (lf 598023) (lf 598023)) (node (lf 103915460010125) (lf 15436021862) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912656949392) (lf 792721498568917012) (lf 114912656949392) (lf 114912656949392)) (lf 1728691)) (node (node (lf 10805715085) (lf 126452897726542) (lf 10805715085) (lf 10805715085)) (node (lf 1482805) (lf 1022431474018287628) (lf 1482805) (lf 1482805)) (node (lf 6376087579) (lf 7969840204539308245024) (lf 6376087579) (lf 6376087579)) (lf 9445881521099197104318)) (node (node (lf 12684894349) (lf 102266258800686) (lf 12684894349) (lf 12684894349)) (node (lf 33539064504365) (lf 1022408385884373028) (lf 33539064504365) (lf 33539064504365)) (node (lf 9003074085041039229124) (lf 1153040263674527792) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3309873)) (node (node (lf 88858040197222780681601030) (lf 112162668904506) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646665) (lf 140751984681048) (lf 1646665) (lf 1646665)) (lf 8389500973) (lf 3482023))) (node (node (node (lf 1384601) (lf 1026922978548154426) (lf 1384601) (lf 1384601)) (node (lf 105015240155307) (lf 8486484170782192386124) (lf 105015240155307) (lf 105015240155307)) (node (lf 729171) (lf 140749836845076) (lf 729171) (lf 729171)) (lf 8121147495)) (node (node (lf 10182836929063844724740) (lf 1144031962157006934) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1499191) (lf 1022435872199081998) (lf 1499191) (lf 1499191)) (node (lf 8389402701) (lf 1153043561135718432) (lf 8389402701) (lf 8389402701)) (lf 3227913)) (node (node (lf 14966841505) (lf 1080959575597514798) (lf 14966841505) (lf 14966841505)) (node (lf 1564735) (lf 1022435873809694758) (lf 1564735) (lf 1564735)) (node (lf 9076843046387410583718) (lf 1153035866433257532) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3522875)) (node (node (lf 3288670247) (lf 981886979791339578) (lf 3288670247) (lf 3288670247)) (node (lf 14564335817) (lf 1153009474932572172) (lf 14564335817) (lf 14564335817)) (lf 7584210991) (lf 3375485)))) (node (node (node (node (lf 1335431) (lf 11543830572) (lf 1335431) (lf 1335431)) (node (lf 3154485291) (lf 17046683726) (lf 3154485291) (lf 3154485291)) (node (lf 114912724082829) (lf 1153003977508569102) (lf 114912724082829) (lf 114912724082829)) (lf 141303419347153)) (node (node (lf 11610988683) (lf 15301927012) (lf 11610988683) (lf 11610988683)) (node (lf 62125695672337) (lf 1144031961552781398) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804653084887) (lf 1153022669743390742) (lf 135804653084887) (lf 135804653084887)) (lf 1024123)) (node (node (lf 5973155865) (lf 8043591158634331406380) (lf 5973155865) (lf 5973155865)) (node (lf 66524279136309) (lf 1022401787874983958) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510338137) (lf 8560118003799113007142) (lf 6510338137) (lf 6510338137)) (lf 3227927)) (node (node (lf 1297089471455625232) (lf 139650057355316) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14161584323) (lf 140752723574840) (lf 14161584323) (lf 14161584323)) (node (lf 909421) (lf 8191327255104513048646) (lf 909421) (lf 909421)) (lf 3490135))) (node (node (node (lf 1105927) (lf 12080685108) (lf 1105927) (lf 1105927)) (node (lf 33538393350187) (lf 15301640288) (lf 33538393350187) (lf 33538393350187)) (node (lf 1712209) (lf 1153029266276384782) (lf 1712209) (lf 1712209)) (lf 111830139851395718072385586)) (node (node (lf 3288473615) (lf 112159246516300) (lf 3288473615) (lf 3288473615)) (node (lf 3959857203) (lf 124807724097604) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769431) (lf 1153035864151556122) (lf 66526963769431) (lf 66526963769431)) (lf 1139548161054703804)) (node (node (lf 12550627475) (lf 8043699245025388494892) (lf 12550627475) (lf 12550627475)) (node (lf 34638710399003) (lf 1022435873004388378) (lf 34638710399003) (lf 34638710399003)) (node (lf 1876195) (lf 8560145030894435418160) (lf 1876195) (lf 1876195)) (lf 3309861)) (node (node (lf 125905692565667) (lf 8486421108292781178934) (lf 125905692565667) (lf 125905692565667)) (node (lf 47834058006599) (lf 140752723673156) (lf 47834058006599) (lf 47834058006599)) (lf 1859755) (lf 3457383))) (node (node (node (lf 79791760605869320014184452) (lf 981884783251111990) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707709976289488486540) (lf 138554572243056) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1080978823225868432) (lf 1044923081459761172) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 8121131109)) (node (node (lf 14027071633) (lf 139647037456462) (lf 14027071633) (lf 14027071633)) (node (lf 33538661720085) (lf 124804099375118) (lf 33538661720085) (lf 33538661720085)) (node (lf 1126021967331868826) (lf 8560172043696106668064) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 141304291885296)) (node (node (lf 103364831690892) (lf 119858445107246) (lf 103364831690892) (lf 103364831690892)) (node (lf 1423171021246464044) (lf 1022424878559035428) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 9003074083391570215076) (lf 7674701319752812838968) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359031)) (node (node (lf 127005875314855) (lf 12483035194) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436416069) (lf 5903597691702104670220) (lf 5436416069) (lf 5436416069)) (lf 16175177933) (lf 3473779))) (node (node (node (lf 1006739467) (lf 1144016568994218042) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155279) (lf 1144026463994642508) (lf 105015240155279) (lf 105015240155279)) (node (lf 729157) (lf 140750776483860) (lf 729157) (lf 729157)) (lf 8523800663)) (node (node (lf 84023517546404981246148614) (lf 1144034161046044762) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772698647) (lf 140754333843470) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332690034767) (lf 7231916400593078714404) (lf 53332690034767) (lf 53332690034767)) (lf 3195149)) (node (node (lf 12819062927) (lf 819754093462863924) (lf 12819062927) (lf 12819062927)) (node (lf 69823216672815) (lf 1022431476434206768) (lf 69823216672815) (lf 69823216672815)) (node (lf 66527500755045) (lf 1153035866567475262) (lf 66527500755045) (lf 66527500755045)) (lf 3293509)) (node (node (lf 3825541157) (lf 119860458373196) (lf 3825541157) (lf 3825541157)) (node (lf 5302231115) (lf 7231916387398939181068) (lf 5302231115) (lf 5302231115)) (lf 8523735119) (lf 3473789))))) (node (node (node (node (node (lf 155655) (lf 3473791) (lf 155655) (lf 155655)) (node (lf 11342766245) (lf 13691191372) (lf 11342766245) (lf 11342766245)) (node (lf 13758980235) (lf 1153025967607234572) (lf 13758980235) (lf 13758980235)) (lf 16175194287)) (node (node (lf 11476770955) (lf 14362001413) (lf 11476770955) (lf 11476770955)) (node (lf 105015105872015) (lf 1026940568519524430) (lf 105015105872015) (lf 105015105872015)) (node (lf 1761367) (lf 140751984590868) (lf 1761367) (lf 1761367)) (lf 17114783975)) (node (node (lf 14429642899) (lf 1035953267547095140) (lf 14429642899) (lf 14429642899)) (node (lf 101717107859607) (lf 124805710135316) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909938767) (lf 8191183121224739258404) (lf 52232909938767) (lf 52232909938767)) (lf 3211535)) (node (node (lf 14966841495) (lf 837768491972378676) (lf 14966841495) (lf 14966841495)) (node (lf 140200551866543) (lf 140754334122032) (lf 140200551866543) (lf 140200551866543)) (node (lf 66528037642313) (lf 1153049060707205182) (lf 66528037642313) (lf 66528037642313)) (lf 3342663))) (node (node (node (lf 1597587) (lf 11678048302) (lf 1597587) (lf 1597587)) (node (lf 11745468587) (lf 131955757547606) (lf 11745468587) (lf 11745468587)) (node (lf 8707800064226900869260) (lf 8560009904213916385294) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 141303419117745)) (node (node (lf 1171471) (lf 1089656) (lf 1171471) (lf 1171471)) (node (lf 132503030849709) (lf 9372081014206750490710) (lf 132503030849709) (lf 132503030849709)) (node (lf 122609976533143) (lf 8191246163922941165590) (lf 122609976533143) (lf 122609976533143)) (lf 2089211)) (node (node (lf 14563942553) (lf 102266124582956) (lf 14563942553) (lf 14563942553)) (node (lf 11511025036863824265240) (lf 1022424877619511318) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332689952801) (lf 1153030367398641702) (lf 53332689952801) (lf 53332689952801)) (lf 3195163)) (node (node (lf 2617548835) (lf 112162400469046) (lf 2617548835) (lf 2617548835)) (node (lf 6778593349) (lf 140754334220348) (lf 6778593349) (lf 6778593349)) (node (lf 811051) (lf 1153040265822011472) (lf 811051) (lf 811051)) (lf 3277151))) (node (node (node (lf 1171591) (lf 98964972961844) (lf 1171591) (lf 1171591)) (node (lf 90671650296583557193433100) (lf 17046683744) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 62128917192781) (lf 1153040261392826382) (lf 62128917192781) (lf 62128917192781)) (lf 2023651)) (node (node (lf 3288604689) (lf 1135019265344110668) (lf 3288604689) (lf 3288604689)) (node (lf 12148170899) (lf 1022405085738827788) (lf 12148170899) (lf 12148170899)) (node (lf 14564376776) (lf 7231916398394055458848) (lf 14564376776) (lf 14564376776)) (lf 14093884496544365527102)) (node (node (lf 12550627475) (lf 1035922479140945964) (lf 12550627475) (lf 12550627475)) (node (lf 105016045559963) (lf 1022421579755667488) (lf 105016045559963) (lf 105016045559963)) (node (lf 57731139018789) (lf 8560181059691454447664) (lf 57731139018789) (lf 57731139018789)) (lf 3375405)) (node (node (lf 8412526037914533249156) (lf 9298140897932261146678) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023060679) (lf 1022435876628267088) (lf 127008023060679) (lf 127008023060679)) (lf 7584194661) (lf 3391851))) (node (node (node (lf 1187973) (lf 1144014369970962486) (lf 1187973) (lf 1187973)) (node (lf 34637904994343) (lf 981896874993238092) (lf 34637904994343) (lf 34637904994343)) (node (lf 679955) (lf 828759092217905172) (lf 679955) (lf 679955)) (lf 8389566517)) (node (node (lf 3422724115) (lf 1026938369496236039) (lf 3422724115) (lf 3422724115)) (node (lf 103916265447589) (lf 1022408384407977998) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510305357) (lf 8191291205416773091360) (lf 6510305357) (lf 6510305357)) (lf 3260675)) (node (node (lf 12819112091) (lf 11677925422) (lf 12819112091) (lf 12819112091)) (node (lf 139100906021037) (lf 1044959919126413348) (lf 139100906021037) (lf 139100906021037)) (node (lf 108203214782563297027211302) (lf 8560226100085774745656) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3227961)) (node (node (lf 6715398561535624495238) (lf 138550948364346) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13490512069) (lf 792710503452540940) (lf 13490512069) (lf 13490512069)) (lf 16980484301) (lf 3408249)))) (node (node (node (node (lf 286739) (lf 117656670355463) (lf 286739) (lf 286739)) (node (lf 11879653541) (lf 14630469710) (lf 11879653541) (lf 11879653541)) (node (lf 44535388921869) (lf 1153035863212032012) (lf 44535388921869) (lf 44535388921869)) (lf 1974385)) (node (node (lf 13624270987) (lf 14630821978) (lf 13624270987) (lf 13624270987)) (node (lf 8781442908838841073806) (lf 139646433230926) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232641372183) (lf 7674566193072293806102) (lf 52232641372183) (lf 52232641372183)) (lf 16577781943)) (node (node (lf 2214797335) (lf 1135033558861054054) (lf 2214797335) (lf 2214797335)) (node (lf 7010591510958326464662) (lf 124807723646996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12913153249393756520526) (lf 8560226089090658467876) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3178773)) (node (node (lf 999903581619568790) (lf 119858847760436) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 17114325175) (lf 882806688678707256) (lf 17114325175) (lf 17114325175)) (node (lf 132506789404841) (lf 8560262135479863541828) (lf 132506789404841) (lf 132506789404841)) (lf 3178833))) (node (node (node (lf 106501) (lf 95666572099630) (lf 106501) (lf 106501)) (node (lf 11745452195) (lf 14630518874) (lf 11745452195) (lf 11745452195)) (node (lf 52232238784583) (lf 1153012773601722382) (lf 52232238784583) (lf 52232238784583)) (lf 9445818464107209818288)) (node (node (lf 9961593105863934074886) (lf 16912523388) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 1080961229026328744) (lf 8486529214475047567450) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 9076798002144061571222) (lf 1153040261929697302) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 14020088513050675347516)) (node (node (lf 50031738707979) (lf 119858310889516) (lf 50031738707979) (lf 50031738707979)) (node (lf 833265998702641304) (lf 1022439171270885398) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 53332287299617) (lf 1153049059096592422) (lf 53332287299617) (lf 53332287299617)) (lf 3211553)) (node (node (lf 11476983971) (lf 12214599734) (lf 11476983971) (lf 11476983971)) (node (lf 125907840344261) (lf 1044959920871243838) (lf 125907840344261) (lf 125907840344261)) (node (lf 2056429) (lf 8560289168072744091736) (lf 2056429) (lf 2056429)) (lf 3375461))) (node (node (node (lf 139271) (lf 837769595174993974) (lf 139271) (lf 139271)) (node (lf 103915728511141) (lf 138553766936676) (lf 103915728511141) (lf 103915728511141)) (node (lf 132505178579145) (lf 828744798566531092) (lf 132505178579145) (lf 132505178579145)) (lf 2056371)) (node (node (lf 10805715087) (lf 119855827861582) (lf 10805715087) (lf 10805715087)) (node (lf 12550824099) (lf 1022421578413490188) (lf 12550824099) (lf 12550824099)) (node (lf 119311374549144) (lf 1153018272367902752) (lf 119311374549144) (lf 119311374549144)) (lf 9445881521099734106334)) (node (node (lf 10805797005) (lf 6715425586424339398702) (lf 10805797005) (lf 10805797005)) (node (lf 9224218816401005428890) (lf 1022435873407041568) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 134705812644037) (lf 8560226095687728234544) (lf 134705812644037) (lf 134705812644037)) (lf 3178801)) (node (node (lf 30239724216359) (lf 1035927977907241014) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466154191170060422) (lf 999917871176597592) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8389501029) (lf 3408241))) (node (node (node (lf 1253521) (lf 918836587491065914) (lf 1253521) (lf 1253521)) (node (lf 34637770711055) (lf 963882478497087564) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430134419) (lf 140749299908628) (lf 14430134419) (lf 14430134419)) (lf 16980549813)) (node (node (lf 12013723795) (lf 117656804851798) (lf 12013723795) (lf 12013723795)) (node (lf 1098979476296319140) (lf 1022424877082640398) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8389353549) (lf 8560262115688654241824) (lf 8389353549) (lf 8389353549)) (lf 3383707)) (node (node (lf 14966595735) (lf 918829987938271278) (lf 14966595735) (lf 14966595735)) (node (lf 16980091061) (lf 1022424878693253158) (lf 16980091061) (lf 16980091061)) (node (lf 135805189808295) (lf 1153029269363392572) (lf 135805189808295) (lf 135805189808295)) (lf 3391803)) (node (node (lf 8486322024707295297670) (lf 1135009369000886330) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027399365) (lf 7674566187574735667212) (lf 14027399365) (lf 14027399365)) (lf 7584211047) (lf 3506553)))) (node (node (node (node (lf 1335429) (lf 810742499986800684) (lf 1335429) (lf 1335429)) (node (lf 15637815465) (lf 16107044942) (lf 15637815465) (lf 15637815465)) (node (lf 5436448781) (lf 140747017977870) (lf 5436448781) (lf 5436448781)) (lf 13577312605488510795824)) (node (node (lf 9887797105876965343236) (lf 786439) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1450033) (lf 139646433427534) (lf 1450033) (lf 1450033)) (node (lf 119311441748167) (lf 7674638250666331865110) (lf 119311441748167) (lf 119311441748167)) (lf 13872496543863466164280)) (node (node (lf 3825410069) (lf 98967589650476) (lf 3825410069) (lf 3825410069)) (node (lf 9076653869361651826838) (lf 124809468690452) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17114587355) (lf 8560081975002093977638) (lf 17114587355) (lf 17114587355)) (lf 3293461)) (node (node (lf 1318945) (lf 131953475846196) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 1022435875017654328) (lf 4765294659) (lf 4765294659)) (node (lf 1049465172316979368) (lf 8191291226307494019142) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3408215))) (node (node (node (lf 1155205) (lf 819754097153851444) (lf 1155205) (lf 1155205)) (node (lf 12550758539) (lf 14630715482) (lf 12550758539) (lf 12550758539)) (node (lf 52232104501263) (lf 1153022669206519822) (lf 52232104501263) (lf 52232104501263)) (lf 974947)) (node (node (lf 1187857) (lf 17046757502) (lf 1187857) (lf 1187857)) (node (lf 1080961228892078224) (lf 1035953266674679908) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1777753) (lf 1153022670011826202) (lf 1777753) (lf 1777753)) (lf 9445872513900345131196)) (node (node (lf 1269899) (lf 11543707692) (lf 1269899) (lf 1269899)) (node (lf 101717040758936) (lf 1022405086678351898) (lf 101717040758936) (lf 101717040758936)) (node (lf 843875) (lf 1153022671488221232) (lf 843875) (lf 843875)) (lf 3326241)) (node (node (lf 55528894341157) (lf 12214796342) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026932878448541828) (lf 1022435875822960708) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1958091) (lf 3359079))) (node (node (node (lf 204817) (lf 918834388467810358) (lf 204817) (lf 204817)) (node (lf 6936768500368374268044) (lf 138553901154406) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1080978823225868432) (lf 828750296124751892) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 9224480056518695862450)) (node (node (lf 11879456909) (lf 8926462030) (lf 11879456909) (lf 11879456909)) (node (lf 33538930286629) (lf 1022435872064864268) (lf 33538930286629) (lf 33538930286629)) (node (lf 104576584825607806998102042) (lf 1153024869437767712) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 9408965512754617893054)) (node (node (lf 103364831690892) (lf 112161863598126) (lf 103364831690892) (lf 103364831690892)) (node (lf 68723570860085) (lf 1022418281489170468) (lf 68723570860085) (lf 68723570860085)) (node (lf 9003074085041039229092) (lf 1153043562209460272) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3424565)) (node (node (lf 88859811084653856798556166) (lf 12482887738) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4899528773) (lf 140752723837016) (lf 4899528773) (lf 4899528773)) (lf 7315497005) (lf 3359091))) (node (node (node (lf 1646745) (lf 1080966174076698682) (lf 1646745) (lf 1646745)) (node (lf 97318524510351) (lf 981896877006602316) (lf 97318524510351) (lf 97318524510351)) (node (lf 5973368901) (lf 140750105313300) (lf 5973368901) (lf 5973368901)) (lf 8121147479)) (node (node (lf 1237015) (lf 119855827910746) (lf 1237015) (lf 1237015)) (node (lf 31339772796951) (lf 1022439170734014478) (lf 31339772796951) (lf 31339772796951)) (node (lf 1024077) (lf 1153049058693939232) (lf 1024077) (lf 1024077)) (lf 3260681)) (node (node (lf 10403111055) (lf 6863008549512073887796) (lf 10403111055) (lf 10403111055)) (node (lf 34638576148527) (lf 1044959919260631078) (lf 34638576148527) (lf 34638576148527)) (node (lf 9076870067985174806694) (lf 1153040264479834172) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309885)) (node (node (lf 3825541159) (lf 9372080998813587701818) (lf 3825541159) (lf 3825541159)) (node (lf 15638077641) (lf 6493992581253686394892) (lf 15638077641) (lf 15638077641)) (lf 8523735143) (lf 3391869)))) (node (node (node (node (lf 1597575) (lf 963864887183458348) (lf 1597575) (lf 1597575)) (node (lf 3959791659) (lf 119861129461846) (lf 3959791659) (lf 3959791659)) (node (lf 114912724033677) (lf 1153006176531857422) (lf 114912724033677) (lf 114912724033677)) (lf 132507057660081)) (node (node (lf 13758472331) (lf 15436128358) (lf 13758472331) (lf 13758472331)) (node (lf 11215841098488869093392) (lf 8486529212276024311894) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610110881943) (lf 1153024868766679062) (lf 122610110881943) (lf 122610110881943)) (lf 1040507)) (node (node (lf 10805780631) (lf 8412526040109193527340) (lf 10805780631) (lf 10805780631)) (node (lf 66524279136297) (lf 1022405086409916438) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510338129) (lf 1153022670817132582) (lf 6510338129) (lf 6510338129)) (lf 3277079)) (node (node (lf 1297089471455625232) (lf 981883680853704756) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13624729795) (lf 1022424880169648188) (lf 13624729795) (lf 13624729795)) (node (lf 892971) (lf 1153043563685855302) (lf 892971) (lf 892971)) (lf 3227993))) (node (node (node (lf 122887) (lf 12080021511) (lf 122887) (lf 122887)) (node (lf 33538393350181) (lf 15435874400) (lf 33538393350181) (lf 33538393350181)) (node (lf 53331750412365) (lf 1153030365788028942) (lf 53331750412365) (lf 53331750412365)) (lf 2023669)) (node (node (lf 5435957263) (lf 1026932874152804428) (lf 5435957263) (lf 5435957263)) (node (lf 3959873587) (lf 1022395190134030348) (lf 3959873587) (lf 3959873587)) (node (lf 8120967257) (lf 1153040262198132762) (lf 8120967257) (lf 8120967257)) (lf 2089087)) (node (node (lf 14698111123) (lf 918828888426643500) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124558541550665770) (lf 1044959918455324698) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1892579) (lf 1153025970023153712) (lf 1892579) (lf 1892579)) (lf 3162407)) (node (node (lf 125906229436579) (lf 981884780365332534) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687948871) (lf 1022431477910601798) (lf 56630687948871) (lf 56630687948871)) (lf 2056363) (lf 3228009))) (node (node (node (lf 1187975) (lf 1026920779524898870) (lf 1187975) (lf 1187975)) (node (lf 8707709974640019669132) (lf 139654083887216) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 140748226035732) (lf 1728595) (lf 1728595)) (lf 991349)) (node (node (lf 14027202705) (lf 981902375437156438) (lf 14027202705) (lf 14027202705)) (node (lf 93091568025198314593337380) (lf 1022399588314824718) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1126021967331803290) (lf 1153029267484344352) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 17249059056)) (node (node (lf 12617728140) (lf 11677728814) (lf 12617728140) (lf 12617728140)) (node (lf 103916399665325) (lf 1022425978070679588) (lf 103916399665325) (lf 103916399665325)) (node (lf 1892455) (lf 1153025970560024632) (lf 1892455) (lf 1892455)) (lf 3408183)) (node (node (lf 100617059360931) (lf 125356808634426) (lf 100617059360931) (lf 100617059360931)) (node (lf 7047028805) (lf 6493893502061884063756) (lf 7047028805) (lf 7047028805)) (lf 16175177901) (lf 3506547))) (node (node (node (lf 1812045835) (lf 13691297868) (lf 1812045835) (lf 1812045835)) (node (lf 131404458762415) (lf 981902372551442510) (lf 131404458762415) (lf 131404458762415)) (node (lf 729109) (lf 1044949469739221012) (lf 729109) (lf 729109)) (lf 8523800631)) (node (node (lf 10256777044238822162438) (lf 126452897726560) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 34638307680279) (lf 124804636262420) (lf 34638307680279) (lf 34638307680279)) (node (lf 69825498701915) (lf 7674638258362913259556) (lf 69825498701915) (lf 69825498701915)) (lf 3244301)) (node (node (lf 14966546575) (lf 8043600170231632674868) (lf 14966546575) (lf 14966546575)) (node (lf 105015911309487) (lf 972874283179769904) (lf 105015911309487) (lf 105015911309487)) (node (lf 66528037642343) (lf 8191327250706466537534) (lf 66528037642343) (lf 66528037642343)) (lf 3211591)) (node (node (lf 7046766629) (lf 13690994764) (lf 7046766629) (lf 7046766629)) (node (lf 6107537483) (lf 7674638245168773726220) (lf 6107537483) (lf 6107537483)) (lf 8523735087) (lf 3359103))))) (node (node (node (node (node (lf 155659) (lf 3506559) (lf 155659) (lf 155659)) (node (lf 11879653543) (lf 138552156323916) (lf 11879653543) (lf 11879653543)) (node (lf 14698504387) (lf 7674728317161321299980) (lf 14698504387) (lf 14698504387)) (lf 17114718439)) (node (node (lf 13624254603) (lf 14362386518) (lf 13624254603) (lf 13624254603)) (node (lf 131404458745999) (lf 1135026961187029070) (lf 131404458745999) (lf 131404458745999)) (node (lf 52232775721031) (lf 140752387293204) (lf 52232775721031) (lf 52232775721031)) (lf 17114783959)) (node (node (lf 14429905047) (lf 1035953267681312868) (lf 14429905047) (lf 14429905047)) (node (lf 105015642841255) (lf 124806381305876) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825364451415) (lf 1153022670682914852) (lf 69825364451415) (lf 69825364451415)) (lf 3244303)) (node (node (lf 14966841487) (lf 112162266251316) (lf 14966841487) (lf 14966841487)) (node (lf 17114325179) (lf 1022420481854636088) (lf 17114325179) (lf 17114325179)) (node (lf 108807456308923179341512744) (lf 1153030369411907652) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3457357))) (node (node (node (lf 1597603) (lf 95666571952174) (lf 1597603) (lf 1597603)) (node (lf 11611234467) (lf 14362280022) (lf 11611234467) (lf 11611234467)) (node (lf 1062963875027697804) (lf 1153009475066789902) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 9445818464107210014928)) (node (node (lf 9961448974183116652550) (lf 983047) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 132503030833321) (lf 1035947767908532314) (lf 132503030833321) (lf 132503030833321)) (node (lf 135804116066455) (lf 1153030366324899862) (lf 135804116066455) (lf 135804116066455)) (lf 2056411)) (node (node (lf 14564139161) (lf 112161729380396) (lf 14564139161) (lf 14564139161)) (node (lf 11511308765289750265880) (lf 1022425977131155478) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6510288977) (lf 8191291208715307974694) (lf 6510288977) (lf 6510288977)) (lf 3244315)) (node (node (lf 11208532131) (lf 12214452278) (lf 11208532131) (lf 11208532131)) (node (lf 6778626117) (lf 1022424880303865918) (lf 6778626117) (lf 6778626117)) (node (lf 109412288176133264657432618) (lf 8560289163674697580624) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3318163))) (node (node (node (lf 1237127) (lf 98964099989511) (lf 1237127) (lf 1237127)) (node (lf 90673421238059478307651620) (lf 126459138850916) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62128917192777) (lf 1153043559927758862) (lf 62128917192777) (lf 62128917192777)) (lf 2023635)) (node (node (lf 5436088337) (lf 1144026464464650316) (lf 5436088337) (lf 5436088337)) (node (lf 12550856883) (lf 1022407284762116108) (lf 12550856883) (lf 12550856883)) (node (lf 119311374549144) (lf 7674638256163890004000) (lf 119311374549144) (lf 119311374549144)) (lf 115457101795695841518534718)) (node (node (lf 14698111123) (lf 981879283209945132) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150620029098) (lf 1022424878290599968) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 107598678076773038304280644) (lf 1153030368069730352) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3440941)) (node (node (lf 8412526040113556504708) (lf 1144014369366736950) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023044291) (lf 1022439175163199568) (lf 127008023044291) (lf 127008023044291)) (lf 8389533805) (lf 3457387))) (node (node (node (lf 1253509) (lf 12482723845) (lf 1253509) (lf 1253509)) (node (lf 26941189316623) (lf 112156629123148) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107619411) (lf 846773490995822612) (lf 6107619411) (lf 6107619411)) (lf 7852564533)) (node (node (lf 5570207763) (lf 1035945570965700694) (lf 5570207763) (lf 5570207763)) (node (lf 846777897163571364) (lf 1022418280012775438) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 8389402715) (lf 8560226086891635212320) (lf 8389402715) (lf 8389402715)) (lf 3326211)) (node (node (lf 14966595739) (lf 138550143057966) (lf 14966595739) (lf 14966595739)) (node (lf 16980091067) (lf 140752723410980) (lf 16980091067) (lf 16980091067)) (node (lf 135805324288167) (lf 1153035866164822072) (lf 135805324288167) (lf 135805324288167)) (lf 3277113)) (node (node (lf 8486285992611741450374) (lf 139650460008506) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399367) (lf 140746883760140) (lf 14027399367) (lf 14027399367)) (lf 16980484269) (lf 3424633)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8926461959) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524453) (lf 786510) (lf 12416524453) (lf 12416524453)) (node (lf 42336231399437) (lf 1153040261258608652) (lf 42336231399437) (lf 42336231399437)) (lf 62129454063665)) (node (node (lf 7453250302387237781643) (lf 14630838362) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959783715651726) (lf 1135032458745249870) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 103367511432038939215151174) (lf 8191075027137100775446) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16577650871)) (node (node (lf 3825410071) (lf 1135033558995271782) (lf 3825410071) (lf 3825410071)) (node (lf 9076653869361651925158) (lf 124807857881108) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12913288357932669026382) (lf 1153035864822644772) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3195157)) (node (node (lf 999903581619568782) (lf 12080382004) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 17114325167) (lf 1022424879901212728) (lf 17114325167) (lf 17114325167)) (node (lf 1080992019110461640) (lf 1153040265016705092) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3342673))) (node (node (node (lf 172037) (lf 1035923580867362862) (lf 172037) (lf 172037)) (node (lf 12550791339) (lf 125358956118106) (lf 12550791339) (lf 12550791339)) (node (lf 44535523106831) (lf 7674638246268285353998) (lf 44535523106831) (lf 44535523106831)) (lf 974965)) (node (node (lf 9961593105863866925062) (lf 16912449543) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8855234388183685070992) (lf 9298194960918998990938) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9076770979996205891734) (lf 1153043560464629782) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 141304224719037)) (node (node (lf 1270046982567772170) (lf 11543511084) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 101717040857256) (lf 1044959918186889238) (lf 101717040857256) (lf 101717040857256)) (node (lf 12986944728738332016672) (lf 6936804530807277813808) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3244321)) (node (node (lf 12013854883) (lf 125356540198966) (lf 12013854883) (lf 12013854883)) (node (lf 918844288368394372) (lf 140750239850558) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1941707) (lf 1153043564893814872) (lf 1941707) (lf 1941707)) (lf 3391845))) (node (node (node (lf 204807) (lf 12214255621) (lf 204807) (lf 204807)) (node (lf 97318390243469) (lf 139653278580836) (lf 97318390243469) (lf 97318390243469)) (node (lf 132505178579089) (lf 140747554865172) (lf 132505178579089) (lf 132505178579089)) (lf 1859795)) (node (node (lf 11879456911) (lf 125353251864654) (lf 11879456911) (lf 11879456911)) (node (lf 12550824083) (lf 1022424876948422668) (lf 12550824083) (lf 12550824083)) (node (lf 14564262040) (lf 7674674284960909033504) (lf 14564262040) (lf 14564262040)) (lf 9445881521099734106302)) (node (node (lf 12684894363) (lf 98967723868206) (lf 12684894363) (lf 12684894363)) (node (lf 9224227823600260169882) (lf 1022439171941974048) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 128108474179749) (lf 1153035865627951152) (lf 128108474179749) (lf 128108474179749)) (lf 3211569)) (node (node (lf 30239724199971) (lf 9298239977124063477814) (lf 30239724199971) (lf 30239724199971)) (node (lf 1035945575462789254) (lf 1022439175700070488) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 7315693645) (lf 3441009))) (node (node (node (lf 1384593) (lf 102263507501114) (lf 1384593) (lf 1384593)) (node (lf 91277957943850287122169894) (lf 981896875395989580) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698569923) (lf 936849882931986452) (lf 14698569923) (lf 14698569923)) (lf 16443547829)) (node (node (lf 14161207443) (lf 1135024762768031830) (lf 14161207443) (lf 14161207443)) (node (lf 1098981675319574692) (lf 1022425976594284558) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 794701) (lf 1153040262600785952) (lf 794701) (lf 794701)) (lf 3178761)) (node (node (lf 12819112079) (lf 963865983540903982) (lf 12819112079) (lf 12819112079)) (node (lf 16980091053) (lf 1022425978204897318) (lf 16980091053) (lf 16980091053)) (node (lf 9076870068535266394310) (lf 1153030368875036732) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3440955)) (node (node (lf 1384489) (lf 8043744288718243676218) (lf 1384489) (lf 1384489)) (node (lf 14564270277) (lf 8191075021639542636556) (lf 14564270277) (lf 14564270277)) (lf 8523751535) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 11543085061) (lf 1597573) (lf 1597573)) (node (lf 15637881001) (lf 983118) (lf 15637881001) (lf 15637881001)) (node (lf 5167947789) (lf 6124994650483552600078) (lf 5167947789) (lf 5167947789)) (lf 141303419363537)) (node (node (lf 81000834017446539126980612) (lf 1106016) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62125695688749) (lf 9371927891819419615318) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311441748119) (lf 1153018271696814102) (lf 119311441748119) (lf 119311441748119)) (lf 13872496543863466033208)) (node (node (lf 5972893717) (lf 7527082324569524437036) (lf 5972893717) (lf 5972893717)) (node (lf 9076653868811560468630) (lf 127558583386132) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17114587351) (lf 1153018272770555942) (lf 17114587351) (lf 17114587351)) (lf 3162391)) (node (node (lf 158331889188880) (lf 12080578612) (lf 158331889188880) (lf 158331889188880)) (node (lf 13356277955) (lf 972878682836893752) (lf 13356277955) (lf 13356277955)) (node (lf 1080992019110232232) (lf 8560226107782356140102) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3424599))) (node (node (node (lf 1351813) (lf 837768495663366196) (lf 1351813) (lf 1351813)) (node (lf 6862972516324592599178) (lf 138553095848026) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100949364644900102929465414) (lf 1153024868229808142) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 974899)) (node (node (lf 1140973581) (lf 112159246368844) (lf 1140973581) (lf 1140973581)) (node (lf 1466419) (lf 9372081023002843512934) (lf 1466419) (lf 1466419)) (node (lf 6510288983) (lf 1153024869035114522) (lf 6510288983) (lf 6510288983)) (lf 1153060609606975676)) (node (node (lf 1532059) (lf 138550008840236) (lf 1532059) (lf 1532059)) (node (lf 101716906541208) (lf 1022424877887946778) (lf 101716906541208) (lf 101716906541208)) (node (lf 811075) (lf 8191201142220318539824) (lf 811075) (lf 811075)) (lf 3195173)) (node (node (lf 88253503491431971867082756) (lf 138550679928886) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026932878649892996) (lf 1022439174357893188) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1958059) (lf 3408231))) (node (node (node (lf 335889) (lf 100064484245558) (lf 335889) (lf 335889)) (node (lf 8707709976289488486564) (lf 139653412798566) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131955422757008) (lf 936836688792256532) (lf 131955422757008) (lf 131955422757008)) (lf 2007157)) (node (node (lf 14026940557) (lf 138547525812302) (lf 14026940557) (lf 14026940557)) (node (lf 33538930286613) (lf 1022439170599796748) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610245066907) (lf 1153025968949411872) (lf 122610245066907) (lf 122610245066907)) (lf 141304359002353)) (node (node (lf 10738679948) (lf 11677581358) (lf 10738679948) (lf 10738679948)) (node (lf 68723570860077) (lf 1022420480512458788) (lf 68723570860077) (lf 68723570860077)) (node (lf 8707908163813707907236) (lf 1153049059767681072) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3473717)) (node (node (lf 88859811120682653817520134) (lf 117660227125306) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436416071) (lf 140754334498910) (lf 5436416071) (lf 5436416071)) (lf 16175177957) (lf 3391859))) (node (node (node (lf 1646761) (lf 1135009369605242938) (lf 1646761) (lf 1646761)) (node (lf 105015240155303) (lf 9298140910026889052236) (lf 105015240155303) (lf 105015240155303)) (node (lf 5973368853) (lf 140750239547412) (lf 5973368853) (lf 5973368853)) (lf 8121147447)) (node (node (lf 10256632912558071889926) (lf 1135026961791287386) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 34638441930791) (lf 1044959917650018318) (lf 34638441930791) (lf 34638441930791)) (node (lf 1826911) (lf 6789194542823244169252) (lf 1826911) (lf 1826911)) (lf 3293449)) (node (node (lf 12819062935) (lf 100067638165556) (lf 12819062935) (lf 12819062935)) (node (lf 69823216705591) (lf 140752723427366) (lf 69823216705591) (lf 69823216705591)) (node (lf 1908841) (lf 1153043563014766652) (lf 1908841) (lf 1908841)) (lf 3350935)) (node (node (lf 7046766631) (lf 13690847308) (lf 7046766631) (lf 7046766631)) (node (lf 15638143177) (lf 6789140486433576091660) (lf 15638143177) (lf 15638143177)) (lf 7449927759) (lf 3416479)))) (node (node (node (node (lf 1335435) (lf 810743599498428462) (lf 1335435) (lf 1335435)) (node (lf 3959808043) (lf 14362083414) (lf 3959808043) (lf 3959808043)) (node (lf 130306155323533) (lf 6493974567954688507918) (lf 130306155323533) (lf 130306155323533)) (lf 141303419314385)) (node (node (lf 13758505101) (lf 15436144742) (lf 13758505101) (lf 13758505101)) (node (lf 91882494582086001678942224) (lf 1026938370838528086) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311441649815) (lf 7674701301061115166742) (lf 119311441649815) (lf 119311441649815)) (lf 1007707)) (node (node (lf 12416393367) (lf 8486313016404165951532) (lf 12416393367) (lf 12416393367)) (node (lf 66524279136281) (lf 1022407285433204758) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510338081) (lf 1153024869840420902) (lf 6510338081) (lf 6510338081)) (lf 3293463)) (node (node (lf 1319065) (lf 1135006070466002996) (lf 1319065) (lf 1319065)) (node (lf 14161600707) (lf 1022425979681292348) (lf 14161600707) (lf 14161600707)) (node (lf 909411) (lf 1153049061244076102) (lf 909411) (lf 909411)) (lf 3440987))) (node (node (node (lf 188423) (lf 12080701492) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 16107044960) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843434573) (lf 8560226076996030562318) (lf 62127843434573) (lf 62127843434573)) (lf 2007267)) (node (node (lf 2214731789) (lf 1035940073541779532) (lf 2214731789) (lf 2214731789)) (node (lf 12282405043) (lf 124803965157388) (lf 12282405043) (lf 12282405043)) (node (lf 8120901705) (lf 1153043560733065242) (lf 8120901705) (lf 8120901705)) (lf 14093884496544902529118)) (node (node (lf 12550627467) (lf 9298077842039919706156) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550600218) (lf 1022407286104293408) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1859779) (lf 7674728336952530599984) (lf 1859779) (lf 1859779)) (lf 3211559)) (node (node (lf 125906229502117) (lf 1135007169977630774) (lf 125906229502117) (lf 125906229502117)) (node (lf 98530627489893313900199942) (lf 1022435875957178438) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1663147) (lf 3260777))) (node (node (node (lf 1253511) (lf 1035927978779656246) (lf 1253511) (lf 1253511)) (node (lf 8707709976289488437388) (lf 16912449656) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 712787) (lf 792723697592205332) (lf 712787) (lf 712787)) (lf 8121131061)) (node (node (lf 1204243) (lf 981902375571374166) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 1022401787338113038) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1126020317460381850) (lf 7674737335355692335136) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 17249042672)) (node (node (lf 12617777292) (lf 125356003328046) (lf 12617777292) (lf 12617777292)) (node (lf 12685107381) (lf 1022431475628900388) (lf 12685107381) (lf 12685107381)) (node (lf 57731273252903) (lf 7969876246530466807864) (lf 57731273252903) (lf 57731273252903)) (lf 3424567)) (node (node (lf 127005338427555) (lf 126456320278586) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973352521) (lf 7674485122781442850828) (lf 5973352521) (lf 5973352521)) (lf 16980484325) (lf 3539315))) (node (node (node (lf 1812062219) (lf 13691314252) (lf 1812062219) (lf 1812062219)) (node (lf 131403519221903) (lf 1026938369496236110) (lf 131403519221903) (lf 131403519221903)) (node (lf 5973254165) (lf 140751447654420) (lf 5973254165) (lf 5973254165)) (lf 7986798679)) (node (node (lf 10268893331) (lf 138547525812320) (lf 10268893331) (lf 10268893331)) (node (lf 34638307581975) (lf 124804904730644) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690001999) (lf 8560081973902582349860) (lf 53332690001999) (lf 53332690001999)) (lf 3260685)) (node (node (lf 14966841499) (lf 8412535051706494795828) (lf 14966841499) (lf 14966841499)) (node (lf 12819325111) (lf 1022435874480783408) (lf 12819325111) (lf 12819325111)) (node (lf 66528037642341) (lf 1153040264614051902) (lf 66528037642341) (lf 66528037642341)) (lf 3227975)) (node (node (lf 3825606697) (lf 125358016593996) (lf 3825606697) (lf 3825606697)) (node (lf 6107553867) (lf 1153018271025725452) (lf 6107553867) (lf 6107553867)) (lf 7449731119) (lf 3383707))))) (node (node (node (node (node (lf 286731) (lf 3539327) (lf 286731) (lf 286731)) (node (lf 12416524455) (lf 139651667968076) (lf 12416524455) (lf 12416524455)) (node (lf 14698504331) (lf 8560172032700990390284) (lf 14698504331) (lf 14698504331)) (lf 16040911023)) (node (node (lf 10403045515) (lf 14362001415) (lf 10403045515) (lf 10403045515)) (node (lf 7010555477762724118670) (lf 1144034160575987790) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232775720983) (lf 140753058463764) (lf 52232775720983) (lf 52232775720983)) (lf 17114783927)) (node (node (lf 7896026202252887867526) (lf 125352379449351) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 100617327796375) (lf 124806918242324) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825364451407) (lf 7969840206738331500580) (lf 69825364451407) (lf 69825364451407)) (lf 3260687)) (node (node (lf 855771900466610318) (lf 12080234548) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 12819292335) (lf 855785090914435128) (lf 12819292335) (lf 12819292335)) (node (lf 108807751456828358694338600) (lf 8560226106682844512324) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3359055))) (node (node (node (lf 7158066364012550996100) (lf 963865986829303854) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550774955) (lf 138552827412566) (lf 12550774955) (lf 12550774955)) (node (lf 1062962225558880396) (lf 1153011674090078222) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 9445818464107210014896)) (node (node (lf 9961593089371192508422) (lf 1106040) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 132503030833297) (lf 1135026961187078234) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076798002144061571270) (lf 8191291199919214952470) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2056379)) (node (node (lf 1269787) (lf 11543363628) (lf 1269787) (lf 1269787)) (node (lf 11511308765289616048152) (lf 1022431474689376278) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510288929) (lf 1153035864956862502) (lf 6510288929) (lf 6510288929)) (lf 3277083)) (node (node (lf 11476967587) (lf 117659958689846) (lf 11476967587) (lf 11476967587)) (node (lf 97926681079912863791333380) (lf 1022431477373730878) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1958125) (lf 1153043564356943952) (lf 1958125) (lf 1958125)) (lf 3490145))) (node (node (node (lf 1368199) (lf 1144013270325116980) (lf 1368199) (lf 1368199)) (node (lf 90673421238057828838834188) (lf 131956697071716) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 101553310987325458780586000) (lf 1153049057485979662) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2023603)) (node (node (lf 5436219409) (lf 117656670355534) (lf 5436219409) (lf 5436219409)) (node (lf 12282388643) (lf 1022408384273760268) (lf 12282388643) (lf 12282388643)) (node (lf 14564376728) (lf 7969786161343779700768) (lf 14564376728) (lf 14564376728)) (lf 141304358887615)) (node (node (lf 14698111115) (lf 1135001672419639340) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150620029082) (lf 1022425977802244128) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 107598678076773038304280612) (lf 7969930285327948841008) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3457325)) (node (node (lf 8412526040113757855876) (lf 8486529194683838267446) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 963880284776317062) (lf 1044959922079203408) (lf 963880284776317062) (lf 963880284776317062)) (lf 7584194637) (lf 3285391))) (node (node (node (lf 1384581) (lf 12483338298) (lf 1384581) (lf 1384581)) (node (lf 61026184060967) (lf 1026932871938031692) (lf 61026184060967) (lf 61026184060967)) (node (lf 14698602707) (lf 936845484885409812) (lf 14698602707) (lf 14698602707)) (lf 958517)) (node (node (lf 1812127763) (lf 1080981567239487574) (lf 1812127763) (lf 1812127763)) (node (lf 9002857885867424759972) (lf 1022420479036063758) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 745549) (lf 1153035864554209312) (lf 745549) (lf 745549)) (lf 3416479)) (node (node (lf 10805764239) (lf 139649654702126) (lf 10805764239) (lf 10805764239)) (node (lf 12685058221) (lf 1022413883576811558) (lf 12685058221) (lf 12685058221)) (node (lf 128108608413863) (lf 1153043562746331192) (lf 128108608413863) (lf 128108608413863)) (lf 3309881)) (node (node (lf 8486322021408760414342) (lf 981886979388588090) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14564270279) (lf 1153003977374351372) (lf 14564270279) (lf 14564270279)) (lf 15906480301) (lf 3449251)))) (node (node (node (node (lf 1138821) (lf 783720902222528556) (lf 1138821) (lf 1138821)) (node (lf 15637749925) (lf 15301640270) (lf 15637749925) (lf 15637749925)) (node (lf 5436448837) (lf 1153043559793541132) (lf 5436448837) (lf 5436448837)) (lf 13577312605488510992464)) (node (node (lf 1155085) (lf 786437) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715618958) (lf 1135033558256894030) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 103367511432038939215151126) (lf 1153009475603660822) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 66527500640313)) (node (node (lf 5972893719) (lf 1144040758115811430) (lf 5972893719) (lf 5972893719)) (node (lf 9076653869361651925142) (lf 124808529051668) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140202699612375) (lf 6789194543922755797030) (lf 140202699612375) (lf 140202699612375)) (lf 3227925)) (node (node (lf 999903581619536014) (lf 125356405981236) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 1144019321196298414) (lf 1022431476971077688) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1080992019110461608) (lf 1153043563551637572) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3375445))) (node (node (node (lf 303109) (lf 1080959577141149742) (lf 303109) (lf 303109)) (node (lf 11745452171) (lf 126458467762266) (lf 11745452171) (lf 11745452171)) (node (lf 52232238784527) (lf 8560081961807954444302) (lf 52232238784527) (lf 52232238784527)) (lf 958563)) (node (node (lf 11745222795) (lf 16912539772) (lf 11745222795) (lf 11745222795)) (node (lf 1080961229026328720) (lf 1035953265466703968) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9076798002144061472918) (lf 8560009910810986151962) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 141304224653501)) (node (node (lf 1270064574753816586) (lf 125355869110316) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 101717040857240) (lf 140752723296278) (lf 101717040857240) (lf 101717040857240)) (node (lf 1859683) (lf 7674674293757002055728) (lf 1859683) (lf 1859683)) (lf 3277089)) (node (node (lf 8338730055520019054755) (lf 126456051843126) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412634141899923931268) (lf 1022425980218163268) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941675) (lf 1153049062854688862) (lf 1941675) (lf 1941675)) (lf 3424613))) (node (node (node (lf 335879) (lf 12214902838) (lf 335879) (lf 335879)) (node (lf 103915728511117) (lf 131956831289446) (lf 103915728511117) (lf 103915728511117)) (node (lf 131955422757064) (lf 140747823333396) (lf 131955422757064) (lf 131955422757064)) (lf 1859763)) (node (node (lf 14026940559) (lf 126452763508814) (lf 14026940559) (lf 14026940559)) (node (lf 6863008549520194945170) (lf 1022425976460066828) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1794139) (lf 7674692299359418548256) (lf 1794139) (lf 1794139)) (lf 9445881521099733975230)) (node (node (lf 12684845197) (lf 100067235512366) (lf 12684845197) (lf 12684845197)) (node (lf 1548349) (lf 1044959918857977888) (lf 1548349) (lf 1548349)) (node (lf 134705543946405) (lf 8191327243009885143088) (lf 134705543946405) (lf 134705543946405)) (lf 3260721)) (node (node (lf 56628540203047) (lf 9372080996614564446262) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035945575395639430) (lf 1044959922616074328) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7315693613) (lf 3457393))) (node (node (node (lf 1646737) (lf 963872583764852794) (lf 1646737) (lf 1646737)) (node (lf 97318524510375) (lf 8412697194487219961932) (lf 97318524510375) (lf 97318524510375)) (node (lf 14698569875) (lf 1044936275599491092) (lf 14698569875) (lf 14698569875)) (lf 8523817079)) (node (node (lf 945853788618670227) (lf 1144031962022789206) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1098981675520925860) (lf 1022431474152505358) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1024097) (lf 8560289137286418513952) (lf 1024097) (lf 1024097)) (lf 3211529)) (node (node (lf 14966595727) (lf 95663954706478) (lf 14966595727) (lf 14966595727)) (node (lf 1135011022429913260) (lf 1022431475763118118) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9076870068535266394278) (lf 7969930291925018607676) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473723)) (node (node (lf 2751782949) (lf 963872581281824826) (lf 2751782949) (lf 2751782949)) (node (lf 15638012101) (lf 8560009903114404757516) (lf 15638012101) (lf 15638012101)) (lf 7584211023) (lf 3219847)))) (node (node (node (node (lf 1138823) (lf 11543814188) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 16912449614) (lf 1400875) (lf 1400875)) (node (lf 100344827885064449117683724) (lf 8191029986742780477454) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 132507191877809)) (node (node (lf 9887797121270329483268) (lf 15301910628) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 62125695672361) (lf 1135024762163822678) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610110881991) (lf 7674674279463350894614) (lf 122610110881991) (lf 122610110881991)) (lf 113643491687329514818043960)) (node (node (lf 3825475609) (lf 810742496161595436) (lf 3825475609) (lf 3825475609)) (node (lf 1515577) (lf 17181925396) (lf 1515577) (lf 1515577)) (node (lf 139652943790294) (lf 7674674288259443916838) (lf 139652943790294) (lf 139652943790294)) (lf 3211543)) (node (node (lf 1297089471455625232) (lf 138550545711156) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13624713411) (lf 1044959920468590648) (lf 13624713411) (lf 13624713411)) (node (lf 1080992018976014504) (lf 1153035867104346182) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3473751))) (node (node (node (lf 1613957) (lf 837768495797583924) (lf 1613957) (lf 1613957)) (node (lf 1417261) (lf 139652607492186) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465358) (lf 1153025967741452302) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 811059)) (node (node (lf 2214731791) (lf 963882479369502796) (lf 2214731791) (lf 2214731791)) (node (lf 3691421747) (lf 1144052852273938552) (lf 3691421747) (lf 3691421747)) (node (lf 8120901719) (lf 1153025968546758682) (lf 8120901719) (lf 8120901719)) (lf 1153060609606910140)) (node (node (lf 1794203) (lf 139649520484396) (lf 1794203) (lf 1794203)) (node (lf 1531963) (lf 1022425977399590938) (lf 1531963) (lf 1531963)) (node (lf 811043) (lf 1153024870511509552) (lf 811043) (lf 811043)) (lf 3260709)) (node (node (lf 88255274414891845003001860) (lf 139650191573046) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 1044959921273897028) (lf 1630279) (lf 1630279)) (lf 1859787) (lf 3424615))) (node (node (node (lf 598033) (lf 963870384875814966) (lf 598033) (lf 598033)) (node (lf 8707655931444491223180) (lf 16107110512) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131955422724240) (lf 999887084514967572) (lf 131955422724240) (lf 131955422724240)) (lf 8389599349)) (node (node (lf 11879587985) (lf 139646903238734) (lf 11879587985) (lf 11879587985)) (node (lf 31339638464533) (lf 1044959917515800588) (lf 31339638464533) (lf 31339638464533)) (node (lf 1126021967331868874) (lf 7674728328156437577760) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 17249059068)) (node (node (lf 12617777306) (lf 117659421818926) (lf 12617777306) (lf 12617777306)) (node (lf 68723570810925) (lf 1022421580024102948) (lf 68723570810925) (lf 68723570810925)) (node (lf 9003056068993060733092) (lf 1153024871048380472) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3522869)) (node (node (lf 88859811120685952419553286) (lf 119859250413626) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047028807) (lf 140753059471464) (lf 7047028807) (lf 7047028807)) (lf 16980517101) (lf 3424627))) (node (node (node (lf 7379454317793767374980) (lf 1144016568860000314) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318524477583) (lf 1135019264605683788) (lf 97318524477583) (lf 97318524477583)) (node (lf 680005) (lf 140750642249748) (lf 680005) (lf 680005)) (lf 8523800679)) (node (node (lf 10256777027746147745798) (lf 1135026961925505114) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 34638441930775) (lf 140752723230734) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332690034775) (lf 6936768495413189017636) (lf 53332690034775) (lf 53332690034775)) (lf 3326217)) (node (node (lf 14966546583) (lf 7527091336166825705524) (lf 14966546583) (lf 14966546583)) (node (lf 69823216705583) (lf 1022424879364341808) (lf 69823216705583) (lf 69823216705583)) (node (lf 62129454243941) (lf 1153030369009254462) (lf 62129454243941) (lf 62129454243941)) (lf 3547567)) (node (node (lf 3288670245) (lf 117661435084876) (lf 3288670245) (lf 3288670245)) (node (lf 1663051) (lf 1153011673955860492) (lf 1663051) (lf 1663051)) (lf 7449927727) (lf 3441021)))) (node (node (node (node (lf 1597579) (lf 819750798753185838) (lf 1597579) (lf 1597579)) (node (lf 3959775267) (lf 125358687682646) (lf 3959775267) (lf 3959775267)) (node (lf 1062963875027697860) (lf 7674566188674247294990) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 141303419314353)) (node (node (lf 13758734477) (lf 16107217008) (lf 13758734477) (lf 13758734477)) (node (lf 11216124826914795126800) (lf 9298194958719975735382) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 135804250415255) (lf 1153025968278323222) (lf 135804250415255) (lf 135804250415255)) (lf 1007675)) (node (node (lf 14563877015) (lf 100067101294636) (lf 14563877015) (lf 14563877015)) (node (lf 66524279119913) (lf 1022408384944848918) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332690018385) (lf 7674701309857208188966) (lf 53332690018385) (lf 53332690018385)) (lf 3326231)) (node (node (lf 1319057) (lf 8855473082258443518004) (lf 1319057) (lf 1319057)) (node (lf 8338874188302428700867) (lf 1022431477239513148) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 909355) (lf 8191327260602071187536) (lf 909355) (lf 909355)) (lf 3539291))) (node (node (node (lf 319495) (lf 98965106835508) (lf 319495) (lf 319495)) (node (lf 33538393350157) (lf 983136) (lf 33538393350157) (lf 33538393350157)) (node (lf 62127843434569) (lf 1153035863346249742) (lf 62127843434569) (lf 62127843434569)) (lf 2007251)) (node (node (lf 3288473613) (lf 112159112495180) (lf 3288473613) (lf 3288473613)) (node (lf 12550840499) (lf 1022399588180606988) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769417) (lf 7674584212968361459744) (lf 66526963769417) (lf 66526963769417)) (lf 14093884496544902529086)) (node (node (lf 14698111115) (lf 981879282807193644) (lf 14698111115) (lf 14698111115)) (node (lf 94905178115550791936065562) (lf 1022408385615937568) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1859747) (lf 1153029268558086192) (lf 1859747) (lf 1859747)) (lf 3227943)) (node (node (lf 6641602578041397330052) (lf 8486466144289054965814) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217785703672605851654) (lf 1022439174492110918) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 9224444023323630321834) (lf 3309929))) (node (node (node (lf 1384583) (lf 1080963975053443126) (lf 1384583) (lf 1384583)) (node (lf 1433647) (lf 17046683768) (lf 1433647) (lf 1433647)) (node (lf 745555) (lf 972867685371379732) (lf 745555) (lf 745555)) (lf 8389566565)) (node (node (lf 1543675923) (lf 117656804655190) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740197) (lf 1022405085873045518) (lf 101716973740197) (lf 101716973740197)) (node (lf 9224371956382669815962) (lf 1153030366995988512) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162371)) (node (node (lf 10805797015) (lf 126455514972206) (lf 10805797015) (lf 10805797015)) (node (lf 139100906021045) (lf 972867686110003236) (lf 139100906021045) (lf 139100906021045)) (node (lf 108203214782563847118798918) (lf 1153030368606601272) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473719)) (node (node (lf 127005875298467) (lf 131953878499386) (lf 127005875298467) (lf 127005875298467)) (node (lf 7047094345) (lf 1152999579327774732) (lf 7047094345) (lf 7047094345)) (lf 15906676941) (lf 3252619))) (node (node (node (lf 9597722763) (lf 1089614) (lf 9597722763) (lf 9597722763)) (node (lf 96218744414351) (lf 1135024762163740750) (lf 96218744414351) (lf 96218744414351)) (node (lf 565269) (lf 999917870841004052) (lf 565269) (lf 565269)) (lf 7986798647)) (node (node (lf 14429659287) (lf 139646903238752) (lf 14429659287) (lf 14429659287)) (node (lf 93696104730989123407855654) (lf 124805307432980) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 69825498701911) (lf 1153018272636338212) (lf 69825498701911) (lf 69825498701911)) (lf 3326221)) (node (node (lf 12819030159) (lf 819754096281436212) (lf 12819030159) (lf 12819030159)) (node (lf 140200551866551) (lf 1044959919931719728) (lf 140200551866551) (lf 140200551866551)) (node (lf 66527500738633) (lf 8560289153779092930622) (lf 66527500738633) (lf 66527500738633)) (lf 3260743)) (node (node (lf 7046832169) (lf 126457528238156) (lf 7046832169) (lf 7046832169)) (node (lf 13758980291) (lf 1153022669072302092) (lf 13758980291) (lf 13758980291)) (lf 16175194343) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p23025 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x371634c8dc48aab14e42aa45598a72156235cc6a10d711ade35086b68d671a8435946b18d421ac2764c0351d913ace2ed8eb29cbf1a9472f47c1808e1f025fbc23f04762fda36fc6df00193b6e52c8965052a24d276cc3cb0a7a0e743294ed78ca603bc7694ed58b7208cc118865308d711a423580269da716e42db808d1c553b46186818306210e6e1cd83c89d9f010c023828a848b173c0d98244953f0b141be84ae952f0fe421d8436951319dc33c8a9e94ff2a2428084ff14fd2a265448509152d3b36092832a9d97294c1dd8a269d93017c00c81c29d8f011402383148cff14cc2fb867f039e15823b4c6990ed13b1632f85cb0d571a643554ec385b609143aac7550e8f1f443a34ec19a1231cc16b8d569d7f1c840964dbf843a36fa75ec1c9052609b2705c5ff0c4d0dfe1bf8ea48ed31aac70587688f131f443c44ebb8a0a1af275cc42710f53ade16786529d6b1a7c10e837306751ec616d87b10fa21d52759c033006a0a8c11182568e8b1ebc3f387449d6316d43154eaf8e921dba6ebcdd70c713ab60f78b72952b2a5402c4eab84e609e41a64ea980b22a5404b4ea780c6019c1544ea58c021b32751c5ff0add3a8628a8e4c9d3f1f443d84e9d8be6157a378c7df0de20162399c78d032e1dd43994e7f80b239fc0da4e9b8cbe172c29882eb05d206c41a785470d561ebc3f387f69d3309d40f24e97892e12740c747158fda1c523eac7f50faa18e274ace9512460d4c4894e9586aa0d5c4c04e8f832e3a1e74387189533099424488268e1b1fbc3864a958df21bba0cdc72d033529b62798a6c9517037c07b4a81951613dc27c84fb15012a2e7478a8b0a062a62543ca9509fa2a1a749c4ff0a0229ea748ca2b1d1f141450e4a7789d228aa53aca7509c2139c53b4a75954e13b453a4e8d94c20ddc4b24e859d0a2982745c6770cfe273a3aec7e70eb93a2633287d78fce1f5c31c47018fda1c023cdc1970f363a1e3ef872c9d0b278c1ba89b49d071ee43b74e138cfa1234709855e8df31fbc37c4e81820a0c4253ec5050a0e29f273fc7350ddd0a9e15380769cfb033c03b4e7b824a01da73cc2a31cef180c1464e7588ce0e741e34e678d4a136c26c85b31ccd39ce72f84dd0b7e11bc23682291ce308940134e6f826a1f0e1b087c29cdb0b341658e2e9cd71a8c34186050d99393e34f83750dd1383e72786cc8f2b1f9c3ca47718eee1dc23dcc7d10f711fee34f83751c1d1da63fd87690d7f1a6c35f8635067539a622a87f09ccf191436945ab8b56169c1c58db09ccb01d41594e639c5616fa3c3c7fd0f0d398633b85f30d79397e2db864d09b939761dd855e9cb7084419a4e5987de01da72bc6a71b6e0d2c6dc82cb059a38ca72ac5d70db5374e35386b50d6e19046e94e538e521c863f687209ca31cbc379c6f300b136de35385bd046208cc6db47638fbe1d8a3b3c7a50ecd393e32383448f8b17b435e45a58f8a1692726c6010d95392e34286ca9c631a9c32882cb059a38c426f47f38d4e1364328834c8dcf1b9c3f94e49858a386a261c1350985391e353822d070618241a286470da5390e2f38e429c8b089c1b08e43813e0962361c69b0d8539062fc86c29ba31a9c6e847a78c021b42374c67b0d81131e37487a689871a9c162837d068d0abe2618073098d0aae157806d055538a635381491c5112be3468105062912a62578645095138fe2fd869b0cf60de435f4e3d8d3619dc2f986be8ac714cc2b14e3b8daa1b3271cc3890d9938de10482030aa51f0629d853f03c91bae37587c10b4938d62d287f10ffa1f02719c4071c6310140134e2f88060ffc0134e2d86c6179412a47b78f6e2002715c53d0a7e009a714c4670a22137a713c6790a121af23c2c7d10f0938962f186b69c4713d42584e218d361afa70fc5390cd217742a94e1d8a7217846f94e1b8d1a04141874e199c161fea70bc65109611ede3f387b69c2b086414a826c865f0cbc2d24e138f721f443cb4e11813e096a707c2bb0675383622e848c8d7b1a6c35e4e0b8ffa1fc23a4c7d10e9138260f1860703cd1bce3e386f29c0f0e541e44e05806a080c0d281c285df0c0419542e585ca19041774e03808e081413a81e29c03119c26c4dff817a06526fec2bf068937ee15e830e9b671a2c6d94de78ace0fa46f34df98a7615a42df4df7834a07026fac04907360f1a6f9c6a7044e16fa6f3c0471bcd37c6023820700ed37be0fe83229bdb088c2f38deb880216fa6f4c06f00da016c6f3c1e7004a0f2a6f2c3e508ad33ce679860d19cd378e12782b29bc314ec35186830ca5377e0a882ec9bbb0fcc30e85948e6b1fbc39a4ddb8406011c0d281e69bb31a842ee86690d65375e3eb87e70ed9375603584c4828f117425a848c828b05140a3802688ab1ff43b4444f889e01bc22a4db59b6a137a19ec69b06ee17ec10e86c31b820cf26e9c5af0689154629c85509ba30d1c1a486410b5e1ae26e7c7190fbe1c126e6c68d0ca5372e352840109b9372635085e308021ae431f84dc9b8f0ea40134dc58cc617441ab86aa9b8710042134dc18ffe1dae3fa876a9b7f0ae419d4dbd87de16523e1c22706910cbe3fa87c2865b0cbc038832c9b771ff43fd4db989ba19441a54db789ba36d6236846f004d36ce29d860703c215ca6d8c6870da5163e0358071056516362c680750b1d) (q (ReplayFast.packedGroup 6 0x106633586b88627106420e85be86170c4c323830a9f430114021818e9eff03247bf4f9f8a9a0ec27cec54d0b2d0016078800501213e6e24184c48f471c1c3d14f9989460f1a7cbc00501253e3e03c8f8e9f2b1be43814f5581e23d5407b4f93872a12c27c7c0a71f1e1c0a7c8c0e7025e03dc38c87249f1f1be40494f8d8c9e190c18846bf8d3e3e2c2d2876f10061afa7c5c6330c6e3e267108f879b820cea7c2c20b03853e0e10681c09cb300dc72c4f819d2a265c49a835113c53dfe03f80a0954b294c27784e915493df63d786928fd71e643f54f7b92660d544f04f798ce612e427b848c9baf375c3f24f778dea1f827bac0e701e93dce05c80b719893dc603e80a69edf031405d8c1c9edb17ec10e87689ed72ef45b8855d179d3da62e886610d553d9e23584aa9ecb19442554f6381de009a708c3e31c213d863d788009ebf068c0da4f5d849a07027adc0370066108a7acc64106953d2e1628f4a9eaf03c47aac70d0e2d3d4e2fd86c49ea319ac1af82bf0d6616bc1a54f4f83f61bca7a6c06b05613d2e1bd822d06993d2633786c09e3b0e0c78e4f4783c20c527a2c1b30cca151a7a1c2b70fad3d0629887d68feb0d4c3f24345868a1fd43594f3f862e0c3a3f6c6870c121fb279ec6710fad3cee16381e49e73088c2df4f37817a025a2a4c3a50a913ca60de82ec9dab0d747944dfd857e3b546fe4f358cda1542799c07f004d3cc634485729e5f12dc2474f2d837a154a795c6890add3ca615f83469e4f15d42b74f258f5e1a52728ce5103293c8e03a8f2180e2133278fc20703d11fd62d385af0fe90d1631d86410d9a16d41a24f1d8c1208b43fa4f1b82420cca771c3611dc53bd622e8ef49e33050472b4f1788023c1278ac5e51e270db435c4f1182823c3e1b28dd09e1b089c6fe4f0b8802135a784c39907593c1e34186050d953c162f3809f08493c0e1db848c9e0315d41db856c9dff38643554efd835206fa77dc395078d3be630286830ae615b4104859699bf337c2168c249def08240f14ef5896e1232779c5dd0cd21ac23fec7fd1de31a443d9c7b30fc10eae2ef83ab0aa13bbe3ea87fe9d4317747504eed8dce1f8a775c12509953ba609284cc9dcf08542c84ee58cb215e43494ee3844e0d2a770c35d06953b7e146828f0456079a74dce9b10013b7611683449d571bbc3a882a09c2b15e42e68e149d531b843814ea18cd2154274ec2b906813a6e15c87d69d33178c3584e738416071a72ec2130b2138ee32d84bb0d2138e623384d69c2b0e942a24e1389721a42708c3950795383e25b86909bc700ac7544dbf8d323a6a6dcc6a51ce536d62998e1295171a946da47fd8cfa39723fac6a31c1d1fbe3538db886ff1a8c1bf47ed8d4638e23f3c6a71d551f9634f8dbe8fbf00f454547dd8a663a723edc6a31d411f660238e9885df047417747d18be238523e7c5e71c211f1e3518e3a8dd31a6c37447bd87e211423ddc0d31bc51516298854481e300b4078455f8a66157a0dbc02f036d06d601781b4874f00c41d3409580560252048c02b0121024e0158092812f00ac04b40f9807a03e207bc03d01ed03ee01e80fa81eb00f407a40a580760292054c03b0151029e01d80a6815b00ec05640ab807602aa0e9c03f03a5075601f81d483a300fc0e841d7807e075a1dfc041077d0f0602083c0877b01041de46c18d361b022b0c5330ac11eb63fa87ac8deb1ff437a47b38ffa1eca3c8c7fd0f211d663fe87588dc71f1c37147378f8e1cda37ec7c70df91ea63e387bc8e9f1f1c3a747078f8e1c1a3bfc7c70efd1df63ef87ba8e7f1f7c39f47198fbe1c62387c7df0e1d1dde3ef877c8eaf1ddc3ab47998f521e622d2c7d10b491efe3e887ce8f5f1f9c3f247538fce1d4a3c6c7e70f5d1dd63ba878c8f071dd43c147a58f4a1efa3b9c7a50ee51d463d287508e831e943a047398f4a1ce2370c7ef0dc11c8e3f787228dbf1fb436f473b8fda1cea31cc7dd0c711f4e3ed86388def1f6431c46f58fa618e202cc6f700b11bbe37a80588ddb1bbc02c46e58dda0162006c6e500191b8e371800c8dc31b840064e418d36390219dc69f06750d0634f8340867f1a7c19f46c58d361b12269c69d09a5151e29885468a9314c42a4439b80920e6a752c6a31d493a8e29d8ea29c8b179c7224e75809239d23e1c6a70f8539be3538e6e9cf3088c73c47a78d461e9a726c6a31c99392e3518e4a9c13011c7044e378a7238da703c0491c0d38b61138e2c9c4b1a847124e278bf2389a700c6a51c0137f63538dfc9bef080c6fb4de78412379a6eec2151bb9078e02381e283cb011c0f241e7808e079a0f5c04703d50f2e02483ca879f01241e743c980920f221e3c049078d0f3602483cc8d9f1a8c36746cd8d461b32368c6a30da11b2e35186ca8da71a8c3694db18d4636c20f4c04703d1070601a81c089b71a9426d44d98d4a13621a6c6a70699137e35284de89af1a9426b44dd8d4a137235ac6a10d6906be29f81ae873f14f41cf40b1808602c22b9c53b0ae5041e0228106814300cc05045538a72154a2abc5390aad15c629d85708adf14ec2b7456d8a7615b20dfc035037d071e01a81c6838700d40e141c5806a07121d7c037075d0eb601b83ac876700dc1d943b1806e0ec21dac03707690d163538344868f1a9c1a343498d4e0d221a5c6a70695) (ReplayFast.packedGroup 6 0x1bbc3b38322a09b1d040ea4f4f805e043c01e83e11e9d412e08580e71d1e03d26eac06f1ba941260f781a3036d411e22b84510bb2109a822c08904e602c277dc3e31df5410e03e80a4a08319ac33481c2a07f2c0c2ae8b0c8f5b1eb43da503b810e38aa5c2c5b920752d5602280471f192d4e0998e2a960f2d545a98b8505b22c1a81ec0b715dd40ee12d902704b13c4e2f2863d1e2540e616a811301e140de08480df01e940d6321864f02da059c18a503385ea0c8a811c57b148939fe73f8bb707b22f1a756d0231d5a2d8a818c2d91ebd40be30f858ca05b00d4019825aa05702f4814c07b0121409e29c853f1f0940960b7829096ab2d5458482d316012d5616a82d716a9408e0fd81f516a139fe1ef83db17612f360d18e7e95a302f40628ad0800b1c340024b67805a00c45854b4d80fe02c257ccfeb0c2114ae3068af88a4314845bf81f116e514860ff81f516cd147e2908b4b169a147c5a445218a562f0c2908bc48a5714ac2918bcca0431c6c07b4afb961a122457d501f80da01ac19a501d80e601d419a501b8aee29424cfc579133d406638080a49f773eec3944fbd8a7214ec10a859300e60cd2422c5390a7e2112726c5431689384608580f697a7190c326853b0a7a0f242564b9997ae2f4c3478b989bd314a42938bc2965714e429f820f03852be6132829c93e31be404849ef85f22c6a4f6cb63162a0b5c5cb490787d60ec2471cb530a862e32452c0d508a1211610681c2901b2efc5e684891655202e0c082908f370a8c313477d8a7214ec03980710b21186e36a8e4c8bc30eec5e0456b87e618842a7c0db08ad152e1b684c18cd21ae2252c5ed0cde3882250c66d0bc10c9628284fb13dd09be4f684ff13e1013601e804d1831014616b8c12809b01340208c3b00a2127462183251826128461c8395078619b42a5826f188d128660980411876014424e847d18850f0e1ca83b0864b010461d8051093a310c1f18c3908fa304a028c051188611ec609426f809a00fc6158fbd18661a3c422847d05ae30e4613854f076101460208c3b023e0142026c04118760134075c11f093a01461f384c8809b00fc615804d040e08246198051188501360268c2501d630cc01f8c2b0606046c19940eb809a309408d8c43007e30ac0208c3b15f22bdc137806f01b230fc19280eb0946311428f889281d7041c6f4856b01d50c961848307009e194c1ce83c684df0134612811b188600fc61580411876011457c8af704de0c1c027832500ee202c25b880c864b310c0208c3b07d201460288c4684df00fc615804118762be457b826f03ce00840d6804f020d09be621803f1856010461d804515f22bdc2b3856b188e03ac3478107101a0f0c03b404f89421294329404d988600fc615804118762be457b804f094212943298307035a01340f38209040e311c61980518d1e2292026c0411876120c621826f007e30ac001804b009a159c62380510d1e30cc7de82d11826066e0cc872b0e1a03c2028c04b009a01443cd84c0809f310c137803f1856010461d804b009a013c30d855b0ace15ac623877d05e20c0c619868f064a1d8c0cd477d95ee2be4075826f007e30ac0208c3b00960134028804f11c630cc347810700e6304c0cc847d0e5a30e43be83950b0e15041d848e3823a3ef408382c301da194a30dcc43007e30ac0208c3b15f22bdc7088c390c36376c6f38c270aae311c2a188e3096e241a30dc309060e194c1ce83ce8ad3081c0f3426f807e30ac0208c3b15f22bdc2958521187e31141f28f99094637d41e68023004a0e742b385690ad6194c183810700e201ac0f18de508a21764313826f0c35405e0d281be9ef311947bc4ef78ae63bdc2b650158ab2083c2a84969888611044b450138bbe0ea42ac50118bce096a7e9c6591fa5403e06980db0845186e30d86170b7d40360228043032140260a48e312011402e20084daa0130524803834c9c63194471850078b7a08c41198a8aa00b19ec7104fe78daa3f9a801c7070e4d135632884d51b6e0d32800c50f0da53ffe7f5860e9ffb0f941e647fd8bde14cc2bd87fc9c63137c2038e309d7719e475d4ffb8de2066a7fcc3f9086938a671481490b7a0d327fbc57d0d213fd63b888071c413fce7e885469fe33f44348455f8d221ecc2af4fef9c42167c19d44758ea61ebc3eb82dd08ea1a527f6c6931fd71ebc3e64fe98d1215b27f3c6011c953f960d986f71d3e151a7f1c5a50ded3f867b08e209fbf083c0e34fdd857a194a7edc21b06753f660d281e29faf1eb43e54f7d9efa20027eac57d0a8e3f443494fd38afa15127e8c7ad0fc53f3e0a08f2d88ce372a2f0c5e11e5937f63538dfc9f9b0e2c0834fcb84d607427e4c10701d703b407586528e131e0c3844fc78b4e16cc2114429885216b42104733818a1ccc2234fc5859608c41a54fc381e20c8c3b3871283a715740e94fc18bc2154a7dfc41b08a13ef608e820706060cc27ddc71501e93cc615784cd00e23cc42ca4fb98b5e16f42124fb78cda156238fc7830e3d3ed630286d2853b1bbc3a8829c9f67035422b4f4d80e23d327d8c0f5001607427d7c13709b11b46304838d0da13eb62d385b3084936be3068dae9f5701d403684569f530f5c3784fa781b6115c7d2c0750561385e34681051c2e12ba7d1c68b0c0e07842b7441d8bca))) (q (ReplayFast.packedGroup 6 0x11cc7e9513b808e01242b9513980ea079289bc675056e11d289ac3611e3144ce2f5857b0ce21582898c35d1e31449615b9124a25f3d5c07a512d81c203c20cdc0e10222066a885c533221544ae33e8fe29d6f008c0128eb6a25308bc11580269e8f0e1c7a351278b9e1512892c65b0ea61ebc16e847b0d29448e7bb90e8a243119c329511f8bea1baa88ec0250752433288dc2c9004d383e32d8e0ea233405c16384ae8ae31a2c2b850e98cb643a2884c65b2211445e1d88428a22b178c20c4e0f8ce6383a889c0710b2d18d62e481b30afa3f542a386350f61444621e860ea21f17bc2be85c3074a10f47e98fd79fae183a886c1372015442e33e87d695f3170c2be8af920213c9e3a487bf04da18440e48f26a21314cc33890d6a20f1814341856ea1bb072418b90dc88eb196c23a510587da0eb212dc5ad0b7a096a881c0350066094a1c4c609071236c2880c1c90add3cbe3398f2e9e5319b47944deb8bb237aa7a1c6751e8543fe3448ea280d701c403582a8a1fb034c05050fb8ba61692786c21105510d6e1ad8f0ca1f3073c86e5007a00e38c41a550f789b2136c32885bd0695371e3368dc6a1eb0d342da85bd0da6191426f4fd58b863f52879c397076543c61088332a1df0fb41d850ed8be218426e3c5df0aa2371c2a950a186f64282875d0cd21c20eb2874c673096e1a52869c049078a009a6fbcdf705120a4410590d2a1cf084c1594f478d163d1a872c0db05651fce3f985bd09b5438e2ca8552a02b40542ca8550a1c3433403a83ef037e154a86fc1350691437633885eb0af615843d98692a1b71a5486ccb910fc6435e34e845f0fa936f671b85531b7a156286ac33305d5434e06682b2a1a3196c72c50cf8362155a6e3c1bb1b8d43362ac9015037d432e09a8f4a9d7b0b141be834c9ceb08b41c0834c8c57176c315475f85fe09b43a4875e9c6717fc3148ebd1d4537d67d18db307d239d46fa84dc8cbf172c32f8546858719441618e3309bd4326200809f0bce109a863c03500ce019419982e4a18b04d415f8ee29efb3df425250c38c06088c15185db0512381412a50c19b6641ec7d150118cca15f485f4f858bce40447c282589fdb3fb43084eff9dfe38827edc2b906a23f6a85fc3190cea1a4a82bc53320ad3cc61fa8f309f87044c7e147fd8cfa1ff276cc0491db13fd633d8ff4837b0d9c0de50b187c242c2837c0bd20dd41de07390768a1b01f428643258216065a137c32504dd3e2e2ce8f8aa1770aec85f50058bda4012809c5d7202542b61f590aca067044c81950878176421a829c0bb20a5413e087904ea06307bc8184f8f816a3e3a0e9c1f503a53b963388ee48a97177c2a550b38d0642ea832c20f216510661b58418a03303248324f9d841e3e727afc1ef1ebd3f4e2e18fd29fb317742a54b858b522e127ccc3e51f313d761058f5c9ee702ec7b94f6f818e3dba3efc1090fbd1f7633b87dc8fb71a143ed47d9840a1f623e3c6010f8d1eee10887ba8e9702e415090190e950dfe343837e8407080c7ec5045819a4112026c03b00990f0e1f183c2969b03245a64fb58d063ed2703c3e31c0d37de01a8df69feb0dd47fa87faa17f086c1ba833aa1570b0c8554e6d9c5e39b409c834a9ce3027c29c84011b72109c2df813b027e0ea4738501386da1b5435b459b86da1ada114c19f033a01da0dec66d037a1f3c8098229044a009c16182ec8b3316642cd8f88a17b1a2c2b950bb8a2a3ed285cc3f5099939ee1088e7a8eb71f543ad82fea11b0eb484683b08dcb0f7406386e4a16f178c35c50b5807a043c3784f35837e3cd40e040a9801202a2859c54d038542c610081190de142be1329042a15b00dc06a841b00ee006c1d7474f8e9e1cba848c0d5212142ae1608026a153033c2284df39dc637cc853c13d027238aa147c3e507910a1e14785b5050d3b561be8ed48983177426050a5900e1b0a851c1b9035d108621084250bbe0f0a850c2c51db9427e29e853907614276233850f09ad426e320830e9cb319f425b87fc9b33176410986211cb2107a620cc411b3e10b46cc50998bfe15b284bc4dd02ca135a6dac3bb0af236d271cc5111c71425628986cea12704bc390870aa0cf058c0b884da87b30f641c9842b20cd424620d80a0a11f01e405a8092a11b177c2a9450b8a361344285508b83460742844c3e700ed421e03e9052a10b182c22750838a52065a12ec1230999094e12985af04b9420607c907f8e3e0f02828c12320a115962b281e6a0fb0494199507b87d20f1a7ddcfbb032941ae83580f08f470e541f183ac8a1b02ec217851b09a2029c3d1850ca0f301ec049507782163a3c07b5075842a01da839c207065541c605a841120df10bc7c7506d80f202d4053506b8e1a1cac0ca506987ce0f1a833c48b077941961c08b4ca0c71a1c367506187e2132a7d4c0411f51417e0d482cea0bb003c00b8076800b1be4002505b80d601bc266505987e2036422850578faa1ed42b14085842a164a041c083010a16fa262c3f1023e126c2624f9f87de3e7a82ac26b0149405e1019016a0a710b405350518066034403b4a7587160e340f1441d86d21072536d05114ea13bc536505189d229d2827c48901ed40ce07082d701e101ce03880730ace1652124c1f32065090e121859b04910e6e1f4856707353e761f78f9c8ddf) (q (ReplayFast.packedGroup 6 0x415c50e85330be60fdc22e912a8b031afc50644af912a2244257837712b604dc6d844af867646143b8845b100e3c2c27a86c088e715f4298866f0d36196c40188011d3e1ebc23987d6848f28ac123837108be1fac337869b0cb612bc4c682b90b0228e429887d50ffe19bc13f86c08b030ae422f87eb0cde196c2c08757869e46122c0c4c106f512be257837a848f28ac22f87eb0cde1aec34d837b0cb6091c30590dd0db612bc4c682b90b020db449685e90c733bcc51c45e98cde1a6c298857d1fc9160632d8dd9147214c42be87d50dee1f8c74f8dec895f44547b6427f8a0e2832123ca2b06f628f422f8893111e1fac337869b0cb617a41a7836d06d624b44c682b9048e28e413f8a1d230a14141bb895b229228ec79e88011cc1091e15c821b0cde1a6c29885cf03661bdc31c8e9f0e8e1d5c3b88f45048a091c16d833b0b0215fc05f832106ee3aaa13fc65b06f61fac337845f020a1a342f4836b131a0ae41a7889511221a6c334918506ee256c3019149147614cc7118f3d221218e418b8ee9203e407440087e30eae1a4c257827f227a0b6c2ba8f09219d17a622f866f0d761a6c1bd865b1caa130431d863f0c8219ac51c9153131a14c415c87d50f261f8c3ff913d143a12dc2828e0f1d76123473085750bd20edc2b68a3aa27b041425584f50d7a3a6e2fc8a0c9bf71aec34d8e55098219ac51c898d0a623a6c3604b7b88aa1eaa3f5ca4307161fac515851322791fae1bd868707161f1c51e90dd231227643f5895b043a28342f7869f0cb6117c1fe8dfb055e287425b86731eda44544c682b91fc614c451c8fd9125a0aac14a8b7a9edb139c4fd4dfb941a17bc34f838b0d0e04148598a3b0a6619c46fd8f6d1fc543762e485c70b8624b44fd854b147137ee15e8dfb21ba0c523f5c68706f60e2c3e3838922ae13d43f546b38cd60dac35951af898228e28d6c9fb222a26327b6c2b913191fae50e845d096e19cc72c8db31f460edc3f54f3f8bfa0fe43754db18c061a942ec917086f729046d88a771e7e0dc47b682c506f6290c4ad866f0bf638843ff86e7234226346e290c31259468644a889122613db679f8db12342196c521866f06e227644c6838706a60ae44ad85991ed946ae2da8258a3433cfc53b8db1148619bc1b889d9026e0e1c4ad85fb1c421ffc37384f31ed227ec496840106ce461e04f906702b13cfe8d291a114ee13cc50e8f3f13f604dc3288dca9e7f27ec09b8dcb2016191427a8a0d1e7e461a8d4c2af0dae287425b8d7ca34f434c1d4839ea34b45d453b51a3827e101c26f51a19b62290a88fc533223d3cfe22e87950f5e3cbc79f90e8a33f16d4721519d8af23d1279fc0f31e7d2abe2be8aae9b630e2c6d84f018ce612dc22e87950f5e12347808e0e8fd715d43f5848c9b6336c48cc4f6986aa3da23f5c7eb1c1d396632d8a3d143a28ec72c8a0ca1c71a1c8c650e1837e4384871519b8f6a44ca8ccca771481446e3ff8b910fa9430e0a08ee28a1f143c1c450af817242ba800c2c722353ce62f286a50446180c1518f391d9e09548618f130bca1a9433481b90ca60b248cc446788ce40028bac1372325119e09b8466a13b42742d99174a33316f42028407205a009a233c5b308cd465e3428652a32b175c36a86b0a327144470042e185c2194a8c6c6cf231a1b4a8c8d1930c8239526e8c1411ba243dc36486b50c7e19048c8446788ce143c26f5193a32218fc72a519182820d2c2de84dca31f00d417646bf8bf20fe435f50958c12400634290009b63144c6d89094a31b180436e4db18dba18046d84e558d6a395435c50c3870e430a8c5c5750d2d461634d9184a3130d9426146378d3e1dac31b51879002389a894c5fb1c41415e72f912909b93d9e3458ea29cc715f46f6cfd30f6f11e434845638d4a180c6f644af8d360ad43288f3d0956200427a8e6084ff17cc082868d095e07240ed8df1024209fc099846b1ece12b427a83b71cc21edc2b1427f8bc61a840aa8187013609fc23580ef1cc5388e2f981050cde1a6c3468e1b06160ad432881c91e7a415c40083b71c4639827f7c76d1fdd46167c586390fae1dc47f7c8011fdd38f671e91090ffd3e2e2d18f8a9dab04d476a409580f202d404a518387da13328c0c4ab095211a41e4517f813e05628bec205055145ee289916c9f4b01bc7d250958d0e0e2c84a517988ea1fda8bbc1411b6d45d62878e4a9d4b1a1c1c58ea4a1eb144c1c2814921e918de31b87d49cc738bc73151738a2644328b8c4011b96397c894c46d08de44a42df4f5b80d200dc0198063208e3d6a8b7c2a30446390a8b6c38b1b6145ae1c585151b61351e2948d46a2d3061c3648188a25f037c084912ea2a312dc8a851678716386a8b2c1b104461f3a889d0b907ea444a8b1c6050ad945863398f771c1d3ce62f28f131e710ed61f683b4a2af1a143049156a2bf17742ac515d8a2a1b4a8abc51522ad456e01b80350ab139be1c28e6ea2b318248abc38d0da545561c581050a2a063a8a9c2af1c363ba680e8ee8a2a30eec246514f88ba3cba8a6c69108f215128a5c5330bea0ff42d251498b123e8a79ec5331e793a063468e80a28f16dc32942c385820b0a31bc5a30c6e0cea1d3c543074d3b8615f8ee0a28b0f7c37851438c7e13728a0c1491d7944fe1c08348a27b04dc73344738d22) (ReplayFast.packedGroup 6 0x5241c283fb05f628ac5218675029209fc1c0895b175a200422f869d0cb63db488a90b7131a19a47a1853114710fee36b827f070a052217dc27f08ce09fc44a889102921b5c3648141200d09fe13f834f07f615244ec82bb02920dc432d836d06d624b44c683191fb61db43a982db036618e213fc3fb0a9238944fd8d5d07f615246ec8a391c4a27ec13f8675213a1adc50e85d7096e0bec51e43fb8a9227640a483710ff6223c515854904fe05241c6895b07f628e433490b71ed90fee2a4827f0daa28f42f889d9043a223c515845f21ba0aec34f86750cb614c486b8fe30fc60fec80891ac911f152413f86d5147a052436489d906e2223c3fdc34f06da0dac496898d0ff63f6a447c893098227ec51c910f1419152652089d9057605241b8835f125a09fc2a4834f06ce26341c6895b0fea1fee6e8876c8a93276415d814914ee0dc41af888f125909fe4ec8149048e290c1c787fb04fe0d3c3ad836b131909fe3fd8a4304fe38944fd85491abb139c51545498a921adc2eb8a3c84ff1fec36d827f1456130430185d714721a8444a8891048e04dc8b884192326415c4fd898d065a0abc50e90f3074a0c6425b8d5c8ff7290c15d867502920dc432d8a4106be24b42748a2b141a17e42cf834f111d167e2cc8efe88ab1fc42cf84550ff5223e09b84f313f610048c346e58c0e3fa236fce99080218fc36f817d09b91b7e44786b0863b196c731431b8aea1b7c7be86910c1e184418e831b0dc90bee32d83a505f5388e2d9828a9c2b20045e887d69bfb467c7384dfb8c0a1a0c8804ded8bb23d6a6e9c5ff1e01374633a8319224935fe2d38fad084e0fac22b4d21808a010c0c34bcb899a12b25d6c37922512ea618c8a3b9722448a006c7830019224e20090b7111f18fc26b475b86320dd415d866f0d3e3fbc7c591368da30dd415d84d709ba13d409386d10d8111ce23984a48cff18ec3e3448187e6114223bc21d1e7d11c623b82fa86bf086c1aa8f691cd20cea17dc57d1fe23f4a0a4c14905f60d7c233c4cf066e12041b28dd086bf0d7c17d814906ca374a1a2c36506890d7e515845f0d3a091c4d586750cb6119c521847106be0abc50e84b70a0a2ea437488010f2a1ebc3eb8f2f05e643a2238ca2b08ce290c17d8149048e26ac1bc895b045a0d9486f435f94560bec0a4847108ce1b6c521845f0d3a0bec0a48247135619d444a88910cb638f451d868906be26341968319170e1d6c86b81c90fc63a8c2ba90be88e30d9415a847088cf0bec0a486d508ce19fc1b284708cff287425b82af048e26ac33a865b056a0afc4c6832d063243648744471826a0d1a233ca3d05f6052412389ab112a224432d868506be263418c90b322ae28ec87c895a85f7052412389ab0cea196c4ec869f05760bec521837508e2119c51e84a508e62eb44008a390f5e19fc3eb4807880238e23dcc3f921f5119e17d8a431d3605242eb89d9048e119c4d547578a122832238c2fb14863a6c0a482fb0db6175c4ec82471356290c233c3750cea196c71088010f5e119c1ba82bb0d3e46143eb834f0a6246ba13fc45f048e26ac52186750cb609fc1ba82bb08e11bde32d8e148da337041a0467f8bba119a238c7571bf5119e0a48247135619d432d8419131a0c64238869485f7091c4d589d90576052417d84f51f6a28ec33f8a1d0d0a455c23387c712b628ac51e81cf2212466a33fc2fb09ea3ed451d8533048e26ac15d869f029219d432d845d0dee1ee43688533048e26ac15d869f0daa1d142bd8a3c85f7052412389ab0cfe28ac17d85130d0a425485987c712b628ec51e8373039e15ec6bf8d21041207a2368c7a70da228f44ad87b5839e44ca33fc45f048e26ac15d867f1cd628ec88487930f6a1b3c3d386851cb11ed612389ab0cea145450e9151141919fe12389ab05761a7c0a486d5147a201c7da8a3b0a6644242bd87b50e8a19fc50e915712b5201e12389ab057619d432d8515055e287425b84e713f6178c20c898d065a0c6486d42fb8d3e0abc4038a1c829322544488bcb029213d4804919882932f2c520888f14861b5c34c8247135619d444a88910cb613a45158149055e28748d48a0d08ba12dc4498e2717a2123c40082fb0fad05260a485111c6238a25e5ca41111e290c12389ab13b20dd48d291a891271e443f082471356468487483191319223e5208a77148245cc27989fa900f091c4d582bb096e117433a865b0a262f2c6bd87d30dea1e643f08f2f05ee1a523f5c66f0f891e3e3348559223243321afc66b06be37f23a2c65b08ba458235fc53b0b1a2f5a2f4c5c3052a3d142c0c745048912be2ff868b1e010dfe36a837e86f70ddc2fd821d1f11091e123837b23122762240ca2b13b20d948c84247848e1fac240860b06f61aec32d90dd0db63bcc51c854906d60db44c6892d057217a422e84ae8a93182c35d86db1de628e42f6866f1caa1adc31f866b0b5a263426b82b909ea11cc35e4481890228f2257d175143912061bd85d70832263415c865b0fd619bc2c08a390a621a6c25789fb074a17348ba8a1d08ba12dc37a87ab0f1e1f842a4848105ae43a2257c5d70832263415c85d3069e0db4257821b1259174e09b8dc88b03175c44a88910d361a847ec84c1125a0d3c1b5821b131a0ae425789fb0ba616041bb895b0c06452409b91751476)))) (q (q (ReplayFast.packedGroup 6 0x157a4f5c57d222126f618b8f248cdb3d54447866c8ddf27ac10f89bc8cdb19ac7aa8f89144e19b47a28a350c76285c25b8e1914b2117433785f91e7e36d437788009e8b19ac7a24f899f12201c3358a3509c229027c4c66b1efa28147c4866b1efa3d163368f550c76285c2fc9175144e12dc22e8db51c32294c52c85ff1e893e262738a349efb223c7aa46ef9ba6294a18ec31d0fd50a662e5866f0af2398440188011d3e1ebc8a6429785320a5c3774e198cde1fac7b084628d8738643614f778a2645627abc0df02123d5a550c4b515413db62f686c29b0f15dc6c34f558cd63d527adc4e1147d3d5652e84ef147d3d460708f3d822241aa336c66d1e7a29227a2ce270a123c0678088009d7f3afc3854f3d9e7a091a7a1c14913b93cf62778f3c9e830fc42a74f3f8bf2141c35e4f3d8cda19ac525431d9006200474f87af06393cbe519857d14590c76337831c9e170f9c1e54f0381ae0aca77fc42d19513bb61f990748f8b13fc33c87c49b9704dc6e54ebb8716438a75ac38b20c53a6e33786bc979b07bc5e6473f8e321cfc7d84e9980f20292741cd5118d611f469f4e7181a60aca727ce4f14c205244f288b111661fbc734ca3709c2290a3f7d1770fdd398e1168135227d396609a81569c9f13bc5214e3d826a3b8a54aca95205538c636b86269c5f387c80b856e9c530d4c4cc4e159dda3b1236fc5e30dbd37ae2e7919c8d7f14e435f43a787b60e9a287c50f218137662ef911c97531a946f5459f8cf2167a454c5cf1e891fbe1b281410696190445487ee8f63173c7a281b30f612e462ec862694770db48b747b58b9e15e47a28fd11dc91e7e4498e830f691e762d984d68b3717942cd46398d06458a2d1c79d0f3e1f5c3b885a3067d11c61b887c6829328ec23886390cb619d415d869f05e20cb45c8845d096e052415784ed175226125c8c9f709da091a51dcb910c72052415784bb09c245cc23882f1065a18e432d867505761a7c4c58a1b0632117451d4b9188e218e432d821f0cea0aec34f82f114520cb44cc845d096e0c645c890e888e3052427784ed0976376433a82bb0d3e3854502866b06d613048ca89fd08e2280270ac14909de13846ec911522e628d226dc5ad026e136a6ecc21f029213b42778dd89bfb175c20c4dd994c244545034dd184ea45f25c8c7e30faa0abc5c84d5d8d063c1c8b184f51e0512961b584a498ef12ec1234491808200f42484bad89de28125c3c5dd22b529de88186a51bf9299e23c8c76927315e437b88ad9fa238ea454c5ad0d711ece2f5857b115118e68ba86388eb317bc220860e8c7318e427781488c7318e43ac88ad146a1b543ed4759911e1d62238c65b08e218ba3acc639115a1a1432d8675057628c451a8149097613b44fc911513160c6434a87e30fc21dac3ac915712b20dcc3d988931fb60bfc517834f12560724302856f0ae6130404f83e90b2e0f0c7d58428922701f47c847b38cea15ec3da87b31c7522b6270824691533ffc71d489385763ad23a7c4e1146d18e610f8a3709c20522317c5311eee118a2a4c0df1ea9115610e833a85f704dc8bf421f85f6393c10f83750cea38842fc8220843f0dd433a82fb1c4217e422a821f1c9e13d444989f509da052217dc5490cb218bc32a82fb08aa200c10f869f216e130449789fd04361d3c50745498a921154335821f0d7639522a4c3750ffe1dac17d82bb0cea087c40084550f5e052427084bb0d2a0c64489898b04360d040938dc9073313b44c242fb88aa107422a85e5043e0bec32a86b885f70bec26782f1065a20043d7875d0ffe0dd435d867505761a7c19b83990c7238f486b8319217e14c45c382ff21d215d450f8a45071e07242a4439988aa087c26042fb90021ebc33a82fb13160c6434a84bb14550bee22a85e51002087c33a84c10d6e0e643d7867505f612ec27686950632261222ac455111f13bc12344558292138444786bb0dae1154513479b82e240922edc5db0c061e6a447d17514691fee22086128eb717b4307474f8bf21ee2368c43b1ff11ad627284f1127116663a781948733027c2008f1721920fac1d8802507323e1410b86d0894b19ac35a44a18cba42fa239c4410869118e32c8ff688c311042218a6688ab091c25d865b0cea0aec34f848309fe11741578e151c9d0c6e0be81568443283427d8a0a843f1fec1a7865b08aa0dd433a82bb115222b48c28fef0b321d6c23184610f5e265c4478a7714b217b425284731fea200c5258221043e1efc18d84a094ef0d3c32d84550ff619d41ba82bb111e3fbc3d7837b12ca1aec30181490dae12ec34885750bb61e6a447c34f126a086c7fa85f9142d1fee1b5834f0eb60db41a7891304363fd42fc89868c73262c4c7845f1e81115633a84548b3f17e428486c488ab0aec1ba85990d5611542cf45498d12181c2b7446b88d638bc8d3802688cf026c201842487f7177c71780270752107a123c247135605260a4827f070a152413f836508ce28ac22f8a430d3615241fd827f0cea052432d8dd9147214c41c0895b175a20047a1898d026a3d42233c54908ce09fa2a4c27f029215241c28a428a93290453b81490cea0dc431c8549069e09fc40091a11ba22632364c227055115262a48a408c733a6c710454984fe225444884e91e3228aa1fdc27f0a920d941fd454984fe) (q (ReplayFast.packedGroup 6 0x2a432f82cb126e198c52186990bc226640d98b5d0a4a2d822f0c0990bc2290a34cc0a90a72297c29d8a4d21be197c1fa876900e242e2331c0991e2614e429f8a5f0a76293486f80a90cbe0b2c49b86bf0c3a198c3aa89988cc702642d486b28cbf14ec52a86710a72293432c80991e2624dc2e78b7f0cc612cc34887e91d3e22a432f85468cc731dc5e7465f8476436c4cc40a98a7614e452690df14be02a4259853b14aa19c429c8a4d0cb2026478989370d22290c3f48e9f115226642f0d115065313b450340a9815214ec29c8a4d21be2f3c63b8a5e815314e404c853b0b5218f481786b0813329840548099042a16dc2d490570d32107c792409994c2026405490e30a72293449b8329108a435a194c53b14aa14e4526809901520c5c327853f0c7a0ca452f81c105da3b941a78e14813316c42db864f0b5222cc4588df301520c5c871864f0a7214ec31e8a4d14aa026452f8ee50fd21f8c74f86e70cbe3b140d8834f05d902664f290e31c522e8404c8b3b029e198a04cd0e313ca38a45d08099169e05443314099a1c62c540708ba10152211445888b3046e0bc408885e1165a026407a87f509e61c5c56b86f91e6d178629d8a5521c614f40828a29079e178450c46998a7214ec10a86988feb034c127814f06de3d2c786469987de164a331c0a921c616e42d488451f7a407433182571cb6049458a8bcf08fa4252331c36f14c23a545d040a99b7e193c31e82eb01510b9e10481e4813319342dc864f0b5214fc29e82570132053c7b140a994c222c46df80a916aa16e42d482e704ae027c50390cf09d628da173c99914c214e452690e3126e22a43c687f71b8902a66df864f0c7a02a41738b07133102a6462836101510a961fa87688153193c32186bf118a36fc12790dd061a0dc415187d90b6e193429d82a51eaa2444423890f106221dc76881050d32198c3fa82b909ae23bc3b680a911f123166df864f0c7a422446285b91d7a2d54321864f0686429c186806322f923165aa86bf0b6e3d2c8538ded122213cc462508985d60dba718c6430c9e42226dfc6bf1b7e409c59585b10b5238c26dfd0e30c9e14e431e8a4d1b7e2982844d089061943e620d83ae854f14e429f803504160a9c0e050f58a7614f424e83caa1e7193c31e902720760ba27c3cb510a862daa152cb550c86193c15182a5049e1f047c3830ca1c714e4526853b21bf29542bc8a5e8fb3190c327853b0a7e0c3c3ec8f8c9c9b393459e508982d20c427c3c6430b72193c2d4825721ba0a8c15283111f0e040484450dd8b7216a412b82a3054a1f0271ac5b70b5238d2867c53f0a7a433a86dc36b1741435e86b8998a1b316a431e81510d71435e0d98b62a1ab190c326864f0c9218f40b481631dad01b629c853b00de01b42c84f3f8a7614f479f46bf94b61b6c35f50cf828a397a85fc3ed213d259e4b38295126d425684f8bb6a11305fc76946bf8a7214ec5268a550aee1afa7c3c6430c9e14ec29f81e51f0d41d6321864f04f209dc186503b8a7214fc1258b65841607023aac1b316c90b6e15c8665043606cc122875505b53bc62db85390b5214f41f5842507652a565a28acd166a02f40888a9481d303a481d45618ce219642bc8ef10ac141ae82d906787e2115a2f4c2190bd1415e1f98768a05716bc2da8626a04b02f480fc111032908ce1628232a023035c7864ec787e2133273ec3f11cf939d61238a3e9c93256414a892a953f14a41bec5271b450b160328a9f06fa39241038ed5066908ce54f837d1c92081c34682c51d8e041476a8135203a407c73a834d045208cc05881869b9b40046e65009987e10cc6cb4d9b9b4e366c2168c44a00f364c692855d0b2a36927ffc05d00c2133274dc5f91d353fe63028683227524e633889389fef1a3416386529feb104c2178f8e9fdf043c7c84feb809242227acc5e50d711e0e27e843b089e367a054c4652215016602c86f10f061c1405483be84db17dc1364363826a17941b182271eb21ae27c3c30d02ea0c42757c3e50795137e352914709bd1b1633b86c48b3f3f6c6e0859e9c6b026c21345cb8a62172c71a8ec48ed314ec29c85928c630dac72a462d8ed218b43188f868c5b38843168768912739ac0f243738b8a1aaa136c3731126073c757826c8597083c0e04231859608c41a64fe98cd60bb4174820d1e353f961d484269fa702040134fb18d4a44827c5c60b0db53df620090669eab19ac01a82ea950f2a0454349b79c9e26da7a1c66b00ce00d403290d49377124c157479d9e8626ba335cf7d0cd51b2e27b84fd141519b627b84fd137519ae7aa824709c219ac51a866d0c8243d433685130c7e1e747c5866d0a2619ac31d86dd0d953e2e33685131eaa19ac300916d048e13bc2bf4f898afa15e45274f459e8a26c24f5c9eb13a93d160a489de93d705244d3457f93c605244da45458c161b721d1c3a30afe151223bc53108ee1f244f545f58eb23fac709455f8ce60eec2fa855e9c2719cc70949eb8bde27aa79fc3e9079111de34f84769e4b13cc503466d8cda3c942798f3e93e716f420f466d93e63cfc33684e9146d3bd63398ef493e718fc6e549cf93e605244e74f3f8cda19ac5304f259efa19ac50247dd89d227e23d6c6f70f5a15e43ee466d8cda3d5433582470a0213bc50b4db586ee0de44d0455f8af2) (ReplayFast.packedGroup 6 0x436420f8e5f14d902ae04780a50bc2025a052c5390a7e08dc11e8f8316b10016003873500de2dac0fb86f9000a2bac0528acd00f202ac5a28091046e197c14f8b588157001457580a5159a01e4003873500de2dac0fb803f010a2ec437c802d022238a45ac908f03de1bc43968705014e10ec0cb40a5800a2bac10880070e6a01bc5b581f7007e021401685390a7e3d740698b5903de02ac127814f05522cd412f807d02a22d1408886f10e0a0292055c53f0a723d745ac8005042201bc5b580070e6a1c342d885b90c9e18f45cd82ed05b240c411b80ab01022cd407080f1022204245a28b2320220bbc14840ab8b6e16a420f90fc800b001c39a806f16d607dc3868043000a2d640558b4502220a9c019807f1c5603741818b9b094f0b6407843038b6e16a41278e5a854f00b40378b6b000e1cd40fb800516b207bc042803f01562d1408886f10e5a37fc56640058086084400386f90a7214fc01a884503823d741688237159a00148148109166a03a459140ab800e1cd40378b6b16b202ac566829f853e2e6c1209030853f2b34003873500de2dac0fb86f9029a2cd42f090788157054474a80ab173507de5d885390a7e031c05d80c1018a2ddc5758acd168a05447ae8e9517362d64055c237206101be0428bb1040e1f0403780c701762ddc13b8aea810b0f44042406f80de15a41818b2302121d84178802d0de61c6c81b406f840e1f0412f85390a7e01bc38e871b0ea21c1c0fb8b7704ee2bac74c80ab159a10b47ae8baf16b23cfc0fd8bb683ef081c3e0825f0a7214ec29f81f703fe2d645db81c10b1a08dc305829e83a30bc481b40078e2e001c037cb670ad1001e0168b6b007e01bc0038b2302120a9c0e886ed094e198c5d844a7800e2c8c06f84a70e2e0fc41f2851f1765198e06380c516ee2d141088f1a894f001c591871701be190c32786490a7618f42538bb317a63b6428fd04f175d129e0038b230e2e04941adcf9b0fbd074629d853d07a2021434c8bb707ae211a042c5390a760212003c00703a22dda180c0b51d31001e0038ba50602030c331430196d607c40038ba516d600fc01685390a760c0437683d11bd90c060888662810b021473f4007823a01bc5b5800704c643c45bb400796d61d340e88b7703e2001c5d880c70542085629c853b0c1618342c68bb6800f2ee45b581d116ee16c41b8806f0c8614ec6ee8bb7000e1b4c10a428f968a059c5754215865a243c36b40078e7a1c0c29e8f9903022ebc57581d30172001c6f941d1823a01bc87840cd8a7614f4147406f96d61cf439586430b6214e429f82f1129a0c0403786d301322ee410a8bb703ea0d6c2ae8baf019a07440d18b59041a070478986d6819b2e9432185b10da602645dc811d0b72193c12f826b04c60ddc5758b77042203341588623094e05cc1a644a79762219c0b38feb168a147c08880c5032d0d6e5d2853b03ae0754131837703462ddc4ee8b59204e0d6c32f4215976a2e9432185b117722dac32685b90a7214ec6ee8085205e2ec41f483f516ee0a245d784a71766098c242842b12d901be037811102d62d12037c301174a0bc439e802d0a7214fc153806f176e0f843b28ee503462d6401a8845041a0704171835b1736085457580b9016a38c210ac0450a7614f40748b35067227742ae8baf09460f3a037c06f06022e9408e804505e200fc39e821516b2068c772cfcb03022baa10ac2150a7214fc01a807720ae0f445d886ed0182031c718cacd1eba2dda153c1f103ea2ddc7688bb680df047402285390a7601bc71881ef03e207d45ac8b77176e0a9c7734e31816601bc01f85390a761bb46f6c3e1010a2eda4a6c2f10e2e25325e6c4830a7614f4243848b17663c2c5d74b6786060bc44a6d03716451d9601f81f50dd91d8601f803d16d60c0c591406d9d8a01b418b81c91dca38c43b08b23225e2c2a3b0c16902ce2e946f68aea8cc705a45a2406d862e43cc3b082f9164601b41e883e10cc62eda036cbb91e1a2d1418b90f30ec20bd45d28b0b16b20b5c327863d05d6044c5b381f3007e14e429d894d131e264413c8aeb016e1bcc5e68765046e0c9c0368579176d0f861e883e107ae3c9687a8bae9e1b0c5c8798ec50ec32c2c08981f316b2068c16b81d10e761d841914ee585a2409c5ac82d716153b4629c853b205e2ee2762c2f905ea2c8c0b48ba49d7b05445cd4e958b6e16a472dc41f1efd38a632f8237012138561208f5e9bdb14ec29f825f04d637b26f9c53b0a7e029482a825f1bdb07ac5b54599822e0a6e0618599053536fe021804705212e5e17e8b2096ff2e5c17a8b7280db187c0364b7b8a7614fc10281e693df27bc5a04b6582fe03ba036c06d21cd2d5629d853f0412079a59dc0a516031c04394819494b72c7c596855d164927be4f78b3e936f40fc58a496792ce296a488c5390a7a44541d9490f8b52106247cc8f9177523164628b4691f32f1c2ae8b6e918b2cfc2ae8b4e87c30f6c1f08bb290ef2d648248b6a8ad314ec29f8568908f0f245d7483196c211f4580409981321b9a3fac07509991d5610890e48dcf26dc52f46bf91522dec7ed40a987da02a234cc21520ad198e10987688cbf14e429f8b6488232d74562841116b117865668413176102a62db85390b5214f421283ae8133026478985390a7e297c29d8a4d21be))) (q (ReplayFast.packedGroup 6 0x2b0c1d780790826024c1f686ff16961dd4292844681cb00dc2d4863d029e1ae40a288d5026203920a2c53f0a7a07dc0a284e9141507de29c853b00c2017c02388d10b262312054c5b7087200dc32685a90a7e14f4093807d09ba0a7405484f109ca298c4658467004e03740fb905281530a74292864d0b6e049c26e84390a7216a429f863d053e2a0c5428f1312221ae449f899b038a06cc59e8b6102a202a214fc4e1053b14e429e829d08120eca14ec3d50176111c3c58701210d0a3e29d8e0684cf0be442b42639b9e1f7a130c5390a7a0fac87c42559d263a42124cbc5085a2efa10ac80d042a12142438b24842b2ef42458b2883f310bc2198bba81233e5404841f7a00604ba001c003161506d602280490959038e07380f681a7017c0308768815724f435a893a80df010c799406d8216039c7dd40078a3a0c92002c53b0a7a3aba001c003000a2e340fe81f916ee43cc5ac4003800e2ec40028b8d0226000c59180df00de2b3405580f10e2201b439b80c703ee2ddc5b587d916f502ae0028b8d0a7214fc16882d705aa2d645cd8251038901be0018b2301be00f40038bb1000a2e34089802d157216c429c85a90a7e030403680f105a20b5c16a8b5921e6381459581c516ee2dac7c68bb71cfe18a411b8f1305f218346f189c9053a2734205826704c2172a036c0df007a2ec40028b8d022600b429d853d0e161c4438a86f307a239fc1ea8baf0796120c07c82f105f22d545b54003800e2ec40028b8d022600b4022806d00de1c44069800315d600ec37686f901562d6416b903301e22cd406e80e301cb14fc29e80331fa502ae0038bb101a600b40368005171a044c0018aeb00761bb437c806f0e22011429f853d006a02ac16880f101ba03840138b350102038e56685e1211d02ae00290f316ee00ec5c68113005a14e429f8e05165607145b58bb7046e14aa001c0071762034c037871100da01140028b8d022600b429c853f01c62ddc0018b59006a03a459a80e101e20b4416a8e05165607145cd8b6b176e08dc1288765159a1be4055400380de1c440718b77000e2ec4069806d008a00145c68113005a0b5c81980f1166a000c00580e90dda00cc39a8acd047a06d2071c005171a43cc5ac903302e62cd2069c0bb018a0a3a037c00717621cdc03780c7017607dc5bb8aeb16d6029610282770f8101be0168007176201b40028b8d02261bcc01f8b6b000600145c6853900de38145ac82d7107501be327853b0c7a0b441758fc305e2376a036c3d107ba0f547928bb2800f00145c681130c9e14ec31e80a5000e2cd4070806d05a20bac07890f30e162ddc380806f15d63f0c1788ddb215e2daa037c007166a03840028b8d022601b416880f10e261d9c327863d05d6029429d8fc305e2376c5b5824905f22e940bf8b2280db001c59a80e1000a2e34089806f01e21c34395806d168a034c5bb80c30329034e00290f3000e2cd40708b8d022601bc07887130ece1c4439b80a50a763f0c19382f11da22dec5dc8bb710ee188c2be899e80db001c59a80e1000a2e34089806f01e21c2c39085b10a7614fc069806d16d62dec10287d903ca41d4575816b020a45b403e812f15022ed2069c0d316b2001c59a80e1000a2e34089806f01e21c4437e8b7701c62b3411e80aa81c72ddc0698b59000e2cd40708005171a044c03780f10e261d9c3888737014a0394071823b1d79038e0028b8d022614e429d891b123a3d7c0718b6b176e37bc1788b5481cb034c2dc85a902a20952071c005171a044c2bc832681a7001c59a80e1000a2e34089806f01e21c4c3b3853921e638145bb8b6b1d8a37ba055c07b017e0242037c007166a00145c680a5022600b429c853b0a7e14f416b82d516b22e6c87981c3165607141288b7700ea2edc11b8acd017e40a405586fa800f00145c6806f168a001c16a814d1735001e00285b70c9e16a429f853d0c7a034c56680e316b20bac0038b9b170a09044098811028a109c48c84e71229038e0378b4501a600142dc85390b5214fc87980e3038a053412c40e3800a193c31e82e9000f01bc00340d380de052c5a2406f800a2e34089806f018602f405b8b77159a2bac8798033029e010c0bd80e9160e2ed45918bcd0a9101be0028b8d022601bc0ca40a58a7214ec0f6820103fa2edc5bb862107e61642037c005171a2ae4297872d00de2d6406982d10149034e0028b8d21e62ddc0fe8113005a14e429d853f0a7a2cac0e18bb700ea02ae7d48846814b00145c6852f157201bc5ac90f316ee07f439687630e561c34089802d01e20c9c191800301be039407186750cb61bc459187d5097a0f84042c7e30d2101be39687630e561cd43868113005a07e416b80f1064e0c8c001800b01ca038c33a865b0de206d40db86f50b9e1eac1d14005800a11ec5d981251d8d001e0a68b44800b001c39a802d0c9a193c29f853d176202140378b6b007e07dc0028b7703e202ac5a2811101a62e9410a826515d6010c13180a5006601fc5b28026814b098c055806f16d600145bb81f1007e02140168acd014a2a52131c00516ee01bc5b5802d007e001c39a81f703e202ac5a28111176202140698ba5042a09940bc8aea842b2ec410a80851d55034e0f8803f04c6085475540ab800a2ddc003873500de2dac0fb86f90b6e16a40558acd0296) (q (ReplayFast.packedGroup 6 0x14ec3ec8b7b01ca051404c8b29165a2c8452d8212828b09245a040998fb22dec05480e9000a051404c42498a762d2c5a788c504271a3c4e541458cbe3c4c3ec8b7b015203a4002853b028a2e644e589c11ed6122410a816f15d903963ec8b7b015203a400289ef01ca084c32f8f13028a2cbc17c8b74842714e429d821316522cb452d824904f1084e177821281cb1f645bd8ae502da0392177c003074214e417c8b6d16e63e1c244868f153903a6321864d01d212b2109cb9305f22dc204cc0030a7214ec41882131ed602645e74213800611f463b8afb138107e600780cd017e02d4060804b16922bbc5bc80a516de2f0c59386430c9a193c0b68ba7062a05bc17e8bc50956121c4d3400f83f2033406080bf16f202d457780a500962d2405986430c9e003c03a83f507ce2f1c47c821302da0c5483e4213819a030405f8b79016a2bbc0528b6f164e000c1d085b70b52108c29c853b171e1f6417c89c71372150c8798410801f02945b7804302462c9c00185390a7614f41e4800f1cf601dc5c787d90416084c17c8b5d178e23e404cc543138d003e5dd8b270c8616c432685b90c9e18f400780b10f3645640b08bc50962026426f848b054f0a9c46341f98166000c1d085b703f1092600183a10a863e1c47182f9163907562db85a9084d03a61f28bd2819b0a3c55e404b80ae02cc00180bd016e0bbc0258ad1157602a40528ad7158e033456783930aba03a455f81d51582039c12483c10e3e3842124c0cd159e000c1d085b709122b4c0fcc3f1208d075600180cd159e0e4c0bd8abd15aa122c83f87de81d302f402582ef15a202a456b80b71576029456380cd159e15740fc804301d207520fcc0030a7214ec01a81f91205075602580bd05de02dc55d80a5158e2b440548ad7019a2b3c2ae85b90c9e14ec56081d515920d2c4ee833902fe2b2a0fcc5431589075602580bd05de02dc55d80a5158e2b440548ad7019a2b3c2ae80030a7214ec81d8ac50a862912025c2ef018a02cc00183a1009607e4181807f014a2e7c5b781d50a7e14e47ae8b5d00060e842db85a9161e40c411b841f01410756062804b000614fc17785391eba2d740fc8043006601fc71580dd07420c0c02987370e222e7c2538b0e809702dc02581d504910c8e23e8ad884f31a3c55941d5816e012c0668aed00060bbc0548af50a7e14e47ae8ae10a8600cc059853b07e2075456d81d315c615744828e7b0fb22b9417c89c683ab0fc400180b700960334576839305de02a457a853f0a723d745708543006602cc022811f1cf601dc572820515c615740ea8779074e102445241d58346015c02a87410e721e940ea90490632161a0e9c04716f639ec3ec404b8096010c019807f026238aa025c043006601fc71582ef014a02a429f85391eba012c05986430c9e14ec19180b104be09e43f383af019a074c0c08101076645645a88b5b16ae02642ae89dd06ea26ba0e9c0dd000616dc326853b16322c7458f8b2514b6068c1c981d313ba13741d1873c8767000c1d7854300fe02cc05882ef008600cc71580a50c86193432785390a7618f40c0810309be45640028099051e2c4c5818b0d14fa157455543af85de01fc05980b104f2097c02180331c56037405280a90a7e14e47ae805300aa2dcc5b18bab162a2f5c31183af01e21c2c388873b0e6e422c7af8b7f046e1d521d7cb150a7e14e47ae8b6305b227b43dd8ba08747000c01885390a76068c2a186e102562aaa054c3f301510c9e1c983bc864701fc02180331c56193432780f301dd0bbe061829f960a0a3e23f800284df0f54379409387ae1bca001c003217e024a130c5390a7e14847ae8eac8127000c14f809284932bc423d8ad883f3031481e4093812637a473a40e596d22e5c5c44093800607e40728092828b188c36e40e5806e427c0728ef0812707e4049800304920a3c0a28061213d051601b86430b6219342dc864f0c9218f414e8add028a054486a8ed71da62ba41a6810302d6040457986d309a202641378e91054e0dd43368a7a828b2b745768145006e19342dc864f15ce0d2c0ad826101362bbc71580ef02d205ac5748af30672134421589e6849316dc326909683f3000c85f8aff08f62d2a072c53f0a7a010c03f80270c9a193c0b3816101dd024e001809301ca000c84f83eb0a76381c0fc82490a7a14e403083b30146000c01b86430c9a193c324863d053a05ac76b80ef013638aa176cbc7085a2f02165c1090a910a9e2808e9081cb14ec7038b47085a0a7c5a44093800614ec04980e51c0e2d1a072c0030a7214f407283eb04c20ebc204828f1f1e2b3a14ec13116a50396001853b1c0e000c15385b70a7214f41f783af0b72193c29f863d1e0a039458682cb0296054486c8b5b1bbe2e741a5829c854f0a9c2dc864f0a7214ec1478bc101ca0514204814b013e054486c8b37173a0d2c17782ed151e27741aa894285df2a344a0835513d10bb61ef80bb0aee11243c587011ee10a9e29d8e071775024e0018093053e2c3c85f847b17850a7e1f5909e83ef13442458f90815314e429d86211cb9024e1db843907aa000c054809301ca052c57e81f7213d0a7616c8983133a0d5448b41f787da11ec59c41458a7214f41d940e58b6e14e42d4853d084a3bc41d740939666039405d84390b6e14e42d4853d084a) (ReplayFast.packedGroup 6 0x44a43ff876b0682049c0ad42178132085c4554249813222aa10bc36d102d0856014806300ce0da41589102828b40b4113886682330d54316409989de39d2045c02910410226082830a8097200c3df875a805300a404480991146195c032806300ce01a408c804b01160a643f88dbb1d3605142ba8fa3119d0516044809911460464337808b0fee1ebc3fc8e9f0052195c0a287b7224d046604c81450112228c08c821510963da43f88dbb10aa084c1234215823200a40a28099114608b410b88331b8a1fe42798e9f10a637ac454885d0afa14ec303885f175213a442c41198112228c10f829f0132228c044866f005214c434d8145107237141ab8319056e45e2014c029107209243fb87af042a022404c88a30cae19bc08c828f0d29046604c814506ae0854033806500520cc412487f70112228c32b866f0d3600dc427875306320adc23a82dd08fa2e2a014c2490fee1ebc3fc87bf042a02640a285d10112228c32b866f006a00dc168866b042e0bbc7db85570baa177c2ba86930d2200a4439886b0bda183c21e886c80530464014821f1012217c25e85ed052e1842177c85b029221c2124c099028a174445186570d560d3c0668099028a371441c421581120194031806700d2012c04587f11b76398404587f11b760854124914911350926451808900ce019403180690096022c3f88dbb1d362332045c099028a174445186570d560d3c850808b04910856033806500c601a4025808911461fac44f4145902e3acc44f8223011202644518657006600d401b85ed0b8a051412b902d05260d3c1b987f90f7e18442ba857d0aaa225a0a2c0990bce13cc43d40999156051404c8816828b22ac13c887b0646222c2f1808904f20514451866f05de19942e78531006600dc10a821b0572109c1fb869b10fe117c2fc8fe2842b09e40a288a305de0854033806505a20cd40d982a6842b085443342ef85de22fc88a88428647178c01980371b850bbe1778303819a20e2177c87b05de44541b2883485df20e404483031e863d5418b82ee8607087c15e884e85df1964044866f00ca018c0338069009631dc34a87e11b763a6c43f42a780ca00d403484cd18ee317c68382d51a010a7e10b8866851f0c64427427989da39d2124cdc50d560d5441a424591523f442504217857e3d0a10ac3651155084e2808e9a842314c474440cd8116431a044c8b10112033445188670fda052442740cd819a228a0a0c3bb1c19033606686d5111e22aa066c89f048e022400a806700d213bc06685950b2e150405281410a1e138447a40cd811213bc0328069099a12ec01b80cd0afa320423f8d8a819b018c0198035006e01a40a08fa3019a17042e385551176115c21440cd819a05160528896819b019c034890b121219c43d980cd088623020a0c141029221c405288748283216c052886081d319c42bd8e3a811302241b288ab11620e0c1168135069a191c7bb80e8811322c41c1822d0692391c78e8141011203a673a84e5111502260748089115503a6455860900c6019c36a82b302f60a32048c079016a024474c40e58a621bac3a18244819b00d401b85df0289012e02584f5099a1a3408284ab230219447a3404b809601dc27a8389019a03a427a838901ca22da0e9c8a906a21602072c4f501ca443446d40cd809601dc0e980cc83f3088c15941d3814a074c27988ec83a713d41c480e981d2142443f40e583a6141407241d383f223ba0a2c5950aa9033606684f50712012c03b814503a60a9a0fcc507118d033627a8389009601dc06681450d36074c46388e111ca0fe41d285cd03f23acc40d8211223e1eac37b88e88423085c10d914110dd07e647288e1118e102401b84530b22239c21e8d8683a713d41c4804b00ee03340a28509119a0e94467803703a6121426488d30b2615e46c541d38f5a234a0a2c8ef01d3235c27e88fe81cb140c46b40cd802a4302054c68d0cd60af47d840a58cd22e1a04cc36d0111022e33582bd231d022611185e52059012e27a83890096236402484f50712012c02383871c2e23c427e890080df011c02286510c8a0c5202bc047008616f42d98290809713d40258387201a015c4648505026e232a02bc5010a12237a025c049008e011427a868d096219441c38314801f02c400f801d0112022c6fc913907910016002804b0006003c0a5847f15fd003e007804b051e2bfa007c64d0c9e03bc0058005006602cc2db90d909ba003c05c805707e20a7c05481d300060e8429d8aa514da38d47158049051e26da007c003001e11fc56c400b8006002c23f8b1080af19342db84dd00060e842d4841f14d9003e019853f0a7a01ba002c0cd017e003c0028b7d001711e4001400583f2003c0748005019a02d402580b300060e8429c853b0152026400582f116f6051458d8adf16962d3c59f88c5168e0bf42448b43153639340bc903b02a5002e00780cd016a000c00580a506462bc2005c09903f202a400780e9000a033405a804b00a6015c02a80b3000603940a28b4b167e23145a3839309120f048408781001641320a2c121028a43c481a8af6828b084432185b10b72188c3aa82b11e261e6c8ac86d881cb07e4054800f01d2001406680b50096190c327853b16362b6c52d816d062a05bc10a89be813307e4054800f01d2001406680b50096))))) (q (q (q (ReplayFast.packedGroup 6 0x421c38482088ccb146c2928dac8403080433281ff03e23462332c2011a1e07d4698420183e608040fe8d1286270c4c050466384024512102c20503c5197e52b8443088229a232bcdb321823bec01290cc84930f5421582488c93110c49245f3886617ca321c6430826103c60446439b1210546054635986210b46a2462d9b3610bc2158c3a8c53304c2168c78847b11fc6504015802a2fdc11e46218b1a0fa470390148c371a0c3e342178cd614ec3458fdc8243048406c82168233086c08c42e18cd60b82308c4e3211d121e02184868be702d412445e9885a421c38483be8bc303541f58fbe8bab037c70845cd89f2369a2e5c3bb0faa1e4c70641e7835a079a2e3cc1f1982099466245c1995a0bdc6b34347808a011c1854023804643ac1d683468b7325c421e896e8b23336c5f890711849162e61f83011815161e2d785a71b7d02461348090868f06a42ac425595020952011c023004a0b3a12ac255150e2aa20a1c2cd02860d1a2c0c3190cea1a52108c2b90421141627f8505154d0b8e17181be8aef0894851456b817a01b22b4c5d70c021b543124565805602fc379419985ee0664743834a8abf19bc27d86bc8aaf10f44aa45559b6a253c1ba89508a93039c097452f94020a544a9452b86ee3d4a290c3e52151147e24b85168a1f13ec4028f491c822852281c5f30d89020e04180a083b307642c58f6689bf19647f9869689ab0a5487643ab81b615ac1d5845684b7027c12d8f0487f7106c04d83fa873f0ffc1cf44bd85f201b220bc20d06550fe6015803107f2171c21e8416895b27441a989848957039c09644a785f244ba14ed03105b21cdc38880f08023004414e4487802239f2242c011214d11f600890ce84530044114447980223faa23bc0111b9911d600887ee88d7004423543fb80220fea233c0112001117e0088db088a7004489a4449802244c2223c01121a510460088dc685870044161440d802239b20dec0110379102e00890aa87e7004478c43ef802213521f0c0111da50f760088db6877b00446dc43b38022395a1d7c0111c550e9e0088a8a874700446f840278022009a03bc01100ed05161d1841502890e8e5fd840f17f108f6600823d1a110e0e351919686e71b0c1b943698fda224a1a5c10d01e90d06204878284df01041374007817a001a193c6590abd074e10d81d285b70d4416d43238a7e3fda078c10901e1076e30481da861b038481c420987a60c9a034c20900d1039636a80e4861302dc82142e98cd60ba2181c5dd0f1d0bfe33887b285df177c53b42eb8b6635fa16ec65d0c690b1e33287b0858b19647ea40f181be03c2137c0c504dd092608480df0916002481041db858e0e2c11581db04920a42156c68922750a9e27084ef11ed0a7e02e8049008a018431d863f17950a6631d863f09590a5e651842d194d09662928ce284a719ac175424987121a1c0c08314847f162c705421780223bb210ac48b20ed0026383877f014e00241de41c387763de2066c30b1e760c3a052c11f092a132a045c7af0eba19d418c84a105fe15d46fd406986121592033c10f01ed01962f2806384a609640d381c2806f0bdc81b4035803e100c2338907084d004600884ef112100ce6178d3904d6344a014cc471b0609ac6954011802222aa009c45d0421004600880cd1072004c0088065006a019c16880330052342416b83351aad00a6168801300ca019c014403385a2004c008806500ce31cc014c335053e0a6200acd3717fa090467f40138022022c052802900c600cc01a80670daa0334158825300ce01a42cb80291042225c41c88171146227c2be821480230dac01b801300ce00a400a81e5042e022c008823f0d62169c8b5423f8116019c03283350c82459a008c08b0d0e019c0328335002208fc358864106223f34186423f81161a1c2d3838b0d9900de034808b0daa00540318033006e115c214823e802b085c04580a5002a01a412486d51df20f1c045860522d509b62e184768493022c10b838b1cd5085e04580a50052004c00a806700d2078c10b86050d063bdc88385970c3614541e3421786ca019c1a7808b014a01a42c982170bae1b543008627052600a4410889b10ce213c10e826c842f0d3c052836d042d08fe05288a3112e226c448893910f5085e45188971f1200a441088971072205c2f4889e842b00a4031803500ce08dc14a81b3055a33f2045c08b116103962eb86010c4d022e451866f042e200c3df802900c6019c07282b10492029404585fb006a227c44b85c30afa184414a8817042a440c716883910ce0d3c147421781ca022c71f9129109e227c1bb8867058a22143e28890828b104c69e40e5813222ac072814500ca00cc01a8067042e0d3c11d823f019a2f8441c833505aa2fd210bc0a5112e0514045806500ce228c337821710720cd40d9828f10ce0d9415340e5828a03941a78249014a033414b82370052019401a80671d4e225c19a81b319ea0b5462e429f806a0b4c16a8c60853300d468282d918e10a5e072834f0605039604c80e511550a3e15c837a81cb0a3c0458145043217ec34d85d7014a08dc0148033006a00dc7538839112e173c0d980e517e633e41fb840d1d710a3e124821786d603320a2c099042e22ac2eb828f028a205a147c08b043a0ddc10b80cd006620e445182b90cde) (q (ReplayFast.packedGroup 6 0xc1202cce750c161b7482d84090b6210941f68397099a43bc02c854d031e01cc04a81450f621d320c7c18f012b14a428d80950ecd063e0a28beb183e1fbc7c741458d8a1d8473a4059a11a38bc6ed8e0703da063c0a28058831f16340f686ff0c921b143b285f3005a0f7a0a2c83b0c1a1d9a008c0110932127c0c740118c16004401fc6ad0db9004674b868f0c1604c40a781350d321b6c351851522b245547da8fa1031e1b4c00880ff092a1fc42d38fad0706133485c91050aa206b417083d103da1bec0a2803f0c9201642e38e508d1f182c83542218d1e088204acbed1842315c64680950fbd208e38a8729203d025638b871b0df21c1c04a8295060108861108a188a9336444118d3e887f01f42a443df8a520f7c21f8ffa8d8b1b142708e48812330945f8809119a920ce4198732903713844954079903601e2399cc251f1e2fc21efc3df0e6521166d38daf1aa520866228f8f181d0ed677983ed10420ed23a9c429087a17ca2a3cfd70a8d171e3a985c68c1b18346118ff517dd210e2d985bd1d9e1cea41dccef1992183467147838bce10a47dc8f9d04ad18b6268812e818f18b48048d9a817702ec0638c308bbf04c409985df082208941ff8fe4844b04d41b7813102661e0c11280268be7352c2f983d71a811d366668c8b1982129c62a47098e121d322c8cce70b2233c241cc1110216313241acc7d08fe362235ac3f108510b5e35a893485a70b4c16b483397e2104c6734831816e02f45ef45b5924a13b449642e18b6a169c12b82e120bd118673587ed08c1208e3068d88904310a42f18ef3084a0ffc1d847ab8212044c64c42d38f56318c1698c5c8e13030c384475b8eb6055a40dc10b022e326204ec09d033e05623adc155013e0dba112c5e7044a095a324c75b0c91205e06c80d11f591f9e6738cb9195230fc3ae810b01ce01f43f3819490271c8c0974811925a0d5c4c6480d8a523fea265c06100ba132a404cc6b190e183463e47f998d61fde23f8d3e8fcf394c0974079981601e461f47758fce1dd221ec43d13ea11044fd47ad99e6332a327c4ef09c228d2201c98112ea05244ca408d880602320f3cddb03ce094a326c5a90b6e107a077c64f0c9a03ba3d5c2d705b20b5467a47a58f4a2eb44fd47a589da13cc52047a39f6a181434187a3075a15cc0128a748ec71eac23f8cd91986183466b46fb806200ac37d43df87aa0f7c6a145b1a0ce10a2170c5a70b6a16c417082568be735246338c2d17f635042f98c928e7b169c8d540858cba1f5404246ff8ec61bfa1e6c3e70799197e6578ce51846143467745b99266247c0a489228aaf1cf449942d799ee34b416b8c6488c3182476f42f59102110444a426d8dee0bd413641458c160aac32f87ad0b7217c4230855715f20512136c97f12fa25dc4b9897904da252a37bc2010fed0e261c4838b0ded197e32f8a3e8f3f0a5448f89310f3e248a183c11f203a0c1c196475382221e92019c2870ea616e42ab80328f4b045c3d245c78222045c6364307820a132a02cc03f0f5633942e38ccd19ba307c3f78649198200b408983d70aba01620d6c307035a07aa3fbcd631a160b5c63d47f1820a14f23d8c7b118a91fbe6718c1f086633723f3cc671a5e0b5c67d47b1999a0b5c65f446188c228e2221ca050886290201fc041007e00ec6144145828a268a107cea107ea083a3c1c13502620dbc0dc80268dff1e0c624810d18a5080637f9023149107b60f681e904011bee3d88bf8860b0c1436286fb0dfe1f66294851d1b491f060679066860b10a40a2876113f50b3e8838de1035a0c1416747bb8d8a39243dd829509c624923ddc4e312a50bd617a8d59193a0be468f42f58f76325c17a8c908f770bdc17e8d168f6f0bdc03647b387e23eca3c7c5af13e51bde34380cc875f01f437b40ef81de0eba29ec53d1d6d1bfe2be901a8193032403f86fe8b1b00f43c7420f8b2a1634107915e8eb7030c3ad47ab8f563152324c6490eb51d8e08887628c93031c324407980f237fc59d872b052a27c23d8cc070c1a30123d6c98d088626123d5cc510c1a31623d2cc630c1a31ba3c9c13d004d1e3e01f803b18291e2e06290828eab16bc11582231e691d4e30587530eaa28fa3aec0c50eb91e0e0898111021232223bac77518cd1e0682e80a08ef3011c03b47759a5e324c2538d108ed330c47c78bfc8e9b1d3460e80b517d103063b48775018202ec5ec477597d602d460f4769817a031405b8bdc8ecf30745f48cc51fea33223b2cc6717c631446088c69082641ba3b1c1170216312a3b0c5290a3a35223aec0b7187d1d6e7b98f6f18591d562bd8aae8ea7197c2be84608ccb149c6a3437d8cca0df467346eb87d61baa3a6c0bd016e2f6a3a1c5291a9915562aa86e68dd70354375452f8a5e249239ec29512c51cee4118295103110f6221843d141916e630589690b7225aa324c0b9183d155e324860b052a155c29747398b2a3fe403b46498c9224b239ac5291b511c7e29485271b411c2605c80bf17b103e606f80f88dff456405846f581861bd237dc92f052a257237bcb01014d1bd605c8c248de3036483346eba0ba4242366c53f0b52193c79a82528127010404946c5925a0a544ad46c38172410a355c0c300d91a661b586dc8d2f047c26546938d461a8436b468f89f2140451b466d885a) (ReplayFast.packedGroup 6 0x179431d865513320e2452f84b508ba0ae450c8673064e1f4c3a284fd14aa1e642ba85ff0ada0edc77a40138ba6004a041c4b509762892009c0130cd63952009c2c10026020c1d7839906a20bea1d7c44f05c50bee2768924810716d404183510731020e2eb86b70d420b8c041813702b1004e260841d05f6004c27689f680270b0433c869b0026389c1d2c4ed13e9004e40084ed130a0ae400989fc87131b6c35b4259871209621cdc44d089601da170c2e1026e055a1cbd043072b400c21f40838c2a020a171c2e30a4e14a46b743838a0213fc5044305953e33b42928ce684b30e0c12c8ce886030c0418243898a32147428d8ce08707149c2948d9e86e702dc1d740838c3203540414343826a056218ec98b06ae24aa182ccf10a4e36b2171ccd10a4a333a170ce7505c60b82180c5190a3a33b2170ca2714c2141436b8a5d09720b82171ce7509ca0b8c51b42eb9ae6149c66942e38dae13945198a1b097213fc170c5171b590b3e52089d906a62632131c61504c50b0627689d0854f3d1452b427f84fe26aa14dc51522d6041430283888513295c4d883191325087e37389d71352087c519427b89c213b4539427780060e8404f81d484e33f6c6e08f4884db138451942638c3216fa12bc0d50625094e1f890a8847b0fb435a422580060f6c1e98bc0841f269418c898684031dc485241bb86ee25520c8cfdb125505d634d86771dde39820a2ca71074a2aaa008cdc10a55001e305800700220db40a240c1818210920a2c58f20b639942664011802245d45364011800e182c008904502ea09f413b9157028a1e6c0bd822502a905160c881450c161b6410741af823e13320bacf4d1f4a1332008c1910a8a00440a2c12302a2460c21440c187fe445a008c1910812120c11e8e970022053c0dd80c104a6126c100825f02ea06bc41c81452105094e0f680c7141908f611e820f02fa055211ec0070c16089604f8e710b1e1fd2107c19103da39d2100c3ed000e182c7a684cc83db07b4673851d1b4d07b628d852919e106ee0a78428835f339c66f8832835b1a1436741918c163d04003418f84e209ec2df417598fa162c1318ca882e70f542f441458e521cac38a86f902e6423c0a28c1882e72f943ef8be680131f7c004871a828b1ca439587150df23e5c07b413381ce3842098c5ed06e500d604d803482070a4c42140ff8d3a452a07cc5c909a9032608480f88163083417140978ab6401a04ac5f11e4d01e632c862e803b16f42064007803a001c09290b9099a3ba403a83f107da0b4483e880905e20414897823c803b001c30586dd06d63ba2003c00723260074039c64f233101665218a0d0a0e28aa00ec01d02a20164779801d0c1601cc3d98b4d0c16444c3d68079108a024628e8e7480f31eb424b86e51cea080439a407380b23bcc003860b222641ac3d6880908fe15241f684cd023e39d429484e10fcd016630586dd00e600747c5868501923e2c03986bb000e00740a880590d5a182c8b480ff093a42e4266863907da083c100865f0fb239d2039c60b0121016630587b3003900fe28a8e4a80671a148ae401d8066001c8c9801d14da10a40aa83ed04b90076019801d076a10a421e88348067001c30586f102a9007603981232172182c01f80070de200cc0b7816d02ce032c7c5868522b23ed436980b10b4e3eb400f801d220a154436e90b91e1e0dac1b684cd038a01d406681e5087a09b2019c0730c161bc43498123007e001c8c98079012a01140b58105093e125408183e10ca61b6c8ac8fb50da606b47d68a6d1f6a42e4787836b06da0164019905f0dee100a04ac0790c16001c0c880918a2a1b6a03cc60b00f21b72043c2a711fa13a44794079800e01cc09190b90c161bc40b8816923263e2c3429159099a0f9c1f6836d08521eec3a94073800e055202ccea11c3e0fb47908efc8023061c24d818c800f053c09b80070022182c3e080731de60ed4305805880e7182c0038a6d0f823ee47d6842902f2021c0b9817b0086416c058828900e60d9c3c185e704ae177c7024073826a0dbc03c82530c8e01ca03ccdf71f3a177a039c6511f26102a003c14f0022001c28a8e4b213a182c82d906b05d629b477983b500b3444c02c4007826e053c0034059901211fc2a4400780b20534008860b20d60ed40038177093a0252003c7090c1641ac00883b508523bcc241864300e6001c2c8843d00f101ce27a89fd14060c745034059829a182c835801100b205dc07f849d099a0fb404a40598dfe0044305906b20b629b4098813308120bac2148fb907da133402e8059012e031c70383950786108422382250bbe06ec1cd82c1035d0166384849702fa01cc14686c5046e01640484097812e102453640978e66208428e9198812b164432180c71042147450640739a9a18d43b44059832a016439586f9012e2f7c1348c02800f354c64a8bfd18d6332c2ea8e87000d01660ca829b0e5207f43808bff060230ca011cd3b192a0bdc69940118022021c0bd8f8b0d0a456482d80b08023053409b860b00221a1436d40118c1600fc008860b0dba1abc36d86c722aa0e34347869302ea0d0c0be84830262053c34c836d00b201cc1fa90b90efa01c42cb859500461e8c1c185591376405c798407380e60f9c249853d059e0f22039c4b10c7211a488287631d42))) (q (ReplayFast.packedGroup 6 0x351431a842b02de354a090cd4d0bc234fa056c16902ce30c4635811b008a34ec110815f02d632c46a980e100fa067c1138d37067204b439287270e1e1c1c1868d33015a10bc2198d4d1a8a04841f28de507461e9c815828706921552056c07d1ee202b4029826b225a34541689072844f32c403e80e1033e05445fe8ff509a2353409787270dfa11ec8478d5108121ef2110c16b020a354c83182e3143a1d5c5214199833228da105cd51031f11ec63541538e521c541ad413d8a3a354a09cc297182d035e06b83610a75035e06b82cd02723b8a06bc361003a39142f386a701ae1f0c0c7815281af027c1b082271f0a007470e87cf1c8a082c2f386a7027a035c013916f031e0ea476e84230c82096206bc139027a035c01386170441054e1b0801d013e089c7c28e1d0f9e391410585e71c7a0b3406b86171e09035e00e82b101ae403c0a983a90f250866277898c812b086414a80948a7704d47e24539911a139c43e442180fa037c394872b0e021c54390870d20861f7c09680f10d021082255c339095514a607382fd01e9149e6538d6105f23492242cc2b05f230621a2c38506890bde17b859a88fb0d44147447796620b441658b16886f02dc0628436885327dc213c40f1cea280c25b84ff0852109c50044298bae10644c284ff0cb611748c489d1057205d44ff84af1002389c4fa44278d76182c70c86db1de627f2207ca03134621f40a489d108ea27e41d7c4e11ce90e9e7a48dd310010e863378f4906273d8471d430b8bfe162471742ed8bf61512152c30b050e155213dce6b03063c1a13bd12f1909098e21489d684c30ddc4ac40038006155a12bc00304c5063e001818e844b000c12b420580063f22100c003062502a600180a883fb000c23b41eb8006158a027c003009d077600185be83ab000c329419992b20de44d4401f803e009420283a6828b08140f541198bf60802077c3af0fe502d60858198811f023c05a40d38c0e0772005c1fd0b3100162e881188007000c030805d099a002a001c00500060e842db85a901a603bc86c8427028a103a077c0050016048c763847d00060e843268a6c81a7001400581232171001600183a10a7214ec29f80ef00be011c02480d3000a23145a788fb120a39340e08f13121a13c413b88bc800b03bc29c853b0ab2001201cc5431209001607780d300920894022800500ba016c023803900c2000c01883a10b6e2cb4176810b208e09847fd84cd0a4d03be13d8003074238d413b800b0c9a0fc40ea85a90c7a0a9479184cd0aea049408f86cd01de12140a786b91f021632152c0031e460a94207c47f162909ee0a2800b20b63c8c1528b4f04f61ef45e3427b8a5239d20a2ce7509da000c29c853b09c209ec23e814484f711f413d42ed8086012400183a10c9a034c5e38af5081e0bb445a4145828a15e4537458d800611fc584458b9eba0572293c527179d160639d88a08aff21a441e8353115d02c612880b088b3018402d845880270abc00945599132229c2bc889c8aaf19ac32382bd1f91154633f91948a93450c3584007800e0aba2a3c68d062115163378fe10d2913560fa809289371354373420f889e126c27c820e8a7b29744cb831913691416282849a8a5735346a28c311a7e19b465841eb83d6078a11fc5af1d6107ae11f81ea85cf159c17345058dce1404107449b947e126c4c644d58cde19ec4d944d38aae295a260c0cf1bc91276346849c8963274c50a8149134908861d48fc680b3088402c449d820a3d9470d4207840e382224dc319135510f64f0831913410ed61da843d1479083e1078a1480c7179c0314455815e02321edc51707b50d1e02f805d066a0d1a0a0c67d028108061bb820108a912667308e271421125e32e8580892b392451844938b86151a18ac315061e40741d14469804a0f2a227c98b13520c64519444d93d628920bac53302e9077611581dc88973a2c5448ab488431174210442986ea26a2212c57f14b9108634f82b90cce375a206c6ef15210ffe045876c810b0ae4042408b856e022a1f0c3e109a50fbe2be88a887c31a7c2d143df845a1b221e1c3c3083d0a8e30182a30c5500461bb80110fc90f6e12a8d7487932764521837712b50f0e2d685b30c4902d641880b518490ed621e8a13087628021d7c3ef09b90eae25d8aa0841b08340df438989da12d425d8a6a87070fac784434b80f601f45ef408d845e0232193c4ef09da230a17dc2bd05d10bde1c486d885d70384849912c85c70e0c51484fd14310b8617b834a85830b0c17442a188fe320a032c4c1083a0192145c10b032908463328211198909661d5844e84231494663404b80963db20ffc71f19ca149467541dd83ba0a2a0d3c9cf156d004e0d381ff002618f42d486b9233107fe009863d0b521ae432781a788fa004e73a8e5905c2004c0d341c78d3e08420d3c1a7038b13844eb41a78982069c2f186b90d6e0e2432a866b0e9e07142708a1a838b182c27f84b5038a097c28b8ce904b2188c30e8d4f1b56030c0ff82a10ea21cc480f8c7e838b13fc27086790d3e28b44c589590a620ae422e8eef0a55069e27684e113f1004e0098a2913ca069c33590b70651069e160893709822934350899906a206cc25a84ed1a0e281c0e381c505d60b8c20081a704c63eaa160c69f098229342988f59083a) (q (ReplayFast.packedGroup 6 0x11fc609403d808e30ac0228c1900ba017c609803d1062030c3ae800900aa309c14e823700a1015602e805f049a01463758076807b0b440228c19182603c4388870d005a042c0c9834f009230ec0238c2b0032013426a8c47007a309c02886ed03e2002402a807788fe30e202ac54d0b1501460248c3b00360f4c7cf8c38807b0b440228c19182603c43888737005a042c0248c3b008e30ac02e805f009a07bc0d18e15036e09bc3798bdf0a8230fc1e990ad187100ee1ea880c8063011c0228c19090a00ec01e8031182500f600c805f05a2014461381bf007a094461a82d5182500f602f82d10032014461381bf0076011c0228485185607cc60c810d009230ec0268bdf0056304c06482d50e3630d41258009017e159404983d3188e419461c403b808a30640248c3b0912310c24184ca80633d5c064402385b203c2007c48910ad0026105800f0012332c3a1800f0012332c0188c95004630c414b8487024a31ac699803b1a7600dc38a8729204a2ff42f087f68077008c61880091996061409e400f806232540118c31052e2e0c01d8d4d090e04946358d33007a00dc81b8d3b05f23454141800f0fbe06146a2848b1aa5003e067852109821764007403d8012332c38a8729007a02f412c403d806232540048325199500ee0048ccb0062325408580c518d600ec74787de807700c464a8c6b01be002466580c5004630c401e81791a7602d469981250076354c085848b1a8a065c1f38152807b00ec6a98031192a31ac016800919960314085803d19620c94825821520ee1cb41788d4509060f9c7758d330cc612f46aa8de71a2900ee0188c9518d6002466580c5004630c414b817b030a32c469d819b0f6e412c1688d3305e23b32018cc6b00aa008c6188009199606046a98297023e121c6a685231ce90096168871503a20caa011c02519620024665802302fa00c2011c009199600946588023192a05dc018c0911aa5008e0048ccb021602dc0ca87290e2a03cc105829718d6037c79e903705a20bc47668022804b31ac0048ccb02220dcc0048ccb18d602dc80f8c6b0012049c0128c9501c201f405187290e4204bc267803106e2063401d86351a9a131402ac47b1aa100ee25185171df609ec1e68e82806301f463580e10e521c840978025192a34ec0c18348804b31ac0708009199604440168127006201f405b803b01462e04079818706e201dc394872b0e5e1c0438a87210e1a029c0998025025a17f434084210576015410e830d0ebd01de6358009199602dc80f40558906072c0e686f30dc60f441dc8391078e3512018c00919960c243808729016e407c635402582163dd2004c0ad192a032c6a981711a76009468a82fd00121c1438c903718d500260568c950196354c0b78165196205c469d8009004a34540188d51024630c41358483208602ec8308d4c80630bf4618826b0906043c24485291a8a1c7438d87410e0e410c02a80bb03ae35342ad8ffc804b002424180ad192a032c6a981651962039c0b8816f186200f414b8047024200c401281a101a606ac0d28e77051a33fc1e7802f1a8a12246a881230de2078c03b8d4d102e0ed2018c047052e08a4090825f001202b464a80cb1aa6059465880e702de30c40b8803d052e0f440b18d51021e12246a283e507d20f8c6a68d551a7e02ec01890430e0a1c6485890b501ea34cc0fd82f1040e33fc3aa828c82c7032c6a9817102de0a5c09084610012120c0b28cb1186201f40568c9501ce0fc41f38d4d1a8a421c28b8703099e204a090c0470196354c0b78c3102ca32c414b81631aa2063c0f2855b02420fc41f683e702e5063e0b18d51008e002424180ad192a032c6a981651962039c0b78c3102e200f414b8025034208c40d28cff005e063c0ef8f0b1a8a08a40f1c07d07e20fb46a68d3f210e0e4c754418f8196354c0b88d3b052e063c0f441739a8a353469f839302e5058e0658d5302ca32c40568c9501ce05c469d8297021e058c38d82e101ea34cc17881e31e3e08c40c7ce6b0aa9058e0048483015a32542448d4502c6355408780cb1aa6059465880e702e234ec0b78c31052e063c1f28d4d01763d3c67f81a50412080a0c7c0e702e205940c781e304130bc41b480f50e2e1c8c28b84cf087d063e0128231079639ac0ef855482c70fa4173856708d1048614b82288013082c0658d5302ca05c469d816f18620a5c09182090012036403b87791a2a0a1c135882b104e144427088288013032c6a9816502de082414b8009009208a2004c0cb1aa605bc6a680bb015a32546188d4504420f540048c6a819702b464a8297031e354409181631962048461880430196121c23c80771a9a35141f6848b1a7e0f643bb87a1044d04860c78d51015a325414b81210916351402483e7045104860518163031e3544090820987e20fb41f3852a82430a5c1148163015a325465880491a8a10cc090871b0fbe31aa090c7070efe41b4843820902422ff20b1cc6b02c230c40b18d4d085e02ec0c78d51024602b464a82970212037c1248d4500920f9c23c905117fa41b4382871901ee120c6ea416382c634ec0b08c31031e354409184f5015a325414b80d907e211e43bc80771a8a3454143848b04d60bf44138e17103d0d262688d52852f3c8c10541f780f607da12ccbfd0bc21fe2113c50b0443) (ReplayFast.packedGroup 6 0x11c00c801b0086017c03082b30382002439d828711020bd41b883b10a02362468685430095005644c889500b6005c00c805f01460acc40c81c100ae20f41b5911501420052051c36d1c4a13b443e4057903206cc17a8d0c80532204007802d005201240218023014e22840218049018e02c40518895088201246cb80430046016c02f8515071a0abc15880091532368a014cff90092010c02f806100ae229c2ca8029105e20b42bd80231b3a36a421688248053017c7fc8061114e165402188a10052008c13580a280533fe4014857b11a100a61b88047008600a202bc3710d46016c023804300be0a1c02b85870c1207e40ee402d910201bc01688ae8163010c0118049008a3bfc65240a79af210b46bb40a38086008c02480471a4610b46934039871a0aa2016c00f0bae1acc779806100360ec40218023009200b4216862908fe3612016c02d003601841d88ec91b1200e4686402d8086008c02e804900be018404785ff055a0cc4264802d014e368a01cc0491b2e010c011804700be01842c98da9014600e2053c049008e01146cb8ca91a4e122413340a3885a1574693402d9aca10b46af400f805a1aa400786d680df13bc44a400f801e144c016889509ca2232016c8a7115e003c05185d700de00b420c8346805b00b436a805d00c202ec73a85d7008e006400d8043008a017c19980b10aaa0a9473c8057014e187c28b813709ba106431f81bf211a1e3c276840e81631b542eb84f5083202c2053c0470086180c148402d8d42017403084cd053e00b436a80bb1cea13d428880bd06d602b405384e104c502f614f86d51ca902ee1b280bb053e395205dcf110a2d01be00780a30daa13d41b8806f1bfa4624058ce75015b12ec053866f0d8220043d78851092e20f2053ce4f10c501be051800f00de05c418d406f86e21b542eb86a109ea017402d80470032006c022805f00c20dac356836d037e0cd40b8817d02aa1e0403785170802372c20f86510c8a42341888575016239d2037c17100be017419a8061099a13d402380170036011428880a70906017c02e833506e20184266838f1cea180c15680bd015a3d2403740ad90021ebc05685750aa602ea05ec4e1108102ee030805f0b2622542ac81fe8147003c05186db0a2614e205ac7eb0cde0c4a058c3a100df21e40a48862805b005c00d806f0059028e36d91150bc622847fc8fff01463b2402f805d066a016c00d806101820ec404f841f0566040c73a8047008a08440a882d30eea110441f40ad8092011c00b801b008a128444488510532029e2a386510059028e20c801900be19a47ec90e0812f212441b81191039003e44080a3012e012402280a7015a003c27e8fff095223748b98326801f010c02480450272028c0538097015a0174023805f1ffe3aec2548c41066614946c98527001d02b647988fd22e613cc45c40a7814e13e444a40a78092010c0538fff1881029e04b80a3014e012402284b309522222053c8951ff2012402184e5121a0eec7ff8d930a4a3102051c6d7012f028c021804900ba016c023805f00c2225444088b31ff21b5439c889d114e22842bd8441012e36542198c3c8147220473a8049008a017403084cd0952010c2808c4118ee12d4475408f8092011c2ff90bc811b17bc3fd40778556259c0044063870a04d478740558cd6102c0ea405189a601361558008807b0b3c01e88af1f020d3c09b804d09da2812026c4010bce027c78b803b009a0ef201ec03d095a13c4167403d807a0d4c2bf8f81069e10042f3809f1e2e01444ef804d026e0ef2028cf810afe0d3c305803a809b185c39e403d8432265a01dcf1721920fac04f8fab0a9e0bbc03140319492263c18c89ac805b1a340da81fc804b026c0464023804630d40188c33008a306402e805f005a2f7c01d814d18263094047810901be37fc79e80250e5100ee0228c191836039c016834b17be012461d8047185600ec609810903ee31140b88895186e14a438b84e1102500ee60d802d17be00c461980451832017402f8c25011e042c2b5819505e21cac195870d05a203c4609402d804630d40188c33009230ec0238c2b008a306402e801900be01340a780b102a2304c60d8c27184a00b408481ef007a11fc61c86eb187e1d7401d403d86ce093c195800905e21aaa011c03d00ee008c1aa80551031008e0118c25007a304c0228c1900a20b4407887130ee6052c02e805b00be0d6411b847f18721bac4348ee107be08b411f85810011024e76d800880ef014425288ae80a3304c0238c2b008a306400c805f00a20a7461381bf0b3622bc01e8c13008e30ac0228c1900a20a74613805f003206fc02ac09f09e621f2028cc13006230cc00c8237041a309c16c883c807b2f7c0188c33009230ec0238c2b008a306402e8019182600f4613807700a24194623855d082e15c444e4051803601841d88c13008a306416880f10e221ea40238c2b007a309c0188c3305be04240118c25069e012461d805f009a1504794854d188e07d42ae83d70aca1614004860b1e0500f6120829c80470d3c0c9815d007a008c613805f003206fc04f8c1300ee006c03083ac8047011460c810b009230ec0238c2b00ba017c01781ef00a230e402a8c13053a008c11b87110dd609bc61f4055808e30ac0228c1917be090414e8c1280a3)))) (q (q (ReplayFast.packedGroup 6 0x19bc4b140978166025c6d9822b045e0b2422340d181a2037e270821e81a3034406f89e10dce26cc1ba803b22ea01d42dc84b1089a167c20140d181a204dc37380df007645d403a85b905c6100c2768271081e01242aa40d181a2037e277842481a3278463b865b13421b9c34d849b22ea01d4258844d055e100c196821308ba10f415b911a819f138448940c58bb20fb41fa83c2818711ec53340938556024a060c36f1f02002a05bc57320f615ba059c387019d024615e80c08007192c00140858d3e0212040c97b06ae248201bc5c11b01002e0598c7300160fb405b400b84ba02046b88037193631cc0848cd3018a024465a878b0e521c543ef8483001502466698c73010235c406280371936037c08480910906208c07b409199a602046b880c5006e326c775806d006e326c6698c731ae203146ab87b71ad20bc417c8d1d1ea20b440788ec0810302040ab81231d8d0206040814b18020abc2418037193631cc06f810920b2102407b87170df2423c0b08c3481030abc2418c7319a602440408c01083602da040c037193631cc06f8109010203da048c2af090600dc64d8c7301be042407b87150e52334c1f888a5204a3002005ceeb1aae00dc64d8c7301be3cf41458ec100161ca438a903705e20be41018d1c81031c543949024806f00dc6698081012235d205bc47f1ad500de01b80b39ae611ec639403782be02cc0408169035a380401b40b3823602040af80b3020e059c6398c35196a03840ad8eb5196a0f6c00f90691ada034403e8d75221a18b43de87271ae21c1c84340b381da057c65a811b010235d40b381690202050c61a8d6909b21344131850d20c235c2040c16b02ee055a01bc0591ae9002e6ab811717460b44760800b1ad200dc38a8729051637fc05980c5018602dc6008d711a6e30d4126808104fa09cc100400b84be045c0058d1d05f207cc39f872d051602dc0bc8c348017097c80b8275046e002a078c1a5202e080c701823704be002e005800881df10dc72840d78bde160c25f87590f9a1f2c3d7832f0c661a42067c60703c236cc04b8291078a02bc02540c1842e3e8c6d98097073a41ea05fc5eb1fd902c62378018814f15f40d9849281470fbc3c687cd01f101d6335863080cb1174299867d0b95017e31d909a8077179420c803b00ea017a01dc3af1cea017c13c803b0882019201dc36d00be182c505803b13e901961b6805f1fb23d6413c86550bde02c45168f2f13f2124c8b2805f0c16019203ac60b0145017e73a807520260db4270805f017e28da02fd01306da017c05f8a3280bf017c27a80c11e2a04dc05340c180be1404505405f80be282c1b681371b920e9202fc66f019e17ec35e8805098e404c1b6805f026e45d46e48083002602ec0c9843b0a59017e33780cf0bf61af43ff876b10021ebc401874904be03048c4836d0bca275c2768e3b04c208744fc8575222a027c2a590b7131628b431d8e9d0af2049c517815903b238cc0ce805e819f033c4ac84ed147627e2067c0c106da3c5420e81370c7618fc6e48f3909da254a065c13722ea37d2064c5fb06ee157c4f040c186c6404c1b684e1043e02fe09b91751b9202f627680bb8852281a058cf15026e144c053c63f09b101962a5809f0bca01947d28fa7018101d60518075014d02b62898e6680eb39bc03a82a6814f13b450040a386da179417b407586da179488a809f0a96019403a80a31f4e088c0ed8f8481470db485b854b013e179412d80c12082076c7d2407580ea3eac0604065813e0db472180651f563ee2050c6d50fd9025e0828f46811f13fc7098f611cc101561a88010801f003c02a403b801e00ea043c00f01ad007e007801e80df003c1604013801e004a030c00f01dd017e007839a80bb003c1fd405b801e11d202bc00f08d5012e00784668093003c22f4047801e114a022c00f0891010e00784108073003c161401d801e0072016c00f037900a60078d98804f003c1f94023801e0f7200dc00f076500660078026802f320c1658caa802b172404a400f80520054011801b10a2003c1b883751e1e21a2007c00f004600a400d8015112a00b4270888d002e13d435d80ad114d005e02d80612016114200ac00f00722274014802d112a006c33b8023008601140248d2103120dc427a85030ffe1dac00a801b005246240118d21070e010c022818909ea0dc435d805d008e017c2eb8335002e0a7c74086b91e2a0ad4434834f012e3f6c147880e802f1a8400d86bb001e016c00b801900c2114428b8dc908021b7c1b6823504ad01261a3817106e2064c00d800f0872016c024804500c211447be888d09f6143c26387990a5a12cc25488a71112070c440403980b601840478456805b003c25291150832186422c402980de22ba011c89509c204dc446401b9166006c00a80230daa021a011c00f00b601848b98450802b016c00a800e803722cc03788af001e016c03084570c0211447fc805f0b363bcc2a8859300722e4200ac06108ad003e01488b3001e00b4450801500363bcc457401b912a1984272888d001e00b401488a10b8a225445985ed0d36010c011805b0092011c02f804b05662064004873b050e220417a83710a022f246cb8e41026210c440182390b49005644a8015115e006c272888d00973c5c278887c803722642e1889500b6) (q (ReplayFast.packedGroup 6 0x17240038001046e0d4410d82b90d3e1974168855b0c0a1a0c017802b143a220c4438a09143617bc22084f907fa029c06b8a1f1c5e15d43ac87cb0f921dac1978787067e14d429b8435025604a400683c0805700040098015005e00ac123402f8d0618142e4835104360ae4289917b1eee3ed41b8833b0ede1db404a808b129d00ae01580010d06181400985c9046e19741688a0b014238bc2ba85f4805712e433980010d0618142ad8007055e004c2e4823706a20ae434f865d05a213dc232802b00f2168429a85370b3a0f84095812900823de424883b70c7215cc2ba90171c262d7c3f4802f0f7e1b843ac860f0ef611141df40418f2e1e443c487e10d2215d42b68e2f076e11cc5074015800200542898a3109c228f2015c465097219cc15c869f0cba1f4c3cc8f79076e18e42ba8084802b28f400080131426001c51184fd09720d4410d82b90d3e197400a8065149d005615c86051f6a45b41b889b107fe0cea003c001002608dc1a882d10d0a14548ab8fe7002a39d40158317000e0a245278961071604142d58089019a17dc24e805f039238dc2598561148d001e73a91750a2a3f9c8ab82ab18ee001c2708494800f0c5c28a80071a9e083c1c5849c800f0c5c28a8f23000e0a6c1078d348057000400985151fce00548ab802b12c225544af85c9006b110417f402b8002004c28a8fe7002a00ac01a917509c228c201ac65d066e004c1a880010a2a3f9c00a8149006a00cc2d3821b0572172416e82951d86028c52281b10cd2387c6de86211c2d00d611b89b1135e17243cf80a280570d4410d82b9066e0dc41c5833b0ede1efc0a48237136226942e4879f011900568ab868506a2086c15c8605216645ac1b8833b0ede1db4045894f002a26c2009c013007624b2009c2b90002197434f8149002600ec8ba881a802700ec63b891f124e24a427e806512621384302917b12550006000802b1cea071473a803b0002206c73a84e10572004c02080350076000432e82d1014217743348097145e012c12a80f51435012e168865d0002004c01d803500820e1c73a80a10bba19a404b8a2f00aa0d4410d82b90d421a3402c8e6102ea13b43ff845b13f21dac19181d51bb20cfc164804b024e017422a405586063a8450d8575011d0106015803b002619bc020892d13b211f44ad4041808200ac009866f000201b402a89d701922542036d129016501560208013042606ea020c02b00761ffc3b58041125a27641e48fda808300ac00980010082138413089d680831ffc3b5802b00760004270819113ad00d6015827f0002037a015c013000219741688365231239d47318c7709c225640cc844f05d9004e73480018cba0b4473a917500b60b8c00089e514520ae425c832900b6279434f8a1922ea28a437381370076178c6e584010c8a11b4237854900ca1b6c52a85ff016e0c2c0ef8035003100068ba8e7505c6016c09b803b0cba1a6c33780e5000227545048929057217e474d821b00aa200c4ab8df5144214cc0ba87b908b6372c4fb400181ca45d409b82d101de137426c8407080a012c009834f08ba0002009ce55002618ec0cf819d02e205ac18a4001826e03bc26e83f722ea372c05d8e7509720394178866f05c6016c01d865d020217e474d843b1006200440287850e8e1e243ca87af098e2a5c24786950a5a0c7c1908437008201b4017802b00020fe44328815067a1d2c12140ef9cea12e4072866f22ea0b8c02d81370076197431f845b0ca2191472a834f02023a6c07789bd100104064e982b9051e05d44aa8df5142103be337865d1d36200c40087ff0e921e54246848f077603cc188830f03920dc41c380ef124627744a883a70fa2277a077c2b90c6d03963378e750d3645d4171805b0cba12c42fc8e9b1006200440287890f5e131c4f584b90d2a125c18f8321087a213402082b908b61f5c15780d101c901068ba82e3026e372c26e80bb07ee10ec3688041077203bc29640e58db62f4206dc923052a2542057c60b09da14ba051c671015d02860888a2d146603944eb8a2b014228dc33780a30466286c12a84b901b619747f888a881b728ac25c8e19146219bc2bc8101145e25642ff868b0bf63c0435e40a39466028451b8a2d036614c4196844f13521ed451780a301b615d412240db94361a245168a370cde0b1451885ff1e56016470290991a06147c63b8d0081470adc3378a2b0d36197425c84970fc611743ea40a1945a08dc51980e513ae028422789a90cea028c2bc80db0d0628ba051c1b30b9e31dc26f40a1846e28b4519837f0d0e028451880db01462562072c111046e28ac5198a2d0206045c22786870142036c0e986bf08e2125206dca2d146615d47978579146228bc07287c70ad23a8c06d8dd0822f28b41a882b905b60b1c14985751e5e039451840a18b9e28ac0508101146222a43c687cd0eb2282a081ca33066e087c51b81030cde040445688a8820315d42bc8100822300ec495410d9ace134465940c381860a846c641038cde0d4415c837b12b102fe1558495001102be2bd80be804b02bc0124097812e195a080cfa3145d03b628380ec81ff136c20c40f9837215dc3208fc081ef0afc7f4407f80fe0a14140822481eb11740ba40f19fbe39cc31340d981b21202076c0ff10063982001c00305d102ce4aa85f91c42) (ReplayFast.packedGroup 6 0x5200cc013055e020c6bd401581663602009c0131c02032402c4013802602b400a86cb1ce9005600980ad143a282427c8a1a8027095480580790176004c27989f6802713fc28484f314c9001e8628087000e0254003804709ce012a003c4f3008e021c3ee4005809a00148658034800b0134865809700ea086c15e85c9009a1fb4032800500da001c02580ed0a0e02140488f470c0e07842dd880b17a9001e036804d0d4a02a4048802f010a43440204005800a001c0098019014e005200cc0a70246002402284e91c91005609180db0011004e0038005070213bc4ec4007800a001c1c08074800f029c026400580a20dc40028015070e001c00980af00a9004e0328013123e052404540138bda172430987c91b764014049400780a23e2c00280130236133c09b9085019632e40038f7f02fe05b40c28c0b1952339c051807b02163e4424180bb00c9001e0288f8b0026001400a811b026e42140658cb9099e097c0038169187e32a405c8396800f004c0288005002a3e2c08d8137210a133c12f80070306032c6738c3f195232e41ca8308800f004c0288005002a0cdc7c58387023604dc84286a50cd600e40c48007009e037c06380f0800f01447c580050026046c09b8189003e1bd400a8387210a1a94149866b05a2001c32284d72346040c00c81070042037403487ad1e7a202200cc07101fa04740f380d30031001e003837d1ce9004e0288005052600541c380ef100e44346e5813709ea0614322846d004a00f406980ff00aa0194036802f093202dc0098800800b0144002893700a200141b880a700ee0e1c1af84ef05762712002c5ed06e20014277892c80a30e3402840af888201b2028c12300a2029c00480bf026e144c80580af048d02fe05380be81b304c409380d90255031673a84ef01e900563058014817f182c05f404d8c160132031c0c500c501de305807682630a8c031412f828a018a096c60b068104ae2ed8062825343fc03140498092018a093c1eb00c500a60148062814f182c05341258bb2018a091c60b0555048673a84ef0119023e27780928103020404740c587e20312064c6850191018e03184ef1479020e0418e74823f3dec020411b80aa0254271804a8233095428b8d66822f393c52f41119dd20abc08880a900e503be73a84e10095035e2768054815703bc03a405f81ae02ac02f41119e463c6a081c5bd1c450406337869b08ba453c87482f30fa9028e30580a31b4d02ae08080aa8007046c001410181ae13ac4a240518c16014205fc0bf09d20132070c81100a902f6272831c80a3029c028400b8166002a03cc32914f213cc03c404d817a0132058c0e11d7e44b201ec6a50162003a011c13700450006000803c81ff000422540f5800214f2039c00100e503c6000840c81df000474640e580020eaa06fc001034d035e00082d681a300047c040ab800202aa066c0010eb5032e0008442819300048c640c1800229b205ec0011db502ee0008a7e816f000476540b380021b5a053c0010db9028e00086d8814300045254097800224d204ac0011409024e00089b4811f00044e1408d80022592045c001129102260008aac810b0004529407980022ac203ac00113c501b60008a1680cb0004530406380022962030c001132d017e00089468047008c1188061069a101420382cd003101760008a7f1545016e13b8cac80ab0004520404b800228d2020c00114b900ee0008e84806b0004060403180021092017c001144d00ae00087a4802b000436c8092801b398c0cc40019cea0034000801509c2262a00ac4e1222a003427689f880271e540a3400da2ea000400680131cea1aec00a8988802739d42768013084e0032009c013001a1aec36d85e3080204dc2a440138002003435d801300ea261a009d175001a39d428086bb00260cdc0688001010600ac4c489951c4e20043ca84af02822642015c00d0d7601d2009c00d0d76000402d80751301003673a8013001a45d400ad1150179004e000851322e603fc1cc400d80022662003c11f04090006000800d000e28fc289826c801b000452f800709ea00ec499801513c20d440098001000e13d40068a5114be00544f082b9007624cc1a88a3f09c2046451980cb12c500360008a5f002a278415c869b000e13d451f8667001a28cc8ba8a250106019450a40158002016c0068a32802726cc1ba90bb1b821ba2006c0011eb5001e00080071eb628ca003ca3f026e402c2768a0280030004003800d00c627644e9801313ae144c8ba917313aa0abc041834113a1004e27089d8801b000436a87db000e004c006834513a9004e36a834513a5003673a84b9001a0b4400086d51d4a0cb43ed80070cba13f4009843d13420adc1578b9500c9004e36a8344801b000436a834505a2000436a8ea5065a1f6c30085d7000e10f44ee803b0d060c2c49182af13b603c40d98d00800f0004168865d066e0ae4009823704360d44003800d0daa39d475284b1089a19cc25c80150f3a1a0c30d830b1e0e0dc4289833b01421db423287950f5e071c6ae80312315005673a84fd09720ae434f865d00c9003673a80010026001c00a85c9001a00ac15782b90d3e197425c84e1005e00d450885330af61d1201ac51309721ff41a0917313fd00be50587fd145d00ae50e8a09006a2882006c013002a))) (q (ReplayFast.packedGroup 5 0xc1c0628d6680370064002910d00b1004e00c8e7501660014009801b026a00640c98005016639d40f6830102ba0fc4452809f006a0b44165851d1909006e0a78006802703cc0c98011803200140c4818b016639d40f6830102aa094c04f9019169a033423b807e800f1474607400580e6006400280b31cea04dc2888155055e0042000c00b0002001c00c80b3006a027c06040079cc6001c0094011860a17840614005803205ac0b2816f02e2067405980051cea004428b84830046008400d8c9f005231d2010cc1308f60084621401b80320014059819d02ca05ac011807d0036313423d8cab022232643d5802700160544012402785aa0ce4058401b80320014059819d02ca120c011807d1cea039c00d800b02a2009c0158fef00ce1c5c37c847b0c222f92015cc83005304240674027833a0096060823d0999008e627847b1976008626680630181006e00c807d0956039c39287270e321c1c07180fb00a6410c1bc8116802300640b5816502de05c405984cf00220bc400d8021196e327c21f87250e3240dc63a401b8046001473a801b009213b400e401b803239d427780aa802300640b88023016600140088035018a0cb406c85551ab500468ba8171004605ac0b2816f00320b4426780051cea0abc00880190166008465b8c9f1afa31d403e810f05d5004601d855500920042000c01b0001008600c80b3186d001604c8004802313c400e4005800a1aec010917300e50016032804100aa0044017800509fe15d405a4011808231dc02a80650cde029c00888010f5e38ec07484630aea021405084e109da012c00e8f2d1f9e04ec09f80310086015c01a81df01f10046109806c800b0194008800501ae0072008c0411c1e1f846dd8e2700d900160328e75008215ec042857d014212dc22e84830cb619bc34d80a709fe1f1415788010ffe2f443ca87af0fae040427082b5011e012c0028fa3005a430c04680610002004403a402180ca015408d8021055e144c072802f003a04b40364021804200cc2d98e390181008684280cb00aa008403685150b661b1c71c85cd009500764fd84ef0129004e009801901a2130c09a8121065a03147e280b31866009c0128d5b0056030407080d1004e02f409a8fc50242346c132800900d6048c261809d003a00a408c812909c202040e780888057380c10180091a0a1b1411d812f024a017a012c0c104d609a404e8d1b22fa0022009c02b004a058400c80b301a2130c0b7816d065a031487b810d0332004a015c02501a22d341a140259cc6034200cc01900e50086053803e803f0d7407b40198a26005609b900b0055004e00c80130192) (q (ReplayFast.packedGroup 4 0xabc60640018032003400384831cea000400482e30005002676a801e80070064059800d0296001465e800102a2002c00384831cea000c0888dad0972047c04f83888007006464282d11ace0bec17282e9061a000c0d4870b195a016c38084a7006e34a40b6838f1c06311412f86c30011000600c8001001b001c2418019000a02cc73a82af0601001e00c80b3000e00340078bf1191e004416882cb18b5004600c8e75000a02cc18081ed01aa1ef404f8035026a0042007c019000a02cc73a819d001e005460785190a3630347638c0a802b0064000c14b0001003e00c800d000a02cc168800f195a0b2c642400f80320b4400680b31cea00540a8814b0a32003c0888016802b0b445f382cb17c90036002801b02d2059c0af800d05a20084009c005002a004a010c0190166303c65e8d81188a054403e8c8500160ce40588113022a359c0888dac801b006400d815f000a02cc0068c0f00030544000400d8032006c0af80051cea00348869193003a13c402e400d8032057c0b48005016609540828505065a2ffc0868d5b02a228dc00682628037006400280b31cea07b418083f1035d004e00c8058801f0064002806f00b1001e0098019032600140598e7503da0c041f880070bc2229404d801b17aa32b40758697014a0e7c082849f001e) (ReplayFast.packedGroup 1 0xc80b3000a00040098003003a030420a84131f5e363c1c18da68007001488680728003006400280b31cea001c2418001181e13f427f8a930972))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23025 : (runProg 6 (evenMask 217) (s23025,get4 s23025 0) p23025).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h42 h46 h64 h74 h78 h79 h96 h103 h110 h112 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u106 := (R u42 Z2136 42)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s23025 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3883,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z990 4),(R (R Z5594 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1905 117),(R Z6847 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2834 117)⟩,⟨⟨(R u65 Z206 65),(R (R (R Z4428 u32 32) u96 96) u103 103),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1169,(R Z5724 u103 103),Z1169,Z1169⟩,⟨(R u42 Z2160 42),(R Z7165 u74 74),(R u42 Z2160 42),(R u42 Z2160 42)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u79 Z531 79),(R Z4672 u112 112),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1373,(R Z6114 u74 74),Z1373,Z1373⟩,⟨Z2409,Z7517,Z2409,Z2409⟩,Z3382⟩,⟨⟨(R u79 Z749 79),(R (R Z5327 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u79 Z1593 79),(R Z6489 u64 64),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2681,(R Z7795 u64 64),Z2681,Z2681⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4202 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1043 53),(R (R Z5620 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1972 u110 110),Z6943,(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z2904⟩,⟨⟨Z277,(R (R Z4456 u32 32) u96 96),Z277,Z277⟩,⟨(R Z1207 u32 32),(R Z5814 u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2230,(R Z7271 u64 64),Z2230,Z2230⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u68 Z589 68),Z5094,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1410,Z6190,Z1410,Z1410⟩,⟨Z2461,Z7602,Z2461,Z2461⟩,Z3441⟩,⟨⟨Z811,(R (R Z5418 u32 32) u96 96),Z811,Z811⟩,⟨Z1712,Z6562,Z1712,Z1712⟩,⟨(R u53 Z2731 53),Z7835,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3753⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4284,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1093,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1093,Z1093⟩,⟨Z2038,Z7028,Z2038,Z2038⟩,(R u121 Z2934 121)⟩,⟨⟨(R u4 Z347 4),Z4506,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1270 121),Z5966,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2267,Z7417,Z2267,Z2267⟩,(R Z3234 u64 64)⟩,⟨⟨(R u78 Z635 78),(R Z5142 u103 103),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1473,Z6306,Z1473,Z1473⟩,⟨Z2560,Z7667,Z2560,Z2560⟩,Z3505⟩,⟨⟨Z913,(R Z5478 u124 124),Z913,Z913⟩,⟨Z1789,Z6646,Z1789,Z1789⟩,Z2753,Z3801⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4362,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1130,(R (R Z5652 u32 32) u96 96),Z1130,Z1130⟩,⟨(R u57 (R u42 Z2091 42) 57),(R (R Z7094 u64 64) u74 74),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,(R u57 (R u42 Z2952 42) 57)⟩,⟨⟨(R u1 Z392 1),Z4598,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1319,Z6046,Z1319,Z1319⟩,⟨(R u46 (R u42 Z2349 42) 46),Z7474,(R u46 (R u42 Z2349 42) 46),(R u46 (R u42 Z2349 42) 46)⟩,Z3319⟩,⟨⟨(R u79 Z733 79),(R (R Z5243 u32 32) u96 96),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u78 Z1534 78),Z6382,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2635,Z7720,Z2635,Z2635⟩,Z3581⟩,⟨⟨Z961,(R (R (R Z5518 u32 32) u96 96) u124 124),Z961,Z961⟩,⟨(R u4 Z1838 4),(R Z6734 u74 74),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2786 117),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3915,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1006 68),(R (R (R Z5599 u32 32) u96 96) u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1924,(R Z6862 u64 64),Z1924,Z1924⟩,(R u117 Z2847 117)⟩,⟨⟨(R u65 Z213 65),(R (R Z4436 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1177,(R (R Z5736 u103 103) u112 112),Z1177,Z1177⟩,⟨Z2198,Z7191,Z2198,Z2198⟩,(R u121 Z3039 121)⟩,⟨⟨(R u4 Z548 4),Z4686,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1387,(R Z6130 u74 74),Z1387,Z1387⟩,⟨Z2418,(R Z7530 u64 64),Z2418,Z2418⟩,Z3390⟩,⟨⟨(R u79 Z753 79),(R (R Z5343 u32 32) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1597,Z6498,Z1597,Z1597⟩,⟨Z2693,(R Z7807 u64 64),Z2693,Z2693⟩,Z3684⟩⟩,⟨⟨⟨Z35,Z4224,Z35,Z35⟩,⟨(R u117 Z1059 117),(R (R Z5624 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1976 u110 110),Z6964,(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z2908⟩,⟨⟨Z304,(R (R Z4461 u32 32) u96 96),Z304,Z304⟩,⟨(R Z1229 u96 96),(R Z5822 u112 112),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2237,(R Z7282 u64 64),Z2237,Z2237⟩,Z3158⟩,⟨⟨Z618,(R (R Z5118 u32 32) u96 96),Z618,Z618⟩,⟨Z1422,Z6214,Z1422,Z1422⟩,⟨(R u46 Z2469 46),(R Z7631 u64 64),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3469⟩,⟨⟨(R u65 Z845 65),(R (R Z5435 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,Z6581,Z1744,Z1744⟩,⟨(R u117 Z2738 117),(R Z7842 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4312,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1102,(R (R (R Z5640 u32 32) u96 96) u124 124),Z1102,Z1102⟩,⟨Z2053,(R Z7038 u74 74),Z2053,Z2053⟩,(R u121 Z2939 121)⟩,⟨⟨(R u68 Z361 68),(R Z4520 u103 103),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1277 121),Z5990,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2292 u106 106) u124 124),Z7431,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3247⟩,⟨⟨(R u79 Z641 79),(R Z5190 u124 124),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1497,Z6326,Z1497,Z1497⟩,⟨Z2585,Z7675,Z2585,Z2585⟩,Z3540⟩,⟨⟨Z917,Z5495,Z917,Z917⟩,⟨(R Z1814 u103 103),(R Z6669 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u53 Z2757 53),Z3826⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4372 u32 32) u96 96),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1137,(R (R Z5660 u103 103) u124 124),Z1137,Z1137⟩,⟨(R u121 Z2123 121),(R Z7115 u74 74),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u65 Z424 65),(R Z4610 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1337 u74 74),Z6066,(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R u46 (R u42 Z2354 42) 46),Z7480,(R u46 (R u42 Z2354 42) 46),(R u46 (R u42 Z2354 42) 46)⟩,Z3337⟩,⟨⟨(R u79 Z737 79),(R Z5247 u103 103),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1544,Z6406,Z1544,Z1544⟩,⟨Z2658,(R Z7740 u64 64),Z2658,Z2658⟩,Z3589⟩,⟨⟨Z968,(R Z5536 u103 103),Z968,Z968⟩,⟨(R u68 Z1854 68),Z6781,(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2806,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4126,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1013 68),(R (R (R Z5603 u32 32) u96 96) u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1937,(R Z6889 u74 74),Z1937,Z1937⟩,(R Z2881 u64 64)⟩,⟨⟨(R Z249 u14 14),(R (R (R Z4442 u32 32) u96 96) u112 112),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1181,(R (R Z5750 u103 103) u124 124),Z1181,Z1181⟩,⟨Z2213,Z7221,Z2213,Z2213⟩,(R Z3073 u64 64)⟩,⟨⟨(R u4 Z557 4),Z4730,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1391,(R Z6150 u74 74),Z1391,Z1391⟩,⟨(R u79 Z2440 79),Z7572,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3417⟩,⟨⟨(R u79 Z757 79),(R (R Z5347 u32 32) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1659,Z6513,Z1659,Z1659⟩,⟨Z2715,(R Z7817 u64 64),Z2715,Z2715⟩,Z3716⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4250,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z5628 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1990,(R Z6981 u64 64),Z1990,Z1990⟩,(R u57 Z2918 57)⟩,⟨⟨(R Z330 u103 103),(R (R Z4466 u32 32) u96 96),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R Z1233 u96 96),(R Z5852 u112 112),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2241,(R Z7342 u64 64),Z2241,Z2241⟩,(R Z3205 u110 110)⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R (R Z5122 u32 32) u96 96),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R Z1444 u124 124),(R Z6232 u64 64),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7641,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3473⟩,⟨⟨Z864,(R (R Z5439 u32 32) u96 96),Z864,Z864⟩,⟨(R Z1762 u106 106),Z6606,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u117 Z2742 117),Z3780⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4320 u32 32) u96 96),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1119,(R (R (R Z5644 u32 32) u96 96) u124 124),Z1119,Z1119⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z7070 u74 74),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u68 Z371 68),(R Z4536 u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1288,Z6006,Z1288,Z1288⟩,⟨(R u46 Z2299 46),Z7448,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3261⟩,⟨⟨(R u78 Z692 78),(R (R Z5222 u32 32) u96 96),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1505,Z6350,Z1505,Z1505⟩,⟨Z2607,(R Z7681 u64 64),Z2607,Z2607⟩,Z3550⟩,⟨⟨Z938,(R (R Z5509 u32 32) u96 96),Z938,Z938⟩,⟨Z1818,(R Z6685 u64 64),Z1818,Z1818⟩,(R u53 Z2762 53),Z3830⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4398,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1157,Z5682,Z1157,Z1157⟩,⟨(R u46 (R u42 Z2137 42) 46),(R (R Z7127 u64 64) u74 74),(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,(R u57 Z3001 57)⟩,⟨⟨(R Z461 u14 14),Z4620,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1341,Z6082,Z1341,Z1341⟩,⟨(R u46 Z2362 46),(R Z7487 u64 64),(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3353⟩,⟨⟨(R u79 Z741 79),(R Z5294 u112 112),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1553,Z6430,Z1553,Z1553⟩,⟨Z2663,(R Z7758 u64 64),Z2663,Z2663⟩,Z3596⟩,⟨⟨(R u4 Z976 4),(R Z5559 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1862 68),(R Z6792 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2810 53),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4140 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1027 53),(R (R (R Z5607 u32 32) u96 96) u103 103),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1954,(R Z6916 u64 64),Z1954,Z1954⟩,Z2899⟩,⟨⟨(R u78 Z262 78),(R (R Z4448 u32 32) u96 96),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1198,(R Z5801 u112 112),Z1198,Z1198⟩,⟨Z2221,(R Z7247 u64 64),Z2221,Z2221⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z566 4),Z5080,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1398,Z6170,Z1398,Z1398⟩,⟨(R u46 Z2455 46),Z7586,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3425⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z5351 u32 32) u96 96),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u65 Z1694 65),(R Z6530 u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2721 53),Z7824,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3722⟩⟩,⟨⟨⟨Z88,(R (R Z4262 u32 32) u96 96),Z88,Z88⟩,⟨Z1078,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1078,Z1078⟩,⟨Z2030,(R Z7015 u64 64),Z2030,Z2030⟩,(R u57 Z2929 57)⟩,⟨⟨(R u4 Z340 4),(R Z4488 u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1242 57),Z5923,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2248,(R Z7387 u64 64),Z2248,Z2248⟩,(R Z3209 u110 110)⟩,⟨⟨(R u78 Z631 78),Z5130,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1450,Z6274,Z1450,Z1450⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7658,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3495⟩,⟨⟨Z897,Z5449,Z897,Z897⟩,⟨Z1770,(R Z6626 u64 64),Z1770,Z1770⟩,(R u117 Z2748 117),Z3789⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4338,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1126,(R (R Z5648 u32 32) u96 96),Z1126,Z1126⟩,⟨(R Z2082 u112 112),(R Z7080 u74 74),(R Z2082 u112 112),(R Z2082 u112 112)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u68 Z378 68),(R Z4552 u103 103),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1305,(R Z6030 u74 74),Z1305,Z1305⟩,⟨(R Z2344 u110 110),Z7466,(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z5239 u32 32) u96 96),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R (R Z1521 u14 14) u32 32),Z6370,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2611,Z7699,Z2611,Z2611⟩,Z3572⟩,⟨⟨Z952,(R (R (R Z5514 u32 32) u96 96) u112 112),Z952,Z952⟩,⟨(R u4 Z1831 4),Z6716,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2782 117),Z3839⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4420,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1163,(R Z5692 u112 112),Z1163,Z1163⟩,⟨(R u46 (R u42 Z2147 42) 46),(R (R Z7157 u64 64) u74 74),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,(R u57 Z3011 57)⟩,⟨⟨Z517,Z4646,Z517,Z517⟩,⟨Z1349,(R Z6100 u64 64),Z1349,Z1349⟩,⟨Z2403,Z7504,Z2403,Z2403⟩,Z3373⟩,⟨⟨(R u79 Z745 79),(R Z5316 u103 103),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1571,Z6470,Z1571,Z1571⟩,⟨Z2668,(R Z7786 u64 64),Z2668,Z2668⟩,Z3639⟩,⟨⟨(R u4 Z984 4),(R (R Z5590 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1874 53),Z6821,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2820 53),Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3884,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z999 68),(R (R (R Z5595 u32 32) u96 96) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1907 117),(R Z6855 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2836 117)⟩,⟨⟨(R u65 Z207 65),(R (R Z4433 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1172,(R Z5726 u103 103),Z1172,Z1172⟩,⟨Z2189,(R (R Z7166 u64 64) u74 74),Z2189,Z2189⟩,(R u121 Z3036 121)⟩,⟨⟨(R u79 Z532 79),Z4674,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1375,(R Z6118 u74 74),Z1375,Z1375⟩,⟨Z2412,Z7519,Z2412,Z2412⟩,Z3384⟩,⟨⟨(R u79 Z750 79),(R Z5329 u103 103),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1594,(R Z6492 u64 64),Z1594,Z1594⟩,⟨Z2683,(R Z7796 u64 64),Z2683,Z2683⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4204 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1053 117),(R (R Z5621 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1973,Z6944,Z1973,Z1973⟩,Z2905⟩,⟨⟨Z281,(R (R (R Z4458 u32 32) u96 96) u124 124),Z281,Z281⟩,⟨Z1212,Z5816,Z1212,Z1212⟩,⟨Z2233,Z7275,Z2233,Z2233⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u68 Z590 68),(R (R Z5102 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1415 u32 32),Z6202,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2463,(R Z7617 u64 64),Z2463,Z2463⟩,Z3443⟩,⟨⟨(R u1 Z814 1),(R (R Z5431 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u42 Z1726 42),(R Z6568 u64 64),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u53 Z2732 53),(R Z7836 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3754⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4302 u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1097,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1097,Z1097⟩,⟨Z2044,(R Z7030 u64 64),Z2044,Z2044⟩,(R u121 Z2936 121)⟩,⟨⟨(R u4 Z351 4),Z4508,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1271 121),Z5970,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),Z7426,(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u79 Z637 79),(R Z5143 u103 103),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1476,Z6314,Z1476,Z1476⟩,⟨Z2576,Z7671,Z2576,Z2576⟩,Z3527⟩,⟨⟨Z914,Z5486,Z914,Z914⟩,⟨Z1799,Z6654,Z1799,Z1799⟩,(R u53 Z2754 53),Z3803⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4368,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1134,(R Z5655 u103 103),Z1134,Z1134⟩,⟨(R u57 (R u42 Z2093 42) 57),(R Z7107 u74 74),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u1 Z395 1),Z4599,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1325,Z6050,Z1325,Z1325⟩,⟨(R u46 Z2350 46),Z7476,(R u46 Z2350 46),(R u46 Z2350 46)⟩,Z3323⟩,⟨⟨(R u79 Z734 79),(R (R (R Z5244 u32 32) u96 96) u124 124),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1535,Z6394,Z1535,Z1535⟩,⟨Z2639,Z7721,Z2639,Z2639⟩,Z3583⟩,⟨⟨Z964,(R (R Z5519 u32 32) u96 96),Z964,Z964⟩,⟨(R u68 Z1848 68),(R Z6736 u74 74),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2787 117),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3939,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1008 68),(R (R (R Z5600 u32 32) u96 96) u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1928,(R Z6873 u64 64),Z1928,Z1928⟩,Z2859⟩,⟨⟨(R u65 Z214 65),(R (R Z4438 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1178,(R (R Z5737 u103 103) u112 112),Z1178,Z1178⟩,⟨Z2207,Z7196,Z2207,Z2207⟩,(R u121 Z3040 121)⟩,⟨⟨(R u4 Z551 4),Z4702,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1388,(R Z6138 u74 74),Z1388,Z1388⟩,⟨(R Z2423 u15 15),Z7555,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3412⟩,⟨⟨(R u79 Z754 79),(R (R Z5344 u32 32) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u79 Z1598 79),Z6501,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2699,Z7810,Z2699,Z2699⟩,Z3689⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4228 u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1982,(R Z6970 u64 64),Z1982,Z1982⟩,Z2909⟩,⟨⟨(R Z306 u15 15),(R (R Z4462 u32 32) u96 96),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R Z1230 u96 96),Z5823,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2238,(R Z7286 u64 64),Z2238,Z2238⟩,(R Z3180 u64 64)⟩,⟨⟨Z619,(R (R Z5119 u32 32) u96 96),Z619,Z619⟩,⟨(R Z1441 u96 96),Z6222,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2472,(R Z7632 u64 64),Z2472,Z2472⟩,Z3470⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5436 u32 32) u96 96) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1750,Z6594,Z1750,Z1750⟩,⟨(R u117 Z2739 117),Z7846,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4314,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1113,(R (R Z5641 u32 32) u96 96),Z1113,Z1113⟩,⟨Z2068,(R Z7042 u74 74),Z2068,Z2068⟩,(R u121 Z2941 121)⟩,⟨⟨(R u68 Z365 68),(R Z4524 u103 103),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1279 121),Z5994,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z7433 u64 64),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3258⟩,⟨⟨(R u78 Z680 78),Z5193,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1498,Z6330,Z1498,Z1498⟩,⟨Z2600,Z7676,Z2600,Z2600⟩,Z3545⟩,⟨⟨Z922,(R Z5500 u124 124),Z922,Z922⟩,⟨Z1815,Z6677,Z1815,Z1815⟩,(R u53 Z2758 53),Z3827⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4374,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1146,(R Z5677 u124 124),Z1146,Z1146⟩,⟨(R u121 Z2125 121),(R (R Z7117 u64 64) u74 74),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u65 Z427 65),(R Z4612 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1338 u74 74),Z6070,(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R u46 Z2356 46),Z7481,(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3341⟩,⟨⟨(R u79 Z738 79),(R Z5251 u112 112),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u78 Z1545 78),Z6418,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2659,(R Z7747 u64 64),Z2659,Z2659⟩,Z3591⟩,⟨⟨Z969,(R Z5540 u103 103),Z969,Z969⟩,⟨(R u68 Z1857 68),Z6787,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2807 53),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4128,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1015 68),(R (R (R Z5604 u32 32) u96 96) u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u46 Z1939 46),(R (R Z6900 u64 64) u74 74),(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R Z2883 u64 64)⟩,⟨⟨(R Z250 u14 14),(R (R (R Z4443 u32 32) u96 96) u112 112),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1182,(R (R Z5751 u103 103) u124 124),Z1182,Z1182⟩,⟨Z2217,Z7232,Z2217,Z2217⟩,(R Z3074 u64 64)⟩,⟨⟨(R u4 Z560 4),(R (R Z5075 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1392,(R Z6158 u74 74),Z1392,Z1392⟩,⟨(R u79 Z2443 79),Z7576,(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3418⟩,⟨⟨Z758,(R (R Z5348 u32 32) u96 96),Z758,Z758⟩,⟨(R u1 Z1663 1),Z6514,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2716 u124 124),Z7820,(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3718⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4254,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z5629 u32 32) u96 96) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1995,(R Z6991 u64 64),Z1995,Z1995⟩,(R u57 Z2920 57)⟩,⟨⟨Z334,(R (R Z4468 u32 32) u96 96),Z334,Z334⟩,⟨(R Z1234 u96 96),(R Z5854 u124 124),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2242,(R Z7352 u64 64),Z2242,Z2242⟩,Z3206⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R (R (R Z5124 u32 32) u96 96) u124 124),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R (R Z1445 u96 96) u124 124),Z6234,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7642 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3475⟩,⟨⟨Z882,(R (R (R Z5440 u32 32) u96 96) u124 124),Z882,Z882⟩,⟨(R Z1763 u106 106),Z6610,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u117 Z2744 117),Z3784⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4322,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1123,(R (R Z5645 u32 32) u96 96),Z1123,Z1123⟩,⟨(R Z2079 u103 103),(R Z7071 u74 74),(R Z2079 u103 103),(R Z2079 u103 103)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u68 Z372 68),(R (R Z4542 u103 103) u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1299,Z6010,Z1299,Z1299⟩,⟨Z2321,(R Z7452 u64 64),Z2321,Z2321⟩,Z3263⟩,⟨⟨(R u78 (R Z699 u74 74) 78),(R (R Z5235 u32 32) u96 96),(R u78 (R Z699 u74 74) 78),(R u78 (R Z699 u74 74) 78)⟩,⟨Z1507,Z6358,Z1507,Z1507⟩,⟨Z2608,(R Z7686 u64 64),Z2608,Z2608⟩,Z3566⟩,⟨⟨Z940,(R (R (R Z5510 u32 32) u96 96) u103 103),Z940,Z940⟩,⟨(R u4 Z1822 4),(R Z6686 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2763 53),Z3833⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4406,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1158,(R Z5684 u124 124),Z1158,Z1158⟩,⟨(R u42 Z2138 42),(R (R Z7136 u64 64) u74 74),(R u42 Z2138 42),(R u42 Z2138 42)⟩,(R u57 Z3002 57)⟩,⟨⟨Z493,(R Z4624 u112 112),Z493,Z493⟩,⟨Z1344,Z6090,Z1344,Z1344⟩,⟨(R u46 (R u42 Z2365 42) 46),(R Z7488 u64 64),(R u46 (R u42 Z2365 42) 46),(R u46 (R u42 Z2365 42) 46)⟩,Z3355⟩,⟨⟨(R u79 Z742 79),Z5313,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1564,Z6442,Z1564,Z1564⟩,⟨Z2665,(R Z7762 u64 64),Z2665,Z2665⟩,Z3603⟩,⟨⟨(R u4 Z978 4),Z5586,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1863 68),Z6794,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2817 53),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4154,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 Z1032 53),(R (R Z5617 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1963,(R Z6931 u64 64),Z1963,Z1963⟩,Z2901⟩,⟨⟨(R u78 Z263 78),(R (R Z4450 u32 32) u96 96),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R Z1203 u32 32),Z5802,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2222,(R Z7256 u64 64),Z2222,Z2222⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z577 68),Z5082,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1403,Z6174,Z1403,Z1403⟩,⟨(R u46 Z2456 46),(R Z7587 u64 64),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3427⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5365 u103 103),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u65 Z1698 65),Z6538,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2725 53),(R Z7831 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4263 u32 32) u96 96),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1087,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1087,Z1087⟩,⟨Z2032,(R Z7021 u64 64),Z2032,Z2032⟩,(R u121 Z2930 121)⟩,⟨⟨(R u4 Z341 4),Z4490,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1248 57),Z5954,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u42 Z2254 42),(R Z7391 u64 64),(R u42 Z2254 42),(R u42 Z2254 42)⟩,Z3211⟩,⟨⟨(R u78 Z632 78),(R Z5131 u112 112),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1469,Z6286,Z1469,Z1469⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7659 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3498⟩,⟨⟨Z899,(R Z5456 u103 103),Z899,Z899⟩,⟨Z1782,Z6630,Z1782,Z1782⟩,(R u117 Z2750 117),Z3795⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4346,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1127,(R (R Z5649 u32 32) u96 96),Z1127,Z1127⟩,⟨Z2083,(R (R Z7081 u64 64) u74 74),Z2083,Z2083⟩,(R u57 (R u42 Z2949 42) 57)⟩,⟨⟨(R u68 Z379 68),Z4590,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1310,Z6034,Z1310,Z1310⟩,⟨(R Z2345 u110 110),(R Z7467 u64 64),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R (R (R Z3315 u96 96) u112 112) u124 124)⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R (R Z5240 u32 32) u96 96) u112 112),(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨Z1531,Z6374,Z1531,Z1531⟩,⟨Z2613,(R Z7704 u64 64),Z2613,Z2613⟩,Z3574⟩,⟨⟨Z954,(R (R Z5515 u32 32) u96 96),Z954,Z954⟩,⟨(R u4 Z1834 4),Z6719,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2783 117),Z3840⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4422 u32 32) u96 96),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1164,(R Z5717 u103 103),Z1164,Z1164⟩,⟨(R u46 (R u42 Z2149 42) 46),(R Z7161 u74 74),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,(R u57 Z3012 57)⟩,⟨⟨(R Z519 u15 15),(R Z4656 u112 112),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1353,(R Z6102 u74 74),Z1353,Z1353⟩,⟨Z2404,Z7506,Z2404,Z2404⟩,Z3375⟩,⟨⟨(R u79 Z746 79),Z5319,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1590,Z6473,Z1590,Z1590⟩,⟨Z2671,Z7788,Z2671,Z2671⟩,Z3644⟩,⟨⟨(R u4 Z986 4),(R (R (R Z5591 u32 32) u96 96) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1879 53),Z6823,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 Z2821 53),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3885,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1002 68),(R (R Z5596 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1914 117),Z6857,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2843 117)⟩,⟨⟨(R u65 Z208 65),(R (R Z4434 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1175,(R Z5730 u103 103),Z1175,Z1175⟩,⟨Z2194,(R (R Z7171 u64 64) u74 74),Z2194,Z2194⟩,(R u121 Z3037 121)⟩,⟨⟨(R u79 Z538 79),Z4676,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1378,(R Z6122 u74 74),Z1378,Z1378⟩,⟨Z2413,(R Z7521 u64 64),Z2413,Z2413⟩,Z3385⟩,⟨⟨(R u79 Z751 79),(R (R Z5340 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u79 Z1595 79),Z6494,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2689,(R Z7802 u64 64),Z2689,Z2689⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4212 u103 103),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1056 117),(R (R (R Z5622 u32 32) u96 96) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1974 u110 110),(R Z6945 u64 64),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z2906⟩,⟨⟨(R Z302 u15 15),(R (R (R Z4459 u32 32) u96 96) u124 124),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1221,(R Z5818 u112 112),Z1221,Z1221⟩,⟨Z2235,(R Z7277 u64 64),Z2235,Z2235⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u68 Z592 68),(R (R Z5115 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1419 u32 32),Z6206,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u46 Z2465 46),Z7620,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3445⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5432 u32 32) u96 96) u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u42 Z1729 42),Z6570,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u53 Z2736 53),Z7840,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4303 u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1098,(R (R Z5638 u32 32) u96 96),Z1098,Z1098⟩,⟨Z2047,(R Z7035 u64 64),Z2047,Z2047⟩,(R u121 Z2937 121)⟩,⟨⟨(R u4 Z352 4),Z4510,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1274 121),Z5974,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2290 u106 106) u112 112),Z7428,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,Z3237⟩,⟨⟨(R u79 Z638 79),(R Z5165 u112 112),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1495,Z6318,Z1495,Z1495⟩,⟨Z2581,(R Z7672 u64 64),Z2581,Z2581⟩,Z3530⟩,⟨⟨Z915,(R Z5493 u112 112),Z915,Z915⟩,⟨Z1805,Z6662,Z1805,Z1805⟩,(R u53 Z2755 53),Z3806⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4369 u32 32) u96 96),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1135,(R (R Z5656 u103 103) u112 112),Z1135,Z1135⟩,⟨(R u57 Z2095 57),(R Z7108 u74 74),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u1 Z396 1),Z4602,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1335 u74 74),Z6058,(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨(R u46 Z2351 46),Z7477,(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3327⟩,⟨⟨(R u79 Z735 79),(R (R Z5245 u32 32) u96 96),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u78 Z1536 78),(R Z6398 u64 64),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2648,(R Z7722 u64 64),Z2648,Z2648⟩,Z3585⟩,⟨⟨Z966,(R (R Z5520 u32 32) u96 96),Z966,Z966⟩,⟨(R u68 Z1851 68),(R (R Z6747 u64 64) u74 74),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2788 117),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3963 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1010 68),(R (R (R (R Z5601 u32 32) u96 96) u103 103) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1931,(R Z6877 u64 64),Z1931,Z1931⟩,Z2878⟩,⟨⟨Z225,(R (R Z4440 u32 32) u96 96),Z225,Z225⟩,⟨Z1179,(R Z5741 u103 103),Z1179,Z1179⟩,⟨Z2210,Z7199,Z2210,Z2210⟩,(R u121 Z3041 121)⟩,⟨⟨(R u4 Z554 4),Z4704,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1389,(R Z6142 u74 74),Z1389,Z1389⟩,⟨(R Z2425 u15 15),(R Z7556 u64 64),(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3413⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u79 Z1599 79),Z6502,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R Z2713 u124 124),(R Z7811 u64 64),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4236,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z5626 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1984,Z6976,Z1984,Z1984⟩,(R u57 Z2914 57)⟩,⟨⟨(R Z307 u15 15),(R (R Z4463 u32 32) u96 96),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1231,Z5830,Z1231,Z1231⟩,⟨Z2239,(R Z7291 u64 64),Z2239,Z2239⟩,Z3197⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R (R Z5120 u32 32) u96 96) u112 112),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R (R Z1442 u96 96) u124 124),Z6226,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R Z2479 u64 64),Z7633,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3471⟩,⟨⟨(R u65 Z851 65),(R (R Z5437 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1760 u106 106),(R Z6597 u64 64),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2740 117),(R Z7847 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4317 u32 32) u96 96),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1114,(R (R Z5642 u32 32) u96 96),Z1114,Z1114⟩,⟨Z2072,(R (R Z7052 u64 64) u74 74),Z2072,Z2072⟩,(R u121 Z2942 121)⟩,⟨⟨(R u68 Z366 68),(R Z4530 u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1280 121),Z5998,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z7438,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,Z3259⟩,⟨⟨(R u78 Z681 78),(R (R Z5195 u32 32) u96 96),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1499,Z6338,Z1499,Z1499⟩,⟨Z2602,(R Z7677 u64 64),Z2602,Z2602⟩,Z3546⟩,⟨⟨Z928,Z5504,Z928,Z928⟩,⟨(R Z1816 u103 103),Z6678,(R Z1816 u103 103),(R Z1816 u103 103)⟩,(R u53 Z2759 53),Z3828⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4378 u103 103),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1151,(R Z5680 u112 112),Z1151,Z1151⟩,⟨(R u121 Z2126 121),(R Z7122 u74 74),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u65 Z428 65),Z4614,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1339 u74 74),Z6074,(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R u46 (R u42 Z2359 42) 46),(R Z7482 u64 64),(R u46 (R u42 Z2359 42) 46),(R u46 (R u42 Z2359 42) 46)⟩,Z3351⟩,⟨⟨(R u79 Z739 79),(R Z5259 u103 103),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u78 Z1546 78),Z6422,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2660,(R Z7753 u64 64),Z2660,Z2660⟩,Z3593⟩,⟨⟨Z970,Z5551,Z970,Z970⟩,⟨(R u68 Z1859 68),Z6790,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2808 53),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4137 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1016 68),(R (R (R (R Z5605 u32 32) u96 96) u103 103) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u46 Z1942 46),Z6904,(R u46 Z1942 46),(R u46 Z1942 46)⟩,Z2893⟩,⟨⟨Z251,(R (R (R Z4444 u32 32) u96 96) u112 112),Z251,Z251⟩,⟨Z1186,Z5795,Z1186,Z1186⟩,⟨Z2219,(R Z7237 u64 64),Z2219,Z2219⟩,(R Z3075 u64 64)⟩,⟨⟨(R u4 Z561 4),Z5076,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1393,(R Z6162 u74 74),Z1393,Z1393⟩,⟨(R u79 Z2446 79),(R Z7577 u64 64),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3422⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z5349 u32 32) u96 96) u124 124),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u65 Z1689 65),Z6515,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2717 u124 124),Z7821,(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4258,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1070,(R (R Z5630 u32 32) u96 96),Z1070,Z1070⟩,⟨Z1998,(R Z7000 u64 64),Z1998,Z1998⟩,(R u57 Z2922 57)⟩,⟨⟨(R u4 Z335 4),(R Z4472 u103 103),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1235,Z5868,Z1235,Z1235⟩,⟨(R u42 Z2243 42),(R Z7361 u64 64),(R u42 Z2243 42),(R u42 Z2243 42)⟩,(R Z3207 u110 110)⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R (R Z5125 u32 32) u96 96),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R (R Z1446 u96 96) u124 124),Z6262,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7649,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3489⟩,⟨⟨Z885,(R (R Z5441 u32 32) u96 96),Z885,Z885⟩,⟨(R Z1764 u106 106),Z6618,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u117 Z2745 117),Z3786⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4326 u103 103),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1124,(R (R Z5646 u32 32) u96 96),Z1124,Z1124⟩,⟨(R (R Z2080 u103 103) u112 112),(R Z7076 u74 74),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,Z2946⟩,⟨⟨(R u68 Z373 68),(R Z4548 u103 103),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1300,Z6018,Z1300,Z1300⟩,⟨Z2334,(R Z7460 u64 64),Z2334,Z2334⟩,Z3292⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R (R Z5236 u32 32) u96 96) u103 103),(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨Z1509,Z6362,Z1509,Z1509⟩,⟨Z2609,(R Z7687 u64 64),Z2609,Z2609⟩,Z3568⟩,⟨⟨Z941,(R (R Z5512 u32 32) u96 96),Z941,Z941⟩,⟨(R u4 Z1825 4),(R Z6708 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2780 117),Z3835⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4414,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1160,Z5685,Z1160,Z1160⟩,⟨(R u42 Z2140 42),(R (R Z7144 u64 64) u74 74),(R u42 Z2140 42),(R u42 Z2140 42)⟩,(R u57 Z3003 57)⟩,⟨⟨(R Z514 u15 15),Z4642,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1346,Z6094,Z1346,Z1346⟩,⟨Z2401,Z7501,Z2401,Z2401⟩,Z3357⟩,⟨⟨(R u79 Z743 79),(R (R Z5314 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1566,(R Z6446 u64 64),Z1566,Z1566⟩,⟨Z2666,(R Z7767 u64 64),Z2666,Z2666⟩,Z3613⟩,⟨⟨(R u4 Z980 4),(R (R (R Z5587 u32 32) u96 96) u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1864 68),Z6795,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2818 53),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4192,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1038 53),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1966,Z6934,Z1966,Z1966⟩,Z2902⟩,⟨⟨(R u78 Z269 78),(R (R Z4452 u32 32) u96 96),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1205,(R Z5804 u124 124),Z1205,Z1205⟩,⟨Z2224,Z7259,Z2224,Z2224⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z580 68),Z5083,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1404,Z6178,Z1404,Z1404⟩,⟨(R u46 Z2458 46),(R Z7596 u64 64),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3428⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R Z5371 u103 103),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u65 Z1700 65),Z6542,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2726 53),(R Z7832 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4264 u32 32) u96 96),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1088,(R (R (R Z5634 u32 32) u96 96) u112 112),Z1088,Z1088⟩,⟨Z2033,Z7025,Z2033,Z2033⟩,(R u121 Z2932 121)⟩,⟨⟨(R u4 Z345 4),Z4496,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1265 121),(R Z5958 u74 74),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u42 Z2256 42),(R Z7396 u64 64),(R u42 Z2256 42),(R u42 Z2256 42)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u78 Z633 78),Z5136,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1471,Z6294,Z1471,Z1471⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7661,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3500⟩,⟨⟨Z908,(R Z5462 u103 103),Z908,Z908⟩,⟨Z1787,Z6634,Z1787,Z1787⟩,(R u117 Z2751 117),Z3797⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4350,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1128,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1128,Z1128⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z7083 u74 74),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R u57 Z2950 57)⟩,⟨⟨Z387,Z4592,Z387,Z387⟩,⟨Z1311,Z6038,Z1311,Z1311⟩,⟨(R Z2346 u110 110),Z7468,(R Z2346 u110 110),(R Z2346 u110 110)⟩,(R (R (R Z3316 u96 96) u112 112) u124 124)⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R Z5241 u32 32) u96 96),(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨(R u78 Z1532 78),Z6378,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2623,Z7707,Z2623,Z2623⟩,Z3575⟩,⟨⟨Z956,(R (R Z5516 u32 32) u96 96),Z956,Z956⟩,⟨(R u4 Z1836 4),Z6725,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2784 117),Z3841⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4424 u32 32) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1165,(R Z5719 u103 103),Z1165,Z1165⟩,⟨(R u42 Z2151 42),(R (R Z7162 u64 64) u74 74),(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u79 Z520 79),(R Z4668 u112 112),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1358,(R Z6106 u74 74),Z1358,Z1358⟩,⟨Z2406,Z7510,Z2406,Z2406⟩,Z3376⟩,⟨⟨(R u79 Z747 79),Z5321,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u79 Z1591 79),Z6474,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2677,(R Z7790 u64 64),Z2677,Z2677⟩,Z3645⟩,⟨⟨(R u4 Z987 4),(R (R Z5592 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1885 53),(R Z6828 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2822 53),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3886,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1004 68),(R (R Z5597 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1917 117),Z6861,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 Z2845 117)⟩,⟨⟨(R u65 Z212 65),(R (R Z4435 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1176,(R Z5731 u103 103),Z1176,Z1176⟩,⟨Z2196,(R (R Z7172 u64 64) u74 74),Z2196,Z2196⟩,(R u121 Z3038 121)⟩,⟨⟨Z543,(R Z4683 u124 124),Z543,Z543⟩,⟨Z1381,(R Z6126 u74 74),Z1381,Z1381⟩,⟨Z2415,Z7526,Z2415,Z2415⟩,Z3386⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5341 u32 32) u96 96) u103 103),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u79 Z1596 79),Z6497,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2690,Z7806,Z2690,Z2690⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4220,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1058 117),(R (R Z5623 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1975 u110 110),(R Z6958 u64 64),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z2907⟩,⟨⟨(R Z303 u15 15),(R (R (R Z4460 u32 32) u96 96) u124 124),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1224,(R Z5821 u112 112),Z1224,Z1224⟩,⟨Z2236,Z7280,Z2236,Z2236⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z599,(R (R (R Z5116 u32 32) u96 96) u103 103),Z599,Z599⟩,⟨(R Z1420 u32 32),Z6210,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u46 Z2467 46),(R Z7622 u64 64),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3446⟩,⟨⟨(R u65 Z843 65),(R (R Z5434 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1735,Z6578,Z1735,Z1735⟩,⟨(R u117 Z2737 117),(R Z7841 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4310,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1101,(R (R Z5639 u32 32) u96 96),Z1101,Z1101⟩,⟨Z2052,(R Z7036 u64 64),Z2052,Z2052⟩,(R u121 Z2938 121)⟩,⟨⟨(R u4 Z353 4),(R Z4518 u103 103),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1276 121),Z5978,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),Z7429,(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,Z3246⟩,⟨⟨(R u79 Z640 79),(R Z5176 u112 112),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1496,Z6322,Z1496,Z1496⟩,⟨Z2582,Z7673,Z2582,Z2582⟩,Z3531⟩,⟨⟨Z916,Z5494,Z916,Z916⟩,⟨(R Z1813 u103 103),Z6666,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u53 Z2756 53),Z3823⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4370 u32 32) u96 96),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1136,(R Z5657 u103 103),Z1136,Z1136⟩,⟨(R u121 Z2121 121),(R Z7112 u74 74),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨(R u1 Z398 1),Z4606,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1336,Z6062,Z1336,Z1336⟩,⟨(R u46 (R u42 Z2353 42) 46),(R Z7478 u64 64),(R u46 (R u42 Z2353 42) 46),(R u46 (R u42 Z2353 42) 46)⟩,Z3331⟩,⟨⟨(R u79 Z736 79),(R (R Z5246 u32 32) u96 96),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u78 Z1543 78),Z6402,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2649,(R Z7731 u64 64),Z2649,Z2649⟩,Z3586⟩,⟨⟨Z967,(R Z5534 u103 103),Z967,Z967⟩,⟨(R u68 Z1853 68),(R Z6763 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2789 117),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4124,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z5602 u32 32) u96 96) u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u46 Z1935 46),(R Z6882 u64 64),(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R Z2880 u64 64)⟩,⟨⟨Z228,(R (R (R Z4441 u32 32) u96 96) u112 112),Z228,Z228⟩,⟨Z1180,(R Z5745 u103 103),Z1180,Z1180⟩,⟨Z2212,(R Z7201 u64 64),Z2212,Z2212⟩,Z3072⟩,⟨⟨(R u4 Z555 4),Z4706,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1390,(R Z6146 u74 74),Z1390,Z1390⟩,⟨Z2439,Z7567,Z2439,Z2439⟩,Z3415⟩,⟨⟨(R u79 Z756 79),(R (R Z5346 u32 32) u96 96),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R Z1601 u96 96),Z6510,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R Z2714 u124 124),(R Z7816 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3707⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4240,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1065 117),(R (R Z5627 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1986,Z6980,Z1986,Z1986⟩,(R u57 Z2916 57)⟩,⟨⟨(R u79 Z321 79),(R (R Z4464 u32 32) u96 96),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R Z1232 u96 96),(R Z5838 u112 112),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2240,Z7305,Z2240,Z2240⟩,Z3199⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z5121 u32 32) u96 96),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z6230 u64 64),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2507,Z7637,Z2507,Z2507⟩,Z3472⟩,⟨⟨Z859,(R (R Z5438 u32 32) u96 96),Z859,Z859⟩,⟨Z1761,Z6602,Z1761,Z1761⟩,⟨(R u117 Z2741 117),(R Z7852 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4318 u32 32) u96 96),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1116,(R (R Z5643 u32 32) u96 96),Z1116,Z1116⟩,⟨(R (R Z2077 u103 103) u112 112),(R (R Z7067 u64 64) u74 74),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u68 Z367 68),(R Z4534 u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1282,Z6002,Z1282,Z1282⟩,⟨Z2295,Z7447,Z2295,Z2295⟩,Z3260⟩,⟨⟨(R u78 Z686 78),(R (R Z5209 u32 32) u96 96),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1500,Z6342,Z1500,Z1500⟩,⟨Z2606,Z7679,Z2606,Z2606⟩,Z3548⟩,⟨⟨Z935,Z5508,Z935,Z935⟩,⟨(R Z1817 u103 103),Z6682,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u53 Z2760 53),Z3829⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4386,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1156,Z5681,Z1156,Z1156⟩,⟨(R u121 Z2128 121),(R Z7126 u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3000 57)⟩,⟨⟨(R Z436 u74 74),Z4618,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R Z1340 u74 74),Z6078,(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R u46 (R u42 Z2360 42) 46),Z7486,(R u46 (R u42 Z2360 42) 46),(R u46 (R u42 Z2360 42) 46)⟩,Z3352⟩,⟨⟨(R u79 Z740 79),(R (R Z5261 u103 103) u112 112),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R Z1548 u96 96),Z6426,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2661,Z7754,Z2661,Z2661⟩,Z3594⟩,⟨⟨(R u4 Z973 4),(R Z5552 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1860 68),Z6791,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2809 53),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4138 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1023,(R (R (R Z5606 u32 32) u96 96) u103 103),Z1023,Z1023⟩,⟨Z1947,Z6914,Z1947,Z1947⟩,Z2895⟩,⟨⟨(R Z254 u14 14),(R (R Z4446 u32 32) u96 96),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1195,(R Z5800 u112 112),Z1195,Z1195⟩,⟨Z2220,Z7242,Z2220,Z2220⟩,Z3076⟩,⟨⟨(R u4 Z563 4),(R Z5077 u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1394,(R (R Z6168 u64 64) u74 74),Z1394,Z1394⟩,⟨(R (R Z2448 u103 103) u112 112),Z7582,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,Z3424⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z5350 u32 32) u96 96),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u65 Z1692 65),Z6526,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2718 u124 124),(R Z7822 u64 64),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4260,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1076,(R (R Z5631 u32 32) u96 96),Z1076,Z1076⟩,⟨Z2001,(R Z7008 u64 64),Z2001,Z2001⟩,(R u57 Z2927 57)⟩,⟨⟨(R u4 Z339 4),Z4478,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1239 57),(R Z5872 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u42 Z2245 42),(R Z7369 u64 64),(R u42 Z2245 42),(R u42 Z2245 42)⟩,(R Z3208 u110 110)⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R (R Z5126 u32 32) u96 96),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1447,Z6266,Z1447,Z1447⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7651 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3493⟩,⟨⟨Z888,(R (R Z5442 u32 32) u96 96),Z888,Z888⟩,⟨Z1765,Z6622,Z1765,Z1765⟩,(R u117 Z2747 117),Z3787⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4336,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1125,(R (R (R Z5647 u32 32) u96 96) u124 124),Z1125,Z1125⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z7079 u74 74),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u68 Z377 68),(R Z4550 u103 103),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1302,Z6022,Z1302,Z1302⟩,⟨(R Z2342 u110 110),Z7462,(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R Z5238 u32 32) u96 96),(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨Z1518,Z6366,Z1518,Z1518⟩,⟨Z2610,(R Z7696 u64 64),Z2610,Z2610⟩,Z3570⟩,⟨⟨Z942,(R (R Z5513 u32 32) u96 96),Z942,Z942⟩,⟨(R u4 Z1828 4),(R Z6710 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2781 117),Z3837⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4418,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1161,(R Z5691 u112 112),Z1161,Z1161⟩,⟨(R u46 (R u42 Z2141 42) 46),(R (R Z7151 u64 64) u74 74),(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,(R u57 Z3010 57)⟩,⟨⟨(R Z515 u15 15),Z4644,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1347,(R Z6098 u64 64),Z1347,Z1347⟩,⟨Z2402,Z7502,Z2402,Z2402⟩,Z3359⟩,⟨⟨(R u79 Z744 79),Z5315,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1568,Z6462,Z1568,Z1568⟩,⟨Z2667,(R Z7781 u64 64),Z2667,Z2667⟩,Z3620⟩,⟨⟨(R u4 Z982 4),(R (R Z5589 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1871,(R Z6805 u64 64),Z1871,Z1871⟩,(R u53 Z2819 53),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4196,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1041 53),(R (R Z5619 u32 32) u96 96),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1971 u110 110),Z6940,(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z2903⟩,⟨⟨(R u78 Z274 78),(R (R Z4454 u32 32) u96 96),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R Z1206 u32 32),Z5809,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2225,(R Z7264 u64 64),Z2225,Z2225⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z581 68),(R (R Z5089 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1409,Z6182,Z1409,Z1409⟩,⟨Z2459,Z7599,Z2459,Z2459⟩,Z3430⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z5408,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1706,Z6546,Z1706,Z1706⟩,⟨(R u53 Z2729 53),Z7834,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4272 u103 103),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1090,(R (R (R (R Z5635 u32 32) u96 96) u112 112) u124 124),Z1090,Z1090⟩,⟨Z2036,(R Z7026 u64 64),Z2036,Z2036⟩,(R u121 Z2933 121)⟩,⟨⟨(R u4 Z346 4),(R Z4502 u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1268 121),Z5962,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2259,Z7405,Z2259,Z2259⟩,(R Z3233 u64 64)⟩,⟨⟨(R u78 Z634 78),(R Z5140 u103 103),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1472,Z6298,Z1472,Z1472⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7666 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3501⟩,⟨⟨Z911,Z5476,Z911,Z911⟩,⟨Z1788,Z6642,Z1788,Z1788⟩,(R u117 Z2752 117),Z3799⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4354,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1129,(R (R (R Z5651 u32 32) u96 96) u124 124),Z1129,Z1129⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z7090 u74 74),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u1 Z389 1),(R Z4596 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1316,Z6042,Z1316,Z1316⟩,⟨Z2347,(R Z7473 u64 64),Z2347,Z2347⟩,Z3317⟩,⟨⟨(R u79 Z732 79),(R (R Z5242 u32 32) u96 96),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1533,Z6381,Z1533,Z1533⟩,⟨Z2634,(R Z7717 u64 64),Z2634,Z2634⟩,Z3577⟩,⟨⟨Z958,(R (R Z5517 u32 32) u96 96),Z958,Z958⟩,⟨(R u4 Z1837 4),(R Z6730 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2785 117),Z3854⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z4426 u32 32) u96 96) u103 103),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1167,(R Z5723 u103 103),Z1167,Z1167⟩,⟨(R u46 (R u42 Z2154 42) 46),(R Z7164 u74 74),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u79 Z526 79),(R Z4670 u112 112),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1363,(R Z6110 u74 74),Z1363,Z1363⟩,⟨Z2407,(R Z7511 u64 64),Z2407,Z2407⟩,Z3380⟩,⟨⟨(R u79 Z748 79),(R Z5324 u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1592,Z6486,Z1592,Z1592⟩,⟨Z2680,Z7794,Z2680,Z2680⟩,Z3647⟩,⟨⟨(R u4 Z989 4),(R (R Z5593 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1903 117),(R Z6838 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2833 117),Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23025 ok23025)
