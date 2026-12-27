import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s20132 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 927828389891653660) (lf 90117) (lf 90117)) (node (lf 99517145063587) (lf 1022420478901846028) (lf 99517145063587) (lf 99517145063587)) (node (lf 7047028805) (lf 6936768496512700645414) (lf 7047028805) (lf 7047028805)) (lf 1958063)) (node (node (lf 13624254603) (lf 139648580960286) (lf 13624254603) (lf 13624254603)) (node (lf 90673421238057828838834188) (lf 1022435873809694758) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 14027432081) (lf 8523800663)) (node (node (lf 10134659219) (lf 13825065014) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 7010510422517748121612) (lf 31339638464533) (lf 31339638464533)) (lf 8389353549) (lf 3211535)) (node (node (lf 119859250970762) (lf 138553766936676) (lf 119859250970762) (lf 119859250970762)) (node (lf 139100906021037) (lf 6936768486617095995412) (lf 139100906021037) (lf 139100906021037)) (lf 131407277777095) (lf 3539291))) (node (node (node (lf 1597579) (lf 13690830876) (lf 1597579) (lf 1597579)) (node (lf 96218610196643) (lf 1022405086275698708) (lf 96218610196643) (lf 96218610196643)) (node (lf 14698520779) (lf 855785090578890808) (lf 14698520779) (lf 14698520779)) (lf 1908945)) (node (node (lf 774698310208405636) (lf 113261241024556) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709976289488486540) (lf 124806918553656) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 5704818709) (lf 16712130793)) (node (node (lf 810731505810817156) (lf 112162668904506) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857884217955877012) (lf 666610816484802574) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 53332690001999) (lf 3178785)) (node (node (lf 34636831121423) (lf 963882476886474828) (lf 34636831121423) (lf 34636831121423)) (node (lf 69823216607263) (lf 792716004097916950) (lf 69823216607263) (lf 69823216607263)) (lf 136904835916005) (lf 3408249))) (node (node (node (lf 581639) (lf 1117004865827602460) (lf 581639) (lf 581639)) (node (lf 7046766629) (lf 1022424877619511318) (lf 7046766629) (lf 7046766629)) (node (lf 114912724033677) (lf 972891875030270032) (lf 114912724033677) (lf 114912724033677)) (lf 2023635)) (node (node (lf 113811198828687) (lf 11677728814) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015105904783) (lf 124807858077766) (lf 105015105904783) (lf 105015105904783)) (lf 9076770979996205891734) (lf 2089211)) (node (node (lf 1253401) (lf 13825114190) (lf 1253401) (lf 1253401)) (node (lf 136901614280857) (lf 6936723447322287325198) (lf 136901614280857) (lf 136901614280857)) (lf 6510338137) (lf 3178801)) (node (node (lf 12819095695) (lf 1026938369496236116) (lf 12819095695) (lf 12819095695)) (node (lf 55531042054213) (lf 7010555469509138186272) (lf 55531042054213) (lf 55531042054213)) (lf 1941731) (lf 113258757996572))) (node (node (node (lf 1187973) (lf 126450683084828) (lf 1187973) (lf 1187973)) (node (lf 3959808043) (lf 1022435873407041568) (lf 3959808043) (lf 3959808043)) (lf 131405666967695) (lf 8389566517)) (node (node (lf 5436219409) (lf 112162266251316) (lf 5436219409) (lf 5436219409)) (node (lf 11879702697) (lf 6789068428839538032652) (lf 11879702697) (lf 11879702697)) (lf 136354006221000) (lf 2089213)) (node (node (lf 12416393365) (lf 119861129461846) (lf 12416393365) (lf 12416393365)) (node (lf 12819325099) (lf 972855591146553358) (lf 12819325099) (lf 12819325099)) (lf 1859747) (lf 3350935)) (node (node (lf 1335331) (lf 9298194958719975735382) (lf 1335331) (lf 1335331)) (node (lf 118211393167559) (lf 7674701306558673305632) (lf 118211393167559) (lf 118211393167559)) (lf 1941677) (lf 15301927012)))) (node (node (node (node (lf 155659) (lf 11677319196) (lf 155659) (lf 155659)) (node (lf 125906229502117) (lf 1022431474018287628) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512069) (lf 7010609516003201613862) (lf 13490512069) (lf 13490512069)) (lf 17114718415)) (node (node (lf 1400971) (lf 8412643126002923978782) (lf 1400971) (lf 1400971)) (node (lf 95119232770189) (lf 1130507971886301232) (lf 95119232770189) (lf 95119232770189)) (lf 6107603027) (lf 7986667575)) (node (node (lf 1237139) (lf 786486) (lf 1237139) (lf 1237139)) (node (lf 103916265447603) (lf 6936804511016068513804) (lf 103916265447603) (lf 103916265447603)) (lf 6510256157) (lf 3178773)) (node (node (lf 2214830101) (lf 139653412798566) (lf 2214830101) (lf 2214830101)) (node (lf 138551150198956) (lf 828743701605318676) (lf 138551150198956) (lf 138551150198956)) (lf 9076870068535266394278) (lf 3359079))) (node (node (node (lf 7158066364012550996100) (lf 14630469660) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 783718705347707014) (lf 1022420479438716948) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13893197963) (lf 7231979464182001549372) (lf 13893197963) (lf 13893197963)) (lf 1071986469257216176)) (node (node (lf 918828891648401540) (lf 125355869110316) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 34637904994343) (lf 1022431477239513148) (lf 34637904994343) (lf 34637904994343)) (lf 52232775720983) (lf 16712114393)) (node (node (lf 84022336846697872777953286) (lf 126456320278586) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638441930775) (lf 6789077437138304417806) (lf 34638441930775) (lf 34638441930775)) (lf 53332689936415) (lf 3178789)) (node (node (lf 52228882882575) (lf 9298276018015710412876) (lf 52228882882575) (lf 52228882882575)) (node (lf 140200551768223) (lf 7010609507207108591638) (lf 140200551768223) (lf 140200551768223)) (lf 16712016073) (lf 3219847))) (node (node (node (lf 1630343) (lf 1035941170838618140) (lf 1630343) (lf 1630343)) (node (lf 11342766245) (lf 124804636852246) (lf 11342766245) (lf 11342766245)) (lf 8707800064226900869260) (lf 2056371)) (node (node (lf 7600842271574581174406) (lf 8486430111093989425198) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8781505959783715651750) (lf 1044959922079203408) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 53332287348821) (lf 14020088513050675347516)) (node (node (lf 5972893719) (lf 126457662455886) (lf 5972893719) (lf 5972893719)) (node (lf 136351858360472) (lf 7969786151448175050766) (lf 136351858360472) (lf 136351858360472)) (lf 53332690018337) (lf 3309873)) (node (node (lf 10625473221738958618640) (lf 125351037239380) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 125907840311491) (lf 6936804522011184791584) (lf 125907840311491) (lf 125907840311491)) (lf 1958091) (lf 95661135872005))) (node (node (node (lf 1253521) (lf 1135043453861691420) (lf 1253521) (lf 1253521)) (node (lf 11611234443) (lf 1022418281489170468) (lf 11611234443) (lf 11611234443)) (lf 1071971074416656526) (lf 16712114405)) (node (node (lf 14026940559) (lf 12080382004) (lf 14026940559) (lf 14026940559)) (node (lf 797232803100295312) (lf 8559955859918876213260) (lf 797232803100295312) (lf 797232803100295312)) (lf 1117012018962432152) (lf 3514795)) (node (node (lf 14564139161) (lf 139652339056726) (lf 14564139161) (lf 14564139161)) (node (lf 33539064504365) (lf 675621314274443284) (lf 33539064504365) (lf 33539064504365)) (lf 107598678076773038304280644) (lf 3211591)) (node (node (lf 12013838499) (lf 9298276025712291807322) (lf 12013838499) (lf 12013838499)) (node (lf 7896134315035445444742) (lf 7674728328156437577760) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16980484301) (lf 117656804573268)))) (node (node (node (node (lf 548899) (lf 98962489376796) (lf 548899) (lf 548899)) (node (lf 8412526040113556504708) (lf 1022405085873045518) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027399365) (lf 8560118009296671146032) (lf 14027399365) (lf 14027399365)) (lf 16040927441)) (node (node (lf 42333143965709) (lf 963857188119035934) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915728511117) (lf 1022435874480783408) (lf 103915728511117) (lf 103915728511117)) (lf 14430134419) (lf 17114783975)) (node (node (lf 1728659) (lf 16912449590) (lf 1728659) (lf 1728659)) (node (lf 103916265447573) (lf 846753702068322316) (lf 103916265447573) (lf 103916265447573)) (lf 8389304397) (lf 3293461)) (node (node (lf 33537050976269) (lf 927853679867445324) (lf 33537050976269) (lf 33537050976269)) (node (lf 34638576148511) (lf 8560136008302017871892) (lf 34638576148511) (lf 34638576148511)) (lf 66527500755045) (lf 3482023))) (node (node (node (lf 565253) (lf 16643981340) (lf 565253) (lf 565253)) (node (lf 1035923583015338118) (lf 1022435872601735188) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 855787289602146364) (lf 1679437) (lf 1679437)) (lf 111830139851395718072385586)) (node (node (lf 81604190059559036492267526) (lf 963864884700430380) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 91277957943849737030778894) (lf 1022435875420307518) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 103367511432038939215151174) (lf 16711884985)) (node (node (lf 118207768879251) (lf 102261024522298) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104730989123407855638) (lf 675618015739559950) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 52232909938719) (lf 3309861)) (node (node (lf 10805829783) (lf 9371909873022863589454) (lf 10805829783) (lf 10805829783)) (node (lf 139650795946142) (lf 855766398881218582) (lf 139650795946142) (lf 139650795946142)) (lf 892971) (lf 3383707))) (node (node (node (lf 335897) (lf 117653516222492) (lf 335897) (lf 335897)) (node (lf 11879653541) (lf 1022413883174158368) (lf 11879653541) (lf 11879653541)) (lf 1695823) (lf 9224480056518695862450)) (node (node (lf 2214731791) (lf 1116988373153349678) (lf 2214731791) (lf 2214731791)) (node (lf 8781505959233624260750) (lf 5460875833932270125068) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 66526963769429) (lf 14093884496544902529118)) (node (node (lf 3825475609) (lf 14362001492) (lf 3825475609) (lf 3825475609)) (node (lf 11585104751533025091634) (lf 828740403070435342) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 6510223393) (lf 3227961)) (node (node (lf 10625756950164884619280) (lf 1135043453861691476) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1026932878448541828) (lf 828750298675085344) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1663147) (lf 13825515598))) (node (node (node (lf 1646745) (lf 98966650126366) (lf 1646745) (lf 1646745)) (node (lf 12550758563) (lf 1022431475628900388) (lf 12550758563) (lf 12550758563)) (lf 53331750412365) (lf 16443547829)) (node (node (lf 11879587985) (lf 138550545711156) (lf 11879587985) (lf 11879587985)) (node (lf 12550840499) (lf 6493974566855176880140) (lf 12550840499) (lf 12550840499)) (lf 137453652033738) (lf 3260681)) (node (node (lf 12550660235) (lf 138553095848026) (lf 12550660235) (lf 12550660235)) (node (lf 68723570860077) (lf 7010483405318030360596) (lf 68723570860077) (lf 68723570860077)) (lf 9003074085041039229124) (lf 3490135)) (node (node (lf 8338730055520019054755) (lf 1022395190134030348) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489704943750) (lf 972865486751203360) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8523735143) (lf 1026938371845161046)))) (node (node (node (node (lf 1204359) (lf 442396) (lf 1204359) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 1022424877082640398) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638077641) (lf 855780692532379696) (lf 15638077641) (lf 15638077641)) (lf 1941737)) (node (node (lf 81000834017446539126980612) (lf 1144001175227203614) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304812884109) (lf 1130507972423172152) (lf 130304812884109) (lf 130304812884109)) (lf 48933972369429) (lf 66527500640313)) (node (node (lf 83418980732527781374738436) (lf 117654187327542) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 6936804533563976614036) (lf 5903624714399380570126) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 53332690034775) (lf 3277079)) (node (node (lf 1302559) (lf 1026932871938080844) (lf 1302559) (lf 1302559)) (node (lf 69823216705567) (lf 7010483406417541988374) (lf 69823216705567) (lf 69823216705567)) (lf 66527500738633) (lf 3506547))) (node (node (node (lf 1613957) (lf 981896874993221660) (lf 1613957) (lf 1613957)) (node (lf 3825541159) (lf 1022408384944848918) (lf 3825541159) (lf 3825541159)) (node (lf 5167947789) (lf 972880879913992252) (lf 5167947789) (lf 5167947789)) (lf 2007251)) (node (node (lf 96217938927759) (lf 981880382318624814) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524477583) (lf 124807723860036) (lf 97318524477583) (lf 97318524477583)) (lf 135804250415255) (lf 1040507)) (node (node (lf 7895918115861830975622) (lf 119860458373196) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 94300641405253634983526424) (lf 7010483402019495477262) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 69825364418639) (lf 3260711)) (node (node (lf 105014166282391) (lf 1035941170838765646) (lf 105014166282391) (lf 105014166282391)) (node (lf 13624729795) (lf 7010510433512864399392) (lf 13624729795) (lf 13624729795)) (lf 811083) (lf 3539327))) (node (node (node (lf 1187975) (lf 126450682986524) (lf 1187975) (lf 1187975)) (node (lf 15637815465) (lf 1130507970812559392) (lf 15637815465) (lf 15637815465)) (lf 114912858300615) (lf 8121131093)) (node (node (lf 3288473613) (lf 12080037940) (lf 3288473613) (lf 3288473613)) (node (lf 1369121227842846736) (lf 7010402336126691033100) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 103972048137830297584074776) (lf 17114783935)) (node (node (lf 10805780631) (lf 15435874388) (lf 10805780631) (lf 10805780631)) (node (lf 12819341499) (lf 7969849201842958352398) (lf 12819341499) (lf 12819341499)) (lf 843875) (lf 3391803)) (node (node (lf 10805821592) (lf 1135024762163822678) (lf 10805821592) (lf 10805821592)) (node (lf 56630687948871) (lf 846764697184600096) (lf 56630687948871) (lf 56630687948871)) (lf 7315497005) (lf 786437))) (node (node (node (lf 1006739467) (lf 10603888670) (lf 1006739467) (lf 1006739467)) (node (lf 26941055082509) (lf 1130507971215212582) (lf 26941055082509) (lf 26941055082509)) (lf 114912858316945) (lf 8121147495)) (node (node (lf 1204243) (lf 1026919677798547508) (lf 1204243) (lf 1204243)) (node (lf 837768498751226002) (lf 7674566187574735667212) (lf 837768498751226002) (lf 837768498751226002)) (lf 6510305309) (lf 3244301)) (node (node (lf 14698373259) (lf 16643981408) (lf 14698373259) (lf 14698373259)) (node (lf 68723570810909) (lf 8560009907512451268628) (lf 68723570810909) (lf 68723570810909)) (lf 1892455) (lf 3293529)) (node (node (lf 88255274378863047984037892) (lf 1022407284762116108) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973286983) (lf 8560118002699601379364) (lf 5973286983) (lf 5973286983)) (lf 8523735087) (lf 1135024762163740677))))) (node (node (node (node (node (lf 155653) (lf 1134993975837704220) (lf 155653) (lf 155653)) (node (lf 99517413499043) (lf 1022421578413490188) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973352521) (lf 792724800190939174) (lf 5973352521) (lf 5973352521)) (lf 17114718439)) (node (node (lf 1171595) (lf 7896134291938117009438) (lf 1171595) (lf 1171595)) (node (lf 103915728511147) (lf 124805710594086) (lf 103915728511147) (lf 103915728511147)) (lf 941365585509941392) (lf 8523800631)) (node (node (lf 1220755) (lf 688182) (lf 1220755) (lf 1220755)) (node (lf 33538661720085) (lf 6936768482219049484300) (lf 33538661720085) (lf 33538661720085)) (lf 8389353501) (lf 3244303)) (node (node (lf 119859250872458) (lf 139653278580836) (lf 119859250872458) (lf 119859250872458)) (node (lf 139100905971885) (lf 7010555462912068419604) (lf 139100905971885) (lf 139100905971885)) (lf 135805324288199) (lf 3318163))) (node (node (node (lf 1335443) (lf 13825064988) (lf 1335443) (lf 1335443)) (node (lf 127004935774371) (lf 1022407285298987028) (lf 127004935774371) (lf 127004935774371)) (node (lf 13758980235) (lf 7969930289725995352120) (lf 13758980235) (lf 13758980235)) (lf 1908913)) (node (node (lf 918813498284261508) (lf 11543412780) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8707709974640019669132) (lf 101163324915768) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1761367) (lf 16712130777)) (node (node (lf 98966046916740) (lf 12482936890) (lf 98966046916740) (lf 98966046916740)) (node (lf 9002857885867424645268) (lf 5903633721598635327502) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 69825498701911) (lf 3211553)) (node (node (lf 52229017165839) (lf 9150548943038434689100) (lf 52229017165839) (lf 52229017165839)) (node (lf 105015911243935) (lf 6936804516513626652694) (lf 105015911243935) (lf 105015911243935)) (lf 16712016103) (lf 3424633))) (node (node (node (lf 1171591) (lf 1135019264605519900) (lf 1171591) (lf 1171591)) (node (lf 3825606697) (lf 1022425977131155478) (lf 3825606697) (lf 3825606697)) (lf 130306155323533) (lf 2023603)) (node (node (lf 6420178585566483398790) (lf 138550143057966) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015105872015) (lf 1044959921408114758) (lf 105015105872015) (lf 105015105872015)) (lf 1108004270018969750) (lf 2056411)) (node (node (lf 1677910037) (lf 117661569302606) (lf 1677910037) (lf 1677910037)) (node (lf 101716906541208) (lf 747675609777618958) (lf 101716906541208) (lf 101716906541208)) (lf 6510338129) (lf 3211569)) (node (node (lf 105014031999119) (lf 1035945568885194836) (lf 105014031999119) (lf 105014031999119)) (node (lf 55531042086981) (lf 7674638256163890004000) (lf 55531042086981) (lf 55531042086981)) (lf 1941707) (lf 125353386082332))) (node (node (node (lf 1253509) (lf 138546787385372) (lf 1253509) (lf 1253509)) (node (lf 11745468587) (lf 124805307940896) (lf 11745468587) (lf 11745468587)) (lf 1071971074416656582) (lf 7852564565)) (node (node (lf 9731956877) (lf 113261777895476) (lf 9731956877) (lf 9731956877)) (node (lf 11879702673) (lf 6936642381429482881036) (lf 11879702673) (lf 11879702673)) (lf 119311374549144) (lf 2089209)) (node (node (lf 14563877013) (lf 14362083414) (lf 14563877013) (lf 14563877013)) (node (lf 12550824107) (lf 5903633724897170210836) (lf 12550824107) (lf 12550824107)) (lf 1876069) (lf 3547567)) (node (node (lf 2617548835) (lf 9298276023513268551766) (lf 2617548835) (lf 2617548835)) (node (lf 118211393151171) (lf 7969849211738563002400) (lf 118211393151171) (lf 118211393151171)) (lf 16980484325) (lf 15435874309)))) (node (node (node (node (lf 286731) (lf 98959670804508) (lf 286731) (lf 286731)) (node (lf 6641602578041397330052) (lf 1022435872064864268) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027399367) (lf 7674701309857208188966) (lf 14027399367) (lf 14027399367)) (lf 17114718383)) (node (node (lf 1663115) (lf 8486430102297896402974) (lf 1663115) (lf 1663115)) (node (lf 103915460059277) (lf 1022424879364341808) (lf 103915460059277) (lf 103915460059277)) (lf 6107619411) (lf 17114800375)) (node (node (lf 12013723795) (lf 15301640246) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740181) (lf 828739303558807564) (lf 101716973740181) (lf 101716973740181)) (lf 8389402701) (lf 3195157)) (node (node (lf 33537319477261) (lf 138555109113976) (lf 33537319477261) (lf 33537319477261)) (node (lf 138551150149804) (lf 7010609506107596963860) (lf 138551150149804) (lf 138551150149804)) (lf 9076843046387410583718) (lf 3424615))) (node (node (node (lf 106501) (lf 786460) (lf 106501) (lf 106501)) (node (lf 8486285992611741450374) (lf 1022424877485293588) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698504387) (lf 7305766440476973973564) (lf 14698504387) (lf 14698504387)) (lf 974947)) (node (node (lf 1171471) (lf 138550008840236) (lf 1171471) (lf 1171471)) (node (lf 26941189316623) (lf 1022424880303865918) (lf 26941189316623) (lf 26941189316623)) (lf 48934106488855) (lf 16712114361)) (node (node (lf 84023517438318590189256710) (lf 136351925076026) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339772698647) (lf 6936651389728249266190) (lf 31339772698647) (lf 31339772698647)) (lf 69825498701855) (lf 3195173)) (node (node (lf 52231030431767) (lf 8043744299713359953998) (lf 52231030431767) (lf 52231030431767)) (node (lf 105015844126878) (lf 846759199626461206) (lf 105015844126878) (lf 105015844126878)) (lf 16712016041) (lf 3375485))) (node (node (node (lf 204817) (lf 1117005965339246620) (lf 204817) (lf 204817)) (node (lf 11879653543) (lf 1044959918186889238) (lf 11879653543) (lf 11879653543)) (lf 1062963875027697804) (lf 1859795)) (node (node (lf 7600842271574514024582) (lf 9371873826633658515502) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8781442908838841073806) (lf 124809066037336) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 66526426882133) (lf 16980549821)) (node (node (lf 2214797333) (lf 136353267253326) (lf 2214797333) (lf 2214797333)) (node (lf 1116994424494424216) (lf 792711606051405838) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 53332689952801) (lf 3424565)) (node (node (lf 87046200935750735069642768) (lf 126450683084884) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 918844288368394372) (lf 7010591498306157215776) (lf 918844288368394372) (lf 918844288368394372)) (lf 1958059) (lf 11678048302))) (node (node (node (lf 1384593) (lf 6641602572536254922782) (lf 1384593) (lf 1384593)) (node (lf 11745452195) (lf 1022420480512458788) (lf 11745452195) (lf 11745452195)) (lf 1071971074416623758) (lf 16712114357)) (node (node (lf 10805715085) (lf 125356405981236) (lf 10805715085) (lf 10805715085)) (node (lf 3691421747) (lf 5903633720499123699724) (lf 3691421747) (lf 3691421747)) (lf 136354006106264) (lf 3178761)) (node (node (lf 7969822190145161576596) (lf 14630518874) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33539064504349) (lf 6493974571253223391252) (lf 33539064504349) (lf 33539064504349)) (lf 134705812644037) (lf 3260743)) (node (node (lf 11476983971) (lf 1135032458745249888) (lf 11476983971) (lf 11476983971)) (node (lf 8486430125394151096454) (lf 7969876233336327274528) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16980484269) (lf 136348502523988)))) (node (node (node (node (lf 1138821) (lf 1026919677798285340) (lf 1138821) (lf 1138821)) (node (lf 8412526040113757855876) (lf 1022408384407977998) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14564270277) (lf 7010609521500759752752) (lf 14564270277) (lf 14564270277)) (lf 1958097)) (node (node (lf 42334217805837) (lf 9371909846634584522782) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304812916909) (lf 124806381682736) (lf 130304812916909) (lf 130304812916909)) (lf 14698569923) (lf 17114783959)) (node (node (lf 1220629) (lf 17046683702) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 8560136003903971360780) (lf 101716973625493) (lf 101716973625493)) (lf 5704884253) (lf 3162391)) (node (node (lf 1946329101) (lf 963882476215369804) (lf 1946329101) (lf 1946329101)) (node (lf 69823216705591) (lf 6493974572352735019030) (lf 69823216705591) (lf 69823216705591)) (lf 57731273498697) (lf 3359091))) (node (node (node (lf 1155205) (lf 16912449564) (lf 1155205) (lf 1155205)) (node (lf 1384489) (lf 124804502634516) (lf 1384489) (lf 1384489)) (node (lf 5436448837) (lf 8560145037491505184828) (lf 5436448837) (lf 5436448837)) (lf 2023669)) (node (node (lf 81605370651179753903570950) (lf 1135001672419639340) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 97318524510375) (lf 1022425980218163268) (lf 97318524510375) (lf 97318524510375)) (lf 119311441748167) (lf 136904835801273)) (node (node (lf 118208171548823) (lf 1135009369001033786) (lf 118208171548823) (lf 118208171548823)) (node (lf 1515577) (lf 6493974567954688507918) (lf 1515577) (lf 1515577)) (lf 69825364451407) (lf 3162407)) (node (node (lf 10805829775) (lf 981897974907617358) (lf 10805829775) (lf 10805829775)) (node (lf 4765294659) (lf 936831192174034966) (lf 4765294659) (lf 4765294659)) (lf 909411) (lf 3408255))) (node (node (node (lf 598041) (lf 119852807913500) (lf 598041) (lf 598041)) (node (lf 12416524453) (lf 1022418281220735008) (lf 12416524453) (lf 12416524453)) (lf 44535523106831) (lf 2007157)) (node (node (lf 3288473615) (lf 1135002771931267118) (lf 3288473615) (lf 3288473615)) (node (lf 1450033) (lf 5903597691702104670220) (lf 1450033) (lf 1450033)) (lf 66526426865737) (lf 14093884496544902529086)) (node (node (lf 5972959257) (lf 14630469716) (lf 5972959257) (lf 5972959257)) (node (lf 11585104751533025091626) (lf 7010609502809062080526) (lf 11585104751533025091626) (lf 11585104751533025091626)) (lf 53332287299617) (lf 3277113)) (node (node (lf 10625756950164750401552) (lf 1144050653250650196) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1026932878649892996) (lf 7010609512704666730528) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 9224444023323630321834) (lf 13825531982))) (node (node (node (lf 1646761) (lf 10603642910) (lf 1646761) (lf 1646761)) (node (lf 12550758539) (lf 1022435873675477028) (lf 12550758539) (lf 12550758539)) (lf 12396644407632502259728) (lf 1135043461982748852)) (node (node (lf 14027071633) (lf 139650057355316) (lf 14027071633) (lf 14027071633)) (node (lf 12148170915) (lf 6789122472035066576908) (lf 12148170915) (lf 12148170915)) (lf 6510305365) (lf 3293449)) (node (node (lf 14698143883) (lf 139652607492186) (lf 14698143883) (lf 14698143883)) (node (lf 68723570860061) (lf 7231844334202947633172) (lf 68723570860061) (lf 68723570860061)) (lf 9003074085041039229092) (lf 3178841)) (node (node (lf 1351717) (lf 1022398488668962828) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 1044923081460269088) (lf 1646665) (lf 1646665)) (lf 7449927759) (lf 1035945570965700694)))) (node (node (node (node (lf 1335431) (lf 138546787041308) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 1022431474152505358) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638143177) (lf 846777891324133432) (lf 15638143177) (lf 15638143177)) (lf 1941713)) (node (node (lf 81000834017453136398098436) (lf 98967589650476) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 6936768500368374268044) (lf 1022424879901212728) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 5973385285) (lf 13872496543863466164312)) (node (node (lf 83418980840616371656237060) (lf 1035945568885194806) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9002857885867424759972) (lf 6124985643284297842702) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 53332690034767) (lf 3293463)) (node (node (lf 18144022421519) (lf 1035940071327039564) (lf 18144022421519) (lf 18144022421519)) (node (lf 34638307647519) (lf 7674566193072293806102) (lf 34638307647519) (lf 34638307647519)) (lf 13282196222757367775272) (lf 3539315))) (node (node (node (lf 122887) (lf 112156629106716) (lf 122887) (lf 122887)) (node (lf 7046766631) (lf 1022413882503069718) (lf 7046766631) (lf 7046766631)) (node (lf 114912724082885) (lf 7969930293024530235454) (lf 114912724082885) (lf 114912724082885)) (lf 2007219)) (node (node (lf 113810124972175) (lf 102266258800686) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015240155279) (lf 1044959921273897028) (lf 105015240155279) (lf 105015240155279)) (lf 1108004270019068102) (lf 1007707)) (node (node (lf 963853893275631750) (lf 13690994764) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11511308765289750265880) (lf 7674566188674247294990) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 52232641437727) (lf 3309863)) (node (node (lf 105014166282383) (lf 1135020364117311566) (lf 105014166282383) (lf 105014166282383)) (node (lf 14161600707) (lf 7969741125347505913888) (lf 14161600707) (lf 14161600707)) (lf 811051) (lf 98959536390151))) (node (node (node (lf 1253511) (lf 117654187327516) (lf 1253511) (lf 1253511)) (node (lf 15637881001) (lf 1022424878290599968) (lf 15637881001) (lf 15637881001)) (lf 114912858300559) (lf 8121131061)) (node (node (lf 5435957261) (lf 918833285130797108) (lf 5435957261) (lf 5435957261)) (node (lf 1369121227708629008) (lf 7674485122781442850828) (lf 1369121227708629008) (lf 1369121227708629008)) (lf 103972048137830297449857048) (lf 17114718399)) (node (node (lf 12416393367) (lf 16643981396) (lf 12416393367) (lf 12416393367)) (node (lf 12685107379) (lf 855762000834707470) (lf 12685107379) (lf 12685107379)) (lf 1876195) (lf 3440955)) (node (node (lf 10805821584) (lf 1144031961552781398) (lf 10805821584) (lf 10805821584)) (node (lf 98530627489893313900199942) (lf 8560136014899087638560) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1941733) (lf 1089632))) (node (node (node (lf 9597722763) (lf 119857371365406) (lf 9597722763) (lf 9597722763)) (node (lf 33538393350157) (lf 1022424878693253158) (lf 33538393350157) (lf 33538393350157)) (lf 14027448521) (lf 8121147479)) (node (node (lf 1543675923) (lf 1135006070466150452) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 720652912501719052) (lf 1482805) (lf 1482805)) (lf 6107603021) (lf 3260685)) (node (node (lf 102265185779850) (lf 16912449632) (lf 102265185779850) (lf 102265185779850)) (node (lf 68723570745373) (lf 7231862348601457147924) (lf 68723570745373) (lf 68723570745373)) (lf 57731273252903) (lf 3391835)) (node (node (lf 88255274414891845003001860) (lf 1022408384273760268) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047028807) (lf 7010609514903689986084) (lf 7047028807) (lf 7047028807)) (lf 1958119) (lf 126452897726560))))) (node (node (node (node (node (lf 286725) (lf 810742494416699420) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 1022424876948422668) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047094345) (lf 8560081975002093977638) (lf 7047094345) (lf 7047094345)) (lf 16040911055)) (node (node (lf 11476787339) (lf 8043708244528061857822) (lf 11476787339) (lf 11476787339)) (node (lf 97318390292621) (lf 1044959919260631078) (lf 97318390292621) (lf 97318390292621)) (lf 1728595) (lf 7986798679)) (node (node (lf 12013707411) (lf 14362001462) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337380) (lf 7010555458514021908492) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 6510256205) (lf 3260687)) (node (node (lf 18143888187405) (lf 136354877866086) (lf 18143888187405) (lf 18143888187405)) (node (lf 103916332548268) (lf 6936804515414115024916) (lf 103916332548268) (lf 103916332548268)) (lf 128108608413863) (lf 3514795))) (node (node (node (lf 1597587) (lf 688156) (lf 1597587) (lf 1597587)) (node (lf 127005338443943) (lf 1022413882368851988) (lf 127005338443943) (lf 127005338443943)) (node (lf 13893198019) (lf 936849883871707192) (lf 13893198019) (lf 13893198019)) (lf 15638077617)) (node (node (lf 7527046280383705464964) (lf 119858310889516) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488437388) (lf 1044959920468590648) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 48934106587159) (lf 16712130745)) (node (node (lf 98966248267908) (lf 119859250413626) (lf 98966248267908) (lf 98966248267908)) (node (lf 31339772796951) (lf 6124994650483552600078) (lf 31339772796951) (lf 31339772796951)) (lf 53332690001951) (lf 3244321)) (node (node (lf 52231030448159) (lf 9298140910026889052236) (lf 52231030448159) (lf 52231030448159)) (node (lf 140200551866543) (lf 7010591492808599076886) (lf 140200551866543) (lf 140200551866543)) (lf 15638257833) (lf 3449251))) (node (node (node (lf 1237127) (lf 113256140750876) (lf 1237127) (lf 1237127)) (node (lf 7046832169) (lf 1022431474689376278) (lf 7046832169) (lf 7046832169)) (lf 1062963875027697860) (lf 2056419)) (node (node (lf 7600770206283894702214) (lf 139649654702126) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 131404458745999) (lf 1022435876628267088) (lf 131404458745999) (lf 131404458745999)) (lf 1108003719927611542) (lf 2056379)) (node (node (lf 2214797335) (lf 119860592590926) (lf 2214797335) (lf 2214797335)) (node (lf 136351858458792) (lf 6936768483318561112078) (lf 136351858458792) (lf 136351858458792)) (lf 6510338081) (lf 3244337)) (node (node (lf 855771900802154638) (lf 1135024762163740756) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 97926090784102505085681668) (lf 7969786161343779700768) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1941675) (lf 10604306462))) (node (node (node (lf 1384581) (lf 1135032458745249820) (lf 1384581) (lf 1384581)) (node (lf 11611234467) (lf 1044959918857977888) (lf 11611234467) (lf 11611234467)) (lf 936862535504150670) (lf 7852433461)) (node (node (lf 10805715087) (lf 12080283700) (lf 10805715087) (lf 10805715087)) (node (lf 11879686313) (lf 7010429357724455305228) (lf 11879686313) (lf 11879686313)) (lf 136354006220952) (lf 2072825)) (node (node (lf 12416458905) (lf 136353804124246) (lf 12416458905) (lf 12416458905)) (node (lf 9224227824150620029098) (lf 6936651393026784149524) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 64328477483077) (lf 3195205)) (node (node (lf 11208532131) (lf 1135026961187078234) (lf 11208532131) (lf 11208532131)) (node (lf 127007486173379) (lf 855771896439357472) (lf 127007486173379) (lf 127007486173379)) (lf 15906676941) (lf 16912539772)))) (node (node (node (node (lf 548875) (lf 12080021532) (lf 548875) (lf 548875)) (node (lf 8412490009117514285188) (lf 124803965763596) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14564270279) (lf 7969849215037097885734) (lf 14564270279) (lf 14564270279)) (lf 16040714415)) (node (node (lf 1155085) (lf 9371873817837565493278) (lf 1155085) (lf 1155085)) (node (lf 103915728511141) (lf 1022425978875985968) (lf 103915728511141) (lf 103915728511141)) (lf 14698602707) (lf 16712130791)) (node (node (lf 14161207443) (lf 15435874358) (lf 14161207443) (lf 14161207443)) (node (lf 99517816152213) (lf 7010609501709550452748) (lf 99517816152213) (lf 99517816152213)) (lf 6510190621) (lf 3227925)) (node (node (lf 2214830093) (lf 139654620758136) (lf 2214830093) (lf 2214830093)) (node (lf 1564735) (lf 7969840197942238478356) (lf 1564735) (lf 1564735)) (lf 9076870067985174806694) (lf 3309929))) (node (node (node (lf 172037) (lf 15301640220) (lf 172037) (lf 172037)) (node (lf 1035920284480454790) (lf 1022425976996937748) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14698504331) (lf 7674701321951836094524) (lf 14698504331) (lf 14698504331)) (lf 974899)) (node (node (lf 25840603766799) (lf 139649520484396) (lf 25840603766799) (lf 25840603766799)) (node (lf 34637904994319) (lf 1022431477373730878) (lf 34637904994319) (lf 34637904994319)) (lf 47834326425623) (lf 16712016089)) (node (node (lf 84023517546404981246148614) (lf 138550948364346) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638307581975) (lf 7010438366023221690382) (lf 34638307581975) (lf 34638307581975)) (lf 52232909938767) (lf 3227941)) (node (node (lf 52231030431759) (lf 963883576398102606) (lf 52231030431759) (lf 52231030431759)) (node (lf 139650796044462) (lf 7674701301061115166742) (lf 139650796044462) (lf 139650796044462)) (lf 9150634525732254580904) (lf 3416479))) (node (node (node (lf 335889) (lf 1135020364117164060) (lf 335889) (lf 335889)) (node (lf 12416524455) (lf 1022407286104293408) (lf 12416524455) (lf 12416524455)) (lf 1062962225558880396) (lf 1859763)) (node (node (lf 1187857) (lf 963865984212058158) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715651726) (lf 1044959922616074328) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 66526963769431) (lf 1139548161054703804)) (node (node (lf 3825410069) (lf 138552290541646) (lf 3825410069) (lf 3825410069)) (node (lf 1531963) (lf 6936804512115580141582) (lf 1531963) (lf 1531963)) (lf 6510288977) (lf 3424567)) (node (node (lf 10625756950164884652056) (lf 138546787385428) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8412634141899923931268) (lf 7674674284960909033504) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1859787) (lf 12483354682))) (node (node (node (lf 1646737) (lf 783713200205316126) (lf 1646737) (lf 1646737)) (node (lf 12550791339) (lf 1022424878559035428) (lf 12550791339) (lf 12550791339)) (lf 1071970524325265550) (lf 16980549861)) (node (node (lf 11879456909) (lf 126455917625396) (lf 11879456909) (lf 11879456909)) (node (lf 3959857203) (lf 6936651388628737638412) (lf 3959857203) (lf 3959857203)) (lf 12765696389844703002698) (lf 3211529)) (node (node (lf 12550660243) (lf 126458467762266) (lf 12550660243) (lf 12550660243)) (node (lf 68723570860085) (lf 6789122476433113088020) (lf 68723570860085) (lf 68723570860085)) (lf 128108474179749) (lf 3342663)) (node (node (lf 12013854883) (lf 1144052852273938528) (lf 12013854883) (lf 12013854883)) (node (lf 8486466154191170060422) (lf 7969930276531855818784) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15906480301) (lf 981902375571374166)))) (node (node (node (node (lf 1204357) (lf 1035926877187244060) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 1022413881966198798) (lf 1368103) (lf 1368103)) (node (lf 15638012101) (lf 7674701315354766327856) (lf 15638012101) (lf 15638012101)) (lf 1958065)) (node (node (lf 80999653353768227677749252) (lf 981871586628550686) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915460010125) (lf 1044959919931719728) (lf 103915460010125) (lf 103915460010125)) (lf 14698569875) (lf 16577781975)) (node (node (lf 46732801187861) (lf 113256140750902) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025301) (lf 855760901323079692) (lf 134702591025301) (lf 134702591025301)) (lf 8389304349) (lf 3211543)) (node (node (lf 4093878293) (lf 981896874993287244) (lf 4093878293) (lf 4093878293)) (node (lf 34638576082975) (lf 6789122477532624715798) (lf 34638576082975) (lf 34638576082975)) (lf 57731273498665) (lf 3391859))) (node (node (node (lf 1220741) (lf 17046683676) (lf 1220741) (lf 1220741)) (node (lf 2751782949) (lf 1044959918052671508) (lf 2751782949) (lf 2751782949)) (node (lf 44535388872717) (lf 7969930291925018607676) (lf 44535388872717) (lf 44535388872717)) (lf 2056437)) (node (node (lf 81605370723237347941498886) (lf 98967723868206) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105015240155307) (lf 1022431477776384068) (lf 105015240155307) (lf 105015240155307)) (lf 135804250415303) (lf 9187586568371679461560)) (node (node (lf 118208171532435) (lf 113263388508236) (lf 118208171532435) (lf 118208171532435)) (node (lf 66524279136309) (lf 6789122473134578204686) (lf 66524279136309) (lf 66524279136309)) (lf 52232909873183) (lf 3211559)) (node (node (lf 12819112095) (lf 9298140911126400680014) (lf 12819112095) (lf 12819112095)) (node (lf 13356277955) (lf 972859989193064470) (lf 13356277955) (lf 13356277955)) (lf 909387) (lf 3441023))) (node (node (node (lf 598057) (lf 6443139100) (lf 598057) (lf 598057)) (node (lf 15637749925) (lf 1022420480244023328) (lf 15637749925) (lf 15637749925)) (lf 52232238784527) (lf 8389599349)) (node (node (lf 5435957263) (lf 1144009971320225838) (lf 5435957263) (lf 5435957263)) (node (lf 11215841098488869093392) (lf 6124958620587021942796) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 103971162662587912732344344) (lf 14093884496544902398014)) (node (node (lf 5973155865) (lf 786516) (lf 5973155865) (lf 5973155865)) (node (lf 11585104751532957909034) (lf 846754801579950094) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1859683) (lf 3309881)) (node (node (lf 88521290481808) (lf 981902372954128470) (lf 88521290481808) (lf 88521290481808)) (node (lf 1630279) (lf 7674692299359418548256) (lf 1630279) (lf 1630279)) (lf 8389501029) (lf 1089620))) (node (node (node (lf 7379454317793767374980) (lf 102265185058846) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 6862972516324592599178) (lf 1044959919126413348) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 12396644407632368042000) (lf 2023543)) (node (node (lf 14027202705) (lf 963869282075836468) (lf 14027202705) (lf 14027202705)) (node (lf 12148170899) (lf 6936696424625011425292) (lf 12148170899) (lf 12148170899)) (lf 6510305357) (lf 3326217)) (node (node (lf 14698373279) (lf 15301640288) (lf 14698373279) (lf 14698373279)) (node (lf 33538661785629) (lf 7969714097152671875092) (lf 33538661785629) (lf 33538661785629)) (lf 9003056068993060733092) (lf 3211609)) (node (node (lf 55528894341157) (lf 1022399588180606988) (lf 55528894341157) (lf 55528894341157)) (node (lf 4899528773) (lf 6789194542823244169252) (lf 4899528773) (lf 4899528773)) (lf 7449927727) (lf 1035945571099918422)))) (node (node (node (node (lf 1204363) (lf 139646432886812) (lf 1204363) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 124804099981326) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893214411) (lf 7674701319752812838968) (lf 13893214411) (lf 13893214411)) (lf 1941681)) (node (node (lf 112711552835723) (lf 94564442882092) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707709976289488486564) (lf 1022431476971077688) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5973385237) (lf 13872496543863466164280)) (node (node (lf 810731505810817156) (lf 138546787385398) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424759956) (lf 6493920524759159963662) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 69825498701915) (lf 3326231)) (node (node (lf 34636831121431) (lf 1117004865827668044) (lf 34636831121431) (lf 34636831121431)) (node (lf 69823216672815) (lf 7969714098252183502870) (lf 69823216672815) (lf 69823216672815)) (lf 13282196222757233557544) (lf 3252619))) (node (node (node (lf 188423) (lf 1026932871938015260) (lf 188423) (lf 188423)) (node (lf 3288670245) (lf 1022418280549646358) (lf 3288670245) (lf 3288670245)) (node (lf 114912724082829) (lf 936853182406590526) (lf 114912724082829) (lf 114912724082829)) (lf 2056439)) (node (node (lf 113811198713999) (lf 11677630510) (lf 113811198713999) (lf 113811198713999)) (node (lf 131404458762415) (lf 1022431477910601798) (lf 131404458762415) (lf 131404458762415)) (lf 972895731106496662) (lf 1007675)) (node (node (lf 963857191877664902) (lf 136353133035596) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 11511308765289616048152) (lf 7969714093854136991758) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 69825364418591) (lf 3375405)) (node (node (lf 10671546511) (lf 1144027563506270286) (lf 10671546511) (lf 10671546511)) (node (lf 14161633475) (lf 747685505382268960) (lf 14161633475) (lf 14161633475)) (lf 614443) (lf 1089564))) (node (node (node (lf 1384583) (lf 1135026961187029020) (lf 1384583) (lf 1384583)) (node (lf 1400875) (lf 1022425977802244128) (lf 1400875) (lf 1400875)) (lf 131405666967751) (lf 8389566565)) (node (node (lf 3288604689) (lf 98962489393204) (lf 3288604689) (lf 3288604689)) (node (lf 97318524526761) (lf 5903624713299868942348) (lf 97318524526761) (lf 97318524526761)) (lf 136903762043081) (lf 1148555360443678910)) (node (node (lf 14563877015) (lf 16912449620) (lf 14563877015) (lf 14563877015)) (node (lf 12685107371) (lf 7969930266636251168782) (lf 12685107371) (lf 12685107371)) (lf 1892579) (lf 3506491)) (node (node (lf 88521290481808) (lf 8486529212276024311894) (lf 88521290481808) (lf 88521290481808)) (node (lf 98531217821732469624815622) (lf 7231979448788838760480) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2072813) (lf 786439))) (node (node (node (lf 1155211) (lf 10603986974) (lf 1155211) (lf 1155211)) (node (lf 33538124849165) (lf 1022425978204897318) (lf 33538124849165) (lf 33538124849165)) (lf 14027448465) (lf 8121147447)) (node (node (lf 3422724115) (lf 12482723894) (lf 3422724115) (lf 3422724115)) (node (lf 33538930286629) (lf 8560009903114404757516) (lf 33538930286629) (lf 33538930286629)) (lf 8389353557) (lf 3293453)) (node (node (lf 119857371824266) (lf 17046683744) (lf 119857371824266) (lf 119857371824266)) (node (lf 103916399665325) (lf 6494001592850987663380) (lf 103916399665325) (lf 103916399665325)) (lf 108203214782563847118798918) (lf 3440987)) (node (node (lf 88255274414894044227608580) (lf 1022413881831981068) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5436416069) (lf 7969840206738331500580) (lf 5436416069) (lf 5436416069)) (lf 2089199) (lf 1035953267547095140))))) (node (node (node (node (node (lf 155655) (lf 11543085084) (lf 155655) (lf 155655)) (node (lf 125906229436579) (lf 1022425976460066828) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047159881) (lf 8560118003799113007142) (lf 7047159881) (lf 7047159881)) (lf 16040911023)) (node (node (lf 13624270987) (lf 927828391100006430) (lf 13624270987) (lf 13624270987)) (node (lf 103915460059301) (lf 1022418282294476848) (lf 103915460059301) (lf 103915460059301)) (lf 5839167571) (lf 7986798647)) (node (node (lf 14161191059) (lf 14630469686) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 7674638245168773726220) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 8389402709) (lf 3293455)) (node (node (lf 33537319477269) (lf 138553901154406) (lf 33537319477269) (lf 33537319477269)) (node (lf 138551150198964) (lf 7010591491709087449108) (lf 138551150198964) (lf 138551150198964)) (lf 9076870068535266394310) (lf 3375461))) (node (node (node (lf 1597603) (lf 14362001436) (lf 1597603) (lf 1597603)) (node (lf 127005338427555) (lf 1022418280415428628) (lf 127005338427555) (lf 127005338427555)) (node (lf 14698537163) (lf 972878680890736696) (lf 14698537163) (lf 14698537163)) (lf 1712305)) (node (node (lf 918828891447050372) (lf 11543511084) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1433647) (lf 1022424880169648188) (lf 1433647) (lf 1433647)) (lf 52232775721031) (lf 16712114409)) (node (node (lf 47832447049751) (lf 12483035194) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638441930791) (lf 6493929531958414721038) (lf 34638441930791) (lf 34638441930791)) (lf 69825498701903) (lf 3277089)) (node (node (lf 34636696838159) (lf 1135019264605683788) (lf 34636696838159) (lf 34636696838159)) (node (lf 140200551866527) (lf 828744801116946454) (lf 140200551866527) (lf 140200551866527)) (lf 16712016101) (lf 3187075))) (node (node (node (lf 1368199) (lf 1026933971449659420) (lf 1368199) (lf 1368199)) (node (lf 7046897705) (lf 1022435872735952918) (lf 7046897705) (lf 7046897705)) (lf 936861435992506508) (lf 2056403)) (node (node (lf 7600842263877932630150) (lf 927837187193028654) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7010555477762724118670) (lf 124808529166416) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1777753) (lf 8389566525)) (node (node (lf 3825410071) (lf 13825212494) (lf 3825410071) (lf 3825410071)) (node (lf 136351858458776) (lf 7010555459613533536270) (lf 136351858458776) (lf 136351858458776)) (lf 53332690018385) (lf 3260721)) (node (node (lf 53328528793629) (lf 1135026961187029076) (lf 53328528793629) (lf 53328528793629)) (node (lf 97926681115943860034904068) (lf 792721501656055840) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 1958115) (lf 810742494416699399))) (node (node (node (lf 1646725) (lf 1135033558256893980) (lf 1646725) (lf 1646725)) (node (lf 12550774955) (lf 1022413883442593828) (lf 12550774955) (lf 12550774955)) (lf 8781587041621250719886) (lf 16980582645)) (node (node (lf 11879456911) (lf 119858847760436) (lf 11879456911) (lf 11879456911)) (node (lf 11879686289) (lf 666609716973174796) (lf 11879686289) (lf 11879686289)) (lf 1117012018962432152) (lf 17047716088)) (node (node (lf 14563942553) (lf 138552827412566) (lf 14563942553) (lf 14563942553)) (node (lf 1548349) (lf 7969669061156398088212) (lf 1548349) (lf 1548349)) (lf 57731139018789) (lf 3342661)) (node (node (lf 11476967587) (lf 1144034160576036954) (lf 11476967587) (lf 11476967587)) (node (lf 127008023109831) (lf 8560145022098342395936) (lf 127008023109831) (lf 127008023109831)) (lf 15906676909) (lf 113258758144078)))) (node (node (node (node (lf 286739) (lf 98961684070428) (lf 286739) (lf 286739)) (node (lf 8412526037914533249156) (lf 1044959917515800588) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638012103) (lf 855775194974240806) (lf 15638012103) (lf 15638012103)) (lf 1958121)) (node (node (lf 24740957921293) (lf 8043744273325080887326) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318390243469) (lf 1022431476434206768) (lf 97318390243469) (lf 97318390243469)) (lf 14430134467) (lf 16712130775)) (node (node (lf 1466515) (lf 16643981366) (lf 1466515) (lf 1466515)) (node (lf 103916265447589) (lf 7969840193544191967244) (lf 103916265447589) (lf 103916265447589)) (lf 8389402653) (lf 3277077)) (node (node (lf 4093911069) (lf 139654889193596) (lf 4093911069) (lf 4093911069)) (node (lf 34638576148527) (lf 846758100114833428) (lf 34638576148527) (lf 34638576148527)) (lf 1908841) (lf 3285391))) (node (node (node (lf 303109) (lf 15435874332) (lf 303109) (lf 303109)) (node (lf 1035923583082487942) (lf 1022431474555158548) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8043708269824413548682) (lf 7969849227131725791292) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 811059)) (node (node (lf 43433863667727) (lf 94564443127852) (lf 43433863667727) (lf 43433863667727)) (node (lf 34637770711055) (lf 972881979761164350) (lf 34637770711055) (lf 34637770711055)) (lf 52232641372183) (lf 16712016057)) (node (node (lf 84023517546408279848181766) (lf 139650460008506) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 93696104730989123407855654) (lf 7969669057857863204878) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 69825364451415) (lf 3260709)) (node (node (lf 10551960982613844549646) (lf 9298122896727891165262) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 139650796044446) (lf 7969849206241004863510) (lf 139650796044446) (lf 139650796044446)) (lf 909421) (lf 3359103))) (node (node (node (lf 598033) (lf 1144027563506122780) (lf 598033) (lf 598033)) (node (lf 15637749927) (lf 1022408385615937568) (lf 15637749927) (lf 15637749927)) (lf 1062963875027648652) (lf 1728691)) (node (node (lf 1140973581) (lf 981880382721572910) (lf 1140973581) (lf 1140973581)) (node (lf 8781505959783715618958) (lf 127558583386206) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 66526426882121) (lf 2089087)) (node (node (lf 5972893717) (lf 139651802185806) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124558541550665770) (lf 7010591488410552565774) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 6510288929) (lf 3178809)) (node (node (lf 10625756950164884652048) (lf 139646433230932) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1026930679425286276) (lf 7969822190140798730272) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1859755) (lf 13691314252))) (node (node (node (lf 1384601) (lf 783713203023888414) (lf 1384601) (lf 1384601)) (node (lf 11745452171) (lf 1022425978070679588) (lf 11745452171) (lf 11745452171)) (lf 1712209) (lf 16980549813)) (node (node (lf 14026940557) (lf 136351522422836) (lf 14026940557) (lf 14026940557)) (node (lf 3959873587) (lf 7010438364923710062604) (lf 3959873587) (lf 3959873587)) (lf 14698569931) (lf 3227913)) (node (node (lf 14698143891) (lf 136354072559706) (lf 14698143891) (lf 14698143891)) (node (lf 33539064438813) (lf 6936696429023057936404) (lf 33539064438813) (lf 33539064438813)) (lf 134705543946405) (lf 3244369)) (node (node (lf 12013887651) (lf 124807724097604) (lf 12013887651) (lf 12013887651)) (node (lf 8486466157489772093574) (lf 936836689732173856) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1957999) (lf 117656804655190)))) (node (node (node (node (lf 1138823) (lf 1135006070465789980) (lf 1138823) (lf 1138823)) (node (lf 56628540203047) (lf 1130507969604599822) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564335817) (lf 7969849220534656024624) (lf 14564335817) (lf 14564335817)) (lf 16040730801)) (node (node (lf 81000833945388945089052676) (lf 9371927861033094037534) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739076749) (lf 1022420481854636088) (lf 130303739076749) (lf 130303739076749)) (lf 981902380672499858) (lf 2039929)) (node (node (lf 83417800140907063963435012) (lf 6443139126) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103915996881045) (lf 5534689832924518449166) (lf 103915996881045) (lf 103915996881045)) (lf 8389238813) (lf 3227927)) (node (node (lf 4093878285) (lf 112156629172300) (lf 4093878285) (lf 4093878285)) (node (lf 69823216705583) (lf 6936696430122569564182) (lf 69823216705583) (lf 69823216705583)) (lf 66527500755017) (lf 3424627))) (node (node (node (lf 1351813) (lf 112155823800348) (lf 1351813) (lf 1351813)) (node (lf 3288670247) (lf 1022405086409916438) (lf 3288670247) (lf 3288670247)) (node (lf 5436448781) (lf 936852082894962748) (lf 5436448781) (lf 5436448781)) (lf 2007267)) (node (node (lf 96216999387275) (lf 11677384750) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015240155303) (lf 1022435875822960708) (lf 105015240155303) (lf 105015240155303)) (lf 119311441649815) (lf 1024123)) (node (node (lf 711652314142883974) (lf 13690896460) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11511025036863824265240) (lf 6936696425724523053070) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 69825364451359) (lf 3227943)) (node (node (lf 88521357582479) (lf 9371927887421373104206) (lf 88521357582479) (lf 88521357582479)) (node (lf 14161584323) (lf 7010501426313609642016) (lf 14161584323) (lf 14161584323)) (lf 909355) (lf 3473791))) (node (node (node (lf 79791760605869320014184452) (lf 125351037141020) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12416589993) (lf 1022421579755667488) (lf 12416589993) (lf 12416589993)) (lf 52232104501263) (lf 8121131109)) (node (node (lf 2214731789) (lf 837768490630168628) (lf 2214731789) (lf 2214731789)) (node (lf 11215841098488869093392) (lf 6493893502061884063756) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 103972048106303450790821912) (lf 115457101795695841518534718)) (node (node (lf 10268893333) (lf 15301640276) (lf 10268893333) (lf 10268893333)) (node (lf 105016045559979) (lf 7674701296663068655630) (lf 105016045559979) (lf 105016045559979)) (lf 827491) (lf 3359035)) (node (node (lf 88521290481808) (lf 9371927891819419615318) (lf 88521290481808) (lf 88521290481808)) (node (lf 56630687899719) (lf 7969840204539308245024) (lf 56630687899719) (lf 56630687899719)) (lf 7315693613) (lf 1106004))) (node (node (node (lf 1138699) (lf 113260301500446) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 1022413883576811558) (lf 1417261) (lf 1417261)) (lf 14027448525) (lf 8523817079)) (node (node (lf 7674638256168252850316) (lf 98962489638964) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12550824099) (lf 7010483400919983849484) (lf 12550824099) (lf 12550824099)) (lf 8389402715) (lf 3195149)) (node (node (lf 14698373267) (lf 15435874400) (lf 14698373267) (lf 14698373267)) (node (lf 68723570810925) (lf 720657310548230164) (lf 68723570810925) (lf 68723570810925)) (lf 9003074083391570215076) (lf 3277145)) (node (node (lf 88253503491431971867082756) (lf 1022405085738827788) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436416071) (lf 8560081973902582349860) (lf 5436416071) (lf 5436416071)) (lf 8523735119) (lf 1117010364392734806)))) (node (node (node (node (lf 1335435) (lf 12482723868) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952419553286) (lf 1022399588717477908) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13758980291) (lf 7969849224932702535736) (lf 13758980291) (lf 13758980291)) (lf 15906513073)) (node (node (lf 112711552868493) (lf 102266124582956) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707655931444491223180) (lf 1022435875017654328) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 48933972254741) (lf 13872496543863466033208)) (node (node (lf 83572884127876) (lf 1035953265466703926) (lf 83572884127876) (lf 83572884127876)) (node (lf 9002839869819446395028) (lf 7010429358823966933006) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 53332690034719) (lf 3408159)) (node (node (lf 52229017165847) (lf 1135019264605585484) (lf 52229017165847) (lf 52229017165847)) (node (lf 69823216672799) (lf 720658410059857942) (lf 69823216672799) (lf 69823216672799)) (lf 15638257893) (lf 3375481))) (node (node (node (lf 319495) (lf 1035940071326973980) (lf 319495) (lf 319495)) (node (lf 3825541157) (lf 1130507970141470742) (lf 3825541157) (lf 3825541157)) (node (lf 130306155323589) (lf 972881979425620030) (lf 130306155323589) (lf 130306155323589)) (lf 2023651)) (node (node (lf 96217938911371) (lf 119858445107246) (lf 96217938911371) (lf 96217938911371)) (node (lf 96218744414351) (lf 1022435875957178438) (lf 96218744414351) (lf 96218744414351)) (lf 1108004270019068054) (lf 2072827)) (node (node (lf 963857191810515078) (lf 138552156323916) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 136901614280873) (lf 720654012013346830) (lf 136901614280873) (lf 136901614280873)) (lf 69825364353055) (lf 3457327)) (node (node (lf 12819095703) (lf 117654187327572) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 6936768493214165762080) (lf 1613893) (lf 1613893)) (lf 1958125) (lf 1105948))) (node (node (node (lf 1646727) (lf 125351037239324) (lf 1646727) (lf 1646727)) (node (lf 3959791659) (lf 1022431475360464928) (lf 3959791659) (lf 3959791659)) (lf 114912858267791) (lf 8389566549)) (node (node (lf 5436088337) (lf 102266661453876) (lf 5436088337) (lf 5436088337)) (node (lf 11879702701) (lf 6493920523659648335884) (lf 11879702701) (lf 11879702701)) (lf 136903762043033) (lf 17114833145)) (node (node (lf 10805780629) (lf 17046683732) (lf 10805780629) (lf 10805780629)) (node (lf 12819325107) (lf 936826794127523854) (lf 12819325107) (lf 12819325107)) (lf 1859779) (lf 3522875)) (node (node (lf 10805772432) (lf 9298185951520720978006) (lf 10805772432) (lf 10805772432)) (node (lf 98531217821735768226848774) (lf 7305766425083811184672) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1941709) (lf 1106016))) (node (node (node (lf 11476770955) (lf 138549069316126) (lf 11476770955) (lf 11476770955)) (node (lf 90673421238059478307651620) (lf 1022431475763118118) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14027432137) (lf 8523800679)) (node (node (lf 5570207763) (lf 13690830902) (lf 5570207763) (lf 5570207763)) (node (lf 33538930286613) (lf 6494001588452941152268) (lf 33538930286613) (lf 33538930286613)) (lf 6107602973) (lf 3162383)) (node (node (lf 119859250970770) (lf 136354743648356) (lf 119859250970770) (lf 119859250970770)) (node (lf 139100906021045) (lf 7010510426915794632724) (lf 139100906021045) (lf 139100906021045)) (lf 108203214782563847118798886) (lf 3490139)) (node (node (lf 95119098552483) (lf 1022418279878557708) (lf 95119098552483) (lf 95119098552483)) (node (lf 5973286981) (lf 6789194543922755797030) (lf 5973286981) (lf 5973286981)) (lf 1958095) (lf 10603446300))))))
set_option maxRecDepth 524288 in
private def p20132 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ec437a47858f621e2239cc78f0e711cbe3c7872e8df71e3c37d47478f1e1d1a382c78f0e091dae3c7876a8e6f1e7439b47178f3a1c5a386c79d0e191dc63c287708ecf1e943d1474b8f4a1d2a3b0c7610ecd1db63b0876c8f071e0c3c647498f061d2239dc7830e751cc63c187308ecb1ea43b247338f4e1cca318c79b0c611e4e3cc86308deb1e4c31840578dea015a379c6f300ad1bb637680568dd71bac02b434f8d7a0d3a1aac6bd06a90d4635e83508daf1ae436b44ed8d7613b2677c04919dd11660248458999b01146664cd98aba3362672c47719c91d8e02487629923098c6484c8d84923232647c047191d028607680a09953156c6544c898092322209fc045027d32163628c84823b00d408e4cf780fa31ba114c047045108ae023822a845b011c1164231808e08c21f6c04907d90fc602483f087d701241f543e980920fa21f7c04907dd1b7636086dc845f011c117420d806e0832278c6c309e1029e01980a6814700cc05141f18ac207c2091c0350245047e01a811e818f010c06340cb8086032a2c6c55d0b19316e01a8c5a8273011409c413b808a04ea09ec0450279032602180c88187010c06140c580860312052c033014902a601980a8824300d40904137808a04da092c035024915ce2ad85728aeb156c2ba458b8aba162a2c4c55d0b11161e2ae8586841700dc1054213806e084a107c037041d084601b8210879b00e41e643cb80720f2a1e8c03907a10f3e01c83ce87a700e41e943658d8a0d922bbc55b0aed1b3635f86cc99db010c676401b806e006a2b8c5db0ae11dfe023877e988700e4621486d855621b267ac0c3010a021c2e943bb87da157c1dd865099e7173c13982710ca233c624784910051136e0a7803109b515fe2f8857e99db03a422d8cec88b31164677c3b907d533b604380c48e7f010c02382ca85631cfc1584ce999d2012425e4ceb8ac2173c107829e99d31a3c25e84bf07760faa673c16703bd33962ff841d08d1338e0c4818d15cd006e02e801b041d338657b819316e11ade00b801902f91a1e43f897b038e20ca2fac5590bea1a1c35b462d8baa197413083970c591ade10b857e8c5b17e435b862c8d931adc36447918aba1e4266fc3d915811e462d1868d19b10a0e14185d28c5b1b243c8862c99bb30cc2b38c2889b7127c26d4cdb896619423cbc7a5090a1e5a62ecc5d0c6133662fd85888ae3156c33485a70ae121d643a8cc3873e23f2377c79d0dde015a239c4731986015a66bc15b00e9332615b822a8e271e9c38947ad82ca33223cac7ad0f2a18c266ac0570dde1e743a282d899a70cb415488b689b7136c08c87758eea1c2e3d4870a89b70ffc26d450189ee140427e899699a303ec095452d8a5a146428d851d136114b666889bd0a5a276a668c52f0a6626b2667c9b30a7227524e3c9d70a4226da4d2c5230a4e26aa4cfc52f12c513ee4d2899f134e13ec4e6499f89e613d44cf49a593ca269428289c6999b057409b474d8f4a1d32665c7a50f2f1e5c31846ff8f4e1bfa37bc7a90ded33260788074998f03cc03a4cc58dee1ea438a46f189b6015c378877699871bbc3ce876e8e5b1e743964cc181d201d20c0c16900e905fe0c0801d02fd324616f87af8c020b323b1c48d07760fa23afc6bd072613923abc7630ebd1b4e35e8393192118b63d787570d721b4c316834e997f32742e94cbd8cfe17c43684cbb882a01d265cc6f100ad1d463ce87508eab1e0c3aa4cb78bc2109c2144cb5892600a2659c26d0ba532c60608468995f01b403881d6995b17fc63c44e58d061b5209fc109027d1386270807109c9130e36283a70db912f62618641097910a62ff85d2884b10a4212802899571ae433f85f10da5326e20e8c9a9953093c12485728eff15742b0822a8dd31ba43bf477b8f5a1dea653c08b02ee10ac0144ca58846107c0144ca3804a05f2650c651193f022c1de811100511e2e3c587b4993b157c2b08028993717b463c4c998d721b4a64bc55b0cda178c2b94c9584da0b32649c7910f5d1e2e3d2878a99230bbc1a747b784c20bbc1aa46d18d721b423c8c7b10f551cfe39f87910f6d323e11486070459323602382290c0e317a645c33b00ae1d4c378c78f0de132261da83ea864700dc12481e5041d0c6618c863b0645321e07881de814300cc14880a0820f035c0e44105820e04143284c8585e20d92641c0350cd60492640c03502c201d263fcbdf07f62f9a63ec24b04920a7263dc4090816111263cc6c504ce174a08ec10302c2047263bc6c318ca028c63ac2630bda31ce21085d298e30124207807498df0a546324c6d86920d0c33583208627040c189811c98d7319405185ed053931a61ac817a98cf03ac0ea4c6580660282631c7430e571ea43954c5f8492317a630c16503b9317e02381e504591d66023824b045d1c7e3ac87ad0e3d06be1ca80af035d31763cb87a50eb5316e0808122988b1b0c6224c498d720e6462483470dad316603484e298af18342364c5582de05cc0144c538f621d5a628c6b905de1a0c1aa83470da517661f18028812717640494c4f85e20c82626c55b0ae1312e0f982d304fd312635c839906de097c1a94c478d861234622c42709e10d1e3d982818f5a1d62049c09305010d161a3806f0689310e1da84090cd20f3a0edc7b10f5d07660ec806903b5) (ReplayFast.packedGroup 6 0xa439b81e104350b6e2d28cba857f0fcc15f8be307f20ffc5ef8bdd076a0f3c15f8be307fe2f742018be107e6101c5f383f917be0ed46bf83e508be0f9c5f28b390a820b6c5cc81c5035212a444842db857e2f8c1fc8bdf080e2f9c6bf858517720ffc5ee856d176e078c2b1840317c20fcc1da8d7d0882056c0ab8bcb16e23384180849d05b535fe15f8be307fe2f741fc8bdf076a100c5f083f3191211dc1e54d7d8b3e0f326aac07d014533161f5886b8d2a12fa1f2c59f07d50b6e029805503f6331408d42bf80aa0fcc0ae816902c62e645e58b71057e0b6c4358be107ee0ff42028bdf17ba2f9c3d883e50b0a15e45dc832b079e158c2b68bb70602078c0fd821d0e661ca2662c7310e2121ae0b1815d17320b6c43582bf0d5a1382631c3b50f6216841e7486b88a2013c1f98be718fe100422f8bdd17ca2ce41da81a9079610c42208af719c201e4059809707df1bdc38042db857e0fcc16d8bdd08020fd45f38bdf07de168c270461180d2120a16dc2bf05b62f8403483f30906184401382bf05b62f840ae8b9902c62dc407d8169179601bc02984410792338443586f90e1a045c17d8301041e2eda435c163057e0b6c5f0844119c22bdc30883c90862009c01083f31a262f7c0ae8b9916e203ec0b48bcb00d201bc029804f012e026c03c8277167208340628bb703322f9418084af0df7045c6aa812a8c230fcc15f8d1318fe0b6c5f0815d1732058c5b880fb02d22f2c029804f00aa0f2c218844115ee33841e785630ada2edc18081170e1e1bec3978097001607ea16dc3f307ee0ff45ef8d1317b90afe03483f3057e0b6c2418be107ee0ff45ef8bdd07c70ed41e542bf857e0f8c23b8be08ad7331404b43e3857e10741f18bdd00b6018c1f98a5714b20fdc2028bdf17ce12cc25a83b50ad6177c32885ff19ca174c04281ef021e00a215fc3e317ba128c0ae8b9902c62dc407d81691796014c02a83f3057e2f841fb840517be2f9c1da8c89079e16142b1856d17722edc19581e3060204b40fd87310e350afe1f18bdd02c62dc40b4815d00d201bc1f9843b087e110457b862118fe12cc25a83b519120f3c30885fb0b1207ac43582bf04520acc5e0486b83d601bc31d85730452016c031806f04c609bc10582f500510afe0f58be517962e6452b8a590ca208a42b7867104c60afc5db8b39038a0c0413c81a910d50f8e20083fd18c62f9a16dc3e305b6318e3108be085b70fcc1fb83fd05b62f7a1f1c3f317ce31fc20082db87c60f2c5ee41fd809e01540fe8c6305b502d603c80b48c230fcc52b8a590906177c2e986110bf60fac63f456b8ad60f3a6bdc07b01c60312315c62b0c5e33c664c8347069d17666788d65097604d42ec4d7984a2083a6bbc253041935d60788c60997700e465d44738806154c06f84729ae7123425f44b18cf6133428c84b0986b30e461a854b17ad1e7e37a879e9ae31c5c0944b7b805a00c40178b7a9adf100c5644d6d82c20c826b5cabf150215ec566459d8de61e0c2ce4d6980e201cc1a44d6380d6358a6b3c15b0691359667884be9ac701a41a447b188121ec26b0c1e303ed0a3e147820c9abf0dbc4064d5d9aba0da41b588069abb227c1ba881e8e3f0aec07382e8872b0de440341af872a09840d7871f06a5356e0b181249ab303ac0544d57822e355638587149aa701f40be4d518bf21b5a6a7c111092e00840be46058c0a1a541f385869a9b0e7c2724d4b8b7a0d526a4c2630541351e13182cc9a8b098c2e943a58c160e9436e4d4385e233cc6424d4186b61942212c4250ba534fe34a86509a7b19c46264d3b82ae04da104c2090ae534e63b3869e9a6f1bbc3814d3580e634ce03784ea9a630bbc1a84d2f82ba04f2696c0eb089108be126822e83af01ac03781d6997f05e40bb8361197d328636d86d9194231e2695c4e103b22fc2694c2f10639349e34986dc9a4b2ed40cd8b609a47056409b4d0d890e3432690c37f0d99347e13383649a3b0bc43284d1b810a032a68cc2671909345e03f8c649a2b080c14e43b7876e0f2a654c25d06a9162e2c3858b0b7e181c6548d150451324e64986c89a2b07942b94d13876a0fa2688c7710f2502de13780b70599343e1e2876100ad343626584b08f0b1e143cf4d0b8f2a1eca684c0830185341e12983489a0b0424681c15b026d340612b834299ff1bcc39d821899fb0b34167826b045933ae67587b499f7020c0654cf98106031267ac10902f533ae1768cca99a303a40644cc981e6075a63bc109026d31ae32c84d10d3531a6379874905b5314624684f08f6f09841aa44658b9211923d8c3b507d91eb6265869a8f53010c67a47a78ab633aa3d2c03318ed1e8e0198c6a8f3b0e4c628457f8ab215fa3cdc03d19a11e660238cc88f1f095c3d6478d871e1eda272c6b909c90c4e0b083128f1301f463443538d7a0d4a2b4c5570ad1045e01681168afb15642be41f9805e07e20fdc02f03f507de01781f6878b00c41e240998056026204ac02b0129025e0158096813700ac04d412d807a04b2095c03d025504be01e812e825300f409440b1807602c205ac03b016902ce01d80b2843700fc10d421d807e087210cc03f0431046e016811a878f00c41e341fd805e07f210fc03f043d0466016811887bb01041ee43db80820f6a1efc04107bd1b5635c86d48deb)) (q (ReplayFast.packedGroup 6 0x18846cf49c3870601bc09288f51256298451889c3159a366c12d8a73153e0c0447249c3870601bc0928a310ab615740c488590b22215a4e0c55f0ab60f3c34b855d0ac2083c2d689c1156e29cc566856712ad2706266855d0ab61a5c2d68da90d32369c4e0834b02b636924e0c55b0aba270c2c889c09b53153c5324da78a9e294a47ac5eb0706367c3d3892b0d2e156c2ae85610abe361467381df00e201bc0ac815f041e16b41e78da51b42133426889c311ea27042c887609b4336845664da58c7e192c25f4da18ab62adc5398a9f1462159c18088f9894223e26cfc92b0d2e0e0c2ad855d0ac217ac6cf8d85078e35fc67381df00e201bc0af820f0b5a17342ad855f079e11146d08da5156e29cc5628a310866159c25089989b4b1a642a68a9c9b432b242a68acc9b3f36846cf4da38aba15841164da18aa215145634d9f94be150c5314aa59b3a2a945304d9d8aa2153c5624d9b8ab6158412a820e9b33296c24f8a609b2f156c2af83ce8f4f018403580ef01ea1e9a3c1c7830de5261615582d692570e0437286e106ce243c2ae8985131a24ac1c98cab1b031ecc1408d30954b153452f4a75806a36023b0ca75146a0c0455243c780c2018c0ef405780ae1d841e34d958f660a041a84d93831206344f94d9194d2159c54d4d859b0a059403081de9b1f14e44434d8d82e605bc64e4cdf8a7e26b23fdc63f0b8e1734325855d008a010c02487fb098a11b43f78cdf0fcd362e129820e999f1b3c2968cce9b13294c52683011441361e16f83ac95972b0456584ab149136166bf84ce9b0706240c68a35141e3606081807d193935fe03580f101d61e9a6bec06b03bd337e29c8cde8cdb19b436642098ce208226a2c1ed05f131361918d2d0bce31326a1c3b5079d34e6126822c9a5b07941054d1381da3192600c2af180112c624584b099770bdc1388364996b1a94355865098ff03cc6964c4f8bbe1204075844a8c3f039468446178c3e185c2e94be78ba209c465a84f097bf03c46734bdd9a721ed2109c25304251b4664986d094b3182426148d580d204da468c48d0975233e3ab87b9193123361d883648afb1a6c3c2857c90df32642db834e89331d2c3b38ccb060e126434f486d84b60d22398c42108560f3238dc2f1189e0c6c0b0811e8e23190435a42098bce0822303c6c51a8504c6011801d026235922d2c13b0b430434085865088f301ec0718c65014635ec061841d0c1a11e22c2c26b044e181c164444f8ade1baa223c44f0b86111a2c1c2f30685160608b83370eaa1c422bcc57b043515be3898733025208640cc82a70185026e0c2809a8adb19c42bb446b8eda1c72232c46508d515ae30186dc85af1bcc3a482d68ac704a40078218899f05940ef44b380da077a23cc5ed1a8911760848ccc888701bc0ef443d81d6339a1f4c3fb0ddd0f8e2e185d105390b6e2f5866f0d990afe21e84430ba508960a780fb095604b2042c10f00fa0d6c0c14053857e02145f183f309d6014c57b8225010a1ab45f1422587e62f9c63f840508022f845ee844107c50316386870280a702145f182bf07e6295c52c808d05b62edc01b83e916e203145f38c7f080a10040248be117ba0ed41e783cb0ade10c467084e3096a12cc32881e900a62ce411280830051014e02780790ad602145f18053094612dc5f28b9901f606a4095443f821e1942112c01d003203a422f80c700ea344c6448607044a12d42c4443b83d2083a1f7c24904510fa615f81e080ab014c027805503ee1cc438886fd07cb045c004809485b707cc0428be3057e0fcc0628be718fe10045ee83b5079e0f2c2f285730cd213aa0f0c103023d03160428be3057e0fcc35684ea810b014c027805507e6101c20183f907fe2f9c5f08bdf17ba0ed40f08b99010a03a407780f516722bdc5e08079018a0f341f785630ada11445db8be504f212a40d480b30e061c5c396812b001e07e2062c40317c202140778af701d22ce407a8bc100d60ffc5ee83f917be0ed42038be707e6295c52c8431087610fc23c83eb0af216042c285d31772031426781e3176e15b41e740c584ee09e45db856d03ce0832042c1e117320ffc5ee83f917be0ed4024840317c2101c5f382bf00a601541f98a5714b232ec127825504b609645dc8bb717962f040f1832b07ca10c4220843b087e2bdc13c82db1672117c1f483eb094615e42c0821d0ba61cec042871b018a066409742db809e0154155807905b608621f2c24f17722e6412d8bcb065609645e083b5079a0f9422f845d17ca2ce40e282cf035221b21f7c40717ce0ffc5ee83f917be0ed41f983e5079907861fc8bdf00920ffc5ee840317c2101c5f382bf009e0fcc0f08c8908a2117c59c85830862110423c8af7197601e4127825504b22ee45db8bc1055609e405a83ef0131160e1fc8bdf07fe2f741f983e2899f013c02a82ab00f2086c16dc0990dee1cd20f0c3f917be101c5f383ff17ba2f942a08049057e078416d840317c20fe45ef845f16720f9c2038be70b0a2ee42c083ff17ba0ed41f980f508f22f0416783cd0556168446684cf11a107861fc8bdf080e2f9c2c1858107e6100c5f083ff17ba0ed436e8585177215e45f2803900920afc027805507d20b6c07480ef01ea2ce41678af7178201e415588c711aa14fc299886f0162233c09a870302e6) (q (ReplayFast.packedGroup 6 0x14ac6a6437786ee0e526f7c37f1bdd37660718dd89ac308d46b047a78b821e9a05ac0cf01690a3e128828e8aff19fc2bf479b82861e6a3ccc24b0f311e3635e878c862700d4189450180f614020f0c15f03c1350e2048d429b0b038c6c24e1b8826365a2b5c6910ad511662058458991b07946464c8988123222467c393119e1b4a1a7c25f07260d3a70cc19b033e2d426fbc2f51bed385e0c28b849a930b7c6a445b198a60d3a2d7c5af0b6233c270ac42118a1060612b8180862b058409283151bad384e07780a89c2306f467c4e0f807a05243774d3d841634f41064e0d80e601b430082e89c1719a42b94e098bc218a2703c0ed1af938160738d089c070c0408d4e0181e6077a6ffc68f098937f60798ce69bf703a40634df9811602242e94deb81de37aa6fbc2f300510fbe0f283ee9beb17fc20e85df0ba537ce0bb8028998f05646634d1d8d8a34726f8c40b07d519b60af81d4859f1bfc38980b3001204a2163c2cf0b960b1a2f1c5e30cd937be642866f0b8a1b323bbc7770889310e64e8c43076a194417b80289bdb03ac6bec07d18c9145e28b88550a2220ea28bc5170a2a265a3bbc5ed18ca111a3bac50309fe273226cccb90eee136221fc06f09c50446088843e812f01e404b44d780de35f204bc0cf012d0a2614485d2823304643ba84d69bd7110405142a58d521a8c2d0429b853617141524de9883613aa235c46b07b9379e20a83ce9bcb103c1f64de381d6028a6f0c24d0685377e06780b29bbb168409c413b821204ea6edc07b01c6028a6eccd7b074636123d1c07d0f4537260818dc887d301041f44015802a006403a41e983d20be2009c013002e01d2641cc83023d375e082811e87cb1bdc1f24dd58872025a6e9c0691ba301b42754c83990604126e7c0410766343a6e6c25b0b590c2e090830b062a1942040c311023901fe03f80810ba534b622a81a30165214e15780b090730924696476583823422280c0e318c9116e22d84610ba50f161fa83b307b60f143b2876885b70e0c16d44fb89f6140442985150a2220e2429c50110a6145c4ca4dcb895604aa3aac6f30eaa0cda6e4c163023d31660368c589b8f0a7415180ed0145292e2558a4a8137035c04d4dc5959a15245674dc382c61ad243ac083193921ce439892f12260e44440487390ea0e4c1cc887294d3249c1c98908945328a45348a970606289a6e0c0d1143536fe510814f14c136b66d68abb07fa2b226dec3031ac136ee0a9814b146136e6071807b018507f62f5863703fa1b326dbca97031627fa6dac03700660a8a6bcc55b0ac235e2259c071096536ce20983ce9b63156c2af83cf00e20782535c1570202047a1d4c3a90db928a65358a2905fa288a535c2ff060229aa6b6c3451ada0d226d7c031005e29b26d6c40508022ad26d4c0ef1aa9369e0b081e09b43156c2af83d09b3f035c06f8a08907f1bbc37686f907cb1c2c1f2483d907e164441e4a95805a00c45154a01952a28040c28a28952b061c54a4d91802e01640514d8984ae0d22509c03f0076284a6c2c07b018d2a560c589f2950b361454a823715093616122823b14ed287e51684ab143d35fe0ac8c69837207524cdc15f024926664ce899b0b222662495c10302451f664108825078620b21e3c8e511d60f0c470434b866a20620fec3830b9a156c2ae85eb12561a5c0fe87d9069631a41e38a651afe16b420d8419082a298452f8a5b088a10cc24d89969aff0e0c03781250fb217ac1c1892b03fa0d2c63483c714ca366c6c488e89a670fdc37643c78d2e156c2ae8561078e35fc0ef807100de057c10785ad0ec223a2634c1fd1256156c2ae8a87950e25da1a5c1fd0aba0d2c4bb4b7b8822365a1a5c7d90bd60e0c6c2892b0d2e0d2c53281fd0ab62a1e2c889748697156c2ae825b0b5a01c41a548f58ab615846c547d98fb207f4495855b0aba20ac3ed87df12ea25dc2c88d828fb307f449586970ab615742f587d90b5a106420a85cd088a1f76415893b0a2625523ecc25904b608cc47a892b03fa0e0c13b86210fb21f744748a87153f0cd44844a87953e2a745438153080631a247ac92b0d2e15742ad841b16f507f649586970ab615746cf81fd082e23d45bdcd330b592a062b38a5a94cf051409548f982d20d2a47ac3830ab615846cf81fd082e24ac34b84eb00de083c0b4815d0282356c2af83cf11ea17ac54088f914ce364454d8a270942062442b4a8194ca28d455d87611b41299e2af855b079e2dec2e6855d04ee091c540844d052223e423b83eb1b5210046d58da718d228941808a669b57010401e8a429b53091c5598a8b00820fec634c0dd18d1369e2ad8da11446159c4754da18942062440748f98ab6296c5108a4d1b12159c47c4a818f4e173c3138d55053d1f0e3e189c18a1213e44a947c3904a13cc41441fd91ea367c49586970706156c2b081fd00e201cc20c84110696083c0928da11b521a646d341fd91ea367c49586970706156c2ae855f04ee0f3c4e084d114c22adc01887c31b3616b412d824f04b229cc0378233153e2a04548812502a200fc06e8a3118d20c041e081fc8f8713441c1855b0ac236ac1078627159a29cc2b385cf0ab617ac14f850909421f0c53a8a309b570e0c03781251387128451849c191ea0e0c49589c1138636ac6d486990d2e0e0c1a28da69b57) (ReplayFast.packedGroup 6 0x12644b588e9070620ac15888a698932e1c1c88c4912d50ac617782b0989316ec49d851310550ac61b7825f0c62233c24382b112c52e1e34b86e6956316bc64947ab8f5616dc62986d2955f15743be499f8b920b2a4bac25719011c6e178832102061c6a3c6c39d1b1d1df62468d3e8b771084748863909e1126619a839305de19dc35e86790b7612622fcc25f119d16e62058482839f008c0bd40b980d602e467e41cd839a012c0e745338d2a123426284bb0b0e04cc6f4425d88ca097448485330b7225f41cf85bd82ea21f2299c6971d16097441589091bde23a41a28335022a24ac5c3446592d613fc41542b18bf217c42fb88c112ee251c06083e7084e315a12ec46512d6249c48485b912fa0e4c17786bd1d161afc33e86590d2e17742de825d09c2258c24384cb0a722abc55889471996109c2ff875b1952174a12ec5b904ba25f449389090cfa14cc2f885f712ee0ac44a345339d1616e4493890912fa19f441585330c570e4c6c08c988b7b16e4493890912fa0e4c745875f0f660a04415890905de0d44299c36b06de23a416d88a688cb097449385b91d160e46244890912fa0e4c177867d0cb218ac4bb83910a66251c4cf82b18bf61a541f386050b1a188410a82b108c90e461c982ef0c620d9c4ba425d924e24242dc897d0cfa196443e839112d6097429e853f12c6311c4a3425d90fa1964484867d124e16e44be839112d60e4c1778e8b0ebe1ecc140825d0b6e0d5212ec75f0f660a042ee839305de1afc4158d9518920d541b388a704ba07f42de878d118116f63008c751c690e4629b83908b731b84745439187220bbc35e84890efa13b42de85b918ba0d52745ce8b12f51df61c882ef0ef93a566fc81828aef196424385769d2701f46f14e918bd21b32678c3970bf209846784e8f9bf205ea6cac3991b2a3262675ccb10ba20b324bac6b91d06178c337897511d2155c67586d49d1b068c5a94e8b8a2a20aa710c5cb054137662f0829e9b6b17841504cad8a5e2242158c0ab018223041cb85f904c20ac464c46bb995a099c3618cb30c020b7c35d842d1c420a846ec87a5059603bc62f83230b3e382235dc2df0d7520ee2e8842b085a36d401443cb8d2619421e1c83b0786217a103c3cb040d3a262fe86dc9d0f145c4d388638a26218a742c037006a0c82715c1571c553a0e2ee86cc9d03167c3024e7f87ce1814310846493ab14f44ea4e7d81d6133a71ac2df1c6939ee2ff84770c5118c635c86309b1f17e464c4cdf99be14f46c74cdf99be224273bc6c30c0231d233cc75b0cf118c62dd863119961d5c33cc7b510dd18ae65586790f6516ee2dd862a8a6b39dc29a853f0a6e26ca29ac9e70a6a26f273cc1c50106031a73bc899112a14cc4434cb38c0232ca70fc6011c3d39d625f84bd091e0faa739c24b05d1395625f84bd0c8e192c248848f0092395246ec2ed11b939c60bc8177193939be27886410db939b61ae85d29c5b11dc7164e6b8d26130a72ace550ba539362ef84771c99374623b841d0891355e07d81431aad1e066fc87809a3f339c0b38dd08f5b0e0468f479f82ce07722bbc67b0f3e1eb21e5c039006e15da103c2070795182e34984ba8753182c1d44c4b8842112a2b9c5db0c52312c2b94e698c020ec2733c203053d399620384d89cc737dc3284e618d1e35ca388c6390e21397e34685869cbb18ec32186b49cb7174414f4e5984321ce639c8718893319f417584989caf1ec4231422b83ca08aa6abcd5702513956137826b0051394e2138cb09ca3123432847ad8cb21eb233cc6590cf1393e30684270ba538de03e81829c470f3c22347ad8cf61eb23c0c11103051aee1318e371c6a323414e46798ab219e435d456d85e615b23bec6bd0efa1e0466587570b760d5224cc659093115b61328e22879715b41e58572968f0084012817a882b068c5a343cb882a0f2a726c41d0895392e1138cd898e7177c6394e4983462f2a66cc69519b1391e037806905d1391607680a49c87095c1744e41973a06a459e4e19966e2e5c0d48bd8975738645d581a3165538660cf819b16a92e9e5d38bd1172a06a459a4ba79c322e9c0d18b289c7f2d8c5bb81a9163138f657d8ad303522baa68cc37d1a312ba60c3818b15d1371e03f80a29947061c0c58ae08bcb371c03e82a28aeb03b40544207840e00a2204c02119450ed62b9857508120ed42f283ca99c333840c4818d15c938ee0b1812089cf01cc2734e3981de35f271bc2a11bb60b1a71ac2a11bb6351a719c0450086071224bc3bd092d38c62e484f09c5f111c225803919491aee35d84890f2932c63068cb09c5b10742ef8ce50a02112a68ac2651a2938ae08081389c5310842ef8cbe9c4f05e40bb848d193a3472712c493085613c2711c20303e138862f08267053917d62c885f48b631eac2db85b09c3f098c2f085d2995b17842138cac9c3b007c011817c9c07007c1328dc6814f01f40534c93992632626e7c2ed06d60d4234ec3350cfa1a7265fc6c5197d04660a781189b970fd46e7430b82c20c2a5f3c27317cd16060a6858088e7054c2394cf38d8a33ca1ddc0490775233e34188ce8263018c0984d3b820234ea315c5b30c550d3e177834e9b7b05347014cc7808a331a696c0d51a59357e0a48dca9a9b08d46de4579847615e2631c41518c50da61b48d5e872b)))) (q (q (ReplayFast.packedGroup 6 0x178403f452f8bd61b32244c56104622a0a1aac18516190c1e297848b060e12241aa87b30b6e1b5a2bfccab0f1615fa401c40b07d91b2624286c30b9a10b47314631890e1a0431846718aba156c2d6466f8d0621ba335c2550419180e03f80a08beb2d4c5e9819b175117ce03e80288b130df42c445b18d8639422cfc5af156216c4364458b8a5a271a18ac48506360c541904589890a0bc474288be8997152c61d43b58b3e162c1da8588890b228c4db8499090a17cc33788a3136e0e442848802890b12142f9866f0d0d121645189b7072219ac24284a309c2132c2f9866f0a1204fc0ec881b024e2e722f9c9e30c6619bc4518945136e17d424284cb0ce2194c2f985690c06130a2faca590ad117ce4c3857d129913f628c8521136912164db88a30722141c242441d883a13f2242c9490ce2228c4db85f30722121433788430ad1121633e8591090a17d2421c8a3136e0e4447e89450cde18dc4c3860312e2349c1b0875d108525c6279897091fb26dc451849911f917ce2f989e3936e126445145f38cde230c4a289b7114619bc31983a50ad324b412e891087830f042cc85688afb19ec1ec85f30af926de337895d12aa2606287882492ff103c1f5496d8bc2352213ac1e704e922fe45f8d1892b319ec68649578a5226da47fc25d11fd0e761cb839c8afb16442be48fd8cde259a1cec39d11f924c64988305122d210e2848505108525263378910928b19ac33786e692830e641a948a38cd625e4451850712b524fe66e8bfa926b13244f148a38cd619bc4c546718cd619c4451897e8f571a0c3d548cf8c021d72451c8a30ce2255a451c8a3072122fe1b08cbf0bca080c65348a38a0e228a452c5fd0985228e338866f13011e0e25284ff92ba20942818952894b129427f459b8f06166a450c08319e9118e2318839881a0fb23e9c08302f51f4634786b48183030430680f301e233aa3dcc49103051ec600f802303050ace31485dd0dcd07ae12581eb056608a23cec68b0db9158e38b87370ac51e5e03c80b08f1b0a447034785851a20e2209c4130072010c07381808efb2bcc0c98b6c88ef107423b84448ef7257c41a850912f91de630a807e8ee70c1412e895e8ecf1b14659475f8d86393a3aec6c318e504c602d81308eb71b0c55747578bbe3742227c03f089d1d363628ca08e97012462146fb99c62ddc0c98afa8dd3105c24146d38a021ec46e844fd88ee118a252c51509fa20a212ec25d0933141c1c8425d8932097428484a48d3f13cc284882889ff25c427f8832876b0fbc1da4679856e39ca32ac4d1072118ae283893e8bdf14242828820894b1b84419449989320c1441a44998a120e42242c78518d50e0e07d86fa860b0e0c252875f09320974182867d0f1a0e4c655848489330c14252874a890b14ac28e852310f625b445f8961018239fa1c1c305094a1d7c1c9867d193217dc4a2851d128d0c1625283830cfa0e4c64c85b70cb20c142138484860b0e4c33e84a5193217dc24c83050b7624d41c1850504b90e0e252875f072619f464c85f70bde32ac34b894112b22554295852310f20e0c4a846058e9a19e22d9c2df1c11129624c84a50cde0c1474144a58b661ecc1408605100e129444d460586d20d3a2d9c499060a17ac2d986530d9916ce24c82db0b660e442d9867d0f6a1d9c268869f066a31722dac95309f225522d9c499104a1294472866f060a255474885338a1a24da012c025023d12961c984a489db0994114448985021dec24444d5899a2712212c5ff084912963d982811b9d12266a584ec890b0e4c17786bd06aa1e74278875b0b661e5a1f3c197031e2bda1c1c3e70a650cc6131860105be0b22183c7570f721d74374848b0a5e1b5c2da84ec860b0c14244836712ba19f432a87aa860b0c1c244838309120c1432d88e4860f0c1432b848906ce0d3c3ab87b90ebe097c46785f70be22554291895712b225047408950860b0d9c33e8331060a1224183862b0b6e1b4c26a8604860f0d9c1c982ef0cfa18c424283070c550cc61b38489094a0d3c19887570f721d2e3af869d92aa135628e8952894b122425283838706228a252c48911c90cc61b3867d07260bbc318848504be0d9c46783078bee1224278842712810c161b3867d07260bbc31886790ece1d343a58cf109120cd434e8307060a1a7c198832f047603ec0a18407094a078c26a87790ee61cec389821b025617c46ca46058eae1ee43af4489891212663678b8689130d9c24c83830efa1f4432c83930cfa0bbc12e84d10c6219e424484870ece22944b0869b04be163c46786050be225b23e8c77d084e19641b383930cfa0bbc318848509e11df624c83830cb20d9c1c9867d05de097431884850912121c3be894518ae22923bec3830cde1afc1b3877d0bee233c12f8509100d1df645087d10fa6250c12f88cf09e217c42e6842d08561df44a4449986ce097424c8c5d8a12203262bc25f0bee233a3d5c2ef072616bc36487ab1561312613182ca8efb37dc3be4b5196e2063c5c540af815e2d42289c0af0a7e2d6a1c8c25d12110ac613382e884bb11941c886e1056205d4158882b0fbe1f6c12e83b10c0238a4289893a87230ac43ef87db04ba1a5c37386db1c523a1a103c5db0ce2081a158ce8b0dc2249c12e83af170e31241b3897d0cfa09741c686590722) (ReplayFast.packedGroup 6 0x3a452d8ab502961bb43a1c4031b5a2adc3598dcc8e0f0b64555870704ae1b8c6b34707854e06fc1d842d982b629ec16c8d950552286454580e70e0e1dec12b82a7071a390c1a18d1907391c1e3718d8885b329ec3a18707151608dc3a78ab501c20b623a7ca7b0e0e2a2c11b815b007e00b43108abb0b321d3c37680cd01ba034c52d8a19036e07723a7c14b1886296a3a0c6f30dd91c1e12b815b14f600fc01686230e0e2aec654823b156e053c376873b0c4e2ad239dc0df01b6035452d8a05143206dc63346f3846e08ec3798a8a8e73128c2ae855f095212bc55b883915651cde10c8a190e67039c19dc2bb0ec909f66308a5a843306a455c40c5807e08ec3764051943206640288797018a045a0aaca2b1a9629ec326855d0c6e0ccc00282fd042e29b418f8301102900d600280f1006a0cac52081590432075201ac1550c462aec34c8034843306e40db8aab1b2a28620aac623066618fc31b890f17be1ad2002c00502a2055452d803597be2ada002c623157609f410c855b0aba00d4520833b019a087c52d815f121624342c8862700090cee13e833b047200fc2ad856102020a3c6bc8a0505f600ac3aa4101807e29b46d781e319fd00d60228219006a040464e827d067608542e385cf1a7606fc399873705a222da39bc07b036e281406b8a5a8e6734ec0cc8045006a040464e8077047235245558215007e171c2e78a1905a2214c3e48d3684fb0864195832714822a5c5554005956a0ccc326855b0ac218dc13e82fb000a036c06a8a0514320a3c1eb831a8677188c3138dac84330ccc17e821906562904383833a8e5b034406b8a19140a070c15d807b019a030a19dc33b14b60ccc17e8219064e2aac5158a6d0602193431b831f029a2a5411c803f0ab6157445a88eb11da0aec50c80d119721d4c19e87178c46164455d47078b321bce3118aba8b330fcc65583fb0b2f12dc559433b86660bf410c832715560cac52080f11afd0bf63268637138e0c746bc42199456053411c8a6d03c60c0410c87330e9e0cda13ec2391af229b40f182190e661d3c17e8a5b04fa0cec515814d066d0cee62d8d7914da0bf452d827d0472078c10c87330e9e29040a3833684fb0c0413e815f14550bf655a80df02a229b40f18daf047200fc10c87330dd6188c6d6427d85f635e453683011456078c07881d518b604840cc8a4101f20cac0a388b90e7204a2002cab5047200fc19c874f0ea61ccc10c800503c632e45368dad07ee00dc1288c711565096603d8d12843f09f41958239007e0cdc19d821f14da36bc0f182fd04322a9c399873b0e82096406880d701ba28645028a8b07af01ec05042598d2e156c2ae86f307e6096455d85970b32247a12cc25905b22a2a13ec32b0e9e1c4c39988b9001e04a40cf8ab8843f0cac11c803f0ab6158419b833b05f635e41088d9b151609dc55d80dd05aa1d1439b88b9043e00142cb86ee825f271c4db8aa704ee062c04a40519432033c01d81990aba15840078051037e06d45208ab914b603ec0a28a2b043a1c0c39b812f14f608c41538706843b01e42ae855f1a5a377c55a845108ae37c4559412f80561cb4097827d153504be38b863f0c9a19142ae863704720cac10e86ef025e0fcc25183d706270eec559427d81022a9c189811d14da0bec13e8d60917308e419582188e0f066450c80cf0f2e1c1c3a4855d0ac208b462f8d4b046629b4545827905a901462e385cf00a20b446a582cc80a328645558d9500f2033c0cc88530e061cdc007855d0ac208c453d8051148203ec1968a2b043208e411a8a9b062629b2028ca191556365403c80cf0332214c37f87210e061cdc0228aab033218fc2e381b115721b7452d877b00a200d44a28a2a80a315742b0823114f6003c0cc8d8d18ea01440e8c3931175014610c88b900a214740e84d958aba158415382af1b29214e2ae85610162214c1538d95846229ea6c0c0d101ba28526b7c0431a91352e2ae85611a1b092c1164a779a1a29da336c0e50cd9352601a85610abe020c08180289a7f0d641c34d0d865628ea675c55d0ac2093c1164a97837e34ea513ca9714a6061c6db8a75144d338e0388073068532fe65f8a5c99bb33742038405158933766b78acc998305946434cbf949e15ec5324cb380e2365a655c401080e2ada654c1690d620d22539c55d0ac234e2511c3eb1565127e2b38a73093e288a650c169069201cc2754c939b32288263ac16d02e232724e7c9cf152131ce0ad80151a0531ae0dd8c6098af24bc1c78912988703cc2674c3b8026319212cc2590ce126de2ad8561136d10de502843715692f862e385c1170f1abc314441b883619c2558c06d00d619c2557c63f0c6e188435a4a8388820f3225bc55d0abe12dc1f64a8182b207524f1ca81149910d64fa8a45086a29024e7ca25093e2a2a4bfc55d0abe25fa4b9c51912e5271e2ad8561051a26de128820c936b17342ad85c10abe10444c3c44b07a125c622880c890eb042443a48fd91fa25e24a4c4190ce1181e2428e850c0d251606b814b030a072247ec391139d22fe0788e429147105c660486f872225e234fc4650b6a2092232c69f08c916a62d485ab00e9210e349848d0fa9206e7128c548faf168c72f45e78bce081470147d5808a0124262478b8a8e2f8236bc7d50fae01d22dbc0a30152)) (q (ReplayFast.packedGroup 6 0x327450c81090eca2904153821e81331be437e874901fd01561238243013100160088a9b029a03f40e480ad155606640e9855d0ac2041c37c8745025e01543cc8a7b000a0a9c7028a1903462ae202ac0110226193431b831f14da2a6c0a68a8b0372015471c8a0480ab00b413c809507ca1f1c00580550dd906e60fe880f0a0e205a097c0110226156c2b082fd151604bc108832304ee1e9c53d82d5054e0aac6848a18825f004408982fd15360534016864d0ab6158431b831d02360cdc2c0875301f2001c00480fb19721e245208599140a2aec04a82770cd5046e1ac80370b8e173c2ae8c5f14f60cac520804510ea0b2c1d5410780222a6c0a687510e1a0cf408b811b09a203ec55b845d148103f60088a9b13de155439287270e8e041c53680ff05f603f207fc0111536044c17e8a8b04860534016855b0aba15842af8d9b04220c8c1078abb04ee29ec03983e905aa2acc15583eb08be286207ec0111536044c2aa89ef020e29b417e8a8b04861c943a887230e160534016811702360cf419b800701f603fc07e867d0cb21bbc520879509a616643d0869a820f1c943a887230e561c2c0a6802d047e0c046de8117067a0cdc003800f01fe03f433e86590dde07dc0fd86f50bae1e1c1e040ad834a2ae2008c0ad14b60624412855b105a157441780110c422aec41585910a0e20c4372883281cb0a7c1c240c581de03a45028a19018a01e404a40ad9886004204dc063037a04da04cca8b0c4a2aea008c09b151629cc53d802d007e004439580b5046e026452d814b156a02b40728aab020e0aac50c82a703821d9467d806d00d211442398ab70d6213aa083c0ad19a9039611b803f0552335204cc4cf01362a2c5398a7b00221cac05a86f701d603945028a19018a01e421b8098820306d40ec40c58ab6158413b82791aee29b205ece0f0e05026e04d8cc114b5026e04d8a19017a281403c80110e5629cc53d80b5007e02b455a86f7005a052c097818514da025c11a86ef0e4a1c0c08081a1018a2aaa080c0b308e2072a062c1990e6e341452040bd8f1a15842ad828f14da29cc53d80110e562a9c6a682771c0d026e008872b14e629ec05a870b0086031453680bd14b6052c04d803300f6327407c83d7154e0c0c0c38116813700b45398a7b00221cac05a80c514da08d4056803f017a296c0a586ef0e4a1bdc5028185020209dc21b809a820329b411a80e704ae0ba438f82a7155604041968a4102b63624371877b073e041a062c04304ae00442ad8561006e23d4106828f061e0bec13b8a05154e06441f2814310ea290205ec1b31ae902d655a855b0ac2038406a80db1516286450283d7051e09645538a6d04ee3532056c3f3037100465398715022600b453d803f016a29040a186f303861bb40088ab501b607745024011802229ec05a8a4102861bcc016803f0e2a070c37680cd01f602f415380cd0e2a1da420b840b08322adc5598abb1abe12ac2bd8199015a0f7c4b88a18802329ec05a8a4102861bcc016803f0e2a070c37680cd0226031450281dd00222ad20eec64d0ab6158407080d501be2a2c50c8a5b04ae0a3c1eb816518d9004638a80b50386290453d87350ed202f420b840b08322adc5598abb095615e42bd801107b902f653d80b51482050c379802d007e1c540e186ed01f618fc32686450aba18dc05e8ab71b4a0eec55982251abe0cb40cc8aab0e6e2a2c06e827c817b29ec05a8a4102861bcc016803f0e2a070c37680bd02d203ec0a1879b025a06641968aab0e6e1d3c54541c3948215742af83f30372070c0ee8abb07f62acc1f583ed08be128c55c8a1903521e6a0eec25b0d6625220e1c3f30c7e1934322855d0c6e077455b40c594f602d452081430de600fc01681c3018907761fc8da50625070e380806d019a1bb40dc80e901e6286452d819b0f2d06e62ad855d0e862ad2062c0b51482050c07d8715018a066455c819f04f9031609580bd8e722ae205ac70102b60b645558707017a2a2c05a80c5140a06e450c81c30576030c00e8136818b1c0416c8aab0e0e02f454580c507e6019c05a815b1b12011453d803f0e6a00b42ad8561051e29b40f18235043616a455d857b156610342058ab7156a053c39d86ec83731c0416c8aab0e0e02f454580c507e6056c6c48a7b007e00b40678797033204f426e8ab7029e1d02062c0b504ae056c0228c7300ea06640dc81c30066296c50c8a050e5a1e5a05ac55d0abe01b407380f501da286455a8a05016a11442298a22817b0b64555815b14f600fc01685c70b9e15742af82d3046e031416581c30eaa077403680bd01ca03a41f58a5b156a2acc0a58d3283bb056c16c8aab0b9e171c16980c50596070c3aa8a7b046e00fc016855b0aba077452d814b0dda0fcc2cc88530f9107760ad82d91556173c2e382d3018a0b2c0e181dc8eab03343a7c0dd03ba296a062c2d91556031406680d901ba034c5028a5b143201ec0dc80c2818b29ec11b82d91556056c01f802d018a1d54429874f0dd9214e2cc86af15751d5616c8aab14f600fc016855b0aba1d5437683f30b321f266e68aba8eab056c3a7c14b18d2296a062c15b00d60d2453d802d0d5e2aec2cc80c5029e1ac455b470785b22aac0ad8a7b007e00b42ad855d054e1c1c5458237055628640e18137003a030c03680cd01ca) (q (ReplayFast.packedGroup 6 0xd2089c4b31b2d03f622885270a69025e50384571419014602880050226025c07e40ff8b8e173423440fd8ab603ae6a18a5c812f00145bd8005012e01e603c8004812f171c2e080970157057c6438628812f025c0758cb303bd025e05580ff145a2b0c2ad855f012e12cc1e64097940e00b407e84050b9a171c055846701aa00ec2ad855d0862025c70d8849108e1be455f8595029e1bba07ec0ab0b8e17342ae80fd1579044e02880ab000a00e431f85c70b9a156c2e0855d0c6e0f54089811b00f22dec2338ac91c36212442387c10b22212c35a862909661e3a08dcb7b14bd044e02885cd07aa171c055846f08ce208a083c05b03bd03fe2e385cd0aba03f62348c88818b17c436840b58ab6157c2088a8280a302ac00285c70b9a157402880b500fa37ac2348c89006a18fc05a809b0c96157400285c70b9a02ac03e8deb08d232242628ded03fa03142ae80051912386c04a40c58b8e173405584690c9613c44d58503135d02d600289b51b2d02b64d28cce806b00d45638453158102565658095094e12a45214095957e12bc523405180ee02ac00285c70b9a298c510809508d2297c22a855d1912288404a8a5f14c6173432584f10326150c02889f68137011404d40518c7e192c02887e7098a026e084809a812b156c2af8411079a110404a4099944202560c989f680f3156c2af8de680ef36c400240518c7e171c2ae8561135a333c4dc89b30a621dec44386dd075206d44638231122a085c527403588aa115c55e40118ab6157441e40058b9a192c2788ab9000a28ac31f85c7020635bc0088a0514ea01f402280490d6e1f540c18a4108da130c39c852d0fd900460028a2b1ade023400885cd0b82113450c8ab90b8e2ad423484370a8611544c84011800a28ac6b78a19019e2ae400880f301ea296c54581a30a8a063410e87010dfe1bdc39080c50396054454d4011800a28ac0088163082e17342e0808d089a35bc50c80cf00f22ae42e3848308a211b425b8a41035202cc37f8721006a077c52d40358a8a06340a281ca80232ae40028a2b0c7e192c55b80110a8207845358a5b097e063442d401b82be3802008c4a3094e2acc007c55d0abe200a003c04510e900160038005001e062452d400f801e2a2c0808aab0022281407585c70b9e15742b081df00de05641168a4114f60b246694011800e00140c28a5b020200440038005001e061452d801b14f62a2c54d85c70b9e2aac16482a9064e22da00dc5c70b9e15742b08da303ae06d40d982cd0461003e003800500222a6c2ae8561001e28140c2801b14b5003e0088a9b0aba1584007801b806a343453d400f800e001452d81870f1a2a9a003c0111536044c121823f15160bf45364005800a2ad40088a9b029a001c52080fb0036281402881170e1e003c397807680a3004454d855b0ac20bec18082ff14da2a9c14a82108037001c52080fb000a2ad40088a9b029a044c2e385c101b6003c08b82fb060229b417e8d9b0c51003e07d803d156a004454d814d005a15742af87090e1e1c4c65c83f31b5a0fdc55983ed094604b41958ceb14f5001e0028ab500222a6c0a68113005a19342ae8637008a006c02887530e1e02640038a1900761bb4395809514da0c7c180811701f2003c0fb81fb0136281413c8a8b102a055438b8338813715842af80330be502560028ab5013200b400d8011153605340038a1900761bb437b80510e1e011408985c70ab617042b0855f006e0bf404d82fb022e03e4004802900fa281404a82770cd618a204dc01102260bf4545803b15360534016855b0ac20c8c1088a7b04ee2612003c045000e29b401b8874800f0144387809b1516001455a8099003601140088a9b029a00b41808117000e003c43a86ed00661cac502827903ed026e02280111536053408982fd14da0c0408b80f9013621d204cc0111536033407080d501b6037c5458a19140a296c01a807b036e29ec15c80c280a3001455a872f00a201de07080d5016a2a2c50c8a7b00ab092c15c877e80a300b40028ab50036004454d814d197200fc53d80111536156c028832314da0c043dd4051822619342ae863718be0c7a00dc3f308060fdc2cb8ab6800b004454d855b0ac2001452d80f300360bec1808a6d0886083a00dc0110226193431b8051063e006c54d805502aa202a02aca6d140a173c2e08a8b053e09e44024051800a296c00d8a0500ee004454d8055029a00b42ad855d0ac201446cd821106462aec13b8a7b07ca00fc37688150b26204a028c00514b6006c502807700222a6c0a68099143202b40da8aab1b2a0142056c0991432004432681130c6e0c7417e800514b62a6c0568a410432355c194811b155502b60798a808133004432681130c6e0c7417e8037000a296c54d814d0086020c0d98875193a2ae452080f90e72045c1c1870903561c4c555811b0259006e0028a5b01e60044089864d0c6e006c18f8cf7063901de0088a9b01b2033c5458a19006a06cc53d82b90c3d006e0028a5b01e635f440781fd102e141c408400580222a6c0a68113000a037406b80d11516281450c82fd00661e34021887514522ae45208739033e0e0a002c011153601540a6855b0ac203f40e480ad1556001417d830105fe29b45538037041e006c1088323052a01ac13b8a7b140a026404a807700f2) (ReplayFast.packedGroup 6 0x18443a43b580c231d21d9c0610b510eae03086c88753018440d438380c210921bbc06118a90cf60308e5486770184713433980c2331a19bc0611bed0cb60308df2864f01843a5432180c22f9a18fc0611b050c760308d8c863701842ec431380c23592183c0610e990c0e0308cf28603018464f42d980c21e3a16ac061194d0aee0308ca485730184638402980c200a203ac06100e909f636286c302fd09662fe8e688497022c21742358d820f2a118c5fb0769089624f8004843f0bc4303421d8cae15f210dc391126104be044812e8433191c02740518832014207ec6cf01f9085e2ae848883f7033c3cb41f9890a34a20fbc4851a39078e242831a83bb121419041d7890a0c720e9c4850ce50736242871a83970e8428941c98b8620ea0e1c0311b9506ee18b8784837306e44408529129d06e6295852710ed044e089837b06f2226a0dbc0611ce1067633386cc83030124022848d1bfd05560d0819d166105365af819b176504d62a68bee825f01841388df2825b042446a8d0882570e241c5835b0253121418f411788a203f429a851b112d044e1bb880c81f31c143b580b3001a0f6a073c3d9096102d635286ab0221013e0b1804e814306fc68240678bb6169c705406580c2011466b4063963a2df41578b8280c31f6c031806100ca019c3de85090dad025e1768cf0812317ec3eb40778d2635ca02acc8f1a8e08a2027cd5b090a375a025c86f10a900ce019804b019a35f2026c4f10f05012e0fe80398f0600de32585cd09e100ce01980d9006e00e46d2800f00962a3451d80d9152212ac0678a151ade03640678a15000e29440668005077e273c4288091078a06cc2288cf88097189c01cc0370066036406780db000e033452f8a4514362a3c02a8a7f00962a741958ac5148a18fc32580388097015453f8ac5148a18fc3258c6b155a0cb401ccac7097e12a44824037806600dc06d800714be03645ef8a8e806f0334673803301b2033c0038a1114a202d4003862500aa32fc5328a5d008628dc20b80cd000a0efc31f864b0ab6157453184c5095e27743f989e30302094417e8163114500ce01b8033140e27d400389f70c7e192c01c84bf009627c40698bdf13f9012e00381b313ed00e6506863f0b8e173432686450aba157c31b800f07e20eec5048469196201cc20681bb0efe282c50189fb0952151c1968918806f00cc503800713ee033431f864b006e1e7c25f40378c7e1934322855d0c6e32bc1dd403393ea00141d9803313e603ec50684af006e00e44f881a908ae01da01cc4af000a0ecc00389f70096013c066861f19f2114403b83db03561db4501871d058604b44fd832b18c227fa01bc4af000a0ecc1ea800713ee066403b8097036627c2019c033141203546b789f0806735bc4f880d30c4e27f2003c04f01ae034401c80331b3e27c43128055141e27ec05a8a070af6001c4fa8005016a281c1d98d6f13e628340cf84af08d61e6a003c0d7006600e46cf8625141e03444f8805513f602d4503857b000e00142ad855d006e1ff42b389f88067037c05080050ac200e42ad828f14e200cc2b38623159100ce06f85610072156c14780a114e2039c02a8a7f03c6010c019807b193a03e40898aad022e1ca4026809b14890136025804d019a0cb42b7411783c601340fc82771a25044e01c80a101ce033419d40778096013c03b40b588be02d2075c68305de0c1a05ac55d0abe37c2050c627007101de03b812a80f3396409440778e321dac1ed403981ba03ac6c080430142037c547803900f201da050c18914ea289203cc19f152501de01c8043006601ec64e80f9152615140e687210e26299c25184af001e2a3201cc09b147500160028e1b007101065398040807300145bd803880a32abc3384039800a156c2af85c1007217344c3403980a20014326855b0ac218dc05a803901be03740738ac5151e01ec14780a114e22aa40c78d6f145e0c8424e8303101d00e601c855b000a350c02880b50c96367431f809b0982025442d4039800a01dc6cb806d00be156c6a18079016a014401c8d83022636ec3258cdd1b3a18fc2ad855d013635f42608dab03fa045c4df851513be27843fc85950b22136208bc1130312287a089c189146103ae06e80d713f90106020803f14f9039e06f8dc081872b345258ac280a300140898051000a156c2af8a111bce2dec6b78a6514be101451080c313ee036c0aa80e7029a053c529841314c1039e0978a4d00aa293c0f18a65048200bc01c8055149e039c02185610abe020c43a8029146e03e4227832d0676295a061ca210186053c0db40c38086157c2b0803900f600a452f8a65025e293412080eb01c2294406182bb10ea295c5268055149e078c07c807b01c628842e7864d0c6e28dc196878d0ade295419083650e121ca41818d4d022e0dbc46b40c380aa293c021855f0ac200e403d802901c62884526864d0c6e36140618135146e1e343b28a550642295c1818195065a202a09ac5c70b9a157409a8e5681d7376c532812f149a09040178a5f080a03ac377876f0862386c2028a610a9a11d2075c55b008203aa0dbce1b14c104be0978b7b02aa35bc17e41558b8e1704314412f96f6156c2b08253041a171c2e6855b0b8215846d0844b051e382208dc25b19010146002855d00a211446448d970822))))) (q (q (q (ReplayFast.packedGroup 6 0x167415482ad15a916762ce8ad888d311a45bf82ab163d18b622586130ba510e6002843908662822303c4ff0c0e1dcc49284f3124513fe4b784f312b50e5630d85d284430b1c3008227044233f2171c6770cb60e5419a8bdc835f240419a88e283031b9401c86e505c606bc26f868f09ba1e0c24681f703020b941c542e78bfa39aa171c6e30dca06bc26f84dd06ce1dec1c482df05cd0b8617082e300e90b9e14682e500ce1f943e687cb0c5a1f82172c2e505ce01d20d7c6e30dca06bc4aa81af130225720d7c6e51d16134c33984ff094a19f4295866b035e141c252868f091a07dc361804f09fe076447886870c8a20ca0d7c52b0a0e0d9c496894d0d0e0e240d78e77118519f6283887e8ce7141c4c74645822a2dda27fc64502ea129625286e509fd198633088f6894b1b94252466f8d7219fc6858cbc8cd71ab432cc5df1cf5195e19f80748c8b1b941c384850d1e1e0c24685b10faa0bcc1d441cf803e073a20fca6912f90af6225841f1c450ad615a82bd0ba518ae4bc8391132d117e0588c5708bd03e63cd80f90e311896400884f0a56211229ac1091aa5045e4bc839112a9005608b8535002a22321fbcbab1c31054e29583f68297052c0a9441d8bfe10721cec253073904b60de812c8433190410c406180860182183c35f060d0cee242833a864f1b1419344438a6a00542214415983210545e0461f86b20eb2303c90309e6241a2f9c3590af1086e4bc821b11f9110635f83810881158e3ee84f989f2143428489948883158c0c1423d888208f22f7c6c51a8117ae575819316c515362a683ac8bb32b4c0c98b188baf20d44118527105516fe41585a98bde20922cec2ab1601166658282af15fd165e23288248b270a54637806b0419118e2af855d0b9a171c231458b83d20be40f7829c8b03381c251431f863e29922bec80d104e20d440f88090d02025a2bcc389070e0a54094456f8ade05a40eb456f83ae341c0ee456984ae23e22b3c36f06e622aa2b1c1fd022115366a282f903de0b2a29bc05f00b613a21ddc1f70775147e2838824831714dc28f8adf03162e0229bcbbf15e206445b5453191be239446c825d11dd14b671284088013051c004451f830a061c58144b798be07b4094449f896e127a28dc5c10b9a111228cc82909ee20aa289c5c10b9a11321f4c1d707d20c62288c3590711140e2b4895c89db1b040888781074e05f2273c265075112be514843f095d134e269893b0c5624da269c4d312f614444aa44d38a0a142c4ae44c180be016c271432b83ae0c64326828880130cac00444af8aba298c5298a5d146e293c65f84af0656246a200c2f302510a4e0b484e719510a0e1498282847b100411e8bf50482304225bcae9162606145c844b190620d2c406431786d60de4496409f813a027c3bb429f862e0a7a255c5c10b9e0a82253c5bf1c41128e25384a3032a065c56e44a7831e06240c68ae289472bd40c98b6e893f2f6c5bc819115f90e6609d81c4852f0e646614289852e0a22244c5c31cb511de0ae813a81af035c23b4401847a100206bc0dd01ad11de06b80e101b22be2237cbc1178e06ac5c940db81b611ba23ac4771675037e01e80de81b7036c23a81a3174108f6122823d048611045fc400d80621bbc37c84391baa00346874401880211061198c4d0881100611f824717ed015e01785670802015a06fc03f00762c9206dc475164d035e06d80d701be2c1a06dcaf101b62f0a06ac489093e036c06a8ad2893f2be40678b3a8913035c06f80d115b511de5cd81a917dd11d60cd819f169511ce2bd88c888e3010c071807484a3094412b812888df2ccc5c981a9178d050e0a5814288d7011c235427984f222a2235c337005207940ee414f8346066c5b44143829e050c5ce4153828a054c5b342a58ac217043268d3d025104e6152813888d30aa41568b1a88cf06fc09f445f8162231222bc5df08ed11562f58de3053d113e5ef862882b3191c31e815902ce12fa221c51f12ad0c36242830d0ca111062208443048a08dc603444388822ffc11d8c10888308e41238243180900261558008887f21c447481c7101910de62c8ce6884b128421c8193106d106652c86090c7e326a0edcc5303b60bbc1c9866e816700b441f4001807a0b3c05980010dd5046e024840f0235046625580fb0231104e2428d2083db07b4116438f871e2072206c89d024e22c21edc3f907b622644ed853113cd10160c8818b16ed0f6e1ed89d511290f6e29b8cac86ab0d5457b8bd303222dc21aac355030e0f6a1fdcb11171e06145ec43f987f214ac292851f13ad0fe61fc88970a32224a1fcc5230a3a223a197c683065d0fde294852513610fce07e888d1132148444940fd99be14ac2938523110502b629680ac802b03f428e852b1109004e009801503050fc6039843e815b02b42c589e687db159c200859c85830b0467685d286ab0d545c543e985e608321a9c48d04690986130839706a50f96242837f1d050eae21583aa87bf0c54242806f04a6375c0eb43dd80d20d0a1edcb7103162b921ecc19115e50f5e12a825b02510e76187820a83a3098c27640b1873a074445b40798a1221ba005c55b0cd21942004c2370ac61c0c0588009001601e21e5c3971aa108ae124822a8413169c10443c580fa05ea1e0c25306850eee0828e3a80c3) (ReplayFast.packedGroup 6 0x2fa21fec40307fa2faa0c2c185172d178e1f78c8d19290b9e1738bd68b6b137c26e8074807700f401d8b2a87b30f645b6418596ca061457645af855a2d022d2c24d191d0b9e5c68185161d04961b986c10d260b9c2fe86e10dc63a241c3878310860c746288e15085a06d40df81251ab6128c6e985b6835f2f240c48b84826306bc4a541258d2612fc03b87b8824704940918d5b0261167e2a4854717a9119623285b4881f12f467484bf081e1c422c0cc01168915f61a28bc88ae732cc28d43dd80d60f72271c16909c514e61f68e00820f016408344e78a1a14244c9437389ce0dca297c50911c90dce033852f06e609fe284895b04fe248a297c06702ea27021b9c6e506e5140e61b855317b1139e370837289130e9c52c86430f590dce28f8066862f0c5c46f837311e10b4e169898e88ef23944ad83351205107e5c48193161510763be8189031a2b82202c52f0c761eb21e4cb091c2e2f22199c92b09450cbe1ac8ce085df239c483833512dd0b4e1bc88f284ff1dcc4814261927a23fc49b420982b616920f9c331044e07ca0fac503131507ce16f8c910662387c6ed8c5f0911019e03381db8dc6045a075c39704c1019e033882a813f18442b883c90051019e0c7864502ea063c03340938bbe3394369841c80cf249c04f89d913da1a044e6886f123a0e4c17780eb0d86101467881db0c6216bc469873d0ca61994331860111f627ac2ad80670b4e08240f988b30bf2097c2b985f7012609fc1ea89bb134e0b4c2be409f92fa0dcc04f84e7043607d42c0865f08ee245c4e582090be214e20fac21b090a07d41b987910b461a3410a86b5083e0ccc48482ef0c0a0cba273c1f506e6107c27387ab11ba167a2c0c7ab121114e62fc88ae89cf197c33044778cbe19744e442b184da0ac204fc09f09c1110634482ef19950eee36283ba880b25ec1b98926813f1b8c372809e850b298c51981851419027e3c1882b0dca37242028c5909821b0c22084371c4a0ea423b84a30b020a146aa854f0c22185c6d9809e88ef05d41c482df09ce187c23b44a5870e0e24179820302511106252882b0dca1102222c3ad1cf111062028dc918b2130421b84410a7210842ef86c31b9238941d4867304ca18441ca8db3088914e621b84c118b23724220866b12c625f429c8946888305d46aa83a909460e241c385e104ca399a1fdc07d088235f20c3c18707f509866c7834704c110163bd87fb0639061e2028afb030e2b9a23bc4771cf1085e5508a1d15262924004821681a72d6c6108c191762303c004c0d300110abe15682af180511b62e3800f08d909e613c8c128a9f1b0c2e185c90842371a26ac14b02862dd2268c4d509a224d226ac4d513a11416016802b15c5082e129820a860b153c282850b138a1334182454f8a9e264c26889a28b0f18dc31f86b48afb196420e8c630ead09e649f8bfb04f22c322bbc411076d159e2e185c90c51129e2538e088aaf17142e586288a9f1334264899c8a431a94355815b1bb9145e0a78b208a2b2d6c5d8819b17c90fe65ec818d16210b3e07e89db113214ec4de40eb93ca276449980eb1239000e28b89a710c62732000c2cf00021bac38180031ae10f5607783d51c2503460688bc5167a2f3c5ce800917750f5668b82be86df18d431e86b486d30da42a740dd8d4e1a8432840d186de03740688b4886df2f140698b3c86d315042a28be284eb1de468942018402078a03fc5d300fe09d2182c9a90a0a274203cc30500f218dc2e086cd0f050c1601b807883eb1a04341891880f301e428a818f8dca045a04bc18d17a501e603c851503ea05d404b85e9033a0c144b0896912a2259428e84d1031d0c162f4819d02ea1ae40c7821d8a4625ca0c7c175031e19f204bc07903ea05d404b41f58a2a07d410e896109e6254210ec3f90cfa1b5c2f4819d0d72063e5f8818f0b2d07d628a85bb0dad01e628a8079012e17a40ce8606812f025c27a850512a5025e49c84f3126d01e603c8969125e025c456867d06de20d204bc6bd0bc6260c2ab852f05b618cc31c86530cce257c4798c45131a1b2424382ed129e19ec10e87930aee14844c487710b1e17ec2c383d512b101e62f183050dae3a4424286671256025c03c856704220da40fa836b8d722544268896483eb2e345fe8bd703120dac40381f510590da66ae8369113514c6472850511c10c1629782db0cce1b5c73b809700f301e44a88509104d025e4918509103d01e6340836b060a025c2be807911790dae62e88e4860b14c41b583048a9f2f942a78c3e8daf16fc299c5090a651b2626684c913a51ae626684c912b5195e1bc88e88c23081403344e78d86109c27384288acf09ac46745158a3e25ec415837b8a2a25521bac3410cad044e089883311560dd4478437186e2159c44f837b12590dc640f880706e220ca240c341067e11fa09ac6c9026911fe240847f00e90fb60388610848309041f6467f81120994014467d8cfe19f228fc51f0a1e14244ae451f8a3e20ca09ac6b9026a2fc2368c6c3196d1b262a085450a862fb235cc54f0aa23102359c20306291a6e4bd88a706f620aa33fc5410a8a2f5a33ecbd90a9e30e227bc50f09ee20a233bcb3f034e2e7a1cac613072910a62f0842880af001402b81c314dd19ce6be86fa8c8b1dd44b54305903e20c418288188b3b)) (q (ReplayFast.packedGroup 6 0x17342e08007089a0262003c03f01c6026c6d2800f0b8201040ce80070d5e156c2ae85611c72030c1478d39150a147c00086970aba00c443040c38b9e1704313829c80831abc0618e3903fa0102061c005077e17342e0844d00af000404c4041800e00042ad855d0ac203bc04d82891aaa3694218800f0082030c6e280fd00ae21642ca885681fb00042ad82250a0e2192061c55b10aa217c42d822501850266002855b0fb100c60028031008202646b5849b0de103e624d89c281c72a94000882a814f00142ad83c310a902660e9800480a30a5c3ff403f9b7636fa01ac005077e324a000c051000200d4326855b0ac21ac45ef809903c600fc25582bc8133000405881d880a300d40c08437000100fe000843d0069000601f85cd0c961704000819d0099000600080350b9a192c0c0809901de13c402881fd0dbe1404339846d015901463c180350002105c0c084e30c9a026426081b70af10006000803f9b9200d2000c099000202c401a864d0ab6158403e86b103ae164c0944001800a0efc0288dad006a1a5c018863f0c96173c2e0855d0abe00040c087d509ba137c10d809b006613141f580ff1b72038c2808471054e0b7413b823318fa1e8c01f8253028a289c16b8a771915000601a846300020a1407e86e30ef5000601a84630aba157c41c80510c7e171c3268d7b0d62026c000877b0dbe1b742f983f10c9a075c2ad85611b46083c25740019b5605140198005077e36b42aa855b0aba03f45318a33158e2a845608acf143a292422982470336000407c84ad1112222c19285650cdd0146356803580a200d400d80350c7e18dc05386b5099e03c45f040a7806a014400283bf0c7e173432585c103b2029c2248a6b097e019c2ae855f1bca29ac04a84e6806b01440538d6f042e161c5578005077e18fc2e6864b0b822a9422480ff12fe12ec0338e2b012a22444d689a1006a10d4508819f1439085e6d38050814f0a54028c63f0b8e192c2e7864d014e0d442c381d9033202c40d881b503660f5c0948ceb097e1e74168805105fa085c07f8107063a02b21a8c0a70687171c2e084cf01e603c45c340a78b9a192c2788099014e07f43c1429585de29d201fc03f007a28e2144c295073902a60fe80a880ff0a2403f433582120f12193ca8712f10bbe00c805b023d0bb658c819115a50b9673e864d0ab615840948295057b135c106415180be01743384145828a294c0a38a36828b05140a88a3c8567180467e422987de1004114426984d60ba2113c649021e3a52053c005077e029c71c851a843728044fb8a550322288210ac6c5056218742e941c3800a01d43bf81411426070c02b8ac28133364c04c41a7840a33840d081a70bd5081630285d883e7007c00b801d04d20e0a0f4c6150505074e1fa83ff157d05c621383ec82df177c625416d98f60faa0acca89142e2a6453c8009147d052e2d7858082630e8c13687ae824b262c4788335122103b6163845e81cb2ebc5ac8c1f181a002460b40b186e602c40728257068603b41a2868f0dca12fc246878281db1ac42b440e581620dcc0768bdf036212f4072848d188e389425f869509660faa072c373016203b45ef81b11336188c26a87d1097a0124078861d0c2a0494072813102b205b40b883b502960ee401486e7070212cc0ef8e471c960fac72684f912f20f6447e83910d3a107a0acc61d0c46189c1c38385051a12cc10d8c97057a13e2098c3730162188c0768bdf036213543e881250c3a1b3437340e586e602c40768bdf03620392076c373024a03b419981590302356c37d841d0ef60f6428e852705de311c098415986e6049407683330162189c09a81590dca25e41c8892b08ee10720acc61d0c46189c30a86e71a7e0e1c1c5868f0e22161c719817502da05c463c84bb064e12fc1dc8447026610bc1f082e481db0dcc05880ed1aaa385423240e58c46049426a87d101e21874313861503be0564373858b01ca15cc30140e58d7e03b42ba81fd0b6d02c6092837303a6177437284651c2a311c62881750ba21724216816f0162041c26b84b3036214e41d4858b05661b2c1c2845503d208143ad85ac816303941b9846503a624ac62885cd02ea385435f81251c660ea410a833319c20e143bd81f3016108561b9846503a6314421681751c2a1b9409280a31b52374c2a740e588ca0dcc0b78c510b9217440ba81d31c2a1774092838d036a07041d6854d05961cfc10a83a9044e079417680e506650bb63728345125617342e48c47014e36a41f182b306ce1b2c2c785b10cea0bb41a8854304350d465c4818917a10bb63bd81310afe17dc4948c990f660a041a889771a620bb428688da8b171b3468f84d48a8715142a18bcc8a9f04d410d41d3824a0dcc3c1848d188e314470a817502de0e1c0e9833303621b9c29c868f0ace1ab425f41d3870e17342e18e15091a1b0c053854f1b2236a40e4858b00da01ac2b385e701ba16b40e9875a8c0f099c6da4605831a062456841238d1e048a1eac61307a90f664bc8a9f11d10f261e48ca307b22f222d7c2a90b5d167e6048c1305562d4a281cc350b3e140a2fcccc50979052e3628e6c8287052c0a145f18b9a153a14cc28b0532174a189c4bd00920c4a26ac6330c7212fa1a1c133068512d625a8cda8287050c26a814916c50ff61fe8bed07fe) (q (ReplayFast.packedGroup 6 0x2ce01980d501be38f423a8e3f07fa151c05982371779043616b8116820f0bc424283ef0446041a051c5fd008a1b7436080a2820f0d646b640d186c20512051c361020a121407e80a280bf031409a405b808a17f436e86c100be0414242805b01560d84051c5df028a125c04d405f8dc20bc424282190f05017602285fd0dba04142618d3b021a340c02dc35903f1016616e82e5184901360268c3f0aa630f2026c5490995011e5e88329173d01163708641008a174402640458dc217f40a287828087013c0eb401380261efc287837a8033067c59c401780ce21f2009c7e50032028c00b817b0026010c70a87df0f7e14343e740438f7e02c408386e500b2005c16d8c650332016c0238043008a017402f84e900ce04d431382ef060e1bec1a4854501a1004e051805b00b2017402f8012824317f404d40a38f7e016c00c805d014602c41bf86e50692047c0fc40a387ca016c02c805d00be028c0908c3b07021012090c0a300b60064090805903aa1f143df8043008a069a051c05b00b2075412c87bf00b2005c35b836106b205140518332860f0c1c3f584cd0fd10c1e32a84c90fed0986357886c83eb38b437181f504c2045a0fac6e101261b8c0fa42618dc2024c371850b04c10ae609a80668477121419b80988403007c19b83750401024e1d3856b0c1239ac0ba84fb0832024a04ec317013a20ca0e5c43b01b9027618b82b90139032e22880cb039507962f082df1892079414e409d862e203200ec423003a19fc04e823a85fb0d145e8427b81060fda0c8c6bf0bba070a071c0e3097234ba059c27b032202ca0b0c161078106c608481b11a450bb607e8e3685730db440f40018bc2000212dc25b05710056221801485cb154c61342dd8a96152461142d790f613cc43c42cd81622032162c397071d038e0718ccc8583105c27542bf9a06397215ec68f03c5021e68d8087019507ce30a809a80170edc0054039807207ca054c5e10151021e043809a84c3098449042b5810637ea01cc53d00710a9666882c5043507ce4b4853b129d015e1aa8057030d000600081f2844f000411341e9800207a210ac00104290a7e00084b48533000414c429780020f52104c00104110a5600083ba851f0004290428980020c32142c001119d09d6000827481bb000406e428380021aca12ec0010729094e00086d0849f00042144247800232d203fc00100fd09060008e8e847b000415a423b800218b211ac0010bdd08ce0008282845b0004276422580021e0209cc0010271086e00082c0843300041a9421780020f7a05ac00101690846000823483fb000410c404f8002013a0fbc0010b6d078e00085b083a7000418a41c380020e0a0dbc0011935067600086ba833700043b3416d800239da0b4c0011bf10546000875e828b00043ae41198002387a088c0011be9041600081f681ff000422d40fd8002044207cc001061503be0008c8281c700042d040cf800211e2062c001057d030e0008306817b00043d440ab80020412054c00118f1029e00087a4813700042e940998002194204ac39b122501860d58b94805b00b416b405783560612007c00f06a9012e418881f0ee62062024c407017900fe2f0803e8083176c314403f9a3209642c440398a7e250a01bc5e104c60b7c14f896c806b145c71f4033806639040d1819f165d00ce6928bf0801f003c0c34031917a0e6c481402f92b60454477400380062fea008c24f096d003e0d281ad05da2cda006c831104a206412e881e800f15341664005873e22da001c02f0481000600081070005000600080031bfa0014000800f000500160068001800600042e3855b0b82157425984d70b5a001400d80aa800b000c01c81fd0ac2156c26b820d096600042ae85ad0c6e17043668005077e171c2e685cf0abe001c00884310a36144c63f84570c4e0ce41728e7d0a0205b41168033047a0b2c0e14011800600e4259855b0002157426b85ad03fa004451a8003000a35642128a0e801b000c0068ce6800700c42e6864b0b8218dc00186cd0099000e00283bf0006146c28980ef0c7e18dc01b83fb0f05000e0088003000200141df855b0ac213846e98d35006a299401f8ac9082e1ba42758c4702c605a427d81fd054a08443b083c6807f000400284330aa218aa01ac0010835000e00283bf006a144c000855d0ab6000c1938aa5007e07f471c403f800215742ad80030a3e0c9a01ac003002300042ae855b064e004428685be802300d4284801100022102001c00300020c7c5328dc50095000e00283bf0006188428d40038c420004552862b0872000c00680a8806b00042ad855d133100c600081510092011c022863f0c96156c2ae87d50a6e02543fb87ef0fe21fd42c88dc5197d00365588001800200c46fe800c806300c4557800c80630d0c000400f8b8e1704227400781f20012000c0070b82067400088251066141c41540078aba001c0c08367000200141df855b0dc61b943bd805708ae20b441788270bae20cc2ea865d0d0a0312006c001000a0efc28d8098800f003400385870c422a92006c007155e000400283bf0a36029a003cda70002001401f80e30d5e001c5308a21006a29941ff800f013629cc03089f7149e2844509823b019e0032007c00514c20ffc00086971b4a28dc007811914b9001e0008005077e) (ReplayFast.packedGroup 6 0x1240e6836917e21b6c0e3805083eb1b9408b8241005e064447181f50a5238541b58d2a839f17a4120802f0092064420981d903ea23a447185290b760d645f2419b8a5218920a9c153059d012612081cf03f60e342ee8cbb00ba066c3708005809200120e7c1fb06fe1b840e741fb8dc221ca0fac02f087d073e12081cf005e23ca0e7c39f005e23620c8c6e1032101461f282db090a209c41a881f100e014434086d504be1ecc140894106ce3a0a0c8c02f03220f94406852f11d10646623819100ce1b9413c4191884e13c424a817b039e02240c841cd89e21254108411581fa0aea059c48501663462025c393069e0d1c272402f80961b84372898d12f20bec41880b1048214ac0e381d9125600bc5bb4093812607d2025c6e10095039e245867b0ab23444073404b80960bec08a80b10b2d012e17d811501621a5c0258175022b1a5c08b86e10ef6085c120852b0d2e07640e68201038e04540bf8bf10a1a07ea0e6c20d04821a5c17d84c70d3212c40ec852b05f6071c5f986210399085e10682410a560bec10b838103b20d2c0e38bd905fe24ac5bb4217841a0904295869703b20d2c0e3821717e21a645f986210269085e17d81d91ab6374c339411585f6045432a8b771ab62fc2106c2410a561a5c17d81d90402071c17e42018482209432a82e3103107ee2708e15126d07de0fb8beb093a2dca0fbc49b09422dd20eecba51796067c6104095812a154c2a58b60839b02c40ec81348297052c2cf404f809e08fa097c415025e06b40d28b32825f2d2c0d08bc681b301a463b40c5818a36a204cc4850612026204acb5f0a922d72024c3a10129001600288c480871a8c35880428057091401580d9009207ea07ac42d005103be3078619013501ce3628ced01d2066c05e401b803601cc36c80d5190a389409740d5808a1b8427d40738d8a1214178809901aa01142bb8073074e34646428cbb042e07342e286211a790356249812f0c3613bc09040738d8a121417880991a9e0bc4242801b0dc2011410c84fa80b716742cc8ad6809f0abc5a182a916950096362814d04e600a200dc61b090a1b34373804f090a006c1a086e3004a18843e8402580360d040fc804f02be01e200dc01b00b60cfc039806b04020092051c21d12c214744b4402584e607e408180250051016e2d5804f067e1b8c24287d103b9006e02782f1090a1b1400d868f01460af406a8099091e03bc0eb80a1044612f4205805b08fa092c12e40ef8d1e1b14077401b809e1b8c00d80f505620776642810100f1006e371804f0036332403c401b8dc6013c17881f703ba006c03c41f78dc6088c027820d00b6104423d857103ed0836079807883ef184c3628175052a08340fb8606852b009c00f81e7085e0972027c2f1009e075c35882f10ade013e0b182c10d461b14027427f82c601e213cc27f009503360b280cc848321e443e85090ffd07ae15b867903d60fbc1204255890a1ad434684b683972e3c0c98b108017002c1e940cd816203320a7c1650781041612a86c5020a072a01ace3f029e2c5c0cf803484eb32ec0e741218d820482026c04d17c61e2c5f2423984722e92121c05f117e383416842418bc20a8a064c1b303b102f606485ff017908fe6078c1905562d6a119c6bd0881079630081e48403009c100422d865e128a10dc61d04e9084613e824083ab07f414a41bb837a2282049c489012506762f0819c827b0a6c13c413785320caa085c137027a12440858210831b118410d822d01fd0626676825c828f18f432384be819b0f740ea409796a206240ca8bd280a709f443e8d3b03b2014c047c08f012e067c0d18aef019e2cb204bc515019e2c52047cbe517322bdc0d480cf1671014e415818d1056076404b80811a76090c01e802b02061a5c13e887d17ca014c5e58dc90352051c0dd8be3167212a404184d902fa033406c808f1a1233e4237860d084e311c119840c837708fc0dd8bb6812f02341f3809684872e640c6882a847330840d48b4e8377090c11c8bc103762ee2172c97d073e2422170c65712f506de30481b685bb0b7c1318dd885b3313c0ef40418b4e0102118c47d0461037e0bc80de85af0cbc102c205035a1bea14fc19507ed016602c8bcf179a151c5e840c3853e030a16acb3d0a8e2cfa11dc48d0386314201fc5fd007d08b62e585c501d202f209cc18102ba04e201fcd19090a1b042f0804502d200fc1164013802608ea100c01304010076009801c8323004c0c842bb802619fa01fc013007d0a7e00985b4813f004c04f425b802625d211bc013090108c600983748447004c23f421f80260b82103c0131c5d04be009812e8393004c1d941c380260eaa0d3c0130751053600981c28283004c103411b80260722086c01306ed041e009833a81bf004c19640db80260c8206ac013043d030e009831a8167004c06140a380260c0a03ac0130601017e00982d880bb004c16a4029802600a202dc01300e9011600986e305e212142ef85fd0d82011426183a500ba016c6b18d6918c202f467280a30606045c6508e7500be004c371805b1ad2011408280a3091e0bc43608485074a08c41e784910bfa177c181809b0576130c08b86dd01a2358c05e8c6100ba0bec083858d19b207c414f825b02361884311830f0282140c08680db006602cc2a485530299)))) (q (q (ReplayFast.packedGroup 6 0x48201cc3a500631a2c08b80310072143c40c4039814a00c601d850f006200f4266803b008e1a2c34984e10071011e0ba84f6807b00ec287868b106100ee018803b0a4a09040ba8093029d00ee01886910d161a4c36c803b02ea024c01e80d5068a0b34058812505d6196c032808100be2a8c073403d82ea1a2c04e803d016213d40228090807707640638be503e613345f882931a5e011a01cc6930ffe1494093813f176900c6018869312c500c601886930a1e209a018c693006100b600186b4803f06d468c40198352006200bc19b1055000e3718003002e007c36186a50d6200b404c830f06fa124c24a82bb091a13bc361825d00160ae41e2402d803e000c35286b1047601e2015c0b503ea140a011c47b0461005e35886ab0d4a000c00f86e30056389401186c301fa00e409a816f12aa20ac01686fb0946020c04c80b50282123411683d1002e06940fb40398d86184c30d816900261234277807904ba0d7405a402d9056128c05a82d70b7900ae35886ab0d4a000c00f86e300461b0c357850104360a5c2b38557026a13c42468017041200ea011c6c3062202ac07c848d00f1007e0ec801f00060d0435784cf190e03cc2ab401f8332000c19f83410d861a9435586b10d5e38940d3801f0046160c0f18209036a05d40d981e1005a37b405a81f508d6090c163802a805b00b4001834105b2069c352802d0d86000c01c82031d26002a016c0030d4a389436181a7003e13bc009402b829600ac371845e80572ea45a98b0d185e30cc0158c128007000c0ba802c805f00bc1704125805e04920adc02f05a5053e01784fc829300bc18b4143805e129209ec02f09a104ae0178304823b00bc34d4113805e044a08dc02f0af1043e01784d281f700bc28840f5805e34fa070c02f0255035e01784fa818f00bc34340bf805e1b9a05ac02f071102960178910813f00bc461409d805e21a2048c02f13510206017885c80f700bc4194065805e219a02fc02f109900f601789e8806300bc4b34003805a000c1ac802f005a000c36186a50d560e2c11a84ef07ba00c408c8d08806300bc001802d07ba318435286ab0d8608d4246828f01021ac4277838b048200cc08c83dd18c200d424e83dd18c220940c98031011d00ee0198035093a097409a8954805b00bc1c38002804f00bc1c3400b83d23762003c27b02f5000e08786e30d861a9435586b10d5e0f7400180270aae159c005817501fa01f43d18d7d1aaa001c04f83b11976362a013cce307ba340430a8257042a017c0ad842b084e13bc2fc8078801700bc00183dd021e1ac43578697094e05d408e8d05099e050c06b800b0226127c0c2818b05ce140c0c38505048a00f42548e64801700bc41581130a05000e36186a50402000a003c6c3050a04640524003816a0f7408786af00061804142800b003e001c2d980a4800f001c00580030c0202d467186e30d861ac40138d010c3a017c0ad809b02a213bc03c886b19d1009e4b68601021e01042c282c9042609340f68026800f002c00f80b500060a1467183dd021e1b8c36186a50d620ebc72980070c3a017c11e82df1c8a07ac3c88cef11a201e2003c6e3075e002c05a80030c02043c3578e090082084c01381c1000d009e37186a50d561ac40f181f11bc2059403c400b805e02d400182850c020274671810f0dc61b0c35286af05f2091c005849301ea15c4014809b1b16187401383af1ca602fc3b182cb012234e2013c7af017e01ec439813c800700bc05a809d19c6043c37186c30d4a1aac35886af0d2e0eb422f8c2d186630bc20180fb18260384122802705f2091c0f1849304122ea401e8149005a05147048041079a082c0018c28805b17fc2fd85a50ec63024615857b0fc6166a013cc33185a338c1ee8027003e00b401d85ff0bf6031c11783eb16a630240a58c2b08a611ca01dc145008202941e68213027900b600f8c331826091461680e1185e100c67183dd04ee17847048253053a07fc2fd80c7029e058462f80650076050c5c5814b005903ee01786e3075a0274358845f185e043c61680b519c60f7436186971a02185430e825b00be390c0ad809b17162f4c1298ba9085a046c07d8553018e18442fa873110fa30a405884da816b0f7408786af0aae095c05a81ef04ca09a205ac6c30169080635580fc83df095c1ee86c305f2091c24982bb005209bc174410f8dc61ac41ee810f099e01e2087c61b0d86184c100809b0d560af40f78363021e0be2100c201084e10841ee848284031a9437186b108162344358806d00e2077c03c419b8332066a07ac3bd092a03d20fdc15f04fd07d6017837083e700bc4c541cf878a003a0e6c02f0715063e30a861d02d1012628f802f805e063c34b8048837301a4036838d08be180410f80b8831f1b940c7402f805e165a025c04b103106360c682a4832307cc150418f805e13fc08b40519c3a05f408483128093045c01789c080730bcc141402f8dca00bc1a6818f00721b3c13c402f805e207c017818f0a12248a017c175005d00e6370877a805f1b9408b8039005e14c408b80510dc2076401c8241009216a40e38be507ca0eba028c11703221b840dc4039848201240c885e90842073c37281d9022e385402884e10072073436d836880a31b9408b84e106d607d4372811703b2073c21085e90482) (ReplayFast.packedGroup 6 0x942fe86c1026a1b6430d8169001a0e9c0d3800705e6121400984ef04ba00ec0f380fb03a5003609a861b04820634019813d0256143c068800c8043119c00bc6e3004a17f46938077037e009c03480170041009e2fe8d27004a01dc246860b0dc6045c6bf84f10842109c2dc8134804b1b8c270848d0bfa349c349802503860082012c6e318a21382010c00702ea00e402c824103b203d40bb8345020a044c2be8c1b00f6067c0968ba2803302d40eb4017890a042a00ac3db188a0192005c12500322cb40d18b98801300242a380e480132eb46058b57182a002460e40058482099c36285e1002a005c1ac81d9005e32440028021021234ec29a817d0116063c0b4800b0bf608ac027814110110086120801d80ae1452002c017005e01640ec83590dc6090413386c504a600140c08139004d00161338253002e00bc02c81d906b21b8c12080051cc2009a002c1d9002a099c3628d3b000a184c06286fb0091001602c801703b2099c1298179005e0d6464886e3048200144a3897d00422302002c0050099005e00a80590dc6178413381d9004a005c0848d3b02fa000c12981f9003a00b402e84210c220bdc701807906461a3c468879119de116403680ed0be21bec415402d80b21b1400b8109003a099c07780a9057e09641b2401d8d8a038a00bc02500b2076436280170d461ac435480fd03aa00740be40258bc2099c362808b00fa064200ec26703f2090412980c319f6018200bc05903b21b8c03c80590d8a1a3c00b8e611c3a0074189401780b21a3c37185e104ce179406b8003091a041c016806301863974466401583b2016437182670d8a00941be802f002a0a4400b8111016500560128359005e324402c86e3048204bc00a80310c2617fc0328181024214ac2948095119500c613386c5018a00c200ac025005e0df402c86e30bc2099c36280150c2605a400b825307b606043478050802f090400b806502460b5a00ac0590dc600c42e485ff002a3144032403186b6178402c86c502d202a470486a70d42037407e84ef02f900be1ac837d0bc2016413386c500e6033c04785c9005e02f47028cfb00d601046ec825301d500be16f82dd0662010419140258d8a0094067896d0095009602c86e30bc209040188109005e34ec04c835f0142075c01280c3076100962048e1d004a0052018c24107ee00be02c86e3048200bc03a896d006101d61338075190900be017852b02b620d203ac35f00b21b8c13386c50762096416f811901aa0314704807501b901860498035053e203202cc0af00b202341a28105010e090404881d900c10246043808d020a0d1402c8091025a00e405f4091848202440d880c71c922d3a063c1ad034a2cd2048c239035a06ac594406183ba06940304059815e02440578241011a016462d8345020a07645d3405980b207040484059818e02bc120808d01ea0d1408282670d8a20ac0ec8ba7027e117402c80cb0c4e181a065c535091a049a063c08d068a041413386c5016209040ec80f501220f245d38535027e11742468117024e0162043c08d010e02c40ec808d010e0d1408280b104822f4406380cb038e0de460d811501ea308208ac90907360e7c46080390ef5021e1338087017e06dc059c25301ad021e04380af810202fa043c1d9048202341a281050d8a2f4405f85e10bfa00e40598087015e2022059c823038e251a017c02f105502461ac86c5019e0242047c2670d8a093c08c8cfa811b17841be808d1a2a02cc05f408d84ce0df464282df00620e9c05f403184ce0df46428031076101ee1208c1b169a068c0d48bc91a462e8a013c19900ca009c02bc1550ced009e0cc80650a29006e1ac801a800f04540ec8006801f09f412081cf001e0424046808e800f001c013811500f6052413e824101321f4c0dd80cf0206015a003c027022a09f403d82410292001c19a80cf07ed001e08a8007075e1b8c1a2400780f6009c08a800707920ebc3718104800f01ec0a48027022a090462d8103000d05061028ce0824f38c40624125803206940d68b22824309044a3853f12f901ee2cb800d00f620ac2858e15104104560588048820b041423b81250a0e25e2082c4770932049204fc8c1013e143c40440f98a661f72076c2bd0d5204d204ac04d055a025416a8b3a81c71aa407140eb9c3a083a031c6a1020900fe2348062806300c401f40218332008200ec5ed003900660d5801881cf1b0c34f40d584d60792065c2cd087d030e0b6819c81570e3407640a58d1e030a010c2a701950076010801c813b1a3c2074099813a02645aa81a1186102765e98b37035a2f6204cc1a51d19024e1fb8ba705fe00d2014c66d06ce033c2968083020600a40bd82750e66181c0498dc9026a0472049c083020614b4014817b04e20622048c7330c0d020601888a480cb054c1f9405f8ba2267a016c6690b4e00b2025ce050c0d00360068826808f062409a400d801a20d402385231055011e0238809103e003441a868107961ecc14082c5009618bc3db4049809220aa025c0471012207c00688350d0203ac03d86c7008e202440f800d106a1a041e587b5104a121c025404780f6011c28c404b84662062023c00d106a20ac2918047106a207c0fa804b100d011e03d816d0a16208201ec5e10c3600aa006c6e3001900ee2f086c1022a)) (q (ReplayFast.packedGroup 5 0x46c042828b0c92190c32782f5029a070c08c83ad1b0a071200dc0130016003c0c0806702861bec0d380a280270764002400f800e075c17980010016003c2518dfd17be069c01282d90ac5003e00381d705e60bd40d38e368003002c003806f00d20d0400080b51afa003c1f481d70b4e39740b384a2801f002c00080b502be058c37180050026003c0fd40138bbe03e2000c0010c46005c000800b000e0d040098e5d0042057c0ab801a804304a414681d68027001c00082df00261d642b6800b0682059c0b185e1002e001416f845f1b0e001c30a8021044e025c08d8ce080431854361810d085607a409b83548027002c003834100de12143c885a30d1a370c11440018bc2005c005806f00021e442d185fb03a2382434f86c30025000603480010042057400a800700de002c1a08163096e15b400284df00ce17840d3822703ae046c05186fa8043000400285e100de003c033801b037a06fc159845f06d1006e00285e1001e019c0058007068201a40b5869f002a001400381730036117c1d683688037029c01b4015800a18042ff8444801f002c0038341090a1a3c3e881331ae6183c0a382248003002c003834100d201bc0d8810102ce057c06481d90dc612dc0cc80ab02b215b4007809d00020292007c00b000e0d040cc86e301560394069854100cd002e00b80be800b00141d78005001e040c3e98d3b00160902007c005075e0904007827d0016033c010400f800a2d1c0bf845d021231dc09f8cf500e2022400780b50bc2094c10885fb07d6234434780be801f001413e800e800b006c00a80050482009c0058c7700d235f401740278036005413e8241019e009c0108083021231dc096817d00d209b40a88e10804f020c05f85c30c32009c22e81091a0a1c44278817c804f09f4067801b002a0084120401b8206090469d80150016020c0be80bf0036001413e852d01b6037c13a81cd090a011c35181d4803709041728052802b009c69d835f06b202fc002827d048200541fb8113023a006c0218134802b009c08183b106c20d7c1ac80bf04fa020c06782c3005205f429683f901be07c400a868f02461234144401580f207f400a402786b209f401380cf0945009e0028359071a0904116802700fa03646324035868a04140e68113035d00ce12882e880630d5c1d68263016900860108ce0805f0b5c251402d839606540cb8ae6804f0a7c01a40258d5a159a007c04910e60ebc00780cf06a9002600480d280431bec0d281ab0bd500763118e5c802f076c3e1800d8bfa00347378421021d002e005801c801b04040064013828a05c404d400d9c4a008400b86e3022e) (q (ReplayFast.packedGroup 4 0x180400084a30476040464381df016e060a009c0170012003c00a8013000200b425181010192321c0ef80c10442069c0564015800e02d418782dc801f005c004800b000e117c1d6800f004608dc6d4853919c1003e00b800900160044001800e8023005c00486a50015003e2b185df000e121407e82ed0f62081a004c00b001e002400e800700420062004c00b001e00943c880130012004403380010276001c00d80270052072400a836f1cba00f409481d70c5202d4143833101fe0ad2014c0e903720132013c013001e00240088067003600041cc401b804a070400d40258016001c01285ab0492397409440258016001c25b85a304a9006e1d686010016001c1658c49006200ac0eb86211cb900460058007090a1a3c3e886190b460044307862300360eb40df81c100be0cf200dc007090a002c3e8868f0c42188c30785a30002072430c80b9003604240de80f71c6e1b0c24681c300fe04dc07083188037001c242800b0fa200040e485a3038a02ec04e4009801e004c000800b000e12140d881010192135c64381df01e60024033868f0fa2051c6b986190c1e0892004c1990016001c00d81d71cba168c00881b90011006e05a81431922015422f8008801f004c005800f030210dc009800b001e0604000813b016a17840a180070036) (ReplayFast.packedGroup 3 0x490002000c003892b000a016401a40058006001c05886e30009001e003800102ea1a7a003c0030002001400680450ac5000e0808009000603cc0ec84cf000d002666086150002188c5ef80f103c20764058801f0366020417881f9006609441ae82d104aa02fa001c00303b2001e0f080010162007c0d98131013e0bc46f681290bc600fc0c9805a80070004066816504c234642b38ded03b205d400380d68003000c0818001023d001e2ef844a8007039c00b80090016001c2428011001e000c176400f8026005c004800f002a001c242801101fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20132 : (runProg 6 (evenMask 217) (s20132,get4 s20132 0) p20132).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6523 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h32 h46 h64 h77 h78 h91 h96 h106 h111 h112 h120 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s20132 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4740 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z892,Z5990,Z892,Z892⟩,⟨(R u4 Z1834 4),Z7568,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u120 (R u117 Z2836 117) 120)⟩,⟨⟨(R u65 Z208 65),(R (R Z4990 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1101,Z6430,Z1101,Z1101⟩,(R u120 Z2072 120),(R u57 Z3011 57)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1302,Z6809,Z1302,Z1302⟩,(R u46 Z2356 46),Z3384⟩,⟨⟨(R (R u77 Z649 77) u78 78),(R (R Z5641 u32 32) u96 96),(R (R u77 Z649 77) u78 78),(R (R u77 Z649 77) u78 78)⟩,⟨Z1535,Z7108,Z1535,Z1535⟩,Z2645,Z3741⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z944,Z6110,Z944,Z944⟩,⟨(R u117 Z1905 117),(R Z7702 u111 111),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨(R Z275 u78 78),(R (R Z5116 u32 32) u96 96),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1126,(R Z6522 u111 111),Z1126,Z1126⟩,(R u46 Z2154 46),(R u128 Z3083 128)⟩,⟨⟨(R Z490 u106 106),(R (R Z5509 u32 32) u96 96),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1339,(R Z6898 u111 111),Z1339,Z1339⟩,Z2406,Z3469⟩,⟨⟨Z713,(R Z5673 u112 112),Z713,Z713⟩,⟨Z1573,(R Z7235 u111 111),Z1573,Z1573⟩,Z2694,Z3859⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4846 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z986 4),Z6202,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1963,(R Z7834 u111 111),Z1963,Z1963⟩,(R u121 Z2937 121)⟩,⟨⟨Z327,(R (R (R Z5240 u32 32) u96 96) u112 112),Z327,Z327⟩,⟨Z1169,(R Z6642 u111 111),Z1169,Z1169⟩,Z2239,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z546,(R (R (R Z5598 u32 32) u96 96) u106 106),Z546,Z546⟩,⟨Z1436,Z6961,Z1436,Z1436⟩,(R u46 Z2455 46),Z3545⟩,⟨⟨(R u77 Z745 77),(R Z5755 u106 106),(R u77 Z745 77),(R u77 Z745 77)⟩,⟨Z1726,Z7425,Z1726,Z1726⟩,(R u117 Z2738 117),(R Z4008 u78 78)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4884 u78 78) u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u53 Z1038 53),Z6330,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2013,(R u57 Z2953 57)⟩,⟨⟨(R u4 Z353 4),(R (R Z5340 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u120 Z1215 120),Z6737,(R u120 Z1215 120),(R u120 Z1215 120)⟩,(R (R Z2289 u106 106) u112 112),(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨(R u68 Z586 68),(R (R Z5617 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u77 Z1487 77),(R Z7028 u111 111),(R u77 Z1487 77),(R u77 Z1487 77)⟩,(R u121 (R u117 Z2551 117) 121),Z3613⟩,⟨⟨Z811,Z5809,Z811,Z811⟩,⟨Z1796,Z7455,Z1796,Z1796⟩,(R u120 (R u117 Z2783 117) 120),(R (R Z4448 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z908,Z6006,Z908,Z908⟩,⟨(R u68 Z1848 68),Z7588,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2846 117)⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z5006,(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1108,Z6460,Z1108,Z1108⟩,(R u57 Z2089 57),(R u57 Z3015 57)⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1315,Z6829,Z1315,Z1315⟩,(R u46 Z2361 46),Z3412⟩,⟨⟨(R u46 Z665 46),(R (R Z5646 u32 32) u96 96),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z7125 u111 111),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,Z2661,Z3784⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z964 u91 91),Z6130,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 Z1913 117),Z7733,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u120 Z2908 120)⟩,⟨⟨(R Z280 u78 78),(R (R Z5121 u32 32) u96 96),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1134,Z6546,Z1134,Z1134⟩,Z2196,(R u128 Z3090 128)⟩,⟨⟨Z514,(R (R Z5516 u32 32) u96 96),Z514,Z514⟩,⟨Z1347,Z6906,Z1347,Z1347⟩,Z2410,Z3488⟩,⟨⟨Z723,Z5705,Z723,Z723⟩,⟨Z1599,Z7248,Z1599,Z1599⟩,(R u120 Z2709 120),Z3868⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4854 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z999 68),(R Z6222 u111 111),(R u68 Z999 68),(R u68 Z999 68)⟩,Z1973,(R u121 Z2941 121)⟩,⟨⟨Z332,Z5263,Z332,Z332⟩,⟨Z1177,Z6666,Z1177,Z1177⟩,Z2243,(R Z3180 u64 64)⟩,⟨⟨(R u4 Z555 4),(R (R Z5603 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1445 u91 91) u96 96),Z6977,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,Z2461,Z3550⟩,⟨⟨(R Z779 u32 32),(R (R Z5768 u106 106) u112 112),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1744,Z7434,Z1744,Z1744⟩,(R u117 Z2744 117),(R Z4193 u91 91)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4901 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1059 117),Z6358,(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R Z2027 u111 111),(R u121 Z2974 121)⟩,⟨⟨(R u68 Z367 68),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1229 u96 96),Z6746,(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R Z2293 u112 112),Z3337⟩,⟨⟨(R u68 Z592 68),(R (R Z5624 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1505,(R Z7050 u111 111),Z1505,Z1505⟩,Z2581,Z3644⟩,⟨⟨(R u65 Z845 65),Z5835,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1813,Z7462,Z1813,Z1813⟩,(R u117 Z2787 117),(R Z4556 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4792 u78 78) u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z915,Z6042,Z915,Z915⟩,⟨(R u68 Z1857 68),Z7641,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u120 Z2891 120)⟩,⟨⟨Z243,(R Z5022 u112 112),Z243,Z243⟩,⟨Z1116,Z6474,Z1116,Z1116⟩,(R u121 Z2125 121),(R u121 Z3036 121)⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R (R (R Z5441 u32 32) u91 91) u96 96),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1326,(R Z6845 u111 111),Z1326,Z1326⟩,(R u46 Z2365 46),Z3418⟩,⟨⟨Z669,(R Z5656 u112 112),Z669,Z669⟩,⟨Z1565,Z7135,Z1565,Z1565⟩,Z2668,Z3830⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z969 u91 91),Z6150,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1924,(R Z7738 u111 111),Z1924,Z1924⟩,(R u57 Z2929 57)⟩,⟨⟨Z302,(R Z5158 u112 112),Z302,Z302⟩,⟨Z1155,Z6582,Z1155,Z1155⟩,Z2210,(R u128 Z3097 128)⟩,⟨⟨Z523,(R (R Z5544 u106 106) u112 112),Z523,Z523⟩,⟨Z1364,(R Z6914 u111 111),Z1364,Z1364⟩,Z2414,Z3495⟩,⟨⟨(R u77 Z732 77),Z5724,(R u77 Z732 77),(R u77 Z732 77)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z7262 u111 111),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,(R u53 Z2725 53),Z3881⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4859 u78 78) u106 106),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u68 Z1008 68),Z6302,(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z1977,(R u121 Z2945 121)⟩,⟨⟨(R u4 Z339 4),(R Z5295 u112 112),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1181,Z6713,Z1181,Z1181⟩,Z2254,(R Z3232 u64 64)⟩,⟨⟨(R u4 Z563 4),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1470 u13 13),(R Z6989 u111 111),(R Z1470 u13 13),(R Z1470 u13 13)⟩,(R u46 Z2469 46),Z3583⟩,⟨⟨(R Z783 u32 32),(R Z5786 u106 106),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1763 u106 106),(R Z7441 u111 111),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u117 Z2751 117),(R (R Z4426 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4939 u32 32) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1067 117),Z6378,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2032,(R u121 Z2981 121)⟩,⟨⟨(R u68 Z377 68),(R (R Z5350 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1268 121),Z6781,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R Z2342 u110 110) u111 111),Z3355⟩,⟨⟨(R u77 Z639 77),(R (R Z5630 u32 32) u96 96),(R u77 Z639 77),(R u77 Z639 77)⟩,⟨Z1509,Z7073,Z1509,Z1509⟩,Z2607,Z3722⟩,⟨⟨Z859,Z5954,Z859,Z859⟩,⟨Z1817,(R Z7480 u111 111),Z1817,Z1817⟩,(R u53 Z2817 53),Z4600⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z938,Z6070,Z938,Z938⟩,⟨(R u68 Z1863 68),(R Z7657 u111 111),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨Z251,(R Z5041 u112 112),Z251,Z251⟩,⟨Z1122,Z6500,Z1122,Z1122⟩,Z2140,Z3072⟩,⟨⟨Z462,(R (R Z5474 u91 91) u112 112),Z462,Z462⟩,⟨Z1335,Z6886,Z1335,Z1335⟩,Z2402,Z3427⟩,⟨⟨Z705,(R Z5666 u106 106),Z705,Z705⟩,⟨Z1569,Z7193,Z1569,Z1569⟩,Z2680,Z3840⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4841 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z978 4),Z6182,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u46 Z1942 46),(R Z7760 u111 111),(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u121 Z2933 121)⟩,⟨⟨Z315,(R Z5214 u91 91),Z315,Z315⟩,⟨Z1161,(R Z6618 u111 111),Z1161,Z1161⟩,Z2225,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z541,(R (R Z5590 u32 32) u96 96),Z541,Z541⟩,⟨Z1418,Z6937,Z1418,Z1418⟩,Z2418,Z3503⟩,⟨⟨Z737,(R Z5733 u112 112),Z737,Z737⟩,⟨(R u65 Z1698 65),Z7414,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2731 53),Z3886⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4863 u78 78) u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1015 68),Z6316,(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2004,(R u57 Z2949 57)⟩,⟨⟨(R u4 Z346 4),(R (R (R Z5314 u32 32) u91 91) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1207 u32 32) u56 56),Z6722,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,Z2267,(R u128 Z3244 128)⟩,⟨⟨(R u68 Z577 68),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u77 Z1476 77),Z7004,(R u77 Z1476 77),(R u77 Z1476 77)⟩,(R u57 (R u53 Z2518 53) 57),Z3591⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z5800 u112 112),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1782,(R Z7450 u111 111),Z1782,Z1782⟩,(R u53 Z2763 53),(R (R (R Z4441 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z4981 u32 32) u96 96) u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1088,Z6416,Z1088,Z1088⟩,Z2060,(R u57 Z3001 57)⟩,⟨⟨Z387,(R Z5376 u106 106),Z387,Z387⟩,⟨(R Z1282 u91 91),Z6787,(R Z1282 u91 91),(R Z1282 u91 91)⟩,(R u46 Z2352 46),Z3375⟩,⟨⟨(R u77 Z645 77),(R (R (R Z5635 u32 32) u96 96) u112 112),(R u77 Z645 77),(R u77 Z645 77)⟩,⟨Z1519,Z7080,Z1519,Z1519⟩,Z2613,Z3730⟩,⟨⟨Z887,Z5974,Z887,Z887⟩,⟨(R u4 Z1827 4),Z7520,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2821 53),Z4613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4749 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z895,Z5994,Z895,Z895⟩,⟨(R u4 Z1836 4),(R Z7575 u111 111),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2843 117)⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z5003,(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1104,(R Z6438 u111 111),Z1104,Z1104⟩,(R Z2078 u112 112),(R u57 Z3012 57)⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1305,Z6819,Z1305,Z1305⟩,(R u46 Z2358 46),Z3385⟩,⟨⟨(R (R u77 Z650 77) u78 78),(R (R Z5642 u32 32) u96 96),(R (R u77 Z650 77) u78 78),(R (R u77 Z650 77) u78 78)⟩,⟨Z1544,Z7109,Z1544,Z1544⟩,Z2647,Z3756⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z947,Z6114,Z947,Z947⟩,⟨(R u117 Z1907 117),Z7718,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨(R Z276 u78 78),(R (R (R Z5117 u32 32) u96 96) u106 106),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1127,(R Z6523 u111 111),Z1127,Z1127⟩,Z2189,(R u128 Z3084 128)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R (R Z5511 u32 32) u96 96) u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1340,Z6902,Z1340,Z1340⟩,Z2407,Z3470⟩,⟨⟨Z714,Z5677,Z714,Z714⟩,⟨Z1593,Z7238,Z1593,Z1593⟩,(R u120 Z2697 120),Z3860⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4847 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z987 4),Z6206,(R u4 Z987 4),(R u4 Z987 4)⟩,Z1966,(R u121 Z2938 121)⟩,⟨⟨Z328,(R (R Z5245 u32 32) u96 96),Z328,Z328⟩,⟨Z1172,Z6646,Z1172,Z1172⟩,(R Z2240 u111 111),(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u4 Z548 4),(R (R Z5599 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z6968 u111 111),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,(R u46 Z2456 46),Z3546⟩,⟨⟨Z748,(R Z5756 u106 106),Z748,Z748⟩,⟨Z1729,Z7428,Z1729,Z1729⟩,(R u117 Z2740 117),(R Z4028 u78 78)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4887 u78 78) u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1053 117),(R Z6338 u111 111),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R Z2024 u111 111),(R u57 Z2954 57)⟩,⟨⟨(R u68 Z361 68),(R (R Z5341 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u120 Z1218 120),Z6738,(R u120 Z1218 120),(R u120 Z1218 120)⟩,(R (R Z2290 u106 106) u112 112),(R u128 (R u120 Z3295 120) 128)⟩,⟨⟨(R u68 Z587 68),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u77 Z1490 77),Z7038,(R u77 Z1490 77),(R u77 Z1490 77)⟩,Z2560,Z3620⟩,⟨⟨(R u1 Z814 1),Z5814,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1802,Z7456,Z1802,Z1802⟩,(R u117 Z2784 117),(R (R Z4449 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4784 u78 78) u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z911,Z6010,Z911,Z911⟩,⟨(R u68 Z1851 68),Z7599,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2847 117)⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z5007,(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1110,Z6462,Z1110,Z1110⟩,(R u57 Z2095 57),(R u121 Z3026 121)⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1317,(R Z6836 u111 111),Z1317,Z1317⟩,(R u46 Z2362 46),Z3413⟩,⟨⟨Z666,(R (R Z5650 u32 32) u96 96),Z666,Z666⟩,⟨(R (R Z1552 u78 78) u96 96),Z7128,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,Z2663,Z3787⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R (R Z4831 u32 32) u78 78) u96 96) u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z966,Z6138,Z966,Z966⟩,⟨(R u117 Z1914 117),Z7734,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z2920 57)⟩,⟨⟨Z281,(R (R Z5125 u32 32) u96 96),Z281,Z281⟩,⟨Z1135,Z6570,Z1135,Z1135⟩,Z2198,(R u128 Z3091 128)⟩,⟨⟨Z515,(R (R Z5518 u32 32) u96 96),Z515,Z515⟩,⟨Z1349,Z6907,Z1349,Z1349⟩,Z2411,Z3489⟩,⟨⟨Z724,Z5717,Z724,Z724⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z7254 u111 111),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,(R u120 Z2710 120),Z3873⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4856 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1002 68),Z6226,(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R Z1974 u110 110),(R u121 Z2942 121)⟩,⟨⟨Z333,Z5267,Z333,Z333⟩,⟨Z1178,(R Z6678 u111 111),Z1178,Z1178⟩,Z2245,(R u128 Z3197 128)⟩,⟨⟨(R u4 Z557 4),(R (R Z5605 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1446 u96 96),(R Z6979 u111 111),(R Z1446 u96 96),(R Z1446 u96 96)⟩,Z2463,Z3566⟩,⟨⟨Z780,(R (R Z5769 u106 106) u112 112),Z780,Z780⟩,⟨(R Z1760 u106 106),Z7435,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u117 Z2745 117),(R (R Z4204 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4905,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1062 117),Z6362,(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R Z2028 u111 111),(R u121 Z2976 121)⟩,⟨⟨(R u68 Z371 68),(R (R Z5346 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1239 57),Z6749,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2294 u106 106) u112 112),Z3351⟩,⟨⟨Z595,(R (R (R Z5625 u32 32) u96 96) u112 112),Z595,Z595⟩,⟨Z1506,Z7070,Z1506,Z1506⟩,Z2600,Z3647⟩,⟨⟨(R u65 Z849 65),(R Z5841 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1814,Z7463,Z1814,Z1814⟩,(R u117 Z2788 117),(R Z4580 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4793 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z916,Z6050,Z916,Z916⟩,⟨(R u68 Z1859 68),Z7643,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨Z248,Z5028,Z248,Z248⟩,⟨Z1117,(R Z6482 u111 111),Z1117,Z1117⟩,(R u121 Z2126 121),(R u121 Z3037 121)⟩,⟨⟨Z440,(R (R (R Z5442 u32 32) u91 91) u96 96),Z440,Z440⟩,⟨Z1328,Z6846,Z1328,Z1328⟩,(R u46 Z2366 46),Z3422⟩,⟨⟨(R u46 Z670 46),(R Z5663 u106 106),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1566,Z7190,Z1566,Z1566⟩,Z2669,Z3833⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z970,(R Z6158 u111 111),Z970,Z970⟩,⟨(R u46 Z1935 46),Z7739,(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u121 Z2930 121)⟩,⟨⟨Z303,(R Z5176 u112 112),Z303,Z303⟩,⟨Z1156,Z6602,Z1156,Z1156⟩,Z2217,Z3098⟩,⟨⟨Z526,(R Z5570 u112 112),Z526,Z526⟩,⟨Z1394,Z6934,Z1394,Z1394⟩,Z2415,Z3498⟩,⟨⟨(R u77 Z733 77),(R Z5725 u112 112),(R u77 Z733 77),(R u77 Z733 77)⟩,⟨(R u1 Z1663 1),(R Z7280 u111 111),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2726 53),Z3882⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4860 u78 78) u106 106),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1010 68),Z6306,(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z1984,Z2946⟩,⟨⟨(R u4 Z340 4),(R Z5296 u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1182,Z6716,Z1182,Z1182⟩,Z2256,(R Z3233 u64 64)⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1471 u13 13),Z6992,(R Z1471 u13 13),(R Z1471 u13 13)⟩,Z2472,Z3585⟩,⟨⟨(R Z784 u32 32),(R Z5787 u106 106),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1764 u106 106),Z7444,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u117 Z2752 117),(R (R Z4428 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z4953 u32 32) u91 91) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1069 117),Z6382,(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R Z2055 u56 56),(R Z2998 u106 106)⟩,⟨⟨(R u68 Z378 68),(R (R Z5351 u32 32) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1270 121),Z6782,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u46 Z2349 46),Z3357⟩,⟨⟨(R u77 Z640 77),(R (R Z5631 u32 32) u96 96),(R u77 Z640 77),(R u77 Z640 77)⟩,⟨Z1510,Z7074,Z1510,Z1510⟩,Z2608,Z3725⟩,⟨⟨Z864,Z5958,Z864,Z864⟩,⟨Z1818,(R Z7486 u111 111),Z1818,Z1818⟩,(R u53 Z2818 53),Z4602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4811 u78 78) u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z940,Z6078,Z940,Z940⟩,⟨(R u68 Z1864 68),(R Z7694 u111 111),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨Z254,(R (R Z5075 u32 32) u96 96),Z254,Z254⟩,⟨Z1123,Z6502,Z1123,Z1123⟩,(R u46 Z2147 46),(R Z3073 u64 64)⟩,⟨⟨Z466,(R Z5476 u91 91),Z466,Z466⟩,⟨Z1336,Z6888,Z1336,Z1336⟩,Z2403,Z3428⟩,⟨⟨Z710,(R Z5667 u106 106),Z710,Z710⟩,⟨Z1570,Z7196,Z1570,Z1570⟩,(R Z2691 u56 56),Z3841⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4842 u78 78) u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z980 4),Z6186,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1951,Z7782,Z1951,Z1951⟩,(R u121 Z2934 121)⟩,⟨⟨Z316,(R (R Z5222 u32 32) u96 96),Z316,Z316⟩,⟨Z1163,Z6622,Z1163,Z1163⟩,(R Z2236 u111 111),(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R Z543 u91 91),(R (R (R Z5591 u32 32) u96 96) u112 112),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1419 u32 32),Z6940,(R Z1419 u32 32),(R Z1419 u32 32)⟩,Z2419,Z3505⟩,⟨⟨Z739,(R Z5736 u112 112),Z739,Z739⟩,⟨(R u65 Z1700 65),Z7418,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2732 53),(R Z3987 u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4869 u78 78) u112 112),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1016 68),Z6318,(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2007,(R u57 Z2950 57)⟩,⟨⟨(R u4 Z347 4),(R Z5315 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1208 u32 32) u56 56),Z6725,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,Z2268,(R u128 Z3246 128)⟩,⟨⟨(R u68 Z580 68),(R (R (R Z5614 u32 32) u96 96) u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u77 Z1479 77),(R Z7006 u111 111),(R u77 Z1479 77),(R u77 Z1479 77)⟩,(R u121 (R u117 Z2538 117) 121),Z3593⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z5801 u112 112),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1787,Z7451,Z1787,Z1787⟩,(R u120 (R u117 Z2780 117) 120),(R (R (R Z4442 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4983 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1090,Z6418,Z1090,Z1090⟩,(R u120 Z2062 120),(R u57 Z3002 57)⟩,⟨⟨(R u1 Z389 1),(R Z5401 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1288,(R Z6790 u111 111),Z1288,Z1288⟩,(R u46 Z2353 46),Z3376⟩,⟨⟨(R (R u77 Z646 77) u78 78),(R (R (R Z5636 u32 32) u96 96) u112 112),(R (R u77 Z646 77) u78 78),(R (R u77 Z646 77) u78 78)⟩,⟨Z1520,Z7087,Z1520,Z1520⟩,Z2623,Z3735⟩,⟨⟨Z888,Z5978,Z888,Z888⟩,⟨(R u4 Z1828 4),Z7522,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u120 (R u117 Z2833 117) 120),(R Z4656 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4752 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z897,Z5998,Z897,Z897⟩,⟨(R u4 Z1837 4),Z7576,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2844 117)⟩,⟨⟨(R u65 Z213 65),Z5004,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1105,Z6442,Z1105,Z1105⟩,Z2083,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5434 u32 32) u91 91) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1310,Z6820,Z1310,Z1310⟩,(R u46 Z2359 46),Z3386⟩,⟨⟨Z663,(R (R Z5644 u32 32) u96 96),Z663,Z663⟩,⟨(R (R Z1547 u78 78) u96 96),Z7118,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,Z2649,Z3763⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z950,Z6122,Z950,Z950⟩,⟨(R u117 Z1909 117),(R Z7720 u111 111),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u120 Z2904 120)⟩,⟨⟨Z277,(R (R Z5119 u32 32) u96 96),Z277,Z277⟩,⟨Z1128,Z6526,Z1128,Z1128⟩,Z2193,(R u128 Z3085 128)⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z5513 u32 32) u96 96),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1344,Z6904,Z1344,Z1344⟩,Z2408,Z3471⟩,⟨⟨Z715,Z5685,Z715,Z715⟩,⟨Z1594,Z7239,Z1594,Z1594⟩,(R u120 Z2699 120),Z3861⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4852 u78 78) u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z989 4),Z6210,(R u4 Z989 4),(R u4 Z989 4)⟩,(R Z1971 u110 110),(R u121 Z2939 121)⟩,⟨⟨Z329,(R (R Z5246 u32 32) u96 96),Z329,Z329⟩,⟨Z1175,Z6654,Z1175,Z1175⟩,(R Z2241 u111 111),(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u4 Z551 4),(R (R Z5600 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1442 u91 91) u96 96),Z6972,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,(R u46 Z2458 46),Z3547⟩,⟨⟨(R Z756 u111 111),(R Z5759 u106 106),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1734,Z7429,Z1734,Z1734⟩,(R u117 Z2741 117),(R (R Z4072 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4892 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1056 117),Z6342,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R Z2025 u111 111),(R u57 Z2956 57)⟩,⟨⟨(R u68 Z365 68),(R (R (R Z5342 u32 32) u96 96) u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u120 Z1221 120),Z6739,(R u120 Z1221 120),(R u120 Z1221 120)⟩,(R (R Z2291 u106 106) u112 112),(R u128 (R u120 Z3301 120) 128)⟩,⟨⟨(R u68 Z589 68),(R (R Z5622 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1495,Z7043,Z1495,Z1495⟩,Z2574,Z3633⟩,⟨⟨(R u65 Z840 65),(R Z5821 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1803,(R Z7458 u111 111),Z1803,Z1803⟩,(R u117 Z2785 117),(R (R Z4464 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4786 u32 32) u78 78) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z913,(R Z6018 u111 111),Z913,Z913⟩,⟨(R u68 Z1853 68),Z7600,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2848 117)⟩,⟨⟨Z228,Z5011,Z228,Z228⟩,⟨Z1113,Z6466,Z1113,Z1113⟩,(R u121 Z2121 121),(R u121 Z3027 121)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5438 u32 32) u91 91) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1322,Z6839,Z1322,Z1322⟩,(R u46 Z2363 46),Z3415⟩,⟨⟨(R u46 Z667 46),(R (R Z5651 u32 32) u96 96),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1553,Z7132,Z1553,Z1553⟩,Z2665,Z3799⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z967 u91 91),Z6142,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1917 117),Z7735,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 Z2922 57)⟩,⟨⟨Z289,(R (R Z5126 u32 32) u96 96),Z289,Z289⟩,⟨Z1137,Z6578,Z1137,Z1137⟩,Z2204,(R u128 Z3095 128)⟩,⟨⟨Z517,(R (R Z5519 u32 32) u96 96),Z517,Z517⟩,⟨Z1358,Z6908,Z1358,Z1358⟩,Z2412,Z3491⟩,⟨⟨Z725,(R Z5718 u112 112),Z725,Z725⟩,⟨(R (R Z1601 u91 91) u96 96),Z7259,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,Z2716,Z3875⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4857 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1004 68),Z6294,(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R Z1975 u110 110),(R u121 Z2943 121)⟩,⟨⟨Z334,(R Z5278 u112 112),Z334,Z334⟩,⟨Z1179,Z6682,Z1179,Z1179⟩,Z2248,(R Z3209 u110 110)⟩,⟨⟨(R u4 Z560 4),(R (R Z5606 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1447,Z6982,Z1447,Z1447⟩,(R u46 Z2465 46),Z3575⟩,⟨⟨(R Z781 u32 32),(R (R Z5772 u106 106) u112 112),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1761,Z7438,Z1761,Z1761⟩,(R u117 Z2747 117),(R (R Z4372 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4922 u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1064 117),Z6370,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R Z2029 u111 111),(R u121 Z2977 121)⟩,⟨⟨(R u68 Z372 68),(R (R Z5347 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1242 57),Z6754,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2321 u13 13),Z3352⟩,⟨⟨(R u77 Z637 77),(R (R Z5627 u32 32) u96 96),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨Z1507,Z7071,Z1507,Z1507⟩,Z2602,Z3651⟩,⟨⟨(R u65 Z851 65),(R Z5852 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1815,Z7474,Z1815,Z1815⟩,(R u117 Z2789 117),Z4592⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4794 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,Z6054,Z917,Z917⟩,⟨(R u68 Z1860 68),Z7654,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨Z249,(R Z5029 u112 112),Z249,Z249⟩,⟨Z1119,Z6486,Z1119,Z1119⟩,(R u121 Z2128 121),(R u121 Z3039 121)⟩,⟨⟨Z459,(R (R Z5457 u91 91) u112 112),Z459,Z459⟩,⟨Z1330,(R Z6853 u111 111),Z1330,Z1330⟩,(R u46 Z2367 46),Z3424⟩,⟨⟨(R u46 Z671 46),(R Z5664 u106 106),(R u46 Z671 46),(R u46 Z671 46)⟩,⟨Z1567,Z7191,Z1567,Z1567⟩,Z2670,Z3835⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z973 4),Z6162,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1937,Z7754,Z1937,Z1937⟩,(R u121 Z2931 121)⟩,⟨⟨Z304,(R (R Z5195 u32 32) u96 96),Z304,Z304⟩,⟨Z1157,Z6606,Z1157,Z1157⟩,Z2223,Z3102⟩,⟨⟨Z532,(R (R Z5587 u32 32) u96 96),Z532,Z532⟩,⟨Z1398,Z6935,Z1398,Z1398⟩,Z2416,Z3500⟩,⟨⟨(R u77 Z734 77),Z5730,(R u77 Z734 77),(R u77 Z734 77)⟩,⟨(R u65 Z1689 65),(R Z7284 u111 111),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2728 53),Z3883⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z4861 u78 78) u106 106) u112 112),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1012 68),Z6310,(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z1986,(R u57 Z2947 57)⟩,⟨⟨(R u4 Z341 4),(R Z5297 u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1203 u32 32),Z6718,(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2264,(R Z3234 u64 64)⟩,⟨⟨(R u4 Z566 4),(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1473 u13 13),(R Z6998 u111 111),(R Z1473 u13 13),(R Z1473 u13 13)⟩,Z2507,Z3586⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5789 u112 112),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1765,Z7447,Z1765,Z1765⟩,(R u53 Z2758 53),(R (R (R Z4430 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4966 u32 32) u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1070,Z6394,Z1070,Z1070⟩,(R Z2056 u56 56),Z2999⟩,⟨⟨(R u68 Z379 68),(R Z5373 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1271 121),Z6783,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u46 Z2350 46),Z3359⟩,⟨⟨(R u77 Z641 77),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨Z1517,Z7077,Z1517,Z1517⟩,Z2610,Z3726⟩,⟨⟨Z882,Z5962,Z882,Z882⟩,⟨(R u4 Z1822 4),Z7501,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2819 53),Z4604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4812 u78 78) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z941,(R Z6090 u111 111),Z941,Z941⟩,⟨(R u117 Z1900 117),Z7699,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨Z264,(R (R Z5095 u91 91) u112 112),Z264,Z264⟩,⟨Z1124,Z6510,Z1124,Z1124⟩,(R u46 Z2149 46),(R Z3074 u64 64)⟩,⟨⟨(R Z487 u78 78),(R (R Z5492 u91 91) u112 112),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1337,Z6889,Z1337,Z1337⟩,Z2404,Z3430⟩,⟨⟨Z711,(R Z5669 u106 106),Z711,Z711⟩,⟨Z1571,Z7197,Z1571,Z1571⟩,(R Z2692 u56 56),Z3854⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4843 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z982 4),Z6190,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1954,(R Z7784 u111 111),Z1954,Z1954⟩,(R u121 Z2935 121)⟩,⟨⟨Z317,(R (R (R Z5237 u32 32) u96 96) u106 106),Z317,Z317⟩,⟨Z1164,Z6630,Z1164,Z1164⟩,(R Z2237 u111 111),(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z544 u91 91),(R (R Z5595 u32 32) u96 96),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R Z1420 u32 32),Z6941,(R Z1420 u32 32),(R Z1420 u32 32)⟩,Z2420,Z3527⟩,⟨⟨(R u77 Z742 77),(R Z5737 u112 112),(R u77 Z742 77),(R u77 Z742 77)⟩,⟨(R u65 Z1703 65),(R Z7420 u111 111),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u53 Z2735 53),(R (R (R Z3998 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4881 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1023,Z6322,Z1023,Z1023⟩,Z2009,(R u57 Z2951 57)⟩,⟨⟨(R u4 Z351 4),(R (R Z5320 u91 91) u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1209,Z6733,Z1209,Z1209⟩,Z2276,(R Z3263 u111 111)⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u77 Z1481 77),Z7022,(R u77 Z1481 77),(R u77 Z1481 77)⟩,(R u121 (R u117 Z2544 117) 121),Z3595⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z5802,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1789,Z7453,Z1789,Z1789⟩,(R u120 (R u117 Z2781 117) 120),(R (R (R Z4443 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u77 (R u65 Z206 65) 77),(R (R (R Z4984 u32 32) u96 96) u112 112),(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1093,Z6422,Z1093,Z1093⟩,(R u120 Z2066 120),(R u57 Z3003 57)⟩,⟨⟨(R u1 Z395 1),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1299,Z6791,Z1299,Z1299⟩,(R u46 Z2354 46),Z3378⟩,⟨⟨(R (R u77 Z647 77) u78 78),(R (R (R Z5637 u32 32) u96 96) u112 112),(R (R u77 Z647 77) u78 78),(R (R u77 Z647 77) u78 78)⟩,⟨Z1531,Z7095,Z1531,Z1531⟩,Z2634,Z3737⟩,⟨⟨Z890,Z5982,Z890,Z890⟩,⟨(R u4 Z1831 4),Z7526,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u120 (R u117 Z2834 117) 120),Z4674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z899,Z6002,Z899,Z899⟩,⟨(R u4 Z1838 4),Z7586,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2845 117)⟩,⟨⟨(R u65 Z214 65),(R Z5005 u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1107,Z6450,Z1107,Z1107⟩,(R u57 Z2086 57),(R u57 Z3014 57)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5435 u32 32) u91 91) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1311,Z6823,Z1311,Z1311⟩,(R u46 Z2360 46),Z3388⟩,⟨⟨Z664,(R (R Z5645 u32 32) u96 96),Z664,Z664⟩,⟨(R (R Z1549 u78 78) u96 96),Z7119,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,Z2660,Z3775⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z956,Z6126,Z956,Z956⟩,⟨(R u117 Z1911 117),(R Z7724 u111 111),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨(R Z279 u78 78),(R (R (R Z5120 u32 32) u96 96) u112 112),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1129,Z6538,Z1129,Z1129⟩,Z2194,(R u128 Z3089 128)⟩,⟨⟨Z512,(R (R (R Z5514 u32 32) u96 96) u112 112),Z512,Z512⟩,⟨Z1346,Z6905,Z1346,Z1346⟩,Z2409,Z3472⟩,⟨⟨Z722,(R Z5691 u112 112),Z722,Z722⟩,⟨Z1595,(R Z7245 u111 111),Z1595,Z1595⟩,(R u120 Z2703 120),Z3866⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4853 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z990 4),Z6214,(R u4 Z990 4),(R u4 Z990 4)⟩,(R Z1972 u110 110),(R u121 Z2940 121)⟩,⟨⟨Z330,(R Z5261 u112 112),Z330,Z330⟩,⟨Z1176,(R Z6662 u111 111),Z1176,Z1176⟩,Z2242,(R u46 Z3177 46)⟩,⟨⟨(R u4 Z554 4),(R (R (R Z5601 u32 32) u96 96) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1443 u91 91) u96 96),Z6973,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,Z2459,Z3548⟩,⟨⟨Z762,(R Z5766 u106 106),Z762,Z762⟩,⟨Z1738,(R Z7431 u111 111),Z1738,Z1738⟩,(R u117 Z2742 117),Z4127⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4896 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1058 117),Z6354,(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2026,(R u121 Z2973 121)⟩,⟨⟨(R u68 Z366 68),(R (R Z5344 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u120 Z1224 120),(R Z6745 u111 111),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R Z2292 u106 106),(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩,⟨⟨(R u68 Z590 68),(R (R Z5623 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1500,Z7048,Z1500,Z1500⟩,Z2576,Z3641⟩,⟨⟨(R u65 Z843 65),(R Z5822 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1808,Z7459,Z1808,Z1808⟩,(R u117 Z2786 117),(R Z4528 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4789 u78 78) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z914,Z6022,Z914,Z914⟩,⟨(R u68 Z1854 68),(R Z7602 u111 111),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u128 (R u120 Z2890 120) 128)⟩,⟨⟨Z242,Z5021,Z242,Z242⟩,⟨Z1114,Z6470,Z1114,Z1114⟩,(R u121 Z2123 121),(R u121 Z3028 121)⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R (R Z5440 u32 32) u91 91) u96 96),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1325,Z6843,Z1325,Z1325⟩,(R u46 Z2364 46),Z3417⟩,⟨⟨(R u46 Z668 46),(R (R Z5652 u32 32) u96 96),(R u46 Z668 46),(R u46 Z668 46)⟩,⟨Z1564,(R Z7134 u111 111),Z1564,Z1564⟩,Z2666,Z3823⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z968 u91 91),Z6146,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1919,Z7736,Z1919,Z1919⟩,(R u57 Z2927 57)⟩,⟨⟨Z301,(R (R Z5150 u106 106) u112 112),Z301,Z301⟩,⟨Z1146,Z6581,Z1146,Z1146⟩,Z2207,(R u128 Z3096 128)⟩,⟨⟨Z518,(R (R Z5520 u32 32) u96 96),Z518,Z518⟩,⟨Z1363,Z6912,Z1363,Z1363⟩,Z2413,Z3493⟩,⟨⟨(R Z729 u13 13),Z5723,(R Z729 u13 13),(R Z729 u13 13)⟩,⟨(R (R Z1602 u91 91) u96 96),Z7260,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,(R u53 Z2721 53),Z3880⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4858 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1006 68),Z6298,(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R Z1976 u110 110),(R u121 Z2944 121)⟩,⟨⟨(R u4 Z335 4),(R Z5285 u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1180,(R Z6702 u111 111),Z1180,Z1180⟩,Z2250,Z3211⟩,⟨⟨(R u4 Z561 4),(R (R Z5607 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1469,Z6983,Z1469,Z1469⟩,(R u46 Z2467 46),Z3581⟩,⟨⟨(R Z782 u32 32),(R (R Z5773 u106 106) u112 112),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R Z1762 u106 106),Z7439,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u117 Z2748 117),(R (R Z4424 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4930 u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1065 117),Z6374,(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2030,(R u121 Z2979 121)⟩,⟨⟨(R u68 Z373 68),(R (R Z5349 u32 32) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u57 Z1248 57),Z6755,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u77 Z2339 77),Z3353⟩,⟨⟨(R u77 Z638 77),(R (R Z5629 u32 32) u96 96),(R u77 Z638 77),(R u77 Z638 77)⟩,⟨Z1508,Z7072,Z1508,Z1508⟩,Z2606,Z3691⟩,⟨⟨(R u65 Z854 65),Z5923,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1816,(R Z7476 u111 111),Z1816,Z1816⟩,Z2806,(R Z4596 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4797 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z935,Z6068,Z935,Z935⟩,⟨(R u68 Z1862 68),Z7655,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u120 Z2895 120)⟩,⟨⟨Z250,Z5035,Z250,Z250⟩,⟨Z1121,Z6494,Z1121,Z1121⟩,(R Z2131 u106 106),Z3052⟩,⟨⟨Z461,(R (R (R Z5466 u91 91) u106 106) u112 112),Z461,Z461⟩,⟨Z1331,Z6884,Z1331,Z1331⟩,(R u46 Z2368 46),Z3425⟩,⟨⟨(R u46 Z672 46),(R (R Z5665 u106 106) u112 112),(R u46 Z672 46),(R u46 Z672 46)⟩,⟨Z1568,Z7192,Z1568,Z1568⟩,Z2674,Z3837⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4839 u78 78) u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z976 4),Z6174,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u46 Z1939 46),(R Z7756 u111 111),(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u121 Z2932 121)⟩,⟨⟨Z310,(R (R (R Z5209 u32 32) u91 91) u96 96),Z310,Z310⟩,⟨Z1160,Z6610,Z1160,Z1160⟩,Z2224,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z540 u91 91),(R (R (R Z5588 u32 32) u96 96) u106 106),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1415 u32 32),Z6936,(R Z1415 u32 32),(R Z1415 u32 32)⟩,Z2417,Z3501⟩,⟨⟨Z736,Z5731,Z736,Z736⟩,⟨(R u65 Z1694 65),Z7402,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2729 53),Z3884⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4862 u78 78) u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1013 68),Z6314,(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z1995,(R u57 Z2948 57)⟩,⟨⟨(R u4 Z345 4),(R Z5313 u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1205 u56 56),Z6719,(R Z1205 u56 56),(R Z1205 u56 56)⟩,Z2266,Z3237⟩,⟨⟨(R u68 Z574 68),(R (R (R Z5611 u32 32) u96 96) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1475,Z7003,Z1475,Z1475⟩,(R u57 (R u53 Z2512 53) 57),Z3589⟩,⟨⟨(R (R Z806 u78 78) u112 112),Z5795,(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1773,Z7448,Z1773,Z1773⟩,(R u53 Z2760 53),(R (R (R Z4432 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨Z175,(R (R Z4980 u32 32) u96 96),Z175,Z175⟩,⟨Z1076,Z6402,Z1076,Z1076⟩,(R u120 Z2059 120),(R u57 Z3000 57)⟩,⟨⟨Z384,(R (R Z5375 u106 106) u112 112),Z384,Z384⟩,⟨(R u121 Z1279 121),Z6784,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u46 Z2351 46),Z3373⟩,⟨⟨(R u77 Z644 77),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨Z1518,(R Z7079 u111 111),Z1518,Z1518⟩,Z2611,Z3729⟩,⟨⟨Z885,Z5970,Z885,Z885⟩,⟨(R u4 Z1825 4),Z7510,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2820 53),Z4612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z942,Z6102,Z942,Z942⟩,⟨(R u117 Z1903 117),Z7700,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u120 Z2901 120)⟩,⟨⟨Z270,(R (R Z5102 u32 32) u96 96),Z270,Z270⟩,⟨Z1125,Z6514,Z1125,Z1125⟩,Z2151,(R Z3075 u64 64)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z5494 u91 91),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1338,Z6892,Z1338,Z1338⟩,Z2405,Z3462⟩,⟨⟨Z712,(R Z5670 u106 106),Z712,Z712⟩,⟨Z1572,(R Z7199 u111 111),Z1572,Z1572⟩,(R u120 Z2693 120),Z3858⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4844 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z984 4),Z6200,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1962,(R Z7788 u111 111),Z1962,Z1962⟩,(R u121 Z2936 121)⟩,⟨⟨Z321,(R (R Z5239 u32 32) u96 96),Z321,Z321⟩,⟨Z1167,Z6634,Z1167,Z1167⟩,(R Z2238 u111 111),(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R Z545 u91 91),(R (R Z5596 u32 32) u96 96),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1435,(R Z6943 u111 111),Z1435,Z1435⟩,Z2421,Z3540⟩,⟨⟨(R u77 Z743 77),(R (R Z5754 u106 106) u112 112),(R u77 Z743 77),(R u77 Z743 77)⟩,⟨Z1712,Z7424,Z1712,Z1712⟩,(R u117 Z2737 117),(R (R (R Z4000 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4883 u78 78) u112 112),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u53 Z1032 53),Z6326,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2010,(R u57 Z2952 57)⟩,⟨⟨(R u4 Z352 4),(R (R Z5327 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u120 Z1212 120),Z6736,(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2278,(R u128 Z3291 128)⟩,⟨⟨(R u68 Z583 68),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u77 Z1485 77),(R Z7024 u111 111),(R u77 Z1485 77),(R u77 Z1485 77)⟩,(R u121 (R u117 Z2550 117) 121),Z3596⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z5805,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1790,Z7454,Z1790,Z1790⟩,(R u120 (R u117 Z2782 117) 120),(R (R (R Z4444 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4989 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1098,Z6426,Z1098,Z1098⟩,(R u120 Z2068 120),(R u57 Z3010 57)⟩,⟨⟨(R u1 Z396 1),(R (R (R Z5431 u32 32) u91 91) u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1300,Z6806,Z1300,Z1300⟩,(R u46 Z2355 46),Z3382⟩,⟨⟨(R (R u77 Z648 77) u78 78),(R (R Z5640 u32 32) u96 96),(R (R u77 Z648 77) u78 78),(R (R u77 Z648 77) u78 78)⟩,⟨Z1533,Z7098,Z1533,Z1533⟩,Z2635,Z3739⟩,⟨⟨Z891,Z5986,Z891,Z891⟩,⟨(R u4 Z1833 4),Z7567,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u120 (R u117 Z2835 117) 120),(R (R (R Z4738 u32 32) u78 78) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20132 ok20132)
