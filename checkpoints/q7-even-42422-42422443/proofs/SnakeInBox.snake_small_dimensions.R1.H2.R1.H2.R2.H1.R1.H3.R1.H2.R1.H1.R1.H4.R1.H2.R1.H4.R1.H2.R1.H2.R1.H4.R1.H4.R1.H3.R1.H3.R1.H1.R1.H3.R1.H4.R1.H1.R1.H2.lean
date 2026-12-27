import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s40462 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3547567) (lf 7674692296060883664922) (lf 155653)) (node (lf 11611185315) (lf 138547525812320) (lf 11611185315) (lf 11611185315)) (node (lf 118211393167559) (lf 963864884700430380) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129454243941) (lf 1022399588180606988) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1646761) (lf 3506553) (lf 140752253616220) (lf 1646761)) (node (lf 97318390292645) (lf 95661806960668) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301325) (lf 1026916380069101614) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449927759) (lf 124809335013468) (lf 7449927759) (lf 7449927759))) (node (node (lf 14026940557) (lf 86870344990750) (lf 1153042463637340222) (lf 14026940557)) (node (lf 97318457409704) (lf 1117018059967332380) (lf 97318457409704) (lf 97318457409704)) (node (lf 14832672917) (lf 1144027563506122816) (lf 14832672917) (lf 14832672917)) (node (lf 1153058410315186360) (lf 140752723869788) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 51129237069845) (lf 1135009369605242938) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723839311917) (lf 927828392173748254) (lf 68723839311917) (lf 68723839311917)) (node (lf 69825498701903) (lf 9150548944137946316878) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260685) (lf 8191210130727875624974) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335431) (lf 3490125) (lf 1044926383753330726) (lf 1335431)) (node (lf 15503581351) (lf 126451354222599) (lf 15503581351) (lf 15503581351)) (node (lf 5436416069) (lf 1035922479812231212) (lf 5436416069) (lf 5436416069)) (node (lf 1117020816129425576) (lf 140752723214348) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 7453250302387237781643) (lf 3506559) (lf 1153024869840420902) (lf 7453250302387237781643)) (node (lf 8707655931444491223180) (lf 1026922976333217820) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100949364644900102929465414) (lf 102262098100282) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577312605488242360368) (lf 1022413883576811558) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1243008891927830532) (lf 94567060471852) (lf 8191345275000580702288) (lf 1243008891927830532)) (node (lf 12819308711) (lf 774706003769131038) (lf 12819308711) (lf 12819308711)) (node (lf 135804653084887) (lf 1135032458745249856) (lf 135804653084887) (lf 135804653084887)) (node (lf 141304224522429) (lf 999887087602483212) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 52231030431771) (lf 927853682484691020) (lf 52231030431771) (lf 52231030431771)) (node (lf 69823216705583) (lf 8486529181489698734110) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202699579551) (lf 1117010363385905238) (lf 140202699579551) (lf 140202699579551)) (node (lf 3227927) (lf 846764700808478740) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1351813) (lf 3342681) (lf 1044936279357980728) (lf 1351813)) (node (lf 15637749927) (lf 1144050653720461432) (lf 15637749927) (lf 15637749927)) (node (lf 1663051) (lf 9371783754641110941742) (lf 1663051) (lf 1663051)) (node (lf 1941675) (lf 124805308383252) (lf 1941675) (lf 1941675))) (node (node (lf 1171471) (lf 8926265372) (lf 8117504237917893689392) (lf 1171471)) (node (lf 97318524510351) (lf 927853678659469340) (lf 97318524510351) (lf 97318524510351)) (node (lf 131406606491791) (lf 963872581281824826) (lf 131406606491791) (lf 131406606491791)) (node (lf 8523817079) (lf 1022424879901212728) (lf 8523817079) (lf 8523817079))) (node (node (lf 7895918115861830975622) (lf 918829990555516974) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 66524816023593) (lf 9297942726354516951070) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332287348761) (lf 9298086866831360507980) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304358756543) (lf 8191210129628363997196) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 122606352326799) (lf 963883579015348302) (lf 122606352326799) (lf 122606352326799)) (node (lf 35738356228145) (lf 7527055302971760164908) (lf 35738356228145) (lf 35738356228145)) (node (lf 1859779) (lf 1117018059967332448) (lf 1859779) (lf 1859779)) (node (lf 3260709) (lf 792721505414152214) (lf 3260709) (lf 3260709)))) (node (node (node (lf 598041) (lf 3391851) (lf 990899680899203140) (lf 598041)) (node (lf 11611234443) (lf 1134993975837704220) (lf 11611234443) (lf 11611234443)) (node (lf 51132727140421) (lf 7896134300734210031662) (lf 51132727140421) (lf 51132727140421)) (node (lf 8389501005) (lf 1022439171270885398) (lf 8389501005) (lf 8389501005))) (node (node (lf 7600842263877932630150) (lf 783713205641134110) (lf 1153030368875036732) (lf 7600842263877932630150)) (node (lf 8781505959233624260750) (lf 1144027563506122780) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192721) (lf 9371981919621785370682) (lf 62128917192721) (lf 62128917192721)) (node (lf 2039929) (lf 1022435875957178438) (lf 2039929) (lf 2039929))) (node (node (lf 14563942553) (lf 1135002772669693998) (lf 14563942553) (lf 14563942553)) (node (lf 105016045559963) (lf 86867861569566) (lf 105016045559963) (lf 105016045559963)) (node (lf 14899970202) (lf 9298185946023162839116) (lf 14899970202) (lf 14899970202)) (node (lf 3162371) (lf 792721504877281294) (lf 3162371) (lf 3162371))) (node (node (lf 8191210140077751713934) (lf 1026938371845161046) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11953940559313576148996) (lf 1026915279751872556) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 57731273252903) (lf 1117018059967430756) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244337) (lf 8191246163922941165590) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548871) (lf 3260741) (lf 1153035864151556122) (lf 548871)) (node (lf 8412490009117514285188) (lf 139647037456480) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023044291) (lf 9298122878036193493036) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243913) (lf 1022408384273760268) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1812045835) (lf 3375485) (lf 1153012775078117412) (lf 1812045835)) (node (lf 103915460059277) (lf 95663954444316) (lf 103915460059277) (lf 103915460059277)) (node (lf 130305886822541) (lf 9150620984139798331438) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449731119) (lf 1022408385884373028) (lf 7449731119) (lf 7449731119))) (node (node (lf 1204243) (lf 1134993976442454046) (lf 1153042464039993412) (lf 1204243)) (node (lf 97318323159184) (lf 1117019159478976540) (lf 97318323159184) (lf 97318323159184)) (node (lf 14497120404) (lf 1117010363385823296) (lf 14497120404) (lf 14497120404)) (node (lf 1024123) (lf 720654015100207116) (lf 1024123) (lf 1024123))) (node (node (lf 33537050976269) (lf 117653516058631) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091067) (lf 963857188119035934) (lf 16980091067) (lf 16980091067)) (node (lf 52232641437727) (lf 1117005965339394126) (lf 52232641437727) (lf 52232641437727)) (node (lf 3244303) (lf 1153030365788028942) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597579) (lf 3490127) (lf 855780696961564720) (lf 1597579)) (node (lf 3288670247) (lf 1144040758250029158) (lf 3288670247) (lf 3288670247)) (node (lf 7047094345) (lf 1144008871808729132) (lf 7047094345) (lf 7047094345)) (node (lf 1117020815994978472) (lf 124805308334094) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 80999653353768227677749252) (lf 86870344319004) (lf 1153022671488221232) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 1135009369000722460) (lf 1433647) (lf 1433647)) (node (lf 122609573945547) (lf 7600977394952135344186) (lf 122609573945547) (lf 122609573945547)) (node (lf 958547) (lf 1044959919260631078) (lf 958547) (lf 958547))) (node (node (lf 47830836387863) (lf 1026915282100977708) (lf 1153042465382170712) (lf 47830836387863)) (node (lf 16577405095) (lf 9297933719155262193694) (lf 16577405095) (lf 16577405095)) (node (lf 135804250415255) (lf 1135033558256894016) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104060407996) (lf 7231916387398939181068) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 52231030431759) (lf 112159246516300) (lf 52231030431759) (lf 52231030431759)) (node (lf 12819325087) (lf 1035914783230836766) (lf 12819325087) (lf 12819325087)) (node (lf 53332690051153) (lf 9150611998930776129622) (lf 53332690051153) (lf 53332690051153)) (node (lf 3162395) (lf 140748226986004) (lf 3162395) (lf 3162395)))) (node (node (node (lf 188423) (lf 3408225) (lf 972880884343177276) (lf 188423)) (node (lf 12416589993) (lf 774706000279355420) (lf 12416589993) (lf 12416589993)) (node (lf 13893214411) (lf 1026916379263500334) (lf 13893214411) (lf 13893214411)) (node (lf 1859787) (lf 1022439171136667668) (lf 1859787) (lf 1859787))) (node (node (lf 43433863667727) (lf 126450682527751) (lf 1153042462697816112) (lf 43433863667727)) (node (lf 105015240155279) (lf 1035940071326973980) (lf 105015240155279) (lf 105015240155279)) (node (lf 8781650092566125297806) (lf 9298122885732774887482) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523800663) (lf 1022431477239513148) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972893719) (lf 927837189810274350) (lf 5972893719) (lf 5972893719)) (node (lf 11511308769138242289688) (lf 7600896314765679738910) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 12691900407449987383320) (lf 8486466156383682871372) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1153061708850118878) (lf 1153035863212032012) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 122606218076311) (lf 1035941173053407310) (lf 122606218076311) (lf 122606218076311)) (node (lf 1441187619047702584) (lf 8412499018511429255212) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 107598678076773038304280644) (lf 1117019159478976608) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227943) (lf 882793497961725974) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1253511) (lf 3408241) (lf 990900780410830918) (lf 1253511)) (node (lf 12550758563) (lf 94562295316508) (lf 12550758563) (lf 12550758563)) (node (lf 59928551661581) (lf 8412679163596036030510) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906676941) (lf 1022431474957811738) (lf 15906676941) (lf 15906676941))) (node (node (lf 1140973581) (lf 918821194328277022) (lf 1153043563014766652) (lf 1140973581)) (node (lf 62125695688749) (lf 117655261069340) (lf 62125695688749) (lf 62125695688749)) (node (lf 101553901350691461164236816) (lf 9298276008120105762874) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13872496543863466164280) (lf 1022435876628267088) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10404098780955983101962) (lf 918836587491065914) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 104466222637210) (lf 1116979577060065310) (lf 104466222637210) (lf 104466222637210)) (node (lf 68725987057741) (lf 9298194953222417596492) (lf 68725987057741) (lf 68725987057741)) (node (lf 3514795) (lf 972865489972428814) (lf 3514795) (lf 3514795))) (node (node (lf 10805821584) (lf 117656804786262) (lf 10805821584) (lf 10805821584)) (node (lf 13758963909) (lf 1144008871808335916) (lf 13758963909) (lf 13758963909)) (node (lf 131407277777095) (lf 9372063007504822370404) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277113) (lf 8191345243114743496726) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 286739) (lf 3211591) (lf 792723705108496420) (lf 286739)) (node (lf 10846892702916925472774) (lf 125351842578439) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8486466154191170060422) (lf 1116987273641721900) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642341) (lf 1022421578413490188) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10403029131) (lf 3473789) (lf 8191201135623248773156) (lf 10403029131)) (node (lf 103915728511117) (lf 1116988373152940060) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898132620) (lf 1144009971320356910) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718415) (lf 1022424878559035428) (lf 17114718415) (lf 17114718415))) (node (node (lf 10134659219) (lf 783720902088310828) (lf 1153035867104346182) (lf 10134659219)) (node (lf 12685090965) (lf 138546787516444) (lf 12685090965) (lf 12685090965)) (node (lf 52232775720983) (lf 126450683084864) (lf 52232775720983) (lf 52232775720983)) (node (lf 68727329235005) (lf 720658413146783756) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10478164998020038606868) (lf 126452763508800) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564735) (lf 9298122870339612098590) (lf 1564735) (lf 1564735)) (node (lf 14967038159) (lf 9371972923417646891086) (lf 14967038159) (lf 14967038159)) (node (lf 3178773) (lf 8191327224318187470862) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3260753) (lf 999895885037682736) (lf 7158066364012550996100)) (node (lf 3825541157) (lf 136348502524016) (lf 3825541157) (lf 3825541157)) (node (lf 14564270279) (lf 7600896323561772761134) (lf 14564270279) (lf 14564270279)) (node (lf 909411) (lf 1022424877082640398) (lf 909411) (lf 909411))) (node (node (lf 81000834017453136398098436) (lf 95666571690012) (lf 7674701315354766327856) (lf 81000834017453136398098436)) (node (lf 26941189316623) (lf 117653516058652) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858267791) (lf 918836586081779770) (lf 114912858267791) (lf 114912858267791)) (node (lf 811059) (lf 1022424879364341808) (lf 811059) (lf 811059))) (node (node (lf 10256777027746147745798) (lf 1116987274514333740) (lf 1153049062854688862) (lf 10256777027746147745798)) (node (lf 16577454231) (lf 7527055295275178770462) (lf 16577454231) (lf 16577454231)) (node (lf 1108007568621101254) (lf 139646433361984) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 14093884496544902529086) (lf 1153018271025725452) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88521357615255) (lf 112159112429644) (lf 88521357615255) (lf 88521357615255)) (node (lf 140200551866527) (lf 1116979577060458526) (lf 140200551866527) (lf 140200551866527)) (node (lf 1585320401457348696) (lf 1117010363386036310) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3391773) (lf 1153024868632461332) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1237127) (lf 3391845) (lf 936853186835775550) (lf 1237127)) (node (lf 3154485291) (lf 918821190502694940) (lf 3154485291) (lf 3154485291)) (node (lf 13893198019) (lf 1144009971319963694) (lf 13893198019) (lf 13893198019)) (node (lf 1941613) (lf 1022407285433204758) (lf 1941613) (lf 1941613))) (node (node (lf 81605370723245044590043142) (lf 136348502523932) (lf 1153025970560024632) (lf 81605370723245044590043142)) (node (lf 105015105872015) (lf 1144026463994478620) (lf 105015105872015) (lf 105015105872015)) (node (lf 53331750412365) (lf 1116994970223116346) (lf 53331750412365) (lf 53331750412365)) (node (lf 16712130775) (lf 140752723623998) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268893333) (lf 1026916381478387758) (lf 10268893333) (lf 10268893333)) (node (lf 16711622825) (lf 8486340030305348829214) (lf 16711622825) (lf 16711622825)) (node (lf 16711885001) (lf 9371909871923351961676) (lf 16711885001) (lf 16711885001)) (node (lf 1148553160883421374) (lf 1153043559793541132) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 105014031999119) (lf 1135020364721520718) (lf 105014031999119) (lf 105014031999119)) (node (lf 1597507) (lf 837764092986343468) (lf 1597507) (lf 1597507)) (node (lf 130307766132901) (lf 138546787516512) (lf 130307766132901) (lf 130307766132901)) (node (lf 3391789) (lf 990879889018814486) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1253509) (lf 3506545) (lf 990906277968969808) (lf 1253509)) (node (lf 33538393350181) (lf 94564442800156) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510062301387) (lf 9298122879135705120814) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906480301) (lf 124806382223408) (lf 15906480301) (lf 15906480301))) (node (node (lf 5435957261) (lf 963857190602063902) (lf 8117459209618201296958) (lf 5435957261)) (node (lf 62125695672337) (lf 125351037239324) (lf 62125695672337) (lf 62125695672337)) (node (lf 941365585509941392) (lf 112156629106752) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 141303956299961) (lf 140751447810128) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 102815008776331) (lf 102263507648570) (lf 102815008776331) (lf 102815008776331)) (node (lf 1548349) (lf 7896125284738862252062) (lf 1548349) (lf 1548349)) (node (lf 1810637) (lf 1144026463994773580) (lf 1810637) (lf 1810637)) (node (lf 3211529) (lf 140748226936846) (lf 3211529) (lf 3211529))) (node (node (lf 2617548835) (lf 125353251864672) (lf 2617548835) (lf 2617548835)) (node (lf 47834058006599) (lf 918828889500385324) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108608413863) (lf 9298276032309361573990) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473723) (lf 855771900465889306) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 828753601639153702) (lf 1204357)) (node (lf 11745435815) (lf 1135032459483644004) (lf 11745435815) (lf 11745435815)) (node (lf 4899528773) (lf 1026915280557473836) (lf 4899528773) (lf 4899528773)) (node (lf 128108608659657) (lf 1022435872064864268) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 11476787339) (lf 3383707) (lf 1153035864822644772) (lf 11476787339)) (node (lf 130304812884133) (lf 918836583665713180) (lf 130304812884133) (lf 130304812884133)) (node (lf 52232238784583) (lf 963872580610555962) (lf 52232238784583) (lf 52232238784583)) (node (lf 62129454063665) (lf 1022438072698765348) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1220629) (lf 94566925991980) (lf 1153049061244076102) (lf 1220629)) (node (lf 12617973924) (lf 1144052852273938460) (lf 12617973924) (lf 12617973924)) (node (lf 103367511432038939215151126) (lf 139646433230912) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020088513050138345532) (lf 855771899526365196) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 34636696870935) (lf 136348368306240) (lf 34636696870935) (lf 34636696870935)) (node (lf 35738356146207) (lf 86868935573534) (lf 35738356146207) (lf 35738356146207)) (node (lf 14966972575) (lf 1135020364117442638) (lf 14966972575) (lf 14966972575)) (node (lf 3293461) (lf 720658413683654676) (lf 3293461) (lf 3293461)))) (node (node (node (lf 303109) (lf 3178841) (lf 855785095008075832) (lf 303109)) (node (lf 7046897705) (lf 139646903238768) (lf 7046897705) (lf 7046897705)) (node (lf 15638012101) (lf 8486340039101441851438) (lf 15638012101) (lf 15638012101)) (node (lf 109412288176133264657432618) (lf 1022438071222370318) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 774698310208405636) (lf 9060220956) (lf 8117450194722365145136) (lf 774698310208405636)) (node (lf 91277957943850287122169870) (lf 7516717084) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609439695047) (lf 927843784262795322) (lf 122609439695047) (lf 122609439695047)) (node (lf 8389599349) (lf 1022438073504071728) (lf 8389599349) (lf 8389599349))) (node (node (lf 10671546515) (lf 837765197262700590) (lf 10671546515) (lf 10671546515)) (node (lf 135252682408086) (lf 8412499010814847860766) (lf 135252682408086) (lf 135252682408086)) (node (lf 1108007568553853078) (lf 7896134317226884448332) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304358953183) (lf 8191201122429109239820) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 88521357582479) (lf 1135019265344110668) (lf 88521357582479) (lf 88521357582479)) (node (lf 140200551768223) (lf 9372062969021915398174) (lf 140200551768223) (lf 140200551768223)) (node (lf 827491) (lf 9372062999808240975958) (lf 827491) (lf 827491)) (node (lf 3490079) (lf 1153042460818767892) (lf 3490079) (lf 3490079)))) (node (node (node (lf 204817) (lf 3424615) (lf 140750240350270) (lf 204817)) (node (lf 3959775243) (lf 1026907583170199580) (lf 3959775243) (lf 3959775243)) (node (lf 1663115) (lf 8412634127599762243630) (lf 1663115) (lf 1663115)) (node (lf 7584194605) (lf 1022425977131155478) (lf 7584194605) (lf 7584194605))) (node (node (lf 113811198697611) (lf 139646432673799) (lf 1153049060304551992) (lf 113811198697611)) (node (lf 8781505959783715651750) (lf 1035941170838618140) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750412305) (lf 1026922977138868282) (lf 53331750412305) (lf 53331750412305)) (node (lf 2089207) (lf 1022439174357893188) (lf 2089207) (lf 2089207))) (node (node (lf 10805780629) (lf 95666438012974) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124558541550665770) (lf 9371783745845017919518) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14967087259) (lf 1135019264605683788) (lf 14967087259) (lf 14967087259)) (node (lf 141304291885304) (lf 8191029986742780477454) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 7010483411371519295630) (lf 117654187327493) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 13624729795) (lf 9297996777246626889772) (lf 13624729795) (lf 13624729795)) (node (lf 1062977070778040484) (lf 1144052852273938528) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3440943) (lf 1153018271696814102) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1384593) (lf 3408249) (lf 990910676015480920) (lf 1384593)) (node (lf 90671650296583557193433100) (lf 1116987273641295900) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 121510062301381) (lf 1116988373153349678) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523751535) (lf 124807724400708) (lf 8523751535) (lf 8523751535))) (node (node (lf 11879456911) (lf 1026907585385365534) (lf 8117504245614475083838) (lf 11879456911)) (node (lf 91882494582086001678942224) (lf 138546787385372) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5839151123) (lf 963883575726948416) (lf 5839151123) (lf 5839151123)) (node (lf 141303956185273) (lf 1044959922616074328) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12550627467) (lf 1035930177937129530) (lf 12550627467) (lf 12550627467)) (node (lf 33539064438813) (lf 9298077834343338311710) (lf 33539064438813) (lf 33539064438813)) (node (lf 1826911) (lf 963883576398102606) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 1153018271159943182) (lf 3326217) (lf 3326217))) (node (node (lf 55528357437477) (lf 8926396512) (lf 55528357437477) (lf 55528357437477)) (node (lf 98530627489893313900199942) (lf 7896134299634698403884) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8781695141208057757862) (lf 1144052852273938544) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375425) (lf 1044923084815794202) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 548869) (lf 3178821) (lf 1153024869035114522) (lf 548869)) (node (lf 15369281699) (lf 139646433230853) (lf 15369281699) (lf 15369281699)) (node (lf 127008023060679) (lf 8412679162496524402732) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500755045) (lf 1022401787203895308) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7379454317793767374980) (lf 3539321) (lf 1044957170078908510) (lf 7379454317793767374980)) (node (lf 103915728511147) (lf 918829986595848220) (lf 103915728511147) (lf 103915728511147)) (node (lf 130306155323533) (lf 9150611976940543574062) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449927727) (lf 124809469231198) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879587985) (lf 86870479208478) (lf 1153043563148984382) (lf 11879587985)) (node (lf 797232803100295312) (lf 1135032458745249820) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14765719748) (lf 117654187327552) (lf 14765719748) (lf 14765719748)) (node (lf 1153058410315055288) (lf 1044959923018727518) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 33537051025421) (lf 1144016568860000314) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311901) (lf 9150512888952648220702) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332689936415) (lf 9298122896727891165262) (lf 53332689936415) (lf 53332689936415)) (node (lf 3326221) (lf 1153025967741452302) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597575) (lf 3359055) (lf 140748629737510) (lf 1597575)) (node (lf 8486285992611741450374) (lf 126452897808486) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973286981) (lf 9371981911925203976236) (lf 5973286981) (lf 5973286981)) (node (lf 1049465172316979368) (lf 1022398488803180558) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1155085) (lf 3539327) (lf 1153025969352065062) (lf 1155085)) (node (lf 8707709976289488486540) (lf 1035930175722176540) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100949364644900102929465358) (lf 1116994970222854202) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577312604388730732592) (lf 1022424878693253158) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1220755) (lf 1026915279751708677) (lf 1153042464845299792) (lf 1220755)) (node (lf 12819308695) (lf 8412490003615593103390) (lf 12819308695) (lf 12819308695)) (node (lf 122610110881943) (lf 1144039658134208576) (lf 122610110881943) (lf 122610110881943)) (node (lf 140754468831452) (lf 140748226920460) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 34636696838159) (lf 963882479369502796) (lf 34636696838159) (lf 34636696838159)) (node (lf 69823216705567) (lf 1026907583976079390) (lf 69823216705567) (lf 69823216705567)) (node (lf 140202699514015) (lf 1135024762163822678) (lf 140202699514015) (lf 140202699514015)) (node (lf 3277079) (lf 972865490375082004) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1613957) (lf 3318163) (lf 140749837697080) (lf 1613957)) (node (lf 11879653541) (lf 1144050653250650119) (lf 11879653541) (lf 11879653541)) (node (lf 5302231115) (lf 918829986595995694) (lf 5302231115) (lf 5302231115)) (node (lf 1958115) (lf 1022424877485293588) (lf 1958115) (lf 1958115))) (node (node (lf 25840603766799) (lf 6442680327) (lf 8191291214212866113584) (lf 25840603766799)) (node (lf 105015240155303) (lf 963882476215304220) (lf 105015240155303) (lf 105015240155303)) (node (lf 8781650092566125297862) (lf 8486466146488078221370) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147495) (lf 1022431476971077688) (lf 8121147495) (lf 8121147495))) (node (node (lf 1253401) (lf 927837185984806917) (lf 1253401) (lf 1253401)) (node (lf 66524816023577) (lf 9371729702649489375262) (lf 66524816023577) (lf 66524816023577)) (node (lf 66526963769417) (lf 9371873843126332932172) (lf 66526963769417) (lf 66526963769417)) (node (lf 140204310388959) (lf 1153025967607234572) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 122608365609119) (lf 113258623926350) (lf 122608365609119) (lf 122608365609119)) (node (lf 35738222010417) (lf 7600842279266732589100) (lf 35738222010417) (lf 35738222010417)) (node (lf 1859747) (lf 1135032458745249888) (lf 1859747) (lf 1859747)) (node (lf 3309861) (lf 828750302433181718) (lf 3309861) (lf 3309861)))) (node (node (node (lf 598057) (lf 3457387) (lf 999906880153960516) (lf 598057)) (node (lf 11745452195) (lf 1144001175226662940) (lf 11745452195) (lf 11745452195)) (node (lf 44535388872717) (lf 927837187193028654) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389500973) (lf 1044959918186889238) (lf 8389500973) (lf 8389500973))) (node (node (lf 7600842271574581174406) (lf 837756401169678366) (lf 1153035866433257532) (lf 7600842271574581174406)) (node (lf 1450033) (lf 117654187327516) (lf 1450033) (lf 1450033)) (node (lf 101553310987325458780586000) (lf 1116994970223247418) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 66528305946681) (lf 1022439174492110918) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14564139161) (lf 1144009971790233646) (lf 14564139161) (lf 14564139161)) (node (lf 103916399583387) (lf 1026907583170478110) (lf 103916399583387) (lf 103916399583387)) (node (lf 14765605018) (lf 9371972922318135263308) (lf 14765605018) (lf 14765605018)) (node (lf 3195139) (lf 846764700405825550) (lf 3195139) (lf 3195139))) (node (node (lf 88521290481808) (lf 1035945570965700694) (lf 88521290481808) (lf 88521290481808)) (node (lf 11953940561512800755716) (lf 94565516705836) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 108203214782563847118798918) (lf 1135032458745348196) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309873) (lf 8117504223624242528278) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 155659) (lf 3293509) (lf 1153040262198132762) (lf 155659)) (node (lf 1368103) (lf 1035953267547095140) (lf 1368103) (lf 1368103)) (node (lf 127008023109831) (lf 9371909854331165917228) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454243881) (lf 1022413881831981068) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1812062219) (lf 3391869) (lf 8191147092427720228900) (lf 1812062219)) (node (lf 103915728511141) (lf 1026916379263352860) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898132676) (lf 9371981913024715604014) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718439) (lf 1022413883442593828) (lf 17114718439) (lf 17114718439))) (node (node (lf 1543675923) (lf 1134993976576671774) (lf 1153049061109858372) (lf 1543675923)) (node (lf 3959840803) (lf 1135033558256893980) (lf 3959840803) (lf 3959840803)) (node (lf 14765555860) (lf 1135024762163740736) (lf 14765555860) (lf 14765555860)) (node (lf 1040507) (lf 7674485122781442850828) (lf 1040507) (lf 1040507))) (node (node (lf 51129237020685) (lf 117656804573248) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100906021037) (lf 8486466131094915432478) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825364418591) (lf 1135020364117311566) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260687) (lf 8117504219226196017166) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335443) (lf 3539279) (lf 936845490254381104) (lf 1335443)) (node (lf 3825541159) (lf 136347495825413) (lf 3825541159) (lf 3825541159)) (node (lf 7047159881) (lf 9298276000423524368428) (lf 7047159881) (lf 7047159881)) (node (lf 909421) (lf 1022408384407977998) (lf 909421) (lf 909421))) (node (node (lf 81000833945388945089052676) (lf 86870478536732) (lf 7010609521500759752752) (lf 81000833945388945089052676)) (node (lf 34637904994347) (lf 1144016568389681180) (lf 34637904994347) (lf 34637904994347)) (node (lf 114912858300559) (lf 7896125300132025040954) (lf 114912858300559) (lf 114912858300559)) (node (lf 958515) (lf 140752723427366) (lf 958515) (lf 958515))) (node (node (lf 47830836371475) (lf 94566926385196) (lf 1153043564893814872) (lf 47830836371475)) (node (lf 16577405079) (lf 9371720695450234617886) (lf 16577405079) (lf 16577405079)) (node (lf 135804653068487) (lf 1144040757645852736) (lf 135804653068487) (lf 135804653068487)) (node (lf 2089087) (lf 7674638245168773726220) (lf 2089087) (lf 2089087))) (node (node (lf 10551960982613777399830) (lf 1026932874152804428) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325179) (lf 9150620975343705309214) (lf 17114325179) (lf 17114325179)) (node (lf 53332690018385) (lf 9371972927815693402198) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244315) (lf 1153018271562596372) (lf 3244315) (lf 3244315)))) (node (node (node (lf 319495) (lf 3473761) (lf 990895282852692028) (lf 319495)) (node (lf 15637815465) (lf 783713199668314140) (lf 15637815465) (lf 15637815465)) (node (lf 13758980291) (lf 95665028333614) (lf 13758980291) (lf 13758980291)) (node (lf 1859755) (lf 1044959918052671508) (lf 1859755) (lf 1859755))) (node (node (lf 81604190059559036492267526) (lf 126452897726492) (lf 1153043562209460272) (lf 81604190059559036492267526)) (node (lf 131404458762415) (lf 112157702848540) (lf 131404458762415) (lf 131404458762415)) (node (lf 8781650092566125265038) (lf 1026922976333529146) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7986798679) (lf 1044959920737026108) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825410069) (lf 963865986829303854) (lf 3825410069) (lf 3825410069)) (node (lf 1515689) (lf 7896044219945569435678) (lf 1515689) (lf 1515689)) (node (lf 14564384969) (lf 963882477960216652) (lf 14564384969) (lf 14564384969)) (node (lf 1153061708850118846) (lf 1153040261258608652) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 105014032031887) (lf 113258624057422) (lf 105014032031887) (lf 105014032031887)) (node (lf 1441187619047702576) (lf 9150368781461153497132) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 107598678076773038304280612) (lf 1135033558256894048) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260711) (lf 891800697216483350) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1384583) (lf 3441009) (lf 999907979665588294) (lf 1384583)) (node (lf 12550758539) (lf 918828887084204060) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939109294114947140) (lf 8486466139891008454702) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676909) (lf 140752723329050) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473615) (lf 918821194462494750) (lf 1153049060572987452) (lf 3288473615)) (node (lf 62126769446959) (lf 1117010363385823260) (lf 62126769446959) (lf 62126769446959)) (node (lf 114912858316945) (lf 9372080998813587701818) (lf 114912858316945) (lf 114912858316945)) (node (lf 13872496543863466033208) (lf 1022438075651555408) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10404224882845061103626) (lf 927843786880041018) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 855787295844155546) (lf 1134993975837982750) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332555702301) (lf 9371981929517390020684) (lf 53332555702301) (lf 53332555702301)) (node (lf 3547567) (lf 990879888481943566) (lf 3547567) (lf 3547567))) (node (node (lf 88521290481808) (lf 1135024762902249558) (lf 88521290481808) (lf 88521290481808)) (node (lf 15369609413) (lf 7896125292435443646508) (lf 15369609413) (lf 15369609413)) (node (lf 131407277777063) (lf 1117019159479058534) (lf 131407277777063) (lf 131407277777063)) (node (lf 3309881) (lf 1153049058022850582) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 548883) (lf 3227975) (lf 828752502127525924) (lf 548883)) (node (lf 88859811084653856798556166) (lf 125353386180708) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466157489772093574) (lf 1135001672419639340) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66528037642313) (lf 1022424876948422668) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11476770955) (lf 3506557) (lf 1153024869706203172) (lf 11476770955)) (node (lf 130304812916909) (lf 1135002771930857500) (lf 130304812916909) (lf 130304812916909)) (node (lf 8707854107422429315212) (lf 9298276001523035996206) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718383) (lf 1022425978070679588) (lf 17114718383) (lf 17114718383))) (node (node (lf 10403094675) (lf 783720902222528556) (lf 8191327255104513048646) (lf 10403094675)) (node (lf 12416491669) (lf 139646433361948) (lf 12416491669) (lf 12416491669)) (node (lf 48934106488855) (lf 7516979264) (lf 48934106488855) (lf 48934106488855)) (node (lf 14020088513050675347548) (lf 720660612170072076) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10478164998020038606860) (lf 126452897726528) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 35738356244527) (lf 9371909846634584522782) (lf 35738356244527) (lf 35738356244527)) (node (lf 17114587351) (lf 1035941171509903438) (lf 17114587351) (lf 17114587351)) (node (lf 3195157) (lf 8191345238716696985614) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1089541) (lf 3342673) (lf 1044931881311469616) (lf 1089541)) (node (lf 7046766629) (lf 138547391594608) (lf 7046766629) (lf 7046766629)) (node (lf 15638012103) (lf 7896044228741662457902) (lf 15638012103) (lf 15638012103)) (node (lf 909355) (lf 1022425976594284558) (lf 909355) (lf 909355))) (node (node (lf 95117487743115) (lf 102263507337244) (lf 8560145030894435418160) (lf 95117487743115)) (node (lf 34637904994319) (lf 6442975260) (lf 34637904994319) (lf 34637904994319)) (node (lf 131406606508239) (lf 9150503897146556252218) (lf 131406606508239) (lf 131406606508239)) (node (lf 679987) (lf 1022425978875985968) (lf 679987) (lf 679987))) (node (node (lf 10256777031044749778950) (lf 1135001673023848492) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 16577257623) (lf 7600842271570151194654) (lf 16577257623) (lf 16577257623)) (node (lf 999917878962077846) (lf 1135043453861691456) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 14093884496544902398014) (lf 1153022669072302092) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88521357615247) (lf 112159246647372) (lf 88521357615247) (lf 88521357615247)) (node (lf 12819226783) (lf 1134993975838375966) (lf 12819226783) (lf 12819226783)) (node (lf 1585320401457348688) (lf 1135024762163953750) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3490077) (lf 1153025968144105492) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1368199) (lf 3424613) (lf 972881983854805054) (lf 1368199)) (node (lf 3020251171) (lf 927828389891653660) (lf 3020251171) (lf 3020251171)) (node (lf 1695947) (lf 7600977388355065577518) (lf 1695947) (lf 1695947)) (node (lf 7584194661) (lf 1022408384944848918) (lf 7584194661) (lf 7584194661))) (node (node (lf 81605370723245044522893318) (lf 138547391594524) (lf 1153035866164822072) (lf 81605370723245044522893318)) (node (lf 131403384938639) (lf 963883575726948380) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843434573) (lf 1135009369001033786) (lf 62127843434573) (lf 62127843434573)) (node (lf 2040055) (lf 1022425980218163268) (lf 2040055) (lf 2040055))) (node (node (lf 10805780631) (lf 1026916381612605486) (lf 10805780631) (lf 10805780631)) (node (lf 16711622809) (lf 837756399626174494) (lf 16711622809) (lf 16711622809)) (node (lf 16711884953) (lf 1026932871938179148) (lf 16711884953) (lf 16711884953)) (node (lf 141304359002361) (lf 1153049057351761932) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 122606218043535) (lf 1135020364855738446) (lf 122606218043535) (lf 122606218043535)) (node (lf 4765294659) (lf 837764095133827116) (lf 4765294659) (lf 4765294659)) (node (lf 128108474179749) (lf 139646433362016) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457325) (lf 999887088273571862) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1384581) (lf 3539313) (lf 999913477223727184) (lf 1384581)) (node (lf 26941055082509) (lf 1026915279751708700) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 9371909855430677545006) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135037413527748780) (lf 124806919094328) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 5436219409) (lf 963857190736281630) (lf 8191246185913173721150) (lf 5436219409)) (node (lf 62126769446953) (lf 126450683084828) (lf 62126769446953) (lf 62126769446953)) (node (lf 114912791199888) (lf 112157702848576) (lf 114912791199888) (lf 114912791199888)) (node (lf 136905775456473) (lf 140752723771472) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10671579275) (lf 102263641866298) (lf 10671579275) (lf 10671579275)) (node (lf 35738222026797) (lf 918821191845249054) (lf 35738222026797) (lf 35738222026797)) (node (lf 2072797) (lf 9298276018015710412876) (lf 2072797) (lf 2072797)) (node (lf 3227913) (lf 1153012773601722382) (lf 3227913) (lf 3227913))) (node (node (lf 11208532131) (lf 125353386082400) (lf 11208532131) (lf 11208532131)) (node (lf 56630687899719) (lf 9150503889449974857772) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726941383) (lf 9372063008604333998182) (lf 135805726941383) (lf 135805726941383)) (node (lf 3506491) (lf 936836693758705690) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597573) (lf 3375437) (lf 936839992696242214) (lf 1597573)) (node (lf 11745419427) (lf 1144039658604183652) (lf 11745419427) (lf 11745419427)) (node (lf 5436416071) (lf 9150611975841031946284) (lf 5436416071) (lf 5436416071)) (node (lf 136904835899593) (lf 1022438071088152588) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13624270987) (lf 3408255) (lf 8560081975002093977638) (lf 13624270987)) (node (lf 130304812884109) (lf 927843783054671900) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535523106831) (lf 102261024358458) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510992464) (lf 1022439172210409508) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10182728842672787832836) (lf 94567060209708) (lf 8117540284307098763344) (lf 10182728842672787832836)) (node (lf 12617973908) (lf 774706001621647390) (lf 12617973908) (lf 12617973908)) (node (lf 103367511432038939215052822) (lf 1035953265466703936) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 114852565098911132447113276) (lf 882793497290637324) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 52228882915351) (lf 136347495432199) (lf 52228882915351) (lf 52228882915351)) (node (lf 69823350956079) (lf 1116979577060327454) (lf 69823350956079) (lf 69823350956079)) (node (lf 17114587295) (lf 1144027563506401358) (lf 17114587295) (lf 17114587295)) (node (lf 3326229) (lf 720660612706942996) (lf 3326229) (lf 3326229)))) (node (node (node (lf 565253) (lf 3211609) (lf 936849888300892216) (lf 565253)) (node (lf 11342766245) (lf 139647037456496) (lf 11342766245) (lf 11342766245)) (node (lf 14564335817) (lf 837765195719196718) (lf 14564335817) (lf 14564335817)) (node (lf 1958125) (lf 1022439170734014478) (lf 1958125) (lf 1958125))) (node (node (lf 918813498284261508) (lf 112159246352412) (lf 1153029268558086192) (lf 918813498284261508)) (node (lf 91277957943849737030778894) (lf 136347495432220) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122609439694991) (lf 8486430117691059191866) (lf 122609439694991) (lf 122609439694991)) (node (lf 8121131109) (lf 1022439173015715888) (lf 8121131109) (lf 8121131109))) (node (node (lf 118208171532435) (lf 95666437619758) (lf 118208171532435) (lf 118208171532435)) (node (lf 135252279607446) (lf 8486285987109820284958) (lf 135252279607446) (lf 135252279607446)) (node (lf 1777753) (lf 927853679867445324) (lf 1777753) (lf 1777753)) (node (lf 141304358953151) (lf 1153024868095590412) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 105014166282391) (lf 1144026464464650316) (lf 105014166282391) (lf 105014166282391)) (node (lf 1144019321196232862) (lf 9372080983420424912926) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 843875) (lf 9372081014206750490710) (lf 843875) (lf 843875)) (node (lf 3178789) (lf 1153049057888632852) (lf 3178789) (lf 3178789)))) (node (node (node (lf 335889) (lf 3457383) (lf 891820489096872004) (lf 335889)) (node (lf 11745468587) (lf 1035914782559158300) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 918829989012013102) (lf 1679437) (lf 1679437)) (node (lf 8389501029) (lf 1022431474689376278) (lf 8389501029) (lf 8389501029))) (node (node (lf 113811198828687) (lf 139647037456412) (lf 8191210156016643063868) (lf 113811198828687)) (node (lf 8781442908838841073806) (lf 113257214492700) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843418185) (lf 1035930176393625658) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577781975) (lf 1044959921273897028) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416393365) (lf 95666572230702) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124558541550665754) (lf 918821190502973470) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832722075) (lf 1144026463994642508) (lf 14832722075) (lf 14832722075)) (node (lf 17249059068) (lf 1153003977508569102) (lf 17249059068) (lf 17249059068))) (node (node (lf 8191075032088930599054) (lf 117656670437462) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1017924579749298371) (lf 918828887084367916) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 1044961022799544484) (lf 1035953266137808996) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3457327) (lf 1153022669743390742) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1646737) (lf 3424633) (lf 999917875270238296) (lf 1646737)) (node (lf 90673421238059478307651620) (lf 1135001672419213340) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306155323589) (lf 1135002771931267118) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584211023) (lf 124807858618438) (lf 7584211023) (lf 7584211023))) (node (node (lf 14026940559) (lf 1026907585519583262) (lf 1153035866567475262) (lf 14026940559)) (node (lf 97318524526761) (lf 139646433230876) (lf 97318524526761) (lf 97318524526761)) (node (lf 14832836805) (lf 113256140750912) (lf 14832836805) (lf 14832836805)) (node (lf 141303956054201) (lf 140752723837016) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 837756402512576650) (lf 102263507779642) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 68723570860077) (lf 7896134291938117009438) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690001999) (lf 8412679181188222074958) (lf 53332690001999) (lf 53332690001999)) (node (lf 3178765) (lf 1153022669206519822) (lf 3178765) (lf 3178765))) (node (node (lf 10773096719422698307588) (lf 9060614240) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 98531217785703672605851654) (lf 927836087681400876) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076843046387410583718) (lf 9372081032898448162936) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408193) (lf 140748227035162) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 90119) (lf 3195205) (lf 1153025968546758682) (lf 90119)) (node (lf 11611218085) (lf 139646903238752) (lf 11611218085) (lf 11611218085)) (node (lf 118211393151171) (lf 963864885774172204) (lf 118211393151171) (lf 118211393151171)) (node (lf 57731273498665) (lf 124805308317708) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1138699) (lf 3187075) (lf 140752387833950) (lf 1138699)) (node (lf 97318390292621) (lf 927837185984806940) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306960629957) (lf 9371972905825460846638) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523735119) (lf 127558583844968) (lf 8523735119) (lf 8523735119))) (node (node (lf 14027071633) (lf 1116979577932939294) (lf 1153049060707205182) (lf 14027071633)) (node (lf 97318457409680) (lf 1144039658134208540) (lf 97318457409680) (lf 97318457409680)) (node (lf 120960776175764) (lf 1035945568885194816) (lf 120960776175764) (lf 120960776175764)) (node (lf 1121531562716496056) (lf 140752723886174) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 51129237069837) (lf 112159246352448) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570745373) (lf 9298086841542593069086) (lf 68723570745373) (lf 68723570745373)) (node (lf 69825498701855) (lf 9371909873022863589454) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162383) (lf 7674728318260832927758) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1204363) (lf 3408207) (lf 828759099197292592) (lf 1204363)) (node (lf 1384489) (lf 1135033558995271782) (lf 1384489) (lf 1384489)) (node (lf 7047028805) (lf 1116987273641852972) (lf 7047028805) (lf 7047028805)) (node (lf 9150634525732254580904) (lf 1022399588314824718) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 42333143965709) (lf 8926265351) (lf 8117504232420335550502) (lf 42333143965709)) (node (lf 8707709974640019669132) (lf 102262098051100) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929432590) (lf 1135009369000771642) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 974965) (lf 1022425978204897318) (lf 974965) (lf 974965))) (node (node (lf 1253525) (lf 1026915281966759980) (lf 1153043564356943952) (lf 1253525)) (node (lf 16577454265) (lf 774706004842872862) (lf 16577454265) (lf 16577454265)) (node (lf 135804250415303) (lf 126451354222656) (lf 135804250415303) (lf 135804250415303)) (node (lf 140754468831420) (lf 7231862344203410636812) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 52228882882575) (lf 963882479503720524) (lf 52228882882575) (lf 52228882882575)) (node (lf 69823216607263) (lf 9150611968144450551838) (lf 69823216607263) (lf 69823216607263)) (node (lf 1144036915261587614) (lf 1144031961552781398) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3293463) (lf 990879888884596756) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1105927) (lf 3342687) (lf 855787294031331388) (lf 1105927)) (node (lf 12416524453) (lf 1144052852743716988) (lf 12416524453) (lf 12416524453)) (node (lf 5302214723) (lf 963865983540789294) (lf 5302214723) (lf 5302214723)) (node (lf 1958091) (lf 1022425976996937748) (lf 1958091) (lf 1958091))) (node (node (lf 43433863553039) (lf 9060483100) (lf 1153035865627951152) (lf 43433863553039)) (node (lf 97318524477583) (lf 112156629106716) (lf 97318524477583) (lf 97318524477583)) (node (lf 8191291231262545068174) (lf 963872582355566650) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8121147479) (lf 140752723574840) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677910037) (lf 927837189676056622) (lf 1677910037) (lf 1677910037)) (node (lf 1405158271937216536) (lf 837756396404949022) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 12691792317210438467608) (lf 963882476886474828) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 140204310257855) (lf 1153029266142167052) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 87421577519247) (lf 113258758144078) (lf 87421577519247) (lf 87421577519247)) (node (lf 11806208975238779568176) (lf 7895990184446622285868) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876069) (lf 1144039658134208608) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 846764700942696470) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79791760605869320014184452) (lf 3285391) (lf 140750643003460) (lf 79791760605869320014184452)) (node (lf 12550791339) (lf 783720896249823260) (lf 12550791339) (lf 12550791339)) (node (lf 51132727140365) (lf 8412643134799017001006) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315497005) (lf 124805308432410) (lf 7315497005) (lf 7315497005))) (node (node (lf 7600842271574514024582) (lf 86870344597534) (lf 1153040264479834172) (lf 7600842271574514024582)) (node (lf 26941189365801) (lf 1026938369496236060) (lf 26941189365801) (lf 26941189365801)) (node (lf 101553901283135817486237712) (lf 1135009369001164858) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 66527500640313) (lf 1044959921408114758) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1269787) (lf 1144009971924451374) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 1035914782559436830) (lf 105015911211163) (lf 105015911211163)) (node (lf 14899822746) (lf 1035940071998275660) (lf 14899822746) (lf 14899822746)) (node (lf 3326211) (lf 855771899660582926) (lf 3326211) (lf 3326211))) (node (node (lf 88521290481808) (lf 1035945571099918422) (lf 88521290481808) (lf 88521290481808)) (node (lf 13758931139) (lf 1116987273641459756) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118798886) (lf 1144039658134306916) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211577) (lf 8191291199919214952470) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 286731) (lf 3342661) (lf 1153042461221421082) (lf 286731)) (node (lf 56628003282983) (lf 1035953267681312868) (lf 56628003282983) (lf 56628003282983)) (node (lf 7896134315035445444742) (lf 1026915279752134700) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500755017) (lf 1022418279878557708) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5033385995) (lf 3416479) (lf 1153018272636338212) (lf 5033385995)) (node (lf 97318390243469) (lf 1035923578652311580) (lf 97318390243469) (lf 97318390243469)) (node (lf 8117504253868195217548) (lf 1116988373153480750) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911055) (lf 1022418281489170468) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812111379) (lf 1144001175697211422) (lf 8117504250012521594950) (lf 1812111379)) (node (lf 3959840787) (lf 1144040757645852700) (lf 3959840787) (lf 3959840787)) (node (lf 1761367) (lf 1144031961552699456) (lf 1761367) (lf 1761367)) (node (lf 1007675) (lf 1152999579327774732) (lf 1007675) (lf 1007675))) (node (node (lf 51131384569877) (lf 8926265408) (lf 51131384569877) (lf 51131384569877)) (node (lf 16980091053) (lf 963857189192777758) (lf 16980091053) (lf 16980091053)) (node (lf 69825364353055) (lf 1144027563506270286) (lf 69825364353055) (lf 69825364353055)) (node (lf 3293455) (lf 8191291195521168441358) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597587) (lf 3178833) (lf 972874287273410608) (lf 1597587)) (node (lf 7046766631) (lf 136348368306288) (lf 7046766631) (lf 7046766631)) (node (lf 13490512069) (lf 837765192497971246) (lf 13490512069) (lf 13490512069)) (node (lf 893003) (lf 1022413881966198798) (lf 893003) (lf 893003))) (node (node (lf 81000834017446539126980612) (lf 94567060045852) (lf 8191201142220318539824) (lf 81000834017446539126980612)) (node (lf 26941189349391) (lf 112155286831132) (lf 26941189349391) (lf 26941189349391)) (node (lf 122609573945543) (lf 918836585008037946) (lf 122609573945543) (lf 122609573945543)) (node (lf 974947) (lf 1022418282294476848) (lf 974947) (lf 974947))) (node (node (lf 10256524826167014998022) (lf 94565516541959) (lf 1153049062452035672) (lf 10256524826167014998022)) (node (lf 12819161239) (lf 6862972508620426952734) (lf 12819161239) (lf 12819161239)) (node (lf 122609976533143) (lf 136347495825472) (lf 122609976533143) (lf 122609976533143)) (node (lf 69826975096895) (lf 8117360102938608271372) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 10551960982613777399822) (lf 1035940073407561804) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 105015911243935) (lf 9298194927933650157598) (lf 105015911243935) (lf 105015911243935)) (node (lf 53332555800657) (lf 1035945569556414550) (lf 53332555800657) (lf 53332555800657)) (node (lf 3277083) (lf 7010609506107596963860) (lf 3277083) (lf 3277083)))) (node (node (node (lf 581639) (lf 3490145) (lf 999902482107449404) (lf 581639)) (node (lf 15637881001) (lf 837756396002066460) (lf 15637881001) (lf 15637881001)) (node (lf 1679563) (lf 1116988373153087534) (lf 1679563) (lf 1679563)) (node (lf 1663147) (lf 140752723279892) (lf 1663147) (lf 1663147))) (node (node (lf 81605370651179753903570950) (lf 8926396444) (lf 1153049059767681072) (lf 81605370651179753903570950)) (node (lf 131403519221903) (lf 1117004865827602460) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781650092016033906830) (lf 1035930175722487866) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114800375) (lf 140752723607612) (lf 17114800375) (lf 17114800375))) (node (node (lf 5972893717) (lf 95666437881902) (lf 5972893717) (lf 5972893717)) (node (lf 1515673) (lf 837756398552432670) (lf 1515673) (lf 1515673)) (node (lf 16711885015) (lf 9150548943038434689100) (lf 16711885015) (lf 16711885015)) (node (lf 1153061708849987774) (lf 8191345237617185357836) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 122606218076303) (lf 113258758275150) (lf 122606218076303) (lf 122606218076303)) (node (lf 1441187619047669808) (lf 9297942734051098345516) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 107598678076771388835266596) (lf 1144040757645852768) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309863) (lf 936836693490270230) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1646727) (lf 3457393) (lf 140750777221190) (lf 1646727)) (node (lf 1417261) (lf 927836086473162780) (lf 1417261) (lf 1417261)) (node (lf 100344827885064449117683724) (lf 963865985285799982) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16980484301) (lf 124805576917028) (lf 16980484301) (lf 16980484301))) (node (node (lf 5435957263) (lf 927828393583034398) (lf 1153029269497610302) (lf 5435957263)) (node (lf 62125695672361) (lf 1135024762163740700) (lf 62125695672361) (lf 62125695672361)) (node (lf 114912791199944) (lf 927853678659469376) (lf 114912791199944) (lf 114912791199944)) (node (lf 141303956300009) (lf 1022439175163199568) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 102815008776339) (lf 963872583764852794) (lf 102815008776339) (lf 102815008776339)) (node (lf 103366643761306) (lf 1144001175226941470) (lf 103366643761306) (lf 103366643761306)) (node (lf 68725987057693) (lf 1117004865827897420) (lf 68725987057693) (lf 68725987057693)) (node (lf 3383707) (lf 999887087736700942) (lf 3383707) (lf 3383707))) (node (node (lf 10805772432) (lf 1144031962022789206) (lf 10805772432) (lf 10805772432)) (node (lf 8412634141899923931268) (lf 918828888426643500) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805324288199) (lf 1135033558256975974) (lf 135805324288199) (lf 135805324288199)) (node (lf 3359035) (lf 792721505682587674) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260743) (lf 855774099891798052) (lf 77978150488493595035746308)) (node (lf 10847144904496058220550) (lf 1117018060839911524) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8486466157489704943750) (lf 1144008871808598060) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751488355205487591464) (lf 1022425976460066828) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13624254603) (lf 3539325) (lf 8560145024297365651492) (lf 13624254603)) (node (lf 130304007577741) (lf 1144009971319816220) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898083468) (lf 9372062977818008420398) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040714415) (lf 1022431475628900388) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403111059) (lf 837764097616855084) (lf 8191345269503022563398) (lf 10403111059)) (node (lf 12684927125) (lf 1135043453861691420) (lf 12684927125) (lf 12684927125)) (node (lf 52232641372183) (lf 136347495694400) (lf 52232641372183) (lf 52232641372183)) (node (lf 14020088513050675347516) (lf 792721504743063564) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1302559) (lf 8926396480) (lf 1302559) (lf 1302559)) (node (lf 35738356244511) (lf 1026907583170740254) (lf 35738356244511) (lf 35738356244511)) (node (lf 14967038111) (lf 9371981930616901648462) (lf 14967038111) (lf 14967038111)) (node (lf 3227925) (lf 1153042460416114702) (lf 3227925) (lf 3227925)))) (node (node (node (lf 106501) (lf 3424599) (lf 140749300826160) (lf 106501)) (node (lf 3825606697) (lf 138546787516423) (lf 3825606697) (lf 3825606697)) (node (lf 14027399365) (lf 837765194645454894) (lf 14027399365) (lf 14027399365)) (node (lf 811051) (lf 936826794463068174) (lf 811051) (lf 811051))) (node (node (lf 112711552835723) (lf 102263641554972) (lf 1153025970023153712) (lf 112711552835723)) (node (lf 34637770711055) (lf 125351036977180) (lf 34637770711055) (lf 34637770711055)) (node (lf 122609573945487) (lf 9298077849736501100602) (lf 122609573945487) (lf 122609573945487)) (node (lf 2023651) (lf 1022431476434206768) (lf 2023651) (lf 2023651))) (node (node (lf 10256777031044682629126) (lf 1144008872278605868) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 104465954029718) (lf 7895990176750040891422) (lf 104465954029718) (lf 104465954029718)) (node (lf 1108007568621101206) (lf 1144050653250650176) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 14093884496544365527102) (lf 7010609501709550452748) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 105014166282395) (lf 1117004866700378188) (lf 105014166282395) (lf 105014166282395)) (node (lf 17114325167) (lf 1144001175227334686) (lf 17114325167) (lf 17114325167)) (node (lf 1585320401457315920) (lf 1144031961552912470) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3359007) (lf 1153035863748902932) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1630343) (lf 3457381) (lf 990896382364319806) (lf 1630343)) (node (lf 3959791659) (lf 963857187447488540) (lf 3959791659) (lf 3959791659)) (node (lf 13893197963) (lf 7896125293534955274286) (lf 13893197963) (lf 13893197963)) (node (lf 8389533805) (lf 1022413882503069718) (lf 8389533805) (lf 8389533805))) (node (node (lf 96217938911371) (lf 138547525812252) (lf 1153040264211398712) (lf 96217938911371)) (node (lf 131404458745999) (lf 113256140750876) (lf 131404458745999) (lf 131404458745999)) (node (lf 53331750412361) (lf 1144016568389992506) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114783975) (lf 1022431477776384068) (lf 17114783975) (lf 17114783975))) (node (node (lf 12416393367) (lf 1035923580733145134) (lf 12416393367) (lf 12416393367)) (node (lf 1531963) (lf 9150422816960100646942) (lf 1531963) (lf 1531963)) (node (lf 1117012018962432152) (lf 112157703012428) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 141304291885304) (lf 720657313769357326) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 122608365592727) (lf 1144027563976278094) (lf 122608365592727) (lf 122608365592727)) (node (lf 5033730115) (lf 8412553061706957799468) (lf 5033730115) (lf 5033730115)) (node (lf 130307497435301) (lf 1135043453861691488) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522861) (lf 1044923084547358742) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1646725) (lf 3252619) (lf 1044949473497514064) (lf 1646725)) (node (lf 33538393350157) (lf 1035922479140667420) (lf 33538393350157) (lf 33538393350157)) (node (lf 112713566560397) (lf 1026916379263762478) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 124807187529788) (lf 1957999) (lf 1957999))) (node (node (lf 9731956877) (lf 86870344859678) (lf 1153030369009254462) (lf 9731956877)) (node (lf 62126769446929) (lf 7516979228) (lf 62126769446929) (lf 62126769446929)) (node (lf 114912791167120) (lf 1117004865827602496) (lf 114912791167120) (lf 114912791167120)) (node (lf 136905775325369) (lf 1022438076188426328) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12550660251) (lf 1026922978548154426) (lf 12550660251) (lf 12550660251)) (node (lf 35738222026781) (lf 918821192918990878) (lf 35738222026781) (lf 35738222026781)) (node (lf 16980353229) (lf 9372062994310682837068) (lf 16980353229) (lf 16980353229)) (node (lf 3260681) (lf 7674638246268285353998) (lf 3260681) (lf 3260681))) (node (node (lf 1017906985415508131) (lf 126452763508832) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 56630687883331) (lf 9298077842039919706156) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076870068535266394310) (lf 1135043453861691504) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522875) (lf 990879889287249946) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 972868789715271718) (lf 1138823)) (node (lf 127005338427555) (lf 1144039658738401380) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973286983) (lf 9298185928430976794668) (lf 5973286983) (lf 5973286983)) (node (lf 136904835899561) (lf 1022439170599796748) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11476885643) (lf 3441023) (lf 1153018272770555942) (lf 11476885643)) (node (lf 6936768500368374268044) (lf 963872580610506780) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232238784527) (lf 1026922976333267002) (lf 52232238784527) (lf 52232238784527)) (node (lf 13577312605488510992432) (lf 1044959919126413348) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10182728842672787832836) (lf 918828890909671468) (lf 8191327260602071187536) (lf 10182728842672787832836)) (node (lf 12349374612) (lf 7600833264370896437278) (lf 12349374612) (lf 12349374612)) (node (lf 103367511432038389123694614) (lf 125351842578496) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141304224653533) (lf 936836692819181580) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 34636696870927) (lf 138547391594560) (lf 34636696870927) (lf 34636696870927)) (node (lf 69823350956063) (lf 1134993975838244894) (lf 69823350956063) (lf 69823350956063)) (node (lf 140202699579599) (lf 1035945568885276758) (lf 140202699579599) (lf 140202699579599)) (node (lf 3162391) (lf 1153006176934510612) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1155205) (lf 3227993) (lf 972878685319921720) (lf 1155205)) (node (lf 11879653543) (lf 1135043454465704056) (lf 11879653543) (lf 11879653543)) (node (lf 15638077641) (lf 9150422825756193669166) (lf 15638077641) (lf 15638077641)) (node (lf 1941731) (lf 1044959917650018318) (lf 1941731) (lf 1941731))) (node (node (lf 918828891447050372) (lf 113258757996572) (lf 1153030368069730352) (lf 918828891447050372)) (node (lf 97318524510375) (lf 138546787123228) (lf 97318524510375) (lf 97318524510375)) (node (lf 131406606491847) (lf 927843785336537146) (lf 131406606491847) (lf 131406606491847)) (node (lf 8389566565) (lf 1044959919931719728) (lf 8389566565) (lf 8389566565))) (node (node (lf 14429642899) (lf 95666571837486) (lf 14429642899) (lf 14429642899)) (node (lf 135252682260630) (lf 783713204097630238) (lf 135252682260630) (lf 135252682260630)) (node (lf 53332287348809) (lf 8412643151291691417676) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304358887647) (lf 7674701295563557027852) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 122606352326807) (lf 1144026464598868044) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738356260921) (lf 6862972516317008347180) (lf 35738356260921) (lf 35738356260921)) (node (lf 1876195) (lf 1035953265466703968) (lf 1876195) (lf 1876195)) (node (lf 3195173) (lf 720660612841160726) (lf 3195173) (lf 3195173)))) (node (node (node (lf 598033) (lf 3309929) (lf 936856485370658884) (lf 598033)) (node (lf 11611234467) (lf 86868935032860) (lf 11611234467) (lf 11611234467)) (node (lf 44535388921869) (lf 9150503890549486485550) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693645) (lf 1022435872735952918) (lf 7315693645) (lf 7315693645))) (node (node (lf 6420178585566483398790) (lf 774706006386376734) (lf 1153025970828460092) (lf 6420178585566483398790)) (node (lf 8781505959783715651726) (lf 1117005965339246620) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62128917192781) (lf 9150620990736868098106) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023655) (lf 140752723673156) (lf 2023655) (lf 2023655))) (node (node (lf 14563877013) (lf 1116988374025961518) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124558541550600218) (lf 927828389891932190) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14966939803) (lf 8486529206778466173004) (lf 14966939803) (lf 14966939803)) (node (lf 17249059064) (lf 720660612304289806) (lf 17249059064) (lf 17249059064))) (node (node (lf 8191210140627843104918) (lf 117654187327495) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1613893) (lf 963864884029161516) (lf 1613893) (lf 1613893)) (node (lf 1062975421309026468) (lf 9298194966416557129828) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3506479) (lf 1153024868766679062) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1384601) (lf 3449251) (lf 140751985180760) (lf 1384601)) (node (lf 90673421238059478307651596) (lf 1144008871808172060) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724033677) (lf 1144009971320225838) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584210991) (lf 124808529707088) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805715085) (lf 1035914784640122910) (lf 1153040264614051902) (lf 10805715085)) (node (lf 97318524526737) (lf 1035953265466703900) (lf 97318524526737) (lf 97318524526737)) (node (lf 14832836757) (lf 113257214492736) (lf 14832836757) (lf 14832836757)) (node (lf 136904835801273) (lf 1022439175968505948) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15944730714125) (lf 102263641997370) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570860061) (lf 927828391100006430) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825498701911) (lf 8486466157483194499150) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195149) (lf 1153024868229808142) (lf 3195149) (lf 3195149))) (node (node (lf 88255274378863047984037892) (lf 136348502524000) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821732469624815622) (lf 8412643133699505373228) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870067985174806694) (lf 1022395190134030348) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473729) (lf 1153018271965249562) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 155655) (lf 3227973) (lf 8191291202118238208026) (lf 155655)) (node (lf 15369347237) (lf 139646433230855) (lf 15369347237) (lf 15369347237)) (node (lf 127007486173379) (lf 9150548925446248644652) (lf 127007486173379) (lf 127007486173379)) (node (lf 66528037642343) (lf 1022407284762116108) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1006739467) (lf 3219847) (lf 140753058922600) (lf 1006739467)) (node (lf 103915460059301) (lf 963865983540641820) (lf 103915460059301) (lf 103915460059301)) (node (lf 121509793800333) (lf 1035923579323858990) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735087) (lf 17181728928) (lf 8523735087) (lf 8523735087))) (node (node (lf 14027202705) (lf 1116979578067157022) (lf 1153035866970128452) (lf 14027202705)) (node (lf 97318457376912) (lf 126451354222620) (lf 97318457376912) (lf 97318457376912)) (node (lf 14765719700) (lf 117655261069376) (lf 14765719700) (lf 14765719700)) (node (lf 1153058409375531192) (lf 140753059471464) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 51131384569883) (lf 113258757996608) (lf 51131384569883) (lf 51131384569883)) (node (lf 12685107373) (lf 9371873817837565493278) (lf 12685107373) (lf 12685107373)) (node (lf 69825364418639) (lf 113257214640206) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211535) (lf 8191246159524894654478) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335435) (lf 3457359) (lf 846773497706807344) (lf 1335435)) (node (lf 2751782949) (lf 1144040758115811430) (lf 2751782949) (lf 2751782949)) (node (lf 5973352521) (lf 1135001672419770412) (lf 5973352521) (lf 5973352521)) (node (lf 1117020816129196200) (lf 1022401787338113038) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 42334217805837) (lf 139647037456389) (lf 1153035864956862502) (lf 42334217805837)) (node (lf 8707709976289488437388) (lf 1116994970222805020) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364644899552838074382) (lf 1144016568389730362) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 958563) (lf 1022431475763118118) (lf 958563) (lf 958563))) (node (node (lf 1237015) (lf 1026915279751708679) (lf 1153049061915164752) (lf 1237015)) (node (lf 12416508055) (lf 9150359766565317345310) (lf 12416508055) (lf 12416508055)) (node (lf 119311441649815) (lf 1117019159478976576) (lf 119311441649815) (lf 119311441649815)) (node (lf 140754468700348) (lf 8191093036038052151308) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 52231030431767) (lf 112159112298572) (lf 52231030431767) (lf 52231030431767)) (node (lf 12819325103) (lf 9298185920734395400222) (lf 12819325103) (lf 12819325103)) (node (lf 53332690051161) (lf 8486529212276024311894) (lf 53332690051161) (lf 53332690051161)) (node (lf 3326231) (lf 999887088139354132) (lf 3326231) (lf 3326231)))) (node (node (node (lf 122887) (lf 3375457) (lf 936852087324147772) (lf 122887)) (node (lf 15637749925) (lf 1144052852877934716) (lf 15637749925) (lf 15637749925)) (node (lf 5302214667) (lf 95663954591790) (lf 5302214667) (lf 5302214667)) (node (lf 1958059) (lf 1022431474555158548) (lf 1958059) (lf 1958059))) (node (node (lf 25840603750411) (lf 125353386082332) (lf 1153040263674527792) (lf 25840603750411)) (node (lf 131403519221927) (lf 1026932871938015260) (lf 131403519221927) (lf 131403519221927)) (node (lf 8781587041621250719886) (lf 9150548933142830039098) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523800679) (lf 1022424880169648188) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825410071) (lf 927837185984806919) (lf 3825410071) (lf 3825410071)) (node (lf 1405189058262794264) (lf 7527109338470707314718) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 12691900403601495359512) (lf 8412679180088710447180) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 140203773386943) (lf 8117504218126684389388) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 105014032031895) (lf 1026933973798649934) (lf 105014032031895) (lf 105014032031895)) (node (lf 11806208975238779568176) (lf 783720899605282860) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 57731139018789) (lf 126451354222688) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211559) (lf 855771900197453846) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1187975) (lf 3375473) (lf 936857584882286662) (lf 1187975)) (node (lf 11745452171) (lf 837764092583575580) (lf 11745452171) (lf 11745452171)) (node (lf 51132458639373) (lf 963865984212058158) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980484325) (lf 1022424877887946778) (lf 16980484325) (lf 16980484325))) (node (node (lf 1187857) (lf 86870478815262) (lf 1153042463503122492) (lf 1187857)) (node (lf 35737416622125) (lf 1035945568885194780) (lf 35737416622125) (lf 35737416622125)) (node (lf 101553901350691461298454544) (lf 1144016568390123578) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13872496543863466164312) (lf 140752723689542) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 32437673631771) (lf 102263507386426) (lf 32437673631771) (lf 32437673631771)) (node (lf 104466222637226) (lf 86868935311390) (lf 104466222637226) (lf 104466222637226)) (node (lf 1810525) (lf 9150621000632472748108) (lf 1810525) (lf 1810525)) (node (lf 3416479) (lf 936836692953399310) (lf 3416479) (lf 3416479))) (node (node (lf 10805821592) (lf 117656670568534) (lf 10805821592) (lf 10805821592)) (node (lf 15369543875) (lf 1135001672419377196) (lf 15369543875) (lf 15369543875)) (node (lf 108203214782563297027211302) (lf 9298276031209849946212) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227961) (lf 1153035863883120662) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 548875) (lf 3162439) (lf 1153049058291286042) (lf 548875)) (node (lf 56628003266595) (lf 125353251962980) (lf 56628003266595) (lf 56628003266595)) (node (lf 8486430125394151096454) (lf 94565516967980) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500754985) (lf 1022420478901846028) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9597722763) (lf 3441021) (lf 7010591500505180471332) (lf 9597722763)) (node (lf 130304007577765) (lf 95665028186140) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707800064226900869260) (lf 1135002771931398190) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911023) (lf 1022420480512458788) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812127763) (lf 1144001175831429150) (lf 8191291226307494019142) (lf 1812127763)) (node (lf 12685090981) (lf 136347495825436) (lf 12685090981) (lf 12685090981)) (node (lf 52232775721031) (lf 125351037239360) (lf 52232775721031) (lf 52232775721031)) (node (lf 2072701) (lf 720657313635139596) (lf 2072701) (lf 2072701))) (node (node (lf 51131384569869) (lf 125353251864640) (lf 51131384569869) (lf 51131384569869)) (node (lf 138551150198956) (lf 9150548917749667250206) (lf 138551150198956) (lf 138551150198956)) (node (lf 12913153249393488019486) (lf 1026933972255146062) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3326223) (lf 1153035863346249742) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597603) (lf 3244369) (lf 990888685782925360) (lf 1597603)) (node (lf 3288670245) (lf 136347495825415) (lf 3288670245) (lf 3288670245)) (node (lf 14027399367) (lf 7527109347266800336942) (lf 14027399367) (lf 14027399367)) (node (lf 892971) (lf 1022421578547707918) (lf 892971) (lf 892971))) (node (node (lf 81000834017453136196747268) (lf 95666437472284) (lf 1153024870511509552) (lf 81000834017453136196747268)) (node (lf 34637904994343) (lf 113254932676636) (lf 34637904994343) (lf 34637904994343)) (node (lf 131405666967751) (lf 8486421110491804434490) (lf 131405666967751) (lf 131405666967751)) (node (lf 974899) (lf 1022420481317765168) (lf 974899) (lf 974899))) (node (node (lf 84023517438318590189256710) (lf 94567060602924) (lf 1153043565162250332) (lf 84023517438318590189256710)) (node (lf 16577454247) (lf 783713200876404766) (lf 16577454247) (lf 16577454247)) (node (lf 135804116066455) (lf 138546787516480) (lf 135804116066455) (lf 135804116066455)) (node (lf 14093884496544902529118) (lf 8191147079233580695564) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10551960982613777367054) (lf 1035940073541779532) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140200551866543) (lf 9371981904228622581790) (lf 140200551866543) (lf 140200551866543)) (node (lf 12986944728738600517712) (lf 9150621006130030886998) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375389) (lf 7674692292762348781588) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1171591) (lf 3514795) (lf 140750106132540) (lf 1171591)) (node (lf 1400875) (lf 86865713807388) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 1135002771931004974) (lf 13758980235) (lf 13758980235)) (node (lf 1071986468854513834) (lf 124805308399638) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 81605370723237347941498886) (lf 9060614172) (lf 1153024871048380472) (lf 81605370723237347941498886)) (node (lf 105015105904783) (lf 1135019264605519900) (lf 105015105904783) (lf 105015105904783)) (node (lf 1712209) (lf 102262098362426) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 1022424880303865918) (lf 16712130791) (lf 16712130791))) (node (node (lf 5973155865) (lf 95666572099630) (lf 5973155865) (lf 5973155865)) (node (lf 2039993) (lf 8412553054010376405022) (lf 2039993) (lf 2039993)) (node (lf 136903762043033) (lf 9298122895628379537484) (lf 136903762043033) (lf 136903762043033)) (node (lf 1153061708313116862) (lf 1153042460281896972) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 122608365592731) (lf 1117005966346223694) (lf 122608365592731) (lf 122608365592731)) (node (lf 1441187618913452080) (lf 9371729710346070769708) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 130307766132933) (lf 136347495825504) (lf 130307766132933) (lf 130307766132933)) (node (lf 3375405) (lf 972865490509299734) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1187973) (lf 3482023) (lf 972891879459455056) (lf 1187973)) (node (lf 24741897609229) (lf 963864884028997660) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947084) (lf 9150548926545760272430) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980484269) (lf 124805711134758) (lf 16980484269) (lf 16980484269))) (node (node (lf 3288473613) (lf 927828393717252126) (lf 7969885257028256448574) (lf 3288473613)) (node (lf 62126769446957) (lf 1144031961552699420) (lf 62126769446957) (lf 62126769446957)) (node (lf 941365585509941392) (lf 963882476215304256) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 141303956299993) (lf 1044959922079203408) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 10671579283) (lf 963872583899070522) (lf 10671579283) (lf 10671579283)) (node (lf 104466155389082) (lf 7600977379558972555294) (lf 104466155389082) (lf 104466155389082)) (node (lf 68725718491165) (lf 1135019264605814860) (lf 68725718491165) (lf 68725718491165)) (node (lf 3178761) (lf 1044923084010487822) (lf 3178761) (lf 3178761))) (node (node (lf 1335331) (lf 1144031962157006934) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 8412634126500250615852) (lf 1630279) (lf 1630279)) (node (lf 135805324288167) (lf 1144040757645934694) (lf 135805324288167) (lf 135805324288167)) (node (lf 3391803) (lf 846764701211131930) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 140748495519780) (lf 1138821)) (node (lf 10847144907794660253702) (lf 1135032459349426276) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1646665) (lf 8486529189186280128556) (lf 1646665) (lf 1646665)) (node (lf 136904835916005) (lf 1022431474018287628) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10403045515) (lf 3359103) (lf 1153025969217847332) (lf 10403045515)) (node (lf 103915460010125) (lf 102258876825628) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 9372080992216517935150) (lf 1695823) (lf 1695823)) (node (lf 1144045712428351662) (lf 1022435873675477028) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 84672462880915) (lf 837764097751072812) (lf 1153043563685855302) (lf 84672462880915)) (node (lf 103366442385556) (lf 1144050653250650140) (lf 103366442385556) (lf 103366442385556)) (node (lf 103367511432038939215151174) (lf 138546787385408) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14020088513050675216444) (lf 846764700271607820) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 17044242358287) (lf 9060614208) (lf 17044242358287) (lf 17044242358287)) (node (lf 69823350956091) (lf 1035914782559698974) (lf 69823350956091) (lf 69823350956091)) (node (lf 17114587343) (lf 1117005965339525198) (lf 17114587343) (lf 17114587343)) (node (lf 3277077) (lf 1153043559927758862) (lf 3277077) (lf 3277077)))) (node (node (node (lf 172037) (lf 3473751) (lf 846777895753318456) (lf 172037)) (node (lf 7046832169) (lf 138547525812336) (lf 7046832169) (lf 7046832169)) (node (lf 14564270277) (lf 8412553062806469427246) (lf 14564270277) (lf 14564270277)) (node (lf 614443) (lf 1022431474152505358) (lf 614443) (lf 614443))) (node (node (lf 112711552868493) (lf 8926003228) (lf 7674728336952530599984) (lf 112711552868493)) (node (lf 91277957943850287122169894) (lf 126450682822684) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131405666967695) (lf 9371864826031473524794) (lf 131405666967695) (lf 131405666967695)) (node (lf 2015458) (lf 1022435874480783408) (lf 2015458) (lf 2015458))) (node (node (lf 118207768879251) (lf 837765197128482862) (lf 118207768879251) (lf 118207768879251)) (node (lf 135252682408102) (lf 783713203023888414) (lf 135252682408102) (lf 135252682408102)) (node (lf 1108004270018969750) (lf 1144052852273938496) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 115457101795695841518534718) (lf 7674692288364302270476) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 122606352326811) (lf 1135019265209892940) (lf 122606352326811) (lf 122606352326811)) (node (lf 17114325151) (lf 9298275992726942973982) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401323098192) (lf 9298276023513268551766) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3408159) (lf 1153040261795479572) (lf 3408159) (lf 3408159)))) (node (node (node (lf 139271) (lf 3359079) (lf 999903581619077182) (lf 139271)) (node (lf 3959808043) (lf 86867861291036) (lf 3959808043) (lf 3959808043)) (node (lf 1663171) (lf 918829987938271278) (lf 1663171) (lf 1663171)) (node (lf 7584194637) (lf 1022424877619511318) (lf 7584194637) (lf 7584194637))) (node (node (lf 113810124955787) (lf 139646903238684) (lf 1153043562746331192) (lf 113810124955787)) (node (lf 7010555477762724118670) (lf 1026933971449659420) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62128917192783) (lf 8486529196882861523002) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114783959) (lf 1022435875822960708) (lf 17114783959) (lf 17114783959))) (node (node (lf 14563877015) (lf 1035923580867362862) (lf 14563877015) (lf 14563877015)) (node (lf 34638710399003) (lf 9297996769550045495326) (lf 34638710399003) (lf 34638710399003)) (node (lf 14967087307) (lf 1117004865827766348) (lf 14967087307) (lf 14967087307)) (node (lf 141304291885304) (lf 720658413281001486) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 122608365592719) (lf 1144027564110495822) (lf 122608365592719) (lf 122608365592719)) (node (lf 13356277955) (lf 8486340038001930223660) (lf 13356277955) (lf 13356277955)) (node (lf 1062977070778040516) (lf 1144050653250650208) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3359023) (lf 140748227002390) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1253521) (lf 3375481) (lf 140751448309840) (lf 1253521)) (node (lf 33538124849165) (lf 94565516541980) (lf 33538124849165) (lf 33538124849165)) (node (lf 121509793849485) (lf 95665028595758) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584211047) (lf 124807321747518) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805715087) (lf 86870479077406) (lf 7969930293024530235454) (lf 10805715087)) (node (lf 91880723694654925561987088) (lf 136347495694364) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 114912656949392) (lf 1135019264605519936) (lf 114912656949392) (lf 114912656949392)) (node (lf 141303956185305) (lf 1022439175700070488) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12550627475) (lf 1035930177802911802) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311931) (lf 9150503881753393463326) (lf 68723839311931) (lf 68723839311931)) (node (lf 16980353229) (lf 9372081008709192351820) (lf 16980353229) (lf 16980353229)) (node (lf 3293449) (lf 8560081961807954444302) (lf 3293449) (lf 3293449))) (node (node (lf 1351717) (lf 126452897726560) (lf 1351717) (lf 1351717)) (node (lf 56630687948871) (lf 9371864818334892130348) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870068535266394278) (lf 1144050653250650224) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3350935) (lf 999887088542007322) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3457357) (lf 999890387479543846) (lf 1204359)) (node (lf 15503515811) (lf 126452763590758) (lf 15503515811) (lf 15503515811)) (node (lf 7047028807) (lf 9371972904725949218860) (lf 7047028807) (lf 7047028807)) (node (lf 1117020816129425608) (lf 1044959917515800588) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 13624369291) (lf 3473791) (lf 1153022670817132582) (lf 13624369291)) (node (lf 8707709976289488486564) (lf 102261024309276) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232104501263) (lf 1035930175722225722) (lf 52232104501263) (lf 52232104501263)) (node (lf 13577312605488510795824) (lf 140752723410980) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1243006692703223812) (lf 94566926254124) (lf 1153040265822011472) (lf 1243006692703223812)) (node (lf 12617810068) (lf 7895981169550786134046) (lf 12617810068) (lf 12617810068)) (node (lf 122610110881991) (lf 1117018059967332416) (lf 122610110881991) (lf 122610110881991)) (node (lf 141304224653501) (lf 990879888347725836) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 52228882915343) (lf 139646903238720) (lf 52228882915343) (lf 52228882915343)) (node (lf 34638576082975) (lf 1144001175227203614) (lf 34638576082975) (lf 34638576082975)) (node (lf 122609976598687) (lf 117655261151318) (lf 122609976598687) (lf 122609976598687)) (node (lf 3211543) (lf 828750302298963988) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1220741) (lf 3277145) (lf 999900283084193848) (lf 1220741)) (node (lf 12416524455) (lf 1135043454599921784) (lf 12416524455) (lf 12416524455)) (node (lf 15638143177) (lf 9297996778346138517550) (lf 15638143177) (lf 15638143177)) (node (lf 1941707) (lf 140752723230734) (lf 1941707) (lf 1941707))) (node (node (lf 918828891648401540) (lf 117656804573212) (lf 7969930285327948841008) (lf 918828891648401540)) (node (lf 105015240155307) (lf 139646432968732) (lf 105015240155307) (lf 105015240155307)) (node (lf 122609439662223) (lf 9298086856935755857978) (lf 122609439662223) (lf 122609439662223)) (node (lf 2023543) (lf 140752723509296) (lf 2023543) (lf 2023543))) (node (node (lf 14429708439) (lf 918829990421299246) (lf 14429708439) (lf 14429708439)) (node (lf 1515577) (lf 9150368773764572102686) (lf 1515577) (lf 1515577)) (node (lf 66526963769431) (lf 9150512914241415659596) (lf 66526963769431) (lf 66526963769431)) (node (lf 141304358887615) (lf 8117423153333391573004) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 105014166282383) (lf 963883578881130574) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738356260913) (lf 783720897457799212) (lf 35738356260913) (lf 35738356260913)) (node (lf 1892579) (lf 125351842578528) (lf 1892579) (lf 1892579)) (node (lf 3227941) (lf 738678309885607958) (lf 3227941) (lf 3227941)))) (node (node (node (lf 335897) (lf 3359083) (lf 972885282389688388) (lf 335897)) (node (lf 12550774955) (lf 1116979577059786780) (lf 12550774955) (lf 12550774955)) (node (lf 42336231399437) (lf 9298077843139431333934) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693613) (lf 1022438071759241238) (lf 7315693613) (lf 7315693613))) (node (node (lf 7600770206283894702214) (lf 783713205506916382) (lf 1153029269363392572) (lf 7600770206283894702214)) (node (lf 8781505959783715618958) (lf 1135020364117164060) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192777) (lf 9298194943326812946490) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023639) (lf 1022431477910601798) (lf 2023639) (lf 2023639))) (node (node (lf 12416458905) (lf 1135002772535476270) (lf 12416458905) (lf 12416458905)) (node (lf 94905178115550791936065562) (lf 963857187447767070) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14899970250) (lf 9150611993433217990732) (lf 14899970250) (lf 14899970250)) (node (lf 17249042680) (lf 7010456380421731205134) (lf 17249042680) (lf 17249042680))) (node (node (lf 8191210140627843072142) (lf 117656804655190) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 11953832472922519257092) (lf 94564442964012) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1892455) (lf 9371981942711529554020) (lf 1892455) (lf 1892455)) (node (lf 3522863) (lf 1153025968278323222) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1646745) (lf 3473785) (lf 999920074293493852) (lf 1646745)) (node (lf 90673421238059478307602444) (lf 837765192095219740) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306960662733) (lf 8486529190285791756334) (lf 130306960662733) (lf 130306960662733)) (node (lf 8523735143) (lf 124809066578008) (lf 8523735143) (lf 8523735143))) (node (node (lf 11879456909) (lf 1035914784774340638) (lf 8191345265104976052286) (lf 11879456909)) (node (lf 797232803100295312) (lf 125351842578460) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14564237461) (lf 1135020364117164096) (lf 14564237461) (lf 14564237461)) (node (lf 1153058410315186392) (lf 1044959922884509788) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 33537051025429) (lf 1116994971095728186) (lf 33537051025429) (lf 33537051025429)) (node (lf 35738221912093) (lf 8412643126002923978782) (lf 35738221912093) (lf 35738221912093)) (node (lf 53332690001951) (lf 963883577471844430) (lf 53332690001951) (lf 53332690001951)) (node (lf 3244301) (lf 8117423154432903200782) (lf 3244301) (lf 3244301))) (node (node (lf 10773348921001831055364) (lf 138547391594592) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 98531217821735768226848774) (lf 9150512896649229615148) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1908841) (lf 1022398488668962828) (lf 1908841) (lf 1908841)) (node (lf 3522881) (lf 7010609509406131847194) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p40462 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46961488308a34740c43a09034a34316fc8cfc6d50d6d467614b9146a33719c414f519786c205ea8cac0fd03c5462621e86f90c4d451e01e80b88f7b221c3de480f82be07aa3f7c885101d1ede3f7888d0f6d44fe1cf80c90359376e33387249b5b10f40414d658e160e8c8ad91790e6d287e583913f175237bc50f8d649b271a542664a1f87220ea41d98d2519b6321c1ba8ddb1b5a165436f813f0a7214d421885950dbe04fc29c8a23143e451c0b291910b02364c2029185230f05bc0b98030a30b170c8c65147a2a6159422b840e9bb71a1c38586c90e62225c3b687f9111245146ed8c211bda450e3378573071a1ca28a0c8990fd935966b28d24a1ff460c2d744f39132211a276c4ed00f613ca86dc4d1088611ba6edc56d06fa1c648a386510cb619846ed8c209acb2c1c89f8ba91bde436c3fc876d0fda225c8c290ff1aca461c8a08cdaa1ff1c2c0b2817519b60dd41cb918906b618cc3578730a1b72c1c89f8ba91bde465466d8375072e436c2c0857d1b2636b422991430ace43fc6f6875b232e3b446f5916b8da21ada89ec405006143fe86d8def0b02364c22985792269436e6f7913f17522c1c8ca8cdb1aca05941ba839707960b8c3859169232237b4643913d21b645ac3f787671136461439a90570cea06cc16e50dba08a06dc86d4d659bde0e5c5838375227e2ea48cd90ff0af246142cc88971b261db4423919d089a35948ccc56b231713442d950ffa31646648c390db0e4243fa8ced19d0b6613446b285750ac546762b38562a3372c1c89f8ba91bde1c2c6f6875b0ada46648c2889711361db43b388890fde1c5c3559176a333461c88151978e161b0435c871711121db43f68897231218cc398513d960e37bc89f8ba9232a336c1ba839704b644f43ad838f21b944f612d8c2104ce193432586470c822c1c50f913d0e4615d46b280bd014e3d0a8cac17506de0994643839b228a308412f836ea28b0b9c8a2514187521c2c1b782652282321a8c9c2070541464638583a10d0e095c39a917906b9175e2de85d6a31f1e8443a8788a31b1b7c35b518b8ace15828c2c5790e1616542cc8dad1b261b248c251898e160d641ae86af02ca1ccc2bc91878b02454c6c951858d0a1cba8bec44d0ac5456e38583a302ce0de412a835ca2af228c1e587ff8ed61ffa89fcdef227e455c6f68195160e4614394915b22f946166f7913f22ae15cc6f65183a292211a8becb070e5219b46b281e70ad6412a8adc66f18420dfc6925157a2ae336c1d1915b22f945de38c862f06b145c62c8916388a6157a8afc59122a5455e2c2870b22ee457c8ab88890eda225c39a868722e1455e3859163228e30848ab87170e321af432886611bb7376c6b29181840e45962de83eb0bb9457e385836704ca097c6438c210d0e1cd444b876d1112458c8a3513f9bde457c89f8deb1bde1c2c8b28cdb23021db43fc8889230637b48b183710e32198c1c38c20a30706541c58b071a4a079c610914505ce321c1d386d31cee1ada8c0c8971bde459466d85850e161ccc39a86c90d0a1a1c6d68d93190e0e9c22985910abe440c8bfc7210eb545961b891651bda45f68bd8b06a2d31c2c8b4876d111245843f7876711361ccc39a86a50c561c528b0c35b0d5645828bdc5850e16059c2b691690eda222438b86a50d561ccc1ad9179913645ce44687eea2d31c2c3f6889706b61abc39951658e1645a43f687ef0eda1d9c42387b71136161438587330e6a1afc36486851b5a364c58381670356049c22985910a6a157c29d85670b6144fe6f7916519b645cc89f917787220e94643915d84ca0d9a89fd16519b645cc8ae8ded1bde1b042c2870b0e66225c3b687af22ee1904336866f06da3594610913f1a4945de8b9915d22da37b28bac66f0e4945ce8ae83891bd945c61d38c86a2cb45746f68def0d82161438583a30e66226c3b387ef22ca45a68b4916b86e20d7412a838d184145966f785850d821c2c1d1873311361d9c3f7915d1bda45948b5816506ba0954610916f8cde45b62b98728a2d71b848b4875d200545a60b38b06a2cf13442d75165a2ba37b42b987290cde30841bc8b06a2bb45748b1c56d160d45861ae862f0e2945766f786c10b0a1c2c8ae88890eda225c399915f873a34928aec6b91bde1c2c8ab8716a2b70df458351598872189a8abcb07070634928aac785110a20b28a9c4530ac945464468860a29f1ae43308714a29b0b9c343839b078e1cc48a5c7f92293226444b51478cc61c641c28b06a28b0dfc1e551418d0e1cd41cd8d24a27b287c692913d19b60994327866d0cde1c7438f8d651842158c0bc817503ce2c1c05e837f014e3c5a89fc165160e15ac1bf80a7032544f63858d25072e44fc3b387ef227a45046b2513f9a4a0e5c385889b227e450c39987350d921a146d68d930b22157a8a1c5790abd44fe50f8d250e421c742ba864f160e359412d826706ea308405e80a71e2e3cd41d981e6a27b116c50f87ef227a1c8438e864f160e093c12d826706ea0d7461080bd02ce029c5d483b31e6944f63f7913f0cde30841b98255227945063368575227f1ca43278371049e44f61ae913b82ca158a0f4c5bf0d1e08842fe41e783ce01dc0f4513987b2105289bc6d90ea144d62b9855ea26715ec22183f70941188603b807d0611187e30f80810c41) (ReplayFast.packedGroup 6 0x10c8e1463990c218e2991c3a50b164c2a990c5130dcd1d863b08014984f037404c809b0c9d046e032811b0f261dc25e6cc27179a313c1748be6979b0bac1778bcc984f34bc64782e7184d4c7e20885c10d6d4c7635b811726314c6e32586b6a633192c32480a124054afe95f8336a62f19fc2f2531581f612ac98853138d6a1bfa988c09b01bd4c3e027805305b54c3602a8532a6171a0c3638736a147110c26884a29f073e0c15890a2a6134c242c0857d1b054c266c585871b454c1e368854d0e054b16014845525894c160b081eca6071124264527984ae0e84981488ba4f2222a981c6870fdb1c243f653018d7a196c38ac7090e291f4e43787d2a5ff07ac74352fd9c82381497dc17d1cc94be61fb8ee2a5ef00fc020831ea297452c1e447178e121c5a97acfa902fa3c8a979c2830c9d474e7d48f2302fa3fea3f6c71523a61fb2413c86f104d4bc63fd83caa5df3c5c0be8feea5db22543ff83c6a42b1c2490a8714a5bb0b9c96e52eb8da61ada974c03f00824b9a3ebc8990fad4b9e1a7831ca5cb171c78352e3844e3aa2964c065259202c2970c06f00e60bfa96fc03f00861424285853b0ace16ba96ec251056d225e44b889924ed4b6e2a6853090ab21bc42a4785808e22143c280cca5b319fc2f1477390ea1dcc03252d7965e0e845a252b380ca4acc0fd52d58d7a196c2dc831d063607dc1b885cb0e2a4b4e429887d111d0b0e1618222a5a3147c29381dea59f20e43cec8850f394af60af92bca59b126c965c513138120ee41d8793910e1e4a964c77d0ee14b1e085812ea58b10442664c97992e0e841cb8c4e992f325c1c98d36a5870144029833c907b21d441e52c1910a1e123bec8870ef94afe0ea833aa57b040c04152bb80a2014c19d52b9820a020a95bc9f113e6020a95ac06503fa4ace3de8770a56315243bac0650eea20fa957c15f03d94ab641e8875105d1efe43a87be943b286c50e8082a55703ec04152a9a2960f1a953c16301054a962a68534a54709541bd835ca543051c0a78518a53f0cf419b811502aa050294ec56d0b654a6e08281eb00fe13d294cc38320954a5e33183810e314836349920ca52b1b54345874aa52715cc3915291820607aa41ac87d10694a3e88385c7213120a64278828a51b041c04147f590021fd242dc86f10b54a2e17382b88fdb225c3f687318e161cc43578358a513450444452878d3a0b8c16c52858c764a0e1db9136a503041c27b927f81020c2293ec1b703cd49ee901864ea4f322344245233a466222a93bc8470b65208e44c8822a3cf16ec8f35275873a4922939c6c70cfe1cba938c0f901bd49be3248562a4db0fdc2f1526b83ce4202934c1e7209d499e2ac836ca1b715ac33280a721b549961d6826523a9498e296833ca4c30e0492fc2e70795497621c8082a4b7097c1b65259889a15c42b15257a4a60db23d4c8850f5149563ba8064a4a719342b147e790ea1f9a928c17524452186430888d10491fae42187eaa49f0ebc3a7524d8cf21cba431c8630c71492e36b8748a4931c243648732a48f19342b25245889a157a3b3c7671115490e269869ea4830994327523f81b6132291ec3eb091548ee3378728a473079c79047358e161cd291bc26b02f20db291ac07b00fe0792919c767109216ca918c40b03d148be3428734a45b079c842522b87963e06445888d0ff513ce2798822909b03247c047698ed2213290ed21d24530ea4913c64d23a948961d4836ea4470ea41b4520f8cc6483c397522187621d42182c6df0a710c0618280790601487e1d59136a43b05d42b2521b87561d42900c1752401486636f813f0679114622a84510061485e3858713242b1f7c909c70b0d8e19fc39845e78b76179a908c5bf0d1a102c36d85fca41f1f7c38c520d875e1d2a905c3b50e95217e2df85c304451db63b6885f0c713d060538f40a41318e4444889910bd112e227844b0061481e1c5866f053d481642c889ca40717042e18030a40316542b251ff8d92161c397481f90de207a8fec65909a6110c053846ea3f71a748fcc88b111a21a2847c2390466423a8fbd14910cd46e633891b8a3eb19e48f9c70b0e6147c6177869ea3df16f433385d8a3db099416e51eb8dbe04fc19c47dfa3a6225a3b5c76b0fbd4786385825123c1216643e8858a3d3094417482b6a2a3454431c51e787ee179a8f2c4cf0d3d478e07f8306a3c30e6c173873723a20ada8efc3a906cd0ab631786370d3e0ab425151dd8dbe16548edc13f0a711cbe385872ea3b314dc29d85b4a3af095c17582b6a3ab05d41b751d3913222223edc86f0fb547463ed886f113d473e1e083448eeb21943ba51cd87ae103a2f5c0530bd60b1c11151cb820607b205cc03d052202e28e4c6df028107a636e81e88a43148435b5033a392409411c9032a39308d411b9040a0eb10ac213907482b700fc0ad8082a38f07cc10451c580aa0f64224840ca38716f42e083eca38308f411d829ea0b7416c20d841920b9416e833842120b546fe73d841b1cf912e625c83d9081946f68dd91bd0826104425683d7091546f6216842f091546ee25c9138a373097c32751b782c610fc8d951b5846e08cc80851b380a608fc04151b182f60d948d7c55d0c9d46b612d8671089a193a295c52b0d6d46ae21784ad09e946a602a84330105469e843869920ed)) (q (ReplayFast.packedGroup 6 0x94415c541b869e0c6aa0cc8a111261cd4399862b0d4a1c4aa0bccbd09a232c2a0ac69128271b641d5874aa823191c1b7540f86ee4582a06c3a319414ffe36993fea8170d3c98353f18d824fc2a04c68d0db6102c2fa5407887e18a2a02c3a528071a1c39a5401867e0ce2905c6d90d26482a9ffc34f0e054ff61a78318a7f7096c15153f984b60b729fbc25b0c9d4fd632d866318314fce34983af0ea11f9e82c83611ff51f863f087e706914fc638987df0e654fbe98d836ca7431a349d053ed8cc235529f5c08f00614fa63318712a7cf1b3c2fe53e5840e17629f1c26b06d54f862ff85f6a7bf081c2ee42b981921a2415c53dd8ee61e229edc0c90d12428a9ecc6b926714f5e32682a2a7ab03f424753d380f201f40f253d18bfe176293dc17902ee0d9493d53cf80f60fb29e6c73b0d6d4f2e03d81eaa7930f9428153c78ed222029e2c07709ed4f0e26785b285330a6432753c18f261dba9dfc2070cd617729dec3890e514eee1b993b984aa0d729dbc6950c9d4ed639993b3a30616c29d8c4370aa922361d1888ca75f1c5c44585b0a75b0e7439953ab8cb61af438953a9813203929d3c25f06cd4e960499146a7471ecc0c953a18816130a9cfc61726694e7689a863f25254e6e36a868b0e914e6633183810e294e5e3ef872ea72b0e8c12a835d272745e439953918a7e16c29c7c849108e1d9c8a487130c561cba9c6c1e720b14e2e2ff938987de17d29c3c53b0dcd4e163ef8714a7071a3c2fa538181f60b729bfc3d708194df62b89351266a0fac21f855502ba142a98bc5692672134498b8892a6f71c54944835aa6f31a2c36a8431087e17d29bbc68b0daa17f42fa82410c514dd608a91c8a6e70f7c4068064a6e3199c391536fa37a1b9c9b6c83110ed4dae1f485710a054da683e906d0a263f5a9b3c33f06314d9633385d6a6c7025c06e53618ece21e29afc4d122494d761268622a6b71aec30186e8a6b31dc43e28210a6af025c0725355a10e41f43729042a6a7081c18c52bda57a44c29a8c571269f0fac281534d8ec61e1a9a5c13126931e743b2454f8da2153c381523d8cd248f29a3c66d0e454d1604b80dea68704540bd53418d9a1d2299ec44d26794cfe2299134a67b15c42af533b8d26492a99cc569266f198438953358cd20fac2eb488789a2221a999c0fb01c54cc63368724a65f1a44925532d8cda15dc391532b820a0792991c51f0aa94c5e3b485aea617092c31152d981ee020a96ac53f0dcd4b261258626a58f1b34962c6910e914a5e07c80e28187030c94b44c58c8a131295ed0d70dca44aa951c3d708214a7e30186e6a53304a409592978ec21d928d8c1cf236149b601a92c8a41f1c2496a42ad8d120ab28f4c709241d45de3849176984f013c61351e1803a4b128e7d2c3253d45863849160a29b1c2c8a651bd8d9649b28d2c56d253145ee34391e0a26708d48e7489980aa46f2446c37d22f5221e3409132910b1c2c991487d8b764c5a43dc70b261521d602492c690df16ec96c42c380a60b0a436c2492579219638692a290c71c2494b485d8cfa47a242bc091232d214607f91a486bb1c341ae45c98b7217222f1c5bb0bc507f601c81fc83ff00e40ff41fb807207ea1efc03b07bd0f8601d83e0815b00d405640af806a02ba054c035015102ae01a80aa816300d40584131809204c2097c049025d04d6024813482670124099412d809204b208fc037023d032e02380ca819f011c06740cd808e0332069c04701a5034602380d08427012c109421580960852108c04b0421048601b812087c700ec1f142178096085a08ec03702390fee02683fa87fb01341fe43f9809a0fe21ffc04d07fd1cce38587328bcb16ec2f247d1911a1f423d8c88d0f612076446881c909f223442848319132215a3dac8990f69202643288088f9721943e547c190ca1f023c0c8650f011e2e432878a902b2194418481390ca2052403c875100d1f2643a87c88f4321d43d0479590ea1e52400c87510251f5640087d49043213c41047b9909e1ee23d9c84f0f65214e4378862908b21bc436484390fa21ea420c87d10a51fde3fb8844901b1fdc40648338fee210240cc7f7106520163fb88188fc7210c42e47cd90861f8a3e2c8430f991f0e42187c28ec7221c3b14779910e20123b0c8850ec11dde44287c480cb1de403247718eee01923b7c77100c91d963b78064802b1d9400a47638ec60052994c1f70b9948be385922e86b31c341ac435b8e1a0d6a1afc70d06bd1c4e38487128e371c2438d47198e121c628a7c709229d1cde38587368b9716e42e545cd8b721732988c04f262149c60279270a64f165c8b1524f8d26493a8e4c051239117ae11e85ea817303fc05c51cd80aa4732903c25f240d47fe34291fea37701548dd44b980aa12e28e3c23b238d46261269188a64b02448ce422380a6088a208c0550821105602a8414881f0154207440d80aa1032209c055082544e602a91388413010410453158aea45f205ec03d017902ee01e80ba83eb170c0fa43db8b820f6a070c04f01c1039602780e48bfb16fc2fe414180a20502071c04f01c5037602780dc81bf013c06f40bf807a02fa2ecc5bd0bb1176e2de85da8bf716fc2fd45f98b7e17e22fbc5bf0bed17d62df85f487db010c1f645dd8b7a17728e1c04f2629217e029885e90c3) (q (ReplayFast.packedGroup 6 0xbac90586d9258a1d341db94c10b0653042bd8b34a9931b641db874c89c3153c270920b29911386270849705e64e6c20994cb09ea041c07d90bd093e3de2a65c4e109ae153c83b44e18a9e138422d84dd2416532483b94c52069532603d8081060e40d2a62c10709ed1d3e03b855489c3153c179874f09c152f624084f6a58f040427a474fa06a03fc3a790770b5641f49058307010201f41258249299615523a7ce87241603fc1808307296e0a14040869108e613da270c54f05e64e6c3a780e709c240d4791907701d23dc4a648307296e020403e824b047a092496384b10aaa421c811904320da52f483e474f8a9e0bcca62874f1e463dc4a668195033e06947fd8fd7022a482c0a0942f80fa50baa66c0872999533e09680110421533606687870efa02b413694c3a4160c023a7c54f1e4603e4a648307047a090c1258225060209b42a79087202e408ca61877f015a021404480e101ba3fec34881cb0e9d530e3df87c903e2530aa65c6cd0e01532634982c90e9d53162a79034a98331842bf8b328a9f1b642a754bd8a1e1b942f08daea9731b643a654998866104a9fbc161128a4d6603d81eca6771a4c1dc874ea56b18ec3228490a26316ac86250a78db24b125e1c67127ed251e406879a928b05842aa49438c0236ba304c07f03d90bce17986d70a9f52e43a642f3a14e4cec99794bd05e6153a26fc69922610bd601c86090c024ad2179c2f505e60bac83b9085298e469c26b84df0b56093412082471286251c83e90432046405c0f894c126b1153ea5e90a705d64cec997939b178641dc84291a709ae16ac4a2894920fa10fca4c80830a9e189a5e1d4bd214e0bbc175924b0c8a191c31d933b265e4e6c03d82e320ee469c26b84dd0c462f0c62980b7091e174c15054bda14e0bbc17a82eb0dae4cbc276845b210a52f427a80fb02023dc47918087015a1dec96080cb0b06521aa5ec42f087614c294dc08100f213d2853c6d70e9a4cec99790a7296e4a6c863843b09ea041481a50a7a67652f485384e12991429e99d86d70e9a52f4a65830104da531426e907702060c1c03e8225048608f40f59099214e06540da81bf03e207ec8048f8f0f761e160458784a997135ca64d4bf20ed531699d94bd0dae1d34a6294bf298f421483b85a921015316a5f908520ee52fc180826d0a1a137c2d5907d298a0c1c07f80f91e463dc401a8047010e02b43bf877b10024b040669487034a3f5c293906d06460cb41ff904320460834a608772a98b0894124824b048608f48219087202e408c01c81f1009653043b787650f7a1ddca61c1fd0c020852a60c14b09fa3ea2a5fc103060e01f40f654bd8dae1d34a5c9034a97703f498254b9876e079a8fdc65523f54a6e29d9035253604140dd84f5085e14caa5bc10709ea020418351db8dbe476aa5ac6dd0d1e08842fb54b3908a1ff2239c4730906193aa58c231007201240a39254a95f093421f86fd0c5152b60a6810b0a2604c2a55c55529531b3c35b54a789620382a52c4fd0abd528e34686dd0bed5286085811ca93f0474a228874a93b174c314549b823a002c05454998dfa189aa4bc0790c45525619586b6a92704340be811ca923024405d548f842a1ddc3dd548d810e0334055948b8efa1e1aa44cd1519ea15a46995487810e033aa30d4610f1152160878169025e1e843d55483811e03d406f4731a292450439854818ff61fe48b991490e6151fe35a833a8d631c3435688530fe2227c39846ad8d5a1ac4a3ed1f328f745e41ac547988a616642b2513d8a6a14c409d913ca3f747ec3895477848a0822a3ac6d3066d51ce081880ea4bb010c92e4013a4aa01943d188050262004c1fc547190861ba2a37d2d30b9151b63578358a8d70df41c18c9ea8d3043c096546781d640aaa32c08b0199518e0768f60a8c31e84096545f8452085aa2ec6dd0bf9516e7428e6f0bc239eaa2cc6c72426481443752a3885a4a8aa2bc843113951560f881faa8230a3410447b7873e095c89f87b706b949d62ac941124ea5154390875d0da64fbaa2ad27528221d6aa29c385289f198c38c52758ae649d2a1bc25f06d550663ef8718a4eb50442b3819503ce506493a8dd11a5e50dc3b48e870b62513c6d9853f25d637d2a27c5670b6616446cc84d10ae235ba93ac19503ce15642b38e87289e0dc4a29942d24ea226c3b387190e2e198c35c86b70da60e1c6125275a80a31b493a8c4aa8a73a1c8c6544f8ab206540f38ffb209e0db491b825f04ca0c0481a8571017a3c8c0c1827514ed50660ca81e72822159c6988df91ba6506474387690b66514c6da92eb289d514e2c88d9b09a215c46b854518fbe1c5aa27cdd3272237da96cd2d905b9513607e80bea89703dc07154498d1a087c2fe5447823a51163c9879ea8871a34327544181ea02faa1fc6870e6d50f60cb8f64a8231564a0887390e824c6e98d836ea87713446a554118ab25042a1cc23324a950de45094191bf20e740ca81e70eb61cd482c8687074e323aa0cc8930ace0654a0c8b130706079c3ad8863209e0e1c614542b875e50aaa1ac6b90e2d50461d59411282550ce1d58368a8631e043cb542f80ee0c1aa16c3a7285709941b75425a4aa5092a14c2e72069509e3608732a84b20fc2a3542384420cf2a0cc39d283150863308718a83f04540a0541d8732) (ReplayFast.packedGroup 6 0x547c52555238b7e4632a90c89d10861b9aa8fc17528f154761118336aa0354042e5551b8c02546633b950ea6db1b9c9b685e2aa2f1ba4a8ac84310d55446177827aaa1f1964177869c95172a2c54450f387ee43caa86c679072e1ac29b3c3f723fe161c44f882709412a2e5458a9326ce2a5435e950ca347165c2764a8ba6ce2a54a87863b0cda19bc3338a8314ca2a2c54786bb09ba2a4436687530e961d242bc8a8106020bbc86284ed0b46079c8d1550fa6ce2a54a878a910ea64a4aa87d367152a1aeca86ca8b0b7a53f636c86b6904320844385367a6ce2a4ca86951115162a3c26e950f0cf2197444f889b108a45cc34f857329fa19bca858a64aa234d9c54986672a1a543c44f9511108a299410385d90bfe2a3ca89c6790cae137434d5511913e2114a86866515022a3c177867909ba1a7aa54c25506b14d9ea54889b0ece4d9aa54c6bd151616f435c8a912a2249cca548a8caa2315f48b58a86aa1b543444d950f8d4a2a0454786790e5e47cc2bc85850b020e5c5258a8514fe05d48a9550d950645cc3b39367152619b42bb94fcaa170bbc54054fd8e5253f41c4838d14fe095453255098bfe0b8c34e54fd8d561ca41b88389150229fc1cb8358a6cf1c445474c758cf21b0430894f523e5317622b83ec92a71c444a993010706311a624c3dd09252cc644f889d10aa210c2e586e903ee4d9a4a9c95316620e0c1be8c2c9663254c38886550e3215bc5984b3998d2227a598cb3118ea09b4a848c5696631c3c1c7830118ea311c598950917812cc6387872b05de1d6c85749538e22195433c895306e21c6438a85670ade1a941c38b3118922f2462e82ef18b22ce2598c38706e219e462e94d918862f0459882ef18b153661f586690bba0c5428553df862a141262ec17524b2315a62cc39d22ae47ca4a9c7110caa53642b3856f2a161c5435c89530b7a31649758c5c98b30fac33493df089a48dc249848b0202451a4a9c95312a23164641925902ee53f2a85c56f07060e146248c432a1319a41f593df178d536632a87190e260e0c1c286a5177e195433c825f06ce0e448f9889f108a53642ff869d05c63124a7cc2070cd60a7aa6cd4d9040e3122a6cd4d918911c4632a871129f215b438c871307061ae4626484f909e21a2a38d471113953e632a86792a121b0435c87132672159c541844d0abe15e4397889f113a211442194f90bfe184499a8a8aaa131c4454855078c221722a80c84f10f153e634d85ad0dcd4e7e0b0932a8fab45248f9461d8faa21ca30dc6690916124c2eb81010c3a186c04153298ada0df438c51638c021722634c8450d391c46388870f0e5631963ad93fe8e231c441c8854d0a76195433c8c65265253e4a8086a90d4a1af49cf87190ace458c397889d106a14eca7d86d3024e146463495058b7a1adaa7dc6d3069e0ce29cfc6bd273e0df4a7d539f872230dc9cf83eb266a19a42ee86fd0c3a080c1119474aa0319543888c650e2615b4a7d54ffa2921cbaa7dca7f072e2a02a7ccc2f072e310a994c6550ad24ce438c86a529fe19e4a7c4c658e22195499494fb0ad2319438c54fb98ca1c642b68a82a9f353ec8c1872ea653153429d86550cf24ca42b687130d4a15c48b193b30e5d53de0ba9258a6531c446329328a9df47dc3974c6587220dc41b3864b25d51c462a6853b0cf253e48b1873511421da4a7d8c650ada2a0c632856d0e224ca698094ee8e23319438883710ada19e42a694f922c61cd444f885529ee1954a7792f72652048c45894fda46e480c97553298a160c7c1ee932898cb14ec2a694f922c619e439a88a10ed253ec32a87190e2616bc35e84cf09ae5414a7e84ff18ca19a4226848a98cb31942248a8b09160e143388bc8a9fb0dc428583eb18ca54042248381070653f45e4550598b216f497554fb89ba15a42d754f98a9a14ec32a86790ace13ec27e87190e260dc435286bd23e6227c45088450ed253e41c2857129f6137434d85af0bfe15f46348bc52a07081c2ed550186361bf499a8c48a9f30dc427e85670a7653e426e94fb29df2a2c2de94ef266953ee62c85bd0d6e1bd418d54f98b5e15f454354f78a9a14ec32a867929ee1c6438986a50d7a47cc450876929f213eca7d84dd0b5e53fe2be8c3306fa2a1aa7dc57129f64efc62c54f98cf247cc45087690a76458c2d784dd29f20df41c28c2f186e2ef48c0c6712301458e2bc857d0b02458c63054fd8ce2122c1f58a8aa9ef195433c856d0ad253e4a7b54fb97820dec61754f994fe0ddc54054f78e2a1a9435591f3113645cc53f835b02ca496454153e58cd64f92a7ad1f70d3553ce50f8dc6a9e313b427b80fb099953be37986b6a9bb06140cb948c826f04dc29a406180c2018c1a394dd023d53b615a8210a9d7023c07a91470176520c06e94e988921a545e154e7900a1e3aa72c1512393472435b54e38d1e0b62a6bd4d70ec953860ab852702814f9e085811e892b188c9f38628891b125431f848ca9bf04741a294dd8fd61e62405c7c310150b4e1698bc2a9b7178410954d98cd61762a6bc79d0eee04b4108819529ab0aa406e54d3806a03c43b254d1887a13da3e6c8050f4d132e1e983de898b1314265454f8d161d4217cc7710f9a0be2179c54f05e64212a66d20b060d532e1ef880d0f05530631384e180fa1552179c2f309c2)))) (q (q (ReplayFast.packedGroup 6 0x4c42b0dc7210eb1586625f840cac2f05849e58944ac2b16942298562ac2712fc9a256118a9a1422a4fc1450216066c0c0949e8007204c92a800307f1038604c82c101c1583e21684bf26fd36b60838dacac1b0b14111802701c1582e01d842324a9582604580caac0f0a7c15280ff017547068e082c3067158165718af315aa0fdca2c5603812e480aabcd57915e1516657d8af115e655e4a2c556dab9655b2b00ca9f15e62bec5718ab315aa0e5c1fb9458abff013c03382e1060d57f634c8e7cabf70f7428455f988c603c405855f782960472afac1452be7042c09655f18d6a0cf49618139263157be35a81bf03720cf268dc6071a35574e3008d66aba3574476d84211ddd4b8eae992e31d3957b607a808f01b957ae32582a32ade0c6aaf4c08901514d6603f9358abcf15dc1f655e58d6a0cda4a1c5bd0b7e36c44a18da8abc7040caf0c15903d9577e0e082e0abbb054ca3f55db8fd20d1aaecc1592baf03f40f655d5890202eaae9c233045a3a22ae8c429084a3b52959c1f12565526e3c9949aab9f2b243018ac6ab9b5604a5e843b0a11572e00e806701753aa604780e09d433a8475e82291d513a8611b822d1d41566e218959aab9339fc74185ab1cf9571e3d1812eab8b562c7834c758ca631d2ac5c5bd0b7e562aae1c1532b8306ec0f155bf8c92157aadec1b503620ce2ad3c12f259e1512693c6011a4d562eac595a72b77181c3088afcab7303a492a55b7ab6a36f43088dc6ab6b180c3038dbe9d873b0c76084631c1956ce2e38e78ab631c8474355af809a012472c55ad8b7a16fc30f55ab8d6a16fc2e085370a6a12b420755a99e0e3bec3728ec4ab4f16f42df95a5960e180c57f55a38d6a16fc2e18223076a0ce2ad0c7410eb9567e12382a0ab3b178434c8b068fc71f8c3b8559b8b7e170428f8410ab3311e4acbc43507d9565632485790ac9564e089850aa5771ad495d55918c92563e2b1956f807e55baac6c6b50b7e170c19c833b0766088aac5c5bd0b7e56265808b0f0c022c22ac3c43b0e9e13d2ac2c043007e142aac1c065101a0f8aac0c435020211f427b557f913645cc1ad557d8c9244eaabdc1b9067155e6579860115e952f608094bcaaef058c0418249048a0a82abac223067555ce2c38b7c9def05cc77b55718b1a35e297cc6b50c8619242df8051009e01544fb8539099a277c97c89c49def05bc9014e619dc63bdc2898e60aadf044cab6c091240555ae2de85bf00fe01f4311556980f207b2ab3c66f25254be62c392f8aacb10f4ab1c10709e9558634885a3226d556e33c86c123e53d6e024955b1eb51dd63ba8544aabf18ec32082dcaab7012c7b98e3f2ab52026404883eaabb114c264452f8a5e1adaaadc3330d6d556607f9146aaaf1b7419c555584d20d9aa83c5dd048e175a629c4dd09ae314a856c6bb2a0d424679c909104e642b2aa9c0ff020e123a378c6f10d6d4f5608293d4aaa303f4248554f9eda3f4c0d19056aa9b03dc9b141e180a2013c0f05247a48e0db2aa5c1752a83491c1b7553982064c12a98c54d0dfd1c463888a8eaa17196c3018b30a71314242438506a6df1e2c3d6522187121c9290dc6d3067146f69c2872e915f16ec8de4881a73247e4a87487fa6c21b9a38ec5930ea11c463889541150e1afc365921a8e231c4454a95410e3a21fc44088af0caa195c5498a91150522be3888a95151221fcaa0871d11022a1c2bc859b0b2e2a1433d84d724421a7c34d85ff115e1c4454a86cd15122a1426b867b15162a0c276844326de2a4c99c8891104e221c250938915194dbe3888a950ea6079c8d352218d9a219c41188af1506221c90dd53115192a463a9932c915f1b3445788b124b2292e0bb81792a7922065448711152a165c54284d70af22a1c5458a910a7e4dbc54685bf110213b422691b914ca16d432c84d70cf6212c422950b0d3d22065448a87152214fc3888a950b2e2a1426b859b11021d0452581e720dd292e3888a951512135c9bc89450aaa058c540942f205641441e0903a91032a245438a910a7e447c9bc894520ed21fe3888a952a821c742cd859715122a1426b868b0e7a2a1c5428a8d07ee079c8369077085e104a38eca892a822a1c3888a950e3a2a44366887f150a135c2bd88810c8a15940ba953891032a2454284d70e22488454a487f8d9a486a38eca892a822a1c3888a95151622bc45886e10a7e552c542869108a6157c2b2856702ea292c2bf871d151a19dc30386e710fe220442d87690bc616bc1f784cf09851c7636a939b0a9e49ec38e875eaa972a24aa08a870a7e1c4454a8a8b092e135c2bd936f151a1b543459221a44254e29b7c67b0b76181c9b755498d2244daaa0c711152a164c36b95412a8f1594aa2c6490d6d550e44888450d35486e348921aaa831c4454a86d702f222c4457953f82ee54f690186b6aa7354e4276953b83ce41caa9cca8b089a157c2b385751526195491987128e231c445445537a4064632a9ac66b054554ce22184a0aa6316fc35b552f899e54b62ff869aa44f489c90055258c221b9a388c7110d8e2a343649523150d1c4654086792a4a1cbc44d87670e222a4c4508769113e21141c4952d1506137432b869f05de299433787290ace16caa96c6792a4a1cbc44d87670e222a4ca95c3892a5319b4a93c5770e5154962c08585150a) (q (ReplayFast.packedGroup 6 0x5d162ff869cae870bac59c574182ea491ab9fc11102815cf630896d2ae77098c10d81f4ae734c04444914122921af432d937b06ba1abc31991f2ae571b0459c83c32e555cde32d86bd0b955b4e33e96d2ae6b1164018573388ae157ab98c44d23715cbe10081f4ae5b194c3088855108a42b4230869aae571844a38d4712ab55ca61268628967319e4329955b0c222ce2b93d4130c8e5c3a943c68f296a08842ff9286ae4b07a4a5a972388661032b5cc6870b1a0324b5c8736aa2f1a1c17591570e694e16a8b869ca5334e148f9460b80924a6217ac60b05e900060248000a27b167c89e56eb84965baa3e1c2310f8552aeacd94aaaca71064b295621845a5882affc06b2bfd57ae31e95eaa9bf052ca6f531f80aa4c7a404c41d10115bde21596f6adaf1954b6b56d38caa5b4a3a7c1970e9d58b61b9962cad2308b4b48569b81da5a6ab59c6c12d655a76076969cac93022cb2454e58386079aa6ec0e929b9530608894e4a6cf1a149b346ad887e5302318c6310d595c160a49704900f10ac40357218296048295cc05125715c7e0a5962489071204241569f81da5a7a317c0ef0c5d592e076964aac831094b2056278292589ab1ec0ed2c795ade22b96b6ae3b06dc0f2556d807a55b2b06c0f92c195236074948cae37056499544cb883a132ab8cc14927cd536e11694daae2f08c40fd52758af249d29adc6c326b54f6e2c193daae1703fcb8556c987125b22b8ac1612cb15276123949c859b114c1665455844e5152856c6532159584e0e69612ae270d3ca3a48af8d0222baa24c6dd2891521e0749486a823090ca08546781da519aa31c0f328c54fd632a93f490fb1b1c43e4875828a21d2437c6c710dd0b0e11e82c290a309244284a7f8e2229fab1cc08f2c71038607c80e09eb7011c7ad4ea981ea3aa2ab0c3b72ac1153e36a854ea6ff10b49bf51cd885a47328e3c041238d5c4634a80db05c15c3e1d58366ae1b1b643a5526383d2088493152a784924a9ab85c243051a0c22b84c24b0c5120260a483d30a260f8440485469017109c079876487c7040405f41fd884a171c05d914708b609b41f1880b03f95c1e21784ad08255c16289810f02615a9634a9362802707149a240038db617ea000c01300060004b525703810201ec1835701809205243b956ff8bae08220fec22d0b8e07c40fe56fd81f612d40e69344adf71a5426356f9821a05340c0811cadef08e4b7ac14f0ee5201e0a786e50a91002601d88070ee600241ef56f381fe5ad2b78c0f926c55bbe8aa84e2addb191c32684ccadd753148b28628add304140f656e782021204a4856e58f2e047a9bbd3770c3d5b8e31d8647053d5b863688538adbf04149824dad849636b204ec09f013a193ab6ec10509ed5a560809694adb715940bb8030a573054c95c56d9888611aab6bc2ef27325b568fc869eada70bac34e56d1885e103ab67c15903c51d3eb23810f28c10b7e03d874e85af0b7c32382d6ad9b16ec33b876cad97199c39456c986ce190439456c791461cd2241c483012249bc04956b1ad62122ab62c6df0a6d5b0e44888550b995ae6b5c81acad83194c8b156bfa49a460c2da56bd81ee4d12b5dc5930abd5ae63dc88a0ad6f00a4016817b0ac55ad60489146ad671ae48de5309a61237627c8cf91223a126c88956b18ce2451c24656af8ac606dc2af56ad8b2a157ab55c59b0e991ea60b487a90f21511e0859446acc310841e984992cc152860a294a0ad4f021cb5356a98c3e45963349164ad230ad4b48556980fa55a2b53c0e9015559ce1e996728b1f16a42c756a58f4604c2b51c1f104215a862188082ad3f022cb25569d88ca5372adad5b529e55a6e0ce964aad3306f40f25697897e0704a41569588fa02eab49c19503c9575608095d4ad23178410b568f8dde1adaa65c49d019952ae21881610a3e52aa153c463299659e214ec29d0c820a9aa55d4ab08215a362868130ad1704c43e683fcad135184b04568782c258dab42c1b329d559de0be9676ad0710cc2085681887e1552b3fc487017559f607e80ba86570cac18d567b88fa13bab3cc0f108c602aab3bc089015559d636b859d2c6159ce20d83f8ace30584b37c0f703d557ce3f587a4a88f0514a2395f2acdb03a4231849d291959ae0d8941eacd3021c07480ccaccf0cc435b566588621032b31c08f01ea02eab30c51507f1597e19286b6acbb091c8d4518fa31e591ab2dc90f121a020ab2cc43b0aa9595e00b801d0105593e0e4964ea9371df4a4d5655887604142775653809a0f4c9b95651849a1892049c093012a193ab27c5232c75593615a80caac97126c0665649832e0ac40655647832e519208dc0370235591601b814d084e046ab21c1b929d559061e985e107f558fe0e59362ac7b021c23180acac77055ca0f563981ea451ab1bc03d01fa020a255c4ab096e193ab1ac43b09ed58ce20c83d307f20f7c3bc8810ac631a443a8562f8d721c52b16c39704aa1cc2997c59d265d58ae1c6923a859b16642af42c185820b3432756298392507ab13c513025d5896086811c8c5f09cc056427f80fa01fc2f8862684f309e4317827ea93b10e4a4e562382ae148c0a047c383e21f143f587c303f608441738344ac43012c20f85e10ee2587e3e28214a87300e40a48049085650e241dc14d023a20ec2a2561d8976) (ReplayFast.packedGroup 6 0x6356103829cb1a7049404158d187ba142ac67c6bb0cba172ac62c6953189633634a93f8b19715ac2d958c98a6a1b6c8e653c1a782047ac63c607115d631606d82dab18715cc2b058c182ca15828b3c58122cd62fe2058538b17b160426b85aeb1771a142c38736b173096c16d53a3a7461fcac5bc281051e193ac5ac1831e4554d612f9534b167181c43758b184a20ba4bc858af84be0bfa93dc55d24f562b61ee96d89f2b4d5c7ca85591f2d62ae2cb9152b15318fc2b1484f8c22213ac53c6112e99102620485fcb14718ecc5158a58caa1c4ac51d2b5092610d427a58a18492056ac4fc6790d0a361ac4ec051009e07629c5c4430d364e2c250480b8fbe47fa10ec26304391d863b0880ab13710f4277588184ae6202c4cc44d0aea5ab2bc7c4432f1d625e360924cb12b45e4aad58938b7e187c7835891a38e0ceac47c0912cf962361d291f2b1171a140b383a30b1a55fc39b547d87421a1c12b947ca7270e8c8ad858b2725622604e817ab10f059c1d1957f23e5621691f864d05b9620e38e86452d75620634484430ed961fe32382a2b0fb115c2b2587b8ab250b2b9ad7332e6a157ac3cc6850b1a1cbabdcc5bb2f71179e33f85e6a803049ca004dbd8c2236f2c3bc44d2d75583611e960cb0eb03dc06f58739ab2362c2698dd0b0e31b7c09f85950a6961be2c9979eb0db0e5c8b4586b82ce5eeac34d6bb0c8a492ac33d0e521d61b94867586581f658fac31c0bd2ea202542b1586182ea615ac2fc2ef2c5a1f3cbc8585d8dae1adac2dc6d72a8a5aeac2cd62d0f9d615e2ca8560b0a71994c29474d8ebe1d32c2ac5930ac954fe91b94330db254fac29c68508861ac2c28c59b2f3d613e33e9778b09b1a4c38ec6d70e395cfe0a8973eb0970e6cc1b5847817a5d441359224b07760ecc23541d85ce5072c24c75d0e4d611e609838314e1611606d82d686170c3418587610f7607eac21cbc73083303c1738c76b07f0e0c1ba8cd2b07b03f4957583b87020dfc57c58398cb247c2c1bc68723e555ce11d8222aae355c42c59572aae355c45c458358cf2195494c583387061c5a31ac383153d18c631a8630b0630e6c61a582f8cf25acaa28c68707360e0ca2891f2815b021c07480acb05b0e5c1c98c7cb05708f417f52418d264902c14c7ff2f25609e0bc81772405609634991aca58b165c96258238db20edcb5547b782ce1edac10cf810791492e2c9924ab03f0edcb86581da1d23df40d28fdcb037166c24458198b364a0ac0bc3630c9d60561ca835c978f0bbc1758bc68b47168cb1857fb87125feac09c1891e2560461db91eab01f0e2c9d3580d837a079ac05c37506e629c2c04c16103d517d634585f4b00f0bacbba57f78dae1a4cbfb5805908a212ac01c7ff2fad600633385dcafff0bacbff57f78b425fdabffc67d0d3d5ff602180410bb95fee1d7915caff31a4cbfbc3b90ea15fd61db813f0b42077abf9c06700612d0e1c98b42af57113424841718cc64e6417382512f5622420b6c6b5075248940b892c302da480abf8c25105ce5e42bf7c16703255fb61d99286ae8f17fcbf5421d843a5d1abf5c6d3069e1c12bf4c17d1e3d5f9e34a84c8afcb05d491257e38bfe0f742eb57e18d9e17d2befc5ff29695f7602980550bf95f6e32682a0afb308443e5c7cb0f455f5e17583caaf0b19dcbc2448982ea1222bead2a309855f4e0f98222afa319dc30386c30bc95f3e1d59786af9b181c36186e8af970e0c55157c98c0e5b4abacc3ab2eb15f1e12f970eaf8b134cb6c57c388a648fabe0c45908ae00c4bdfc20106315ef61d99422af770e4c12b835caf731a043b6579d84ae0e4cbce57b78cf65e9abdac69508a6193abd9c39124315ec636e822106755ebeb1c82db06420b72bd6c1b503c5187630e869eaf571f4c13e57a98ca6184434d57a789a61a6a427d0ad109e1a6a9f0d66303b142ae1c990aa856f1f6c42282b70d3a082c9f057a58bfe4f92b97c25d2e5d5e8e17783caaf43010401e829caf3f1a4c1da9136af3b059cbce979288bb117434f579d8ff65e6e8b9835caf330dd41b98a7a805b00a4016817aaf2f5e5c5ab839316815e5e1ca8399187d5e561c39772af270e641e55791814e199413e578f8cca214abc6c24905fd3d8e7b18fc5034a41327cccf6b1fa2069483f4f559f323e9c0d28f54af173c8478481a51e215e2612f838706d95e1e1c393a6a48719ec92157858c0e1a72bc1c37f16510dae132836aaf031a4490f577f9bea378c3018dec9be318446f8448987560dbc323921e88eb11d4244864eaefb522ca43577b812602eab03d60701220a92bbcc6530c2242b4427869caeef03fc05f57758cfa1a72bb9c3a722b95d9e1d6915caebf5d9cbaf8c28881301542048030aee308fc111576f8d26487abb6c6450ac95dae08096b4a2270fdc88948319062219aa71c22129c55da61258308aecf0bbc1738c90a8471b74a1157658c0e377a04fc09f01221242bb1c051009e077abb0c10706115d7e1758bcea4e30b6493882e0aebb00a406f5507aa0e189c2eb575b8dba1a5abacc3670c8e44dababc65904f945662ec91590bb95d5607c8308a4930e742c59248a47f1a5491f575384ca0eb41b75751812202f2ba7c76d10cd5d3642a88450b9609c434e574b84425c9419e8337005a5d260aa8140ae8f1a3c16c95090bed))) (q (ReplayFast.packedGroup 6 0x336c32a8aa30ada11ac5a8858309ae327c2d98caf109621244228767320a4eac2ff993e993f3334268884719be1984551929d326a21225ebc09702f5211eca38573199a336cca48847195e2f5c2678c9f30b61d4c6618cdd26fa1b1429f8cd70b6a4f1ca924c9f993e2f5c2678847195e4cf4ca48cdb328e15cc2358ccd19c21694ca685070a761534b5f86c119b9653699e85a5253654a4336844d24b215cc089831102f6024424983e907d613fc311875d0da21c1264fcbd7099e211c6579529267a336cca38573199a45c4ca585971986227c4508ce1108a1da433c85b50a7614fc283935119ba0c4466b86d30e0a194ca964bd788d665244238caf03ce4964336933d19b615cc5a88aa3013e05ec0898507329a45c42cb8cc319c21b2464f914318b22f5aca6c46b199a32ec26b8e7d0d6e148439c85a4908f336cca3857308d63334551845b0ad613742d988472292652c27681e720e1652e666845322e2157c661859732663382ca4ccdb0ae611ac6668aa3265a32bc2b584dd2102448c91a96dcb28f33342358b510af2160c89a84531975650e33c94f52499452e1ce914b284d64f60818308b27747e4bff4c598cf20bbc1bf8c58b26f0e742c6922eaa2f198499fc56f0e3111ae2358ccca607114cc87446b88d632ec9818a9188a6166489a446b952211ac2b58aa292ef0bbc921446b92ee330c548933f0b3633848ff88a10ed2545c44f881f088613442bd85af0a76140c1ee846b0cae336aa8bc57326054cfe9818573152213444bb8cc30af6125c22d8aa30ad613b48904a9192ee330c657933f2292336cc998ce12a2e2a4498159338afa6466364924caa2f4c0c657932d0eba4f0e2cd933ca67f327c9818caf10ce25dc661933f0a7e4f0c66e546b8736545a9e1c5770a764cb43a98ce12786336a9efc6d30e094f0e33c962b17ae5d1ca87533fa60632bca94932d0aee21dc4bb8cc3267e33843a98cdb19ba1b14a928cd7266a1ab49ef533f99b632bc4bb8cc30d9215f49818577059a32ec26b96bea607337cc998caf0cc22a8c66f933f199a4c0c6708977198615f4a3587191112224cc8c8769278564ce66f933f260611342b896af0eb64202c8ccccd260633844bb8cc30d9215f48a491ff0e5e32ec34397c3187162b626b86550b5e222c389530399be4c0cbfbc59b2f970edc36c874ca607336c64f933f199a19542cd82f32fee0ee439f8c39315a32ecbe58891108a5ffc26e8caf2606072ca3c57cb8caa5f2ac56c65509ae5ffc434881d0ece62b299fd33f199962b626b8655327664dcc568caeafef195436687512c621a4c65d8c3909ae5ffc99e8869195e20743b38569327a5b629cbc76727554666a35871892f31b043974977999a5fdc67089770b0264cc9cb8cdd0d821cbc450876912f2337cc4c8caf23322a8a9cbc97712f2337c24b854d0da216542b98531239a140a99fc56d154525e64bc8caf0b2a4cf24bcc9792fee33824bcc977326616044bc8cdd0d824e5c9ec49798da225dc2ca858109a2110c33099330a9a2a8c298993507de64624bbccbb0b3e25dc4bc95610dbe04fc67098851872327c6669943195e14d42a68cdd0d82612c44d876727b24cfc66f59439976167c99e5885827e1b7c2cf80db0766077cc429943043214d40b08083086210ec262594387664862c42c0db0d2a04140819884b2831d9c38c57f7876e336cca18ccd328232bc66f85a10dae58c465d865709ae5fdc61c8aa3326a21a4ca2d7ff193d64d62b4881d0ece5b6486d93ab07ba64d2ca1c5a10dae1d443229134b283168499e593fa66a335a981c4cf09ae4c0c65d593d87ba64dabe5d7cb0e3164ee9d5993707d6335ac9cc44d30a964de43193ab326b2f5c9df8cd6b267336c33c867d19c25fdc61c59318d9a1d42c97c39d15554ace11392b2a99f1e843e494ceb25b021c065592b85225bcac94c4370086013c07c92a6b24f0e2c91d5925829a04349e0592381fe0c22c10d8212601648626785b4b23f4cf42de937d0a424d42c8ec88f0e294ede13293b6a5a75cdc96993aaa7bf45941f593deb237042c08d58938b7a624abf8c37f2fe15e661bb9798ae870e6cba1569b81165a6ab24c0eb2c9162ee36498ba8bcf1b1c2f3416d8c9605b2be1c5992f85535e02594d6aa171af4a854b318d762cc2c8cc8250941645e03c8628b22b41fc7d3818b1e4113be21d84eeb227133c24859118cce5ff2426c5831099643e06d8d92b21b377c9f28c22b2172114c825909af4a3792c83c6532a2b1844a929515320b19ec26b869ab20719dc34d59018c222c1231cc4430c7117d634585f70bea082c1f782bb094a20a43ee58ff9a46184469858fda2e60d6612b8358a487195c92157a98cf6135cbd458fb86ea0ddc58c58bf8db662fac7cd13531ef18fc39458f5a5a61c4ac79c3d707d963c63ca94a0abbf070caef58ef89ae1a7ac76c4dd0cae1a7ac75c6790d3563a62df868f2359639e2be9390b1cb16048c5553389a254cac71c6610cb62b1abf1d33507d617fc9c3850298eb556c44e884318ea16b4a9255a78292569aa84c69b2fc611b2a7cd3e52a1253e2c69c5030a0e0fa4c6958e187da142ac6fc16524b16376386868704ae214ac65c4dd3195636e856952507ba636629d8502aa4b1aeca924d3d89ae137469e58d78ae61c9ac53c6bb314d) (q (ReplayFast.packedGroup 6 0x1ff46eb86791aae2bdc8b78cd106ea2e6c608825530bd2e6e3fe875d06be559c6ea47fd86be375457b8dcf1b82362463c8d151736355ccc197f10fa61ff4beb4b9b9b82362463c8dcf1a2a0bac8b78cd115ee5e749e18b9a9b832bdc8b78cd106ea34526c4cd8922821fe46e7835f1baa34541e582ef3305368621784109b130d7c6ea8af722de3344c288b9b02ce662c1ae48658d92162c39b468185c60b5a1afcaf722de33441be835b2d763044331835f18f21a045cd816732e60e7c3fa8865112a370438c85670ade616ca3d468186b6166c38797ca86bf0d6c349981906b6482c8b78cd115ee5aec60882550cc62e6c1af885b02ce3624340435f86fa1fc4448835f0d561c526c4d6bb1822198c8b78cd104aa0d6c57b837d07221d046c4835c8d030d6c3498681226d36263fa8895267a663c38c468186b661346d0916f19a22bdc5cd81672d76304412a870d0e72165c6c497231b9216ec34088af2f1e17fc6ab93351b822194ba5d9911a295c8e1ad984d2e955b3636591e6ad770d6c38796bb18f21d7c90556bb95ee45bc668837d2d76664c6ab856f0e3222241ad870d04ae5c8c5cd95613032362434584431b925b346e7599386b61c3ccc9869318f25c8cbfb8b9ab3270d6ccd1999318f1668e68a999106b6609435a994f03ce0ed473b5993b3265c8eb5d8af722de33441be816728921fd444a9722ad7719846ab85710cc2355c226865b1b820d6cb5d937cb3431b5caa29854b32345bc6688395072e0e4c5cd99911bad667e93785610ac6114ca7e85a4b33b5cfcc48599b88aa035c26652098b72196c9049300a893095ca24599982025342ccbc5bf0b7a1892ccac39529c70dccbd1547ba6fa355a1adcdcf1bae45bc66886550cf20d6c608825506f634541cb87ed8fda538c355947aa9c747cc35287ec99bb643c66e971086b7375c33c865522de3344ccb8891111221148a49141332a4f9468a85ff06ee0e5cc03869d23e6484c3988c7905c61abc6e4824f29c60d6c57b83b302ce2e6accac6551bae665c44491491122211433c916f19a2370435e8af706fa49e463c825b1a2a0e5c9099949332a3722ccbcaf722de33441be9722b32b4a1c1d98b9ab32760645cd5991b0a231e2cc5d16f19a20954cc1d14318215fee32a8714ae474c0438c8dc10ade46046ab45f7872e51b21ecc5fd0bee0f64b91576d848e0822930c26906dd45be8b797fb285945be930999118f2660c6eb916f18223454bb687d4b307606ccc15261b3065fec91147d58d0e49847c087f90d4a1f52cc1d16f18223454bfd942d18f20b9cbb681e7060240a41d5875d20695fee8b78c1102ea2bdcbfd83611a2a079c1bf83a7331631e2bfdd7fb1bae2bdc0ba976d22de304468a81e706fe4114cc1999187123752cc7c56f1aad5feebfd916f1822373c63c82e902ea5db40f3830120515fee0ba976d2ff6079c3af9058b31b00bc20a598b85ce0c048135989a45e1cd439992731b121a1c3648dc918f248c46d0576db31231e468a976d1bae0e749328b9aaedb662463c86d92ff65db28f3c68123cd4f4638f93d10d39662668a839917360e6cc0d8dd6b30f1a9c38d598588ae0f6acc1c70f0e561d6482c582985d660a444a598187564162934d14923e945be934838722dd653642294f8a4d3375468a875f329a49a2cbfc091006165f6343839b0e6d63ee395875c99d763ec555838319d565ee020803f06394a0e94199798c8653f2bacc3892eb152cea5983cab2ef4a241ac45a18b421d7c9cd519b84be0e1c8cd4d258c22180c692548f83e2523ca2a486586f6219494493008c7316e432e863921454db636283f70d024db27c0d3991f02498296ac6c525a95e9e33d97a6b2eb10cc20758818e1a6202cb9c25102ce0de4a24435f82ce0d7acb8c37d157d65be85d85c7211965ae2b6996b253965b62bd8ae0b05703e4162982aad7b06ccb5e596b91164eaacb4c68d081662fc0e284ccb2cf52d423559658c0621bacb1c377072e4a629b6c60326d9658633c86c11122223c44488451086452434e86e90782556ac46c68731195e6ebcd889aaf4f1844bd3595f82ea45f2caec0f301e209f2cadc0a71e9d101620284c2b2b31b04c4b94572a49500e1cd9402b2af1614a0259558d922baaca9c7df0e6965461bb8aa6a4d30e1cbc4817524d151261cf835ca743102cc5f93a1289204f4228546d8e6a1ccc319946cb29f166cbfc594d87062bdaca5c89f280965261be816725321abc9bd59478c022eaab9cc3972e7165161ce8d2cb27f16645d8593b86fa2c3ac9ac6790e695db63af920ca78f180445753b5b2764cda9d7c6013205490ec0c859b2ed946661bb97bb251258ba8c5c1752f11379e1bb93ae99c3013402585e699bf161466b4cdd87de082c2f34345a4aa1fa41a24cdb86ea5e723f1c6070c02379a30ac7e30c29335e1ce93b4999b625c26e90fe998713b483b4cbb8d22130a657c0972685327e33c858b0d921cba61cc4c316a310c42084aa38b06462a423c2eb248511ae2358b51199a2a8c4238cdf0ada336c32a8c9f195e137465d8891112621143b485b30af21614670979f328a30e265dcccd108e337c66d8655154615b48cc4c9f993e32ec666884719be336c551856d0ae24cf4ca58579113622843b38769275616c466b853b26a1327e666884719be) (ReplayFast.packedGroup 6 0x28c40148ce302f205dc90183ad1ada147428d84450052338c223817503ce1d7c840451d888e13545168a310052338c0bc817724060eb46b6835f0ada37d428dd32d09b31ce435b44d5875a2bda222c02919c6111c0ba81e7176211141d68d6d0aea49d43af9084888f111c1d6c4d509b2116c0148ce30a3a02f422c83ad176249d4ba88562875b136428e845b0052338ca2697771a5a146c61283b1075a1d74a148c8c8a3b0d7c0148ce3161e136461280a70ad6135428d851d0762070c3ae8f228a3b00a46718bb103ce49d478f44d58a3a146c26a84d9184a00a46718d2d0bea0ebc646830105ce079c81845f58eba48b228ec51b09aa1364612802919c60ec41d68d2d0eba323418082e72195135601484d519c5146e26c8c2508b600a4671851b2a9655042229751161e029c91c451b8a361364612802919c60d7c2bc8b0f0a3a2ec4c0d817528f2489c6fb8d971b621a1486d86c929fe206a28ec02919c649d428e8597328a37da28ec4d9184a2c3c053835f0ad6116c6cb84ed09a23d1ca2690708a372c3c0148ce309b2116c28d9751017a09ac1b7451b89b23094053835f0ad600a4671851b08b63cfc93a8559176251e46cb84ed09a23cf228dc4d9184a116c0148ce32a821114ba88f41161d136628e84d90052338c12f835f301e5f946fa875f1762079c2b4851b2109147626c802919c60d7c1d583a90eba2ec40f38b0f210a15ac28dd275210113662bc802919c61114aa084d586be0eac1d48df70b0a2ec2222c02919c60d7c5188a2d02ea05e40bb8bb1240616142bf8df730ba36c215dc379014e4e8c9dc4029888a0aec0148df706be28c451685810b0a365c26c8bb0888b00a46fb8d8906be13546b682bb005237dc608889b22e611145d885950a36365c27684d10eba449228dc2bb146228b426cd15f1dee4632222cb0f088a00a46fb915b2286309226acb0f088a0aec0148df7089a62642ba855f176215e41d18c11113645cc8ad8dc0888b00a46fb835f1bea11140148df706be37d43aa82bb0b2a4cf45878d6d0ada0df463c8889229213546cb84ed0b024d7a26ac2bb0b2a00a46fb8a31145a114c8af99691bd6484c1d09885191911165d8888d161d0aee2228df5057615cc014889f1136207c8b984d5184a2c3c26c8d6d09f31d7499644d9805237dc1af915b21b62ec41668d9689ab19bc3ae8722888b0aec44d876732760d7c63c93010ad237849be8d6c85770aec0148df706be36c42be8c1123fe0e8cc9f8d96857700a46fb835f1b6215f499e8d6d057637d42b48b0f06fa36249e142bb80521d749ce4029888a0aec014875f088a0594c6142bb8b360aea252d8550c8a1c72222c445191a13542cd8bb1073e165c6cb80c9094a4d5c01487411c5e53f226ac4d5094a111401484d90e7e4a0c6cb8c8d06be2ec49ab839f1099136626a8d97094a1114646835f30322ec49ab8583019238eca7e44d58052114c89a875e894b129427c84d9092e135427644d986be136480391531b2e160c9218bb089f3454c6cb44d986be454c6cb84d11ada13562268564894b111464680290b36165c3a08bb11b2e0e7c0648f5f01c603dc7f84469a4b213b2223d2591ad911161ec979f0b2636c401487411b2e0d7cc288bb10b06111c8a18d2d184a0e549dd83730fe21fcc8a0885b0f721fe40d583c9024e0cfc19a820b04421112223c75f00511116b668dea87b3165cbcf4029805245ba15dcdd517610ae62688569224500a6c118bb1055200a49978d9701921112014c0290fe61ee4c118bb106be36c42bf86d9258a365c6ea913e8053608c5d8839f04ae0aa4386835f057237ac2df86d50d164e6c962924b0af2365c34480c9088e35b4276844309a218e485185f51bc2209441586190ed60aec10585fd07b24dfc206802901ca38d47c2915108d2194433086651e16193c6fa8c250512376a15cd82317620aa41af86d9258a365c0648445057220dc41393db088e35b2222cbb106be1b649628d970b06164c9258f950c8a35b4276985509a24d5c7c642b9b0462ec436c92c51b2e095c1cf87d9041a083ca3d87dd057203241af86830b761c345178a2b1b621b2c1fb8445104a111c6b6844322a2194433092931be9111ec118bb1073e095c92c932d02ca37d4c9d835c888b160c25284a709aa136422384450c16147428d84f90a821d82a3dcbb10db24b146cb80c906be160c34182a914561ee441493db1ada3e546d883f7094a129c26a84d9088e111430581ae9f2b2ec41af86d9258a365c2c18f948fb32ec436c92c51b2e03241af85830d060aa415d87d90fba216441496cd27b636c46b68f95b0d264e42b38f94a7730de49dc5263844250b4a119263066e0554b1453e38d1e0884a1181c505c14f0e6fb8c110fbe31e28b7d20b191944de1bd82550742375e34387ec9b930e8c0b38dc89bab059c5874dcf870a4c026e4c37d22d13706b158c249b130e5c6964d57866e071c19d4c798e3231e438b4d1581ba4d8c9f14cd18d22133263cc6bd1bc2198c3308c25230235b2608c7350e66484c91786870d9237ac6cb8c8d246236c257bd33d1ad9187632b867d05d21874bc8435fae960d7a3fec2df017d0d7e1af8dd522de33443fe8dd715ee15d4a948371267a49642bc81653312226c8b9835d04aa58ac6084b9b8d4a47ca57bcdcf1a2a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ad416482c5066d44fe030831b1e7a192c2de863d2402056489f91c70476217c151915123294806030831b1d3b3a7474351c19cea39cc1e18e7080c301848b7c5bd0b860a2c88bc243041101860308f3d222e3a1c89f915b90be079c8a8c6430c960eccac681b905b944fe35a83370676054c0dd86430c960eecb3782daa22f01e403e823b25fe1ad495f8d572a8d01863ae83151e7a010435a85bd0b861b84382875b22861c8410491c70486153403050dbac9e158a030c6b5066e0cec2858079260a01ac61480611aae04e40e893192b02428e74295fd1ce1018635a8079260a0cec19b822500fa0eecb1d81411bd60424b1c8e811c8239cc7388e6f1cca38140a5806100960604077811a9f2f0cb416e4f3d808216f42e1816d1e7a0e1c1c4820900f201f40f18f5f8eb63a1a79ec04102da192c2de863d0b860c6c79e8e872d9e01e407e81031e7f0a8c1044f3d86363a7635a863d0eba1c1427e87290eb530a635a8c2919ce3a7479e8f3f1ebe3e5c382875c9f2f18f43ad8389063613f43944f5f9e7a3a746148ce7147616f42df85c32eda091c7af97890c465dccb8195ea9e7f1ad42de85bf1e7e187c1238e2e9e7b3a7451c8c2919ce05b42de86b50b7e0c6418e83890eb63cfc30f8e3506764c1cb9f4e9d9852339c2de8de50b7e37bc31e834f0052180c7cb875d244137d68e0947e98533a746fa8c291e7e1d74851875b0d6a1c1479f86490b7a450c3908e850abe49bc79e964f238e51fa851ce9d185237d479f86490eb61c84841d6af03cd3cfe2de8de50b7e37bc35a8f3e98533a7435a85bd0b7e187cab58c29087e1bdc3118e871c6a01e47cac1e3066e06ec19d4c299d3a37d47af831d0b7e16f430f956b147628e435a86430b821c0c7ca91430e4230a46e981230a06480c21c862326160fb403c81ed1cda3a0473f8e710b5a09cc73e84831c093e562df85bd0c3e1ad474e8f938eb61c0a7afc5bd0bfe37942e183152eda450c9078df89beb3a746988f5f0b7a37942df8def063207dc7c98f950bfe37d48a18df90cb61af4b9b884132393e5674e83190d6a3a742df8def0b7a37946988f5f1f261c147ca90832a7239d2841c64b0b7a18f42e182a31cea082403c93049f2b52ec73a4f938b7a16fc7c94e9d9d3a0d3c7ca5007886e141a7cac2490b7a37942df8def0c3e00a43018f9722860c240818e849d3b16f46f285bf1bde3e541a7861f0052180c75e8d310c86192c1a7830f1d3a3e5c8a18c292ebe09ccbd78e1e9f2f1d5cc494f959a623d7c2de8de50b7e37bc1a78f938052180c30f8eca9ebf0dcc1bb8c29228637e27a3c703087e4c2a7a0c1152c053cfe38080290c063c1a79ec5bd1bca39b42e38e7909fe0c72785c6430c964b6442f4e358d6a16f42df861f048238be3818df7887e188a6fac5bd0b865db49fe4deb8c86192c10c82da9bc310ec27a4dd58b7a46326e0c43d332d36c658b8b050c062c326cbc607175d36267fd81851e45338e6718fa89adb10ec9554d2d8d725142671c18b1e453346331962e997b0bac85a4ca18f660642646d0c5213209cc7a44c79805e087c20745d98cd6185c2ec4c6985ce0bbc4ac4c25a0aa1c848224c1186ee1c625d8c7d9203d2c3e33086b90c0e550c99b402782f6009cb9a4af7a2423e4c24d911494633e3c24f9110945f449488b849b1f2d28b62298cd094571b5c3a6497988864d9a426cf49201205f47da48378b261552415c6c3253d206e34289788fe7196c93986013216227a36ac68b0daa5f723eed069093641c23ecd0830bc241aa3eac6b90caa19e436087d50fb20ef41df93848fb31f5435c86550cf21b04aad9471113e0f0c63447d58caa1ae4cb0962e8ed75ccc8c385608ec30baca5997fe8e3b0104b2e463984a24a2a2f3c39b0fa9146e91492008803146c20085e70c721c723a6c05100aa14e239fc9cd139600c231cc74d120618e45cc85811702457c0bc89010e7d1d3631c85850b1a361c8af89fb02f227e439fc1772a6d1c76200851b0bce18e438e8b8d0b0a367a38ec57d0b162e6231ccbb50c7236d451c8a3b1ba6160c6cd915f02ee05e4a9b46398afe374a30cc6d12a8d179e28d85790bce552a305c5792a95179e1d4851b880215e4673851b19ca333c2be85850b0233145a98cbd08a645c48af856732d22a94235860b0c322244444885b2292484c8ee83ef0bce082cbd946198e32198499e8cb08c17339428ec3831941146e2008ce7199e16142c08b53152232f2200c51b076e146c2bc851d16a6333c2bf8583198a32f48af8691265e114c36b84012aba025c9a1871c88031864200860b267a13da305d15f0c321004348860b265e114c36b80790c721c7629a91350a9a1d7a31cc453022a538419191350ebe4f342de86230e091866229869122be130c266979f30c9182ec5f840b065a517228ec3ab0a37146c28e45fda67a13b22fac5ab20a1147628e871d0c86617228ec51d0bea17f42c48d9e8bfb14745cc85f58b0615ec5c6451d8bea14745c0857f1afd17d62bc95491b0d14762bc95488a3715e4c0d8ccf0db258c43a88cbd0c8a15ec2af8cc50ae61d342a6987089ab0e94b5c444788ca1274a46444580aa5a82014cb0f1a5a0eb46b6802919c60d7c223816502ea2ec40f3844509aa37dc3ae839d21021f9c2b693311be9135622384d5145a) (q (ReplayFast.packedGroup 6 0x1d9c980520f8b7a16fc126920ea4434e241f64ec99c1e3b1c2318ec8a41f10e4312513f84da192cbc6913f06960c3c42f9151101e489435a83611e7945467028e7104e639b289fc64b23be203c7028e7504ea39c27afc5c30b8201bcbf94f3d83620cf2768c2b11cdd3b1612082229d7f4bec7204ebb847a217a75cc41b02353a760d881e29beb08c411a8e8a9bd711f41f64171870205c26f4c5bf0b82149c2084ddf9d12171c7514dab8cc215a438c4d95a5da4c026c8c6b50b7e170c19c82c328fd35aead98e6c8e3b091c38e843f092930a60e996229847035c2644bf7b1ea172206ac0f50105018603080d5069e1d7206ac06101aa01847838c29069e364206acc8b255e3a1a030c6b500c255ac64580d51c6a0cdc19d95c11d0d2f3e74f8ebf04e63882420c24110bd035606a85bd00c2170c3ad87b5a2861c840e8d76d063106be35a81bb036a4c7206ac5bf0b7a018430f86f7191655ac95d80d528fe09046f440d580c216fc2de861f0dee322cab592bb024e37a406a80611b5616fc2de861f0eb618f43948d2b228621045e788730ffe219c3da83710dee55ac61486b504820cdc1c881d11bd603046b58bf705de308c59595c90af206ba6b5c37122865e8c60a41d181aa01846d5875b228616fc2de861f10822f3c43987ff0c7a1ca41b886f72ad65d7c5fb8b9f2f2631f206ac0611b561d6c8a185bf0b7a187c4208bcf10e61ffc43588590c7a1ca41b886f72ad617fc95d86b50c86170406a862300e6090419b833b257e0ecc09c813f2ebe480cb418bf7333635aa06ad2bb0d6a16fc2e180750102563409c92031b2a074406a951c9b2b0204ac6813f00c210cc21e8dab0b7e16f430f875b0c7a1ca4695914310822f3c43987ff10d621641b886f72ad617fc32186490c96131c6b58bf72b925d7c0ea82dc9ad736946e688af1b1934ae6458d23aad607b2645c5bd0b7e321603d9496984736ac030956b0d6a192c2de85bf087a188c03c8241253637ac19b833b318a03046428391024e2cac74081af0b4e39fa5fbc6b51d6e3ae42d385ad1d7639c41e58eb5020a07ac1c881bd06712f3e2df85bd0c3e1bdc2ff92bb18521ad469586531a46308cc038bf7008610e4283862304820cec0889203179e373464599051bd603646ca4bcf9a56194cc0386490c7a19dca8d869b179e133c6f5808f092134ae2de85bf183e54646ef4c238c9218f42df86531a462fdc24584cf0d361a8c33b82ef1845348e3298d231b9a308c26e82ef0d45348e32986772a361a6c26e8c1497ef35aca8d8bf6908301842de85bf0c3e1bdc2818c290b7a348c32985bf00c2187c3ad8d1922862fa44cf863d0e520dc437b8dab0bfe4aec35a83dd0872141c3118241066e0cec1c88111240634ac4358869108245cc2e486ab071252a46534d2b8b7e34ac33b85bd1a46194c34e990505d2340462880d91bd537ce33b88809bd349742814dc58b7e1704cba4dab8b7e16f4030861f0d6a092c985807b087e0c2438191430eb5018661486b500c237ca6c8c5bf1bd10186030875c9ac731441748be880c31ad438285531ac63a740308e8501ee321635a81eb037e55ea030c6b50e0a15342df8551263e358c74e8ee500c230a4329853b1bea190c3248d91099e32146958d0d1a3219dc1fb869b1a0221c426687691d8932166148061190a37d435a87050a9a16fc2a8931f1ac63a746c885530c8619246d584f5099a3714184823d0676593c92c96349b8b321475e975f1d0a37ac8a881ea9b5704147424d919c7a3b9432186490c7a131c777849b1b1a13746a18577063a13fc2454d638d6a1c142a685bf0aa24c7c29d8c29190a190c32485bd183e377c6918dc51b5619641778d631da2131c6c883f709ae3b7a768cc290b7e16f46ef86771b8a133c34f88710ed23b446c884f507ee041c7594ed1899e190c32484cd1d8b15e42da4d638c7a321435a87051ac613ec2de85c10aa20fb450d855325761924b1c84911ada3cf494d4d6380c20c742de8d231852321460f82ef0cb21ad4382854d1b5637142df8ddf0aa24c7c29d86490c7a13f47628eb307ee36447688f3d09163ad426e8d629e7b03ec25a933d2c693b462df85bd1bbe19dc3218649098e133426785790d3e60142da4ec589fa16f42df8ddf14364aec32186490c7a0c049008b052a72048c73d8e8124060fdc2b58d911ac6131c24184929d3b30a40308c850d6a1c142df86011a56308c1778e9d0b8e3a2ca9c8e6c9d3b0bbc18e84ff1d6254e473c4df58eb61ad46f9c5bf0e023c1c6f4cde90c2218046f94de98b7a16fcbb28de89aaf1a6475f4c858d6a450c6ab914300c24aec614864b0c7a1d5c6fa8f07063a32140a88e9d027e3b1415091951d0d3b16614806122861d5c6fa8f07063a321495d8e9d027e054494891430eae3a1a74ec111007e3b14b9f8e9d1d0e06c40dd81b91da24c641de82911d993a767628e871d7e06ec1e08ed0990b1ad432585bd0c7a16fc2e1833928fe0b0c1508e871d7e03f40ac81e305d60ecc6428601191537d63ab85bd0b7e348c69586013125355e3ad870080c3010495d85bd0b863cf4030831b227e090ca088209228637d4088920f2632355c17e8f5f03623a727afd6cf1ebd355e35a85bf0b86088c19b8d570775483e07c9201060d37d635a864b0c7a16fc2e18df4a403) (ReplayFast.packedGroup 6 0x29c2751c0072bb2390a611c4fd1dad017e76a8ed9000e390c21385452a6e017c0888e5680bf3b640038e43007e190c32485bf0b821434a9b850f1cae3b4c028973f082a308c90140079cf2001c70980fd2471001e751800702fa399c73c805f240306d40f3405f80be3a8c003920102fa399c73c95e50d6a456cade93d2a40339e47cac10324713a8e02f8ec1023208d41188eb128e23a42003cf3d1daa017c760814b000e395c085811d1d4603cc6c88eb09d47042c0248ed500be3b040a580370b7e17043c887970f3a495420b841b1da65a34208400780be0464003831c89cf170c2e0803d32fd001e79e8ed51f2a00dc9ee805f1d82052c0038e31008e1dbc3be84e70f2e014408c86430c9616f42e185c1008251c4758811d0212002c08680311cce024470980a904da5db48e38edb1d460b6c34c82b1151d001e273879700a2017c760814b000e3a440208f412c4a399a003c4e70f2e48047588f3d1daa3e549ee805100be3b040a580372e3e0474733800700223d043b7803d0f7a384c13981faa403017c760971f1cce071490096f09f2b017c76080e701e603b40788eb11c62384c73c8f95011e06e475182c501b9139e79e8ed50f82139c07980ed28523ac47188ea328ef08f4a2fc2c510bd139e79e8ed527ba017c760814b006e1ad492a804d0096011c7698ea31c62139c04084310866217c76b8edb0e0a0b143728eb1102b1a6401444e7806e3cf476a93dd00be3b040a59255008e38c40268ed3000a1e0440a85bf0b82103c6f48497097e3b5c76c85ab09ce138c22d945f28ee02a4b318e12a8ef011c718804b1d4609b4177982b1d61517e003805f29be3b029eec417084e106ca3d8ed6a36f022407780a89e7b39e4082923880bf39e402f8105255d0856164963e80bf39e4957945f1d6246dc751821500be1ef4a14877d0d6a03f407b8e131c6251dc04380a902fa399c79e81e6842b046410a806f00ce03f407b81af03cd08560af91b71d46517c758822900be1ef4a14804b042a00dcbd681e31cce06ec0df8e571c6205149ee9648a8ef16f42e1826d04e651dc748545fa5da39e2a14ced50b7a170c07980ed01e23ac47188e13282250a4748826d28a946de10a8ed5047e217c8db80f301da3ac41628e30842b105c10a51b7a36e0c9c72b8145047e217c1908ecf29c200dc321864b24aa1e8ca8c945ea36f08fc42f82a906423b3c1938e570b7a170c8db87a30f16525c75882c51c62068cc9680d11c26125c24d94111da63a446e282331db5525e2de85bf046e3b6c1a7861ea36f0c8476783271cae08fc42f86430c965464afa8eb105ba069c0cc822f046e3b6473c8e671d223b6c07b961300823b4c8db94ad1dad017e321864b0f3e017c11f83270642546442f8e571d9e517eafa955905ba069c0cc8ed91cf2399c07b971c9b83093437e8dc0842b16f42df8ed5084e574476b86fd2ca1017e75187c70d6a190c2de85c328be0c8c02f87511dba52cc76d822d042a08440f88e91069e091410491430eb1085676786b50c861d44030864b05520ad415783a507360e847188eb101f208541b792c5838a4d8a10acb45037239e202fc3231d9e1f1c2de85bf0b82085402f814d1cf23b5ca5581bd2c463b4c01292c51db61bf421f9650a58b5a442f08e31042e03dca6a421586463b3c3e380370b7a170ca4b951d29523b6c96294ff042a07c47488041048a082418797871d8e53b471880eb01d25502a76c0510b7e17047a08e6706ae11ac2f08ed3097e14b420a4215a9da08541088e310bc20aa40e980e3097e3b4aa54d49706463b3c0aa805100961f1c126955d1d2207c4a7682111c620aa415781d301ba3ac400b808f2cae384c20b94a90edd557612685bd0b8601041a780831b82105c76a876f01e203ccaa0ce1328223ac2a8ec22d29663b6aa4bc5bd0b7e01eca8e822d292d5476073807b009616f42df876f258a525e9ae8edaa8bf3a8c02587c70f3e00dc35a85bf1cae051408595f502621434a8e8eb104525564aa0807b01ce525c98f876f1c623b4c15883f328bd55660a2810b0262143435a85bf00fe058c98f8ed7295a3b4aa4bc6b50b7e01ec07380fb263e525c3b75541832a07ac73c55378a1a16fc2e085110a2a3b5c5a88ed2aa3b0654a398e78aa330924190885f064e0b147678e571c62068cafa54ff809608b43b754e18096012475183271cad52ce2de85bf1dba1be430f4f95841652cc081833f0d6a3e52a59c33f2bb952a607880e91daa38c40278daca92f3b5420d8ed2a58b105c962841f28f737a47695471a2de0c6aa14c08f2ab1455e8ab92129f2f190c3258f97108138d635a8e350e014f6e301860100511fce2c087f2a787013c02982e0a7471a748fc97fa9e8f1ad42de85bf1e8e1c029afc0f72d9d4d0e72781971c514cc601f85c30b82025c0898030a65f322cbb452ff9ca6398c2f08e589ac75d7c6b18d30a5f716f42e09598a5db057c8e54eab9d563c1a96cc65b0d7a5b0c9d552c5884a10ac76b4ee78b7e17042088591081d3a4e76985c71d253aae75585e11dcd4aae1249760a53f3c1c76e85c71d3d4a2e6b58e84a4bb33ac65399711a6d492e0df880ea48716f42df935c81ff03fcb2b9146a22f16f42e19116a4734abc0f6815303ce01f4ac64e959d2a381c2318e90a45b39c41388e74a453))) (q (ReplayFast.packedGroup 6 0x60038649000218247328e431cce158a416c65b0d7a48523c2c0ed0182190c32485bf239a4a8c24b84c909c614b441693430f09399e04f8e7d01da011c2de85c109f614042438e7f02d639041f690751d0a00dc0bf807b1cea02fc14b8291236a6492721ce651c0a3afc0c285011d01182600080070c1249bc2808e429aaf3c1c6ab8ef29c87001c06086490c96028402186b51c86045c98e8f5f1cc301a40f64e438182010c02893190272079a718c0430b7a170403f807d00d201dc0b098d307d904de32586490142010c35a85bd0c7a16fc2e185c100aa10b4951931907da124427584ad026e079409d913d09fe4c7209bc161026d1826000800701fa16f42e0926f090e18241f64deb8d6a551a04fc5bd0b8210d46f540018002027c7218e61000e1924718855e9cc3001c32485bd0c7a1704730900707da141cb6f84909cc3030400386430c9216fc97d84c9239a35ec6c1c8151afb3bb424d8ee29af7001c27d85bf239a1ad42988e571cb216f46bd8d7d1af2360c3008d7e9b07001c27d86b50b7e473429885bd1af64bec2b385c11cc210e4af38d8317ef1af45fb4e619e063bbc2d58ef897ef196c5fb4e5d9de63c142d58efa9cb3398472e850f0a22396272ecee10a2a397272bc1532cd5390e04f80010182001c35a86430c9216fc7418e410c5e132473e91cd093a39ecadf84fb1cfe5724298850f1af138c62de85c10122121c9e7967e9287014408a84e68c5f16f42e0843525f60fb4740847d1285027e00080070b7a170404f843525f60fb4283847d0c5e308e7208e811287062c702462f836e4e7a04fd27d013d02e60db85bd0b8202e41f6862f0c9218f427d8161128513962de85bf261502e603d807f2e39027e00080070c9216f431e85bf0b82390473e80ed184610dc27d959b2c9e0fb474091bf1cf6393c22d8491013e063424d8145021639d405c8e13105e13948518e870dee187a709c795023d308e000862f8ab2141a0b5c5bd0b8210e491040018182001c02186b50c8619242de863d0b8213fc08985011c620004611862f1cfe3a0473e816b240655bc04f8e0507da063c2328439085a39d474284c71cf60c4424d8e730e0a1b9469f416b9cfa39fc06086430c92014402a816b1c9e131c9668e7a8c5f140432485bd0c7a17040ac81b70c5e0fb44a1d195092118be0ac81b72795000628084ff0b7a16fc2e0843507da11f400091cd0c5e4cc4741462f88b6011c0a889431cfe38147408e7b0a1a00d404380e9031e107473a8315062239b47398231029e1dcc032877f106618bc2a38e710dca55947424943808e054473f8e051d0239ec04380e9031e39d44a1807709e9250e0a883111ce6053c20e80352c520c547278e6d0a2608c4a588773107e1dfc2a3862f0dc21b9473896eb1d0905460ac81b7265500062de85c1086a0fb423e850109fe030424b84eb1c2612b48b8800102b25c72000c6b51cfe38147408e7b01d2063c73a83111ce600040a8956b1c9e3a1438285130dca250a000c3111ce6053c20e9629062a393c736851304620002709c4ff0d6a190c32485bf1d0613340ac8e129c63363c0034e139d3a14d49514d8f8af2308e32485010abd205624e849f1dbd02a6a4580a88f574dbc0b4416b8d6a014402a853680bf013c9f5400780be001c72185bf0b8205ac40a85591cce39e47098d8f032a16640e081bd082a38c472b8ed30116043c0b487ab0f42589c6114d8f9c26001c7218e7902b2017c40a85591cce05ac321864903ca48d4b9f810501ee3b9c72b8ed5098e38c46c78ed29c27001c7218e7902b2017c40a85591cce05ac2ca859103ca48d407e810501ee3b9c91c8ed51c623b4c72b8d8f8936065c52947adad5e07920b5cf3d000e390c73c81592bae017c40a85591cce001c7218e7902b23b540b58e13247200d407881831cae3b1c8e580490dc2001c72186b509fa3b5c18883150292109c76087051bea01943d688330a8d205673c805f0c9249f42b147ad8b7e170428685132d063b4a0b5c16b1cf10d5e0ae965882d752ac02f80071c86190c32485bd0b7e056440a816b03ca48d49e98103020a03dc77386251d623b5471884c71da63b6c34c849b292e287c9ed8d8e82d7017c2df85c1032a16640e081b7038606f42ca84151c62399c7678e571da6022c0878edd1d8e0d5c0b587ab0f5a1e843c596272d3e3b5cb8a8ed49dbb1924b57961b1db92056a558649102a5abc76e94ad8ae61d5240ac0071c8605642de85bf03ca48d49e98103020a18947588ed5102a3b6aa55ce7900be52a62cd81e6a92f16f42df95b6a8f716f42df95cea85307040f34c29822230a29eec48107c5017e324855f1e7a017a998c1592dd14b6602793309db307dc96c4da18b7e17046d04e919802029c6a2405f9cf24f7476a8ed9000e390c35a86430c9216fc2e0815903ce07b40ca807b01ee017c71884c91cce12742078e911da614e472b85151af14f7676a8ed9000e390c2d58c229d233b5476c80071c8600fc321864900a23d040d88e31099212745be405f800e390c76a8ed9007e059427e8ed71d22017c41c92c10f3a4f7472b8051022248e4901808f010a38c407694caa7bb043ca9b812ea473056401f805102224c64751c1b92cdd3a460038e430c9618f40a78ec106260c447488ec71d46384c152818304ee) (q (ReplayFast.packedGroup 6 0x109c09b848727123a04ab785ad0f0a399209bc45b0c9218f470284912d4e14043bf98f11c8103462de85c11cf610b41f6845b0b7e473402a80430c964bec04f84ad1d023814741948d033e06940d481951cca393c73b8115004e37a41b08e7f0b4e5c3ca2c40cf800e16f42e080cf086a4bec082809f07da116c0688e151d365232068c5bd0b8210d41f685bf239a4a8c22d809f020a4bec0608e97026e06540d8948d2b56153430f958b1c3d033e060800700861ad432186490b7e03442e68055239a4a8c06784c92b3614b40b5878c8b9b192432180c1098e001c06885cd000e10e43c3c5bd0b7e188a2e6c0c10c86192c12582411d663a9416d82b11509034606086430c9216f42df80d1019e131c3c38ee481a339240608e031c8a3b942de85c10b9a385401b80d10852192432180c1098e03b402385bd0c7a16fc22d84912d4e13ec56c8ad70efe3b84302814d0ee5380e02186b50c8619242de85bf0b8201548e6842d254613241f6959b0a5a4e243c6d27d26391dee98995c481a3030432186490b7a16fc2e08edf239a10b495184c907da566c296845b1cb6033c72393892942385c3cb87812d4d033e32186490b7e473426492a30b3e16f42e0842d07da18f428095511d2d02e600080c1000e190c32485bd0b7e0fbc05c877b01a2033c2638eef0f0f2b6456b860115b5033e2de85c1086a4bec08283ed08b6033ca4681950f0e6024283478782b2033c2de85c1086a0fb422d948d032a4caa067c09f020a011c0608e1f083e1e1c70580eb046e033c3c681531d391e3604f8e010f1a37fc5fbc14532351e3604f8e01086a0fbc321864909fe3864ad5851315a6054426640cf81d610d404f80431c06033c70081972c8e1e243ca87a117ed033e701808b046e03ac20f8105008e030402892b902a64c6408481111bfe046c0a58e0d236609147048e07056207c406794db0f8a1e323c3c09f1c3e10d406080431cf2380c04587871c22016406687890f2a1e845fb8e0100a24c6443681111c1a052c6ff4e11813e04140218e6705523aec70485e1056a3844ae18e030f0e022c06086b50b7e38047538e1d038623fc948815926393a9e28a94849cf3027c1f786b50c86192476081b1036e380429c84cd1c3a14545694e67813e03040218e030f0e022c06987890f2a1e845fb8e0100a24c640848111023a37fa3c3c105033a065c70895c31c0103461f7843901a203a40758e67013e139470540d18b7a170421c83ed08b60fbc3c3877f0f125a9c73392fb020a027c2728e0b1cf2034474dc1951d2d39e615482b110823822733c5bd0b8210e41f680c10c86192473347878b7a170421c83ed08b60fbc02380c10c8619243c38195291a3adc733c4c71c2e121c71888bd2c6e092c1208e671d6a0ac47534bf7a942043c6ff96271d351e1e1f780c117ee39e43c380871cce3b0697d81051d2d1e1e06083ef1cf22fdc2de85c108720fb422d8047019e1e1c3be80ab1cce3ade04f87950b7a10e42df862326ba08941238e0d1c0e00e4b908e5f1bfe3a6e27f8e189d2f38c40f24e678b7a170421c83ed0c86192432584c71c2e121c45e8e31150a399cb1b4e79887213925fbc439055221045fb8ea70562139475a4e5f883a5bd25fbc1052ad607aa3bdc5bd0b7e170473e843525f6027c1f68e0508b600d404380e901561dfc3bd92c1019e0aa45fb88411cde0ac49858e7097ef1e540238e85083e07e473f84ff1c8252847278bf71ce6052c11c877297ef0c9c73782b5064639da0fcc41f0f92011c29d96f70a0e39cc1898e6d04665c047278323064e39dcb488e6e81730fbc00080c10c86192426784c7017207e40038e8109f60fbc2de85c115ae39e472f85ff0872579c5fb8ade9cf339fc1f786b51c9e14dc2898ad29cbf16fc56c85bd15ae1ad4742945b0c062b74193870483f3001c0fc8e499b1e1924b578e312329363e2de85c11033121c2e6d35907d907e60038001017219241f786430182133c26381f90b9a13ec93e86b50a62395c72c8ad28b9b16f4324863d0b82124471883ed1d6201ec6c7971d1df907e632483ef0c86030426784c7000e22f4021863d263220640fc84911d6107e600383ef0c92190c06084cf098e22f4021931910321ad498e85cd14da0424076804709f607e470c954702a616f42e181bd2d324f4c08182091d6e09cc74b41f9800e13ecc068a6d0b7a2b5c1f786b50b8614c4569850f1c92591411281f904123a6a40cc3ef0d6a13fc088853715a6140477a85131cbd17363248643098e22f400380432632048c2de8ad722862b7c35e865b117a001c02186b50c9618f498e815310320dc438d889110aa17340fb91cb054120668a18adf0b7a2b5c325863d1db20a9205cc3ef083600040038e7901722062758c5bd0b82401c1f640b98ace19241f786430182133c26380070b7a18f42e080b909220fb4560843708ca38642d68ad48173159c32484cf0ac619241f786430182131c45e956f000e159c32480b90abd206632486430182133c26380ed008e16f42df8e651032250c7278ad715b222f4ab784e71c8204240a28eb1086e046c11286050c463a12758c5670a0d20662b380ed099e19242de863d0b82124470283ed010e119405584370f0639fc40c85ad09c539e62b3957c9ccf090416d4e4381fa5b3a304c0fd3011) (ReplayFast.packedGroup 6 0x39fc2df8815015e51dca2d8e850d6a39cc38286e5161102e605c80d5015e4bec2839929063902be21a80fb013e4bec05c8e6d22a203d472085070c5e02ba07ad2fb0c924b642b140d59d0a02e473682330072013c0218e7d0852035427f8e7f01ea39c48518dc101e604843df97011c9e0444901808f22a20c9ca2a8e6e824303cc41785011d0213fc73f85ad09d2116c23296631c0903d606a8e7d009e010c2e185c101ea03c4702808f006204446c880d5009e17042e180431cfa03d40788e05011e00c40888e4f09fe39fc2808e810b5a51dc07c86b50b7e09240ad842d1cf6516c29b85131b3903d605c8e6d28ee39bc0f880f901aa13fc73f92d91d0a39f421482330072013c02185c30b8203d4702808f006204240888e4f0292535a07ace6f009613fc73f8e851cfa10a47368233007203d492a883f024239cc28088070b5a3a02090ce851cda39bc01c80f503e209240ad842d2c4239ea07ac4ff1cfe053c739824902b610b4a2d83e91cca16fc2808e8108ca061456440d59d0a39f42148e4101aa381407880f50242052c0a68e73325239fa090c0b91cda51dc73781f100963a14119803900861dbc3c9812129263992090d4771cde03e402785c30b82025c7a080311c9e0424a6b40f59cfa035470280f11c823a1421480b91cda08cc01c804f00861ad432585bd0c7a16fc2e18e71214645441508c19125a30849ed80f51e82393c0a282f905522fdc0c58e8109f61c141a892b3044639ba07ace051d7e29da06ace411cfa013c02185bd0b86170407a808f0062042406a8143029605140a68e731c9e39fc7a0843709f664a437d8e6507da3a0473890a3090e17342d485550a463a0a06ac04f0b82170c021808f0062042407a8e411cfa3a1405c8e6d046603540798e7128ee39bc0f8812105520b2409d8f411cca121c08e87910f2e1ddc3e094db03f639ec136842d1bd24e24a204487830259fc740413ba8ee1ad419e4121a8ee013c2e085c30086023c01880f50d6a3aa406e8121022e58fc19e41218c8619242df81d302765f5206ace85017239b411980391cfa10a406a876f0f26013c2e085c30086023c0188109023e390206ac5bd0b8201340248e7b1c9e10b46f4922081733a1402780430c9216f431e85bf0b86170405c8e7d085203547398239090e3a046c78e4128e23ac401b814b1ce2428c24880f301ea023c01881091b8239fc09086e10c2a046c51093db142118560c69639052e39d2090c4371cfa39c407990a31d0a10a402185bf024215342a992a3010639ec11d804d28b618526e0ce731d0a1ad429d86e50e0a04826c7c4871d0203547398e85017239f435a86490b7a18f42e184ff1cfe1c143728121282245bc70284911cea063c2328acc890f3a1406a8e7301721ad427d8e7f0e0a1b94090850128e10486851802881ab3a1405c8e7d0b7a170c122831304120c3c72080d51cfe05342838121090e598a090c0371cea09b4214864b0c7a381415180f10312526ca7f945f1cdd035602780430c9216f431e85c1086e13ec0b183ed01aa124205cc04f008616f42e0843525f603ec1f680b9048a020c0b198d2817316fc40a8e7b083e027c70280350b7a39cc05c826d222e471c7388e6f01de09d473a83151c8218bc0a581210f2653fa05cce73047216fc40a8e7b083e01342de85c1086a0fb422d809f1c0a02e427f8e4128e218bc0a58e7114eb03bc93640b98b7a170421a83ed25f6141c96c92588163000405c8e86815f13fc2de85c107da116c702804314ea1e5c3c087c1016202bc077800d1ce25c5cc948e7294eb3904027864b0c7a16fca5097211c9e39cc6f481572aee46cca2d8a748f1b027c21a84e50ef6381473880ef0b7a17041f6845b09fe37047208e730c5e052c058877f0f2a04823bdc5bd0b8609b4bb691508b9b116c73e8e85085216fc07984e9105e1e5408e94a10286052c72780831ce637a411f945b160d02e600386b50f1a1dec2e684390171173671f94290f1a17326bec84f07d91dee003877b0f1a4bec283809f1c7e4b647808e21030a39aa427c6490c7a0414aa847ad8b861704027808f0f591dee003877b0f1b0584b74878c902b12c48e6478d89f613fc75880430c9218f43c684908f5b1e14018478d81fa05842e185c11c7e013c047803103ca1e160dc81b3022d1dee003877b0b7a10e435a85bf2b5a4d7438145cda6263c1c72e949706bd07e60dc973e819f19243d640b9ab5a490c3814001800e000405c81f9019d0846329884e83f3001c32485bd0c7a17040fc821102b214049ac83ed2bae1242108c21103cd14b635a806701fa4c72108c5bf092e473440a8d7d036e070c35a81bd0182010c10892c3263908461088d8f0a0d084627d86490c7a16f42e0843707da52ec24841f9800e4cc497d8105026f4c1428340d19c2a127c70e40cf8b7e125c8e686b50b7a170473d849b093e39f4741843525f6027c1f68e0508b600d407496a70efe1e5441e80cf09fe39fc20e80d11c9e14dc289970102922b9c11285470c1e1b84ccb8e8481a31f2470280e9006a011c06081f91d0a13947cb8e711cde0ac411482111cbe07c473983131cd9033e3248e410a0e528486d8e4e8173000400380b9019e39ec06885bd0b8210b41f6845b0b7e4a8c8e680550182190c3248e7d0992566c2968e7f1c9e)))) (q (q (ReplayFast.packedGroup 6 0x38a4075808b1ce250440d78e6d00ae005402a8da1085e121c29640578b8616f4a08800107ba06bc9458e6500be4d0c01e86430b7e17040298ebb058600c4a1681d9169e29641be8e750522120c1f14015800239ec1e98e8500ae016c01d8e6f28b607c400a8763100a1f1cb2080c504250346008800107ba16f42df85c301a239f40fc84e700be014c02a8e2901d639c4a0881af2516516c50641f9800200440688e7d2dce044cc68413b80025b9cc6840d181ce04ea02cc0e700b2034473e813b81da03cc7148e71042a04ea068c01101ce0164b5a914300020f74b7395930b7e139c02f806d00a601545128e2928b603ac2728e7080b3004402c805b01ce00041ee85bd0b86399408784e903f6017c714934301d639c4a0881af1cda4a2c068914306020c24154823d1cde04b43e596a281a306bc73293430b7a2e9c06881db095a07e20fdc649002213a401281fa89d3004407380010d6a16f42e1809f9cfa03b40798e291ce2023ca3b805f282239bc08b8e6d03fa027c74240d19cca4d0c2de85bf0b862e9c6ee81d90586516a02fc03d0b86170402f401181a2185400880ef01d238b473880e70d6a13a431740119b22034407480e7002251dc9578e28802336443c281af0c2a14b46d080d101d2016402e805b01ce00043bd878d1cfe39bca2d8e7b07a6144c1fe968b102e0044b0f478d901e1e34af78e3e8f1b203c12486b50c86192c95583072286577cbfc875a8ef7364406880e901ce1ad4727877b1c4914b635a852d0a6d1e1606880ef01d203c40738e7d1c6e3ad46c894770d6a1dee925833c8c2b034430a80f11cfa03bca9c8eb48c2b039c982843b01a203bc07480e71c5239c430a84b509e918561f481af28ee516c7428e7b009e393c21d80e700020f7435a85bd0b7e3a0c29c85151b4e278c6b592a7048651c40ae8d6c828700041ee850281af1444087819b2b4d03460688e151c0a050c06b959b038237f40768e171b4214b621795aa81af050c0688e151c0a1ad42df85c10ef614d42968431081e035c6fe80eb2a72382a06bc0551c0a170c2e0878501ae036c01880730c291dee35a86430c9216fc2e08da1082a4c7c264923f0102185642f95ee8287034470a85bf0b82050c70e877b1b42185420a477b81a238540a18e1d2b3638142df85c1246a103cad58615897e385c0768dfc8287034470a8e0501ce1ad42bc8143301214d20a1c6b50b7e48d498f40d19c0200041e9852d1bfe042c30a851501a256543bd8dfd034a127c0a1477b8a2a00041e9805900ba039c9a2849707f220143d3813081a314542bc800107a60fbc70286b5032a050c0688dfd0366551a317d5fb0001185670e8e050c2a50a46fe46158a5a381407380eb1c1607b40af85cda8e20c72296ce050a47056407381ec89d34b64aa381590382079204fc33d0496023c01e86b50b7e170416480dd013e075cb4191a902ba14d20a1c05900ba050a243d2a71b210fa625881f885f300041ee8e930bc2377a11fc64903f757542b141f98b7e1704b6841af887a13920a1c143025d05ae1e983f882b75f6409641438f46204c1fc413780020f74324958f0a1504868b8855481ab16f42e18ea128224b8a067c0f9042902c6321864b0b7e170c11f822323660c840839380815f109c27192ad0a89027e32186491d5203740eb84c2800f1ad42df85c304460b4419c4001800e027c00080af1c6203dc06740af813e000405780b101aa001a07ac7210ebd035635a84fb01ee4abc38286430b7a17049ac95e70eb2079c0df81c10ea100060038001013e02bc06a80f50b7a17040f388190002001c04f80f525f638dc0908e230c8619242df8dfd02fa389c0db8e3b099235ec8e684991c65035607a92fb09f6048471180430b7a17049ac8e0307da38cc9c480d503ce065409b8153288e389209bce371c7a16fc0f6807900ce040c7858e2d2b3a38aa07ac12101ea04da090c6490a0203d4b578e9681eb16f42e0807b1af902be04f80070b7a170421c83ed015e140442795e08173043cad340af800e0004058809f015e02e421c84e501ea010c35a86430c9605ac06a82dd10820cda06ac1e7037606d40d7852d1cc102e621c80f50b8216f41f685bf09fe13ec37b89451c46213c71c86250a1a090474b95e5037606d40e18e251c4e527c71d40af800e10e42de85c107da027c02186490c7a03dc05780b901aa13ec0b084910f5a07aa06ac007015e02e421c85bd0b820fb42b885068173013c21c85bd0b820fb402186490c7a170c28080b8815f027c07b80b1000e10e42de80f50d6a16fc97d881509ea188c30f84b504821bdc298850703f20cea04fc0b10002001c71480af0872027c27280f501aa4bec3c6850681eb1be490740d5800e02c40008e29013e16f405784390b7e188c7398e711cfa39040a585c10b7a10e41f6804f0086192431e85c30482091c7378e6d01aa39fc27d8491011e00c4084811f0f861e6206ac04b1ce203cc72080370a76109c0b5877b2565027e2de85c1015e10e41f6804f0086192431e85c30a02027c05cc491011e048c018409f8b8216f405785011d024b6473284ff1cfe10e41f6845b0b7e027c40a918909ca38143118e7b1ce639c43bd8185044a013420e814f14e902be02780d5086a03ec05780b93142027c70292fb1d024b64732818509fe) (q (ReplayFast.packedGroup 6 0x118c89341218242005c137803300e201bc039807500360bb4039807100de01d400d801704de1b0401985c50e5618a4a5a877b29e628cc26d9272824300cc13786bb002e1b04038806f00e601d43bd89ff0f3204842b393371112452400d924d13f11e664e187ad13ea5f7c00b877b13fe1b04038806f00e601d43cc47ad802e1dec4ff86c100e201bc03980750c061e6626d801b1035136e35d803f0086227444d88430ece1b9c9d5853b0ace14121d6d1672306206a178c265285a48c411086dd2e22473a176c65d0cf2184426e94f5312d09be00b872b0a1200cc1af877b136a17140378041008601cc03a83ad0c5213dc3aa84dd251e449a019c7990a12005c395870b00de00f4020804300ea00cc1af8a15136a64442ee87550ca219ac1d684f704de24c2019c7990a12005c395806f007a00cc020804300ea1b043d688a513e2269cc8885dd0eaa27fcac2863f0cd627e427b86b90ace247c33c91fb27d20b8c17682f1111e222464688432292134c26d86e70dd2625c4e1814f0eea15e42c5923f11e91eb600b86c10f321424395806f007a010402180750f5a64442ee87552b0a194433584f70ace1efc4db891d13621ae49f4867923f6223c44482e31086452464686e70b56625a3dfc70b007a010402187bf058628cc137c67909ba3d2484c91071de21a6c22f826f2e9d0b0e360803f00861ae416193d88f7f24cc49593d90cf21374aa147ad8f32142400b89ab0e5601bc03980750c52283c27b84dd224e1dec3aa47998082010c2ff85db142a283c30394b514151d8e2c0881a8b6f17fc308860313ce5024a79450980ea01c4037803f007a010c2b88505091a15548b884f4842715e499e4017808201cc03a80170a1216dc4dd91650c521e6452087ad0082459450d86bb1472290452287632b0a159cc52888f1086084a3d6c03f008615dc28545b78ef616da3ccc0170a12290436194b5144d084e01f804304251d8e038806f0082010c03980750bfe18442ed8a1c8b6f005c51c85091482291435c807100de01cc03a85b7314a224c3b48a0500361d8a2dbc56914090486038803f008601d409085048a13005c021803f0a1615c44dd8573148a19842b385090a7628142db961113da01c4037804100e601d451c84f709ba5f0c4ea857b315a19ec96f86bd10962874422952d0bb51e1613a908a8b6f005c021803f2c2227b44868a050afe267c3bd8a45007e010c284850b0a76159c2b885b111ae26ec42483830cc2650200bc017007e010c284807100ea61bc2aa40198ca2196c32a97fd141d005e3668017007e010cca785090a16239447a853b0ace15cc2b888a9121223a41c186610e32224c3b485b709ba240200bc3b50f321e1400b8693007e010402180190d9a64c43a588b70af215b4284853b0dee16c42ed8849272e263a00cc071007e010c03a984d00311e6600b898c8f1b195438c4785802e26743bdc5732b091d8e26e92de8c4b067c0cb8fd28c2b3db40cd8f5683bf1c84905401783be005c90585730ebd14b61ca97992089077ebcf803f0086141400b807100ea20da00cc5550a11005e01f80430d9a005c9f9987b0a15005e021803f2c2201049058753002e25b44b8898112f615fc28585090ae21bdc4b488b30bb61374cb58974802f0e54038806f032a07ac00c8043007e58440a086cd002e05ecbcf83b503be148e7f8943d1f8d13a67d297e91fe9139e2bd9112860b036cb76971083f71b5c29a41f9871e4bda0f0c65b0cc624920efc06f002e165cca780de8153021c07480a93259006e0f0808303f20c140ef80db0766006c2bc9303082208840fd971083bf07e418280db076615e409f81ed03bd0c160f08083003607e418291dd2a46103a182c30503c2020c243c487137e15f44e144878b02161c4ed430583c2020c2bc979f13aa0c144f6857b14090c162bc979f00c246320fdc2d704b60c220fcc1e1010615e4bcf81f92cb607ec229803f008615e499e913511d223d4484857d11e248c4b088dd511fa241447c86c727b21ae430182c3911e08fe4218213a70e14220fdc8ed0b0223d20fcc1e1010615e4bcf81f900c228142bf918d13d907e62bc979f03c2020c0fc803f0082010c2c5858513b648c4b0881e51baa18944f8928b231907e60fc858d0b0a270a0fcc9d50b0628120f0c5792f3e013c02a81e103f207ec4eb41f980aa15e4bcf81e103f2596c8ed89ef0af628220fec053009e193432282e083c301540f48053009e15e40fe8213042a0ecc16b81e105c60b0c4e4898702ea22f411f896a858708542c389e5131605d445f896f047f0dd41cb9156842b0854479858711dd08562c5858d1381084e02a80510af20c120fec055009e15e40fdc4531b2507e602a80510af2162418289ee81a310b4c7940c5806a011cadc409f80b231441ca8c4080b30e8c1ce8c2c802b18443ea40118022005472780e71a45004600a801101ce00042de85c31cc6016472d80ed01e6389472a808f28ee504472981fd1ca1016600a8e4f0022039c00083dd018a5b9c240809f00b1031600a8e4f01ce4c140a1409f82c25954a3c81e480b34cc42844057b1a2000200ac057002a039c00083dd260a142202bc523002b004407380010d6a16f42e180d1013e004402c80d11cca043c00a8025047d00567328011007a039c2de85c300be) (ReplayFast.packedGroup 6 0x237e2898f9091af015402896e091a73f8424d8fe4919b01a403381ea9183015402790731eda126c83548b78b5a41ca260c055009e2bda25dc4c10976193a459c17f2bed20a64148870915309d40c191b6914b3ccc7a986e51e9522063c58813019a003c1fc4877845e0abcb51484f87a610641f04771806a03c43b84849837a4722407c03501d21d92282d6952baa141206fc4b101bd0a561f180bb052a024a3e1c6d125b51f0603d80790c4d1dee2c2889732691c6e8788f7f093643e232ec43b298917ce00b8a4a8b73194c362853f2a2916de362853f2a4912be36686b6890f19ec422882709a64e2a22fc4430cf612821efc0f30ee90f1eaf9813285870b0c6ec856b16310b0e2b4856f15f50aae368953083f3196412882e904f507862bf85b0825f0e1c18c40d9a0b20f048214075887614942f984af082501ce07d94a680e3108c1ef406f829204ba021c26701b20282020c4dd09a632e201fc361022a0cf201ec017020e36b495387008067053428881a50a8a4b3c43a40198076118c2109372802f65ec97b83710586005c35e865b00e61c6c447884325d20cfc00c89990066267c00b935b2342264200bc019007a259c00c8043002e4efc4c740178032246403892e905860dec00b80190586263c4cc86b9132a1c5433e82e9090e224200bc0171276006601e8017003224dc974895d007e010403a895080830b0c01f803d002e006449b83770082010c2ee93bf0ca216dc037962e807f00f400b8019126e00fc3bd804100860e5446f92e903c225442ee863b0ebe607a0f0c2c30032005c01e893725d22574cbd833f007e0ddc980888f10864d6c8d0895480eb65ec19f82c306ee6082038c2c30082010c32885dd03c1006603882c300324ba40fc807500524664495803f055623340b39819120101d603a81f9a5ee0dc497482c3003201c401e8043122a25ec4bf93bf2c5e25d444888452e7901d6175839305860ddc00c806f0e3201ce2b3958480e309b401e877b03f101be44a87ff078e0cfccbd403f807a0b0c01980170082010c4b1898306ee0e4c037893505ce00fc50d85db147217fc33e845f110221a435598fc80df00cc00b896300e201bc021807300ea4efc50e803f05d628e201fc033002e258c01e898307260b0c1bb87c332f500f6161803f00820c7c1c38033007a24d433188d7133e005c4b183710b7226ec2b797f10fa6224438c45b9806600f44cf801712c600fc020831f070e24d417392e105861dec038806f008601cc03a87c1143a28e43ad86bd0cfa65bc440403d807a1b64c0d85b8807b00fc020831f070e16dc36c803f00820c7c1c3997b002e01bc01e8919227e1ada2dbc01718d216dc49545b980de01c401f8041063e078c00b838725c239c435b42c3a5d21dec4ce89ff0b720b0c4db801712be01bc03a8a3309ee1d7c26e82eb218916e62dc801725c116e6171877b058626dc00b895f0066291402193bf142e16e432e899d25ee0dc41c388d313025e741c9890907961fe4c40956113a10b0e3bd87c114661dec00b895f101e1dec50b801700de01cc03a92e9147a18a4183875f058520fe7bb90b3056a426a155c63b055520de326848e905f068c7e048198ebe504a40bc4d707ee444240ac6d907560cda2dbc01718d20bac48842ab802e01bc01e804100e6191c15542c38c224332019c77b006628cc16185b7101f0bac4ce45b7a5d216da385c17d1ff916de0198a3d133a1b040198a3305861a1cba1984b142e227c243c84508bf010402197fd0bb61944ba2435b88ca42da161c01700661dec4af42ab860e0a8211fc3a1102900ce1618017007e010c019823f11124524155893f134e64cc4d19611136a1b04aad988d074223a428d8968855715c4ac2423fab0a159c16186550e320dc497b4033ab0a159c16186550e1e1cac037803d0082010c03a845b09ee00cc26e92e90eaa42647a4823f11224f641378719142a09dc9df8930847f01bc03a82c308b613dc01e803309ba1c3c39592e90eaa3d24021910708be010484c8ef10cf256142b3823f0caa1c2c00b884510a61a6c34f85ff0b8e176c50a89510556556a11fc4dd0caa005c0208043113e226c42287670d361a7c13787190bfe0b8c1b885db2f4225441748924806756142b382c30caa1cac01f80430b6e0d6cb0888c10066226c3b393ab0e3227c41c293bf123d00ce4ed86c9002e2534161924d23ea121c11f83a1006516de00b894d2b0a159c16186c10d726294444914930962632161d2e900521ae4360801712b21a1c407872b0082010c4fc9339058622242ff91490bb61cbc3b18a0f0afa16dc4e5481584ae375a407c80f002e01bc03989b112560c1c0209165141e1af400c801712b200f414e919b06e249e44bd480f802e00fc020895913624594507831f132a0dc4cbd82e707361f0a3f6c37b0fd9201e92687cb8fbe62923e3d141229216141d1946c8f870cfc6ca47c18082010c33485dc8f7f4aa439a47ad8cf21a723ccc6792a1d14269778fa0802f4ba400b44db80922fda137c6bd267108fe2be858b11e900cea8f8970802f01cc03a80330b8a18a400b412190ee4b5200bc509024200cc13786bb002e1b04038806f007e010c0398075003652d44d6860324e608fc44e4121824200cc13786110c0617fc00b872b296a53ca176cf532216))) (q (ReplayFast.packedGroup 6 0x5fba15cc6592a21083635d972a815700ecb29401980a657fa007c6572f8900260d894c0800b118c004877f015600140078018825706940a2810b0a2a2204ae340338b5600ca094d059210a06a47b840c7818e2db42c18d00818f16142c08b5c81870e24bb94045802e609c9374003809e015400184c50af21f74022812908a6131cb7d86430d1a04ac06189fb12b653cc1d2887b1136228c8b987670ffe031c51b916d06e2233c0f5897d071624bc8a2899683d7059ca2440c7818e07ac35c92eb005107ae3878915267248f44d940c78ada233a061c003008a04a402a804f098a04ac22984c70d1a190c33a96fb0fba15e4034806700d601b406380c313be253c4fb8885113e226c42a88450ece07ac5008655314a1c541b8820d256e18042e587ad2e9a07dc17196e312410836462856f247a26a20f5c9df110a227c42a86c903d624244f941eb80d201b4b6083dd2526140cb4785548187031c001804500aa013c26284530fba15e40f59273113e226c42a8767041a0ae424583dd2d82030c91e8a188573013c02a80030fba01142628453018e07ac2bc9273113e215444d8767041a22843b4801f003a158c0bd93bd1372632c46a420da67262942b688bb0caa122c1ee9163041907ae02280c7000604a402a804f08a6131c34689e53266226c3b381eb144a6294107c56d119507ae022800300aa013c0948453098e1a344f29933113e2114b7d895703d6030c4d741eb89ba195cbff8992818f000c0228055009e114c26386432df61f74063894f03d6280435c92eb13f907ae35586a50e520dc4a3e838912e5031e3528003008a04a402a804f098a15e492688a10ed2031c0f589a5319622fa0f5c129018627ac35e88e913c1031e3528055009e000c2628579008a49344508769113e211422996fb0fba01a403380c703ca07ac10784dd0cae16cc2b588b12ffe22e2107c94113721ca41b8946b130907ae02a8051041e22ec2b681ea841f13742b485b2818f1a9402a804f000613142bc8045249a22843b481290256114c26386432df6030c2bc806900ce079406388d50d7a083647488c6818f1a9402a805103d615b447492eb018d07ae8348fd10a2616c2095c055009e114c263868d2df61f74033801d11ee23cc470890311fe1b24c99889f10aa211409588eb091612441ee81eb12160834355952906e251f4471838b228d0836229804f00aa1f7426396fb11c2240c34688ff3266227c422812b11d6122c1ee8855041a5b0447d420d80aa013c22989033266227cb7d88e1108a04ac91e88ea83d7195447488fb0c021af42e4412b89ba195cbff88e6825345c400140c792c2286451b8a3f074a31d2022ca09008a291c15c806900ce031c0f29080818f1d6c022c0450759030e3f986450b8a158a022c0030fe61a345148a3b0d2a2594453890f141213748b889ef03d601540298045009e01447f190a5221a3e2c094812b041e08341f983f5018e030a3f9c04f00aa000c22984c68fbb18ec31f84c68b8b019c00f801d0cda241215cc56d11b5000e0018a0913ae0ae4523806900ce079446d856d0fb913063ae93708573000c15c83ad921a26f215cc00313ae282426888ed03d715ac46d400385721714011806d11e216040f5800311d60fb43f984c10b4a140c47c853b075a241a3f9c8eb0ad622aa001c2b903d623ec47885c5121a242c48187f311fe000c2d2933c80070154029806b00da000c47c862883d71714478858100aa07ac46688c10b4a246424d8e7b231924660278e2923191f7602787dc922b28dc9d58a128fbb1f747b541eb80d2019c02881e51f9a01b415c8023122a0fb40f585c511e216040d1922f11421da4c6c85b4922b2434034806703ca4cf42d288f90eaa41da0f5c8f10b8a160415c8023009e01b47c68f8f0b4a07ac7c283ed121a23e43ac41eb80ce00741ee81eb089a5ac20f5c04f0b8a23c42c08f8d0b4a07ac48a88a10ed2015402886df23b12456c9b898483d7171447882b9004601b422d83ed09a223b422d806900ce572c48a846703d6417248ac06900ce07ac78e48ed809e23b2478c2b90b8a008c03688ef138e23c44e9890d07da2684034806703ca22f4ae5856b12233c7c838846320c12436033801f003a11343368563120b5eaca94992b264a05ec903914691e323c444d8767275615b445e48f18b0a0154cab9273139207a44a448ed9f161f76034806700aa07ac3ee42b98b8a23c4034806700aa013c48282b91342079445d856d11da41a424d8f6a8573171447885bd00aa01442b482b911de16148c685a5138244547f486c90a26335c4c348ed80d2019c0f29070857323c42e285690e1e16f42c082b90982169429088ed0eb12416033801d0cd25eac8c0914691e3171447889d30b0216f44e9806900ce07ac46088fda31a1692478c5bd003e007447e817b231a1694c6148ed80aa014447648e9889a48f22e2c8f7138a163434288e90b4a23c44d485c513e623e41af86c1120a2804484c8fd2c5623144b98d6512412416360987911361d9c35c93370ade2312480c56f266d23f61c496ca91f30154028854d11db1b4429b45c58b1a008c03685c507da23b428148f58d825484c3c48f1938a015402896c500d201ac033806d089a48f495b88f70b1a23b629d854d06be65644fd48e991ee1634472c8cd1181) (q (ReplayFast.packedGroup 6 0x15cc2538c1f0b363064606933d09ae15ec5f784ed224215ac53944a7981a2a445fe91ff11421da444d9173113e161c342916d06e215cc3168bd5072e29cc31b89f50c622f2425391910ad605944f946378c6e110489d835c8c5b657c3168a730ad62fba318ca9117fa47fc44f868522da0dc41cb863131ba27d45e4462db2be63945f744a791662c8c315862d15222ff42b98651113e209c4fa8bc90736278c2be850d182e221c9b383f717de133c2539259267a03040e788990e3527d65488bfd0ae6216c413857d0d920ecc4f18c1723ce221c9b383f704162fbc26784a724b25eac06096f305ad278e2df86dd0d6d27564598b2313c6226c3b389d50e31278e4598b230afa1b24494927323fe65f460b8bfd04c62f224eac6c90c5619844bf8bef29ee2f52459c8b3183a27444598c1d0d9215f41ce873311361d9c4ea8bd5182218ac4bf48b3873a22cc4f189fd1831278e364857d073a1ccc4508769116616c42a0853d272216cc45187ff1246249c1b883cb079203cc11a92552bb522ce364857d073a1ccc45187ff11421ee444d9173032a1434395856713c60dc41e4833f13aa2f5453981670ad622cc1ae81ab035a2fbc5e4824f024e0304226933d0cda4964bd888990b4a5becbda976b189200024f1c567032a143439598490da60d3c9fe999d28352756364857d073a1ccc45087690e56278c60d939113aa159c60e89f1871261224f1c6c90afa0e7439988a30ffe22843dc889f108a1b4c4f88bc913ea0dc44f18c1d183227f42b387290ca219b4bff89ff89ba2fba4fec6c90afa1ccc45087690b6613744fcd52917dd27d62be839d0d921ccc45087b911461ffc36989f1179251ac60c49f3a4b22fba4f8d773074e50b41b88165079250040d549ed983630641798753183a1d844f1c38314e51d8660c89e317aa1b349f98bc909124cf45918bef07321d824f1cc1905e61d4c60e89e32f3e2f224f5c5b311161c624f1c39313c626424f3c2a918320c0465e49e38ad24cf45f747618cae13743b049e18ade29ca3dfc2e30f7d277e0a186b69397272c591851b0752300c8ff8bfd13b71664aa549d59396226c3b386b913a229ccc198be08e2f1c5c4e8c56d14e5272e2c28195280a49cc5e489bf182d271e366994e93871adca168559008926f64de8a3b09ba282230ec2510c39117633c825505de0e5c1b9962d13461ac4433845c937f1a3c13283a7044250b41789271012e0b824ddc6cd252a38bc38049b780fe4f12126c247049a0c724dac65709ba640a332c66523e11f2e3e5993293631d6c37f49af8cfe25fa131c22104c526b601a80ef24a9267e0249705083a4d224c9c0f72c2518662c8895e8be719ec26b89928b4759d42d1814088ef18fc3228477012659f20b4c10f032e05a20b6c16d05de0ba4621416d99e60b9c62d40cb8d8e032c0b6851b16c905b606586c90d8e3412065c6c10d921b1c4cf80cb02b705b497540cb8d8e26b45d6815b285a2cec34386c91716032c360899f0d4a296c2f998331112452439a85790c3126b6363815b0d922e2c35f93ef231a49bc0f395b08be715b45cb415b8d8e23fc35f85f281971b2436380cb0a3634141cd926518d5032e35f839125861b1c5b2839b167617cca16400d8232141a005c229299e1e24065800b001a056a4d5c1bd2e7d1bce0e19290880f647c99a86f326a1098e346945d080e036c1d982e104ce098c01881392f7926a61d0943e934f099416d49a584860c624d1c2550cf20bbcc2c9756933f2eac28d8dae933b1adc31e872893331aacbfd499584765f4a4afd4092422090410f840b0dba1a34bee895f0a6262fc09e815708a2259426649938b5e601434d49918caa0bac9158718931f4a8c263498d85d25dd21f3c3e7024600c24c5c655283264ca4c2c16528f1260e01a803905de09e24c0c09102f525fe1bb839723e6226c8b987670e2e25ee355917692eb134c48e446d806a00ec221865709a611b24b8c8af240a47fa4b7c3f70b123e1a4b6c33f0e0d07ae1be81ea92d719ac12f83872f12081c8c0960692d306640a3891f2be644ca058c113039a05ea00bc0170161259e00b8f0a92cb005c6b64963802e54f2222c0170889009e00b80268ed7005c3b5495f802e4e824aec01731a5102600b840892b3005c93d4957802e461a4aac0172a7d05b600b816c92a3005cbe0494f802e4ae24a6c0172db5252600b8ef69283005caf8461b802e186a49fc017263924ee00b931890db005c4364451802e1142225c017089524de00b92028063005c0184083802e020a49ac27312090d6e49a835b2182118c85c435b88ce0d6a49acf2d1e5611847944933ad9a4814c5d4931802e6212496c2df2c6924ae349868b0445249600b843b251924867b881a31fad247e0a3812c89c712742d481a509c64554b34491d8cc24ed248cc65f314d0c2e01c830a8067109c01949158e124822487c6532f4d243635d936c88bf134c22f4059874a01623c3c43d0f0d242607b924a920f054cb4c4905844e523a459c37530d5115608688b281bf03ec06f416b883205aa021c455008523de1c08cd085e30e9c17848f1844e5a8a0fdc59303f523b62cc930291d3165c51648a781d264b2442c1b32a9921ee2c98a2a8fe70e7cbeb409d813a46c22e5c6c118e9172632298a28b8b1b249c943ad86ea) (ReplayFast.packedGroup 6 0x694818462b8d4618ac3504c1b8caa1ae49d14c1988720f5c0688617081d2f6e98086bd28dd2f2e1758bca97832f041758bda982f0ba4626491b922624f4174891a9807300c8274c0d8d1e5f72601c3c320852ff62e786728fc3134c67d42f78fc20bda4e5cc531396315a5fdc0eb1ecd10b602a842d01052fdec2e86430ea1248e139892297df042c0984be18df61d7a5e3cbc717c1244e17782eb12252f865ef82e9188d289e07d8a2697ab015c3af84af0eb52f2608084f692d3043c4b443378db20cda5d5c875288a5282293c4310a4e055c2aa4b8b8f3a57d25a7c3d3054d2cee3a08758964718f4324848e95ef126cb4f94e702d529d684f8229215108b61168239203129ce810822b2081292e81f822b203d291e01484dd09ae34fa29bc6db0a6d29160bf81831e1d1896291819d03323d5a005c2b10015185652286250c2929167ae8fbd034a3fda0dfc1bf289504ae20d8499025529060a4874e947f28fc5208f4f08c23d12520c46308ca442251fd1071e92119c8914a398ea61b340f38a39147b190c35b4a398e92070c3a54a339ef2126c85e4a2d945e127424c8f88945708c411a908c800b1084002470b8e163cc2514c3e50061289e21a84f6944366140184a1d87b600c250dd081031e3c8a50cd08103023ea2253c4a70ec5285e12d8a158b7a19ac32747ed84aa1fb2509c573264d2846331913692cb013c4b24a0f886a5312505c427017128260a6814f1f3d1e0e3248643098d0fee24d969b29ce0fea2f5c0f70382586425f975c8ba7040421a967a8b4710641e9849b2c7a0fec402878282ab07cc2f580530872174c8e398b70896317201fc1152e91004ebb9942d04ca0ed436c8693066e0cf416c82e1007e055407c85a30025281636093ac940362f48c1876293ff41742338f1c93fb3d9c80d82b1205527e631e872293eb15ccc54929292db13744b649ed81f2020a4f3c44913ab1a3426349d180a60904041478583123e9a138d0910f0a09c413b8f2e8f0b1e1479349cb98ee134c63149c389ba134456d499d95ea2b142698ad492db134c5fd49298092042c9a5492784ee248e2e3830c91eb1b4495248b38082505c6674041808232b426b8ca891333ff48048699201d225e320863b27851ec601d8039006a3c9238bc5ff12d918de2c1857f1b0918362da8b87173e15ec5c945b5aae216142c0857d16f512262a98082859f0b3c8e1864e861b30341868bd50912307431b871711361d9c2da925906da2fbc32593d925d6306a2dac489183a29cc30685b50e2e226c45087690f6205942d8853b112e1564283811903220e0c5f048978b6a1c5c4508a73091230743b4929d267a2fbc26e8c188b6b18dc1868bd50b6a307c2bc858513aa491a31bc60d091230741868bd50c6e0dc41b0925917de198438c888922921c5e1868bd50b6a272c60f460d938612261868bd50c6e29cc244856b11322fbc1b0925889130c345ea89290ae6011431b83910b6a307c24483610d6e4964c6185630d7e2fbc2bc84530e662ff4253c8a10ed26392244c30d17aa15cc31b83910b6a307ca94925717de05d45918c190b0a27841a1c4dd112d0c362448be10686307460c8c0d0c6e0e442da8c1f061a159c2bb89ff0ef50c362da8c1f181a2f844598c030686307436f899d13be0dc42a6830d18350d0e60689d10e2d0c362da8c1f181a2f844598c030dbe1adc2da8c1f0b7e305c33f8be10c6e0e4460685851166300c25388a30ffe0f241a1834107961b0445087b9032a248c4938a7303ce059cc438e83035606b4355830d0b2203ac9a58bfd0c1a150c47a49e18b0a64d24bdc1e7208912262448b228c6f18dc606448989122f8231bc63717aa2f842da8c1f072e25ec60189e70ff245244f049e78c6e2f5453983750b6a307c1cb83c9067e46348f581e71ced25ee2da8c1f11661224591463797c225ec60e86370b6a307c1ce839b164649945e449d582ea2c8a4bdc38906ce19048b647178b6a307c1bb839713aa300c4f0889b22e61d9c4bd871693c316d460f9213094e305c2c0861917f922662b589f88c6f29cc60685b5183e1c3c1c1856d13aa300c91381e720b239dc8b587588b6b30345f08899179216d45ea981b16460e6431b81e71cee53f231bc5b50c6d270e4e88c1c913316d45ea89290db2270cbcf45b58b6a5e7c5e484891646306417589e08b6b226460c859717fa135c2bc8593180614fc2da884b10b6631c8d08c169133226460d89ed0ea615e460e8c1927ea165c5fe84d713a248cc60847178ece1c5a44ccc1917c2482c5e482eb13ce22624f9c34f0e01279e1d58bd524162f245f083b71646278666d8a7291332f849058bc913ce1b645f0920b17920e64b558b228ec30eaca5c463787562f52318c25707420d72253d9351831122649484890ae6129c601862d8b2a46143b54489983a122460f862d0ace15c45398bef181a0e0c33089d50e32300c444889322921da4c728bfd22be18640ba8c1717aa0e5c909462d8912307c60e82cd0c5a2ff4324844d0d0a2fbc4f0863117aa05d4c309257181a300c1b889d48c6325fc35f86b6891330742cd848917aa0ddc60687612f9518b660e85630abe05940ba857917aa5e64c3644a78ae6129c31f866d0ac644d4b578bef181a05d42cd81cf17aa29cc60f83970ad64152253ca9117fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23e02794eb011e32f2723c671092213ec2474e4582fa05fc79d4e3fa1b24334893911922163fac0a380f3015538f67f58fd90d323f9a71dc699220938e6338825d054128a6322863b020a03f451493d48fc31f846784e379ede3fe40cb8fd49c670b2494b4c03980640d2718ca1b209d37066e0904a9c5b3fec7eb819920b1010671680411a4d38be7988f530d323d22716c281008224b42708dd729f9349e27082df1a4d38ae03680690aa938967128faa9c4f1c8c31d981e9c4b3eec34c8fb49c47338c4e190768083010427e86cd1bfd387e14897769baf16fc2de8df71aad349e14094cc9a473fb47b081971f81338e671908081c73f347b381971fe50106c558cbb0aa21b34140804129fa0c8c2df85bd1a461c02020c2810b361b34071920d0081348e1268622808313b40f3907703ce270c68d804102ce3fea071c4ed095e348c07192971916355a691c4ed03ce3bcc68d93431cd532ee14086cd147a1d2a509c36f071d27b68d390348503375c50989ed1bae284c21d8d2305021d7c377857119761ada509cd230502284c3af86ef0aa21adc8d08d269baf4c9c1404d238b2e0a025f0c44924792c8e8138f15031e40ba4f6c7530aee24b2430d2892651217e0a3800a906f1d4c42f838e889f190441b40a1889e0282140c9ed10c20a0416f80bf2d6a4962430c9ed2b0e2c8c5f08e2310c130860c3818f1e252f865f088611c42048c0ae84fd13da15543af806d0712009c2b04be1a34238844f6892d03ce0a0439c8be11a46375a430d1a113da0a0427088611c4a1d7c61086d91c3d389671289ed01e938962858861886e2184a7e4b239c4a2c8ca7e4e2587ba0004a7e4bd986ea0e0c1bf8bd89c4727b427e875f0e5218f4a7e4e218b364a0a70fc6b70b86082418f4e1da96a0a6270ac6b71c2318f4324848a9c1b380c35b4e0b8782409a701c63d0c92124a514c4fb256927b64f68a292679316e2ac8d9294531d0462d8e028897112c5148a1c9c0749644f64dfd84d600c24f6c6ef1bfa13f470189ec9c130d841c74e0789fa1582701c74118b61bbc6fe84fd1bff55142b14dfd89da1bbc37b8dfd1c0637fcbcf920105020c046eb4e039bfa1bbcaa34e0185d60ba45344dff8dde37f451e99309bfb1d0462d87410ea61bbc37d828106364c6c1c74d1b98ae346c2698b7c9be35e7caba4de9809a01247e54c5bac9e53ea495c1f31255305e14992f2948b0a5c18e45098a122914c098f9a8e7b1cf41ba838316ad1cf65a2837d16d50a0660b82810e7a13f4a0d4be18dee1ab2270c08109c11cf6140873d05161c843af84fd25cd1cf639e933d0e7a0a04390875f18b615443778a3d326253f465d954709da4804851485f8d6e190caa3836132611cf614087210e7a15443af473d8b2e1cf439c874117c24a6c27a956301f60b7c9fc86fb0d6e217ca3a4be185021c8427e8be11bd20a2c18e4de985021c8462d859b03ce1ce46ebd0a30d6d349e2e086491a4d32ee2e085bf0c92104465d4dc19e3e060c7fa4281a64e0a0265dc69129e232ea6d6ce811cea061c7324783ab361e0a140cc170dee4f9460b86ef0aa20a046c984ff1b590a061408c170dde375c6e084ff17aa53f46efc63d0c92122cae5958e9baf0a0460b86ef1bae13fc35b863d0c9619242458123062a0a846eed56d0ac5375e02b94fc9b83305c02b968e9b5b13b496386712a8a124a5eacda70d6d27b6adf86b68503305c37786fb13da1d0439e8bd51b5a1adcb8582810032048c6148cd09b5b305c4f686ef0e821cf45ea93fd05060a4435b8019024653ec614d64f185224ea5eacc170ea62f526c9c0570d6d27b6a9c8c170aa61bbc37d85510dee09b46d68dc127fa364cab182430d6e5c2c4f695a30b8210342d142a58c7a192c1524dc1982e15446ded733267a63826d6cc170dde1bec6d68d931b221ada6d6cc1705164b9a6d3c63d0c960a8a6cac01d02f5364e941973e9b1f5ac405d4d7d8c7e4f5a6bdc63b30fd35b655d99511629357630886071ab9359668f8562938726744e184d715810a66add9588850f0a1c14c4c17a2861d7a2d1c00128b638a473e8e7b0b463812248c67109212e2e5c5879097cb194c35d95012a492f2e5e582ef182d2f2e5e58be49a7f0eac19c4d1f8c7e5f6a523ca4706bd1f8e3f18df11bb930869b2843f1841346e62b8b7280fb10fc314937700fa341263acc751a36347a691c6211a45349e2088cba98a7314c07980ef1e39348e16f927f0aa933b694591510619335e000829d1c163abc75e89271d152e9626b84dd19d92e8666b8ba50c0e2e82682c4312645335e30899469887310c7b34cd18db20ce265ec117126d31d63088d269843189c30f824730011896815903b0786411a291c5230c4a3d740d18fbc97f72fec6104539acea1b5c2a791cd0a7131ae117823520252fee0798bfa98d300e42e384252b05203e40792c1290d307e029823d0105268626e84d7134124864909058983b3074539cc1f06bd0a9e21082a6845b08b453947818f2e1e04b3b49ed809e27b262ec0530105316e37b875e98a73c54078902a98a3314c6284c5789ba135c5b74c5381e203b47844c519e3a03a47b34c499ff63dc40cb8fd693e71b4c4f94c439f9a06948394c21a8ce518c7ba4c1f8c0e36f260eca470c2234f2351c24304920c72350cf611f82) (q (ReplayFast.packedGroup 6 0x313c1be8a8099f316042be8cf89dcb52549ef4ee3822662221decee3077e0ef48124ee3a0720f0c8144ee19dc215b42b58cf69dc32ab42b48abc9dbf41f42d690769dbb4f244ab48b7916e41ea768ced121093b6e2d385a920dd3b66c1d8d1717be0e145594ed7b082344a76ac6bd23793b4ebc481cf2f0d3b462d3907c9d9f0ddc1ba8af89d8f58e405e83e3012a132275ac58127661d8a05ac0b50895366e6b884d11b3528c675a83a3146137f608b92611bfa0dba70bc00108ce118470b4ec187660cd275fc0fb09e910966678d13072e374a20cc001084a1064772421984320cd23fac7f52d8d3af6027805509893ade0bd85229d6b2d4c1d08b3c9d6719842b484d113d53ac61cb839b165909ce13990289d4b2dac1d18ca49c470e4c1ac435186a2020a648ce231b7d2e9632d8b0494630e9461d44af96ea13445c0439f99ce2ed41cf8c908397072c8c685bf0b7a00041ee8ea52a7215345188ea71d5e3ac43908e111c3e3a142578ba49d63450ca614eaf8ebe3a1a753c75d1d0d3a760ba838e9a87026c2b24ca79d3a329c26b8d428597195411f42bf857e0b2c3274ea5839610ecab194c50b224cf2750c6552daa1e325d7c6790cee2eba21fc19f1ec9072e0e5843f0a9a03d221fd18d087e355cb6f8e86887f072c8c684fb0c7a16fc2a6843e9d3b137465342af9f060abc1598f729d371e8443a4e97827e079a1fdc41b07f53a4e7d98f4302fa4012385c70b1f553a2e07d963487fb0f4c20c83fc9cf3419457b906c8d2f0b5c34b4e778f26047a72ec17d1131220643a88810f45072e72e918d0b7e16f40e58d570a9a187a0e5d18d00020f7472e81cb08763a1c3048e032db9399e00083dd258e380c2764e5fa982338a5f7d4a10f221e745f74e5d8a9a616c3ae477b873a1dea72ac6b923f50016078800497b7196c5ed46378b0a18da4c6c6591319117632b845c8163025c0584e3f8caa641271dc3a724c5388e1bb97389c2b05149f347838f0635725f7c14517dd34fe36c8d3e925708ec4954e0d8cae542215bc67d056d00f621d803c9b7b0e8cca44d95806e64926c9c6c32a152c3e33b8b0e88131b6c2044ca79b1a134c6ad482fa05220bc7b04c6ba11e08bc84a409f9c7643ea02cc09f00b20e7c1cc8ca6983b0e54c9741cb83960c4402b918c97ef0e34b1c41cb8396615a5d0c10509e9072e0e5854d0b2a45c4b5692450c7e19242768ba129225d44c478079052e0c7427f86b70bba1b6ca038c1c974345c42ca924509da072c2a696ad0c9218fc63584ff0d6e28fc18a8bf70db614a42ee8ba50c3e2e82635c1cb0b2a4e742a58c6a97ef1494aa240d981b240d236bc1cf29f5072e5fb81cb038a1b5c2a6875c8daf1b5c19c4bf79b2606dc0da854d0eba1b5c5fb4d938a9a5fd43ae4d5d8c92190c26442739e3209cc80a49cb8fc20bac4e5400ba06a3dc4075800a82d3022c0b4478181e21e0226fd12509be432a1e0c3c10fc131ae2af81751b7a18fc3269193071d30e66359011046240925f3c3b32abd2f1614b919d00f208225d2cd5d17cd27fe8fa91f70f5924462e085bf0c92190c61c44af922212bc4ff42fd85d60bbc5e242fb85fa0bec04149e78caa60ba3f0cba50fc1263e4f3898e89d313a46c98f1303163e6a6c9c18503023c3a6c7d4ef0d3d263e22492b5131e12326afcffb1fae066c8424d2781f64d8a65dcd892101316e791846720c92f9eae98d5e9743399c71f40279b2a009a21fc43f2a0e187a518c43f259128be24084ec945b28b45188a2e948b29141c74a3d9cbe3ea203ec0ed01e63de2020c041267a01f2140cfd7210a06947b8407d850201f46934281947a0a0402090a6947b13b41408041273628f403e86ad13d928f603e93f6937708c411590888e8f1954b6a97fa8a173e64bc5818b1ea902768068fb902fa3d3a03ec041050265e49a04041808201f427e809d0a1613fc3a384ff012213f416f83570aba363a3a3c6cd0aa2397470a450b813a01f427e8e5100fa13f404e84ff0d9a383204ec59700fa0274496815d0502166c2aa968126f2585ca7e85bd18390276020807d02261b3404e956d0d6d12be23284611e3502762578281008201f43668a3d137619cc65d87470226142c2df809c947b13f4391863d0d6d142e28589bb0aa2188c12386fd0632010465d84af1c1126ee36695048e3b0de41be979917cd142e14089f2895f01f40ae82810a161bf44dd8747147a12bc31e864b19163d1c71a871d054128f63a3804100fa044c2de866b013926ee28586fd0aa21b3494a874b0c76191ca8289bb2616567a285c6cd0e020c4451e874b2cbe0c4c152407d808201f428581cd0b2e520a285c0410ab2316c28580571c46467c72a450b8082156428587451b25142e62d8e23266a0a042cd80412c9e4a542858437128a24845d090869c47316c02082df292201f67118c5b1cee4df403e4e778b2e316c711844d05be010473b8de11c8e0b7c6f084e105020c244f64c1da10e307483b4e77836e585a733ca2b21b1398e791908108ca41da711c59b18b60104b0b85970ab224b41408e229cbf06348274e5d8b2e4b1a72dc55900ad002e81a8f711fae002c8114c5b8d9a316c0204e55887e189c12396a89ca75e645338381155139461ab84ff0919010692c80409c934d0c7324cbd9da238a250cca191ff5) (ReplayFast.packedGroup 6 0xfae1f5861a93f71e14b2786d6901731f4631880b12a51e163c280410d9a27ec40786b69b0f0e3c100831c8f0b1e142b2864925d5311e68c8d171a26361c64d86552f860df411f8c46901f1ad44074da18722552a6c3cd031a32161c67d46f58dea413265cd837145345e4318463595662bec57a867915f22bec57186c902ca05d454f863530da25fc78e856705991e16975806125f2252237ac7851e41115e6608cb919a909a613481f487830f049fb4095a67a524405d80950ac90f061e083b70de90f061e086fd2a725b7c98280f729761bd41c881c3036a115a37ac6f5037a53ea37ac3c1260a019c37a92eb101f2524aa343c1a7ee4c1403c83c10376563497545d7808e203a22bd4790aca1584c61863f0c8a115c27e84fb0eb659942eb97e1145a581472e8d8687835b7c1e049cb8c86368426643c1a60a0f0416f94791cae486a2ddcc9b1a320e8462343c1a60a0b7c7a083c10082153cbcf99311472344c57a8d871b8e374463b8a29070616ec7928d550ade5084444981b3102333a1e0d3050782395c79e43c19eaa3d04aa5930505be03dc03c94bb2a720f041b88dd70ac249642b284fd0c9a191416e89ca9baf11546eb92ea8783630c2b0925909fa0f027aad30505be1bbc7aa8e5706713d563ad8f4131853cd62b998f89a774c2478e8f090ade35142c38d3a9973161c65c44559ba6367c2c38d86884b3ffc7d6817d1e690f0622a899d30e622cc3858e9306fa10941e090ce9e8b31f468c839319a93bf62b98efc9e673ccc2b14a7386be29ccada49cb9e8a3a4c385884d1396374c63b839b1a253d3ec4f96b2813f027c85a4e5d9c4a39747174f4595f62acc57a946b15113d060de93051e7b486c16f4ed19da22aca799c63f0c8a1134bbd4f2f9fde066c7e24f039e06415a796c5110a1e3f2a680cd011fe2069c7de474f81d21d3a692c22b046a427222ac45521a527463f08cfd09a233ca2a1c5430a7a342213fc43304fe274268ecc751a3a34940144c57848a0cd24cdc24b0e0926264cd853f13110dae1b58d14895f315c2574f2b86260a72705ce0b20f911567a490c51f6a438c22a90089e1b1ad438248a98112022c786445588aa50c445440a184ce0282794c4c32d4a1312793c2bf07753c9632a93ec9c1742142d590769a03066c0d08fc6877b0ef48228e0b206d03862ab859901c2193a0b4c16926de591a67cccf91a1a15ec6804f1fa79200c278ecafb15c6161c56a4f1b8226009a78cc5b51b4a2e7c2c48d8c9e272274421889f10aa636a598c61116612f4ec4f872e86f30de41c2837d17a50de6609837919a525b65f6896d181d185e30b97ea9e1f3c5c0c28fee9e171b146d24f098586356a777c1491ddd3c1e0808f0707c53bbe0a78fc290bf3bbc8168f69207a3f3c42f901c9e0f4e942394f039fee06647e94efdb1ee158a77dd25930c5120e2419146947b28f48404ef5a05e3bd48154ef9889a114c2764ef78d2a285a77ac5ad20593bc608094909b3701ecc8b4a31994e366a1cfca31073d3bbe81680eb1ed13bb60a38fce9dc30e8c1d28a7e9dbf1ae49f8435382860d4a1adc2ef06b53b768e392be9da33b4454f4edba5d61d72768cafb15ea2b1422e8a709d9f22dc76d4c5982ea495a1a9cc5906a53216a4083ca98b34bacc244a15990a53424acc34f27fa1b4cc48437b872e2d4a1a9c75b06f60d4c92b817512b22854827983b07065e1c4b58afb15ea0e44578820d25d60d7a50ac75b1b4637646e88af9173a1b2462c839d18264e344b586b725d6597c36e835f0c3e4d524acc75b1a06346468b8d1316c22acc2c5991911361d9c4ac90e7260215bc687935119e125665b08d191a06162c5598d171db225ac68793ab0ade28f4678973f210a5cc49b484bd0b490d4e1bd875b12b20d4a507d259039e4cf21a9c75b1a06326c68c8d171a261b2432a867915660df4873856f19e24cf49a8857906a525664ac904f0c6b3b3c31a495999a63b3c827444b994e374a1bdc75b1a523a941bd925702ea169425684b312b2283c752844b1a51283e7528d29136e58a48408a0f234a15a49b48ac2941f4da4576895d8ad6353a4acc75b1d4a34a41bd925702ea169425984ad12ba112e92b817702f2112c281955508f625624aecee121010dee3ad904f06f61c741bd875b209e3a94694895d0b3213b492e8a0f234a0ddc54e850324b24dfc0e49368941f3a94694859909da34a42cc9259039e072482c83971dda332476e98e9331a4da24aec37b0eb6413c7528d290b4a12b44ae91a506ee2a749b4973f0a0d25763ad8d290b4a2574b5b8ea50a065604acb8a0f31a92576a7483bb2f2e41621bdc75b209e0dec3ad8ea51a52257450a859909da42042cc856d15722ac45579351156a16e49758aba942b25743ad8d290b4a42042b68ee1152e2afc52794e907460eec82c495d8eb634a46978a150b323a94276929b157a413c50d810112b93a9676f9080942b342c6948a150b4934a67689080942b34dcc99889f108a42042298d371d4a3b4476f9059095a12cc1dd91ad04b607a467b8a151a52544c3008d209aa72bc42b78d529ca74cf467843539daa343a1a8c35306a12f661bd871d97b2394a1bdc37b0e3a2f441c28ca486f72a5c534837b15793b6e83c907f0b5641c245bcedb116d3bb61cb839b187e0e0c53f4ee7985a))) (q (ReplayFast.packedGroup 6 0x5e8c538404584ba2be457a865515f619e402283f315c61b240ba92652f12115c559875b1512610c5388785229a0e6c4ff871706bd18d657886bd18ed0fce1f9825d153e2be457d8ae30d922bd433c86551566658c4bf86b90ace0d7c6a9856087e7097431a4379874232e212ec37929ee09721bcc25d06f205d44fa8efd04ba0de40ba8721090d0de61bc825d07e634646ec8c15070a356c33087091e1205d4a3c8d8d0886499463e82512fe21a243e787d30eda2244cc3482192ee20848fe4831814e3d447a687211e7116ee0ba85ba901715cc281463181da5bbca32462baee20cf22ddc573090f494c912437984ba0de40ba857313ea49bc76d437984ba0fcc1bc8d9f02ea499492c94790eb60c0428c84ed10164314c3987e10bce25b21bcc3f304ba0ea40ba89e324ca4964a3c875b060214641bc880b073642d2234c3830f1911568728fdd0a2243a21f9d18b04b90f9e367868f07bf195c24343799a2633c467d8d110fc225e212ec37904ba011454885730a064dfc1ee80010eba4cb44fa939d25264dc40b981c90cde1adc05e86dd14e6187c88c8feb1ea644b42898e908437086c19a43798da60974022857313bd097602283df04ba376466a837d13c637341d98dd30cee376463e8c651a320d7c17582618c0e306a12ec3df07220fcc6678cc112e6334c33c86550d9247cc44f889b108a1d9c22a878d27560dc41bc8ccb29f24efc103825d04c20f9c18f44558ade283c65643f398c60f7c1c883f31ba2368c36491f5113645cc44f885b008a278c6e583b318f63194318835f02ca631ca3c8d8a87e70f7c1c8837d07e611544f194f32426226c8b98767130a458222acd9f0d920f7c1c8989f08aa1cdc507889b1e4a35543b3933e87e70df41ef83910caa08fc1d98c6712a61b24934888887bf11a41af85bb07be36945018a0719aa37646e986b90caa0df438a8891111e216c422884313c637343038677318e5f44bc297cd0bc61a6c3738d8d041608a4171814f07e603ccc2283452da631f21efc46906be16ec4f183df1ba2333ca7986b90cfe18accb18d128c573c9432d937d1b7d0f7e4f1846906be0f7c669846b0c0e1f5464d44c78caa1ae433c97fb237a2244447885b10862f4a1efc9e308d20d7c3aa83df1b46372c631860712e2362c4189897113e216c42297d110de082c1f789d918f61a5406d9711308a193417184c7099e18aa4ecc3a10b32440a418c60712e2362c2bc933d28f235640b2865713b231ec47697c307de133c437883131d527661d098950c610f7e4f1846906be16ec35c865506fa1c54448888f10b621144218c4713b227746ce86072f9a5f44bc2886f31d61b9c115814f083a0f7a623c37d0d72195438a888f1086224442d8679237a658c6888bd38c0e21bc28786e688d31d6c9ff8045808a2f4c234859b318511a623480451c562524a7e4bd3808a11a4bfb487f8d7221fca1a45bb8d823c2a1e0c265315d07362dd8f44808b11a41af853b008a073457d83c1071211a402281cd0ae61d74996962b1da10f0657a85732d962bc4cac857931f10736022846905be0f040e68bd3188e649c3ae932d017e32ea623c57300892f4e0ba81cd839a11a4022875d13e927ee0ae8d04839b011423482df09c20f0454885731bc21d749ce9293265a073c0e6866f194e0c2485a955f0a310116234835f008a2bec57a8af90cf219544fd878502ea115a3c2c6b90d825acc3c2929893f7011457a8af90caa11a41af86b915f619e43608c77153d115ebc48ed8808b0f04234835f1c560b7c3aa845702ea51e492c8de1008a159c83b987308961ae479286c1313e1c4c444914917a647cc3c2c5791b410116022878488af11a43aa835f05be0f0422b85991bc2318c64889fb08d20b7c71583c102e615746238ca72d6213fc21b83e5147a15544ab81631b0d329ea488ce309fe28fc6ad8cf1072e32b2648c5790ae241dcc398f251e9e112a623c1cf20b12f1e0b193b093f732ec7438f328f0b3ccc65d445788d21d541e0908508d24cf449682df0eaa0d7c27083c1188e60fc22b9479059a5f0c0b284fb060e413c1c793bf280e27b46e98dd11922333a22bc455261234ec22b9077194e1b04c4f897e88d31e142cd846913f62f1c0ad92591da12f1e8a1878513f611a46c487850af211a45718bc70ace2bd45388af915f6646444d876710c62aca5e3c46913f61e145e38d8995f62b8c6a9c59924b2158c56a899d088255149b386cf15e52f1e23484fb0f0a15e45718567178e2bd263bd96315652f1e57c8afb3232226c3b393ab277e2bc2234c46900c24baa514cefb197516ee2dd982d306114665e38ed688d327ec23489f50ae61bbc6ff446993f61e142cc846924b21d6c28c8a291db23b4c6314a298b32627c2bc83910e6a226c3b3875b08d249641e0904f07520e3c514987320ed28a663b93010ace354c50c84ff277d14663c285791452362428c8371286e3b626c4d8731de64baa28cc3c10a7614646cf8d791a8a134c83b4a29878214ec6eb8d890a3260fc5144d899a2e334cc398d889baf367c6818d791a8a33042698d89872e43ea28ccf25313e1b245e991bd113a226c35488350ece146463b812727c2362263bcf250e31202e4058c769b8f0e5cabf8734901731ec4058c6698c760fc68b8a2986fa326a30dca293175) (q (ReplayFast.packedGroup 6 0x23f647e94c12086155c27e85011e4e41f47168eef1ff63c8c7eb9017141241dc024810f0462534c3ce891e91fb280c238864f096623f2501d4c509da5ed4b8144918ab202720e6c09d0ab23c9204ec043051602748e592ed02b20c7204ec04305060a4c1c6838706e232ec73080b1039a46bc322809d0922172683b81cf0af216642258a02839b32ec730811302ca15e472f855d31123c9c4908f09013a124483b8ed10399027608384b30b9213b2021c38718be027402181e726b255a40de81c103863d6c59e8311062a4cc40ac81ed01ce16642b884fd0a024efc31489691e8643f487d90d1216a425c8768c6b220a118c0a78c6892d3112c80490d3218a25a47f34b45a1fa43ec87a8fdf0a26333a59ec09d070e17be0f381c31d264d642cc8ba1109a062e2b8844a80870e3462f809d070e0dc471d8311062a062c02185711c76166427e85ef01b21f8483b45ef83ae3d02021ce3b2982159c35b86bf165e096c150863b0cd6140409180431c5a036416c8b670bde27b2021c25b054218ec9878d1f192e5cec8c685a5008612fc50e4b2fa9822cba0c5ce3b0ae2062a597c3bb1c5a036459e8b6d168a2cbc5b583a10d11062e2b3857909da1664259915f096a1adca608c9718923c2406c8b5f16da2d9c4c58b6a813b0e1c1c6809d062a359204eccbb03ce070c0e09359013a062c9fc98cd0c8a3a4442684910895317e2ac927d02ca0e341c383710af2398418880b1062a347c62f84911c72073c06c90770fc2167cc6681cd008938e693e838d1cc20c5468f8c5f09220e1c058816506e215e477d8e5f0c761adc64b8f092abe073264bc3bb065e62e262fd27d071a398418a8c5f022616542cc817306ae13b49b58e391e3e019c27a4c5fa4fa0e347308387005a3bec335867109da565c2c883570a0507366718ea509fe28fc840856d196a35dc8c88c5e813b02740c581cd0ada15ac64b917d19693d060ea81950d6e3cf6197800a9df70e1c2ac8ce3062a044c1508647311134963908efa94eb349453a4f3983ce1d7c4908b6716d62da47848b6d0ada1b044034f37ac9e0b7c0e5892116cd279e4f3835e90bf4d541af400b90be002a59ec02917662ed45b38b3d1a5b1b046964f258eba474a78ec147029e3f3a787cb930a7e2e7a633cb3f17722c9c6338bb69e17381473a81891c8118ae31583389ddb04148d54e799cf20cd25bcceed0ad615b45bc4f0986be24844f3cb99173a279c5cf4eed96e615bc5ce4edb8eba37026c4d3691b1128be2408a2e9daf345c5ed8d0e89b313643ae45ada1ce43942d690e29b83413c6e08fa89da35ed42574a2f820228bc259977a812757b450c80930bfe624c76891590c3d3b462ab864f0bd2525429b4093820212045179635096618bc04949d5a9220b7c28345378a6e27542d24ec5a01e05f47dd4e9189662e8273cd557044517be2f7861e9cc31d546714e3b8eaa474a6ffceef1dda40f26fbc5bf08a6510a68dcd1b1731260608989809baf072c0204da182065b3a6c5cd8b209d30667fd8fd71ee2463c6d047c3ac2230643e14d8d9b1a447a6e6c5ab21a5362ec5a8ffa98f331e46a9418d9b9a362c0c3818d1f3937368018fb10302439a6e5d6e71b7d37060bf8ffa9b7f413c79181891f5136968718f49030640226d0cfd710ea3ea26cec5ab1b1b1a648964d8b9f7240340bf90e695ef2bdc8624cbd997a39c26c4cffb1cf23dc26adc2af216a427415a8f7895ef42f47bc90bb15ee3ff26aacf1103063ef26a9c5f11d8902be23180ae92af09ac50e485f9dde217a1ebc05507ae255a5e5cbcb005134ee2d58b8a889722cc22583970fc1266e14888511336648a610cdc118423c3a63fc66f0cda5d4213fc27f0be21f02504ca0920de108c82e4a09884e108482f414b941240f40a58fa2946340047d7817d1e6d112e518844a93a3181c3088c7e8fc327443f08d129717109c3ba450597163852049c0930a0922de6a988b71a75354e2678ecf0e4241342d590489a7741c439090469a2313b46679076938f166c99d89c70ebd25762b6895c9a0b019c73049b7936e5ba267dc3f720cd0d0e2be83433265333e6678d3909ba35fa667c4d728751c3612a870d2f7132e6894912b1f6e3d2c2ac817d2015329e88685131fc5121e0ba84869923195426b89ea8feb15ac666435987421fd41ac4c7d8d821ae44034c7b8ada1ae43e54c778eba1c92633c68723d1319699a952f17c1318e2cc933c988f1664ba04bf182da2fc2602c2e7180931161c1984b0bce226c914830c97cb0e0ca1a4bd3af0e0c0485a4a738dba38ea503c3832a2d280e88181b720b1277e1cd925e82e3029c0b849dda89e50d4a108bf293b31a3c16e499185d231124c2c65905de1e64bc285ff32cd105620a90f292e718445f24441aa1a1a7c051844132251ac612b83a10d61062e7a1910103163eca3f1c7e32efd25b60da81b124351b9e35c86e684c71b7413145e38cee181cbe885e3060b082c1f7830492a709346fb47cf84165c4a131cc0d04c51e163ef94348edb17fc4f947178d8260da30dc3a10c35176610385d88d130df432a91f5047e226c3b389528b7717fca8144578aee58aa022ce2100890fce587846a84bb0e4c4c84045808a16ec12e8a9f04ba2bec571804515660fcc8a1980a87e71b2457a8ab3072e47d445187ff2286) (ReplayFast.packedGroup 6 0x64f40f3804527ee070c0de935924fa1d74012831126620ce419a86dd010250b41c7859908264cb44b48b448103002cab481e70386010c3ae927d044649844fa838e804b002c0f3875d2ad2010cc9e81c3038249f4012942d2abe0e3c39185ef265a5132012c00b03ce1d740e181bd2ad249f4039983d255e3a4c082884d010200941c4932d08950096040800b24fa079c0e1875d008a55a40de8073307a010cc9e870b061e4fdc9ac8d0506e215e41c78a13179a19342b689e31bfa32e420983db07ca0092040c00b0b32079a039c339058e0cd2012c579289a1664276802505123232012c0250a7e2fac6048eb317f100966158bff1d662fca005c4d9001500665cf8b4d072e2d82005c0430032002c04081d72c7200948e9831123d500960058081003227d4021963923a60c440e981d7197613f483e8eef062a14043d8904302460114027838f14260384ba9864d04d6036401289890a8601cc1a240818016028409f801913ea028400c925900860e3c028800b03aa0064509864d308e474c65d831109fa048c28089e3004a1664b83841300f6020421983c107ad0286050800b0032076402183a9071d02deb8c89470995002ea7e800a81632da45af853f16c1002e00580a1803227d2005d18d001500961c78a1324c2255a005c01924b2010c1c780a1004a13f4a6083110d6e00640059639017a387c624826b1e7a0dba005c0a1004a1404021838f09fa530418a83110d6e1afc2b3801906e215e4821800b142638b483e864104ca319c78786e30bba02c429f8b1f16be2e4459a817116e102c65ce8b61188a2cda005c025062a028428087b100320c448218043071e13f4a6086b70b4a002c25a84bf1ff63c7419789bb1e463f5c83e907720da03c44cf400b8d6e50b419783010015009600c92590142010c00c91d327ba58e435b855706e215e405e8e1f017e00945fd903500ee0b7c16991c9039a08dc62489ed225a02dc4f340a1808628a400cd18d0032166c00c80a1265a0e242cc84ed0b91028600c80431d39006605081252c52044c02183710af20064b1c89812ea25ad4bb5855910ae0e241b182df0d6e140c75284750e863c2200cc0a1024a58a400c818b07124cb405885970d6e13b43a2892120ee07d62578d1a8317006405081252c520c440218d3f071d006605081252c520c4402185790b4a156435b818b00320e243919371268e02c449081f501b20a0c23887dc83eb2d7c5b68b5b16c22da45b3853f0fe9006605085a50ab21adc0c581130aba049418a831100860dc41c7836302f211f406c83010d2a4edc00c828308f639441cf8f1f305607d223dc6730922140c7528bfd10bd0a0e940828308f6140a23ec5590b4a0494b14857909165bf425d847d17c2123472883dd1d4a3b5c1af8d130c22343a23ec47d1d4a19cc248c4ff2d02176a245c9211e722da435c8b6a88fb345c6788bdf0ade656a0c5c55d00860d8470483bb065e02c40c59371268e1a5416d92812df611c606889fb0a050b06a228e1481431564050804319c664acb5a976b241640d428c82c11d490286021847d071e11c467196b52ed6146c050447d8e4631fc671447188e2010c1b88579071e338cb1c992b2d6a5dac81a847d01b252547848ea5231a0b7a23ec3710af23cdc752835f17be146468c8d171a2619648f686951e9d11c60218e09265a618c67143d793da4d54014400b9892002a1a2cc5318720d121e3c4b509d907360e687c0873f12344c78ea5254617b43aa885e8143028402242d39eb601dc2bc85a505be050424b8c4913ce3fec83e8fa9183214f46ca42c78dba5f4c18e42c18a420b7a070c6470c8203840ec4289999e14fc52342838a420d5a0e6c5ed0a6d062e32386411dc502de014853f171902d61e39132813b60f419c409385164bb418e4043871a010ca7e8758808753f40218387071a02d404e804305120a6c14880b70126062c18885570b32193c35b81cd0506074c754966305a63b02141c1d913c60ccc34b41cd83aa075c0ca832f09fa002a0c5c093013a010c14d83870b32073435b832520b228bc0c59076839b0e3402183871489024e05b809d0ace0e34021828905360a441c3809306221adc35f918d0b4a5ed45974093a31a02dc04e838d00860a2414d829705220e1c2d28a2f2f6a37dc1dd9059073e27b4522824d0d5a024a05bc559013b0e340218387013a02d607e983d03da0564522409da31a010c04e80b5008a166405b8ea50ba6140a05bc2df1e6502d68c69614813b0274188838d00860a24148838706e215e40b280b11302073c2ca859901b21adc02286bf039a42042b68d0b1a66329469b8cff230214fc8c88d21189e641c48689d9143d027604e838d1432010c14d83870b2a01140e680b52e5e361c19486b6816b02dc2cc859502de15741418ea5091638ac1eb80b48507024423e92c7235601b451041cda9223bc4050c2df1d490276021838d14320244144829b070e0dc42bc817b29d6045435b855d235e29141928f09231a16942598ea513aa2f1c2454043a9fa0e1c021809d014249f48e581590bdd028604e804305060a4c1458387039a0c4424888fd014215c42ab85990d6e193c1609059089641da160c2bf2eb5028608391ab140611c423c864f096652dc27a82c1057e0284163806d03b207d41ed81110061)))) (q (q (ReplayFast.packedGroup 6 0x42de8e0f1d1e248c76542ab9236265a144ce7101de3812135c0012bd257e4734422780020f7431e85c3048a5bfa079ce7d01e639c20ebce6d044e39ba0c5c0a1000e1b84000803b0ede4ac43be8ee92cf23862070c39f1bea08bc74640d5878239fa050c0010842108c77440818d6a014ca3b8327127d01861cd83a5149d001e0408007014216f42e180d50df654e418c80611b4e075a040c08100c2001c05080d5260a1bec0f3806701ee048c4b6893a81ab028400386b5069e1c0464593048103015c00380a101024c1439081e700ce1d6c2cd880e8103028435a85bd0b7e0d3c4a9870080c3001ca5d80a0800f028400083dd0d6a190c32485bd0c7a16fc2e185c1031610ec003806101020a0c08992d909fa153424980d50df61bdc32e831917aa5bfc0358079006213d48f0964f12b10356050800700c2020427e8e308103018400380a109fa36b4ab788f9000e0184050818b09fa36b4080949108b6250c008956f00a600042df85c116a23a1c37d86f701020354070406180020284003818b09fa018418a83dd0c9218f4249864b0b7a3a1c37b865d03a70a84676413b8ede1de442740618142001c0c5854d0b7e17045a8800102020184ab78943062264aca48932500a60044040845b051203860558e7a80c3001c23a80a0800f062c0038f0b02760b1a003c057000e1c8431e9292800f0384050854d03161924003880f009e019c4e5857109dd001e05080070df6074c0708e8325fa16fc2a6818b0d6a170cb1d831d00c20f5c41b40618b7e1704050854d16a2190c32480610b6a133402780fb06c6028421d838f040a1222003c1d301c23a0c97e818b0c864d0403080a10a9a19240038045101e15f42c0804f13962702003c643268201842df85c1014215345a8843b0d6a1924b1d85b5099a013c07d83510e02093400340e181c2074e050818b087652f20c5c0a10a9a02840e98649294a0b6415580a103a613f4135818b0dad11d627e926e85b302840e982ab2e7e0b6437d84fd04d64b643c184750b490aae25d81d3814215340e982ab0142122c37d92bb101d122e00083dd0c9218f4245848f03a63a0c050891105560114321934100c215f4688448b814216f42e1848b0122132c16c448b9bd6074e0e982ab095e122a265c6fb06362f1418e44af80020f742ac816f1c2255b2245c2ab01421ad42de82c705b21bec18e82971db90b6624589f2855702842a682ab01421ad432185bf0b86244416c8f0b18464bf4741963b0b6a01849a087510df61c84704831d07af08146f842d981420aac48882d90df60f5c4a184af00c2132c03c809489971ad42df85c31be112be2da8e8287af0aac6f542d9855602843219341095e0182155c1d300ae156415582c705b2450c69242d9858e028415586fb07ae1d6a155c48b0556074c35a848b0e02028472d86430d6a0b1c73e885105b21e0c2d2874b0646496472481f485b3190c32595ed011e0c9c19182d8895f24442da8f048917028437b800107ba192431e848b0996136402284af09fa123c135872312923c0470b856d1371136605086f70dfa4c1a257c0a1095e122a265c0a10dee1bf4983848b2e7e028437b86fd1c6a51fa25dc0a1095f00041ee864909fa048c7088ddc891702842de85bf12a5074e0708c22814302840e981e71a0a203a050c34f1e1a074c0f381bd0141074e31785bd0b7e074c24592d9069e3c34257933d142912be35a95c91aba371429880452e7e39646bc8d831c5112467368e751c0a249c742448b83a637aa23dc24706310ce62de85c3228607420e9c1710c5e1ad41a7870308f60ce402881111276074cb9f828304d61c84cd0875a85130a241cf4339869e11ec35a870304d60a0c39086b50eb61d0419c447b82860d3c78686b50e0616f42e187b50d6a0d3c78685670c5e16f42e1847b09160c64a08812300be02847cb92be8917192c1b685ff0b7a170c732831903ee50448e0848b02ce32949698c9c89171cf473a447d8902666223dc34f1e1a1ad4381862f0c86192c091805f08f61d044cd82dd108251d223dc34f0d6a3e4a23ac74119a1073635a81e7037a0732238c57d0b0227021ebc64b0e820dbc52243c1829e39ca003c00728fd0e7e6fa8eac86c719242e185c102f225321a2c30f05410b4e6458306858f39d4732817f1c810a2611782291d110a0e73a8e0503063992135ce051d02061473241df80da019c27b41d9a4b2572a0eac33906320cd436e9572824b0e143ef944e804b0494c068024813b4a7c5e7830c804b0494a7280250d6a02740ea41d7aad208220eac025024a49f40ea86b529ca0c4419c41d58d6a07360f38d05038224fa092c0250c7a049475781cd128649bc3909292839b009475791430b7a16fc30f8ea7024a1ad4321818b0e4215643a592fd00860ed418884fd0b3a0c04ad4932d09da27b4014418b80a2308c0a18111185105c62ac8142824b00947538eaf22860494188817110a20c040ef8c2282e30494188830f004a3abc8a185bd0b7e187c753864302e21c842ac92fd17ee4f747248d57303e00041ee85bd253e2e8a0b8c1250622015c0124125804a3abcad880251d5e1ad44fc95a1067103862ac92fc817b01b4035999681431ad4ac682410675020673981471c9d010e0ea973e804b4634005c00b03ce166c00595690086) (q (ReplayFast.packedGroup 6 0x17c0218081000a16f42df80170626470468e8e848103001401287212b89017e04e8007010a4cc402f8007010a13f40028d57005256a418995d90101017e6958084807b156414140178c9618f414f800107ba16f41a84007800e005c8a180050b7a16fc30f803d063d005e0038721000a009400b400780be18bc0428161000a16f42df861f063e00f46d380fd2e3a60242cd87551c9a39ac003817f1d990276002875e810b0014757405f808600140128007000a03d2023c75f000d010e00295ac807b089c18d40178b7a16fc30f95c480231cf45308a4d06ee293a003d5c5000b001c6828004800f001400b8005000e3c3400880070d6a0014ab4915b03ce4afc4074007828600f400286f9000e192c2de863d255e4bb40f380fd0546089c66b82c70ae61d6cc0d8bd8807b1ad437f800526b2490a003c007000a005e00b8005007719248414017a97613f40f38949039a203a003c0050d6a001c00b92ed0e09005e003800500234d642724007800a1ad4003870526260c3c0a1864b0c7a1c84c1e81e70eb60a84c0d838e800f34ac002c03d2576001c01e80110632445c13680050086057412189250b7a170ca08801700761bdc2df85c124de4b643c18551081e0bec75d85a28087001c01e85cc8077001c01e8f46800f0044002800700020f74321864b0b7e170401d80171c22380c21d8101007a0c6c18c815d008615340918b5100be4aec041823b05b632f4a2d8a8c8087470400083dd1c22380c080843b048e22e4041403d800a1bec743403b8022001474386fb007a00ec18c403d800a3a1c37b85530aa2005c02b80110df6001c00083dd0c7a170c18c8123007a5bfc03c80bf1d02385c8518aca807b369c10295cb010602cc49b403b8876192c2de863d0b8658d45e480791e7d005e0028e8709fa1bec18d8011800a00041ee86430c92192c31e85bf0b8215345a88011002e00f40ae803b1c22380caa9843b0522307c07f96390492378418084cd05c2010c6c8403b807a001400b916f0022001c70f803b0dee197404e8e170a9a001c0428046813b00042de8eeb1d323bfc70d85c708c62b1a00bc00107ba004404e8e03002e001421d8e6709d63a1c32180a12286120a050d3270eb50276002801708763a1c37b800107ba16f431e85c32c6a2f2403c809d22865bfc676409d800a153400b843b0c9216fc2e08b510c8653c474391a30eb5011e00083dd1c221924937855f25b21e0c45d89490b49005e00b801100020f7470880050a9a001c2de803b1d0200f40238e17013a450c18a8cec813b1d6c042c0411595011e01e801100020f746ef403d8022015a01dc01700221ad4380831100ad004600284fd002e16fc2e080050d6a0044380854d16a2001c01d8047007a01044678b070ab220dc4a4963b040a568ca2d4047802e001435a80110e021534390856706e214ec00386490b7a00f40208af515fe2c4498088930ed215942bc85b08077005c002854d000e00041ee85bd007a010401d403d8d6a004400b917f0e01005e00286f71d0d004600280070d6a16f42df85c10df6058c37e830f007a011c21d80170a9a4b8c5a8841900225b9c37e830f0df60206325863d054200041ee85bd0139011e01e80050dfa0c3c37d800700020f7432485bd0c7a16fc2e185c10a9a02045a8804715fa2bfc7558d572ee251dcc9596fb091e34f4779404780024b9474f403d800a1bf42df85c1008e15345a8841908760c3c0b1801725c61bec00386b50b7a0214008c03d00a2232c463801125fe0be426d8e4a810b001437e80472b9a0c3c00083dd0c9616f431e81d281031bf418786fb000e0212023c5bf0b8200142a68b510dfa1bec187800700020f742de804710a20204755929f15f9021600083dd0b7a4a7c5784047800a1bf437d800700020f742de8d5700774a2c57f4005869e3c3401d847b0f0e050c3178005069e3c3401d83390ace17fc00385bd02e21564ae480e103ee0a9201dc143069e3c3401d81af0c5e192c3c382410d6a1c0c23e863d062a0a84390838f102a1d6a01dc6b5069e1c0c39085670c5e001496c81131e1a17fc06a800700020f7432485bd0c7a05c42478c510ab257240708ac5008e0212002c143000a00ec1a78f0d08f61e1a01dc34f1e1a001c01d84e5086603cc7028001014239f47328e7b01122d3a079c34f007600142de85c328220c62070caf125a62be201dc005069e3c342de85c303a20d3c00291c1007639cc11a8e70807709b407980a1069e035478686e1000200ec7398e7106920bdc3f482a924aa21040258e6e800b18bc1a78f0d01aa00042de85bf000a1e1c0d7847d00d6089450a828908b6048c055893b07d239ea002c6b5069e1c0c390862f1e1a0c5406a8007000200ec32480a1000a092c272875b265e266c169843304da271cc2a973f0022568cad78e0504d61dfc0eb8772808f08c47614005869e18bc18a80d5000e000407080471c0a001473e4085800e230c462818b010a24da023c34f0c5e0d8c18a80e101e6028406a86e1000200ecb1c804686c718bc1a7831501c203cc05080d50dc2000401d864b0c7a0a84091805f008f38a402392550fd20d1c73943519cda4a2c916830c854b0a9400083dd0c9218f42478007158a29c474a8ec904ee38120b8d56f02e2572446242d9854a00042de8490858f) (ReplayFast.packedGroup 6 0x2dc43e38cdf02ce1ebc29d81910ae60032275c375072e13bc27583b318a913be612905889d70e5c1ba868704ae52048a2914317d5138e6558cef072e1b843958d451a9e138c3ac888d20b20ecc5b844bb99de32ac36081e709d6353c4bf8685097513ae0f38d4509d63ad425dc4bb1a7113ae677872b0dc214ec2b985030a0e6124998815903ce0e2456181ed152232ac01280f71a724dfc1cb8561036a1c6a26dc1b52f11136626d84d909d6353a26cca3909b1136e6a684db09de0c5c5b883ab099513be26d8d4d1a9619f467782eb1a8a0dc41c48d4f0ebe1ae43a39415199d136e6a58d4d19de32ac175831716e2336c56144d999de0aa43a984db09b22dc46558399330113ae6a582a90e1e138c6778d4530362dc4561870f12ba0a0a26cc35509c631546778d4b09b235443a9804127fd136633e82eb0726095c26c8c8489c732ac6a784e31a8e3154677865b06ee08fc1208d5089c7353c62a8cab09c613ac6a78d4d0d7233bc655839309de3e045f544ef9a9a33bc6558d4f06ee4f942ff8d4b0cfa306a275ccef09d63152271ccef09c63152275c2eb1a95138e2758377069e138a275c3770bfe352cb69886909cb45cc3b389991c45138e9ef84e31aa208fc32a8d4a89c701046a544db9a8a33bc2cd82f31a950c5e18b981b19550c5e6778d451a960c5c62a839305d655841db84ed199e4144a5f90b0862f35143708cef2ac25e7c2768ccf15860dd40128317208d13661ba8ac2899733bc2658ac306fe0dd45f597871955132e0ca8cef12f60e541cc8cab2ee6315204dd3a90136039225dcac31a8a55846a8808513c62a446a68d491a9e2574360867f12fe33ba257d27329e512ae5408a7f151612ac5498377095e2224bfd8a8e895f29fc2558a9306ee090454a8397151245248a092130bee2a342be8581150e186454244ab94fe090454a83971512027454386c90afa1ccc44d917309562a0c2ba962b14ca637c9dd44aba286090454a8a7f14ca1174547444b8da20a7a212cf1b0a0d0c5e2cd81c3036e0da40de81c109960c5c2128599097510964db84af1a0a55a49ac844b1a0a55a49ac815f2c6e0d3c3ae8da4862f166c0e181b706d226dc682956926b206f40e08599062e112c0af9637053a0c4c212444b89b24fe46bd84ab2c6d0c5e4db836925da472c0ac83172e161096212844b14611366bdf81d48997070c0de94fb289a166c0e181b706d226dc0de81c10eba369426584970b3e4fdc26c8efd17b113668018fdd1efa3cec87281490e9d132e22590dd09771f841ba88b2895f4bb4af1831a8957056418d42b9857207dc9e840278abe18fc2b08113277a009a228c45127b6321c3088c8888a3320c4e88c80846708cc849440588a21014018449386ee08fa04dc09b054905b60b68bc117e1124678b9777204d123e6e58dc0891700b4c3e42d5a6660b541674129814204a2244c0fb2689120e28d8a9a800300048d7400b8002002a23ec001302d11ee0008f0688ef000437844758002305a143c001050d11ce000968e859f0004167415580020552233c001298110fe0008476852b000414a441980025a12004c0010011103e00093b687d30004a4a43d7800261721e6c00110910f060009240873f00048d64363800260921acc00129d10d4600097b486930004b984341800212aa19cc0012c850bf6000965e85f7000429742f9800253aa17bc00117850b6e000847285b3000461342d3800246e2163c0010a550afe0008520854b0004327429f80021ada149c65531d50a264df871085070e0cc14846884d725ac0d0425d91124524448885b2e8e484c43e83910f9d092e50287df17c9091e33c867f1bd9090e93a8bb284830004a7e42278e5e49cc3648ae6841f19543308aca83af00049e641d38d465d520e8c40124e507361be8dbd0d4a1aacc4341af8d860d0430786e8834306841c1978283432c6c1c28b6a833b0bac1e6418b8cf2654c3c6417f80862ae20b8c167008505767888fcd08c63f220a1cd97177104de22997e682030df428e40ff80023b9207ac2fd13222f72079cd011e0503860008293057d03563609954817f02fc06a81a103523d7206ac0bf1fee06747b640bfa0ae10fc7f840bd816630741d18a968167293c1cb8a4c81430004b33409d80024632042c00125d5017e33c868515b5015e34386b0808f1a1c1ac401788ca005a021c37730d9001633e8004807b0dcc4d1403b86ee097200bc0f109c5001e33187ec800b0e4c8eb40018002001c01d4001800e001400083dd0b7a16fc2e1801700d6014c02a80bd1d02516c74289f7141a35ac1049143041e289200bc00700020f7400b805f1c05005e003803d0086015c00280010c92011c7028467002e063c73a8081804a157a02fc007026d011e00395908087010c742403d800e3a0200bd47b000a2b32003c017000e019c95792ba802f15cc0038017000a02f402a805300a21ad42df874d1c563964a2d89e4802f3a1c00280070d6a2cec96140078ae60214003880f03cd001e00380170206241c9768d90802f005c01e80072286445c021805f05b100f60218047002e001c0429143007a017ea949776808f00140234017800e3e540218005004a562c74240078c7a010c003801702b2017c0408725000a5684ab481ed26b257640f3927d01ee259c4a04017800e))) (q (ReplayFast.packedGroup 6 0xbe01990cb038642d40e08f79036e3ff42ee80cd218e00bc11185df007210ec21b8431026500e60b0807f0a1a00cc86581c3079a05a2017c0cd218e058403f850d079a3f6401990cb036e3ff408781c11ef2070c0248195005e07bc0f9908d0072087c5a890bd026a05a6a7d8554826b022c21d8437218a42ecb4f83d3269904ce85e90c521760f4c1fd40cd80fe14341e68fd90a2642f42ee9359019a278c111412b9ef2125c256946500fa4312066c02f043e104203fc033219606dc7fe81c11ef2022c1e68fd9021e070c85a819500fe431c03787a30f1604ac862807d2d3e5934b0480cd217a42741548497026604d463c8033219606dc7fe8195079a3f64087807f218e01bc3d1878b03823de409590c500fa070c85a808b2c9a4274b0482a9219a50e484689e3132904d62198403219a2654a1c908c826700cc86581b71ffa06541e68fd9021e01fc863806f0f3e04ac8628a0b03823de43d1878b011601f406684d1092e5a7c85e87790b8e4d6485d90c7081a0f44038412b8066432c0ca81b71ffa01fc0c090c680ff00cc86581b7038642d40e08f790bba06540b0813300fe04140418c5d213a0b5c15a9219129501fe0ca8033219606dc0e081331ffa070c1e68fd90bba431403f80550a3e5a1c25c8f31025642ec231800d1c8e113c996836f14262f64857412b8a3e171c27f87891d363eaa03fc03321960704862807d079a3f640db8f79032a42f457b8499083622042de4033879a3f642ee81950066431c0b0807f1ffa043c0958f79009e03dc4b284450106431485e84370a2a42ecb3088050f4e04d2095c07f1ffa00cc8638161079a3f642ee812b0a1a145485e805508621114b4380e7020a011486285a90af643240b484fd0e1504ae060807f0066431c0ca812b026710ec21b843115ed04ae1e68fd900fe3ff401990c702c217740ca812b01065a1cb6f80e71e62431424e94652d3a1e2486487a110ea143a095c07f079a3f647fe810f032a015403390bd093e04ac3d185ef255e42a2095c78b102659a4b4f816b1e624314ac090ba80ff00cc8638161079a3f642ee81b31ef201fc862849d02563eac27e90c909fe11942d490bb008a1084286854b002e58cc79890bd00aa58da095c1b31ef201fc862849d00fa00cc86383cd1fb217740ca8145021604ac85e805508625a1c79894612cd101fe0da90b503663de401990c702c215e41e68fd90bba041421d844518ba020c85e909d05ae145415a91db129500ce1e68fd9032a144428e8ffd036606d47bc813302b2057c7d5887500661e8c862878b07f201fc79843f98bba065445382a900e504ce9ac8d050a3a3ff41e68fd90a22052402485dd07f204cc0f696372662039c79890c5006a34ea28ec3cd1fb214440ca851d218a06061e68fd9021e01bc3cf879302ca4d6499881810b81147628885ab141504ce03183cd1fb214440a4819507f204cc3d38833266244c42a243f9836a42d40d98f79079a3f64288853b0af217747d5810b0066431408283f90106317428e909d05ae0ad44a545ef879a3f640ca891e893342f451984990382432a2eed5692069143e27e8faa83033ff47d581810e1652f486443f99f56105c21d8435085e431c85d90bd029a0f4c24f850f07f2111e73b8810879b176c7bc815303ce07b41e68fab03623ff40de90cb032a039c07e81051e621c2c862849d088e59b4a3290c921761e2427d8795218e0534a4945db82a63a8a2e6c1b908cd0f360048ffd0222054c2e690c909fa14048638467079a42ec0ca81b92196108c7bc81ed266203f48628f31093a118c2d586308b9b04440a9809d079a119c0229331219616a486245c38f560332232c45b08ca170a2e4c77f107a15122e3d60f26fe3de403e84972c8d170ec478f308b8352847d545bf895a4dfa2dec4ff1f5516d604e80448b47043441d459d896a3afa03fc07f297a432408c85670a76141a2bac10b29625b922aec571311d155e4698f58856f094417482b68aa32b342a8809d1a99154667a83970e561b242be8733113645cc4f18d670cfe15446b991430ae62fccc2493b9004a63022a8c56d12fd150e1be8377117114de1d08393157d14c634a868f239914be6e8853f005114ae16088748a43071c233451d80a24c3207fc0ff08ce1f0a261c4cd144e130a277c4a3104e652a275c6bd2ff50ae632c82ef0fa6211415c44e38b4a54ea26cc6b90d8260d2265c6c109772cc4aad4317a9025e8a006c00d010a3532125c37f2f4500366778d4515861b8418b8d51001a12ec5b88585140a226c3b3824b13e2353c4ae8be4849733bc6a28d5116e216142b3824b0ae6353a25dc3171aa200343608cef1586132c25d83892ece31541cd984b11461ffc8a2918b17d512ee2b38ac30d8212ea265c6e11a8a27c44ae8d510d8233bc25dcd4f0d7251449328c54862f132c18b8ac319de35144ae84bb06e20dfc91d8bea8997138c18bc31716e2132c26c920b18a9132e370875f09b21c8462a83b50995138e6a29327199e13b4838831703cd12ee6a286e11586159c4ae93271a72352c66784ed008219ec28183dd0422351c9b896cb062e00940f388b6801b351467786e119562b0c1ba872b072e00342b3895d309258ac4f1802517d635242b0825524260594bcd400d99de35145618cab0d820dd425d84e309d6) (q (ReplayFast.packedGroup 6 0x5ec2cd85950b32236c45f8555117a0e5c29f89e321de0fdc4654465888201a4033855903da117e027805108bd113e00d88d5117211042bc82e1116a233c227875311b60e5cc9a88a30ffe034cb1588ac88bf148cc4e88aa889f22e400d88d5089e1c8a220c06900ce07b4220444f80b6225c458444185c2007c00e804f00a25d8c75b88aa85c301a403381ed05c222ac0ba989c85c3233c45c801b11aa603c033819500d2078c027805100d6110200dc06900ce007c00e804f00a201ac467801b115622e40f182e10a4605ecbc38441915a0c24177882e85c30b8400d88ab00ce01a40f1870f003e00740278051089e05ec2208c48889f22e4467845f06c2113c02d97731161117e45c88cf003622ac033806903c6013c028806b2f1222b418482ef1a45113e170870f088302143ab401b8882059400d81751169006e45c88cf0caa0b8446d806900ce01ac03684930086006c458444185c2236c46786790caa01a40338053009e0144035806d1172110445a8543072e124c45883b31d82006c16b833f0f7d110645c82e111b60ea4a1697870956179c45642e1919e021446886b90daa232c361860700d601b431386770caa019c029804f00a222e417084ab060e0bac02d9385107e1cec19f833a85c3021446886b90daa232c30388b91be622b433b8053009e1a4c12d98b905c20b8c1d782610a8622d202dc06700d60aa4175805a80fb032403e44379c7e20a422f40ff8b264cf42a680ff11e910c633d98ee884b0c046b1802e883735b420d837d0706328a20dcd3306ea33a2209c2e714ed10466838c0518d9103670084aa8813430486185a7217d100e95184c287f7112433882a487f32f2c0fc43cd899a013c50e43178d0e219215cc67b0886134c25142b58b1a1a1406484ee84cf161484242238fe2227ca36403d8cf2196417782552c5a0dcc01e88670881087e2c2835e843b14ccc648502842f41443a0907683df13743bd413d827a01140f741f9860200ba09ec573027a2acc0fc812b042e2bec1ce872326e219bc5788af514e20bbc59c844b06bd085e09e857330d107e609e8595273904f60f78045027a165479a41ef810a009a09ec13d0e420114462862c827b1c8409580270ea62acc57a8afb073a04f4c9a889f104e21142258ae303de158c39080270ea62bd45598afb02560e7409e844b326a227c413884515c607bc10b889b22e619e438f837102ca07e454f838b08fa103c538868d0956543cabc82510571085e2d2913483f34eec1c68a7083df2bd43228453089a2b54562899d0cae5edc22f89790bfe0fbcbf08af2827b162c2c68ae322e22b5209ac2fd07d203ca013d1430ae604f42af8f350c8a009c0f78af51bae487c09a41ef825615cc09e855f08a6009c56a8afb0b1a0d7c40d889b22e63cd41c481f8804f04f40f385730abe114c99e986303de009c14f99150dbe3c620f7c12b027a15cc2af8645267a618c90f81e70ae6157c2298561026a616cb1d82df004e4c44285413d827a07bc57a41f995f604ac559839d14e215cc54f93bb013a0594ccf41ef8af215cc1af813d14e207bc57d86c1312e227c44e88551086636c2608af083df15cc1af85930b2e010456a8ab30a0619ec17783dd2ef22bc40c09370827b0094c6b813d03031ce414f413d804a15ccc24412b94ae2e6400c8579025609045cf808506be009436098970ae65b2c7898b94826702742d2412b96c22e7452b8383010a2e6432a80190af20d7c4f18241175e5acc5cf40c38a9a010201dd9770e2900665b0803b16fa00640618b211732295c042933d06be2dcc0fa8133173a04ac35c8975161e04f459b413387163cd201dc0192f022e7c04e8b890d922e6452b8453010a4cf489a835f16f22e741c187d5098e34b42ff813280332e6401d8b9f0cf2006452b8b4d06ea06045ce812b0caa25fc35286af0d7e4dec0b295468303030c8a18b2080772e645a6809d00825e7c59b8a57026a2e74095803a826b15cc21298c2818709040618b4d04aa295c1bf8b99173e006433c831681872e64177826d026a030c180802f02d302143ae40c3818604f64df8b9681872e6409a8b9f0cf2295c1bf82ef01862e74130808506bd04d609a9759173904d65cc82ef04da1c3c09a8b37060200bc3af86cd17321c3c52b837f0cb204ac23488910fa621140fc96d3316207dc5b99165172a18045cb868b0a9e0e4415b41358d26493c1d799310ebd04ce59b94b5172d04ae99e8b7881a70e5ca7140cd8dbe4a1c110868f043a099c204813d284501fe0228a5680fb34147b8407b80ce01b427b800280b70c1c017403985f2362a017d035005e079a019c5e9097a5262017d035032a0f347ec8033219606dc0e081c31ffa3de485a810f005e427415a80390f121e843e4891f2bea23c48548fab0626423201cc195079a3f6401990cb038206dc7fe81c3216a01fc017909d0072431c7bc82b50116582406980e700fa125c6f090c480733de415a850d0292144ca3490bd0f4a1e8c3e2878b2c12016c03e8217218a177cb83402f80f600bc01c90c6805f01ec017807f0a1a0f347ec8033219606dc7fe810f038206540a48513217a088409684130f461e2c095407b805e0aa403f83cd1fb200cc86581b71ffa043c0e08f79032a01ec86381490a2642f421790c500fa5a2203dc07b2609) (ReplayFast.packedGroup 6 0x941c78707277e07bc31141d98186006c0ec8cba842b030c001809d00f611a4000806900da62742ac8ea50413113c2aa40c980063b4c035806701920c0c061807d005d032693280028187030c19e80038412060406480010005082606480010412000e2b98002841301ec04e84690daa23fc10482ab11dd032603d890b042a0322155c07b013a23cc481800100aa205a064c0c90036027403d84690ada23cc481806900ce01ac036965b131615641be83850932238a10ac09d00f611a4481806900ce0794479800100aa013c36a88ff11d223bc26b8cfa8193006c04e807b08d215b448188f30002015402780030082032426b847c83fb006c28484e922fe474a0efc01f003a008401189d30e7e275c63e89ce800307f40ef857703fa085400096c8842b08540fe81df003e00740bd9314842b0004034806700da085427a4273aa8658ba0fec06700da13d40ef81fd00f6318c48141fd80ce01b427a81fd000201a410ac59903da5d8a0fec06700da13d40fe82090002133c03d801b00d2014c00f801d009e01ac0bd890b2cb6238c24f86550cf20df411f8ea10d022382104c055009e23a20fec06700da13d402a804f11d2019c0008053009e01ac3ad978706120b5c01782af1236256a000c06700da13d40ef8c630001038e2478a3c8187113c3ae400183be4cf403d890300d201ac033806d00aa013c27a801b018623a4b2d801f003a05ec1b281df072215e4259993500020fec44d866d0cd223743b3890b1b9e23ea061d25903bd01f617382aa80f7085403d81fd00d2019c0ca81e501860154027805100d6038c1818209105e0b9c474829f0e7201f2071c0e3041301ec0618745053d038ebc3821480f70854034801b00ce06540f280c3003a013c028806b00da038c2ac800300f613d42598349228e0c241048273123620bc1b08b2284e7014c02789a684130154033806d032a030c00d80e30ab2000c27a84b300a601ac03d806903ca007410a8349228e0a7c20384950bf2008410483091476265c49794f3073a09cc1bf83a70781038e10a835500d2019c0ca81e50186013c028806d18921d6c1b68d2301c649d44cb800300f6649c27a84a90cda0e32071c06900ce06540f2804f00a231243ad875d06da348c02982d301c61a6471b86ed0df20cea1b6c067042a01acbc4830885a70854061806700da13d425984a903be0b4c336840f123508560348067032a079400f801d009e01440bd8c49042a01a4033819503ca013c028801f003a05ec29180c30e82113ca564215803e065400e817b009e01a403381e500a231240348067032a079402780510a46030c3a08440819301540288ca72235030e0618ebd267a077a061c05500a2030c299819500d2019c00f801d009e079430a817b0192019c03684f500d206540f2805500a2030c29984bc81930db406440c3a67a030a064c1950429030e061806900ce5a4a061c04f018601a4033805500da13dc2aa84c510f612ba061c0c303be3af2061c19500a2013c466861511ae007c00e817b095e1b5406181fd144627a44ad80c9139912be036806709e201440278615003a02ec0ca807b09fa310c25784b91379085610a89d70b1227ba25ec05500a241ac7e9907b11824b2a238c47108d112e62c2858d138912be00d801f003a06540bd804f00a21bd41b0954e893f006c2b7925911d51266bc488dc88fb23a44774469808a04aa232c6791b1d117e2be872b326612ba220c09d2c290fb687f872e87830b9c8ab438d85ce103c4be82ef122d0b9e489892f05ce256a19ec05300a21b641db833c83fb0ebc0fe407d809e239c49e807d130d016e1c6837712fa016c49c438d946e016c4b040c981920154027896e86db1b641d592c283fb07f444b83c086b758b4433879885ff1b5402a82ff11fe21ec479857b07ee443c268933d11d50bfe2c188e485c3237c88741ef8d9e303200dc06900ce07b41c682e10036235400f801d03de236c1d583b7076a1194455817b22ea117a0f7c38d05fe0d6c2b388cf11720b84033806b00da23141b688bb09ee13740f788ab07660c1c1a7862486db006c46a857706b7006c46a88cf1172019c00e802300d601b439496cb247619b44569147061222ec1f684f706b50bfe45c82e100362354033804f00a201ac22088b507520e9c1d588ab09560db4456845f05fe0b9c350855913e10db61708441116a0eac1d488ab071a006c46a804f00a2097c1b6962b0ab21d741404441871a22e400d88d506aa11041b988ad22ea119400d88d5071a1d748ba446585c2007c00e804f00a20edc3a088ab02f61852220c355071a0b8400d88d5003e007402780510882236c1db83b5115605ec7b1845f0e8245d2220c8d106aa0e34170801b11aa007c00e844111620ecc0bd8efc88831b041c6801b11aa0de40b28efc871b22e41708391003623541b8844108ca22d41db83b311b612ac343825729020e344ef88ac88cb0ea4170444185c2007c00e91970881117e45688b900ce013c028806b09560bfc1738d2288831104468844f80a60144369834f0675110602888ab009e1854170844111b61d046244441803623544558051009e18542bc82e107221caca138c4911421c843b4809d117e2314001853f32410b8622082e1116a01a402a801f003a01b445c8465089e23444628d0508be))))) (q (q (q (ReplayFast.packedGroup 6 0x1ffc44f884515ce2ac41ad8a6f0cde096c22b800d06a2137427684e286b760e4cca951b09ba135c54e8ae5001a2b4c333835a87ab2bbc34783c1113e211433c94b503d217fc2199513001a471417b8a6f2a1e2ac21e0c0610b0a19e41139935280a0e8c1ce84ab137e2a5a1dcc0610b0a19e41c69149044e64d4a0283a3095626fc54e438d8ad2137493b408d93c62c3201dd30111124504bdd888f1086224442a86bd0726196c01d82570d06180c0d7891517b65cdc04683d50615045e08b802086f750b4170436d87120d963ae8dda86b71124207435389ae1b1c2c09942867b0cf4bcf43498a7e41ba19ec18124150cae2bf93908607134444384f30b5d0b6635c853f05b10bfe276875f22490b662bd9316801730d41818c33048231042be82d9185a002c61f86b913c611ac93980c9113617fc3018767186e4e6417f400b986a0c0c6198241188215f416c86e1228615cc5de984906e212ac005933d185e618c2b5883086131f7c5024303860609046204303861230ec16c872b060630fc61a8763113e2114bd48c370ae60c0c61f82d90dc21302184cc3b061230d46188303187e0b64195889f312e16145488b2c86570c0c61f82d90c0e30d4286885510b62114c5995132c6630bc85685772a5230dc0e5934e861330c430c846a860730d416c8c3b0d720c0c6178571267a61dc8b88579188230c43609897113e227442288432f525f8c61b4303986a0b643708c3b0e1e4f642b484dd11222224587914908d61b6c30c8c310ec6310434585a107be160c59642ffa7ca2ef2173c9e308d50b8617781f885b3021461e42d388d60e5c55b425d86aa01645a1825c856f0eec02c9058855f0164758825c855711441758d1c853b465414e4289873a5032130c39d06f5097602c92d716d908ee11d8c56842b5cfc195829e84130d2c102831883fb054c99541ef8cf20d6a0efc37707260bac978837709c907664958750819b1a4440c40c98afa4b54a2b9272818717fc05dd4b50955020e323864101f60b62030c0c913c6296a01ec24114c6297433c803d14c2018452480831122211405d85ff018502eebf5803d14c209045318a5d010622248a48a5f312e02ec1208a6314ba00f453080831112452452f955b0722625c0648a5b0cf201845248663112221140ec80cd095507660648a5b007a29841208a6314ba01845248083112221144c685ff28120762064c24114c600f45308a5d010619e40308a4911222114527838105de1e6413085ff14be097423989f281772954059c57d0255018652e80bb095600f453080831112452444888450482298c32a867900c2484c8f98a5b0d9207a4a5a8a55081617fc529869b09a663a452840618482298c03080b281770184526803d14c2020c44491490482298c1d098370d9202ea030c03d14c2020c44491490482298c0308a5b24260e44bc340618512293c01e8a61010622248a4824114c60184c2587170d9203220ecca530b0204aa01ec03d228629220e7d41b08ce53ea01ec12b04da09045318a4f007a294452e867905de63b44339149326602ee04e8a54807b29243368a4f0aee29741208a63277a293401e845d14a1020e5278083149223dc05d4083949e020c5288661039e293460885690255073e0418a5112d62964137812a8193297c2258a54810729741208a630106159c99e8579053e1afc203924d14b2227c44e88551086636c05d4083949e195460888632756020c52640c3aa1e293a05dc08514bd020e524896b14b101f6175802e80f71b3414f406d804a0bca000c001080901ae00083ea80d300041a940678002249202dc00112c50156000876a80a70004498405180022552027c00112a100c60009636804700044364021800200c200fc001010500760428b828037196415b4003aad24d6431340018036013c02a80010006131403d8067013a01ec234801b013a00742bd805b008201f200ec01b013a01ec19e88f2803701ec04e801b009e01540008003098a27bc238809d009e01540008003098a270468288c08037013c02a80010006131402889d700f6013c02a8001000613140118021003a007c39f801b013a11c4029809d009e01540008003098a02ea029c09d009e01540008003098a01a4029806d0aaa1bdc37785fb1a0a2ec44e4401b8036013c02a80010006131404e807b08d211c4892932d13410146001800100aa013c51680511476027403d846900d6030a028c003013a000403d806900aa013c03685870d0a47fc44f8827019211a40288f9108e61552028c04f00aa014400080030aae144c99e9533136503262c380c3813a01ec034806d08d2082403e401b813a01ec00d846880cf0cf4477401b80360cf403340bb9a0a12f203ec00300020154027805109ae0b842ab40678036013c02a80010006131403d82ff11dd006e035804f00aa000400184c50036019c4e9844f0ada077a033c003000201540278067145901ae02780550002000c262809d00f611c44f7857b13ad019e227875480b701ec19e890280073414033806b01760c1c0018215039e0324061801b013a01ec234800100d20154029804f00a201b4017844f00fa155401295671d4a3704827850100b63b9c6c489fc8177000c10a81cf0772076406480c30036019c00e806b00da15cc2b880bb03fa362c18884fd0a02) (q (ReplayFast.packedGroup 6 0x1b043ea80530152658c3088a6d113e2a6c56b838704be653206dc5ff0c0e52d456c40c38186219a069c45b1385032e0d881bb0949030e8a480a9155d02ee536819d155d02a60298679019612ac04e80d307220e741cb80610186036c0548a670176096cc66885905c621ac1a897c30ca24792061c09d01a60e740308227072e0e4454d860b0185034e33c91f30d920882065c09d03c1030e33c9403326a1cbc2558391073a032c13289bf27c650b205ec69b2ffe030a05dc0530cf21cac1e086c923fe47cc397984b07220e5c05e85790956299c54d826304b6114c66e82d2815319e40548061073a64dc4f0886504422b5433c8061073a1cd42bc921313c2257c57940a981520ea40ca9227003601fa054c50d03ed014e029889b0151014e05d81ef00c2027402981f6815307bc05d809d03ee0182029c0a90ece4e6435483810fa2260c9808053017607bc3648061013a17fc0ce865905de19e444f889d1146216c42288350ffe60e41e5839b0956034c0ff83cf254209462be804483ff07fc11c83ce83ff10a41e783470fca1fa43f587bd24aa1dc4cae827904a607fa069cce1296a2322054c09d01760184022809d0152027405d807f3266227c3ed87d30cb20bbc364857d08ca135c267827b00c2094425580d32f8605d44e1931515bd034e05d80612f86034c54d4251813a02ec03f84dd09ae018432c82ef04da19e439582a90736094431c82e1291a034c3ad827d06e254a454c8c472a52270a13dc0bb00c202743fc914903de07dec99804483df027411040bb873a02ec3fc81f72292278412a40bb813a08841ce867910ca02ec1ce82ef07020f2a05dc89f0fb602ec1ce8195013a014c2ff819d162a034c1a78aa903de4f7c13684732c760dea0f7c6d30676486c10583a710ba12aa05dc085033a027406a805315d6162c2ff827b053202ec0f7917b15ba082ca51427b833a034c1b68aa683ef19e43fd87f90ece45245cd939883df64dc8e8941c80a7196417787ad10ce45240fb8053326e018411381ef033a146c09f83b329f62a9a113d1ff0441014e0fb865905de1eb4433914910d621640f7827b073a0184029822724ca2a6a113c39d00c20e4433c8263044e15e439689db08d621bc18285e484f707dc32c82ef0f5a219c8a488690ece07bc4ff99350d4a1b249cc82550b0a006c030805380a6120a12ac13d15f107de32c82ef0f5a0274433914909560786c2586c900362b8a0cec65905de1b040f081ef13fe0e6c0ce84aa83c31b8413685ff03c207dc1b884051bb6387417041f78dc209b439581f70eba0b820fbc5ff0dc238740f086070bfe1b0432c82ef0cf247bc0fb840b07d647cc44f87d3108a09ec12a898488170784370836d8e560db2202c6e131f507860f0826d0e561b843ab82e10c0e17fc38e83eb09b20feea5a8b0a87d752d416941e183c209b439586e10eae0e9c17041e184da1cac370875705c245741b8826d0e561b843ab82e10c0e17fc32c8679296a2c2c26c96b3073a15e4aa58060833b196417787ad10ce4524c4b85790d8221ac4ff839d00c221641c8819d13c611ac43785e307de2a6c2c391db0781067632c82ef0d8227fc1c8839d00c21eb443391490c16625a097c53f0d721b14370850d025e0dc40ce888f10864b540f089e31b61078629f86c50a1a04bc1b8819d111e210c35c92d50bfe1c3c9f2838f03c24cd456841e18a7e1434362812f06e2067444987690ad20b64570951f03c201820cec6e127b24c04568937d160904be3878abf0d720fac675838114fa5e1c1c8812f0dd621e444187670ffe4f645688671267a1134a7b85a5081e2c4c0ce84aa825f25ac582833f025e07dc4b98b1287d71c3c370875921ca4fdc82743c187820f7e1108ae887ab0e5c12a837330a50f061208aee877348dc02d42b98ca62cc2110cae30153006c44d8767113e088425580a915da19548b98ab105720bbc5379795153a30441cb940f0ad2059492c800c8573006c44f8221095602a4576872b0eb61954422867931da1eb400685ff266a52d44f982988443006c44f87db06b619e439582a904422a741d482b9301e29bc55882e107364b743e7875c85730d6c1108a9d07520aa4395875b15620bac1cd8bd2844308841e08aec84432ac400d88a30ffe227c422867905d6034cc768a6f08ae003200dc22109560ae4c9a91f52426160435f8ae715a61a341ea8aed0772006c8a18a6e87ab0d6c15c99350af2487454e822109560f060ef8ab085730884255839b156108861ad867907660f0415c8227249a0884b8980d485730ae41ad43c186b664d4909858115ce098c56943b986b619e444f89e315ce089c90982b98af2487454e8397156102a64228ab10152003422b8a6f06b619e41dc8ad32f86133c15c43b98cf2135c15cd839156102a6422835b0cf2195c26e983914de096cbf68a6f0cde2114a8985ff09ba195c413881f05520d6c0ca867915ce4ebc5729503254623b4569858108860ae40548e0c86b71cac1dc83c1113e21141ef800d0cae137455897ff09560f541ad43df80c22ac41ce83b90782228c3ff866d08ae29bca9383712f462ac2003c3a3000d0ee657683b9001a195403085850cf21cac3ad8ab103ce0e74c9a9085113e169442285712102319457285cb010a2baa1adcaef0cf201842c282271146) (ReplayFast.packedGroup 6 0x395c801810921ca048c874813d21c616ac00c819f0bb63df209ec1fd0117395c801810921ca048c0ca81b91efa022c09e8fb102820554722843f0ac905567d8810d21ca053404581950f5204720a0d0031f620434873818d0f525be209ec12321d204248728045027716ac088d33121c5042674b81530246395c0848141037204447038fb0822352ec801810d1efa022c0ca90e91e76391409e4109842a395c801813b1e7602240888fb11c8a042409190e9032a06e47be813d81d201341e0857b0b8504ee09c86088247603482740db84da0b82065d0cf0462032c84940658292144c86f90eb083e00d402480db215e04ec4278809100620343f783fd02d6177c2f0860f092e428409180648277012487590df0a26052406d90af0a76107c09d87ef1072151cc3392ed209d04ee06d90af083e00d41fe816b0bbe17843018605092e4284a128123ac1a03a47be40db883e00d407782370ede1d94a1287790fde213c30183fc8197433c11582350472428485780cb21d5034e19390a081970554091831a81870a3c2e8976c817b1e04a4940bb8a520a7a056d6270f9a144c1fe407f8a1a11a202bc2c52de10156681858b1a310136120800795f6027400386c915c5001e57a8afb0cf2013454f82550caa18d402a84ab15f6095457a8679009a2a7c04e807f000e29c412d866b277e4f941a8937f0bfe07a4b00405595ea2bec0268a9f04aa19542498ab2809b01345388af504822bec0298ab2809b0134be78afa809b2bd409e8ab304aa195439580a90eb6227c44d97952f0e25ac422876709560e44578980709d608342ff89f306bd006e18488f680275df4056400f881a2ae2002c0130482003c002867b01a6195c00d8b19162a2af4054889f108a1a6c42384ab0bfe181c1fd401b80360134007800501a60274575897913c62c22026c09d0036034c02a89e300990156002876323fe2b8a026c89f113621143b3829327b2181c579401b801e090458b86b90026001433d80d3157e5b5c53e82c30d7219ec32b98a51122207c42296d9121e1a6c1ee85bb1609003e1208013000a110c33d80d300aa006c29d854d001e0134571807f0b0e47fc4bc82b5113e2bcc1f384aa809b16042b483ed0d4a4c5a007c709088619ec32b8afb05862bbc2bd8303001e4c5c2d785f3161a0fbc353884b0bfe1b3c9c18853104e211405d401b80aa0904009800501a6006c57d804d0af6015a026c2c315f6003c026805788962bba007c4430cf6195c2508437104a208c2ff881d0ece219c007846f04de1c6434f83dd160a09d4a818a7c809b2bec1fb8b0d009a2244137861716090136367867b0cae211434d85ff1361006e02a8005088619ec069801b0a1a161c8ff8979113e209c42284a105260fbc2ff804d00fe2bcc15a86cf270612aa026c6570b0e1b2423291ff113e21141498237088619ec41384a301d612841f8804d103e11b444d87670ad20fb4137800f0a8204ea00dc055000a112c5718581003645241c6405581a6001400982411632112c576897913c62c2a009c2410026021402a8abb162e014c3ae917514f10156009808506ca0014042801300aa1c3c12a8057017a15e479a40bd800a1c3c12a865701a619ec10883dd0c2217cc29d880a80af129c58240558ace6122009c573010a001433d80d308b6015427680bd018658ac0098dd70e1e095440583dd0422015c186871f0302141c76798c303ce55a40da83150a9e4562061c67b0026375c387825504da0bbc0618ecf2ad264f420440c38e1e0954177826d1bae52a477a833d0601004e061875d0e464dc43378b0514fa084417783dd0025030e395805301521d7444f91232e5a015a05ec055010a02f458b875d00a61c8c3378a78817b015404280bd010a0014061962b14f1030e221865712ee219c439870d0ffe2c24cca868b03fd02f61c48aa680af1c8c9b8866f0619015602b80d3000a02141b8805515761c3c22d84ed04aa375c05e859b0b26079c1a48ab0817b1c3c12a8ecf223a079c29f856110162ac40d881b50a71015e0698005010a0dc402a870f08b615e427682551bae15ec2c18ecf1562018406581fa80ab2afc02b85790b0e16345588061230a015202bcabb157e1b0422186571036119444f8057108a63ac2ff8607296a2ada02bc40d0956649c02b8a9681770ab4255401388b628fcbbb90c4800b001456e81e115be004c5708a390ea6034c22d8cc280272abc06986570cf202a444f8845002602f456c4013955e014c53680d30152227c32b88450cf21a6c2ff93af27ca2b5a002c0d30cae00145708013153602ec25583a12ab6227c42297ff155d02ee0028ae101a6195c06d80c331d5004e0028ae1017600140f08adf071619bc3708c76800b0014c0d81e115be2abc06981ef000a0eacc078a6d0cca21ac42c8061002612ac1cc81f68027004c4df820b2fa22b620fbc2ef01a6116c18084ed216100160f08adf155e034c32b8a9b03ee12acbff887110e61da43ff800500c21fcc1b98a6d2c56159c56a85b30afe02745694005955e07dc2558a9b01a6195cbff88670fae0014105839308b60edc90c8ad3008213b456a853f21ed07de34981f703ff606403041f795362abc1ca819501a6116c27681e7042e5e7a0f7c67903dd078632b808515ba2abc0f081ef84822b820f0c6b90cf2))) (q (ReplayFast.packedGroup 6 0x439429e806280cb00f400c90e500ca43a42d590e300fe105c20e808b1d7d01fe00c90e5007a019487485ab21c601fc8e185a721ce413c0048455010e125c25884b721c214cc04783ff02d6177c86f84790805023e0048fdd002e3ec40858145088d021e00b8fb100123f74b5e9483200639140cd8baa80ff00648728065001211547ee80171f62042c0ca806f0f3e1e4cb8c4071886a021a032c01921ca019420b84270b3a438a032c07f21c20194871904f038249f407b801921ca00247ee8513002e3ec40a280372006023c79d8071013210e48758929015e032a04cc071002e3ec40048fdd010e042c0a2804902fa046a043c2250196057c00f4065803243940048fdd096a413c0e094830b3a3cec21a843d00c901fe827807f097e03dcb4b81c1132661d4b0e8f3b2896400c04c8087085e1672043c03d003200247ee80171f62042c0a2804921c616b40388531054a121406885cf0baa021c08d407180123f7400b8fb1028a437c23180bc807b006487280091fba00f403184550a264384038807fa09e005c7d896971326034a038c0630032002422a904f1efa3f74038807f00c700247ee80171f62042c0a282c1026100f601e80091fba005c5f78fb0807b006487280091fba005c7d8810b028a012428684550a26438408e879700c65914b05803d21c5018e0048fdd002e3ec40858145023a1e6c419801921ca144c87084550a1a018c2a486e1209e511c06b90cf30ce08ac13f90a081af065404490eb015f08dca3990ae811300247ee84330bd63df4038c1a329ca437200cc0171f6200247ee8019032a141200cd04f2ce20064874807121c600247ee80171f62042c0a28f7d303a12748278161232a3cec0a09668803302bc8279003011201c487180171f62058406b80192976391206bc0091fba005c7d8810b028a01240ca819703323df486e95ed037e1bcc4848f3b1c8a12fc01790cf01e2438411a8eb8815f49f482740898552413c04480091fba005c7d8810b028a02bc7be81e7032a06dc80181412c1102be0e096708113022482740ad806e4f02044c07121c6039c076980903823df2038d6df209d006600b8fb10012511c7ee4017a09e044400c904f00123f7400b900300e2039c08180f701fa00bc7be8f3b032e02b48728149084e02bc24b849b21c24dfc86f80890f3e1e8c3be878b018a58f417296088113005c8018071209e03dc7be80ad21ca00247ee8149011102be0048a411fb902b600b9003209e01c407b80fd11523cec7be84cf003200247ee84ff09fa437c51f90e729ba061424b849b054e43841e896648113043c0cb812c810f08cc8754071abc2413a00bd04f24fa01c4873904f0032056400490e90b52021c00b84551712079407b981c802f413c04380891e7643a403890e700123f7427f90df0842005cb388f7c811303f404a408780e2439c87485a900320112038d04f003213f48728071036e01142d590e880e313f400480710ab21152038d04f0a02437c7218f3b08c600642b8800c8033413c0f3904f00e2021c00c85030aba3cec0048fdd21ca052486f850d036e06cc8748f7d022203a42d5849d015d01c604390df0032439421180091fba400c03890e901ae0064872807121d204ec827407180e20b1c8704071a006021c86f83d300123f74087801921ca108c0a4850d209e043403795a7015a1e7c3d187a70ef2204c419807107c205ac2a3845b0c06125c26890eb21c60414c4d4019857e413c044900300323df407b81b33011006627e90e7010e437c08490e308c243a4286849d2c6600648704109a662413a044c4fd3181021e27f85010012021c8b8821c810f021c79d90e50a1a413c084813d024602240a890028113413c0048fdd02b2043c044806f0f461e2c995904f02b207040e18f7d21ba03a4453964d056642848578103047a3174216843521c2592c871413da09e04ac28081b721ce400c0c2804c821343940048fdd032a04f40a99003032e04247be4153806a00247ee8149209e01240a890e31b4203c45c5802f019608bc1899092827b413c086900302a2048e28085ac821b413c0048fdd032a065cb6780f71ef904269af904e810f4394043810d02121434827815900123f7405c9003036e4652086d04f0a0205642d6932b0b3e174a084d04f01fa0654b674087884e5604871403d8b7e437a00cc525053d0026827812321d204f4871803d001212742e68f7c801300f4233803d0012400c09e90e3024643a400c850d032a06e47be80ed28ca1e243c788010fee163c873850121be59cc17d90e0807b0424872813d21c6048c8748fb1029a00f47be80ed093a021c0ca81b120060434a3281419c261e22043c13d21c6048c874803d1efa1274043403d807a3ec419c814101a739148014087821243947d8814d027a438c213815303c64a4407b80fd005e3df479d808721ba0acc2eb82350452034c8674087805e0c8c19690a114ea0ac42eb403d8212006428690e5027a438c213812321d216ac7d8803d0b46400a01ec109024604f48728fb1029a438c21390e90b5600642868153036200f48ca8f3b02821724043414183622214bb98cae810f04f487180f1021243940a68037084e048c87485ab003214347ad8f7d010e06a4b3c90dd21be0c8c0658774827b07f409f8018811712c487040198116) (q (ReplayFast.packedGroup 6 0x15cc2b3801101a62d7404185790af6031c07f8b5e81a715cc2b88b5b0ace00442cb807b018f04ac26e8b6b16d21d7c58780d2810704ac2b88b5b09ba15cc5b5801116ba020c5b482ff05b2164c5af408380f60046013808316ce2db4095875b018e2dac030856d002231f45af940b16d1009e04285730eba009a041c085010500465b5993311361d9c4c593ab16c60184135801081072d9c0958b6d16d2039c5b580e90ace15c40418b5b16be1374587861916c903a65b480e716d61ae4095845316ce2db48b8855f16be02c42bc87cb32b215a45b1937d16b5039e3ae8b6908a62d9c5b68573226a45c49b88579016265645b140d581aa4cf206bc56d00c10356012806081a74e6c5b240838a1a02c40958b690d721b14041405980b209745ac40d187320e9469840cb9c4a38bc0c4800881874af426f8028817b43546e690d6815f055c9ba829e80df0214be380af04be0a7c1b380bd07520c6c1c886bf054619448a18d7d2a6a1d5c004802f0786079c061875706aa421420080cb1a6a63fc4f1806e819742148fa858511361d9c2af84fd20fa01341af8e531a2e1b8c48040c396da2d8c5b384bb16d102f612f8367075202bc18d825f053e0d9cbe391431afa35eca9a89e306621d5c30f802f1fb6436405e8c031a3902f686b96cf2e3603dc6cd84c921a63dec86c849d034a1a645c040b98706002205bc2992b4a00a2057c25f05fa0d9a047d0530bea415a045c0f92ee64d8a044c755001101fe04c8089061a4cf40268a77011e29f4045859114da01fc2258a78811f023c0c0933c811f022453b804d01320c3499e824114fa022c2c8940b14da01fc53c408b811229dc026824114fa02641868a6f3266227442185b7010a29e2044c089011602140474099880e5412047d52904821d54004933d0af215c4047809916320e0455f4099853e1afc3aa800900a6493444f8ab500a619e448c8aba81170224120808509f209042b88371009a4cf42bc844d0eaa536404e89e30116187c14c96af210d022e1e0808b16322c1458b930126c216da045c6590cf2022c04c40ad8da61d72045c67906b60354c99889d1086022c2db8b1481332c0cb598b00811f01acc8f4089809a090499e857116260224166917100c22ba4364809906e202b4552952b011e2bfc035937c811f2c4c2bc808f0d0e19fc2558a73143d02b6589925902ca4cf42bc939481330904a9480990eb6002204ccb1107022ae2044c09d15b60904589925902ca4cf422685710b4a2ba450796af02ea05cc0b781c9154a0224281806907ca0dc4010861b0956141c188821a811f2c4c0458b1081134964120933d0b4a05d45528b1302ca15e4044817f1621022e32f8ed481134cb4239875c810f02a43ef8c10810715f49c785b080ff1d8c8fb97a880d71134035855326a101c6175984e804f01c4391863b2c561c9c0428027076a1b641808749005e0094007402780e258ac3938027004a01fc1d980818602003c017407fac564d1c3938027004a021c003807129ca0e249b8809d2d6e420403f8ea50ffa398a03fc3e32b2e316a037c61f210d009e038962b00fe01bc1d9802680df0c04212802f001e14642b5912f0afa0274037407f80e24d1cb15802707660c040b6802e804f079c9a3809d00fe009a038c7230c761c9c9a3962b010a0204b868083010e009403881e7013a01fa043cacd155a2b2c535819d15a1020e0438e2701061c8c31f855f0112166400240898e4e0e24b158ab916262a9453b83d50b322b6a043c08301024dc4b1580850e46190431d872707124d1c0f38061013a01fc12089e3010e2ae4589826120b1021e30f84dd05324414893805925020f1c16e4083810201c42b5926a81030214391863f0e4e0204026400f89561034209800e80ff34a449694c680e31c9c9a387230c7618fc0388085004a34a4a63892d1d1610ec96894f080e31c8c31f96ae807b0edc01e406f81ea1042032c6bb1055018e39582ae80bb0714657404f916e382a01ed4c9037a334201bd5552ee639e2019d901162d00660278564802f12dc167808306810026827803301ce00dc7be80ed01d203ac8718f3b215e002400b93591d21005e23d8295050a0b6a004c037003200247ee801700fe3ec201bc03300ba006487280091fba005c7d8810b006e106417c9663200606540e090e908aa01bc3cf87932df2439c24090e30b5602e201bc01900123f7400b8fb1285211540f381950366400c7228baa806700247ee80171f62042c0a2811f003243940048fdd00c6144c870850d007a019487185ab21d2109c00b8fb1028a00dc024879724aa01c48678575045608d411c9093214242bc87581f30be2354c01980c323760af4152407180123f7402480171f6200dc0a2801921ca019487184270f2e49543c8879d00c6144c870850d007a16ac874904f25da00bc11b90eb011257d2032c065003200247ee80171f6201c403fc455303a14aa038d04f00e23bb4870407180fe006487280091fba005c7d8810b028a012420e80ad209e041403890df09da116c05b407f801200648728fdd010e43842898497002e3ec403f904f020a042c0a28049015a01c486f844702d5021e24b80651efa00f400c90e500123f7400b8fb1021610bc25690e908aa60742d3806f21ce1e8c3c59669297a3cea03fc03d0032) (ReplayFast.packedGroup 6 0x2a8202fc00500be18641ef405f809a15a407f402780be159cc1191030ab202140149259004d017e05c8b13090e2a9410d805f076612ac55c8493141e083a02fc0b91626121c552809d07be1b24399889b0ece05442cc805f009a2c4c364821b15720ddc4bf93010ad22bfc04c8aca82a3440c083c08504f102e62cd83b72ac2620c2a7973315b60f0420a8b0680e301b455d82eb095501b603682eb00e2041c1638279042e195405c825f02a234d41af81e70ada099c840802524cd05463b080252f8d02e610b8ca303d60d7a036c06d020d01c6083807100db01b40fb827901723132036c38704f231340058151192a01b41af415183ee0e5c34486c9013a0492038c151020e01c415a827900120094a644151820e462c1758ca3056a34d41658216824b2bac092804502a2049410f82632a3e360210fc151303604920a8c1250462331c022837d043e31bc167888904ae36e4ab081511b01095e12b83a10d0e1cc20a8c125008a0544131cdb90b020b4a10fc125008a087c12082d2843f04946638231008a15b42bc979f1b7216046c082631b5e19fc363897f1a1104961af8b8f046215b410f8c6f024a36042c18283198e0df4648802885072e3c10f8c6f024a36042c18283075e0b9a141c2d511360b7416d421f971e08c42b6821e83d721840f5421f80520a0c6844125971e0b8409285792ede087c6dc412585ca0b840928db905cf1b649f9802522b90496118835f0ada0b94170872b2f0e0b540928c0685cb0e9c170cb8f198e0b841ec8db885c308c4446835e85bb08c4684838315d50b6e3b38231260236a49be8dab00190b565c78db924e6501416a8dae85a736e416e8cc705a622248a482da85bb08c42b682dd11361d9c9d594531b5225ac60342dd9b720b6e93989e31b5d0b564df8c6e85a72bac167c2310ada0df4a2993ab2842301c6d4918100190b1e0278028820f09e41fc407187625e1a019c20d157e0dc40758285070229f44b5825f06ce00cc1d384aa80672c4c01982e3160a09ec58b8abf041a0aa4038867d2e06478c18383dd1caa5c24083856705da123456842c5962e083435c918112d64f9456882850bfe453c447884325aa0132161c601136a47e413742c199620626042818919661ae41208cb705822d1c04e800d058632a402282cd0ace1f2a161c09d001a090465b91ff113e216cc6382e6858332cc0c486b9048232dc3608cad0b0a201c2b68a98857f15b4840427d89b65e1a097c20d025e2c5a0fcc27d03f106960d28f64827b04f41c1837504510a76797904c823f4a4414e4027804e047a058c02701610226013808881cf009c07340cd804e033215ec0270a5d0ad6013841a848f009c12341a1804e0682121c02704850ace0138b788563009c3f142af804e60ea156c0271db10a9e0138a44854b009c7044295804e1cf2149c02705850a3e013852c850b009c92e427f804e522213ec027179909ee013875884f3009c3af4275804e370a139c0271a4109ae013838e84bb009c67b4255804e2e42129c02718e109260138cbe847b009c5c24239804e2d0211bc027162908ce0138d728463009c6db422f804e2eda115c0271ba108a60138cc8844f009c53d4225804e2aa2110c027157908760138ace8437009c5884217804e34ca10ac0271bb108460138bba841b009c58c41ff804e334a0fec02716ad07ee0138bac83ef009c64941ef804e37ea0f2c0271ab1078e0138bb283c3009c6dd41c9804e342a0e1c0271b6507060138de2837f009c6cc41b9804e323a0dbc0271a6d06ce0138d768347009c6fc419f804e34ba0cec02719c9066e0138dec8333009c51a4197804e35020c6c0271add06260138cb4830b009c6b44181804e2fd20bfc027165105f60138c1282e7009c339416f804e2e9a0b6c0271ac105860138b0282af1424030413581e60654233813506350556191973f0635054e0138bd882a3009cbfb41499582001456d4141804e05046ec857f1b75050601385850b16368a069c02701a504f60138c9906fa342a00bc01705a904ee2b598e4804f090401340a7814e00a2098c5511ae904b631b8f1880c701841cc84aa80b3018c02c412383ae5e1a035c57100d5035e012908480ab01542bf85851a1903560028aac80fb0c0403e40a7800a2b32027c041009e2edc1af80a71772035c0308383131602745c740a7809e2edc1af80d706be029c5c184d7009e1d7c1798579176e19544f5838300c1029e1af804f0ebe165c179404f809e450c593804105de0d7c06a8b7709ba1d74017862125024a4483b404f80c201048a18b2705de0d7c06a8b7709ba0dfc2b580a703ce18744108491167e2e0c6eb80250d263b1c02792811e29035606a952881a72f64069411f96222c4c1078ede823b42140d38fd682371954139411188ce0c72087c6470c760d1415140eda0e603b47b6410d82c61bf4b4040b5828e02d2085c57d0b023182084c57d32d9040e2b6939111162f9207fc57d0a7e333207ec5591c1503d60d881d481e35bf404b80df0a6503ae12489a481d30be462440e78eb22f6400440d3871e0022063c07f15a100e601c8c48816301fc53d856914d5020e2338a188083004403d801107ae00445b3804116be2da4041932716ba04ac05884d70b722d8c9be8b5b09da446c2b5806081072d9c2b88b5b0256)))) (q (q (ReplayFast.packedGroup 6 0xf6c23f802106ce033c168806f04d2080c0b94001812e044c0bd805709fa4d7c015837105f201e401a808f011601bc0d081a722ba0002045c09702260dc4045817a806b025c089817b06e200d48ae96f0806b025c0898371006a05ea03cc057012e4d7c27e811302f60dc417c80cf00de0a7c36c82ad02d2382a02bd35f06e20be46108097022605ec2af84532ee64d5a015d35f08ce0be40158f10806b01bc156402b85f2119c6aa8097022605ec7e98371031e3f4427e855b1f9e00ac1898fbf267a140413b80351f9a05742d58bed274e033c0374035812e05ec693848901be12dc8ae83cd064209a2015c46705f235540c78fd109fa3f3c04b8113006a05ec7e98dff00ae03ec693848901be1404078826506a2125c6f48fcb1e5a3f2423f841d001a05aca6880a50fde00ac3b24057831e3f4427e8fcf1fa63f342d5933d0a02057407f402b85f23554819805704590006af6802b1a2a01e407d80f9022a04d49ab80b106ce00dc32380008163552403780b102420c4c37a90571dc22afa090c0b104e22efc5f483a520ad045668a80f900ef02c4020402b805604d482b804100b202c4aa49296805701dcaf6935717ae044c01586f5004d00ae01586df12be18aa03bd5ed00ba04d423381568003025c08a81c52aaa0004a0f80772ee64b12033cd2900ce531a08ec11d08a63ca208ec12d0c19042604e834f27ed03fe678805103c903860d1819f073606e206ac1531afa1592064c279005d031e1208210816f001c0bf40b1816e0ef40588008816f02dc1de83bf016200ba05cc329053d02de82c83bd016311dc13c408d80a20022043c279076a073a03dc3970081007611e812b00f62e0400e8b7b04822e1c2d287cb267a15a45b7401d970201ec00e812b047a021c2c9933d2ede2dbc0fa8b330ad224740204087847a2e045c3844b170637545bf8015008101ee5c0801d047a1ae45c1844b16f61af45bf896b163a04ac030856d070a262c03d401d808200741208b8680f701ec5c3401d97022d241cb823d00a2136400e405f823a4162003c29f04820144043826b011a029c1ce824103ce001c0b280ad0fcd001e0f386bf011a029c1ce8051000e49642c2873311361d9c042805f01622772053c29f0da601440468241053e079c0438c1514fa09ec01290850afe027460540878da60222003c09d011a090460a839d00a230042c58169181e00240c58567000e079c9c682a5010d0236046824116550236395812b16562c94046857d013a2c7a046c6790caa0144b598085164d01460428383011a01444b580b7160202e48c58061014e492444f884506e25dcc4f184ab15fa5f2457f40b786e20e0c04680510172029c8c580612492196c4b5889f108a031cbb989e3095602dcc0340c786e20e0c04680510172029c8c5806124925e240bb83b90052364c36e8b0681730dc4bc4817707721b64042827b006600bc58982eb2f2a12aa053c383013a0f7a028c383011a0e041b88051014e316403081e70172027453740b9855e0e041c18a7d06e2143436480690a7602c466f40a7855e0e041c1808d00a229f42b3829f0d7e02740428383070229bc2be8a790d724e3c9c8405186e20142046c383001d009e01383c0810f065465d80832c72312202fc72b04f6009413340478caa194c0b040438d76180c064403b8526031a013c241001e017c1108abf004e12ac01d8a1114d100ee120800f157e00ec2be804c8077009c255805f001e08841208abf0d9226a444d876700764eac55a804d00861f2c55c4043840e003c110805f0d561ae40238abb06e24ff201dc567001e009c255805f0442090455f86c91352227442185370a1a01342b48aad22fa460499e816524fa2ad48b4837100d202144f1853b15762adc30186e6804f003c1208abf044201340b48ab9004e034cc99869508a60bdc50b889b155a2ad43b3826e804f003c55c8241157e2abc06a807f23fe227c42d98e9156e25c49e397a51569003e120804d010a09ec0698005046e083410d80a9113e22744228843013a0f042db816127ca17fca89918104390016026802700be00140ef84aa800b00ec002985103ce003c1b1805f06ee09e400482f330de375c2cb83c120fa14fc053403b80f6001632a800f00be0ddc0ef84ab04b600ec002839709b2021c0548569113604c43b39301158e19ac2ec93e506a22b242ff835302910016568800508a63bdc58282c3011900ee02f81df09560274007835900be0f040848085025e637c0214027810a00a4120805f06ee09ec04e83c1007602e4030812f072e13642be80268173065460e938c8077017c1bb8241011202741e0853f007612ac13d86b9001e0ecc03081e70afe379c83e90850ad216944f1835908a61ab4565892d01c227b201dc05f06ee1ae4007826d013a0f044f180b900760b149f282570bfe048201dc37731c608fc46c8b0500762c3205cc377267a647c92c857902ca46445d29198801f054407f826b00be0ddc05c84ab001e0c04855415182d2034a07fc0d302d2075c06940b984d6017cc28806103ce0a3a02fc05f00990196980936100c9017e02f82411555017e552805f010a2a9a02fc05f031202e403f405f844a017c26e856907e502e636080ff154a226c3b382250d725fec1b880b881ff2a9410998968173089432a91811662) (q (ReplayFast.packedGroup 6 0xac13e81e680575e24015805b0ab200ca02dc02b070e097cbc48367019e477c00e805b0ab20a0202dc3230a420c6a015c3870056016c075977323c650bc71880670099016e015803384be0e1c1b3806f2ee6477c04e95ed003a0554140402b870e0824bb980050482097c1b3839112d65e24019802f00e201f4048817700b61b7430f802a80fb00bc1518e310ca212ac1758abf09962ad2019d7730af20014004824105c6478c71884ab008e00cc33e8735113e211434e89e3053100b6016903e80f719dc303811a80f3135c26e8d8506b20032039c07304f204940f782b50afa035c044407380e609e403c81e1050a14fc044907d004a0b7c99e81b32c6a137483b407984f219e43608079027a08a41cb905923e60ecc451980304a501e6360857d326614fc84288a12d7e00943b484d70012639c1ba8567059a0922039c27901a607240db82170afa64cc29f889f32b2211413993e50bfe544c04c825c80c303bc791404181e6077400e402d828e02847e94017887a03ec00b84f68053006c0d48f5680170074016804100c205a41d48301005e002c01482e917a101861d9801c809f089c0298220808300b41aa8150805b0edc00ec01d005a0184120812b03ce05a415f401d813a0904027801d169601040958061005a2d642be8103010a2d5200ec041005a0144120801d070e019200ec02d008201442b380b7289e22543ff88930f66224442286630256018400282ef02d2092c06d8431079e00bc1c88265003a0cfc310836f283e05942ac8191023208640e99761026d013e020802d00c204ac2b6809d048202144f18005005a01443c6804f111e1ae403988431726050c96a40778db202b2039c051072e1362035c4dd13d500b604e806100d622843b48255018e021411789e303f601cc09580430a7e05bc01682b30b6101ae0638085045e1b0403581fd00e649cc39781fb0d0e26fc11c406b80e6031c042822f0d8201aa039c2550166031a035c07b0e6501960b4800880af109c2159126806b05d4aa5802506d100ae155908680530aa403e401b834e0692008c0512c5d001604e802b000a341c0288011171a006c92c800d1b3e15a4a10888911261da45518d7f08a6454cc5585631b6a49d43e38cc4803700ac6cf8011171a090457481e71b6a05a41338559057d0046683802b0022331400780450ada09044f1829f1b6a53cc35f89ae802305d40149222800b00ac002801129ee606ca8f8169003601440048029b03605a40ba921d2316056ca1680250101006e0158cf31a2633f40ad806a802300441208d31157200ac022810113c602142b6845f0f0a00a2008c24100560144007804513c6021414f8a1f0ada05a401486bf01a6040c29f857d00ca642443f40058482006c015801100a200145da8ce7072a003c0b380351bca02646b8856f140e0aec4448893112a029c8a087b30ffe19acc0a83ad0796093c05182e3232500d601580850052278c6f780650a7e374a002c02b000a00ac02880350b16492444d87672602281c039809902e232c201ac2610d9200ac0288b5313c62ea4416867f174625fc04c856f16e9006e015801106aa1004042802900360184081812a8037021413c802b00220144004802906aa100401a801b070e015a01ac085005200ac58981031ba500460088169006a33cc2b88d1300562ae40f382be806b344c698858b005619842b48077010a00a435c8edf05b200d40688cfd29e60bc4625407780560a2476f8085005101ce0158cd91b922e8a035c2d90051015e015800717c500d60158713242e22241d1914903a100b6035937c805702740e1802d005600d40f1956104a2068a01ac02b038615fc115402b810a0a7c0168453038600a43628279006a06740cf821b06ea00ac0b281990db21b740d1819b048e0e5ca13822306f2034c6e3889d1136215442d81b904da0d6477b86ab108645cc0c681c1056206bc1ae98cf32ca09641fa830a806b00ac0b2819f03860d540bc817702ea10040f1803503720e6402b83ab03461b2418b889f113a228442d88430f7206ac042802904f207e402d896b0dba0704158819b32ca1aec9904057833e00ac0ba81e3006a06e41cc808504f24e3201ac02b02ea078c016819f074e021413c80cd03460e749c6402d838606fc12081a30b0e1b24016802b02ca067c0ba81e3073a1354c5d81b91142228c4df83a72ee61ee43ff819b06e206b40d589330182049c105833505ae0cfc17183c4805b06fc016819d005605940cf81c3043601141ba857b1c42068c364861b0d0a47fc6e381b9113a1acc01a8835010a0af428b402d833a06fc015819f0386078c2c48395043600b41ba8057037200d4b9282410336068c36598bb3116227c44e86b310b620d404288af0a2e00a4372914a80af0dd43db402b805609040d1402b8056114c115805703c61cac0b4821b03ce099c7fd81670ac6090c0ce4057a8f200ae0df86850386161c364802b0e6e22843b4822b043604ec02b402b8e56067c1cb802a80af49640c6403583860fbc1fb81e9033500ae070942d03390086039823b06390006233837126be000401080f300ee03cc1b880f906d60a52010c001004203e41648d4301b9005e23f801680430be41b88001248e0352000c05706e20be404b811302f6156c0008d270912037c28082650682) (ReplayFast.packedGroup 6 0x474c671855b004e0c741a6801308ea032403080331c163c8c267907d1f52405c0a680b92046012c49a81f10cee0bd434d4033821a596402340138cea043c1718ea1099e004c7054027800a008c004826b001e532404280170016474c671855b06e201cc2b6878d1122211432a830f0516081410380c9050e19d40138e0b02963c8c267907d20861a6c11a842b0dca0d1c09287e91316290c4d640278cea00140648023280e011c14f89e3099e01d42fe869b321e0aaa005c085006a059408c80050046003ca64800906e2005c01380331a52159c04e807300161e3201ac023001e021400b80271df21592019c1cb06ad008e7108168803f60f41534019a43a003e00480850049002e6508892801300140058009063e0c6c122834d2836494413c801701a6081c007935900464abc0189729020a032a007c0e31d4a03f46e0400b80120c7c18d941b02120014928827901a6038c6df8207051a52bc4f64009810a0014928800b04f2005c004809d04820a1415a813d18f601ca005c005003219048ef935902b255a400f80f723962f9c998800b001e05a413c9811250a0edc4d594fa801f472c9ac9569006200f4042806501ce5efc9a98629001e06d407a401982b24cc401a8319006606f40d881bb02720da401b801901a500de0b4807703b20cda01ac005001705649ac95690062472c1a78f2b032a09e4005803501a500ce0198169076e3342019c1950632001401991cb26b255a4018801f007a019401b800b036a4d4c00780851b3500de01b81d527f6034a019c20103e6002c19a402f800a00bc0618e3d013e363428880b4801b00cc2bc8025001a00e40028c7d056a0222006c00d007300941428088801b009404e800d027a0222006c017006602740068343000900362bc82c10466003429f8039003a00142cc8a01032d00e61d1832b2306509a019c0170ad615b41608233036602744f1800d030a15f4021927302da227c450885b0f7200cc0128049032e166400e8167074617140d58181024e081c9a9803902be047a024d8c7000900ce0c2800d0afa49cc44f885b046614fc2b3855f08a644e40cb88af2d9a139c2ff93f70fb1005e00a809d08d100560ca81e7032a00542338279002e00940168dc0802f09e40ca8015005201740944015848209ec00a8195006601340f3802906be0a045eb9663019e044c14f8f23005e338c7d48fd700e205140248e1505fa1e5c8218235135a001420b8613210e093400b949d0c4e17b482d404d832a09040f38039804a1d740168038806706540f38241006609ec02f4033832a00943ae8e2d005b156401d4015848216d499e801503fe085400e83a302ce0d7c3608579004a1ccc44d9173277205f48c082750572001200ac01519aa0df499e802501110056002835f0d821d7432a8679002a00740e6809d013215c46608ccb1e26327a00ac04501a61b7c09f9181002a0df42ca8009039614d200acc9b002a332a013ce0b09fa531a00dc1691891004e009810909fa4fdc016831a8027009c0ca801b009a15c412084cf04f600cc02784fd02ea13ec83280d3210a3ea4791826d08c60b042828fd7038e071429380bb20b228b47b884c519f20e4c009404f8066090413d8ffb000e13f497a4033804e01342b880330ae2524404e82de80671594b31809503b6551429482de804f0134120857103ce006c00e827b210a001404e80268037013412084cf09fa001c027801b0b6a00a404e82df09c2025437a811d088a058c18d401b809a006c0148045005b072c002401b8482013402785b5003a006c1b0827b015e017a00dc01d0ab6133c120804d009e13ec245809d13c60a7cb1d82df16a2025408e8f2920c64d1400d80ed1e420bf4197802d08c600ca027c09d27ed0136120855909fa001c012804d004a3b6a026c1090635011e4f680048073001c01c801c807738c44c08a3c804f13742bf800c801f22640c18e2e800f001404e8027000e0ea4003809d004e041c00792650101003e04e802704be4754003c241020e0074003820d04420e749c6809d004e0904003820d044202a444f8845001e013c083896b008e00ec255876d300d00ee04e807a800f0274120804d000e0d6c5774007809a007404e8027020e15fc01d80513232226c3b3800700a64eac55a896b074e0202029c04d00a2001c04e80270ad22ab403f80850055001e083800680a300ec026801d0afe079c32a809d004e09040838abf00a2023484283612c2a49642b3806b15a100ee026801d0afe079c04e80270482041c0298abf271a4214031942d010a1564015803b24d5014e04e80272f0e013400e857f020e027401386790caa020402d915d00a60dc44c596b3010a01fc13f400f8442013c015800e80f70e9c0134007800e023202dc05b14d101c614f8325063901be4c0802b2d69004632a801111124504448884500a201ec23598150c661a6c2ff86113219001e0078053070e001a033c195010603a465d401b8036553a02dc007044d00ce8318a4b015641aa014c5650052079c01984530c8a18fcc3e801d0082185417c8e3301360b4402d8067285605a2033c4590c9a18fc13582a12e5e0c5408b405b853a491c9fd8152806700746af802988a61164322864d003a0a7c050833324e203940f380be803700a400d8fc6805700ac091827a8057))) (q (ReplayFast.packedGroup 4 0x1400483bb039e01640148579003a0a1415a809d027a002c0c3942711421da419580148017001400480030776073c02c827b20090026005869500060014a16800900520e7c042800c8017000c0028009026600a2004c087241500160428279000a0214015826d000600740f38025002e00a41338165013a42142bf8125053e1b6436e82b71a1a050403c801080070064042800b001209ac01380930012002c013801f04d6001414f86dd00064f9404e9359128a004cab48023001e53240648031061e00bc4a789b717420d640368021055622940da8ec4805f065405e8e5d036a06c40174031863a347c95783e905fa0ca4087810501ee38f49fc8d5b0992137c6c68511021631ca013c00500160a7c36e8003013a4d644a280132ad2008c0078009062a0c440ac933103da472c01880bd09be38bc07b80c9145636746c68f8f224e053c02b80c50dca576a009c023008a502c00b400b813a0024135800f0046532404280170026002c153800500e615b41b8878d11261ecc44a87ff01460a5c14d829101920d2c19f8085000a008c007800904d609b41b8819302ca009c8118321064e0102013d017120a51542ef87bb22b21ddc30f8877210e0f2463a401380120dc404280170046003ca64800500e615b43c68891108a1954005826b04da) (q (ReplayFast.packedGroup 3 0x146df8a3d0ae25d42004c00303ce001400e8085004a00a413c82a50482017c04e9085283e00fc02a862101b10006042800500020c441358003062a044469f81e7003a009413d8029054a017a000c00303ce001400e8085000209e46c580d32c7250cc233801a8003090404280090016156413c800308ce079c00e808900020a02005c00303ce002c04e8068801709e400181e72e4e00ea004c0850006079c00484fd053e0274120807705be02240378a1a8013000c0f3801d04f213f40334005810a000c0f382410012001400e802b011209ec00b8285005a099a004c241000a496c002800900060eec0e780890006) (ReplayFast.packedGroup 0 0x380850012000400181e7000a09e46e0400584f20024000800303ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40462 : (runProg 6 (evenMask 217) (s40462,get4 s40462 0) p40462).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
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
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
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
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h64 h78 h90 h91 h96 h106 h109 h112 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s40462 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,Z7356,(R u1 Z5 1)⟩,⟨(R u90 Z895 90),(R Z4668 u112 112),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1796,(R Z5158 u112 112),Z1796,Z1796⟩,⟨Z2667,Z5962,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z173 68),Z3863,(R (R Z7485 u16 16) u64 64),(R u68 Z173 68)⟩,⟨Z1103,(R (R Z4771 u78 78) u96 96),Z1103,Z1103⟩,⟨Z1965,(R Z5299 u120 120),Z1965,Z1965⟩,⟨(R u53 Z2818 53),(R Z6334 u16 16),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4106 u120 120),(R Z7793 u64 64),(R u68 Z373 68)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z4891 u78 78),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u106 Z2180 106),(R Z5607 u96 96),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R Z3100 u122 122),(R Z6698 u64 64),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨Z659,Z4414,Z659,Z659⟩,⟨Z1515,(R Z5008 u120 120),Z1515,Z1515⟩,⟨Z2409,Z5722,Z2409,Z2409⟩,⟨Z3376,Z7006,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3677,(R Z7421 u16 16),(R u65 Z26 65)⟩,⟨(R u91 Z961 91),(R Z4695 u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u4 Z1831 4),(R Z5183 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2714 u120 120),(R Z6026 u64 64),(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨Z225,Z3885,(R Z7596 u64 64),Z225⟩,⟨Z1125,(R Z4820 u78 78),Z1125,Z1125⟩,⟨Z1998,(R (R Z5517 u96 96) u120 120),Z1998,Z1998⟩,⟨(R Z2884 u64 64),Z6402,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R (R Z466 u26 26) u42 42),(R Z4164 u112 112),Z7837,(R (R Z466 u26 26) u42 42)⟩,⟨(R u91 Z1372 91),(R Z4914 u112 112),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2221,(R Z5641 u96 96),Z2221,Z2221⟩,⟨Z3200,(R Z6790 u16 16),Z3200,Z3200⟩⟩,⟨⟨Z721,Z4472,Z721,Z721⟩,⟨Z1568,Z5042,Z1568,Z1568⟩,⟨Z2446,(R Z5799 u112 112),Z2446,Z2446⟩,⟨Z3425,(R Z7072 u16 16),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3732,(R Z7442 u16 16),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1006 68),Z4726,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1871,Z5234,Z1871,Z1871⟩,⟨(R u117 Z2741 117),(R Z6110 u16 16),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z281,(R (R Z4022 u78 78) u112 112),Z7674,Z281⟩,⟨Z1158,(R Z4838 u78 78),Z1158,Z1158⟩,⟨Z2023,(R Z5552 u112 112),Z2023,Z2023⟩,⟨(R u57 Z3000 57),Z6502,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z541,Z4208,Z541,Z541⟩,⟨Z1412,Z4935,Z1412,Z1412⟩,⟨Z2249,Z5661,Z2249,Z2249⟩,⟨Z3247,Z6853,Z3247,Z3247⟩⟩,⟨⟨Z740,Z4520,Z740,Z740⟩,⟨Z1611,Z5061,Z1611,Z1611⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5840 u112 112),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3493,(R Z7190 u16 16),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3803,(R Z7464 u16 16),(R u4 Z156 4)⟩,⟨(R u117 Z1059 117),(R Z4749 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1935,Z5259,Z1935,Z1935⟩,⟨(R u53 Z2761 53),Z6222,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z330,Z4056,(R Z7753 u64 64),Z330⟩,⟨Z1181,(R Z4858 u78 78),Z1181,Z1181⟩,⟨Z2050,Z5580,Z2050,Z2050⟩,⟨Z3052,Z6634,Z3052,Z3052⟩⟩,⟨⟨(R u68 Z590 68),Z4248,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1476,(R (R Z4984 u96 96) u112 112),Z1476,Z1476⟩,⟨(R (R u109 (R Z2344 u105 105) 109) u125 125),Z5696,(R (R u109 (R Z2344 u105 105) 109) u125 125),(R (R u109 (R Z2344 u105 105) 109) u125 125)⟩,⟨Z3317,(R Z6934 u16 16),Z3317,Z3317⟩⟩,⟨⟨Z757,Z4600,Z757,Z757⟩,⟨(R Z1736 u42 42),(R Z5121 u96 96),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2623,(R Z5857 u120 120),Z2623,Z2623⟩,⟨Z3547,Z7275,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3637,(R Z7387 u64 64),(R u1 Z11 1)⟩,⟨Z913,(R Z4672 u112 112),Z913,Z913⟩,⟨Z1805,Z5163,Z1805,Z1805⟩,⟨Z2672,Z5978,Z2672,Z2672⟩⟩,⟨⟨(R u1 Z180 1),Z3873,(R Z7500 u64 64),(R u1 Z180 1)⟩,⟨Z1110,(R (R Z4777 u78 78) u112 112),Z1110,Z1110⟩,⟨Z1969,Z5304,Z1969,Z1969⟩,⟨(R u53 Z2822 53),Z6350,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z387,Z4114,(R Z7814 u64 64),Z387⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z4895 u78 78),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R (R u106 (R Z2186 u105 105) 106) u122 122),(R Z5622 u96 96),(R (R u106 (R Z2186 u105 105) 106) u122 122),(R (R u106 (R Z2186 u105 105) 106) u122 122)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6716 u16 16),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z669,(R Z4435 u96 96),Z669,Z669⟩,⟨(R u90 Z1533 90),(R Z5022 u112 112),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2419,(R Z5735 u112 112),Z2419,Z2419⟩,⟨Z3385,(R Z7021 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3686,(R Z7425 u16 16),(R u65 Z30 65)⟩,⟨(R u4 Z976 4),Z4708,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1837 4),(R Z5189 u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2718 u120 120),(R Z6042 u16 16),(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨Z249,(R Z3974 u78 78),(R Z7642 u64 64),Z249⟩,⟨Z1129,(R Z4824 u78 78),Z1129,Z1129⟩,⟨Z2005,Z5521,Z2005,Z2005⟩,⟨(R u57 Z2917 57),Z6442,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z500,Z4168,(R Z7845 u64 64),Z500⟩,⟨(R u91 Z1376 91),Z4919,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2225,(R Z5645 u96 96),Z2225,Z2225⟩,⟨(R (R Z3209 u122 122) u125 125),Z6821,(R (R Z3209 u122 122) u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨Z725,(R Z4488 u112 112),Z725,Z725⟩,⟨(R u91 Z1591 91),(R Z5047 u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2456,Z5804,Z2456,Z2456⟩,⟨Z3441,(R (R Z7081 u16 16) u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3759,(R Z7448 u16 16),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4733 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1900 117),(R Z5241 u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2747 117),Z6158,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z301,(R Z4031 u78 78),(R Z7684 u64 64),Z301⟩,⟨Z1163,(R Z4844 u78 78),Z1163,Z1163⟩,⟨Z2027,Z5557,Z2027,Z2027⟩,⟨(R u57 Z3011 57),Z6546,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4212,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1420 u26 26),Z4968,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R Z2268 u42 42),Z5675,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R Z3258 u125 125),(R Z6873 u64 64),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z744,Z4536,Z744,Z744⟩,⟨(R (R Z1629 u16 16) u64 64),Z5067,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2581,(R Z5844 u112 112),Z2581,Z2581⟩,⟨Z3501,(R Z7194 u16 16),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3827,(R Z7470 u16 16),(R u68 Z161 68)⟩,⟨(R u117 Z1067 117),(R (R Z4755 u78 78) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1943,Z5279,Z1943,Z1943⟩,⟨(R u117 Z2785 117),Z6270,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4074,(R Z7767 u64 64),(R u4 Z335 4)⟩,⟨Z1186,(R (R Z4872 u78 78) u120 120),Z1186,Z1186⟩,⟨Z2056,Z5584,Z2056,Z2056⟩,⟨(R Z3074 u64 64),Z6654,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z621 u45 45),Z4374,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R Z1496 u89 89) u125 125),(R Z4988 u96 96),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨Z2362,Z5700,Z2362,Z2362⟩,⟨Z3337,(R Z6941 u16 16),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z4608 u120 120),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R u106 Z1749 106),(R Z5126 u96 96),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2645,Z5861,Z2645,Z2645⟩,⟨Z3585,Z7287,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,(R Z7399 u16 16),(R u1 Z15 1)⟩,⟨(R Z938 u27 27),(R Z4679 u120 120),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1815,(R Z5175 u112 112),Z1815,Z1815⟩,⟨Z2677,Z5994,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z206 65),Z3877,Z7528,(R u65 Z206 65)⟩,⟨Z1116,(R Z4781 u78 78),Z1116,Z1116⟩,⟨Z1974,(R Z5309 u120 120),Z1974,Z1974⟩,⟨(R u117 Z2846 117),Z6370,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4122,(R Z7822 u64 64),(R u65 Z415 65)⟩,⟨(R u90 Z1326 90),(R (R Z4899 u78 78) u120 120),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2196,(R (R Z5633 u96 96) u112 112),Z2196,Z2196⟩,⟨Z3177,(R Z6749 u16 16),Z3177,Z3177⟩⟩,⟨⟨(R Z675 u16 16),(R Z4450 u96 96),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1553,Z5027,Z1553,Z1553⟩,⟨(R u109 Z2438 109),Z5742,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3412,Z7028,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3692,(R Z7431 u16 16),(R u65 Z34 65)⟩,⟨(R u4 Z984 4),(R Z4712 u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1853 68),Z5224,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2726 53),Z6070,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z254,(R Z3984 u78 78),Z7654,Z254⟩,⟨Z1135,(R (R Z4829 u78 78) u96 96),Z1135,Z1135⟩,⟨Z2010,(R Z5528 u120 120),Z2010,Z2010⟩,⟨(R u57 Z2927 57),Z6462,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z517 u27 27),Z4178,(R Z7852 u64 64),(R Z517 u27 27)⟩,⟨(R u91 Z1386 91),Z4925,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2236 u105 105),(R (R Z5649 u96 96) u120 120),(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R Z3233 u64 64),(R Z6828 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z732,(R Z4498 u120 120),Z732,Z732⟩,⟨Z1595,(R Z5051 u120 120),Z1595,Z1595⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z5811 u120 120),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3452,(R Z7136 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3776,(R Z7455 u16 16),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4739 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1909 117),(R Z5246 u96 96),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2753,Z6178,Z2753,Z2753⟩⟩,⟨⟨Z306,(R Z4040 u78 78),(R Z7704 u64 64),Z306⟩,⟨Z1172,(R Z4848 u78 78),Z1172,Z1172⟩,⟨Z2032,(R Z5569 u112 112),Z2032,Z2032⟩,⟨(R u121 Z3028 121),(R Z6598 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4230,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u90 Z1435 90),Z4974,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u106 Z2282 106),Z5679,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3263 u125 125),(R Z6882 u64 64),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z748,Z4546,Z748,Z748⟩,⟨Z1659,(R Z5102 u96 96),Z1659,Z1659⟩,⟨Z2599,(R (R Z5848 u112 112) u120 120),Z2599,Z2599⟩,⟨Z3528,(R Z7198 u16 16),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3831,(R Z7475 u16 16),(R u68 Z165 68)⟩,⟨Z1087,(R (R Z4761 u78 78) u112 112),Z1087,Z1087⟩,⟨Z1952,Z5283,Z1952,Z1952⟩,⟨(R u117 Z2789 117),(R Z6302 u16 16),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4086,Z7778,(R u4 Z347 4)⟩,⟨Z1198,(R (R Z4883 u78 78) u112 112),Z1198,Z1198⟩,⟨(R Z2079 u120 120),(R (R Z5591 u96 96) u112 112),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3085,(R Z6669 u64 64),Z3085,Z3085⟩⟩,⟨⟨Z639,(R Z4394 u112 112),Z639,Z639⟩,⟨Z1500,Z4993,Z1500,Z1500⟩,⟨(R u109 (R u106 Z2379 106) 109),(R Z5704 u120 120),(R u109 (R u106 Z2379 106) 109),(R u109 (R u106 Z2379 106) 109)⟩,⟨Z3352,(R (R Z6945 u16 16) u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z814 1),(R Z4650 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1770,(R Z5134 u120 120),Z1770,Z1770⟩,⟨Z2649,Z5866,Z2649,Z2649⟩,⟨Z3594,(R Z7298 u16 16),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R Z7412 u16 16),(R u65 Z21 65)⟩,⟨(R u91 Z948 91),Z4688,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1822 4),(R Z5179 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2695,Z6010,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z213 65),Z3881,(R Z7556 u64 64),(R u65 Z213 65)⟩,⟨Z1120,(R Z4814 u78 78),Z1120,Z1120⟩,⟨Z1982,(R Z5512 u96 96),Z1982,Z1982⟩,⟨Z2878,Z6386,Z2878,Z2878⟩⟩,⟨⟨Z440,(R Z4138 u96 96),(R Z7832 u64 64),Z440⟩,⟨(R (R u90 (R Z1336 u89 89) 90) u122 122),(R Z4903 u78 78),(R (R u90 (R Z1336 u89 89) 90) u122 122),(R (R u90 (R Z1336 u89 89) 90) u122 122)⟩,⟨Z2212,(R (R Z5637 u96 96) u112 112),Z2212,Z2212⟩,⟨(R Z3182 u64 64),(R Z6784 u16 16),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z717,(R Z4458 u96 96),Z717,Z717⟩,⟨Z1561,(R (R Z5038 u112 112) u120 120),Z1561,Z1561⟩,⟨(R u109 Z2442 109),(R Z5748 u120 120),(R u109 Z2442 109),(R u109 Z2442 109)⟩,⟨Z3418,(R Z7038 u16 16),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3725,(R Z7435 u16 16),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z990 4),(R Z4718 u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1860 68),Z5230,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2736 53),Z6086,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4000 u78 78) u96 96),Z7663,(R Z275 u78 78)⟩,⟨Z1153,(R (R (R Z4834 u78 78) u96 96) u120 120),Z1153,Z1153⟩,⟨Z2014,(R Z5535 u112 112),Z2014,Z2014⟩,⟨(R u57 Z2947 57),Z6478,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z531 91),Z4200,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 (R Z1390 u89 89) 91),Z4931,(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨(R Z2241 u105 105),Z5654,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3243,Z6845,Z3243,Z3243⟩⟩,⟨⟨Z736,Z4508,Z736,Z736⟩,⟨Z1599,Z5055,Z1599,Z1599⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5815,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3465,(R Z7169 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3787,(R (R Z7460 u16 16) u64 64),(R u4 Z152 4)⟩,⟨(R u53 Z1043 53),(R Z4745 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5252,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2757 53),Z6206,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z323,(R Z4047 u78 78),(R Z7732 u64 64),Z323⟩,⟨Z1177,(R Z4854 u78 78),Z1177,Z1177⟩,⟨Z2039,(R Z5573 u120 120),Z2039,Z2039⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6618,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4238 u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1469,Z4978,Z1469,Z1469⟩,⟨(R u109 Z2325 109),(R Z5691 u112 112),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3313 u96 96) u112 112),Z6914,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨Z752,(R Z4593 u112 112),Z752,Z752⟩,⟨(R u65 Z1698 65),Z5113,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2608 u122 122),(R Z5852 u112 112),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3539,(R Z7237 u64 64),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3859,(R Z7479 u16 16),(R u68 Z169 68)⟩,⟨Z1097,(R Z4765 u78 78),Z1097,Z1097⟩,⟨Z1961,(R Z5295 u112 112),Z1961,Z1961⟩,⟨(R u53 Z2808 53),(R Z6318 u16 16),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4098,Z7783,(R u68 Z366 68)⟩,⟨Z1205,(R (R Z4887 u78 78) u112 112),Z1205,Z1205⟩,⟨(R u57 Z2099 57),(R Z5599 u96 96),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3096,Z6682,Z3096,Z3096⟩⟩,⟨⟨(R u109 Z645 109),Z4404,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1508,Z5000,Z1508,Z1508⟩,⟨Z2401,(R Z5718 u112 112),Z2401,Z2401⟩,⟨Z3359,(R Z6981 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z877,(R (R Z4658 u112 112) u120 120),Z877,Z877⟩,⟨Z1787,Z5139,Z1787,Z1787⟩,⟨Z2662,(R Z5871 u120 120),Z2662,Z2662⟩,⟨Z3614,(R Z7305 u16 16),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3632,(R Z7361 u64 64),(R u1 Z7 1)⟩,⟨(R u90 Z899 90),(R Z4669 u112 112),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1799,Z5159,Z1799,Z1799⟩,⟨Z2668,Z5966,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z174 68),Z3864,(R Z7486 u16 16),(R u68 Z174 68)⟩,⟨Z1104,(R Z4772 u78 78),Z1104,Z1104⟩,⟨Z1966,Z5300,Z1966,Z1966⟩,⟨(R u53 Z2819 53),(R Z6338 u16 16),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4108 u120 120),(R Z7795 u64 64),(R u68 Z377 68)⟩,⟨(R Z1231 u120 120),(R Z4892 u78 78),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u122 122),(R (R Z5618 u96 96) u112 112),(R (R u106 (R Z2183 u105 105) 106) u122 122),(R (R u106 (R Z2183 u105 105) 106) u122 122)⟩,⟨(R Z3101 u122 122),Z6702,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z660,Z4418,Z660,Z660⟩,⟨Z1516,Z5009,Z1516,Z1516⟩,⟨Z2410,Z5723,Z2410,Z2410⟩,⟨Z3380,(R Z7008 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3680,(R (R Z7422 u16 16) u64 64),(R u65 Z27 65)⟩,⟨Z966,(R Z4696 u120 120),Z966,Z966⟩,⟨(R u4 Z1833 4),Z5186,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2715 u120 120),Z6030,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z228,Z3886,(R Z7604 u64 64),Z228⟩,⟨Z1126,(R Z4821 u78 78),Z1126,Z1126⟩,⟨Z2001,(R Z5518 u96 96),Z2001,Z2001⟩,⟨(R Z2885 u64 64),Z6418,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u106 (R u90 Z476 90) 106),Z4165,(R Z7839 u64 64),(R u106 (R u90 Z476 90) 106)⟩,⟨(R u91 Z1373 91),Z4915,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2222,(R Z5642 u96 96),Z2222,Z2222⟩,⟨(R (R Z3205 u122 122) u125 125),(R (R Z6792 u16 16) u64 64),(R (R Z3205 u122 122) u125 125),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨Z722,Z4478,Z722,Z722⟩,⟨Z1569,(R Z5043 u120 120),Z1569,Z1569⟩,⟨Z2447,(R Z5800 u112 112),Z2447,Z2447⟩,⟨Z3427,(R Z7077 u16 16),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3756,(R (R Z7443 u16 16) u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1008 68),Z4727,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1874 53),(R Z5235 u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2742 117),Z6138,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z289,(R (R Z4023 u78 78) u112 112),Z7675,Z289⟩,⟨Z1160,(R Z4840 u78 78),Z1160,Z1160⟩,⟨Z2024,Z5554,Z2024,Z2024⟩,⟨(R u57 Z3001 57),Z6510,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z546,Z4209,Z546,Z546⟩,⟨Z1413,Z4936,Z1413,Z1413⟩,⟨Z2259,Z5662,Z2259,Z2259⟩,⟨Z3254,(R Z6855 u64 64),Z3254,Z3254⟩⟩,⟨⟨Z741,(R Z4526 u112 112),Z741,Z741⟩,⟨Z1617,Z5062,Z1617,Z1617⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5841 u112 112),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3495,(R Z7191 u16 16),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3806,(R Z7465 u16 16),(R u4 Z157 4)⟩,⟨(R u117 Z1062 117),(R Z4750 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1937,(R Z5261 u112 112),Z1937,Z1937⟩,⟨(R u53 Z2762 53),Z6226,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z332,Z4068,(R Z7758 u64 64),Z332⟩,⟨Z1182,(R (R Z4869 u78 78) u112 112),Z1182,Z1182⟩,⟨Z2052,(R Z5581 u120 120),Z2052,Z2052⟩,⟨Z3068,Z6642,Z3068,Z3068⟩⟩,⟨⟨(R u68 Z592 68),Z4250,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1481,(R Z4985 u96 96),Z1481,Z1481⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),Z5697,(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,⟨Z3319,(R Z6936 u16 16),Z3319,Z3319⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4602,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R Z1738 u42 42),(R (R Z5123 u96 96) u120 120),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2634,(R Z5858 u120 120),Z2634,Z2634⟩,⟨Z3550,Z7279,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3639,(R Z7391 u64 64),(R u1 Z12 1)⟩,⟨Z917,Z4674,Z917,Z917⟩,⟨Z1808,Z5164,Z1808,Z1808⟩,⟨Z2673,Z5982,Z2673,Z2673⟩⟩,⟨⟨(R u1 Z186 1),Z3874,Z7509,(R u1 Z186 1)⟩,⟨Z1113,(R Z4778 u78 78),Z1113,Z1113⟩,⟨Z1971,Z5306,Z1971,Z1971⟩,⟨(R u117 Z2843 117),Z6354,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4116,(R Z7817 u64 64),(R u1 Z389 1)⟩,⟨(R u57 Z1253 57),(R Z4896 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u122 122),(R Z5623 u96 96),(R (R u106 (R Z2187 u105 105) 106) u122 122),(R (R u106 (R Z2187 u105 105) 106) u122 122)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6725,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z670,(R Z4436 u96 96),Z670,Z670⟩,⟨Z1535,Z5024,Z1535,Z1535⟩,⟨Z2420,(R Z5736 u112 112),Z2420,Z2420⟩,⟨Z3386,Z7023,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3688,(R Z7428 u16 16),(R u65 Z31 65)⟩,⟨(R u4 Z978 4),(R Z4709 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1838 4),Z5190,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2721 53),Z6050,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z250,(R Z3976 u78 78),Z7643,Z250⟩,⟨Z1131,(R Z4825 u78 78),Z1131,Z1131⟩,⟨Z2007,Z5523,Z2007,Z2007⟩,⟨(R u57 Z2918 57),(R Z6446 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z506,(R Z4174 u120 120),(R Z7847 u64 64),Z506⟩,⟨(R u91 Z1377 91),Z4920,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2232,(R Z5646 u96 96),Z2232,Z2232⟩,⟨Z3211,Z6823,Z3211,Z3211⟩⟩,⟨⟨(R Z728 u16 16),Z4490,(R Z728 u16 16),(R Z728 u16 16)⟩,⟨(R u91 Z1592 91),Z5048,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2459,Z5806,Z2459,Z2459⟩,⟨Z3445,(R Z7117 u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3761,(R Z7449 u16 16),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4734 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1903 117),(R (R Z5243 u96 96) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2748 117),Z6162,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z302,(R Z4032 u78 78),(R Z7686 u64 64),Z302⟩,⟨Z1164,(R (R Z4845 u78 78) u120 120),Z1164,Z1164⟩,⟨Z2028,(R Z5566 u112 112),Z2028,Z2028⟩,⟨(R u57 Z3013 57),Z6562,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4220,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 (R u90 Z1422 90) 91),Z4970,(R u91 (R u90 Z1422 90) 91),(R u91 (R u90 Z1422 90) 91)⟩,⟨(R u106 Z2270 106),(R Z5676 u120 120),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3259 u125 125),(R Z6877 u64 64),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z745,(R Z4538 u120 120),Z745,Z745⟩,⟨(R (R Z1630 u16 16) u64 64),Z5070,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2582,(R Z5845 u112 112),Z2582,Z2582⟩,⟨Z3503,(R Z7195 u16 16),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3828,(R Z7471 u16 16),(R u68 Z162 68)⟩,⟨(R u117 Z1069 117),(R Z4756 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1945,Z5280,Z1945,Z1945⟩,⟨(R u117 Z2786 117),(R Z6290 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4076,(R Z7768 u64 64),(R u4 Z340 4)⟩,⟨Z1191,(R Z4873 u78 78),Z1191,Z1191⟩,⟨Z2060,Z5586,Z2060,Z2060⟩,⟨(R Z3075 u64 64),Z6658,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z625 u45 45),Z4380,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R Z1497 u125 125),(R Z4989 u96 96),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2363,Z5701,Z2363,Z2363⟩,⟨Z3339,(R Z6942 u16 16),Z3339,Z3339⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z4616,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u106 Z1755 106),Z5129,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2646,(R Z5863 u120 120),Z2646,Z2646⟩,⟨Z3586,(R Z7292 u64 64),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3645,(R Z7400 u16 16),(R u1 Z16 1)⟩,⟨Z940,(R Z4680 u120 120),Z940,Z940⟩,⟨Z1816,(R Z5176 u112 112),Z1816,Z1816⟩,⟨Z2683,Z5998,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z207 65),Z3878,(R Z7530 u64 64),(R u65 Z207 65)⟩,⟨Z1117,(R Z4782 u78 78),Z1117,Z1117⟩,⟨Z1975,Z5310,Z1975,Z1975⟩,⟨(R u117 Z2847 117),Z6374,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4124,Z7824,(R u65 Z418 65)⟩,⟨(R u90 Z1328 90),(R (R Z4900 u78 78) u120 120),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2198,(R (R (R Z5634 u96 96) u112 112) u120 120),Z2198,Z2198⟩,⟨(R Z3179 u64 64),(R Z6764 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z676 u16 16),(R Z4452 u96 96),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1555,Z5028,Z1555,Z1555⟩,⟨(R u109 Z2439 109),(R Z5743 u120 120),(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨Z3413,Z7031,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z35,Z3696,(R Z7432 u16 16),Z35⟩,⟨(R u4 Z986 4),(R Z4714 u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1854 68),Z5226,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2729 53),Z6074,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z257,(R Z3994 u78 78),Z7658,Z257⟩,⟨Z1137,(R (R (R Z4831 u78 78) u96 96) u112 112),Z1137,Z1137⟩,⟨Z2011,Z5529,Z2011,Z2011⟩,⟨(R u57 Z2928 57),Z6466,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z518 u27 27),Z4182,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u91 Z1387 91),Z4926,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2237 u105 105),(R Z5650 u96 96),(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨(R Z3234 u64 64),(R Z6838 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z733,(R Z4500 u120 120),Z733,Z733⟩,⟨(R u91 Z1596 91),(R Z5052 u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z5812 u120 120),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3456,(R Z7144 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3778,(R Z7456 u16 16),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1030 53),(R Z4740 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5247,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2754 53),Z6182,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z307,(R Z4042 u78 78),(R Z7722 u64 64),Z307⟩,⟨Z1174,(R Z4850 u78 78),Z1174,Z1174⟩,⟨Z2033,(R Z5570 u112 112),Z2033,Z2033⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6602,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4232,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u90 Z1436 90),(R Z4975 u120 120),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u106 Z2284 106),(R Z5687 u112 112),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3291,(R Z6883 u64 64),Z3291,Z3291⟩⟩,⟨⟨Z749,Z4548,Z749,Z749⟩,⟨(R u1 Z1663 1),(R Z5108 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2602,(R (R Z5849 u112 112) u120 120),Z2602,Z2602⟩,⟨Z3531,(R Z7199 u16 16),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3832,(R Z7476 u16 16),(R u68 Z166 68)⟩,⟨Z1088,(R Z4762 u78 78),Z1088,Z1088⟩,⟨Z1954,Z5284,Z1954,Z1954⟩,⟨(R Z2805 u120 120),(R Z6306 u16 16),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u4 Z353 4),Z4088,Z7779,(R u4 Z353 4)⟩,⟨Z1200,(R (R Z4884 u78 78) u112 112),Z1200,Z1200⟩,⟨(R (R Z2080 u112 112) u120 120),(R (R Z5594 u96 96) u120 120),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3086,(R Z6670 u64 64),Z3086,Z3086⟩⟩,⟨⟨(R u109 Z640 109),(R Z4396 u112 112),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨Z1502,(R Z4995 u112 112),Z1502,Z1502⟩,⟨(R u109 (R u106 Z2380 106) 109),Z5705,(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,⟨Z3353,(R Z6970 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z840 65),(R Z4652 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1773,Z5135,Z1773,Z1773⟩,⟨Z2656,Z5867,Z2656,Z2656⟩,⟨Z3595,(R Z7301 u16 16),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3671,(R Z7417 u16 16),(R u65 Z23 65)⟩,⟨(R u91 Z954 91),Z4690,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1825 4),Z5180,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2706,Z6014,Z2706,Z2706⟩⟩,⟨⟨(R u65 Z214 65),Z3882,Z7576,(R u65 Z214 65)⟩,⟨Z1122,(R Z4815 u78 78),Z1122,Z1122⟩,⟨Z1984,(R (R Z5514 u96 96) u112 112),Z1984,Z1984⟩,⟨(R Z2880 u64 64),Z6390,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4140 u96 96),Z7833,(R Z461 u26 26)⟩,⟨(R (R u90 (R Z1337 u89 89) 90) u122 122),(R Z4908 u96 96),(R (R u90 (R Z1337 u89 89) 90) u122 122),(R (R u90 (R Z1337 u89 89) 90) u122 122)⟩,⟨Z2214,(R Z5638 u96 96),Z2214,Z2214⟩,⟨Z3183,(R Z6785 u16 16),Z3183,Z3183⟩⟩,⟨⟨Z718,(R Z4459 u96 96),Z718,Z718⟩,⟨Z1562,(R Z5039 u112 112),Z1562,Z1562⟩,⟨(R u109 Z2443 109),(R Z5749 u120 120),(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨Z3420,(R Z7053 u16 16),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3726,(R Z7438 u16 16),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z999 68),(R Z4720 u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1862 68),(R Z5231 u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2737 117),Z6090,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4004 u78 78),(R Z7666 u64 64),(R Z276 u78 78)⟩,⟨Z1155,(R (R Z4835 u78 78) u96 96),Z1155,Z1155⟩,⟨Z2018,Z5537,Z2018,Z2018⟩,⟨(R u57 Z2948 57),Z6482,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z532,(R Z4202 u96 96),Z532,Z532⟩,⟨(R u91 (R Z1391 u89 89) 91),Z4932,(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨Z2242,(R Z5656 u112 112),Z2242,Z2242⟩,⟨Z3244,(R Z6847 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z737,Z4510,Z737,Z737⟩,⟨(R Z1603 u96 96),Z5056,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5816,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3488,(R Z7172 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3789,(R Z7461 u16 16),(R u4 Z153 4)⟩,⟨(R u117 Z1053 117),(R Z4746 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1924,(R Z5254 u120 120),Z1924,Z1924⟩,⟨(R u53 Z2758 53),Z6210,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z327,(R Z4048 u78 78),Z7738,Z327⟩,⟨Z1178,(R (R Z4855 u78 78) u120 120),Z1178,Z1178⟩,⟨Z2042,(R Z5577 u120 120),Z2042,Z2042⟩,⟨(R u121 Z3039 121),Z6622,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4240 u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1470,(R Z4979 u96 96),Z1470,Z1470⟩,⟨(R u109 Z2330 109),(R Z5692 u112 112),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z6916 u64 64),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z753,(R Z4594 u112 112),Z753,Z753⟩,⟨(R Z1706 u105 105),(R Z5115 u96 96),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R Z2610 u122 122),(R Z5853 u120 120),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3540,(R Z7247 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3860,(R Z7480 u16 16),(R u68 Z170 68)⟩,⟨Z1098,(R Z4766 u78 78),Z1098,Z1098⟩,⟨Z1962,(R Z5296 u112 112),Z1962,Z1962⟩,⟨(R u53 Z2809 53),(R Z6322 u16 16),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4100,(R Z7786 u64 64),(R u68 Z367 68)⟩,⟨Z1209,(R (R Z4888 u78 78) u112 112),Z1209,Z1209⟩,⟨(R u106 Z2173 106),(R (R Z5601 u96 96) u112 112),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3097,(R Z6686 u64 64),Z3097,Z3097⟩⟩,⟨⟨(R Z646 u78 78),(R Z4406 u120 120),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1509,Z5003,Z1509,Z1509⟩,⟨Z2406,Z5719,Z2406,Z2406⟩,⟨Z3372,(R Z6991 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z4660 u112 112) u120 120),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1788,(R Z5141 u112 112),Z1788,Z1788⟩,⟨Z2663,Z5872,Z2663,Z2663⟩,⟨Z3615,(R (R Z7306 u16 16) u64 64),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3633,(R Z7369 u64 64),(R u1 Z8 1)⟩,⟨(R u90 Z901 90),(R Z4670 u112 112),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z1802,(R Z5161 u120 120),Z1802,Z1802⟩,⟨Z2670,(R Z5970 u16 16),Z2670,Z2670⟩⟩,⟨⟨Z175,Z3866,(R (R Z7487 u16 16) u64 64),Z175⟩,⟨Z1105,(R Z4773 u78 78),Z1105,Z1105⟩,⟨Z1967,Z5302,Z1967,Z1967⟩,⟨(R u53 Z2820 53),(R Z6342 u16 16),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4110,(R Z7796 u64 64),(R u68 Z378 68)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z4893 u78 78),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u106 (R Z2184 u105 105) 106),(R Z5620 u96 96),(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,⟨(R Z3102 u122 122),(R Z6706 u64 64),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨Z661,(R Z4424 u96 96),Z661,Z661⟩,⟨Z1520,Z5010,Z1520,Z1520⟩,⟨Z2411,Z5724,Z2411,Z2411⟩,⟨Z3382,Z7010,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3682,(R Z7423 u16 16),(R u65 Z28 65)⟩,⟨Z970,Z4704,Z970,Z970⟩,⟨(R u4 Z1834 4),(R Z5187 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2716,Z6034,Z2716,Z2716⟩⟩,⟨⟨Z243,(R Z3947 u112 112),Z7619,Z243⟩,⟨Z1127,(R (R Z4822 u78 78) u120 120),Z1127,Z1127⟩,⟨Z2002,(R Z5519 u96 96),Z2002,Z2002⟩,⟨(R u57 Z2914 57),Z6422,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u106 (R u90 Z482 90) 106),Z4166,(R Z7841 u64 64),(R u106 (R u90 Z482 90) 106)⟩,⟨(R u91 Z1374 91),(R Z4917 u120 120),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2223,(R (R Z5643 u96 96) u120 120),Z2223,Z2223⟩,⟨(R (R Z3206 u122 122) u125 125),Z6798,(R (R Z3206 u122 122) u125 125),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨Z723,Z4480,Z723,Z723⟩,⟨Z1573,Z5044,Z1573,Z1573⟩,⟨(R Z2452 u112 112),(R Z5801 u112 112),(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3428,(R Z7078 u16 16),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z88,Z3757,(R Z7444 u16 16),Z88⟩,⟨(R u68 Z1010 68),Z4730,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1883 53),(R Z5238 u96 96),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2744 117),Z6142,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z291,(R (R Z4024 u78 78) u112 112),(R Z7677 u64 64),Z291⟩,⟨Z1161,(R (R Z4842 u78 78) u112 112),Z1161,Z1161⟩,⟨Z2025,(R Z5555 u120 120),Z2025,Z2025⟩,⟨(R u57 Z3002 57),(R Z6530 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4210,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1415 u26 26) u27 27),(R Z4966 u96 96),(R (R Z1415 u26 26) u27 27),(R (R Z1415 u26 26) u27 27)⟩,⟨(R Z2264 u42 42),(R Z5673 u112 112),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3256,(R Z6862 u64 64),Z3256,Z3256⟩⟩,⟨⟨Z742,(R Z4528 u112 112),Z742,Z742⟩,⟨(R Z1627 u16 16),Z5064,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2560,(R Z5842 u112 112),Z2560,Z2560⟩,⟨Z3498,(R Z7192 u16 16),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3823,(R (R Z7467 u16 16) u64 64),(R u4 Z158 4)⟩,⟨(R u117 Z1064 117),(R Z4751 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1939,Z5262,Z1939,Z1939⟩,⟨(R u53 Z2763 53),(R Z6234 u16 16),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z333,(R Z4070 u96 96),(R Z7762 u64 64),Z333⟩,⟨Z1183,(R Z4870 u78 78),Z1183,Z1183⟩,⟨Z2053,(R Z5582 u120 120),Z2053,Z2053⟩,⟨Z3072,Z6646,Z3072,Z3072⟩⟩,⟨⟨Z599,Z4252,Z599,Z599⟩,⟨Z1487,(R Z4986 u96 96),Z1487,Z1487⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),(R Z5698 u120 120),(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,⟨Z3327,(R Z6937 u16 16),Z3327,Z3327⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),Z4604,(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u106 Z1743 106),(R Z5124 u96 96),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2635,(R Z5859 u120 120),Z2635,Z2635⟩,⟨Z3582,Z7280,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3641,(R Z7394 u64 64),(R u1 Z13 1)⟩,⟨Z924,Z4676,Z924,Z924⟩,⟨Z1813,(R Z5172 u112 112),Z1813,Z1813⟩,⟨Z2674,Z5986,Z2674,Z2674⟩⟩,⟨⟨(R u1 Z193 1),Z3875,(R Z7511 u64 64),(R u1 Z193 1)⟩,⟨Z1114,(R Z4779 u78 78),Z1114,Z1114⟩,⟨Z1972,(R Z5307 u120 120),Z1972,Z1972⟩,⟨(R u117 Z2844 117),Z6358,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4118,Z7819,(R u1 Z392 1)⟩,⟨(R u57 Z1254 57),(R Z4897 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2189,(R Z5624 u96 96),Z2189,Z2189⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6730 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z671,(R (R Z4442 u96 96) u112 112),Z671,Z671⟩,⟨(R u90 Z1544 90),(R Z5025 u120 120),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2421,(R Z5737 u112 112),Z2421,Z2421⟩,⟨Z3388,Z7024,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3689,(R Z7429 u16 16),(R u65 Z32 65)⟩,⟨(R u4 Z980 4),(R Z4710 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1848 68),(R Z5222 u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2724 53),Z6054,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z251,(R Z3980 u78 78),Z7649,Z251⟩,⟨Z1132,(R (R Z4826 u78 78) u96 96),Z1132,Z1132⟩,⟨Z2008,(R Z5525 u112 112),Z2008,Z2008⟩,⟨(R u57 Z2920 57),Z6450,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4175 u120 120),(R Z7848 u64 64),(R Z514 u27 27)⟩,⟨(R u91 Z1384 91),Z4923,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2233,(R (R Z5647 u96 96) u120 120),Z2233,Z2233⟩,⟨Z3230,Z6825,Z3230,Z3230⟩⟩,⟨⟨(R Z729 u16 16),Z4494,(R Z729 u16 16),(R Z729 u16 16)⟩,⟨Z1593,Z5049,Z1593,Z1593⟩,⟨Z2465,(R Z5807 u120 120),Z2465,Z2465⟩,⟨Z3446,Z7128,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3762,(R Z7450 u16 16),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4737 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z5244 u96 96),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u117 Z2751 117),(R Z6166 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z303,(R (R Z4034 u78 78) u120 120),(R Z7687 u64 64),Z303⟩,⟨Z1165,(R Z4846 u78 78),Z1165,Z1165⟩,⟨Z2029,(R Z5567 u112 112),Z2029,Z2029⟩,⟨(R u121 Z3026 121),(R Z6566 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4226 u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 (R u90 Z1423 90) 91),(R Z4972 u112 112),(R u91 (R u90 Z1423 90) 91),(R u91 (R u90 Z1423 90) 91)⟩,⟨(R u106 Z2271 106),Z5677,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3260 u125 125),Z6878,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z746,(R Z4540 u120 120),Z746,Z746⟩,⟨(R (R Z1631 u16 16) u64 64),Z5071,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨Z2585,(R Z5846 u112 112),Z2585,Z2585⟩,⟨Z3505,(R Z7196 u16 16),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3829,(R (R Z7473 u16 16) u64 64),(R u68 Z163 68)⟩,⟨Z1076,(R Z4757 u78 78),Z1076,Z1076⟩,⟨Z1947,(R Z5281 u120 120),Z1947,Z1947⟩,⟨(R u117 Z2787 117),(R Z6294 u16 16),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4078,(R Z7775 u64 64),(R u4 Z341 4)⟩,⟨Z1195,(R Z4874 u78 78),Z1195,Z1195⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z5587 u96 96),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨Z3083,Z6662,Z3083,Z3083⟩⟩,⟨⟨Z637,Z4386,Z637,Z637⟩,⟨(R (R Z1498 u89 89) u125 125),(R Z4990 u96 96),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨Z2364,(R Z5702 u120 120),Z2364,Z2364⟩,⟨Z3341,(R Z6943 u16 16),Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z4618,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1761,(R Z5131 u112 112),Z1761,Z1761⟩,⟨Z2647,(R Z5864 u120 120),Z2647,Z2647⟩,⟨Z3589,(R Z7295 u16 16),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3647,(R Z7402 u16 16),(R u1 Z18 1)⟩,⟨(R Z941 u27 27),Z4682,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1817,(R Z5177 u112 112),Z1817,Z1817⟩,⟨Z2691,Z6002,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z208 65),Z3879,Z7537,(R u65 Z208 65)⟩,⟨Z1118,(R Z4783 u78 78),Z1118,Z1118⟩,⟨Z1976,Z5311,Z1976,Z1976⟩,⟨(R u117 Z2848 117),Z6378,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4134,Z7827,(R u65 Z424 65)⟩,⟨(R u90 Z1331 90),(R Z4901 u78 78),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2207,(R (R Z5635 u96 96) u112 112),Z2207,Z2207⟩,⟨(R Z3180 u64 64),(R Z6781 u16 16),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z705,(R (R Z4454 u96 96) u120 120),Z705,Z705⟩,⟨Z1556,(R Z5036 u112 112),Z1556,Z1556⟩,⟨(R u109 Z2440 109),Z5746,(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3415,(R Z7033 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3719,(R (R Z7433 u16 16) u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z987 4),(R Z4715 u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1857 68),(R Z5228 u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2732 53),Z6077,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z264,(R Z3996 u78 78),(R Z7659 u64 64),Z264⟩,⟨Z1146,(R (R Z4832 u78 78) u96 96),Z1146,Z1146⟩,⟨Z2012,Z5530,Z2012,Z2012⟩,⟨(R u121 Z2936 121),Z6470,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z519 u27 27),Z4186,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 (R Z1388 u89 89) 91),Z4928,(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨(R Z2238 u105 105),(R Z5651 u96 96),(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨(R Z3235 u64 64),Z6839,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z734,Z4502,Z734,Z734⟩,⟨(R u91 Z1597 91),(R Z5053 u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z5813 u120 120),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3460,(R Z7162 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3780,(R Z7457 u16 16),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4742 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1913 117),Z5249,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2755 53),Z6186,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z321,(R Z4044 u78 78),(R Z7726 u64 64),Z321⟩,⟨Z1175,(R (R Z4852 u78 78) u112 112),Z1175,Z1175⟩,⟨Z2035,(R Z5571 u112 112),Z2035,Z2035⟩,⟨(R u121 Z3036 121),Z6606,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4234,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1447,Z4976,Z1447,Z1447⟩,⟨(R Z2293 u112 112),(R (R Z5689 u112 112) u120 120),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R (R Z3311 u112 112) u120 120),(R Z6886 u16 16),(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨Z750,Z4550,Z750,Z750⟩,⟨(R u1 Z1666 1),Z5109,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2605,(R Z5850 u112 112),Z2605,Z2605⟩,⟨Z3534,(R Z7200 u16 16),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3854,(R Z7477 u16 16),(R u68 Z167 68)⟩,⟨Z1090,(R Z4763 u78 78),Z1090,Z1090⟩,⟨Z1957,(R Z5292 u112 112),Z1957,Z1957⟩,⟨Z2806,(R Z6310 u16 16),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z361 68),(R Z4094 u112 112),(R Z7781 u64 64),(R u68 Z361 68)⟩,⟨Z1202,(R (R (R Z4885 u78 78) u112 112) u120 120),Z1202,Z1202⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z5595 u96 96),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨Z3088,Z6674,Z3088,Z3088⟩⟩,⟨⟨(R u109 Z641 109),Z4398,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1503,(R Z4998 u120 120),Z1503,Z1503⟩,⟨(R u109 Z2382 109),Z5706,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3355,Z6976,Z3355,Z3355⟩⟩,⟨⟨(R Z859 u89 89),(R Z4654 u112 112),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1779,Z5136,Z1779,Z1779⟩,⟨Z2660,(R Z5869 u120 120),Z2660,Z2660⟩,⟨Z3596,(R Z7303 u16 16),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,(R Z7418 u16 16),(R u65 Z24 65)⟩,⟨Z956,Z4692,Z956,Z956⟩,⟨(R u4 Z1827 4),Z5181,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2707,Z6018,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z218 65),Z3883,(R Z7577 u64 64),(R u65 Z218 65)⟩,⟨Z1123,(R Z4817 u78 78),Z1123,Z1123⟩,⟨Z1986,(R Z5515 u96 96),Z1986,Z1986⟩,⟨(R Z2881 u64 64),Z6394,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z462 u42 42),Z4142,Z7834,(R Z462 u42 42)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),Z4910,(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨Z2215,(R (R Z5639 u96 96) u120 120),Z2215,Z2215⟩,⟨Z3198,(R Z6787 u16 16),Z3198,Z3198⟩⟩,⟨⟨Z719,(R Z4462 u96 96),Z719,Z719⟩,⟨Z1563,(R Z5040 u112 112),Z1563,Z1563⟩,⟨Z2444,(R Z5797 u112 112),Z2444,Z2444⟩,⟨Z3422,(R Z7067 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3727,(R Z7439 u16 16),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1002 68),Z4722,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1863 68),Z5232,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2738 117),Z6094,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4008 u78 78),(R Z7672 u64 64),(R Z279 u78 78)⟩,⟨Z1156,(R (R Z4836 u78 78) u96 96),Z1156,Z1156⟩,⟨Z2020,(R Z5538 u120 120),Z2020,Z2020⟩,⟨(R u57 Z2951 57),Z6486,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4204 u96 96),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 (R Z1393 u89 89) 91),(R Z4933 u120 120),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨Z2247,Z5657,Z2247,Z2247⟩,⟨Z3245,Z6850,Z3245,Z3245⟩⟩,⟨⟨Z738,Z4512,Z738,Z738⟩,⟨Z1607,Z5059,Z1607,Z1607⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5838 u112 112),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3489,(R Z7173 u16 16),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3799,(R Z7462 u16 16),(R u4 Z154 4)⟩,⟨(R u117 Z1056 117),(R (R Z4747 u78 78) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1928,Z5255,Z1928,Z1928⟩,⟨(R u53 Z2759 53),Z6214,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z328,Z4052,(R Z7740 u64 64),Z328⟩,⟨Z1179,(R Z4856 u78 78),Z1179,Z1179⟩,⟨Z2044,Z5578,Z2044,Z2044⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6626 u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4242,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1471,(R Z4980 u96 96),Z1471,Z1471⟩,⟨(R u109 Z2336 109),Z5693,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),(R Z6917 u16 16),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z754,(R Z4595 u112 112),Z754,Z754⟩,⟨Z1712,(R Z5118 u96 96),Z1712,Z1712⟩,⟨(R Z2611 u122 122),Z5855,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3542,(R Z7256 u64 64),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3861,(R (R Z7482 u16 16) u64 64),(R u68 Z171 68)⟩,⟨Z1100,(R Z4767 u78 78),Z1100,Z1100⟩,⟨Z1963,(R Z5297 u112 112),Z1963,Z1963⟩,⟨(R u53 Z2810 53),(R Z6326 u16 16),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4102,(R Z7790 u64 64),(R u68 Z371 68)⟩,⟨Z1211,(R Z4889 u78 78),Z1211,Z1211⟩,⟨(R u106 Z2175 106),(R (R Z5604 u96 96) u120 120),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3098,Z6690,Z3098,Z3098⟩⟩,⟨⟨Z657,(R Z4408 u120 120),Z657,Z657⟩,⟨Z1510,(R Z5005 u112 112),Z1510,Z1510⟩,⟨Z2407,Z5720,Z2407,Z2407⟩,⟨Z3373,(R Z7000 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z887,(R Z4664 u112 112),Z887,Z887⟩,⟨Z1789,Z5142,Z1789,Z1789⟩,⟨Z2665,Z5954,Z2665,Z2665⟩,⟨Z3617,(R Z7342 u64 64),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3635,Z7385,(R u1 Z9 1)⟩,⟨(R u90 Z908 90),(R Z4671 u112 112),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1803,Z5162,Z1803,Z1803⟩,⟨Z2671,Z5974,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z176 1),Z3868,(R (R Z7488 u16 16) u64 64),(R u1 Z176 1)⟩,⟨Z1107,(R Z4775 u78 78),Z1107,Z1107⟩,⟨Z1968,(R Z5303 u120 120),Z1968,Z1968⟩,⟨(R u53 Z2821 53),(R (R Z6346 u16 16) u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4112,(R Z7807 u64 64),(R u68 Z379 68)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z4894 u78 78) u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R (R u106 (R Z2185 u105 105) 106) u122 122),(R (R Z5621 u96 96) u120 120),(R (R u106 (R Z2185 u105 105) 106) u122 122),(R (R u106 (R Z2185 u105 105) 106) u122 122)⟩,⟨(R Z3104 u122 122),(R Z6710 u64 64),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z662,(R Z4428 u96 96),Z662,Z662⟩,⟨(R u90 Z1531 90),Z5011,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2418,(R (R Z5734 u112 112) u120 120),Z2418,Z2418⟩,⟨Z3384,Z7019,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3684,(R Z7424 u16 16),(R u65 Z29 65)⟩,⟨(R u4 Z973 4),Z4706,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1836 4),(R Z5188 u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2717 u120 120),Z6038,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨Z248,Z3970,(R Z7622 u64 64),Z248⟩,⟨Z1128,(R Z4823 u78 78),Z1128,Z1128⟩,⟨Z2003,(R Z5520 u96 96),Z2003,Z2003⟩,⟨(R u57 Z2916 57),Z6426,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z493,Z4167,(R Z7842 u64 64),Z493⟩,⟨(R u91 Z1375 91),Z4918,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2224,(R Z5644 u96 96),Z2224,Z2224⟩,⟨(R (R Z3207 u122 122) u125 125),Z6803,(R (R Z3207 u122 122) u125 125),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨Z724,(R Z4486 u112 112),Z724,Z724⟩,⟨(R u91 Z1590 91),Z5045,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2455,Z5802,Z2455,Z2455⟩,⟨Z3430,(R Z7079 u16 16),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3758,(R Z7447 u16 16),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1012 68),Z4732,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1887 53),(R (R Z5240 u96 96) u112 112),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2745 117),Z6146,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z295,(R Z4028 u78 78),(R Z7681 u64 64),Z295⟩,⟨Z1162,(R Z4843 u78 78),Z1162,Z1162⟩,⟨Z2026,Z5556,Z2026,Z2026⟩,⟨(R u57 Z3010 57),Z6538,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4211,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1418 u26 26) u27 27),Z4967,(R (R Z1418 u26 26) u27 27),(R (R Z1418 u26 26) u27 27)⟩,⟨(R Z2266 u42 42),Z5674,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3257,Z6870,Z3257,Z3257⟩⟩,⟨⟨Z743,Z4532,Z743,Z743⟩,⟨(R Z1628 u64 64),(R Z5066 u112 112),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2576,(R (R Z5843 u112 112) u120 120),Z2576,Z2576⟩,⟨Z3500,(R Z7193 u16 16),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3826,(R Z7468 u16 16),(R u68 Z160 68)⟩,⟨(R u117 Z1065 117),(R Z4754 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1942,(R Z5278 u112 112),Z1942,Z1942⟩,⟨(R u117 Z2784 117),Z6262,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z334,(R Z4072 u96 96),(R Z7765 u64 64),Z334⟩,⟨Z1184,(R Z4871 u78 78),Z1184,Z1184⟩,⟨Z2055,(R Z5583 u120 120),Z2055,Z2055⟩,⟨(R Z3073 u64 64),(R Z6650 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z602,(R Z4370 u96 96),Z602,Z602⟩,⟨(R (R Z1495 u89 89) u125 125),(R (R Z4987 u96 96) u120 120),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨Z2348,Z5699,Z2348,Z2348⟩,⟨Z3331,(R Z6940 u16 16),Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z4606 u120 120),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R u106 Z1746 106),(R Z5125 u96 96),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2639,Z5860,Z2639,Z2639⟩,⟨Z3583,(R Z7282 u64 64),Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3642,(R Z7397 u64 64),(R u1 Z14 1)⟩,⟨Z930,(R Z4678 u120 120),Z930,Z930⟩,⟨Z1814,(R (R Z5174 u112 112) u120 120),Z1814,Z1814⟩,⟨Z2675,Z5990,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z202 65),Z3876,Z7513,(R u65 Z202 65)⟩,⟨Z1115,(R (R Z4780 u78 78) u120 120),Z1115,Z1115⟩,⟨Z1973,(R Z5308 u120 120),Z1973,Z1973⟩,⟨(R u117 Z2845 117),Z6362,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4120,Z7820,(R u1 Z398 1)⟩,⟨(R u90 Z1325 90),(R (R Z4898 u78 78) u120 120),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2194,(R (R Z5632 u96 96) u112 112),Z2194,Z2194⟩,⟨Z3158,(R Z6733 u16 16),Z3158,Z3158⟩⟩,⟨⟨Z672,(R Z4446 u96 96),Z672,Z672⟩,⟨(R (R Z1550 u78 78) u96 96),Z5026,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R Z2423 u45 45),(R Z5739 u120 120),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3390,(R Z7026 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3691,(R Z7430 u16 16),(R u65 Z33 65)⟩,⟨(R u4 Z982 4),(R Z4711 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1851 68),Z5223,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2725 53),Z6066,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z253,(R Z3982 u78 78),(R Z7651 u64 64),Z253⟩,⟨Z1134,(R (R Z4827 u78 78) u96 96),Z1134,Z1134⟩,⟨Z2009,Z5527,Z2009,Z2009⟩,⟨(R u57 Z2922 57),Z6454,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z515,(R Z4176 u120 120),(R Z7850 u64 64),Z515⟩,⟨(R u91 Z1385 91),(R Z4924 u96 96),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2235,(R (R Z5648 u96 96) u120 120),Z2235,Z2235⟩,⟨(R Z3232 u64 64),Z6826,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z730 u16 16),Z4496,(R Z730 u16 16),(R Z730 u16 16)⟩,⟨Z1594,Z5050,Z1594,Z1594⟩,⟨(R Z2475 u64 64),Z5808,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3451,Z7131,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3763,(R (R Z7452 u16 16) u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,(R (R Z4738 u78 78) u96 96),Z1023,Z1023⟩,⟨(R u117 Z1907 117),(R Z5245 u96 96),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z6174 u16 16),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨Z304,(R (R Z4036 u78 78) u120 120),(R Z7696 u64 64),Z304⟩,⟨Z1169,(R Z4847 u78 78),Z1169,Z1169⟩,⟨Z2030,(R (R Z5568 u112 112) u120 120),Z2030,Z2030⟩,⟨(R u121 Z3027 121),Z6570,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4228 u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 (R u90 Z1424 90) 91),Z4973,(R u91 (R u90 Z1424 90) 91),(R u91 (R u90 Z1424 90) 91)⟩,⟨Z2278,Z5678,Z2278,Z2278⟩,⟨(R Z3261 u125 125),(R Z6880 u64 64),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z747,Z4544,Z747,Z747⟩,⟨(R (R Z1632 u16 16) u64 64),Z5072,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨Z2598,(R (R Z5847 u112 112) u120 120),Z2598,Z2598⟩,⟨Z3527,(R Z7197 u16 16),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3830,(R Z7474 u16 16),(R u68 Z164 68)⟩,⟨Z1082,(R Z4759 u78 78),Z1082,Z1082⟩,⟨Z1948,Z5282,Z1948,Z1948⟩,⟨(R u117 Z2788 117),(R Z6298 u16 16),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4080,Z7777,(R u4 Z346 4)⟩,⟨Z1197,(R Z4875 u78 78),Z1197,Z1197⟩,⟨(R Z2078 u112 112),(R Z5589 u96 96),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3084,Z6666,Z3084,Z3084⟩⟩,⟨⟨(R u109 Z638 109),Z4388,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R (R Z1499 u89 89) u125 125),Z4991,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨Z2368,(R Z5703 u120 120),Z2368,Z2368⟩,⟨Z3351,(R Z6944 u16 16),Z3351,Z3351⟩⟩,⟨⟨Z811,Z4620,Z811,Z811⟩,⟨Z1765,Z5132,Z1765,Z1765⟩,⟨Z2648,(R Z5865 u120 120),Z2648,Z2648⟩,⟨Z3591,(R Z7297 u16 16),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,(R (R Z7410 u16 16) u64 64),(R u65 Z20 65)⟩,⟨(R Z942 u27 27),Z4686,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1818,Z5178,Z1818,Z1818⟩,⟨Z2694,Z6006,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z212 65),Z3880,(R Z7538 u64 64),(R u65 Z212 65)⟩,⟨Z1119,(R (R Z4813 u78 78) u96 96),Z1119,Z1119⟩,⟨Z1977,Z5312,Z1977,Z1977⟩,⟨(R Z2857 u120 120),Z6382,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4136,(R Z7831 u64 64),(R (R Z436 u89 89) u105 105)⟩,⟨(R u90 (R Z1335 u89 89) 90),(R Z4902 u78 78),(R u90 (R Z1335 u89 89) 90),(R u90 (R Z1335 u89 89) 90)⟩,⟨Z2210,(R (R Z5636 u96 96) u112 112),Z2210,Z2210⟩,⟨(R Z3181 u64 64),(R Z6783 u16 16),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z716,(R (R Z4456 u96 96) u120 120),Z716,Z716⟩,⟨Z1557,(R Z5037 u112 112),Z1557,Z1557⟩,⟨(R u109 Z2441 109),(R Z5747 u120 120),(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3417,(R Z7035 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3721,(R Z7434 u16 16),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z989 4),(R Z4716 u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1859 68),Z5229,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2735 53),Z6078,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z270,(R (R Z3998 u78 78) u96 96),Z7661,Z270⟩,⟨Z1151,(R (R Z4833 u78 78) u96 96),Z1151,Z1151⟩,⟨Z2013,Z5531,Z2013,Z2013⟩,⟨(R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u125 125),Z6474,(R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u125 125),(R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨Z523,Z4198,Z523,Z523⟩,⟨(R u91 (R Z1389 u89 89) 91),(R Z4930 u112 112),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨(R Z2239 u105 105),(R Z5652 u96 96),(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨Z3237,Z6842,Z3237,Z3237⟩⟩,⟨⟨Z735,Z4506,Z735,Z735⟩,⟨(R u91 Z1598 91),Z5054,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2480 u16 16) u64 64),Z5814,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3462,(R Z7166 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3784,(R Z7458 u16 16),(R u4 Z144 4)⟩,⟨(R u53 Z1038 53),(R (R Z4744 u78 78) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5251 u112 112),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2756 53),Z6202,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z322,(R Z4046 u78 78),(R Z7731 u64 64),Z322⟩,⟨Z1176,(R Z4853 u78 78),Z1176,Z1176⟩,⟨Z2038,Z5572,Z2038,Z2038⟩,⟨(R u121 Z3037 121),Z6610,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4236,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1450,Z4977,Z1450,Z1450⟩,⟨(R u109 Z2323 109),(R Z5690 u112 112),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3312 u96 96) u120 120),(R Z6902 u16 16),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨Z751,Z4552,Z751,Z751⟩,⟨(R u65 Z1689 65),Z5110,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2607 u122 122),(R Z5851 u112 112),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3536,(R (R Z7201 u16 16) u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3858,(R (R Z7478 u16 16) u64 64),(R u68 Z168 68)⟩,⟨Z1093,(R (R Z4764 u78 78) u120 120),Z1093,Z1093⟩,⟨Z1959,(R (R Z5294 u112 112) u120 120),Z1959,Z1959⟩,⟨(R u53 Z2807 53),(R Z6314 u16 16),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4096 u112 112),Z7782,(R u68 Z365 68)⟩,⟨Z1203,(R (R Z4886 u78 78) u112 112),Z1203,Z1203⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z5596 u96 96),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3095,Z6678,Z3095,Z3095⟩⟩,⟨⟨(R u109 Z644 109),Z4402,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1504,Z4999,Z1504,Z1504⟩,⟨(R u106 Z2391 106),Z5707,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3357,Z6980,Z3357,Z3357⟩⟩,⟨⟨Z864,(R Z4656 u112 112),Z864,Z864⟩,⟨Z1782,Z5137,Z1782,Z1782⟩,⟨Z2661,(R Z5870 u120 120),Z2661,Z2661⟩,⟨Z3613,(R Z7304 u16 16),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3675,(R Z7420 u16 16),(R u65 Z25 65)⟩,⟨(R u91 Z958 91),(R Z4694 u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u4 Z1828 4),Z5182,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2713 u120 120),Z6022,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u65 Z219 65),Z3884,(R Z7587 u64 64),(R u65 Z219 65)⟩,⟨Z1124,(R (R Z4819 u78 78) u112 112),Z1124,Z1124⟩,⟨Z1995,(R Z5516 u96 96),Z1995,Z1995⟩,⟨(R Z2883 u64 64),(R Z6398 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R Z4162 u112 112),(R Z7836 u64 64),(R (R Z464 u26 26) u42 42)⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),Z4912,(R (R u90 (R Z1339 u89 89) 90) u122 122),(R (R u90 (R Z1339 u89 89) 90) u122 122)⟩,⟨Z2220,(R Z5640 u96 96),Z2220,Z2220⟩,⟨Z3199,(R Z6789 u16 16),Z3199,Z3199⟩⟩,⟨⟨Z720,(R Z4466 u96 96),Z720,Z720⟩,⟨Z1567,(R Z5041 u112 112),Z1567,Z1567⟩,⟨Z2445,(R (R Z5798 u112 112) u120 120),Z2445,Z2445⟩,⟨Z3424,(R Z7071 u16 16),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3729,(R Z7441 u16 16),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1004 68),Z4724,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1864 68),Z5233,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2740 117),(R Z6098 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4016 u78 78),Z7673,(R Z280 u78 78)⟩,⟨Z1157,(R (R Z4837 u78 78) u96 96),Z1157,Z1157⟩,⟨Z2021,Z5540,Z2021,Z2021⟩,⟨Z2999,(R Z6490 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u91 Z538 91),Z4206,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1394,Z4934,Z1394,Z1394⟩,⟨Z2248,Z5660,Z2248,Z2248⟩,⟨Z3246,Z6852,Z3246,Z3246⟩⟩,⟨⟨Z739,Z4518,Z739,Z739⟩,⟨Z1608,(R Z5060 u96 96),Z1608,Z1608⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5839 u112 112) u120 120),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3491,(R Z7188 u16 16),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3801,(R Z7463 u16 16),(R u4 Z155 4)⟩,⟨(R u117 Z1058 117),(R Z4748 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1931,Z5256,Z1931,Z1931⟩,⟨(R u53 Z2760 53),Z6218,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z329,Z4054,(R Z7747 u64 64),Z329⟩,⟨Z1180,(R Z4857 u78 78),Z1180,Z1180⟩,⟨Z2047,Z5579,Z2047,Z2047⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6630,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4246,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1472,(R Z4982 u96 96),Z1472,Z1472⟩,⟨(R (R u109 (R Z2342 u105 105) 109) u125 125),Z5695,(R (R u109 (R Z2342 u105 105) 109) u125 125),(R (R u109 (R Z2342 u105 105) 109) u125 125)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),Z6923,(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z756,(R Z4596 u112 112),Z756,Z756⟩,⟨(R Z1734 u42 42),(R (R Z5120 u96 96) u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2613,Z5856,Z2613,Z2613⟩,⟨Z3543,(R Z7264 u64 64),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3862,(R Z7483 u16 16),(R u68 Z172 68)⟩,⟨Z1102,(R Z4770 u78 78),Z1102,Z1102⟩,⟨Z1964,Z5298,Z1964,Z1964⟩,⟨(R u53 Z2817 53),(R Z6330 u16 16),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4104,Z7791,(R u68 Z372 68)⟩,⟨(R Z1229 u96 96),(R (R Z4890 u78 78) u120 120),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u106 Z2177 106),(R Z5606 u96 96),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z3099 u122 122),Z6694,(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨Z658,Z4410,Z658,Z658⟩,⟨Z1514,Z5006,Z1514,Z1514⟩,⟨Z2408,(R Z5721 u120 120),Z2408,Z2408⟩,⟨Z3375,Z7005,Z3375,Z3375⟩⟩,⟨⟨(R Z888 u26 26),(R Z4666 u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1790,Z5145,Z1790,Z1790⟩,⟨Z2666,Z5958,Z2666,Z2666⟩,⟨Z3619,Z7353,Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40462 ok40462)
