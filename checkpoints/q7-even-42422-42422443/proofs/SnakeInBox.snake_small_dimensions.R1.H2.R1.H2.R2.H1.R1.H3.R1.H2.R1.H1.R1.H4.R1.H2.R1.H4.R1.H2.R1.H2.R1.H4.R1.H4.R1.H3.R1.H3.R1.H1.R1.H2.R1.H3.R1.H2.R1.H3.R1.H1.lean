import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s29351 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490133) (lf 7674701303260138422298) (lf 90117)) (node (lf 55528894308389) (lf 126450682724380) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926681115941660810297348) (lf 8456732724) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266394310) (lf 846773495223779376) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1138699) (lf 3624108037) (lf 7010591500505180471332) (lf 1138699)) (node (lf 12550791339) (lf 8322416668) (lf 12550791339) (lf 12550791339)) (node (lf 44535388872717) (lf 112158642536524) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735119) (lf 7010402336126691033100) (lf 8523735119) (lf 8523735119))) (node (node (lf 7674638256168252850316) (lf 8925921332) (lf 8560226106682844512324) (lf 7674638256168252850316)) (node (lf 11215841098488869093392) (lf 1026907584781385758) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12544308436063486623812) (lf 126451354222688) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16443580633) (lf 7010456380421731205134) (lf 16443580633) (lf 16443580633))) (node (node (lf 50029859676187) (lf 116556688949255) (lf 50029859676187) (lf 50029859676187)) (node (lf 9224218816401005428890) (lf 837765195719196718) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224362949183415074970) (lf 1022413882503069718) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195173) (lf 7674701299961603538964) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335431) (lf 3375461) (lf 120957420437542) (lf 1335431)) (node (lf 56628540203047) (lf 102261024309276) (lf 56628540203047) (lf 56628540203047)) (node (lf 98530627489893313900199942) (lf 119855223881782) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638241449) (lf 1130517868027969592) (lf 15638241449) (lf 15638241449))) (node (node (lf 1155085) (lf 9060614172) (lf 8560118003799113007142) (lf 1155085)) (node (lf 97318390292621) (lf 783713204902936606) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306960629901) (lf 119854284357710) (lf 130306960629901) (lf 130306960629901)) (node (lf 811059) (lf 990874390789013516) (lf 811059) (lf 811059))) (node (node (lf 29139004465171) (lf 8926494772) (lf 29139004465171) (lf 29139004465171)) (node (lf 3959840787) (lf 94566321913900) (lf 3959840787) (lf 3959840787)) (node (lf 9003002018649834406084) (lf 1022395190134030348) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1711436586065756220) (lf 6936723447322287325198) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 981886983751221386) (lf 8926511200) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1564735) (lf 981880384734838830) (lf 1564735) (lf 1564735)) (node (lf 8523620383) (lf 1022420479841370138) (lf 8523620383) (lf 8523620383)) (node (lf 3309873) (lf 882793497961725974) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1613957) (lf 3408241) (lf 855787294031331388) (lf 1613957)) (node (lf 3288670247) (lf 126450682937372) (lf 3288670247) (lf 3288670247)) (node (lf 5973286983) (lf 981886979388588090) (lf 5973286983) (lf 5973286983)) (node (lf 1958115) (lf 138003474776124) (lf 1958115) (lf 1958115))) (node (node (lf 43432789811215) (lf 86869874556935) (lf 990896383437815856) (lf 43432789811215)) (node (lf 8707709976289488437388) (lf 837756397344473118) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62128917192783) (lf 981901274516242516) (lf 62128917192783) (lf 62128917192783)) (node (lf 1859763) (lf 7010501415318493364236) (lf 1859763) (lf 1859763))) (node (node (lf 84023517438318590189256710) (lf 8456159239) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638441930775) (lf 954857687458938924) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804250415255) (lf 1044959917515800588) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260681) (lf 990874391325884436) (lf 3260681) (lf 3260681))) (node (node (lf 34636696838159) (lf 8926511228) (lf 34636696838159) (lf 34636696838159)) (node (lf 105015844126878) (lf 918836583665713204) (lf 105015844126878) (lf 105015844126878)) (node (lf 811075) (lf 124807321747518) (lf 811075) (lf 811075)) (node (lf 3473723) (lf 6936804516513626652694) (lf 3473723) (lf 3473723)))) (node (node (node (lf 79791760605869320014184452) (lf 3473789) (lf 936857584882286662) (lf 79791760605869320014184452)) (node (lf 12416589993) (lf 117656200593436) (lf 12416589993) (lf 12416589993)) (node (lf 15638077641) (lf 1035930175722487866) (lf 15638077641) (lf 15638077641)) (node (lf 7315693645) (lf 1022435875957178438) (lf 7315693645) (lf 7315693645))) (node (node (lf 1140973581) (lf 94565516541959) (lf 7674728343549600366652) (lf 1140973581)) (node (lf 131403519221903) (lf 86869874950174) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839151171) (lf 8486529212276024311894) (lf 5839151171) (lf 5839151171)) (node (lf 7986798679) (lf 990896381021896716) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825410069) (lf 117656670355534) (lf 3825410069) (lf 3825410069)) (node (lf 1515673) (lf 94566456721452) (lf 1515673) (lf 1515673)) (node (lf 12691792317210438467608) (lf 1022413882368851988) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3227925) (lf 6936714443421567451156) (lf 3227925) (lf 3227925))) (node (node (lf 855771900802187406) (lf 94566321848348) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 855787295642878112) (lf 116555749425204) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 9003074085041039229124) (lf 1022424878559035428) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211591) (lf 846764701211131930) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 155659) (lf 3277145) (lf 792723705108496420) (lf 155659)) (node (lf 88255274414891845003001860) (lf 102258474139676) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907840311491) (lf 102262903357494) (lf 125907840311491) (lf 125907840311491)) (node (lf 1908841) (lf 1022425978875985968) (lf 1908841) (lf 1908841))) (node (node (lf 5033271307) (lf 112159246352412) (lf 7674692301558441803812) (lf 5033271307)) (node (lf 26941055131661) (lf 6862963501421172195358) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249124496039062568972) (lf 963886874261880910) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040902830) (lf 6124985642184786214924) (lf 16040902830) (lf 16040902830))) (node (node (lf 1812127763) (lf 116557158711348) (lf 1812127763) (lf 1812127763)) (node (lf 11879702701) (lf 86869875228702) (lf 11879702701) (lf 11879702701)) (node (lf 12544308436063486509076) (lf 8456634464) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1908921) (lf 828750301896310798) (lf 1908921) (lf 1908921))) (node (node (lf 85232590957988797898440714) (lf 117656670568534) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 33539064504349) (lf 918829987938271278) (lf 33539064504349) (lf 33539064504349)) (node (lf 14832845004) (lf 1022424877619511318) (lf 14832845004) (lf 14832845004)) (node (lf 3326245) (lf 990899680093700116) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597579) (lf 3506533) (lf 855780696961564720) (lf 1597579)) (node (lf 88859811120685952419553286) (lf 102263037575196) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 118210990497987) (lf 8322285622) (lf 118210990497987) (lf 118210990497987)) (node (lf 893003) (lf 1044959920468590648) (lf 893003) (lf 893003))) (node (node (lf 42334217805837) (lf 9060728860) (lf 990896382766727206) (lf 42334217805837)) (node (lf 97318390243469) (lf 86866653511710) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132620) (lf 7516979278) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056437) (lf 990876589812301836) (lf 2056437) (lf 2056437))) (node (node (lf 46732801187861) (lf 8926117942) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538661834773) (lf 94564442882092) (lf 33538661834773) (lf 33538661834773)) (node (lf 9003002017000365523092) (lf 124805308317708) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14093884496544902529086) (lf 990888684574605326) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 33537050976269) (lf 125353252061284) (lf 33537050976269) (lf 33537050976269)) (node (lf 34638576082975) (lf 95665968119854) (lf 34638576082975) (lf 34638576082975)) (node (lf 8523571279) (lf 1022431474957811738) (lf 8523571279) (lf 8523571279)) (node (lf 3522869) (lf 120957017702422) (lf 3522869) (lf 3522869)))) (node (node (node (lf 581639) (lf 3391859) (lf 120958896832572) (lf 581639)) (node (lf 3825541157) (lf 963886874261880860) (lf 3825541157) (lf 3825541157)) (node (lf 7047028805) (lf 102262903521338) (lf 7047028805) (lf 7047028805)) (node (lf 1859787) (lf 1130517868430622782) (lf 1859787) (lf 1859787))) (node (node (lf 81605370651179753903570950) (lf 94561490010119) (lf 990895284463042616) (lf 81605370651179753903570950)) (node (lf 26941189349391) (lf 837756400431480862) (lf 26941189349391) (lf 26941189349391)) (node (lf 101553901350691461298454544) (lf 116556554829908) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8389566565) (lf 7010555458514021908492) (lf 8389566565) (lf 8389566565))) (node (node (lf 118207768879251) (lf 102263507648570) (lf 118207768879251) (lf 118207768879251)) (node (lf 93694038668630720082395158) (lf 8412697176895033917484) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 972895731106496662) (lf 1022418280012775438) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3195149) (lf 7231817312605183361044) (lf 3195149) (lf 3195149))) (node (node (lf 88521357615255) (lf 86867861291036) (lf 88521357615255) (lf 88521357615255)) (node (lf 1564857) (lf 102262098051124) (lf 1564857) (lf 1564857)) (node (lf 1859747) (lf 124808529707088) (lf 1859747) (lf 1859747)) (node (lf 3277119) (lf 7305757412386998288406) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1646727) (lf 3383707) (lf 972891879459455056) (lf 1646727)) (node (lf 1400875) (lf 119855089664028) (lf 1400875) (lf 1400875)) (node (lf 5167996995) (lf 1026922978078392378) (lf 5167996995) (lf 5167996995)) (node (lf 7315497005) (lf 1130522267685158992) (lf 7315497005) (lf 7315497005))) (node (node (lf 5435957261) (lf 95666437537838) (lf 990900782289698876) (lf 5435957261)) (node (lf 105015105872015) (lf 954849990877544478) (lf 105015105872015) (lf 105015105872015)) (node (lf 14295916739) (lf 117656200904790) (lf 14295916739) (lf 14295916739)) (node (lf 2023655) (lf 990906276626694156) (lf 2023655) (lf 2023655))) (node (node (lf 10805780631) (lf 9060483150) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124558541550665770) (lf 981880382318608430) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564384921) (lf 1022424877485293588) (lf 14564384921) (lf 14564384921)) (node (lf 3162391) (lf 6936768486617095995412) (lf 3162391) (lf 3162391))) (node (node (lf 10805829777) (lf 963865983540641820) (lf 10805829777) (lf 10805829777)) (node (lf 13356277955) (lf 119853210615860) (lf 13356277955) (lf 13356277955)) (node (lf 9003074083391570215076) (lf 1022418281623388198) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375437) (lf 972865490777735194) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 548899) (lf 3440987) (lf 936838893184614436) (lf 548899)) (node (lf 774711505958748292) (lf 119852807667740) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 125908377247941) (lf 6443089974) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129454227529) (lf 1130522265537675312) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 11476770955) (lf 117656804573212) (lf 990899681167441956) (lf 11476770955)) (node (lf 26941055082509) (lf 774706005782396958) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849485) (lf 981902372551442510) (lf 121509793849485) (lf 121509793849485)) (node (lf 13577312605488510992432) (lf 7231790286609372577804) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14161191059) (lf 6442876935) (lf 14161191059) (lf 14161191059)) (node (lf 11879686289) (lf 8412499018511429255212) (lf 11879686289) (lf 11879686289)) (node (lf 121510599237829) (lf 125352647983204) (lf 121510599237829) (lf 121510599237829)) (node (lf 1024123) (lf 891800696679612430) (lf 1024123) (lf 1024123))) (node (node (lf 120407194820747) (lf 117656804900950) (lf 120407194820747) (lf 120407194820747)) (node (lf 68723570860061) (lf 1026916379263615022) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510305359) (lf 1022435872735952918) (lf 6510305359) (lf 6510305359)) (node (lf 3260711) (lf 6936669408524805292054) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7158066364012550996100) (lf 3539303) (lf 120958091526192) (lf 7158066364012550996100)) (node (lf 127005338427555) (lf 112156629106716) (lf 127005338427555) (lf 127005338427555)) (node (lf 963880284776317062) (lf 126452293746742) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 811051) (lf 1130511271226540092) (lf 811051) (lf 811051))) (node (node (lf 81000834017453136398098436) (lf 86870344515614) (lf 8560118009296671146032) (lf 81000834017453136398098436)) (node (lf 103915460010125) (lf 86869874737182) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523106831) (lf 125352782102606) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056439) (lf 846764700271607820) (lf 2056439) (lf 2056439))) (node (node (lf 83418980840616371656237060) (lf 8926265398) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 33538661720085) (lf 837764095133827116) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973401671) (lf 1022418279878557708) (lf 5973401671) (lf 5973401671)) (node (lf 3326211) (lf 7674692289463813898254) (lf 3326211) (lf 3326211))) (node (node (lf 1279055281468375052) (lf 126452159528965) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 69823216672815) (lf 95665968250926) (lf 69823216672815) (lf 69823216672815)) (node (lf 5839118367) (lf 124809334964250) (lf 5839118367) (lf 5839118367)) (node (lf 3178809) (lf 6494001593950499291158) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1630343) (lf 3309943) (lf 936853186835775550) (lf 1630343)) (node (lf 7046897705) (lf 116555749425180) (lf 7046897705) (lf 7046897705)) (node (lf 13490512069) (lf 8043744288718243676218) (lf 13490512069) (lf 13490512069)) (node (lf 1663147) (lf 1022425980218163268) (lf 1663147) (lf 1663147))) (node (node (lf 96217938927759) (lf 918828890909671468) (lf 990900782021263416) (lf 96217938927759)) (node (lf 34637904994319) (lf 918821191845249054) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912656949392) (lf 116556689277012) (lf 114912656949392) (lf 114912656949392)) (node (lf 7852564533) (lf 7010591487311040937996) (lf 7852564533) (lf 7852564533))) (node (node (lf 7895918115861830975622) (lf 112159246368844) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772813353) (lf 94566322274348) (lf 31339772813353) (lf 31339772813353)) (node (lf 1108003719927611542) (lf 1022431474152505358) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3162383) (lf 828750302298963988) (lf 3162383) (lf 3162383))) (node (node (lf 105014166282391) (lf 94561624227868) (lf 105014166282391) (lf 105014166282391)) (node (lf 1548473) (lf 112156629106740) (lf 1548473) (lf 1548473)) (node (lf 107598678076773038304280644) (lf 15235514528) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3490115) (lf 8560136009401529499670) (lf 3490115) (lf 3490115)))) (node (node (node (lf 1646725) (lf 3539327) (lf 1044953871544025176) (lf 1646725)) (node (lf 3959808043) (lf 7516979228) (lf 3959808043) (lf 3959808043)) (node (lf 6107521035) (lf 102263038115898) (lf 6107521035) (lf 6107521035)) (node (lf 1957999) (lf 124809335472216) (lf 1957999) (lf 1957999))) (node (node (lf 11879456911) (lf 954858787440328750) (lf 1044956072446328892) (lf 11879456911)) (node (lf 8781505959783715651750) (lf 963857190132301854) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134419) (lf 1026940569324912730) (lf 14430134419) (lf 14430134419)) (node (lf 2023641) (lf 990873291411587086) (lf 2023641) (lf 2023641))) (node (node (lf 12416393365) (lf 8926511182) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124557991190806554) (lf 837765192095285294) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1794139) (lf 1130522263658627092) (lf 1794139) (lf 1794139)) (node (lf 3293463) (lf 990893083023835156) (lf 3293463) (lf 3293463))) (node (node (lf 11208532131) (lf 3624304668) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 125351037239348) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798886) (lf 1022425978204897318) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457359) (lf 6936768489915630878746) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335429) (lf 3162463) (lf 828753601639153702) (lf 1335429)) (node (lf 1026915284316102788) (lf 8456159260) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8412670172895966150788) (lf 116556688949302) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108608659625) (lf 1022420481854636088) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 13624270987) (lf 9060483100) (lf 990888686185218086) (lf 13624270987)) (node (lf 90673421238059478307651620) (lf 783713201815928862) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121510062301325) (lf 117655261069390) (lf 121510062301325) (lf 121510062301325)) (node (lf 958515) (lf 720658413146783756) (lf 958515) (lf 958515))) (node (node (lf 12013756563) (lf 126452897726516) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 981879282806980652) (lf 3959857203) (lf 3959857203)) (node (lf 119311307415701) (lf 126452293927014) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056411) (lf 1044923084010487822) (lf 2056411) (lf 2056411))) (node (node (lf 837756402512576650) (lf 126450683084805) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 68723570745373) (lf 954858786970566702) (lf 68723570745373) (lf 68723570745373)) (node (lf 8523620439) (lf 124805308432410) (lf 8523620439) (lf 8523620439)) (node (lf 3522861) (lf 792721505414152214) (lf 3522861) (lf 3522861)))) (node (node (node (lf 565253) (lf 3359083) (lf 936849888300892216) (lf 565253)) (node (lf 1035923583082487942) (lf 117653516173340) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1035945575395639430) (lf 918836583800078394) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941731) (lf 1130517868296405052) (lf 1941731) (lf 1941731))) (node (node (lf 918813498284261508) (lf 86870479077406) (lf 7674692308155511570480) (lf 918813498284261508)) (node (lf 8707709976289488486564) (lf 86867861487646) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100949364581849158054887438) (lf 8456634446) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2056419) (lf 972865489838211084) (lf 2056419) (lf 2056419))) (node (node (lf 116558434312324) (lf 9060614198) (lf 116558434312324) (lf 116558434312324)) (node (lf 93091568025196665124454420) (lf 837764097147093036) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5839052823) (lf 1022431474018287628) (lf 5839052823) (lf 5839052823)) (node (lf 3383707) (lf 720658413683654676) (lf 3383707) (lf 3383707))) (node (node (lf 2080595991) (lf 8926494832) (lf 2080595991) (lf 2080595991)) (node (lf 12819325103) (lf 6442893364) (lf 12819325103) (lf 12819325103)) (node (lf 6510288977) (lf 124805711134758) (lf 6510288977) (lf 6510288977)) (node (lf 3309881) (lf 7674593214670058078230) (lf 3309881) (lf 3309881)))) (node (node (node (lf 598033) (lf 3375485) (lf 891820489096872004) (lf 598033)) (node (lf 15637749927) (lf 1026938369496236060) (lf 15637749927) (lf 15637749927)) (node (lf 14027399365) (lf 981886979791339578) (lf 14027399365) (lf 14027399365)) (node (lf 8389533805) (lf 138003474841668) (lf 8389533805) (lf 8389533805))) (node (node (lf 783705509597364358) (lf 1026915281966759980) (lf 7305766440476973973564) (lf 783705509597364358)) (node (lf 105015240155303) (lf 981871586225799198) (lf 105015240155303) (lf 105015240155303)) (node (lf 1728595) (lf 1035945568885276758) (lf 1728595) (lf 1728595)) (node (lf 16443547861) (lf 7969840193544191967244) (lf 16443547861) (lf 16443547861))) (node (node (lf 1253401) (lf 112159112527948) (lf 1253401) (lf 1253401)) (node (lf 11511025036863824265240) (lf 1026915281496997932) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12691792317210438565960) (lf 1022401787740766228) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3293455) (lf 972865490375082004) (lf 3293455) (lf 3293455))) (node (node (lf 105014032031887) (lf 981879282806915100) (lf 105014032031887) (lf 105014032031887)) (node (lf 12416589985) (lf 8322138164) (lf 12416589985) (lf 12416589985)) (node (lf 134705812644037) (lf 1022413883442593828) (lf 134705812644037) (lf 134705812644037)) (node (lf 3260741) (lf 990906277297782806) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1384601) (lf 95666571690012) (lf 6936768495413189017636) (lf 1384601)) (node (lf 11611234467) (lf 125352647884828) (lf 11611234467) (lf 11611234467)) (node (lf 14698504387) (lf 963882476886474828) (lf 14698504387) (lf 14698504387)) (node (lf 7584210991) (lf 6124958620587021942796) (lf 7584210991) (lf 7584210991))) (node (node (lf 14026940557) (lf 95666438012974) (lf 8560226103384309628990) (lf 14026940557)) (node (lf 8781505959233624260750) (lf 1026907583170740254) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972369429) (lf 119855224160346) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577667257) (lf 7010438366023221690382) (lf 16577667257) (lf 16577667257))) (node (node (lf 14564139161) (lf 1035944469373550597) (lf 14564139161) (lf 14564139161)) (node (lf 102816351084699) (lf 95665028251694) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733373595) (lf 1022401787874983958) (lf 121510733373595) (lf 121510733373595)) (node (lf 3375389) (lf 7969840197942238478356) (lf 3375389) (lf 3375389))) (node (node (lf 12013887651) (lf 116553870114844) (lf 12013887651) (lf 12013887651)) (node (lf 55530505183301) (lf 125352782102580) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805324288199) (lf 1044959919260631078) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342673) (lf 7674692296060883664922) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 90119) (lf 3178841) (lf 990896381961420826) (lf 90119)) (node (lf 55528894341157) (lf 7516618780) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115943860034904068) (lf 963872580610506806) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9076870068535266394278) (lf 1130506872374657072) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1006739467) (lf 8925921308) (lf 990893084097576996) (lf 1006739467)) (node (lf 12550758563) (lf 8456634396) (lf 12550758563) (lf 12550758563)) (node (lf 12249124497688531386436) (lf 112158508449868) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523735087) (lf 990869992742436876) (lf 8523735087) (lf 8523735087))) (node (node (lf 1204243) (lf 9060139060) (lf 8560262135479863541828) (lf 1204243)) (node (lf 91882494582086001678942224) (lf 1026907584915603486) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12544182333624451366932) (lf 126452159529056) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16443580601) (lf 990876589946519566) (lf 16443580601) (lf 16443580601))) (node (node (lf 50031738724379) (lf 117654187327493) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227823600260169882) (lf 837765196524503086) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1126020317460381850) (lf 1022418280549646358) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3227941) (lf 7969849205141493235732) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597575) (lf 3391845) (lf 1044926383753330726) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 1026922976333217820) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217785703672605851654) (lf 125351037239350) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1049465172316979368) (lf 1130522266074546232) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 42333143932939) (lf 8926494748) (lf 7010609516003201613862) (lf 42333143932939)) (node (lf 95119232770189) (lf 783713205037154334) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132676) (lf 119855089664078) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 679987) (lf 720660612170072076) (lf 679987) (lf 679987))) (node (node (lf 46732801122323) (lf 8926511156) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550824099) (lf 94566456131628) (lf 12550824099) (lf 12550824099)) (node (lf 8117540287063797563540) (lf 1022398488668962828) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1711436586065690684) (lf 990883187016384526) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 15944730714125) (lf 8456503303) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576148527) (lf 1026916379263762478) (lf 34638576148527) (lf 34638576148527)) (node (lf 6107619407) (lf 1130507970409906202) (lf 6107619407) (lf 6107619407)) (node (lf 3375413) (lf 891800697216483350) (lf 3375413) (lf 3375413)))) (node (node (node (lf 122887) (lf 3457393) (lf 882808891795603516) (lf 122887)) (node (lf 3825541159) (lf 7516831772) (lf 3825541159) (lf 3825541159)) (node (lf 7047028807) (lf 102261024473146) (lf 7047028807) (lf 7047028807)) (node (lf 2056431) (lf 1044959920737026108) (lf 2056431) (lf 2056431))) (node (node (lf 43433863553039) (lf 86870479323166) (lf 7969876242132420296752) (lf 43433863553039)) (node (lf 1433647) (lf 7896044219945569435678) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 1026937269984690260) (lf 62128917192781) (lf 62128917192781)) (node (lf 1728691) (lf 7674584201973245181964) (lf 1728691) (lf 1728691))) (node (node (lf 84023517546404981246148614) (lf 9060728886) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772698647) (lf 8412679162496524402732) (lf 31339772698647) (lf 31339772698647)) (node (lf 118211661586583) (lf 124805308334094) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293449) (lf 720660612706942996) (lf 3293449) (lf 3293449))) (node (node (lf 2080563215) (lf 86865042718748) (lf 2080563215) (lf 2080563215)) (node (lf 12819341473) (lf 102259816349748) (lf 12819341473) (lf 12819341473)) (node (lf 1876195) (lf 138001461280830) (lf 1876195) (lf 1876195)) (node (lf 3522875) (lf 7674674279463350894614) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1187975) (lf 3506557) (lf 972886381901316166) (lf 1187975)) (node (lf 15637815465) (lf 119853210615836) (lf 15637815465) (lf 15637815465)) (node (lf 15638143177) (lf 102262098362426) (lf 15638143177) (lf 15638143177)) (node (lf 7315693613) (lf 124809335324742) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288473615) (lf 94566926483500) (lf 990899682778054716) (lf 3288473615)) (node (lf 105015105904807) (lf 7896161313535881281566) (lf 105015105904807) (lf 105015105904807)) (node (lf 6107586627) (lf 1026938371241181270) (lf 6107586627) (lf 6107586627)) (node (lf 7986798647) (lf 7674728317161321299980) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972893717) (lf 117656804573262) (lf 5972893717) (lf 5972893717)) (node (lf 1531963) (lf 95661135921198) (lf 1531963) (lf 1531963)) (node (lf 12691792317210304249880) (lf 1022418280415428628) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3277077) (lf 7010501419716539875348) (lf 3277077) (lf 3277077))) (node (node (lf 855771900802154638) (lf 94566456066076) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 4765294659) (lf 981902372551442484) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229092) (lf 1022425978070679588) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227975) (lf 855771900465889306) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286731) (lf 3293529) (lf 828752502127525924) (lf 286731)) (node (lf 125905424130211) (lf 112155286749212) (lf 125905424130211) (lf 125905424130211)) (node (lf 117111747322053) (lf 102263037575222) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129454243941) (lf 1022431476434206768) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1812062219) (lf 9060335644) (lf 990895283120865316) (lf 1812062219)) (node (lf 24741897609229) (lf 774706003769131038) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124497688531337228) (lf 116554675683406) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 62129856913489) (lf 6493920523659648335884) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10134659219) (lf 117656670355508) (lf 10134659219) (lf 10134659219)) (node (lf 11879702697) (lf 86869875327006) (lf 11879702697) (lf 11879702697)) (node (lf 119311307530437) (lf 8456732768) (lf 119311307530437) (lf 119311307530437)) (node (lf 1777849) (lf 846764700405825550) (lf 1777849) (lf 1777849))) (node (node (lf 102815008776339) (lf 117656200593413) (lf 102815008776339) (lf 102815008776339)) (node (lf 68723570860085) (lf 963865983540903982) (lf 68723570860085) (lf 68723570860085)) (node (lf 121510666338508) (lf 1022425977131155478) (lf 121510666338508) (lf 121510666338508)) (node (lf 3162407) (lf 990906277163565076) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335443) (lf 3408231) (lf 882802294725836848) (lf 1335443)) (node (lf 96218610196643) (lf 112155421147164) (lf 96218610196643) (lf 96218610196643)) (node (lf 127007083520195) (lf 8456503350) (lf 127007083520195) (lf 127007083520195)) (node (lf 892971) (lf 1022421581634715708) (lf 892971) (lf 892971))) (node (node (lf 80999653353768227677749252) (lf 774706006252159006) (lf 990906278371524646) (lf 80999653353768227677749252)) (node (lf 130304007577765) (lf 963857187447668766) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854107422429315212) (lf 8322285646) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007267) (lf 747685508469276684) (lf 2007267) (lf 2007267))) (node (node (lf 83417800140907063963435012) (lf 116557158711350) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538930286629) (lf 1026915279751790636) (lf 33538930286629) (lf 33538930286629)) (node (lf 9003002018649834291348) (lf 1022407284762116108) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3162371) (lf 7969822180245194080270) (lf 3162371) (lf 3162371))) (node (node (lf 1279055281468424212) (lf 125353252077668) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 69823216705583) (lf 1026916381008625710) (lf 69823216705583) (lf 69823216705583)) (node (lf 6107553823) (lf 1130517866014703642) (lf 6107553823) (lf 6107553823)) (node (lf 3359031) (lf 1044923084547358742) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1171591) (lf 3424627) (lf 1044938478381236284) (lf 1171591)) (node (lf 7046766629) (lf 116554675683356) (lf 7046766629) (lf 7046766629)) (node (lf 5973352521) (lf 102263037739066) (lf 5973352521) (lf 5973352521)) (node (lf 1859755) (lf 124809335259198) (lf 1859755) (lf 1859755))) (node (node (lf 81605370723237347941498886) (lf 94561624227845) (lf 8560136028093227171896) (lf 81605370723237347941498886)) (node (lf 34637904994343) (lf 837756400565698590) (lf 34637904994343) (lf 34637904994343)) (node (lf 101553901350691461164236816) (lf 116556689047636) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8389566549) (lf 7231916387398939181068) (lf 8389566549) (lf 8389566549))) (node (node (lf 118208171548823) (lf 1026922978548154426) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730989123407855654) (lf 981879284283686956) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108004270019068054) (lf 1022421578547707918) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3244301) (lf 990876590349172756) (lf 3244301) (lf 3244301))) (node (node (lf 88521357615247) (lf 86868935032860) (lf 88521357615247) (lf 88521357615247)) (node (lf 1564849) (lf 102262903357492) (lf 1564849) (lf 1564849)) (node (lf 1876069) (lf 138002669240400) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 7674692293861860409366) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1187973) (lf 3408255) (lf 120960239009872) (lf 1187973)) (node (lf 3154485291) (lf 119855223881756) (lf 3154485291) (lf 3154485291)) (node (lf 6107537483) (lf 1035930177333149754) (lf 6107537483) (lf 6107537483)) (node (lf 15906676941) (lf 120960238510160) (lf 15906676941) (lf 15906676941))) (node (node (lf 5436219409) (lf 837765197128482862) (lf 990906279847919676) (lf 5436219409)) (node (lf 131403384938639) (lf 8043744273325080887326) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916691) (lf 119854284406874) (lf 14295916691) (lf 14295916691)) (node (lf 2023639) (lf 720657313769357326) (lf 2023639) (lf 2023639))) (node (node (lf 12416393367) (lf 126450682937349) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550665754) (lf 1026916379263402030) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564368585) (lf 1130511268542185492) (lf 14564368585) (lf 14564368585)) (node (lf 3211543) (lf 7010555462912068419604) (lf 3211543) (lf 3211543))) (node (node (lf 88521290481808) (lf 95663954444316) (lf 88521290481808) (lf 88521290481808)) (node (lf 14161584323) (lf 1035947767908483124) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 1022420480646676518) (lf 1892455) (lf 1892455)) (node (lf 3440973) (lf 120957017735194) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473755) (lf 972867690203643940) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 6442893340) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7822338331541218279556) (lf 7516831798) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13282128667113555558440) (lf 124809335144496) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13624254603) (lf 119855827861532) (lf 1044956070835716132) (lf 13624254603)) (node (lf 33538393350157) (lf 783713200071098398) (lf 33538393350157) (lf 33538393350157)) (node (lf 121510062301381) (lf 117654187327566) (lf 121510062301381) (lf 121510062301381)) (node (lf 13577312605488510795824) (lf 7674512144379207122956) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403111059) (lf 125353251864628) (lf 10403111059) (lf 10403111059)) (node (lf 797232803100295312) (lf 783720901618548780) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 134705007239381) (lf 125352782200932) (lf 134705007239381) (lf 134705007239381)) (node (lf 1040507) (lf 936836692953399310) (lf 1040507) (lf 1040507))) (node (node (lf 120409073901723) (lf 119855693693018) (lf 120409073901723) (lf 120409073901723)) (node (lf 33538661785629) (lf 1035923578652573742) (lf 33538661785629) (lf 33538661785629)) (node (lf 8523620443) (lf 124809334931478) (lf 8523620443) (lf 8523620443)) (node (lf 3309863) (lf 7010456384819777716246) (lf 3309863) (lf 3309863)))) (node (node (node (lf 106501) (lf 3228009) (lf 1044931881311469616) (lf 106501)) (node (lf 783718705347707014) (lf 112157702848540) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1035937878814244998) (lf 8322416694) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 614443) (lf 1022425979681292348) (lf 614443) (lf 614443))) (node (node (lf 112711552835723) (lf 837756401035460638) (lf 7010609521500759752752) (lf 112711552835723)) (node (lf 130304812884133) (lf 837756396002263070) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449747535) (lf 126451354222670) (lf 7449747535) (lf 7449747535)) (node (lf 2023651) (lf 855771899526365196) (lf 2023651) (lf 2023651))) (node (node (lf 83572884127876) (lf 125353251864630) (lf 83572884127876) (lf 83572884127876)) (node (lf 93091568025198314593337380) (lf 8412553061706957799468) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7986683991) (lf 1022420478901846028) (lf 7986683991) (lf 7986683991)) (node (lf 3416479) (lf 990895281644470286) (lf 3416479) (lf 3416479))) (node (node (lf 1302559) (lf 126452293746693) (lf 1302559) (lf 1302559)) (node (lf 69823216672799) (lf 95665968349230) (lf 69823216672799) (lf 69823216672799)) (node (lf 8523538463) (lf 138003474497562) (lf 8523538463) (lf 8523538463)) (node (lf 3211577) (lf 6789149499130388987926) (lf 3211577) (lf 3211577)))) (node (node (node (lf 139271) (lf 3449251) (lf 972881983854805054) (lf 139271)) (node (lf 11342766245) (lf 116556688949276) (lf 11342766245) (lf 11342766245)) (node (lf 14027399367) (lf 963872581281824826) (lf 14027399367) (lf 14027399367)) (node (lf 9224444023323630321834) (lf 1022431477776384068) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 96217938911371) (lf 94566926106668) (lf 990906279579484216) (lf 96217938911371)) (node (lf 61027123601455) (lf 918821193858514974) (lf 61027123601455) (lf 61027123601455)) (node (lf 14027423888) (lf 981902372954128470) (lf 14027423888) (lf 14027423888)) (node (lf 7852433461) (lf 990893082486964236) (lf 7852433461) (lf 7852433461))) (node (node (lf 963853893275631750) (lf 954875280114745420) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 31339772813337) (lf 94566456492076) (lf 31339772813337) (lf 31339772813337)) (node (lf 1777753) (lf 1130517865209397262) (lf 1777753) (lf 1777753)) (node (lf 3211535) (lf 846764700808478740) (lf 3211535) (lf 3211535))) (node (node (lf 105014166282383) (lf 837764092583575580) (lf 105014166282383) (lf 105014166282383)) (node (lf 12685025441) (lf 117653516173364) (lf 12685025441) (lf 12685025441)) (node (lf 107598678076773038304280612) (lf 16846127264) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178821) (lf 7674701301061115166742) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1253521) (lf 86870344319004) (lf 127558114082920) (lf 1253521)) (node (lf 3959775267) (lf 8322285596) (lf 3959775267) (lf 3959775267)) (node (lf 13758980291) (lf 112158508171340) (lf 13758980291) (lf 13758980291)) (node (lf 7584211047) (lf 127558584336488) (lf 7584211047) (lf 7584211047))) (node (node (lf 14026940559) (lf 95666437881902) (lf 7674728344649111994430) (lf 14026940559)) (node (lf 8781442908838841073806) (lf 981871586628550686) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698569923) (lf 1026940570264436826) (lf 14698569923) (lf 14698569923)) (node (lf 2023609) (lf 720658413281001486) (lf 2023609) (lf 2023609))) (node (node (lf 14563877013) (lf 9060728910) (lf 14563877013) (lf 14563877013)) (node (lf 105016045559963) (lf 954858784151748654) (lf 105016045559963) (lf 105016045559963)) (node (lf 6107521051) (lf 124809334915092) (lf 6107521051) (lf 6107521051)) (node (lf 3326231) (lf 8560117993903508357140) (lf 3326231) (lf 3326231))) (node (node (lf 11476967587) (lf 102258474123292) (lf 11476967587) (lf 11476967587)) (node (lf 8338874188302428700867) (lf 7516979252) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563297027211302) (lf 1022431475763118118) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178833) (lf 990888685379911706) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 846768000148668454) (lf 1597573)) (node (lf 1368103) (lf 918836583665713180) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167501956) (lf 117654187327542) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15638257865) (lf 1130506872911527992) (lf 15638257865) (lf 15638257865))) (node (node (lf 11476885643) (lf 125353251864604) (lf 8560081975002093977638) (lf 11476885643)) (node (lf 90673421238059478307651596) (lf 7895990176750040891422) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306155323533) (lf 117656066375758) (lf 130306155323533) (lf 130306155323533)) (node (lf 974947) (lf 6124994649384040972300) (lf 974947) (lf 974947))) (node (node (lf 14161240211) (lf 7516618757) (lf 14161240211) (lf 14161240211)) (node (lf 3557187619) (lf 94564442865708) (lf 3557187619) (lf 3557187619)) (node (lf 134704738771093) (lf 8456732784) (lf 134704738771093) (lf 134704738771093)) (node (lf 2056379) (lf 6493992582353198022670) (lf 2056379) (lf 2056379))) (node (node (lf 981871590588432522) (lf 7516979205) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 11658617006051033448476) (lf 963865984212058158) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 6510272543) (lf 137999447965722) (lf 6510272543) (lf 6510272543)) (node (lf 3178801) (lf 828750302433181718) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1155205) (lf 3457387) (lf 972878685319921720) (lf 1155205)) (node (lf 1035923583015338118) (lf 119852807864348) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1646665) (lf 918836585008037946) (lf 1646665) (lf 1646665)) (node (lf 2056429) (lf 1130522266342981692) (lf 2056429) (lf 2056429))) (node (node (lf 918828891447050372) (lf 1035914782559158277) (lf 7969840213335401267248) (lf 918828891447050372)) (node (lf 8707655931444491223180) (lf 86868935229470) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1712209) (lf 8456732750) (lf 1712209) (lf 1712209)) (node (lf 2056403) (lf 120957017620492) (lf 2056403) (lf 2056403))) (node (node (lf 1237015) (lf 8321941509) (lf 1237015) (lf 1237015)) (node (lf 93091568025198314593222676) (lf 918828890439909420) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441748167) (lf 1022435872064864268) (lf 119311441748167) (lf 119311441748167)) (node (lf 3178761) (lf 6051207677487115059220) (lf 3178761) (lf 3178761))) (node (node (lf 34636696870927) (lf 9060712560) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819325087) (lf 7516635188) (lf 12819325087) (lf 12819325087)) (node (lf 193520556769360) (lf 124806382223408) (lf 193520556769360) (lf 193520556769360)) (node (lf 3359035) (lf 990883187553255446) (lf 3359035) (lf 3359035)))) (node (node (node (lf 335897) (lf 3391869) (lf 972885282389688388) (lf 335897)) (node (lf 11879653541) (lf 1035945568885194780) (lf 11879653541) (lf 11879653541)) (node (lf 14564270277) (lf 981886980865081402) (lf 14564270277) (lf 14564270277)) (node (lf 7584194637) (lf 1044959921273897028) (lf 7584194637) (lf 7584194637))) (node (node (lf 783713206245908614) (lf 1026915282100977708) (lf 7674701321951836094524) (lf 783713206245908614)) (node (lf 97318524477583) (lf 86867861684254) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839167571) (lf 117655261151318) (lf 5839167571) (lf 5839167571)) (node (lf 8523800679) (lf 990895281510252556) (lf 8523800679) (lf 8523800679))) (node (node (lf 1677910037) (lf 112159112544332) (lf 1677910037) (lf 1677910037)) (node (lf 1405154423445192728) (lf 1035922480751755308) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 103971162662587912732344344) (lf 124805308383252) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3326223) (lf 120957017686036) (lf 3326223) (lf 3326223))) (node (node (lf 7010483411371519295630) (lf 94564442800156) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1515697) (lf 8456355892) (lf 1515697) (lf 1515697)) (node (lf 134705812644005) (lf 1022418281489170468) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293509) (lf 747685509408800794) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1646745) (lf 8925904924) (lf 7010555471708161441828) (lf 1646745)) (node (lf 12550774955) (lf 125352782102556) (lf 12550774955) (lf 12550774955)) (node (lf 14698504331) (lf 963882478899740748) (lf 14698504331) (lf 14698504331)) (node (lf 8523735143) (lf 6493893502061884063756) (lf 8523735143) (lf 8523735143))) (node (node (lf 11879587985) (lf 95666572230702) (lf 7674737355146901635140) (lf 11879587985)) (node (lf 1450033) (lf 86868935573534) (lf 1450033) (lf 1450033)) (node (lf 46734814781461) (lf 125351842578528) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007273) (lf 990874390923231246) (lf 2007273) (lf 2007273))) (node (node (lf 7969822190145161576596) (lf 116557158940756) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9224227824150620029098) (lf 95665833558062) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1126020867820241098) (lf 124805308399638) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3490077) (lf 990895282047123476) (lf 3490077) (lf 3490077))) (node (node (lf 8338730055520019054755) (lf 117653515960348) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042086981) (lf 126452293746740) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805324288167) (lf 1022418282294476848) (lf 135805324288167) (lf 135805324288167)) (node (lf 3375445) (lf 7969840201240773361690) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 155655) (lf 3211609) (lf 990906277566218266) (lf 155655)) (node (lf 88253503491431971867082756) (lf 8321925148) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111478853827) (lf 981886979388424246) (lf 117111478853827) (lf 117111478853827)) (node (lf 9076843046387410583718) (lf 1022421580829409328) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1812045835) (lf 102263507337244) (lf 8560118002699601379364) (lf 1812045835)) (node (lf 12550758539) (lf 8456732700) (lf 12550758539) (lf 12550758539)) (node (lf 12248998395249496195084) (lf 112158642667596) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7449731119) (lf 720657313635139596) (lf 7449731119) (lf 7449731119))) (node (node (lf 1543675923) (lf 102263507337268) (lf 8560226107782356140102) (lf 1543675923)) (node (lf 11216124826914795094032) (lf 1035914784170360862) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12544308436063486623764) (lf 126452293746784) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16443449529) (lf 747685508603494414) (lf 16443449529) (lf 16443449529))) (node (node (lf 50031738740763) (lf 117656670437462) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548349) (lf 837765196658720814) (lf 1548349) (lf 1548349)) (node (lf 121510733455565) (lf 1022420479572934678) (lf 121510733455565) (lf 121510733455565)) (node (lf 3260709) (lf 990896381558767636) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1204363) (lf 3424613) (lf 828759099197292592) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 102262098051100) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 126450683084854) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909421) (lf 124809335210040) (lf 909421) (lf 909421))) (node (node (lf 24740957921293) (lf 8926511132) (lf 990895283255083046) (lf 24740957921293)) (node (lf 103915460059277) (lf 86865042898974) (lf 103915460059277) (lf 103915460059277)) (node (lf 8117504253868195217548) (lf 119855223881806) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 111830139851395718072385586) (lf 6936669403027247153164) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 29139004497941) (lf 102263507337270) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550824083) (lf 837764092583657516) (lf 12550824083) (lf 12550824083)) (node (lf 9003002018649834406036) (lf 1022399588180606988) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 14020088513050675347516) (lf 6936768483318561112078) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 33537051025429) (lf 9060728928) (lf 33537051025429) (lf 33537051025429)) (node (lf 34638576148511) (lf 95665028595758) (lf 34638576148511) (lf 34638576148511)) (node (lf 8523571287) (lf 1022424877887946778) (lf 8523571287) (lf 8523571287)) (node (lf 3424565) (lf 936836693490270230) (lf 3424565) (lf 3424565)))) (node (node (node (lf 188423) (lf 3482023) (lf 936852087324147772) (lf 188423)) (node (lf 7046766631) (lf 8322138140) (lf 7046766631) (lf 7046766631)) (node (lf 5436416069) (lf 1035930175722340410) (lf 5436416069) (lf 5436416069)) (node (lf 1958091) (lf 1022424880303865918) (lf 1958091) (lf 1958091))) (node (node (lf 43433863667727) (lf 783720902088310828) (lf 990906279042613296) (lf 43433863667727)) (node (lf 26941189349415) (lf 837756398552432670) (lf 26941189349415) (lf 26941189349415)) (node (lf 101553310987325458780586000) (lf 1035944469373648980) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9224480056518695862450) (lf 7010510422517748121612) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 84023517546408279848181766) (lf 918836587491065914) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 65424767508503) (lf 963864886579478572) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116066455) (lf 1022408384407977998) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326217) (lf 6051225691885624573972) (lf 3326217) (lf 3326217))) (node (node (lf 4228112407) (lf 86866653331484) (lf 4228112407) (lf 4228112407)) (node (lf 1564861) (lf 981886979388424244) (lf 1564861) (lf 1564861)) (node (lf 1892579) (lf 124807724400708) (lf 1892579) (lf 1892579)) (node (lf 3195197) (lf 990893083158052886) (lf 3195197) (lf 3195197)))) (node (node (node (lf 1253511) (lf 3539325) (lf 120959567921222) (lf 1253511)) (node (lf 15637881001) (lf 1026940568519524380) (lf 15637881001) (lf 15637881001)) (node (lf 1663051) (lf 102262903668794) (lf 1663051) (lf 1663051)) (node (lf 8389501005) (lf 1044959921408114758) (lf 8389501005) (lf 8389501005))) (node (node (lf 5435957263) (lf 94566926499884) (lf 7674737350748855124028) (lf 5435957263)) (node (lf 96218744414351) (lf 954849988864278558) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430150867) (lf 1035945570495938646) (lf 14430150867) (lf 14430150867)) (node (lf 7986667575) (lf 990899679556829196) (lf 7986667575) (lf 7986667575))) (node (node (lf 5973155865) (lf 119855693643854) (lf 5973155865) (lf 5973155865)) (node (lf 34638710399003) (lf 837765192095268910) (lf 34638710399003) (lf 34638710399003)) (node (lf 14564384981) (lf 1022420479438716948) (lf 14564384981) (lf 14564384981)) (node (lf 3293461) (lf 7231862348601457147924) (lf 3293461) (lf 3293461))) (node (node (lf 855771350710796430) (lf 95661135872028) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 5570601027) (lf 117654187327540) (lf 5570601027) (lf 5570601027)) (node (lf 8707908163813707907236) (lf 1044959919126413348) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3260743) (lf 882793498230161434) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548875) (lf 3342681) (lf 846766900637040676) (lf 548875)) (node (lf 125905692565667) (lf 5234933788) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840344261) (lf 117653516173366) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731273498697) (lf 1130517867491098672) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 9597722763) (lf 116557158711324) (lf 8560136017098110894116) (lf 9597722763)) (node (lf 33538124898317) (lf 8412490003615593103390) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912724082829) (lf 116555749425230) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129454063665) (lf 6936642381429482881036) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403094675) (lf 6442876933) (lf 10403094675) (lf 10403094675)) (node (lf 11879702673) (lf 783720896786710572) (lf 11879702673) (lf 11879702673)) (node (lf 119311307530389) (lf 1035953266943115364) (lf 119311307530389) (lf 119311307530389)) (node (lf 15638143161) (lf 855771899660582926) (lf 15638143161) (lf 15638143161))) (node (node (lf 120407194820755) (lf 117656670683222) (lf 120407194820755) (lf 120407194820755)) (node (lf 33539064438813) (lf 981880382318821422) (lf 33539064438813) (lf 33539064438813)) (node (lf 14832795852) (lf 1022431474689376278) (lf 14832795852) (lf 14832795852)) (node (lf 3211559) (lf 1044956069761974292) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597587) (lf 3424615) (lf 936845490254381104) (lf 1597587)) (node (lf 127004935774371) (lf 963882476215304220) (lf 127004935774371) (lf 127004935774371)) (node (lf 127008023060679) (lf 125351842578486) (lf 127008023060679) (lf 127008023060679)) (node (lf 909411) (lf 1130507972691607612) (lf 909411) (lf 909411))) (node (node (lf 81000833945388945089052676) (lf 86870344499230) (lf 6936804530807277813808) (lf 81000833945388945089052676)) (node (lf 103915728511117) (lf 86867861471262) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898083468) (lf 8456503374) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007251) (lf 792721504743063564) (lf 2007251) (lf 2007251))) (node (node (lf 83418980732527781374738436) (lf 117656670355510) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 33538930286613) (lf 94566321930284) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761367) (lf 1022408384273760268) (lf 1761367) (lf 1761367)) (node (lf 3195139) (lf 990893082621181966) (lf 3195139) (lf 3195139))) (node (node (lf 1279055281468424204) (lf 125353386295396) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 69823216705567) (lf 1035923580263383086) (lf 69823216705567) (lf 69823216705567)) (node (lf 8523571231) (lf 1022435873004388378) (lf 8523571231) (lf 8523571231)) (node (lf 3424567) (lf 6789140491931134230550) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1237127) (lf 3539315) (lf 882809991307231294) (lf 1237127)) (node (lf 3825606697) (lf 1026937269984591900) (lf 3825606697) (lf 3825606697)) (node (lf 7047094345) (lf 954865382027067450) (lf 7047094345) (lf 7047094345)) (node (lf 2056395) (lf 138003474792510) (lf 2056395) (lf 2056395))) (node (node (lf 81605370723245044590043142) (lf 94566925910060) (lf 7674701319752812838968) (lf 81605370723245044590043142)) (node (lf 26941189316623) (lf 918821190637289502) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027423944) (lf 116556554960980) (lf 14027423944) (lf 14027423944)) (node (lf 8389566517) (lf 990888684440387596) (lf 8389566517) (lf 8389566517))) (node (node (lf 118208171532435) (lf 102263507877946) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730988573316399126) (lf 1026915279752134700) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076770979996205891734) (lf 1022424877082640398) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260685) (lf 738678309751390228) (lf 3260685) (lf 3260685))) (node (node (lf 105014166282395) (lf 86869874556956) (lf 105014166282395) (lf 105014166282395)) (node (lf 1564833) (lf 102263037575220) (lf 1564833) (lf 1564833)) (node (lf 59930430971941) (lf 124809066578008) (lf 59930430971941) (lf 59930430971941)) (node (lf 3547567) (lf 7969840199041750106134) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1253509) (lf 3441023) (lf 1044949473497514064) (lf 1253509)) (node (lf 3020251171) (lf 125351037239324) (lf 3020251171) (lf 3020251171)) (node (lf 6107553867) (lf 102262903799866) (lf 6107553867) (lf 6107553867)) (node (lf 15906676909) (lf 124809335406672) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731956877) (lf 918829990421299246) (lf 8560226102284798001212) (lf 9731956877)) (node (lf 131404458745999) (lf 963857188119035934) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698602707) (lf 119855089713242) (lf 14698602707) (lf 14698602707)) (node (lf 16577781975) (lf 7010429358823966933006) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563877015) (lf 8926396494) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124558541550600218) (lf 95665833541678) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564368537) (lf 1022425976996937748) (lf 14564368537) (lf 14564368537)) (node (lf 3227927) (lf 990888684977258516) (lf 3227927) (lf 3227927))) (node (node (lf 1335331) (lf 95665833492508) (lf 1335331) (lf 1335331)) (node (lf 13624729795) (lf 119854284357684) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 1022421580158320678) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457357) (lf 1044923084815794202) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 120957286219812) (lf 1138821)) (node (lf 1026913085091496068) (lf 7516635164) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8412634141899923931268) (lf 8456355894) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282160193960214593576) (lf 138003474677808) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 10403045515) (lf 8926265372) (lf 6789194543922755797030) (lf 10403045515)) (node (lf 33538124849165) (lf 783713200205316126) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912724033677) (lf 1026938369496236110) (lf 114912724033677) (lf 114912724033677)) (node (lf 974965) (lf 990873291277369356) (lf 974965) (lf 974965))) (node (node (lf 12013723795) (lf 125353386082356) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 837764092583641132) (lf 1466419) (lf 1466419)) (node (lf 121510599237781) (lf 125352782299236) (lf 121510599237781) (lf 121510599237781)) (node (lf 1007707) (lf 972865489972428814) (lf 1007707) (lf 1007707))) (node (node (lf 120409073868947) (lf 1035947767908483077) (lf 120409073868947) (lf 120409073868947)) (node (lf 68723570810925) (lf 95665028448302) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510305311) (lf 138003474464790) (lf 6510305311) (lf 6510305311)) (node (lf 3440941) (lf 990876590483390486) (lf 3440941) (lf 3440941)))) (node (node (node (lf 172037) (lf 3309929) (lf 846777895753318456) (lf 172037)) (node (lf 8486285992611741450374) (lf 112158642372636) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466154191170060422) (lf 8456634422) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 109412288176133264657432618) (lf 1130512370738184252) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 112711552868493) (lf 86870478929950) (lf 7231970450385677025328) (lf 112711552868493)) (node (lf 130304812884109) (lf 86866653528094) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436465167) (lf 126452293746766) (lf 5436465167) (lf 5436465167)) (node (lf 2023635) (lf 891800696545394700) (lf 2023635) (lf 2023635))) (node (node (lf 954846693886673028) (lf 126452763508790) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93091568025198314593337364) (lf 837764096207568940) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973401623) (lf 1022424876948422668) (lf 5973401623) (lf 5973401623)) (node (lf 3449251) (lf 990896381156114446) (lf 3449251) (lf 3449251))) (node (node (lf 17044242358287) (lf 126452763705446) (lf 17044242358287) (lf 17044242358287)) (node (lf 69823216607263) (lf 102258474139700) (lf 69823216607263) (lf 69823216607263)) (node (lf 8523472927) (lf 1044959918455324698) (lf 8523472927) (lf 8523472927)) (node (lf 3227961) (lf 6936723451720333836310) (lf 3227961) (lf 3227961)))) (node (node (node (lf 204817) (lf 3187075) (lf 120959031050302) (lf 204817)) (node (lf 11879653543) (lf 981902372551442460) (lf 11879653543) (lf 11879653543)) (node (lf 14564270279) (lf 963872582355566650) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 1022435875822960708) (lf 1941613) (lf 1941613))) (node (node (lf 6420178585566483398790) (lf 954857687928700972) (lf 1044956072177893432) (lf 6420178585566483398790)) (node (lf 34637770711055) (lf 954849988058923038) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027391120) (lf 981902374027870294) (lf 14027391120) (lf 14027391120)) (node (lf 2007269) (lf 7010609501709550452748) (lf 2007269) (lf 2007269))) (node (node (lf 963857191877664902) (lf 1035940071326973957) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 11511025036863824265240) (lf 1026915280557473836) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332287348821) (lf 124809334865934) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244303) (lf 855771900063236116) (lf 3244303) (lf 3244303))) (node (node (lf 87421577519247) (lf 94563234840604) (lf 87421577519247) (lf 87421577519247)) (node (lf 1548465) (lf 6443089972) (lf 1548465) (lf 1548465)) (node (lf 107598678076771388835266596) (lf 127558583844968) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195205) (lf 990896381692985366) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1384593) (lf 94566925828124) (lf 6936723459416915230756) (lf 1384593)) (node (lf 3959775243) (lf 8456503324) (lf 3959775243) (lf 3959775243)) (node (lf 14698520779) (lf 112158642389068) (lf 14698520779) (lf 14698520779)) (node (lf 8523751535) (lf 720654015100207116) (lf 8523751535) (lf 8523751535))) (node (node (lf 10805715085) (lf 1026916381478387758) (lf 990900782423916606) (lf 10805715085)) (node (lf 8781505959783715651726) (lf 981871587702292510) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14698569875) (lf 119855089844314) (lf 14698569875) (lf 14698569875)) (node (lf 16577798361) (lf 6124994650483552600078) (lf 16577798361) (lf 16577798361))) (node (node (lf 12416458905) (lf 116557158809684) (lf 12416458905) (lf 12416458905)) (node (lf 103916399648923) (lf 95663954509870) (lf 103916399648923) (lf 103916399648923)) (node (lf 12765696388194831515674) (lf 138003474448404) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162395) (lf 7010609506107596963860) (lf 3162395) (lf 3162395))) (node (node (lf 12013838499) (lf 112155286732828) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 8322285620) (lf 1613893) (lf 1613893)) (node (lf 131407277777095) (lf 1022435873809694758) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244369) (lf 990893083426488346) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138823) (lf 3490145) (lf 855775199403425830) (lf 1138823)) (node (lf 30239321546787) (lf 102259816349724) (lf 30239321546787) (lf 30239321546787)) (node (lf 1630279) (lf 1035945568885194806) (lf 1630279) (lf 1630279)) (node (lf 15638257833) (lf 1022424879901212728) (lf 15638257833) (lf 15638257833))) (node (node (lf 13624369291) (lf 126450682527749) (lf 7674674288259443916838) (lf 13624369291)) (node (lf 90673421238057828838834188) (lf 783713203023888414) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306960629957) (lf 117656200593486) (lf 130306960629957) (lf 130306960629957)) (node (lf 974931) (lf 6936651388628737638412) (lf 974931) (lf 974931))) (node (node (lf 7748434236364146507923) (lf 8926396468) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 1026915279751774252) (lf 3959873587) (lf 3959873587)) (node (lf 121510330671253) (lf 124805710831654) (lf 121510330671253) (lf 121510330671253)) (node (lf 1711436586065756268) (lf 6936714440123032567822) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 981886983952621714) (lf 8926396512) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12685107373) (lf 963865986225324078) (lf 12685107373) (lf 12685107373)) (node (lf 8523620431) (lf 1022408385213284378) (lf 8523620431) (lf 8523620431)) (node (lf 3211569) (lf 846764700942696470) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1220741) (lf 3285391) (lf 120958628397112) (lf 1220741)) (node (lf 1384489) (lf 6443089948) (lf 1384489) (lf 1384489)) (node (lf 4899528773) (lf 918836586081779770) (lf 4899528773) (lf 4899528773)) (node (lf 1941707) (lf 120958896332860) (lf 1941707) (lf 1941707))) (node (node (lf 918828891648401540) (lf 86868935032837) (lf 990895283926171696) (lf 918828891648401540)) (node (lf 8707709976289488486540) (lf 86869740535838) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750412365) (lf 963886874932985940) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056371) (lf 1044923083876270092) (lf 2056371) (lf 2056371))) (node (node (lf 47832447049751) (lf 8926494774) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772796951) (lf 94566456344620) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804250415303) (lf 124809334849548) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211529) (lf 7010438369321756573716) (lf 3211529) (lf 3211529))) (node (node (lf 2080595983) (lf 8926511216) (lf 2080595983) (lf 2080595983)) (node (lf 12819226783) (lf 8321941556) (lf 12819226783) (lf 12819226783)) (node (lf 827491) (lf 124806919094328) (lf 827491) (lf 827491)) (node (lf 3391803) (lf 8560036930209727168534) (lf 3391803) (lf 3391803)))) (node (node (node (lf 598041) (lf 3416479) (lf 120959433703492) (lf 598041)) (node (lf 12416524453) (lf 117655261069340) (lf 12416524453) (lf 12416524453)) (node (lf 15638012101) (lf 981886981804605498) (lf 15638012101) (lf 15638012101)) (node (lf 7584194605) (lf 1022431477910601798) (lf 7584194605) (lf 7584194605))) (node (node (lf 783713206178758790) (lf 1035922479140667397) (lf 990896384243122236) (lf 783713206178758790)) (node (lf 131403519221927) (lf 86868935426078) (lf 131403519221927) (lf 131403519221927)) (node (lf 6107603027) (lf 117656066457686) (lf 6107603027) (lf 6107603027)) (node (lf 8523800663) (lf 7674701295563557027852) (lf 8523800663) (lf 8523800663))) (node (node (lf 3825410071) (lf 112159246762060) (lf 3825410071) (lf 3825410071)) (node (lf 1405154423310975000) (lf 94566322405420) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 12691792317210438565912) (lf 1022407285298987028) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3178773) (lf 1044923084413141012) (lf 3178773) (lf 3178773))) (node (node (lf 720663361889681550) (lf 1026915279751708700) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1515681) (lf 116554675683380) (lf 1515681) (lf 1515681)) (node (lf 128108474179749) (lf 1022420480512458788) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342661) (lf 792721505682587674) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1646761) (lf 3489890311) (lf 8560081973902582349860) (lf 1646761)) (node (lf 11611234443) (lf 126451354222620) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 112157703012428) (lf 1679437) (lf 1679437)) (node (lf 7449927759) (lf 6789041407241773760524) (lf 7449927759) (lf 7449927759))) (node (node (lf 14027071633) (lf 95666438127662) (lf 7969930296323065118788) (lf 14027071633)) (node (lf 62125695688749) (lf 86869740879902) (lf 62125695688749) (lf 62125695688749)) (node (lf 48933972254741) (lf 125352647884896) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007257) (lf 720660612304289806) (lf 2007257) (lf 2007257))) (node (node (lf 1269787) (lf 116557293158484) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 95665967775790) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1126020867820241050) (lf 1022407285433204758) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3522845) (lf 8560136008302017871892) (lf 3522845) (lf 3522845))) (node (node (lf 1351717) (lf 6442876956) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 8322416692) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608413863) (lf 846773493613166640) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424597) (lf 990895282449776666) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 548871) (lf 3227993) (lf 1044956070164627482) (lf 548871)) (node (lf 88255274378863047984037892) (lf 8456142876) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111747289283) (lf 102261024309302) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870067985174806694) (lf 1022424879364341808) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 2885787659) (lf 112159112134684) (lf 7010609514903689986084) (lf 2885787659)) (node (lf 1417261) (lf 774706000816341022) (lf 1417261) (lf 1417261)) (node (lf 12249124497688531386380) (lf 112158642765900) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16040911023) (lf 6051198665889813790732) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812111379) (lf 112159112134708) (lf 8560262142076933308496) (lf 1812111379)) (node (lf 11216124826914660876304) (lf 86869741010974) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12544308434414017740820) (lf 8322416736) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1908953) (lf 792721504877281294) (lf 1908953) (lf 1908953))) (node (node (lf 85231410240267290920763402) (lf 117656804655190) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 33539064504365) (lf 918829986730311726) (lf 33539064504365) (lf 33539064504365)) (node (lf 14832845012) (lf 1130506870629826582) (lf 14832845012) (lf 14832845012)) (node (lf 3309861) (lf 7674728321559367811092) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335435) (lf 3457381) (lf 846773497706807344) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 102262903357468) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821735768226848774) (lf 7516979254) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 893027) (lf 138003474743352) (lf 893027) (lf 893027))) (node (node (lf 42333143965709) (lf 8455946247) (lf 7674701309857208188966) (lf 42333143965709)) (node (lf 103915728511141) (lf 837756396002246686) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707800064226900869260) (lf 125351037239374) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023669) (lf 7010456379322219577356) (lf 2023669) (lf 2023669))) (node (node (lf 46731190542357) (lf 112159112134710) (lf 46731190542357) (lf 46731190542357)) (node (lf 102266595197074) (lf 94563234922540) (lf 102266595197074) (lf 102266595197074)) (node (lf 9002984002601856041108) (lf 1022401787203895308) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1711436585663037500) (lf 7674638246268285353998) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 33537051025421) (lf 125353251962980) (lf 33537051025421) (lf 33537051025421)) (node (lf 69823216705591) (lf 95665833902126) (lf 69823216705591) (lf 69823216705591)) (node (lf 6107619359) (lf 1022425977399590938) (lf 6107619359) (lf 6107619359)) (node (lf 3473717) (lf 972865490509299734) (lf 3473717) (lf 3473717)))) (node (node (node (lf 319495) (lf 3359091) (lf 972880884343177276) (lf 319495)) (node (lf 3288670245) (lf 8456355868) (lf 3288670245) (lf 3288670245)) (node (lf 5973286981) (lf 102262098214970) (lf 5973286981) (lf 5973286981)) (node (lf 1958059) (lf 1022431477373730878) (lf 1958059) (lf 1958059))) (node (node (lf 81604190059559036492267526) (lf 94566925893676) (lf 7010609525898806263864) (lf 81604190059559036492267526)) (node (lf 34637904994347) (lf 837756399626174494) (lf 34637904994347) (lf 34637904994347)) (node (lf 101553901283135817486237712) (lf 116555749523540) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007157) (lf 6936768482219049484300) (lf 2007157) (lf 2007157))) (node (node (lf 84023517546408279781031942) (lf 954865384510095418) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638307581975) (lf 963864886713696300) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108004270019068102) (lf 1022413881966198798) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3178765) (lf 7010456383720266088468) (lf 3178765) (lf 3178765))) (node (node (lf 4228112399) (lf 981871586225405980) (lf 4228112399) (lf 4228112399)) (node (lf 12819308705) (lf 102261024309300) (lf 12819308705) (lf 12819308705)) (node (lf 1859779) (lf 124807858618438) (lf 1859779) (lf 1859779)) (node (lf 3244349) (lf 7010609507207108591638) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1384583) (lf 3359103) (lf 1044943975939375174) (lf 1384583)) (node (lf 8560118009301034123428) (lf 119854284357660) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5302231115) (lf 102263037886522) (lf 5302231115) (lf 5302231115)) (node (lf 8389500973) (lf 1022435876628267088) (lf 8389500973) (lf 8389500973))) (node (node (lf 3288473613) (lf 95666437521454) (lf 7969885255928744820796) (lf 3288473613)) (node (lf 105015105904783) (lf 954849989938020382) (lf 105015105904783) (lf 105015105904783)) (node (lf 14698586323) (lf 117656200806486) (lf 14698586323) (lf 14698586323)) (node (lf 13798732086115580952630) (lf 8560172032700990390284) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 10268893333) (lf 8926265422) (lf 10268893333) (lf 10268893333)) (node (lf 34638576115739) (lf 95662746533934) (lf 34638576115739) (lf 34638576115739)) (node (lf 14564384969) (lf 1130506870495608852) (lf 14564384969) (lf 14564384969)) (node (lf 3326229) (lf 990882087907393556) (lf 3326229) (lf 3326229))) (node (node (lf 10805829785) (lf 95662746484764) (lf 10805829785) (lf 10805829785)) (node (lf 97322144410151951708749891) (lf 117656200593460) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9003056068993060733092) (lf 1022413883576811558) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3342663) (lf 936836693758705690) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286739) (lf 3359067) (lf 855774099891798052) (lf 286739)) (node (lf 125905692598437) (lf 117653515976732) (lf 125905692598437) (lf 125905692598437)) (node (lf 125908377215173) (lf 119852807864374) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273498665) (lf 1022435874480783408) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10403029131) (lf 117656670355484) (lf 7674701308757696561188) (lf 10403029131)) (node (lf 33538393350181) (lf 774706005648179230) (lf 33538393350181) (lf 33538393350181)) (node (lf 121509793849541) (lf 116556688949326) (lf 121509793849541) (lf 121509793849541)) (node (lf 13577312605488510992464) (lf 7010429357724455305228) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013707411) (lf 8926265396) (lf 12013707411) (lf 12013707411)) (node (lf 11879686313) (lf 6862972516317008347180) (lf 11879686313) (lf 11879686313)) (node (lf 121510330785941) (lf 1035953267077333092) (lf 121510330785941) (lf 121510330785941)) (node (lf 1108019664322756792) (lf 882793497424855054) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 102815008776331) (lf 117656200593415) (lf 102815008776331) (lf 102815008776331)) (node (lf 68723570860077) (lf 95663954706478) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510305367) (lf 1130517865746268182) (lf 6510305367) (lf 6510305367)) (node (lf 3227943) (lf 720660612841160726) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597603) (lf 3457383) (lf 972874287273410608) (lf 1597603)) (node (lf 127005338443943) (lf 981896874993221660) (lf 127005338443943) (lf 127005338443943)) (node (lf 127008023044291) (lf 125352782102582) (lf 127008023044291) (lf 127008023044291)) (node (lf 909355) (lf 1022424880169648188) (lf 909355) (lf 909355))) (node (node (lf 81000834017446539126980612) (lf 86865042718725) (lf 990893084902883376) (lf 81000834017446539126980612)) (node (lf 130304007577741) (lf 86869740519454) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465223) (lf 125352647884878) (lf 5436465223) (lf 5436465223)) (node (lf 2007219) (lf 828750301762093068) (lf 2007219) (lf 2007219))) (node (node (lf 83418980840614172431630340) (lf 119855693643830) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339638464533) (lf 94566456148012) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973401683) (lf 1022413881831981068) (lf 5973401683) (lf 5973401683)) (node (lf 3260675) (lf 7010609502809062080526) (lf 3260675) (lf 3260675))) (node (node (lf 10478020865789331144716) (lf 126451354222597) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 34638307647519) (lf 95665834033198) (lf 34638307647519) (lf 34638307647519)) (node (lf 8523538511) (lf 1130522264061280282) (lf 8523538511) (lf 8523538511)) (node (lf 3522871) (lf 6936714444521079078934) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1368199) (lf 3252619) (lf 891817190561988670) (lf 1368199)) (node (lf 7046832169) (lf 1035944469373550620) (lf 7046832169) (lf 7046832169)) (node (lf 7047159881) (lf 954865383100809274) (lf 7047159881) (lf 7047159881)) (node (lf 2056363) (lf 1044959920871243838) (lf 2056363) (lf 2056363))) (node (node (lf 81605370723245044522893318) (lf 837764097616855084) (lf 990896383974686776) (lf 81605370723245044522893318)) (node (lf 61026184060967) (lf 7896125284738862252062) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912656949392) (lf 116556689178708) (lf 114912656949392) (lf 114912656949392)) (node (lf 7852564565) (lf 6936804511016068513804) (lf 7852564565) (lf 7852564565))) (node (node (lf 711652314142883974) (lf 102263507894330) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1515577) (lf 94565516967980) (lf 1515577) (lf 1515577)) (node (lf 1108004270018969750) (lf 1022425976594284558) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3326221) (lf 792721505279934484) (lf 3326221) (lf 3326221))) (node (node (lf 88521357582479) (lf 94561490010140) (lf 88521357582479) (lf 88521357582479)) (node (lf 12685090977) (lf 112155421147188) (lf 12685090977) (lf 12685090977)) (node (lf 57731139018789) (lf 138003206111320) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424579) (lf 990895282181341206) (lf 3424579) (lf 3424579)))) (node (node (node (lf 1384581) (lf 3473791) (lf 120960775880792) (lf 1384581)) (node (lf 3959791659) (lf 126450683084828) (lf 3959791659) (lf 3959791659)) (node (lf 6107521091) (lf 102263038017594) (lf 6107521091) (lf 6107521091)) (node (lf 15906480301) (lf 1044959922079203408) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805715087) (lf 95666437734446) (lf 990910677894496316) (lf 10805715087)) (node (lf 7010555477762724118670) (lf 963857189998084126) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430134467) (lf 119855223930970) (lf 14430134467) (lf 14430134467)) (node (lf 2023657) (lf 7969660050658608447502) (lf 2023657) (lf 2023657))) (node (node (lf 10805780629) (lf 8926494798) (lf 10805780629) (lf 10805780629)) (node (lf 94905178115550791936065562) (lf 95665967759406) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 977398781112287384) (lf 1022431474555158548) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3277079) (lf 7010591491709087449108) (lf 3277079) (lf 3277079))) (node (node (lf 2617548835) (lf 95665967710236) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 119855223881780) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798918) (lf 1022424878693253158) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490125) (lf 6936714446720102334490) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204357) (lf 3539291) (lf 792724804620124198) (lf 1204357)) (node (lf 1026915284114751620) (lf 8321941532) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670170696942895236) (lf 116555749425206) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257893) (lf 1044959919931719728) (lf 15638257893) (lf 15638257893))) (node (node (lf 11476787339) (lf 6442680327) (lf 6936768496512700645414) (lf 11476787339)) (node (lf 59926403915789) (lf 6862972508620426952734) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960662733) (lf 1035945568885194830) (lf 130306960662733) (lf 130306960662733)) (node (lf 958547) (lf 8559955859918876213260) (lf 958547) (lf 958547))) (node (node (lf 14161207443) (lf 126450682724357) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 94563234906156) (lf 3691421747) (lf 3691421747)) (node (lf 134704738771141) (lf 126452293828710) (lf 134704738771141) (lf 134704738771141)) (node (lf 1007675) (lf 120957017636878) (lf 1007675) (lf 1007675))) (node (node (lf 120409073868939) (lf 119855693938778) (lf 120409073868939) (lf 120409073868939)) (node (lf 68723570810909) (lf 95665967972398) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510272591) (lf 1044959918186889238) (lf 6510272591) (lf 6510272591)) (node (lf 3457325) (lf 747685509140365334) (lf 3457325) (lf 3457325)))) (node (node (node (lf 303109) (lf 3342697) (lf 855785095008075832) (lf 303109)) (node (lf 1035920284480454790) (lf 116553870327836) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1035945575462789254) (lf 8456732726) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1958125) (lf 1022431477239513148) (lf 1958125) (lf 1958125))) (node (node (lf 774698310208405636) (lf 963857190736281630) (lf 7305757426680649449520) (lf 774698310208405636)) (node (lf 6936768500368374268044) (lf 963857187447685150) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5302181903) (lf 8322416718) (lf 5302181903) (lf 5302181903)) (node (lf 2023603) (lf 936836692819181580) (lf 2023603) (lf 2023603))) (node (node (lf 116558232961156) (lf 8926396470) (lf 116558232961156) (lf 116558232961156)) (node (lf 93091568007182266614972436) (lf 837764097012875308) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 48934106488855) (lf 1022425976460066828) (lf 48934106488855) (lf 48934106488855)) (node (lf 3514795) (lf 990906276760911886) (lf 3514795) (lf 3514795))) (node (node (lf 34636696870935) (lf 126452897923174) (lf 34636696870935) (lf 34636696870935)) (node (lf 11732412989545260630046) (lf 119852807667764) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12913288357932064948254) (lf 124805576917028) (lf 12913288357932064948254) (lf 12913288357932064948254)) (node (lf 3277113) (lf 7305658333195195957270) (lf 3277113) (lf 3277113)))) (node (node (node (lf 335889) (lf 3219847) (lf 1044939577892864062) (lf 335889)) (node (lf 12416524455) (lf 117654187327516) (lf 12416524455) (lf 12416524455)) (node (lf 15638012103) (lf 963872583295090746) (lf 15638012103) (lf 15638012103)) (node (lf 7584194661) (lf 124809335308356) (lf 7584194661) (lf 7584194661))) (node (node (lf 711647915559436422) (lf 94566926254124) (lf 7231979464182001549372) (lf 711647915559436422)) (node (lf 97318524510351) (lf 963857187447881758) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912656949392) (lf 981902374967394390) (lf 114912656949392) (lf 114912656949392)) (node (lf 2007253) (lf 7674692288364302270476) (lf 2007253) (lf 2007253))) (node (node (lf 963857191810515078) (lf 112159112429644) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1405154423445291032) (lf 1026915281362780204) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 53332287332377) (lf 1044959917650018318) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260687) (lf 936836693356052500) (lf 3260687) (lf 3260687))) (node (node (lf 105014032031895) (lf 963864884028997660) (lf 105014032031895) (lf 105014032031895)) (node (lf 1548449) (lf 7516831796) (lf 1548449) (lf 1548449)) (node (lf 130307766132933) (lf 1022408385884373028) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227973) (lf 990900779739562006) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1646737) (lf 95666437472284) (lf 6789194542823244169252) (lf 1646737)) (node (lf 11745468587) (lf 125351842578460) (lf 11745468587) (lf 11745468587)) (node (lf 13758980235) (lf 954875279644983372) (lf 13758980235) (lf 13758980235)) (node (lf 7584211023) (lf 6051171644292049518604) (lf 7584211023) (lf 7584211023))) (node (node (lf 11879456909) (lf 1035923578652311557) (lf 990906279982137406) (lf 11879456909)) (node (lf 8781505959783715618958) (lf 981871588641816606) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1744981) (lf 119855224062042) (lf 1744981) (lf 1744981)) (node (lf 16577798329) (lf 6936651389728249266190) (lf 16577798329) (lf 16577798329))) (node (node (lf 14563942553) (lf 1026937272199315540) (lf 14563942553) (lf 14563942553)) (node (lf 105015911276699) (lf 1026916379263418414) (lf 105015911276699) (lf 105015911276699)) (node (lf 121510733439131) (lf 1044959918052671508) (lf 121510733439131) (lf 121510733439131)) (node (lf 3277083) (lf 7674692292762348781588) (lf 3277083) (lf 3277083))) (node (node (lf 12013854883) (lf 5234917404) (lf 12013854883) (lf 12013854883)) (node (lf 55530505150531) (lf 8456503348) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407277777063) (lf 124809335062566) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260753) (lf 7010609509406131847194) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 972868789715271718) (lf 1204359)) (node (lf 56628540153895) (lf 963872580610506780) (lf 56628540153895) (lf 56628540153895)) (node (lf 56630687948871) (lf 119854284357686) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638241481) (lf 1022431476971077688) (lf 15638241481) (lf 15638241481))) (node (node (lf 7453250302387237781643) (lf 8926396444) (lf 990893084231794726) (lf 7453250302387237781643)) (node (lf 97318390292645) (lf 783713204097630238) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793800333) (lf 119853210615886) (lf 121509793800333) (lf 121509793800333)) (node (lf 974899) (lf 7010438364923710062604) (lf 974899) (lf 974899))) (node (node (lf 1220629) (lf 9060614196) (lf 1220629) (lf 1220629)) (node (lf 3959840803) (lf 94565516607532) (lf 3959840803) (lf 3959840803)) (node (lf 134705007206549) (lf 124807724097604) (lf 134705007206549) (lf 134705007206549)) (node (lf 14020088513050675347516) (lf 7969732108252646506510) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 981886983952621706) (lf 8926494816) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12685099180) (lf 981880382721572910) (lf 12685099180) (lf 12685099180)) (node (lf 6510207007) (lf 1022413882771505178) (lf 6510207007) (lf 6510207007)) (node (lf 3244337) (lf 855771900197453846) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1351813) (lf 3375473) (lf 1044936279357980728) (lf 1351813)) (node (lf 2751782949) (lf 125351037091868) (lf 2751782949) (lf 2751782949)) (node (lf 5436416071) (lf 963872580610670650) (lf 5436416071) (lf 5436416071)) (node (lf 1941675) (lf 124809335242812) (lf 1941675) (lf 1941675))) (node (node (lf 1171471) (lf 86870345089054) (lf 8560136023695180660784) (lf 1171471)) (node (lf 8707709974640019669132) (lf 86869874753566) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843434573) (lf 963886876946251860) (lf 62127843434573) (lf 62127843434573)) (node (lf 1859795) (lf 6936714439023520940044) (lf 1859795) (lf 1859795))) (node (node (lf 84022336846697872777953286) (lf 8926511158) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638441930791) (lf 954857685445673004) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311441649815) (lf 138003474382860) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227913) (lf 7969669061156398088212) (lf 3227913) (lf 3227913))) (node (node (lf 4228112411) (lf 9060728944) (lf 4228112411) (lf 4228112411)) (node (lf 105015911243935) (lf 8456159284) (lf 105015911243935) (lf 105015911243935)) (node (lf 843875) (lf 124807187529788) (lf 843875) (lf 843875)) (node (lf 3440955) (lf 6936768487716607623190) (lf 3440955) (lf 3440955)))) (node (node (node (lf 598057) (lf 3441021) (lf 1044942876427747396) (lf 598057)) (node (lf 15637749925) (lf 117656066375708) (lf 15637749925) (lf 15637749925)) (node (lf 14564335817) (lf 1026922976333529146) (lf 14564335817) (lf 14564335817)) (node (lf 8389501029) (lf 1130517868967493702) (lf 8389501029) (lf 8389501029))) (node (node (lf 1187857) (lf 94566926385196) (lf 8560145037491505184828) (lf 1187857)) (node (lf 105015240155279) (lf 86869740732446) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107619411) (lf 117656200675414) (lf 6107619411) (lf 6107619411)) (node (lf 8523800631) (lf 7969849200743446724620) (lf 8523800631) (lf 8523800631))) (node (node (lf 5972893719) (lf 116557158711374) (lf 5972893719) (lf 5972893719)) (node (lf 1515689) (lf 94566456623148) (lf 1515689) (lf 1515689)) (node (lf 12691760790363645214744) (lf 1022408384810631188) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3195157) (lf 6789140490831622602772) (lf 3195157) (lf 3195157))) (node (node (lf 855771900802187414) (lf 94565516541980) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1450145) (lf 1026937269984591924) (lf 1450145) (lf 1450145)) (node (lf 130307497435301) (lf 1022421580024102948) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162439) (lf 828750302701617178) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7379454317793767374980) (lf 9060122652) (lf 6936804524210208047140) (lf 7379454317793767374980)) (node (lf 11745452195) (lf 126452293746716) (lf 11745452195) (lf 11745452195)) (node (lf 44535388921869) (lf 112158508318796) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449927727) (lf 6936615359831718608908) (lf 7449927727) (lf 7449927727))) (node (node (lf 14027202705) (lf 95666572345390) (lf 990906280384790596) (lf 14027202705)) (node (lf 62125695688721) (lf 86869875097630) (lf 62125695688721) (lf 62125695688721)) (node (lf 64327403610133) (lf 125352782102624) (lf 64327403610133) (lf 64327403610133)) (node (lf 2007225) (lf 6936669404126758780942) (lf 2007225) (lf 2007225))) (node (node (lf 32437673631771) (lf 116557159055444) (lf 32437673631771) (lf 32437673631771)) (node (lf 9224227824150619963546) (lf 837765194645454894) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1126020867820175514) (lf 1022408384944848918) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3178789) (lf 7231979442191768993812) (lf 3178789) (lf 3178789))) (node (node (lf 29140078338083) (lf 125351036878876) (lf 29140078338083) (lf 29140078338083)) (node (lf 97926681079912863791333380) (lf 8456634420) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143297191) (lf 1022420481317765168) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473749) (lf 8560136011600552755226) (lf 3473749) (lf 3473749)))))))
set_option maxRecDepth 524288 in
private def p29351 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe0638d8380a23b1c4488e45e58b8617922f4c5c30bd14876025921c8b031c642c0520d807e483241cc04f1071444602091108e571cac00952258c960a1414186c509df13bc2788030a447192c324809f2341488684b90ad06863efa90ec0f32439487e1f68432a43b026406b521b8cc6080c14c43ef87de01442a452198b92192c10a82baa42f485c2ce85991935485e65585af19b9485690b921487df1bac2a4854b07de10ca90bc59d0b26328a90accab0b5233b2909c4f1242315a42a6520f8dae139c362520d80ce008410a4fe59e1e3e840da8fe4a4173fac7d481b51e2d1c9638887248be316fc33f86e30be1482613883ab241117c611085f0a4131a0c8bcc71122f1481e0b09172a0ff1b2432f871f8e221c7a83ad07f1f5e0d0c83a4797908a1e5a902c1a31b311c863888720a22f09c488b51798e3e219e8bc8866a1af435c86f47f1908a1fc286bc5cf21ad1eee75881a31fc11c9639287baa40714ec3625201864e1b12413c71704e20e8c1b447a78666209c42287a6a3ff080c6ee51eda3da01828fec06123da02c28fdc5650a8d47e64228826a3ef19ec2f7473f909e1cfc03051f5899247468e88060a3a701848e9820485b32094429885e846b0b6411a51f38a7e078a8f8c8030ed321543b4484990ba2124352475f90ae1d7a8f7cb2307162ce28f6c7490e7947ae3d0881b0eb147a60828140a3cb47942d1c5a30b1e16442c98c9c8b4747a465685a319bd47a62d285a91925479638c91e519de479e64f85af19a5479638c8c9123c7335c2cb8ca4992316642ce8c90a3c305b40a751df9a16477667685a519b92ef618c831d17791eb642987aca3b71b44425c85310961a92403c84f100d1d4642a87508e93215c3a451d9871e0e2c46351d781fa01fa8eac7fb0a09474e3c0873c8ac7158c3a0c0610e8220228e8c73f109e1fd28e7c04b05f11e0e4278782a39b26ac4d6807ea39703cc03f452b82f201fa0cfc5650b0d06760cf80250339148e29186ad0a55205e1928323234d1f0e3e187cd102d47263e687c2905f211441751818e2e0e9c8c051c78e2e0c741d2836890cf219c3dd87298e261ca434f8368a38b32cc42c51838b7e460a8e1c0f101ad470635783230a42101c01851ad8cd202a4894510d88ba01fa2c0c47509ce16142c0510b8e36442c1c0910d06460c948d6477590aa1dd28d4c74100c1442e38d865105060a1488547b5909e1ed241dc80b0f73206c3dc4635907618d242dc71b0d860c8c19291a90b051cce399885aa37f12fc34951bd8e360a041dc837ea3770a04329480f90d2203a893c71b032e11ec893871b050a065c1c0481d80ee01ec0f547378e6e20728b8c06122e20d728dcc11302ad46de27484eb0061467e38d919e8a9f1c6c0c9919c8a93153c35a8548a36b1a0c38986df07621ca238ec7130e3a46148d9c7130db619ec39445f38b7e17ca393c6650d961c9a8d8c25904a6178a41cc5c50b9208d239cc739107218d28d7c63510b221a441c48158e6e20528d6c47b235146ae04e8195235311e401851a788ee11cc01851a5805a066a1f8c09d07e2046c01851a3905a21b28d0c5c70b9200c28cfc3bb070546762768582a33721843f6c8450fd9466632e84bf08ce02a424351978d22465642d885d1081464e887883ea32319bc8ac518f8cea46363898728a31707dc11d518985020bd28c3c5c30cda45628c2d17910cd20b6429882ca307107c2f95181863a0da28bfc65922fb1c4438e517b901e45e64348858a2ef08cc3438236a2eb013c1198687227145ce1ad806122e31edc3a0c83d0e8145be1f48432a2db00fc12981f1042902de01d82ad016d45ae276857ca2d3044408786c4a2c300f436b8138a0d31adc3618546a0c74584831843f20d1459e8b3902504a240ca8b3c24d049e40fa8b2d16320e211348345163889e112c83651618882112c830515f807a05c403f45ff8b8a17fc329515da09e110c82b50679b8e10fc6e45059a0b2419c21e905ea0b3110c2249058a2b7114422984a2a2b31c6c13d8652a2af093c1259008a2ab013c12b807ea2a709341aa5151821a05c4099514f84ee19bc23a8652a29b114c26a514b80a2115c03f51498c2e08528a3c4e703354516158913ea28704340995141a27e02e433782b8a27f00ec05b513d88ae1184830478190ae1e0289cc253227144ee1e383d9079e42ca89cc04f03e208da89bc04f04aa08e2000c00d0006000403084210e761f7e42a87de8e4b1ce442c8724a26b080c1c98734a2670d7c1b0807ea263118403f46278c4e1c9442c87390f76211c1b486310d49189e313862b0d4a0da442588530f7d44660c987958776449239ac3fb0d9e02a42de85d5104a1cd43ca87eb223218cc244512f80e615ba896c18d032200c2895c4ed0e32160c23c8432996721a43dd44d39966345a1b8c713063a1b7c1b8911b0e511336266807709a544a625e8467090d449e3618582a21344242c151258e3609ec1ce837ea23319a488c51158b7a1b4433191148bc3170c2f051238eda213c3aa51218726080c0948f60a23f170c20885e8a23b1b3433383950e3d446e43587bd90ba1ef288cc0a90539445e18c8368a22b080c2ea51138ea221543f94cb38b3a32ca888c3e908a21b5436b8416a21f21a4433510d8b021b0c1c0510b8b02442627984f50061) (ReplayFast.packedGroup 6 0xcd2957c317255d4b9e1c1832502ad4b961cc92e38d9648da960c66125814b862358488a5bf04a428352dda3524b725a7cbf319f6080c5a752dd9012157a912d22506f54b6e0898150987b311c25e8c3ca5b307f41fa85e8a5af04a40d752d582522a0a969c2030da2174a968c38b10694b3e1ce91d0a59b1b2c39052cb8c560dba964c27705e94b1e13b8652a58b06141b752c384060cca960c3fb0ba94afe1ba86c4a57b1e7c3da835ca57748941c052b98daa46c263ec66518f94ade0468030a56b1ba430352598d9a4962951c31d25454ace0b3814ea563468c2f852af8b7e1b8c42552ad850a0dfa955c3d71fed4aa624e8652a54f0e5c3668720a54b1d1442c52a3862e2f22950c65105794a7e0b68154a53b03d4253529ba5362ff41c48c6ca5370e5c1c88bc8a53301d403c81eaa52f18242f14b5da52e0e5c1c98b5ca52f2ff41cc8b1ea52b01dc20a5293880e1482948c07309ad4a3e0bf836aa50f0f541784abb95764a1c613528d82d2053a945c39724c94a2633685e8a50f167c60952858cd6105a941c31906dd4a061e8870e90a7139c2c08585032e214a8e8c27b06f5131e8e884c6a4ff197c364917ca4fb025c06e527b812244fa8d8c6e9236149e6431877b035949de1f58412a4eb0ee492047f58f9a1fd2939c027064d46c630b91b0a4e321ac399917ca4cb04a40d551b18c02181431b868723624994119526f89ce1482936d1850e3d49ae3438600a4d307d4108526782520e5c283871f1002218a932c1f10bc5498e1f48430a4c31c7c8e2836a8fff1fb43ff525f89ca148292ec2590465496e0fb8232a4b30e5c38f52578d9647f292ac3fd0f960182206c66b081a1782929c09501a94946089924f82d6053a926c02d0865492e1328622a49309ec1c0524785ea0bdc13f8236a48b1e8439e524382e204ca920c28106f548fe1938027033148f604a80dca47745a4099485d8cc2217291cd17b0e3d48de333871ea46b139c2c284110a4148ce0a192318ed21cc2917c095238548b604a80d6a457044c0cc430d861a0c2c03f52298b0a4866273857aa4271744908c501241f200441451fd8cca45f28fbc66b0db210442f051e984e20e4438f91c506d9470607980daa29309348b9514184b60862895c2630c45445e188830f00fd4426089814e860f1cf43d0830690d313b42bd485d87f6174242bc0f101b52156395873090a70c948e04851806647f2427c25d2291189e3888626909b170c90c48478e324422422c03b2281210e028912a8e6b19a439a4371874e0dc241ec149242520de38c920e906b1c5c88b4833808a47a2412c5bf23ed08d6027823490471bac908436d8e2e0db22e8c5bd0ba104ae01a812a8bdf16fc2f74207806e081a104c0370411081601b820487ff00e41ff43fd80720ff2200c039080102be01980ae815700cc05540ad806602b2058c0330161050e0228142828301140a04147808a051a0a2c045028904fe022813e825f00d409740c78086031a065c0430195032602180c8819f010c06740cd80860332112c0470449089e02382268447011c1114131806a04c2201c039080508a60238228825b00d409644238092108a212c049084910860248420884f0124213481f90ba208a3a2c8690e891eae43487aa8e5f20f439747d9907a1f623c8c83d0f211e1641e87848e9b20f43a64757907a1d5a3fbc83d0fed1f9641e87e48fc7213c41947d7909e1f5a3c7c84f0f1d1db6427876c8ec3213c3b047cd909e1f8a3d7c7cd0f5d1ea63e687a88f331f343cc477d8f9a1df23a1c81f0e85200640f88008fdf207c3f7477b903e1dea31ac8450c69206e422884287cf214c1f347a590a61e923fec8530ff91f7642988248f971f2c3ee48198f9620da406c7cb10191fe63e587f88fcf1f2c3f346e790361b9a3eac81b10691e8640d87a08f27206c3c9478790361e1a396c8570e591f4642b87d48f8b215c3e2472b90aa1caa3e7c85510311e2e42a878a8dcf214437346a5909a1a923a2c8470d490f9e3e783e68e871f441f340618e8a018239ec74300c11cee39e80608e631cec03040138e62004a397c72f00251cb6396801286d31c5c1b4436b8e2e0daa1b7c71706dd1c8e38887228aeb1c542ba45d38b7a174a2eac5bd0ba944d63349134a43f014490f51e1809a47828e1c04b2385462e027918aa2eb094c8ba5177809e45da05bc0f7016d46c62e191b0a2df01448b751b9809a46e28cec719233945ae38c916aa2a300f48a85143807a450a913c08f228908ce0278232846f013c11b423b809e08ea21ac051086910e6028843888670144219443180a210c221bc051086d08e60278238842700fc109457f8e3215fa2bec7190af90e0e38d83828b071c642c1457b8e3215ea05dc03b017502e601d80b883f717240fd43f38b8e0fca09bc03d026d04ce01e813281b3012c06c40dd80960372303c5c50c0d0546026815082a701340a94157809a055a0aac04d02a9036e02580da81ab012c06a40d78096035a05ec03b017904d601e8134829f01340a74139807a04e22f1c5c30bc5179e2e185e68c0b171430246038b8a180a300c5c50c01084601f8210843300fc10c4215807e085210bc03f042d105602084148827010420944198082106220bc041082d106e020841a86f71c6c1bd437d8e360df21bfc71b06fd)) (q (ReplayFast.packedGroup 6 0x51363b78140a8970b346ab54499cda1a347094c89895e14c464440fb80d603eaa23c16f027147c60a091f10ab51fd629887f4a88b043409b53f182ce4fc2a21c751018d51062e185c92815387e70f8e1d090234c2a1fc5cf1b8950f63ec876ea87701240228d8aa87302e40128132a86f1acc35f85c50b8e10cc2a654358b8a172411b54338b861724a18c25f042950be12f82baa42719841fd9212a85b371427e8dcc90ff170c2e38511082d21ee166830290f321ec43f807e90ef21dc43c807ea857124c22c8414a8530d0c6bd5405807a50126bbcde51aee0cbc7144a4f82e204e2526c5c30b8a2944527860b1499509e2e185c51406280430589fea84b501c4fc504f88b2413aa11c86b0f7a0daaa10c32f1ae5507e2e185c500d2019c311541d80ca450aa0dd4030e1d50666ed85cf1c394d5e07c9356a82f49141805415a2da0bc2a09c0f9099d50462d78adaa81f06440c691a0a81b16d4649540b84ba0852a04c6d10b9e0cca8f3c5a323cd501e6de8db7065e356aa02c10d011e4682a01c5c30b8a500603d80790c4503ee03a80fb01ea21329ffc46127fb03fc26a53fb8b4a164c6294c5198a2166462c47418e82156a41dc35b1076157a3fac44b0b7212bc21087f509894fe631b863f05e94fde0fb8326a7eb45b49f493f38cda17829f8c10b02654fbe1f484168a8b150c2a286c4a7db095c11b53eb8216059c0a953e983e208429f3c0f7227d4f9616a909696d71b343648b6aa7c70c8c141837aa7c305bc09953df8bd2097c2f04fef829e153c0a94b87898613045c3401b8036160275fcfef1d7e068c7b0401b8b0a006a9eec66f057d214e0cb92ac8037006c36186af10a6101c29493db82e6450a9ecc3e127af1bcc37f86c4a53b03f494e53d581de494a54cca990b6a167454e4a99953216845c753d3809a012c0f253cf8326216c9e753d1a79a0e029e7c193279a0e0a42dc6c310b54f363288283050a211a9d4c3fb27514f2e36f918ca79311d42bd53c784ba08629e2c527093e14929e1c1c11e154f060b48150a77f0c5c3728744a77b00ac11949eb93d627ba9ddc16b02a94ee6430881b0d1d4ede039814e90b7160c23d885aa73b19b415e49eba73a27aa9dac54f032619441c14871a39221c48c653b388ea467288fc6d9223d4ec6073830101561d243ce53afa31a18bc1b453ad8dda18029d5d1f910254ea62e88483274f1fbc41453a58c2e1c3a9d1c3f509054b663f6879709064b6414c53a184de0da29cfc60905f61a429cec59d13cd4e6e15c82bf062202e29ccc40707e54e5e32c8722a72b17742935393903e21029c8c66b094612ac2f080f90c42187c03f4b678b522d9a9c7c6b50e1d4e36366838b0e3d34060c9858090631964366917c8f5f1b2c8be44d389a634021a6c8310f5e0d3292dc61d24b6181a380c115022e1bd638086f50d8905260158025029246ca9c5c2d504454e260a99387822e0454362538588421f9c3ad538384624e0634382f0a6ff14549b9537da6d61cc29bdc4fd020a04ba9bcc6370c8a129a95ad2b50c4512b6256863d09494dde25084910ca54dd6191828307014d3e21e83e3025a4d3c1fe537382de04d23edc7870fb50bae17592c6a6e317b4112536f83661ca29b6c3470bda089a9b5c7690f1604fc11181b3058603529b4c03301d21cc29b3c5f508654d962fc853d08694d8e31f865109514d860ba80ef22194d7e1008400a6bb1f9c3b9535b89fa0f8c1fe535980e602e2181c73d0f420c0a5c5c3fd0e9f1f2c3a74a9b9716167c5c5859715354d5e24c84d6a6ab03e426a5353827e003c1114b8b9716166c54c522988ea48a29a8c6370c8a12a2963c66f258d4d3e3e58766a69b01f403a84d4a697044c8f053498a2a4be28cbc659232d4d1e221873e8937123424d8652a68b058c082853702854c7602a805706b145762b786d70dd21b12827c0f9092a133a826c43b209a413c82b915d089a112498e9050a687070c7cf53418bba105a99fc1190d894c5e0168430a09b4134829904f262d4cf6082812ca67707d410a53398bb6085299bc25304654cd624984d6a66704ac00480aaa66319ac997c6d50bc54cb62fe8622a64f043409a504fa09a1c1c829504d888e4134225905108764154249904f1e1a03cc268504f888e4134225905120aa124c2279057088e4134220904f07d210ec20a85dd201e172c225905100be10cc26885eb0bfa03e407f901d1d6640a40f782cd264d4cae08381a302594c9e1488225264e081a994c08f01714c9e3c5877ea64b0d0c0f78226a63b41341f4931d08254c8e04180c9015a4c863a48752a62f415c224931720994c7e03984d4a63b124c82a531b8106032a98cc51502694c5e28890548a2f176428b84168e53023407680d68d43443c65987288d371a6c3509315a31a446e88d8368a627024407c80b8a623096c10a5197a32e45f2886c041221935ae01a80391ad54c3e276854aa61b0b642e8530b8b7238e2984c0e320594c1e04580c8a4cf039478350c38896111486151b389de152a8d1c6cd24cd209636d91b323462092982c6b70d86152a981c11d00614c060f78204a5ff0aa410952fd8d921c7297dc2911e9d4be60b98138a5ef09ec1bf52f5a30a1c8a979c32507014bc62aa812909b61412977c16902a94bb6047819aa5d71e9419a52e98252) (ReplayFast.packedGroup 6 0x53d4a79902702d210f402d8103004a007c00b933928d242d406f807f2296118485b90b9269e03a423e94d6a9eb37fc70181630f9553ce0158049008e42dc2fe9096a92f13f43e5c701217510f62ed8fbf005a10ec21e90b7267242d422390bb0a7e10c22edc5db216e4ce485a87cb088e42ec22290b908ae4e56813912382ee03f4a5847cb8bb642dc99c90b508ae3da40ad8045006a016c00f802b0f96448c03980df0e7e1d2c813949301fa03bc76390b91e4a525c1438210a247005c9ca914a8f97176c85b9339216a115c7b490bb2246172c3e585cb09fa115c0ad802d29e6100c3e88805086214b42af54f3804a11f405c8ec70902529485c47cb89fa056c022803500b6007c06f80610f96100c8138073292603f476384812171448e01582148bb73da4015843d0bb642ec06091228fa703a485c40c18a6e056c022803500b6040c012802b07c613f410a85cb08021f4c3e887df0ed2030439d54eb8a6e011402d8103004a1d743b187df0ed246a4060c421291a037c060943d8366536a2edc43d0bb600ac10a813b0056185c11b870d244110f621e93392169176e7b4815b008a00d402d85db2176118c38690ad22e6007c00b80df00fe4e560bb9026a6b31da40a1533980561c0a2edc02b0bb6448e85a87038bba08522edc5db0b960852207c15b008a016c012846108ba42e485a936926b63b1a02dc05b215a090c84b823d0056103c11b46f7a24604fa2edc4fd07c64d14a1e8400881f016c856824920f2094485f802b047a185c10a421f82ee524a02dc05b217e092c83c802b047a084410a866d048a425c1198277057a087c8fb802522ee1b64a72840f26b252c407683c92591016e00f80170056009410f91b7047a37fc70185db1ed2016c85b85fd212e08fc83c870d042a4ce49ca45db82e24584a75405b803e005c0158025043e46dc2ed8fbf023e1c3485d853700b61c0c293405b8e1a42ec08f801f002e00ac012821f236e13dc02f805b020637fc70186d70dee157c29286c5100a04643af8ff1025a538c81345fba12e17ec11b47678ece20342af54f1878e4b249afc1cb0e51493639492c8a363127c85e484f804a44fa10fc84f047a00ac926821f217e092c1229079212e08548d88236843f493442790b70bb63efc02f823d005600b46ff8e030e1a42ec29b935f0b9646c411b9097047e41e49a090b507c653ac7b484fd08021f4c3ef8769084a087c9a254eb8dee45a29afc5db1f7e08f4015802d1bfe380c10a9079047e425c11b85eb0bf645a47b494eb07c6017c29b84250fc21d7c3e8935ea49b213c01586a70e0608f485f8245212e08dc8bb8600909f08f4015884f217e092c83c924d0daa0852926c23d0056213c85f8245212e08cc125907906c2084410a94e50cda09dc22894d1057a02d4a58484f847a005c01584570bfa425c11f9079109e49322fec5fd046d53be1199096a6bf017c02d937b09fa4d7aa76c1a3299553ae85a94e988ba105aa73c4570869539610893f30429538e0d18ec701ea537e24f80b8a7b3537c76345db822a045c2ed90ad07ba4f62a70c01f002e11648eb53d99bfe380c1e493d8a9bf11f4a6ec0f50171176e124907904a242fc6ff8e03047a00ac1219097046e17ec2ed93868e0b1c149c354db81ae3c92a6cc3dd204d535e05c8ec6a9ab08dc84b54d389ee13f420990b4a9a30fa42288412a99f116c2b754cd81d2120405654cb810a02b2a64c3dd2159531e21f8420a98b099403f54c382ba094409f94c186b652fe3dc8770a5b7072496d54bd88aa10c2a5dc11302a552e604680ed017152de12f914aa96b139c2be54b3811e211298cc10d26314d1e0249346a963005c00f807ea95f07d419354ab802a007403f5333a95604d2424c7492665133e22f80fd099d20ae424882b0be552b609994aba2c245a2a54c6eb0dd210d2a53c04907c64952a52c46109ad024604880930ca54d0622e9340a9470b5406353e984a64fa2a50c4b10191527e0da9306a8d300d4a34549d806a058c2259468a937073c3944a79944627fc1c58a7888470f8c2f68422a933076492954978106120405749c7938a271c2d489cca92b03b489f5493807603d403f549188be135aa47c43d07c610841fe87d10fc14d6e21d80770fa64d6c23e80b8a91b14dc0a0548b820e0cbc0955489852202baa36c24328d9521e22b85fd243d176e2ed916ca90b1ee41aa5483805e0852a40c24906820d52a3fc02901b14c660b99318a25f01dc8974209847e07bc104547d89ca1594a3dc6d70a4d0b5e04b82d701b1498e2289262a26303fc89854798072111c8d454778a3e293a40fc5d3103e20aa6eec0952341358e6ee8ddb1c320cc46b154758d1a3722526c6bf0d560fd427e8527149951ce24080e9016151c61968161025551be0ad8105027d51b619f8354a8b3516472d84451cdd51ae1989300a8d346a43b1812ca8cf03b404680d4a8cb021405554638b8617249884d5181d6038c6a8546182ce042c09a4ddd9bba35941958d5c9bbb0cb41978ddca8bf01e409c545d9b7a36fc1968d5aa8b7126405c5459889a112472951d383de474a999c75f2665515e28e849f0831515624c84cc99131acc35f85471ab637246e38dcd285a3222a29c08d01b121ee346887aa8a3514470b82411bf1514612782451bcd513e6e685b91b91))) (q (q (ReplayFast.packedGroup 6 0x4cd485e46ed892a02e2104c127217e103c85d81791ed2009437682091d8e0b8ea6f90bc8413049c85f840f217605d4856807b008a113c0bc8f69006a016c081802b005a37fc70180e926d246a485e87691012050c2af82090682534c8bb82332166123c24e82e30ca51bb6022844f00b6009485e94df1d8e1be49b444e39f7e049c85f840f2176113c0bc8f6900b61bb42298451217242d427e853509c5156e20185cb0b9e085483c44e3808a00d42dc855b0e82200c07480e50ed2138a37cc769106606cc0f546ed9f7e011409390bf081e42ec22781791ed200d402d8025003e005c01593170a5a409c8d986ed046e1be43b8876f0ee61ee48d4880d01be01fc0ba8209215a4c74094855e8df305e47b488330366103c85d81790206007c00b85350372070c0e28143204e3fc479290b301de494c174820900fd103e20790268bf703cc26a45f981f2516a2ecc0f301ad138637e86f1270d11a63aa80c8881f11a485b840f1f7e011409390bf058242e4226817702f23da401a805b0a7212bc270845b216a0f8c21087df0fce1cc49b4877301ca138e763883326de3c92270c4af0a72011402d801f002e524c03f8ec701be03bc9b480011e4a1d440e194a088d3103c7df8045024e42fc16090b9089a05dc0bc805b003e005c22a949300fe3b1c06f80ef26d23c943a88083038610f625a80c8881f05dc0168dff1c06045c08a840f216e115429f915d0869103e0898ff1024e42fc16090b9089a05dc0bc8f69006a016c081801f002e00b402483e7216a116c9a0949300fe3b1c06f8085268e51a43a584f7015a11f420943e78092044c7f8844d006a016c1f38ec70346021407491ed29990f9e0898ff102ee00d402d80f5095e07aca4d81b31e4a03949a38755260d0b0622f912285171be438241799ed20584a6c90ac824f3da400f8179024e058c8139313217508260b481752441049e0bc8127087a41e47b4802d051613dc10490bb09fa42d485e845d093e104a104c05b02060822145c127087a41e47b4805b020604b43b287b9051642ec38690ad052f0cbc1ae428b852e42d40bc94f3024e3da402d81030516527482790b8851710f409386fb0aa60a2c0bc42979ed210f40938103025a1bec2a9876302f253cc02d947905171c2406f8f6920f2009400f8017005642b419789f9017246dc9e241798df605e20c4c431216d05e67b48dff1c0605e40ad81630f963efa0bccec70582049c7b48103003e005c016812d02f2037c07480e1204e42e47928461224601fc85d8169051642dc207818885173efc3ae876902060094a4681b301ad062600f8017005a052421841799d8e0b0409381031ed204b43b1874d0eba1dd43b494f3087a41e401a805b004a007c00b802b005a37f46ff8e0328d210ec0bc847d0bb252742238441216a42dc2098415236e175c20793870d8a3efc08c8ff10bfa021484b80ab03de0a5c145872f08d2120c96c87eb0f820f9c27084e30282050c8e381888bb33da421e9079024e3b1c160817908fa53cc081805b28d210ec01690bb0bb242d420985112179176621d8445272a42e20bcd4f30206016ca34843b025a1d943dc87630e9a009400f8017005a37fc70180ad001a02140418ff11e4a044c08d81191f7e1b142ec90bb26ca42dc21f90b901e601fc0bc90ad065e520485981d901ad1766081805b28d210ec0968035005a4dec85b840f8bf210ca160d4f3024e10f483c8f69006a016c081801f005a13dc16090bb02c613f485a90bd08ba104c23e8493217203a422591a90e761d8c3a4812b015a0cbc04190ad1e4a4d8481342c1824e10f483c8f691bfe380c16087011f7d0b0602d810302b6082638690ad065e04ac3b287b906b9049e21e90791ed237fc70182c1024e04a481391b11d8e068c7f890bd0226046c08c8fbf287a103c02284f7006a016c015802d1bfe380c27e94d3216a124c20b90b90b961764074844b0d8a1cec3c082090bf546c6012801f01ea02e498990bb09fa46c485a531388c6087a861c0f909324c4c42242c1a04e3da499c93411f7e10f483c8dff1c06430c7f8811b02320b04a58934f287b1bd485d534f81fa42e406f815b008a00d402d8103089646a43b1812f065e5322160cf69087a4ce49a08fbf269e3b1c85e815b008a41e401a805b020600ac039817702ea42ec856832f025e1d8c3c282c1040a4c04008909726f617f485b537b888253aa160c05b014a46a4a3c844b216a4cd485c42b7856e18fc160534f82b641e402d8103004a007c015949301ea44fc0ba8845050e42b413b832f025e1d8c3c2930129dd430e9a08fbf02b6016c012801f03463b1c85e949301ea44fc05c849929c605dc0ba828708fa42e485a90bb215a430c197937b0ec61e143ec820500220ff29a0c01f02263fc40d190271d8e05a4a49533980ee10ec22b846108c6117485b90b9217642d40b1840f1f7e176c813440f88c642ec0b1845d216a115c85b83e308c242e421d80770206009429b840f0fbe1da4a63948d096250f22edc03500b600940898ff103463b1ca4d80b91e4a11f49a7443d9ed200d402d8025003e176c7df81131fe210f4813816929ea4d0499c81a31d8e42f4a4980f5293602e424c94e308ae3c9423e90b9216a42dc9a7c0e5294d4d060168dff1c0613dc9a0949721694ce67b485db1f7e) (ReplayFast.packedGroup 6 0x3b1a171c00300ea009407280e105c50cf609d8fbf02263fc404580490516042c7b48035000601d402d8103004a1f843ef872d0e620f8c07280e1216a0b8e85c86ed1d8d0a2e09d8fbf02163da46ff8e0302c6058485d828b21590b061ac8229a97e04fa113c003005a01f4218413b800600b403e813b0a5a10c485b85390275082608d933e83ff020c10441478cd6447a09dc103028e42b40ae800300ea409c03c81eb036605043b787570ee21ee43c982271e4a04ec03e805b005a0b8c7b482c11fe20734859834106aa0cbc83c8253212e4e2c16a800b019e08a425b81fe858304ec8138227000601d403c81eb02fa0b02171c00300ea01e40f5810d05830f340f24227828e42b40ae9027000601e403a805b020607ac0d981d3028242cc3b883410f720d6a104c0e10159051e813913b0006095c84b825d20f207bc13290bf00fa016c0168347028e1dc43c9822726da07fe2f58433216d051e0818143028e056c0db8f69021a3fc20bcc66b0bc504b60088206824f0cbc9808287227d044601c84452351000e00190268183115403f400781165282001c0030222043c00f802d1bfe380c0b7800721720304a5894931d8e049c2268445089610fc85f90b5217642dc28b93650d89049e0868ff102163efc0778f25036a021401980df008a0444087805b1bfe380c09390b729421d5485e873f02ba057c85690bb28ee145436286eb225d049e019810b1f7e01140868ff10222043c02d802d1bfe380c25a949f0eaa1cfc0ae90ad217a51dca5486c48183030485d8455216e118c85f800302163efc01584e3024e0574a644127818242ec22a90b708b642d41f1843b00ee000c0b7810b1f7e07ac08181b30a7210949ae8140818310ec03b80072172000c0858fbf021a3fc401280c10a6a042c7df815f020605043b9880d0b721582060c1b3036a536a003c00302de042c7df8103003e005c01582c101fa538485d807f216a057c21d846108a642fc85b853707c607ac0d9948d0ede1f942af400380b6040c012801f002e3da401a8127217e05e420790bb089e03040898ff10412409c0b48003217203f4a70807f216a114c27e90b70092529ca34847d0346535a001c0c1204e05a420790bb1ed2000c27e90b5000e012402190b71e4a114407794b0800f00947b480c102263fc4813840f2176000c27e90b5217a538c1048127217e113c0bc803500b600b439d8749000e01dc07a94d31d8e11f4a6540079ed2040c01280c102263fc4813840f2176000c27e90b5217a538c0bc8127217e113c02d8209006a46a43b1812b0e761d24398878b0ea213dc0b4801f002e00ac016807f29be114476390b7010a02b4055847d050e10641089079065e07fc856913b000e3c940e780d505864dc484b92b9046d001e0dd94a08007409c10480c102263fc409390bf081e42ec22781791ed200d402d80250056000c9a081a300ee3b1c85e94dd2936537c23e8f25216a010c39d87d10ab5000e060902702d2082409390bf081e42ec22781791ed2016c0818025003e005ca34812d0092010c00180070ec642dc792874d0fb203bc03f8451216a53349ec83fc8413030420790bb1ed2082427e90b5217a409c06f802502d25384a6f833c84130b8c85b80c1024e42fc20790bb089e05e47b4810304124d0429884008413030410482e3216e030409390bf081e42ec2278f69004a00ac22c90b507c60d14763935b0fbe13fc2afc4e3084913fe20790bb05c613e629890b6868b037c07090271e4a073c06b4209a17203a40728209204d0cf63e98ec685c7409c06080df02d252c422990b901d20394104cec729363c92060c127217e103c85d81791ed2040c7df80c1041242d427e8535089e1002104cfbf081e42ec1718209204d0ba68d488090ac10b8e016852d0a6e42dc2288430841300941048ec701ea0b8a104c2e9216e11440608fbf008a049c85f840f2176113c0bc8f69006a016c081802d067a42b40ba94b101be03bc39d94691e4a1d24104433da16e1144227803500b6040c0168e011bfa100427b84ff09f2534c20b85cb067a42e424990bc867b011407493690e7a1da43ea81430c26185419e8343068a19cc41544018ece04b2174c0c11f7e011409390bf081e42ec22781791ed2016c0818025005a100417493450ed61da43af812d217a537c76393692172116424994d285d33da409390bf02f2103c85d8fbf008a0304200844f006a016c01584e30df23b1c1748f250abe42e425880e5084e1f9c030455f804a1bb2174cfbf0abe3da409390bf02f2103c85d8fbf008a0304200841d004a00ac8bb823704660ba430090b30d6e1ad41a0811d215a53c489f46f98056049c85f80c11f7e103c85d81791ed21be4119870101d2038485c8f2529c20ba40ba90b3068242b2380c0450802113c01a805b004a1cc43b488330366070ca6d46f99f7e157e84b9221068e44ea271c5eb0bda5352200c44f006a016c081802d00ee037c07a80ef268e51a47638f250e960826a69808308fa02b2060cfbf008a049c85f840f2176113c0bc8f69006a016c01584e3216e14dc81380c1216a082406f80f501de03f49a387311d8e3c9485c87550fbe12c498d8427058617b4a7740c1881e42ec29b8127217e113c0bc8f6909fa0f8c06090790b9e10043e888050abd082610490b908b2)) (q (ReplayFast.packedGroup 6 0x5202751c1a91d4554260318030aa0f05c409a47a98f522192a82c0910175540e32486c48c4f0c743658626aa03113c1744575830615d2a7fc6cb0e22136c370462789b6189aa7ed33115a553ee0c2817f14d553e6299884aa62308c498843ff8b9e0ffa98dc6d526354e3e356938ea9ef068c75d54f583260dfaa79c281077e0dfaa78cb590c162d6aa77c6e90c0153ae35786b70e1d538e3049330a9c3119c31a46278dca189aa6dc6510575536611187910edd535e33685e4a9ab19ac2f054d3806a00e428347f38b6e1f3c3f946e18b7e1b82a65d169026d5326016802f2401529e25f84f8a41f483c2ea54a18d9e196c9b6885ca74f4e9c970549d8b7e19f431a549789da1b12a4ac80f27210db62ba863306d951e633b9478a91b18cc1b7548b811e0682a44c183272152162408f8aa90308240d05479897e1a3a9c9d3930d1d1f2e3e59390a8d7060c57b46e18dc2212aa2dc4dd08da15d2a29cf1903863eaaa1ec03f00760ada334c029005a066214dc0a90cd20a6a9fdc46709113e8633486349e1f3c3c0e18fa0a7df3e9c0e18f14a7b33c2c0e18f9ca7a306a482453cd9e2e070c7d453cb9f36070c78453ab9e72070c77553a19cea070c74c51bf8cee46fa9cfc28106fd4e569e6885b07013b367b68ff303463b329b3c6cf07f64d9c9c8c4dd26e14e160948f7aa6f71bac2a5537188d615d29b7c09101714db69c98690a6d31d144105367a75617529b2c6790d214d8630b935d8dd2180a8d2c02923494d6e7ee81a71d59104e36a86172572178c2f3845107d219ac20948199032184a9a7c051085e00c29a2c0f904c94d063058d18a67f48b41775285a50a15ea04ec09d011e12a299ec4dd0ae94ce6026804b03c54b5696a8bfea66f0bc48e182f8a66b41a4991d1e10aa14896191922507054c769e6885b07054c6e2f493df04214c5e14083bf07054c4e04780ba983330641d28ae8a6231a1c178939f0c054c260c993d0a603025c1c052ff8216054296cc65f0d92174a968c57d0afe13d423d8030a57713cc23c857aa56711d48c852858d7e194a938c27b057149b69129374a4cf09ac90d525b88ae10c291ac66f27ba4c4415e5225804e00ac0cd481f804e09e49cd45f18cae182c40f85f0a4430e5413582fd223a486c3ccc79910c947b6936918ca3af4e348e292d08be3182c2f851c786320e1c9d0483b82ca20ea526c553149946c636a9390a2eb1c6c95d516f8e3648923f0c6590fc11f6e32c87daa2bb0924a4242c182ba0b0289dc6b724b520ae36f882a898b112c2624773889e1dca212c1b5084931469fd8c50829301b40a4469b82164aca316c62d0d35213631c884c8fd70c743f551318cea4f2a098c161026113fe02684fea2470584a45400781ca001a88fc0e72911108e2248422a187057ca4650bb847e51aa85cc0e126451d0e12293708b8317043a1470384be1c0a04fc477013d17f612c85fc81f718e407d50b788ae4d9a85ac0e1263542b612d92fea12f0394984507981d6499a7f8c6d9246920f6375883c9067056c419423584aa08d2182c0e3060a510c3cd4fbf811a5252763c16f264d0b5e07882d69c0311449f74dfd81da514a43fc45b10fd27e60f8917490e311448b7482b874e21c48c047eb84de0e9c1b447e1a4e24f2a3edd26d27951f668e488650e411f4e6648659198d1f4613b82f08f971f0c1b746258c4a18ac98a452b84c214aa2aec25b042115662098179082d01762ac805d0ab91f0622580eb0e611e2e07c80bc88071b642f340b18892173c05c913f08fa0a1c20187db01611e1e0ea922c8e9f01140af873e816309142e781ef040d017e02f805701621d3c1ff4775896a070c06644c58b7212d4262477384a21d9e0b2873e8e1b03dc132470581e2494a098c32f02611c0607c849926511be60479329227e46440d046f78c6e191c15c46f58dd61542376c0f301b1185613191308bb7027404d86528abf03e4376455b83e24cda28bc847032a00c227fc16923ad13e6233848289c7465434944a588a610ca212d49f02121bda17bc7510ed20324004813e85df0bdc32382ee881f16fc3398738827704ec2514401841a07ea1fec38f14410f9e94284a886b31294254866b27dd0d168d0911107d21b141918030867b21848fc85d485c7171c2e18416852f03bc916428b81ea0996047913e84af19649c6409f816609f404f422784e20dc20c4d2171a1504ee337913f0959049e35a86ad019f0f74387405b82b64cf2001cdff1c0604ec7df800309c242ea001c00309f2000c2968226800704ec7df8003029a0992001c02d000601f40c4813b1f7e045408b8dff1c06016c220844321761bd485f405b851604ec7df810b1ed2044c7f8800300ea0094067909704a6096485f805b0346409c85e8ec729c6430c85a90b90bb613f41f390ba80b704ec7df810b1ed20a2c00180cf212e094c83c8257215a044c7f8948b02763efc0858f6900b60a2c3b287b90006033c84b8257215a094c14b9078819f000c03a8025019e3c9406b813b1f7e073c81340cf82763efc0898ff1011609940d9902703a242cc25b82d5024e033c008938484cb409c94c8002824f0124145813b1f7e042c7b4803502263fc4001807500b6009419e8427084217b41f190bf216a097c1329079215a0b8c8d4873d0ec61e1ca4581270346) (ReplayFast.packedGroup 6 0xe541cc8878abb319b430b932ea5d74bac38f55d789da4f2237ac4ed0de9575683284b120d54b4695d912d25a1574e1cb95bc8f530e5c95387a9067152de01f94b699ab33542cc85a519d5335666d859319a9571e68d8d070b3a32da40fc66d041a207a4cec99d2b8d573e02680510aa1571eae395cf15f6167456e55cfab8e16842da8ca8ab8f2c24684859f19714cd635b9334933b573c0d9899d0776571a4ced5cf0326574c9e993cf12da16744ce55d38776573aae8c3fb2345573e6238c6eab9b0c2415d4ee587f63b92623cc630b3a311aae5c5650b1957262dc9050ab8f31bc58489bf137a4f3a060c0510181438e86e8ee103523e122f9d0e31ef613f4877434d869a17caae2c38f04de0eacae1c6830d294b2e9659258ab830e9c313550381aa494c95651c588a610d28a7d1c5229d529638c95030b0518b626d86dd0c594a0e1c4818325054bfe2de92fea35f16f432f91af20fd18a642c8722891703e4a524485891618a42425179a4ae0b64960511ba39221943914695a2f21a5434c911a8d2b463434a9178ab7f0e9c89855bd8cb21c7a9d7c6df275d56ee33086c90e3d496e303860307da496a972c25f04250cee366839325ca04a442f87a5067549e693c911c9bbf080c6ef55b988f20fcaadbc6d302520ce2979c137288a4bcaadac08f00614bf632f92fca92f1c64a4b55b1ab621c7aad9c1df012a078a8f1c5a323c556c68e2836e8e4b0e44392553daa7a2102ad7d1c520fd56b60fe957aab57115c21955a980ea0352ad3c17f06dd55e632f95790ba156962cb8a46852f072c14b55a38b3e3292ad0c0a703592a861d58aa0ab3f11d4896919cab3b0ed455e49c3876a0ec44e14ee581523b92acdc4dd07f6141a86bd0d7210d4e9e1fd93a725814c8e35686a72646151a8cdc65707f6495c8cd94a6aac3182cab0462f8dbe18baaccc3b12a4145ee0be917a8f5f19643d7559788ea160aacac4a70b1945ee9c8917b24ad219e341827107560e44433914ea327464c8c6522b812a48aaac9c4550869531604a819898d71bac3874c6188c25312622cc6118d6167462246d98db2178aac8c4e50aca152aac7c027005606828e9c23f23a54d4e3b6878f26a5563604180c6ab170ab438655898d8a08242bb81a0854f0a9c9f4558782aa053c37593868a57116c020804b01e214aaac2c16f2285560e42e83fb274d56060128073026555fe3978777030d54de88e8395040654dc42f557d8c66121aabdd2d92af30b6493f541187ea047c2945225820a51a28a7c6cb28210ffe22483fe8eeb1c648a7428385064892262c0e50989008e07287748037008c00d414980ca0522960c6cf2581545636d951490bb1b3c42e52d38cc64b4aabbc1f528154df6023937c868b01441a2537186124dc23d3c66325a6080c3d35575906a03c40f15573874a2a8aab8c6450af555be1d283a315451ffe1c38b6089131ffc244556d81522cf2ab5ca9115c246b4569479b8cee1e6a05dd313017611ec8ce5569897a13e2ab3d1c5104d559618e83a5251d558e33b84c10d1d5586339868eaabf0e8c5b7555d8b22291a413c31d104d0da61388368998333042c98cc6aab7341c2c98cf4aab30fa420a55578db24fcaaaac4c10d25554e261865b0d25554633a868eaa9f1c642e28687229d320e2608c82aa9b0e9ca9051f182be47c2381c1f10e05538633294e0aa9713642c14bcf89862f3aaa3c45b0a512d1609e8b44aa2f0fd42944b1faa2e2c7c1c489deaa2f0e1c1c68a02a6e309dc15c5181877a0bc25b6c18326e118be18e83a70c4a1c7c317918085570e245b6429f853e0aac329544383ba077c1de8dfc844f1a0c11353ad89de469ca8b8030a73b19ac8d39547006146fe13d939c8f37119c25f9199237e1a3c243824f0c12029c05193ad060210743cd9443097155262d78c46aa8f1024251554584d60bf414d55438b1a15ea8c0c62523d918be42c862f196646029d6c6872759550625f8a3caa7f060c579553d8e6649faa9dc12907120cd2a9cc11502ad1c9639283688fb719d43ed55378f4a0ccaa9ac073062554ce94c83e0a54b16f4952927eaa630c940ca837c82eb05d40f552eba5d6217aa97c5a914791fae1c687eaaa5b09bc415552b80560662621c4bf188554a62d78c42aa4f16d46215525a70e055a988c4ed0b0654948b5427f84fe4c42a92c4750b19548e1ca91ecaa4319d43f0551fa88a04dc192837c9f431c5c13784671f41547612c8238a76b064c42d93b4aa37023ca6e4f6985223da2a8cc20307263d8298ac3ab0d0609c498a542382fe0eb4a11918c8c8f191c15e5517a69e10241f955158cf617caa89c5a515d94e161cb9384aa230c64138836ea8230e44390540d856e19b410a47d987161f629c6c319254a4e3297fc6570c694b1665992c498ff31fc65584bf1a0d2f465e88bf3097e2f52669c19322d50c8651883fb14d9059e0b392fe863f0c8418f872b0efe0812436c5b319a51efe0c993168c5b1c4c31646a58d4a16cca0846a5a81a2bb2340c6830d0118c63df86308c5b18b4352884b239218c643693ae8c5b18c4316550f8cea47b264fd50f2a2216d42d68c9eaa2333bc2d58cac906b078c0ef809501b11a063408b8e8fb31f6441a550f95fe2bcc2d48adaaa1b020c07080aeaa17065c0ca91a0a90306149c845db8bb6)))) (q (q (q (ReplayFast.packedGroup 6 0x17146228bcd0b8626b4b0e8b39040658e461749ad98d20e9458145f190820da41d0961d0c82192c36085c30b920dec1ce8383042e17c41d78b5f135a2eac5fc83d507ae0bd4a7d94069a2f47bc5b74b5f8d820da41d0864b06f62104b0e8b5f068235da5afc369108217c41d7864b0d820e841c1837b2c3a2d7c5b78d1d1a2e35f6afd8bfe9a3b19043258d1c96bf0da442085f1075e17242e186c10742192c1bd839d042e0e0cb0e864116be30bc8f78d171a3b38ac9434d178d661aac387934b1b2d2d7e2e485c30d820da41d0864b06f60e7410b83832c3a1acc35586090e1e4d2c5af82031af917c62e485c30d820da41d0864b06f60e7410b83831082587435986ab15622c0c54882031bb630bc1a086091afa4d2c38745738c82192c025804f05f10b4e320864b0b8a44e4a3182f0858f379c68e884106d20e84b0e86b30d7e1b042e186ab07460ebc16382d305a231c46348acb1a8a07540e78d9d294a0f8462e83850ae5084e0fe884106d2170c2e282131a2e0e8c6388c4518d231bc36485f09aef0f5c6de4b5fa9e22d7a618ce291aee0d04b144b5b9672170c634961d0b92085c5ad8bcc985f376c6f2833f1c56375a420cc352812512c2e28c3123fe2df433f85c3185e30dc32f82fb0c161a4442087332c3241fa8ffd40906122cbc10983d5289658642e191ff185d502661a8c372812171461885c3185e182ca1091392bfa0f5c6ea5421a812385c1b483a10c82192c1788df905962df2a04cc370c1256b42e18c2f0cbe19041b483a10c9638ac1788b7d070a0f5c83f886110361714618867f1c5618241b48c350d220b2c6dc433d87ea581443f942106790da62e28369186230d42e18c2f0c1630dca0495ad07960f7c6e055adab5a57f62e18c2f0c9618e4afe51ffa3fe2efaad6c5c32b5a30baafec2b9165e580c5df51cf8b8a172412a82369287250c02791ce9a3334646de51cf8c82192c1df91cf12871b044a155af9af606d46a154fb807a17242e38095021a00c2a35c3c505e950a6a7d946b13990da61b49409878a0f5c6e051ef9756080c5894e2b8b8a172412c823686d30da471583cd1b7d0da61b486c123de49d49b6d2d918022f341c88a06a5b34b641cb838918e14b66542838b145147be5d98b6f072e27ba8c0c6c10ffe49d458989eb07262dba3ffd1ef18e21ffc6004e4f9afe365c2f68d8a9bbf190432591809a2f170c2e282fb06122eac5d98bb1175a197cafe8d169a3350a46dc4d17a6da4b625adc2031bb515ce2b991ae936f159497c43698b8a1724161823b2b5e0da42e285c9058608ec32586c10b8618e42e389b71a1e26d46228d192896393c6ef83c5070229fc93f885f0f4a2d6c15c82bd03fa023c19e803117f6044c18b8397281236141a18dea96b717145ad83991bfe58ac68b4ddf8b8a170c68786c10b924b3c5fd8b5b042e377aa25c64b0d820f2c1ea837a9c9f171468c8369188a170c68785c9058608ecb0e86c11c9e512c967943317f6377c5ad544b8b8a170c687864b0c720f14abd927f03fa218415c91f916b64b4c5fd4e4f8586192c3608e291bf2393c70b8343078a0eeca258d970702494c08980952a110da61b485c50b920b0c11d95af844258ba1b4c31d0b8a170c6878d192c6656bc1b456338b8a0e4453f562f9bda0f346dc561dac420f24b1b962f2c660e8cb0e8decac5f58bc36083d10c960f241bd85c30b8a31a462296398c1631bab0ed6370d820f4432583c906f619041ed962105e21714b1996351c5658ccb1b82210b8a19041ed864b2c420f2417886c107a20decb18962f1a2e58741c595faac6f58bc2e185c5185e30c43058c34ac6b0e8cb185633ac5e19041ed864b2c420f241788bacac6331141108b84ac5f0f743848dd4ac2f585c4f1562dac3a346ab15c2fd29e12eb62e185c5175a2ec43058baaac534fc46cb562799fe182c6845625ac4a3972b11d6231b8d50ae2e185c72855589673785ed1be5588e6dc85ed1ba90cf632f86c9067a49fab10c5c50b924fb2b0fc5c50b8e10ca6f1ce510b9e378a4a1d5f3262d23fe4a189b7044223fab0ec5c30b8a4d02a16d42d1ab5586ea1f8dd4abe7062c0c791a0abd357cc7074d139a2657a45ff555faabe2f32b0ccc37177e0e2c6055617ac2e31c41cc8a28ac2f0e3c1c68a848427170c2e48212ac2b36ec1478dbea3df47bc1ca838f1799584e9e28414ac2334a46dd82911b6d54262e485c700d65422b07cdb71b7a0cac6df5205a40a356ab06c249049a3762b05c3f50a4d125624a8414ac1317142e3853f0869581e6eb85cf1bdd581628c95eaac070e548ff56018aa6149aa1fd43f1b6d4d069a08d14abff0bf45d955fb8b861714afd55fd8cf219cc5d655fb97f2182c5fd55f98ce619dc65a55f786320e2c19955f586321d12af9cd6109fa381aaf8c259107157be2e185c500ee01d431155ab8b8a171cad555ed8d92465aa78c5c30b8a53c2af5c45b05c5084e12d8212a893512473954759baa51d46dd55e984062d7aaf3c6490d7e170c31c85c70d56116422d84a90a4a10626eec1131bb9355e6ab8e4f05a2385aa25d44b1bf15796196832f2115578e22f84d4a5ab4b546675121a2422392af0cc01150a04a466851cb88be472aaefc76f02894486036806b007a00fc03888a512464734890897eabbb228c1c98920abb7) (ReplayFast.packedGroup 6 0xb4e07781ea859f00146b4815f27e23622162c5150b0d08163a494648287394c2258561001f17142e3852d0a6210e472840059b8a001469a80f5040a0da4703878f1c3a058408f86410d7e192c35583cd1c8a003c94c81eb286a05a40bb8def05e2362472a852705960cfca36810516e62dd43d8855526b1003e1e680051a6a00ec1b4811f0c821afc32586c10b8a17242e3800f009e050c11d82f5011a073c981400f86d2381c3c78e1d079a39140028d35040a37bc6ef82cb067e2d8a002c00f000a37140d488488287190432585c50b9250d494c81cd03960bd411d400f8f1e387412682491c0e518c6f040058c1a394c3c78e1d02c200146c48105028634d4102812b0ec6003c3c282d2840b1e3c70e85c30b920cbc1968de11c5e0ac410b4143800a362408280450c1a394c3c78e1d02c200d468f85c30b9203a4007812b065e0cb46f0946322da50cc10b8e071bde396ca2c828706861a344288c2d060630cc23f82cf058a46ba007c105008a394c3c78e1d02c200d42e285c70eba1d8c3b491a90876516421f8e51086a14b40a183431c5637ba002c60d1ca61e3c70e8161006a013419e87ff0ec621f40028d4d00861cec3c085731bc20cbc891812b1b4a040c007820510f634d4148883890f717242e3803b2b6915ce3068e5310fa0cf40028d4d0f1e518c70380431c3a058401a85c30b9245b4a1982171bde396c143887a800b1834729887d0ffe1d8c19e804d0f1e38740b080350b8617244d68e07000a378401f8ddd1b4a041c095832d22da50cc10b8e2f1bde396c14382b10ae634d43a489b4800b1ffc3b189ad1c0e1834729887d067a01343c78e1d02c200d4197912302563694002800f1bba1cec01d87811a6a0a4410249ad809a1e3c70e816128c6378419791230256369408189ad1bb921f6075883986d2381a3ffc60d1ca61e143ff82d381d603941698e071a9a37bc16dc25505b620e23ffc0350c1a394c19e878f1c3a05848d480471bde1e3c70e85c322da3784197887c867b10ec225843f067a3952306c60d1b4a041c3c78e1d02c21ffc09587650f722d7c3c78b5b1c3926d604280e701551ffe3068da50f1e38745af8161006a170c2e285c90b8e0cbc1968de11c5e518c10a9433042e0ac4703807d1cb60a1c69a80e728ca1ffc3a5460d8f1e38746e2860d065a21261eb8e2e8c1b18344da83691bc234d432586391c0e0aec14889ce8c1b37144da8d3517561e3c70e8b5f02c200d42e185c50b9250cc10b916d1cb60a1c6f78849008e1cec500860d13fd2eae07383df1c0d2d7e2e185c5047a094472d84610c451ffe9a387fe96b705841ae49b58e02395a4d6c06d03aa053a47fc2df293121060ec923c85a7394c2e185c901d603940748e071a9a34d405b90ad05a638bc6f0828721751ffe2198e508be317c40a0478f87ba37122f8c52d0b8a171c29a85391caa564c7284573808e091439d436987be371219ed6091ca10b4e04693e6816f023405b42238142088c16981cd1b890b4e0818da5020e04246b48d89007a013491142238c82192c11182f9239e0bd2111cd4d1c8a0b4c04180e103660cf43aa878f001e17142e4823b1bde0da46c48109020a0d1c6d28d690446090c8a88e1c86d3040c050804d06d236949118107007a35a21b4c1c91b890b4e2e285c905860b54169433d8b8a172406394a305860b4e11d8dee858f1b443668b56842717142e485f1058e0cf41b4821305a608dc715806f128626b2109c2c70586084c1c2918086d30cf416382130be221041b483a12c3a190432586c104360d1c19f82f916b6360c0ea8382867b0b1c109884106d20e84b0e86410c960d8c3ff833d04360cfc17883d51c310cf62f8821306c658741b488410ffe0b4c8e78641058e192c1d082f5073e0e841f08e19039e0d046c242d3858e0da41d086410c962d7c17842c78b92170c109821710820da42e2823b05a6375c1638363074647bcaaf42d38b92170c109821710820da4b0e833f1bb6345c2e288ff0be221041b483a10c961b04b1a8221070626d4af942c78b8a172411d85c30426085c2f8884106d20e84b0e864b0d8237a46eb83411afe0134163838327e257cc6af832f12450b1eaaf833d04062ce2109c84106d20e84b0e86c10b8a172496782d30476557c2b98b852c6237a41a08d7f058e084c6eb832b16bf0f546f5457386d2210416983a30ae60e8436092cf2abe2ecc1c585c3067a197c83f8ba910c2206c5d89563172d15ce1698bac867b31a41d18baa85a70da41d085f11082190432585c30c7217142e485c705a615cc18492c905e20ae415d80d3043608dc715803b297200c403e843316be0cf46878d15196229ec67f86e30cfa4a9c430882f23061644671959f19e52d7e2f8884106d258742e28bfb17b635f47148e650682107c6cb814d17cd0cf632083690742192c1788e2b05a62104b0e86b30d5630c41eb962d0e1e0cf4a0c887f1c490cf619e961a935b0da41d082d3108258742e185c5179a31146349639186117c62e18369108217c44d683a12c3a17145af8ab1160a2b2cab782d31a3a2a441018c2f0c162c2268ec369074221042f88b5f159655bc16986410c9618e468e4b5f86d221042f883a10c82192c31c83a5075e2e141698b5f1a3b0c2492682ba96bf0da41d085f110820ebc1d28b8505a6)) (q (ReplayFast.packedGroup 6 0x188c925823d04be34c4695803702621744691875bac0a34ea3a3c05d03d5008e2e185c708ba1054320864b1a72127c445805d13ce008ca49455f88ba1e021e3c45d058657c41e38df3059a1e0470543c7858657c422e809d0f020f1c0198d2d059a34ba1e3c55f01fa0b0caf880431bce0b446f683c71bd209342e887b11be9157e16682d50abd174622087668abf170c22e85c522560f3470244c78b8617142e38dc908b250ac04e82e3082a34a423e80330106038405690b90e961d1c0d9875101960b0c26395f11b720b348958dba898f1d843e684f70086375422184c71b9a58146ad805b1af6157c6de816104a21cfa2afd6211baa110c20e9623084e14b49dd44c78886010c35f86ab0aa61dcc2928dbd288236dc125874f0d3635ea05ec007017a170c51f84c70c1221f452244c78b8a29042e18a3f055a375205ec007000a02f426386490d7e15ec51d8a3d0b26084a263c49f145628f42618a42817b0014003841d097602f4263887f0d661afc2a3860f10f628e2263c5c51482170c51f86490c72171c254841508ba0ab473940bd8c9202fc25d80051116010431c9223098e157c25480bc8abf001420e86b30d7e1aac360887f294a151c51d8a390b4a084a263c41d0d661afc2e185c72c0a042c2a68a39098e14741718419146e28f440e847d0aaa06cc85c8d3a898f39c429b8d92855b182c52140bd8d7e170c2e386ab0832105422d8524804709641794007800a008c0038d99098e374404e8dc901ca010c2e185c710fe515c24f8dcd0c1a356c20a916302c6375401a81a500ee36fc05e828705620ab46dd915728ea0c1a263c6b30b86171c3558d29240a58146e8851d149e53a43874007804600142e185c7000e157c43f84c70a3a53a42b9c6b30d56033a263c0050f1e131c1eb8573034a068c69945739a46069c6b244c79a4e038401980050abe50ac6d480431b4e12c42638d5903520f5c6d044c79b4e50ac6d4887f1b5a112c35986bf0b8617142e3851d083253a4a30847d1b6a15346bc815f0a6e32542638c968abf02fc02085c510e215cc034845d08b6579c9118103021601f41ef943528a2157c6d845738c92170c31c85c7082a15cc254455f8086398c69e8e711b2600cc0708441036a057c91890c280bb170c2e3807b00f201cc0bb82e300ba1052003c0050b8a21c40118006898b05bc0f5405d8d7e1aac205852502de52c40994007800a02742af85c30b8e2124b0294571b62131423e8e631cda00142e185c7083213dc0de80070eaa201c73885310b720172262c6bf0d66151c3ad8e5d1cc2174488984c48eb739b40de80070eb61fe42628e70909321246d88d73034a0f5c71f48498d821aac35986bf294a001424f85888ba30394983949f0366059c6c9455f813a170c2e3855f1b520f5c71b81a51ade515c736455f8b8a21c42588da70b86171c2af94571cc5157e6b681a507ae38ca24ac341298502762e185c708b21252011c0050b8a02742e889ad011e157c438843d0d6626b441c86bf0b8a0014047855f10e2154442480410046398c29c8d928047258c6b98e6d1b26070c4198ad70ede0734af987571c9630fc01183ab042526b600286490d7e170c31c85c70d5626b42bd95e705c6105429284a902ee03f421f8b5f84261acc35f85c510e215442d18b5b9922479a4d6c0050b8a50ac438843d000a21fc2e288710d7e1acc2a3860f10f6170c64a8c97135a26d63058c98935b001443f86bf0d66171443885470b86325464d887d8d9255e243dc87b0a6214d46c5487b9cc214e46c8460f82d24b6a2e8c09d0086001435986bf0b8617146ad80350ffe372443880e5096a371c8338dd110fe3734a27854702c614c464a8c971936197c364927f10c247e42e8860b0c1e47d2424c5c30b8e023c24f929529bd20e6026811310f51ffea158dd08f6305dc0f5478f88a2587a3c2c0f503d51e062e185c52255183635f85c30b8e1aac22e961329d1131e305860f098d11fe34d854c813b0014086847f0a3a374404e85f188b215ce07e84d4813b043423f851d0b8a21c421e809c88ff0b8c03d8134813b581435f86b30b8a21c42a3810d0082170c31c85c90b8e39c47318531192e258c8d0809d082a01f422e8e730bda08dc6fb443f839207aa21ec4b5096e397221dd321015510d602592b686d314542c6430585a20c1219ec4990b190c0e08591a0844757bc007c46109a9001672b80051ad2003c08693e11b89003e00786b30d7e1b0435594a5044634d4162c4990b11088e36086ab0d661afca5280051ad20b140508da5001e00146b486b30d7e192c31c8e5504463714181854b07ae0f7c7178e07057a069c14989d6859f012ca7d42238a5a14c472881438b8a171c8e2400f801e394c0028d690d661afc36086ab0b72395498c94a50589003e0028d690d661afc2e285c71b8a05bc00781b3103a07ac0778d4d037a070c2198da51b12043498c85472781003e0028d691b8a394c35986bf02863694763810d263213dc72a844b001e0b3c6c4854b23e2261c576887b29f6088c69a42cf9ca600146b4803d009a37740e48d4d096a2b6a0a1c0051ad2394c01e86b30d7e1b04355817d294a0b1472a82cf0286200c3a88769067a3624026810b0606468404680811a9a039421e433d821217c2181c16f007a01340859223039e) (ReplayFast.packedGroup 6 0x57a452481a31b3e072c91643c785be0bcc1318143000a0fd42e185c501a60f1c8e783d91af637346ea96231b8e14dc6709441287d0f1e16f80d305e604c2131c6b30d7e098c2a643039bf20d0c71442df85be02b2179c0ad055a0b7e0748dc901ce0f7c70542ad88be037c26a426388a650da056c0ad1a6e34a409782de815b349400286b30d7e10741f182631a46041429c8551015a0ab41798d21038612dc02c42f381be48b2156c0ad0a7200141f186b30d7e1b043558d27294a06e402c8aed0b222baa056c539000a0f8c20e8d290d661afc36086ab036601640568d21039602f2131cd25055a34a406f826305bf34e407583df1a5d0ab61568d3901d634bc1ef8d28855b0ab469080e31a5e034c6a08d21083a1acc35f85c30b8a12dc2a88c95136a325a156c00507c6107469286b30d7e1b0435582cf1a4e042415680590aa202f6a5280bd04250ab616781b91a4d098e0978d370a6e578c69d40cb85be37f202cc05500b2032a0ffc00507ea378c2f69606825f17142e384a481a711843c040cb81960502066d4d9027d032e3b787e508410276026830280bb170c09740238092011c6f840078d1a390a002c005013a032c00380cd01de012c02085c50b92171c02e83d70ae6581422d83df00fe1d1c1ee80230062042c069823b04cd04c635586b30e1d033604e80cb019a0012085c64b0b8618e42e48215042e4a6402d82bc800f032c04e8007000a3554066c87f0ae5032e0028007013a032c22e87811a8e1c246a485c30c12190432583cd1a960bd4af88d4505960cfc5bd887d16ed032e002845d0f02170c2e38415013a010432086490c9618e402580ef019a042c098887f02ee12a4886805b011a096406580d48263001404e80cd021611742e185c7082a53a435f86ab0a4a16140989299039e2d7a098c5c3000a1174097c5c50c45042e077804b08ba1e042e185c7082a53a4324864b0c7205bc28e910d09523efc12f83d70571033604e80ef000a117426a40cb879a0bc204ec007000a350c04e845d0f021c243ff8005000e350c06685c3013a11742e286231b7a36ec1268dc901d6356c0b080350b8e170ca7484f708ba105402580410c9218e42e4825904be36e46db9407008e032c6e6887f095202340188103025e1d8c3b291a922ba419c1a196091af5032e0238dbb01d6356c01a85530896183406591d2819b171c2e1809d026253a204ec7ff1baa03346db824b006e3724226809d2c0a37340858dbb01d607fc3a793f11af507fe1678d990e9637442e185c70a3a515c20c8d2908fa021488f410b813a37242e185c7021603a469494571ba1042e0668db705b636e40f780f1013a58146e68dd51b9211341258037009601042e485c703fe34a404680310206042c6bd815f26fa0d1c1a18dc1079236f20ffcdb9008e37546e4844d1b6e092c01b85c30b8e098c39e879307b636f40ff80a11b72375412586490b8618e4254851d1c025184b1193251af5098eb028dcd02ca057c6de8d7b04c2457c131840b28c1098e2e185c703ff1064098c51d1ba102766ea8dc9089a356c04e8d2901d204c40ff816102c636f42958dcc83ff03346db82db1b7207bc0238dd5049600dc02085c30b8e1cec3a4875f04c63664a7681ff2655098e16d8db901e2012c2e485c7012a37740188d7b02064df41a388ff1b8104c66e4809d1a5203a46ad8dd5089a03346db824b006e012c020864b0c7236eca3a9611057623840988ddd1af6056c18341ff89ee11f420c41319a5248144ef412b9b8236dc16d8db903de040c04680ed1ab61afc32586c11af604741a3958b26d636fc1bd875d0efe0cc485d812b071a2ed204ec09d297103366e894410d661aac43f870e8197170c2e4828725ca584202dc5c90b8e012c046803100471afc36081cf03960472003c005000e008c2e2800510e2016c21e40bf8b3a327a05ec59d23cd02b625b8d3680b717c400240238b8a21c425b8dc6800f001c011805a813b127c6e8405b800a171443885c3000a016c22e85c50c4602fc320864b04c609647048df105e60b344f3405b8f1e39942e185c514820ab451f4023800e001405e84c70046016c20e8641017e192c2e283cd1c8e02748e796251be60be416a8b92813b391c73780bf0c82192c2e185c51c160bd41688b911726182c5ca405b80b6170c2e38459082a11f485c81b30ea5016e04e80fd0086350422183df1a5e038c127805b015a05a421f40ad88b20b8c27b809d1a4a02b4691815b244902b604e8d2508b2581469d94370a6e28e202dc0e308b20b8c27b809d0082349c0568d25036a527c3aa87610eda016a056cd270116093c071844301fa010c05f804d09fe05a491181030216348ca3481611a62455412e8d2d1a560b340f780cb0e861e4c3ac402388ba02b407080e3004602743c08d2e815b170c2e3845d082a11f4056874b0eaa07fc011942b01fa02743c08d2f026203340d9874682630b0c16695f11a59008e2e185c708ba105405f8022815b170c2e3845d082a11f402180bf015a06cc85c8131004734e424f805d1116524c13182590046382c1668df280b7016c0848d2321861d6a056c0bf078e157c056808300461d4ea1580fd0e8d02b605f855f078e170c2e3845d082a11f402180cb0ea61d240568023026302743b085c70b8653a427b845d0b8a))) (q (q (ReplayFast.packedGroup 6 0xc043cf879d0f061d24103800b015d1d1e3ad86d5134d1cd64d389570daa1d8a00bc015002e10ec036806b007a00ec037807107ae0f7caed8f691d190cee39684f700d601c423e858d09ae157a00bc43b00da01ac01e806f00e2005caed8f52802f005401e803b1d0a0f5401e92fa802b0cec0d8803d002e005401f87350e8e220c439819907660ee47b14747807e00f403680170e6a053c79d833b1e8a06e44394735867610ec01e803f0e6a04b47b091d90e8e46f444247478326221219dc43b007a00fc19d87350eba3d8239ac03d007e1cd219dc03d007e0cec8de873587ae3d3219dc03d007e0ee47b183630e5a10ec7b3806d002e064c2bc8fef1e7607143a388b1115a0d0419d443b8efe1dcc4d487670876238c39688a31242080caee873512b211d401e83b9007e04a47b1951900da005c49e8fef1e763d341a083cf1ebd1dfe3b3843b11c624843b989a904061cb427b803d007e228c09485871ecd1dce36a876312b21d9c21d88e312421cb427b803d0076228c09480a90b1a3a523b3c94d127a26e40d883a70ece238c0d895bf03620e9c036806b00de01c443587bd0fd6471c43c47678e5a00f401d8017002a00fc020827706120f1c4d488a305762484094866f12b20fec7bf83bd117e06640bf8f488ec700fc020866b0bd11d860d88761124e553c49785a912511d86396919b12511d7e48e8129113d0f1e01f8041078d0b6688e82d922291d761cc8385025a4764467475b807e01044d385e90cda237a3acc945098625223a9c59d12dd1d3e36491fc8e8f22cc21d88aa8e5b06c4396874392ea16744af472d83620ab6020803d28fa0ab2306c9890b5e25b22fcc06d00d601bc03895da8be30e5c43a457380da01ac01d804100de01c42b988c712263b9443c4573807a00fc020857307f642447c48203025221d22b9c03d0076236444d80a902523a522afc03d0076010474a94851f1114ae17a917705dd14a629384e70b11146e101957a899f130c9dc41b18362010401e89a128fa26342cb8970898f16f48ed443f9eb23ae40d18fe888770e74096443583723bca211d00b066240d21ffc6a70d6a14a21eccf5b29ee3faa0d8c1b111490f1e36a92888363248c4bf8129007600fc0d888e504ee57344d089bd00d600f402080710cda19bc4d5895b09ae130c1fd8f8683630a1c4e089bd0cb225fc4918397259a218c3bd812900da01ac01e803f07b20f1c0f581b11ea63d341ea92fa87b326844de806b007a00ec038895b09ae130c0548e92878f0064020806f078e4484335931a878f0ef44d089c1073e0f1c4cb859112e10f1e4d0897f12460e5c09486d300da00f400b80710f7e064c9d98315127e26342b7815325d615547c183411e7d0bce30485e712ed0b7e04180e108765632156c2ad12c216644b342ad8b3a16bc4c24225844a264c2ce896484c31b3c909423588661542112c5930b52259a0a1c9230b32243a096c309287904ae09588b70b5e22d2095c5b30b6a258a08ec5cf025a0ffa085c25908ae4cb2065c4512ab1030e0c58325262d025e04b8652817b0b3418040b78a1a146c362405b943a28842ce8a2880b30cbc7be40558cc24ea2029c58d2b2e161a009c0131af6014c6c680eb07be3602029c05928aa364c009c05900a6004c3c584991f7e015402d401380a60ab400940b18686530a009c0b100a61acc355801301a61c3a009c013016e00141fa86ab0d7e148405e805901be016c31c864b057200ec085816f28be07aca1a8ddf1bf902f61eb8012816f014c00980590932133c02c80530932163406f80b9004a1aac35f8013000a0fd49f0852681630f74009405b9c26038c6aa405380a601561ef801280a7014c00980590076015402d872880a70164009805327c2043406f8025016218e4324800507ea02e425186b30d7e1b0435594a50b0d02c631c8649000a0fd406f93e1004a02e4251913f0a2a0f5c1ef80578d66192c31c86ab057250cc38740538026016402980ad07b201566a88d4701ca382a029d4410026016406f864b004a0f3c1ec88448027016406f800507ea1acc32486bf0c961b042e186390b9202f402a8d990026372407280eb1a8636ec025808d05b602b4a5c90ad016e36e408e84a31b6e36fc1c093491b9a014c1308a4f22be13dc0588dd50196115c6e08dc70a9a0d941a385371805014e6df960f1a322ed41c889f0802701546cc810900b208d46cc80590b8617240568d4301c6022c6dd90ad01a636dc8e7812f000a371c1f18dd500a6015c01c8db92c4607bc009872d0fce1e3421180c30449015602c80550286372202ac05900aa015c06f85c30b9204aa05ec05900aa015c06f85c30b9202f416f8dc9025703940758d431b7602b416790ad11fe04aa16fc059017a050e3808dd0817b016400283f50b8617240a182df015a350c0718dbb215a034cb0d80d3025e02f216fc14300b208d601285f91ba1050e6cc80590c961b046e480e501d6350c6dd82db016e36e46df8381019637041a38365181102f66cc95af0b8617142e48b011a1a076c11a9622815b00ec2e485c70869016605680e705e60b7c1318143078e38246c080e71c1e14dc00283e301c2351c6dd80df0d661afc36086ab087e0b3c0b78d9f03d604240d980bd00b110fe07380e11a8e36ec06f800507ea1afc35585271ac2) (ReplayFast.packedGroup 6 0xf3434b47618b4222d23adc75b12d11d7e028804d0aca1d76375854c8eb716d445c46f580a2013437a475982264edc9294753834a51c23a7c6ff0de64e1a3a3c0112265108605f8c9f0b222bda064c01118c102de05b92f8801b1d5c3f280c9001a10823a1c5cf09fa2f7a39ac03301c21cc2396c4e50dd647ea34bd0f51e6a12c487b460d8de61bfc10445f98dae14922f8c03500663a122f2c50d25f115ce008950b292d157e1218343028b0d6ca5f81448a130b4416690a88a073ca479182cb1e6913ae275914688770c2496482ef13f21bda1e3c65d04d60bf414c42ad80221af440b91ba836300a401681a080e32bfc55c83a7158901be2618c4280db142434b850280d70f2496740418d0e4d849f48412807f0d04a37403d8d9648e499e403b84d20aea00ccf19059a408a008c1b100320044036806b00de01c447e89c1137a25c433c87110d9a19644d084d5098200ec4ad846723fa218440d869305fa0ab4472894f078e09c497f91cc807700644e08659002223f433c803b007e01048bf886110361a4c17d82fd11ca19bc01e433b8ca2129a179c2fd24cd0ab600c801111fa0bec17e88e5007600fc19d429b8746475a112c1c11f31081e30494d68363006449141438da24b0a02cc05921960cc47b9401980321d4c4cf412d86324c5202cc32b00b100f6a6d84a680330064156812d028600f400881b111d6553447441b180320bca0a1c6c70d961b243b18976803304b40a18011053606c44738395003219ac11241b1807a04b40a1829b055a196433a82071256242436f83b10361081e01e812d02860a6c17e8675007e0104365843b040e19ac2f28609232d10ee09681430bf20a6e156803d0cb219d400888c5119a235446386df07621b2c2f891ec844b0ab4008806d00d601bc038820711e223a45b588e710ee23d418b812904061ea2103c2ad007a081c9718859221e46d448092211265081e484922112ed00661568011003223c446a89090d9a089200cc03d002201b40358019008201bc03886cb2b7a21648878207044a23a44738877062e04a43d48203263623d2112c03d2b7a216488788610f2e19d401f8041236a09ac17e8901232e486c30485e51265081e008829b1189050e01d803f04f60e749ee412d855a10ec0a1820707420ec41da892b124e22c409688cd223244948bd892e825b495c430879712020e540964207840e089436682ad007a196401f917f0e3a548442c89351256443c209918f12661a741fd91a31105081e156803d12a6081c49341438022050c479443b855a00f400882f311da23c4475925710b2443c21d42f3855a00f41798947124a1b2cacc42f3807a19641d581ef07220ab4446803d0cea1b2c3f08882844b0ab401e89011212081e365952083df0eac0f74143855a00f433a801105e6050c01e8675055a0bcc1038225002200f4475843bab7e23a2112c03d0cb219d426182ad05e6081c21d925710c2206c34986cb05f601ac03884d7044a24142c688850252157a112c03d0cb200ec01f83ab03de08941c282b688770ab43a142f38cb200fc020886f10d6206c39987af12a6130c8fe874f0d1e1b1c17942078022081c2ce88ee840f00f41568675236a196401d803f124e24ac103925710c2206c34982fb05fa233419dc39d056d050e47691b5124d00f60a1897b007a0104a3e860c853746d44664225a3b248220f7c2712b8506c63669522825b0044474826b00de0064119803d0076220c09680a905360b2c7444143926e004447c91b510d61ccc92b927f0e69004600882250361047633a83b30fc1005e0be919c8023047423a843b0e5a1b2c0d8801722fe21648878675002204b43f095bf076607bc0948905028622b42a7890a83df225444288730b32153c447412d910604a4480411d8e5a005c00884f70b1a04740f7812d073a0f1c035807109ae10ec39686cb036245fc42c910f00820cec87f83fb129656fc499433b840e56fc3ac42079262130c49341ef88761cb427b858d0d9606c400b917f10c2206c32c8675002200fc020811d0ae61b542f386090d1e130c4878129112904764438129120d005e008875f0e5900561fd82d88023005c008843b0e5a00ec01f801504ee573432a866f023a07bc4c48747113e255c48e84db2ba107be21d812d070a0f1c39686cb03621c4cade885f10b2443cadf8901126624b418c84db0dc21d8449a411d807e00ec13b95cd0cde18f439684f709da550a00ac0110e5a10ec36581b111be45fc42c910f2b7e2332008c017023a237c00b811d00d600ec02080710676234423a801109aa129a008c017002a047419d88d1002200f402082070b9e3e2424b88d703de3e1a103c43b0e5a1b2c0d8801722fe218440d811d0cb2554446b81ef8982234a08ec03b007e09dc096839d2b9a19bc19d8944802310ec3a386590362005438c872d0d9613dc161803d007601048bf886110be2164417881b0ffa00446918e950b1a11d408e81ef1d2e554437d84bb0ec64de496388d883df00ec01e874700d601c434684d51d25047621d87470cb206c433a803d007600fc0208e8b0d220c2430488d90daa179a008c6750e261d6c3488693089a092c074875d015e1d2c3c187d70fc6081c08e8613002207bc28487f52a291d76125800b010e0224103840f10321e223adc24701ce)) (q (ReplayFast.packedGroup 6 0x54d24c9c6cf0da627fa4b5c12904063d9a485c02712d5236e46d890a846f07dc11b498d941628d41d38a1a93130e8c50c4985a8522b2a4bfc319063a2efa478c07b026623c24bdca570b4a298a4bccb9b0b4a2e7a4bbc6df0db61b7460e490b92162ce24bac1a31ea905ee0f3817a92e303c403f496f92da2724a9f8ac492db25b4510818118b125b60bf818514c521b649b886d15fe337c2d38cee92d70094193496784e220aa4b2c04f04b201fa4b0c1f5042d250e10486c524e60682441c8831285257ea3e80cb0e5925764ae85930b322f8a4aecbe90b4a2f924adcbf717de163c5f349598d9e1b4c5fc486d92b221b457949598b5a544a4abceb3208206a47aa4955974a12fc5c74953898612f4521494f94e255045184935876227aa038c071075a24d24a6c387071a281c1d389f092970a544a4c5cf0239251e3759590928b01bc61e8c6280df01bc61d84c11871250e84482911dad22164428f1d052239fa20fc93d127e107c60d83a719bd24fe60883a7195924f661283a71a0924d649a8c2a926f24dc2d0859b0b2a335a49bc93715ee163c57849378b32164c5754935874a319a499c93316c60ed4552493387620ecc549490b961e0ec459248db91b6242a498c93118ce30ac1d18ba8926324c45bf83b1180d24c61d583a716e924be4948c0b076a2aca496cb85152e0ecc5b8492b874e55ca494c3ab07460ea455f49278b3e166c64e49178d4a2b8457f859715e11a9635285a10b3a166456b45a38b46245a492d037201e0cbc7aa4923805a00bc19340bf817e164c2d08ad8924352aca5881a0923b01f403c856e922f2d6c8f18cee92272f1418b8c04921f302c18b8bcc85cf0b9c90e865292172cbc1d18b1291b70eac1d38b0c823b2d345ac811d0b422a3208ec8db16660eec08e48db96ae236c4ee49098d9a0e2c31748db96b2047446d8a8d16560ef458882710d060e4441548db96b216845a642c7a10e431c1978f74823b2d5c5a68b59023a164c5a4411d96aa2c744ee8b2b16b2236c16383970b3204743178b43151a231459949078d8a14841fa8004920b0c940c5837c920312f465c48ff91fe32042608c7491ff130c25f8cac91fb25744df84c3134923e60d48eae880b10142b5852691ef137423583fb258223d441485b90fde120a47ac3fb24224b02479c07b2521131e18c84c691e3551c292440184f21002477c45d07d6105a476d55f074e0ec45b244918066039c8d440918c7a1914248809129b9181ea668481171503362e186d50d89002e336932e801309049a98755018e002400580cc86970a041dc82f485f31ba41a7836106be0d2c10d86070c060be417880f1111d23ae217872c91d31a8c1b548e78b7a0cc419493690ba923760c18a4691970bf49b248bb806600dc01c80351ece3a1c24f8f64910322041cc88ca8f531b343d4489d811e0662342c45909a11226019803908d6196c2448684862703dc1894337866e26c234ac03700721b442ea468589ba534a19bc96b066e26542d489b2866f0cdc46e8667113a0e6401986950e3e2184431877b10be1ff43f6896b006a23a40d7895502fa11d42c089792a96534a19bc89d066e311401b8035122e1b3418c87a8866f1a141848037006a0e741dc9241237a245c21d8315052e1b341f0834f066e1e9442f89af0ff22272342c96b00661a144aa8665133244a43f6886123fa1a5636689168d0b26cc4d786590cde22ec4b588f70d0a00e400285a90d12265438c84752232194c62282690756239c34a48bb917626642d089b291d300cc01c93fa91cf0e4444e48e5836e05741a08875297e454a04ec239047601f401784328023004404e48e38022472a470c0111285237e00895f28183004406048d980224c7246bc01125a12356008959e91a700449d648d180224e72467c011279d23360089394918f004489648c580224ed2461c011269d22fe008930889ff004427f45178022145a1a2c011068918560088614916f0044a0748b5802246c242dc01110b522ce0089174916300448d948ad802245ba277c01109dd0c36008830c909b004442648ab8022445a1f8c01107e12296008910a914700448d5489f8022469a44dc011236d225600891a0908f0044423488f8022452a018c011006101fe008807e911b1c6c38c819c910f0a4c183488585260a3c73b488385260a3c761487d857a09f413d819890f31afca8b800490ef1afc35a86bb0d5a549243ac15d027d21ce1cb9278863f00dc18f45d180921742424c711235d20663619334902f1b34a9b47d98d921f623ebc7d700090176230805c900f1b34afb47ff8c8a496a3fcc6cd2ba51fd6367959a8fd71984ac147e78cc24e9a3cec6d30f391f9633093668ea7041c3a947e381c256323afc4e50ebd1f860e593d4863f0c6418f47d98e224a9237cc0f50df11f5e08f8a4c8f7f1c44a7047a78da21e9a3cec3192a751e4e36992e88f1f1b343ec478d8e324a123c5c65b294d1e26154870c8f07070c0ad81050a720034a26477f87320e5450347738da64bc23adc4e50aca17e234bc75b12e6230c34b875b134a25cc26089be8ecf019403181ea8ec707047d240bd8482491405e47618d4e1ab42a6469780963cdc02886972ba91d6e3ad87610b3a1d6a34bc051009601343b184b10d2e3f5a3b1c051009601347ec86978382) (ReplayFast.packedGroup 6 0x4112630c63d2541191e31b864698b33d6c9e88eba988b412c7ae81a91d7928ae81890730d1a41aa4a7c94f12a61304515443788aa10da621c1a31d6d31060b9923a987b52ec0f14c3b8cea57e2151cf7721ca43b47e58f311dae110c1514c39a11243b42e790e098632a241c58a8e85bf00c444d83f285930a2416482de8847108c7a68f5106563d4a617c16d297530b645583e09817302c7ab4c1d82c251a2608cf13096e4182607c65927723012605d039065e4042602c6cd2b792f4601a803900663a425c4d4e526762e225a4cb491e7205747a84347a7ee0d1a5e7cbd109822f3a5c5cb9317152e465c88eca9807011c0228f9696672ccc07580e71d6d2fee01a803700663a1a5fcd029038a3e625acc005056e34bc6ff8e17129637625abcb5716b121e63558878868f0d1c8668fd30686429a1a3c3471f860cfc7dc434786820d1c84e4bef86820d1c84f4be986820d1c80c4b25964a3c4a5f1c45f26a92f162198bb58b8e53225d6c1b71fc12eae9f4955722d92d6e0228b5a96bf01145af4b7796ee3d5a588c33f1f2d23964728b10972b091c126900a91cb03ac47245d9812a17625c9c24f048e09345c3908497233b9c3468ee297172e1c5bf496192c2085c5c4c5c90d8902c608480b0970f08f49fa824496ff0924128907c96ef3d3c3468f5c96d74094346903e8ea31cd43a890b496bf01240238fb696b7011c0218ef496b3420c12590d496af09241289092969b01145a64b5596aa3eb41988fc08847108c196832f20192d56196832f1f5d254626184c112a12d360218ef28c9f09443274b4982c2056c7cd4971809625c25a1c92b16f92cce75680e920592cae78380e11d5903960728b2a8ec71d8c78940e581d2039473a4b2b9d6e03847894b2583863e923b1c76320a12c7602580ed00fd2c4684b90791e4d2c3e78381c31f3125de33a955112ee464a586c45d07d2032c30b84329603230c1f94aeb8c7619342544a4da0fe1b24986495d849a05844add2bd060125565c38955171123960718f1291bb0144228807e8ecb040403f47538522047235dc0e301ce39d2358c16302b63e9a010c02100fd1aa607180e71cf9193e227917082a313840a84643a6ae413c22f85268b1f1c3c2b6856502a5118e08488e4879f19b41e1c6d50bc1067e0cf8dcb1ba62bac38c85870aca4792169c5990b1e29aa160c95d12b5074e01c9254833f067c8f241cd82ee533a0cfc19f058214b40e6871907ae39049858e3b0a7e38d425785890b0e11f427b8511291e38c20cfc2c1033e0724446419f83a61aec35895cf039a1c6423183df05a60f341ee85b9078636bc0cf8db287871c641e783c31ae2067c6ba43cf8e32388c0cf8e2687870cb43a981610eca1ee41ae823d049a01fc1e783c31c21118e9f882c085a71ac435482d307ba159c38742d38d761ac423184570a8d0b0616086b10e3256442c342c185a61ac435d854b0a5a07341ef83cd07ba0b043218519288d190e6ca8e271c9a385472c804502ba09340e2834101d60444aef43cf9c2a39341c2864f0c8618ec38d807f292603bc15e82f51a7e0a4c46d42c187be0f741e68d951aea389c7268e15020a0cb412681c506820b02169c1cd05a60f5c72042d38d761ac42a5855103a614b438c83df0786161c06083dd0a22145411e83d7079a0b4c70d8e311ad6359c6c38e0302ba1114082804501d648ca1e1c7190c9a18ec2c385890a224a72169c3dd07ae293470d41d38d761ac40b481770a9507462ca95a2839b1c6438d82d303a2074c0e781cb1c92363c6d581cd0b22167462e8c2106ca0f3a0e8c2d30e321c6c1e181c903a236ac7248b0111ba164c60783a71881237638c871b194a23746254b0185a60f0c0e88e49039236ac32191e51aa61c64327871b096e16442ce8e5f18ba308429f8365074639a49858ba107a60bd21e1c6431aa61c64327871b039a16442ce8c5d19f229ac1c88e3907a60f0c70682f51c920b445d041cd8e321c6c0e68593181e31041d383cd1c91073616987190e36329462581cd11ba36aa0e6cc150e36312c65d8d8f039a291c7248391079f0d0471c83cf1c410b4e38c86bb0d6224dc586854b1b1e05dc1698d53017e070c5804b0d82d2053c0898dab05a61c646a980bf037a2c062108ae095ef18e432484a695d716e46e74ad99d72069c7f44a93808e010c7824245952609141278241214109165499095048a42c2549c24304a2093484d4a8d848a094480c4a55865a0cc48404a4d9c5a0d046c348458182118c935425584aa08ca1aac0ed1f7e09e4422403f82b60d0401f94bf06a9290e956803090330c9440c4a41876a0ecc5b94a3f8d12194a51bd3e3077649b250dcf0b1fc206d47ce4a0b834a069c74247bb8f763d4a004c2cd00111e0e25b8782886b282c0de843494173bf40e18f8e8abf05742af49f18a6212bc6494885910a3c9473d82951e350a8e25b82a293cf164c52a49df880e00c24eec14b02f527062ce8a1c937f16a450649bd8b3a28324dcc3a5143126d60d095b9006126ce36992de9363227c8c849af84ee26b62e1866d0ca50ab636082ac935732cc887831d074e4eba4d3c675134d26a633395c4934f09bc1c7882a934b4ac48da49a1821a4bb2151c0e10f0507ce15181f30421267e0b181651ea126660bb856e932f1c449c6499580f2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4eca609c59d18252e061da8b809aab164c57a4c3398da0e9c6194bb198da0eac5d743a998de2c241d48bb08c07180c11a4ba185c2215a43fc65903dd138e32c84e3272d04be1ea812e876319d43398b0485ef40fc811833f20ad083e0de8f0c825f083c35982f7025e35541d885c50d7e171c2b38234876321fc41c8af72b9504be17b820f1aaa2e8435986bf025e15421d1c3a3076224b25d0c5c90b8e01342b28587118e4d2a29fc53f171d18768008edd03463e022f0cef3059a3e5a107c707041d10267df826503c9092e1258251048a45b483b420f87ae0bdc2b285870dd61bf4276820f1aaa1dac1cf4225a8a608943468762841f0bdc1e285650b0e1bac37e94970b1a1784385839d08122e8430e82f70e161bf42f085650b1a161c1e2839d081219bc23a84ed0e3215a437585671aaa357c33486f5094e083c20b4ba185ee1c2c37e85e10aca16342c383c5073a102438c86eb1742329410494c4994b15949884ba185ee15942c685870e161bf42f083c5073a102433785670dd6525c2b482ef009e083c8b689c517424c42204c66f08ea1baca4b87190ad215942b393b304124ce46b38d6923e632942538e0108124cbc10688c69ad31c64a57832703f207dc68793770c0a1a226b3c4750e3215a42b38d6705d603440104d67a7ee0bba2f0c3d70bc135966cd81bf1b852ce617e8b388bc30bdc2b28d550b0e1c6437e86eb09da1dac2f08209033249cca4b4d618b6a342a2f0c2f70aca161c6aa81910dd613b4ae786fd0e3208243b5858d092e124c2f0856726ae4d344718b89078a47cc4da8d0f073d355617b8565193f4c442c349c7949a271a080c09b02012f8e08992ec949b1af453a85ad14c51af62ca85a114d502fe2108c9f017e2b8217bc2f717c5142e35786bc87d7142c1f5492b8cbe2932493c5a1124d243e4bf890e87470e8c495440589d21012465c65d1195348632c9562974304646904b7f849a2dfa326c16f0f09024632680908eb307543ac479b8cb61e6a05ec0470179271613b95cc868b1c6c1a244ab939a27142ce89c885ef159c2b282f7099a4d542554107820e125217bcd5505ed089681482251e0d110e1da83ad12590bde69b856726aa238c2b2844305ee4be44468ba085ef110c37e85690aca4be4ac38443078a2e843858b490dfa1c1c375819d0ed64f3429d842105ed357e36282091a41074664f80bf03a1110e1e884429ab3078c99c811300613556aeb84cc8887110c5f1c70707ae28aa221cbe30885329604680ed163a37f47df914505d6099a221c56507ae110c65283c528c2077a255d5eb095535360848494994b0f5c6524d2ba4ee53442a847358e6a12d46a04ca5888645ac5d0c3d914752e368f5830097171bac35691110aa1238e07995e28887110c38381cb145615a4025934d11c5110e1eb84430aca32925c3cb871715110e221870714551dae38d92be8eaf1c6c1ba88df0d891d467598291201d14fe29f859d0b262e3229fcba10b222e5a221c707099a11f422f9355036614b48b38f5b1d763c5c81e903120e60584021875710663ea40eb853f20aa419469582d108861d423abc76b0ede1d243ab950d05fa1f8a51dcd4d1aaa291c2c98a3a9aab16442ce8a6a9a9b29d451e85a914c51e0e7e28f2d1ee243543c190d09a4f0d0419f8fba8f07110c3c14b95859a3b1217bd0730d764154832844305ed1af635e86c11881174e9c985d296d72e5480482492049279e6a690048c7f18dc31f82f092f72dac81c41018202349a169c97b14ea0b4c530497b92f60b4c4f34d539eda1a347c64cd79eb6335c8244d51a95e0c9c0fc82b89a9b3fcc34690069a97227462c43c186ee0f026a4c70d18b12a5e7bd8f7106563d9a54aca9712562a526a3c6dd02591d9601a9206841f002c10782b10ec9047632b865d02390086a57832704ce00826a2c905026535067788e8303463c0a69fd12524f60dfa69ec0f324a534e608681a09a6f03f4af14d3591564f9a699c5890b1a34c627385829a5f31941c48bf49657579401f46bb8d762caa696d12f2bc534ae83284b71e2d310e7f38c431ead349ea17807e9a4b0e7491f4d23864600c2690c08f06ea066268fcaaf150e0e3c5534d1dab5e366268cc1010e8d345e0d181a51db5345633782bc9a1f19bc686c279057511de862847701c63cda23bc477218933ce12e926899c33f7478381b51f31302e7d28f13036a3f9a5a6cc0b12b5187648580dc8a13187403f45038a12140c67090c08e6b3e2c77481a320090bde5a69073207a3ea478b8ebb04a20d0417b873498d3409c75681a91e9d282e95d91a488ef3f6486990ab1e6e00260ae8008867718fc19d43e7abd64aa2014c4ad005211dc1f349df94162dda251c6390c92128a255c6390c9212aa44fcc6920950b7e44f89df05bd290e9f189051485338616a909899af06947f54cb180d201942b7400986860022652c173264d2e4601c803317212e4e2bb858687d7116c1f5855897172e2c5c99077049642c22edd1590bb5282e0d48eb68f771eec5058ea31e8530261c483971811307682c8dbd183a356a64dd0491d76069c7f54c9993fa29cc1c58a20836f3ea482a81b71fd514262848502992f1cfc3cf830105960b4478242bf8c72192c15f42af85420abc3294c958c72192c15e4c91827602e2634d0270d1a) (ReplayFast.packedGroup 6 0x168a2edc6470bb517b675585ed1d7920b65138a05070e2782376c07b263d15fe4a7882c82f723c40bd8b430afd174e1d983ad141105ee478817b0ba64d1446a86ed032a065c1e489c291ab454462c46ed8ba605ec82483c92c2e41544a688d48ba705ec5a185d30af61b0c03545d3968605ec38c85d306c252ec8a88c59209e03e44a988b5019241cc1e4860d1a96412441a84612a9e1bb496c934107222f32376c5990b3a485c1cb8bd28ba72d0c25d817b0e320f248a885f913ae06343768309087609dc266866f2a9e0bac82488d71aa20ae4200846103fa29e432b85d28ddb05ec1e489d703220d84a5d86ed03c5174e4dd85990ba6182c52d49e98de61bfc6a886c493af1c6482a89a908760254306819893a32c7c51249cb963e2cd41c98bc893874f8c95d8030935327ac4e189ca929b25344f98395144d23564e983a713a105ee4788b2d02f64d145a188d507760ef4824921913ae26a232ec6590cba27824ebd44518b126a6b0b859914be287c4f489a913ad2d16542877f13c52d0e23a84cc82f705ec4784a9f87123122341ca9f0d064b620bdc17b165b0f8426684750af64ffc9c74b15a5b22f341c88c0082f705ec47849938df61bbc3624461a536280c540838b144905ee58a83cb099a235c13c81d708ea48a4337857b057a0ae49c7944501f2097c230817b00fd174e33a85990ba6264c5244b15899a0f2c3378b1509ea4e3c43e846126a92c569e484cc8bf3139c2fc495381f24ca23b5c8ff0ed51ffe37487fe8d07254c1d1838b0d052c1e5a28b2c8d0724bc5b843a98d060ea2044c089010e18d2563d02f01c63c52550c2fd173124b65a1892c953f24cc4768bbe8bdb17b475a464f82ca193a4f6c15d1f4d273636586c90d9a2f7a4e5c9cd075e28624ddd2d9140d005600a8a5292fb116422983f292d70e6458a438f871e0e544f9495392a62b241da8b8292a70eb455042ab93da0aac5c149398dba1b7c60d492b83262292263c717098d247e148900c920323fc68448fb8dae49ba478d06f0b7241aa470c2790061235649386a515e2165c57048a191e2207c20a462d8d9e0c74316484d98a2319a1dfc3bf11890b7e32586c111be467a059c0b305bd20b64a98a328ed7240464246838ed60eb45c045738ae60b2c1688e788ae72e547404553a22a504419c4505864e52bc68644fb9a1624ac67f421ba062039c75d412f8c9222dc8ce403b843600ec35f86b90b861aac2b286eb025e0e744b092f909f6331c5388bf3169e04a46ae44fb89f6086c01d864b0d821aac37583c507061bd42b944fb807604bc10d856507aa161c70988a10c961b042e285c911c20eec11d83831c9637dc46f82cb11f50b8e18e8c26843700ec27d86490d7e15ec1cf85650b1a00ec2e2812f09a6084c36d83d509f61afc2e485c70ad21bac2b383850dea4c4446a85050e0e0b8c41c80b50562154403f841d1576099c951821b2a2a267441683a70c610b8e2b3856505c616343248639109a129c03a95e28a0b0d7c3a380b5109913ee2b2803b0b8604bc1c2855309f6331c6838cfb19d61b2c32f84dd0e3e217c3fe8505198e29c40948bf289f700ec2b2812f0b0e4be46b980050b86171410984d30db6330434185932ab613ec6788bed06321f62450c21310cf16846aa403b87aa00ea3b5cac707562a7a3a8c59f19411a8e3a890288d4331945d3822718511a0e6318c1718dd19c618e8319176d00564f18a07146a005453d41af804e54aa01dc565025e154c37e8707078a19c401d81af25f21a0c4be8cc70b422b9c4628cc08d070e741c292cd10be1ff43d286830d422fcc6138129062e01b4adb83f503fa179c5a746a1873a0d8c37586a30d42163466985930b3a3282351c5a10b26267457a46a1870a4b3442f87fd0d961a845dd89390252231428284dd183d1a862c9891f070a4b3442f87fd0d9604a418b806d0a0a1ea41fa84d903fa53543b593b3193e2d2c4b58cf08d0729c445089ca835f00ec33883d70aca04bc1c292f9035e163464686830d461a845f946a38d4216745eb46a182523d6a341c6cb144a18bc50a41af807619c42b2812f070a2f8401d8671025e0e149668859035e318c4d58c26835f0e1401d8671025e4b3442c83d10dfa1c1c0d78c471356219c2c9839f078a2aec3758c1f16f21a84a4b41af8ce204bc1c292cd10b200ec51289ab142900ee33887070dfa159409783850aa6333c5418cb70d964b3442f885910c61ff43d28cb30ef600ec1ce92d517fe01b428283f50d46535468987a880772a0c6378d5f18de2a0c6678385073e4b545ff866f035e0c64adb80a106de07f401d4671878a04bc68d8d070ce226ec6274671825e1c1c2b28ccd1502346c1e286fd07a24be45fe8671025216346198f848ce304bc6368565199a2a0468d86eb070a154c1cf8bfd06321b4c0948cf5292e1a0caa7877509a619c436d9423160e1a869d9818d1acd1a0e6368baf17621a0c13893150d421a748ea4c8d998e16746464cb78aca16340978c850aca342497c84cd197212f496a8f8a939716844e5491f923e23145f64793862e1e4a450c8a1118a316e2c98a669377341c4dd88c5196d313e2d08b06982f164c62d4be197c2313c366862f182d33d66838cb799ea164465b4d5f8306357c67b4d69863206ac3bc877d196621949654d5f82fa)) (q (ReplayFast.packedGroup 6 0x4ff2058c10700064ce405881df03c205b40a993eb01e20b5c0128117022a0e0c06c830902763efc4d3805307b104ee2b6856b061902c62d186fd0de2041c1ea8003185e078c07895750612099417082d72b664ce438c88cf116e269c1fe813b0ada05cc62c858d0af20f9c058413b86120ff44d386fd0de20f54132830d08b615ac99380b10b1a3162083c7070e16041c897807300061bc437e81cd0276168a0e6c10700e6000c0e680f3187907360be8107225e01cc00186f107c21bf41c293390b461c64467922909ce22dc3629389062a078c068893120a2251463f836b0bda446a083d5e30b46000c37e86f1020e15b409d818d0e324ce4273806f0d8a233c2b5807f0b1e52bc41a8267045e08ac21b89b482774ce4273806f0e324e240ef41078b46000c37e86f1020e04ec61788348277000c99c88cf16e20f841c286fd0de2041c45b8191031a079403d813b00060a1209dc719070a02c409d86c5295e2ed42ac413b88ea15dc27983eb082e489c2ef84a8816311d45b8817d0e32535409d9589062a02c421b954f039a0dc49cb885919660dac1b7826f144d02c618a8b7102fa49ac05841e580064ce44678b71116e064448e807f08b621140f282858b1a28aa0f2cb7102fa1c6423a840d0276562418a80b181620736629952918cd02c60588d03198a309466c893d0c4d02c60c487171876273432c95bd24c2218442f841f105e02c434e893f08c617ba083c00326721c640ef816d020d02e634f8367063247b45fb40b18b7e212c37086db19bd000e1ee8002812748a499480b9012634c2037c6c1116e5292001c3cd1a6e000a004c0e30011000e383800280b321fc6764003800601640c985a280b31bc41ef80590dae000c30781cb02fa0f5c2d184e72452546c0c485f914b62dc49cb88630ef606ac08f8b7123ca2ed4a5e82a3096201bc5e788ff0d9a144202cc00303960f5c0f48a5b133207340bb83df0de2115448e84b1126210ec4228265167e4de4923400387ae07a40bb800329e624141bf8153050a03640f2400387be0f5c0bb86f10dfa000c4cc81cd27a647942d181b3020e079402c8a5b169501660c485a316e2115448e858d00a611d420686bf0bca296c4e6939710be02c49bc84a70c0219bc10c830500b224fc23140b18b4611d48f28fbf1bfa553c17580b1127e337c6658d05121e53fa49fc5112a52314a288c93f0c5e16bc60d4107a712054c2e48649004a211a001c6fd0de20f7c9e983d703d205dc0d9856b00fe296c2fc85a323ca52d42738583294a1454288863d0c9211ec23c8af727be31844b0938904ce0c1475f81f7020e000c0184b719a12336c2d78ca8936b06440c688d70a2226d2182c30521652d3e7fb8f7503463b52083c059144e0a440834463ac4e3412083ce8d1d9e3a940838e9c80b301647ff408b8d1a022a02cd0cb217e3f44846805908c512c685990df21b63cbc86c868d096232a2058cff7218e3f1c86f80b121452d2e87890dd1ffa43246a68fce967f163487590dd21d2107c4a2424b96fe092c842824721612cd66848cdb1a0e331c61395c118c52cc632c92f4965b33bc0c18c66963f0e0c1cf4af78e3218f4322847526dd2b1e7f081b91f3929e629a85311f4522864508fe3038a3e3a212cf0b037a3f82070c0e1084928963588f588ea700cc12682930ea527ce35586bf2c160012125c24f049527c600283f515ed270e81e8f5b065e4052483c6ab0d821afc48349af9f16434c19690ea92f34e7ca814887935e09dca0a475381d625e42618306860b435c84387531da906ee12688868117022c0dd8304841b083468f497981d609344284965a1f2423c86d8edd129643ca497c45d12c923ee1d7892e8bdb196463e4337806617b419b48a1837206fc7cf489b8092010c7884387868221d2106cc31070e0e54564417b9ba2168c0bd820d1256244a40fc89b252600c23e9c9f314f228923c6c71b07720c2493a83e1056e318432389af2aed08360bd820d0b46244ca5a85f919ae326ca3094428bf30b7453a420d841a168a20cccd51a1110064bc8ba884f3023c69c420d82f608341fe817d04f251144e185f324c643bc7bd90e90a62295c0948be485bb295c2d78a3c84f348a4106817b25760ff42fc914300f623cc21887d2841b2b1c46b8279257605ec4509445083211d4337857b0f1a1b0c40f820d0802576415c82dd226d207e52d9445103e17cc65e8ccb0b5e322a40fca5b2576498c20b84590fa743bc87589f121d1106652d881f21de38f420c85f31992313465e8ccb0fa62f7436686dd0a5e265a450c8d7031a4aec91484e70dae228447d4ac782f6244e3528cdf15fe16c465646718ce2244a53cc9f3072e0e6458d43fd87fa29e41cc8391166129e65a8838d18c9296e64c8d2f19320e441cb8bc6944f2d4c59483a71661276e1c8887e934f29cc53a89db144229c44d38a1287fb29cc1fe89da80e301c46338a2715890dc61b88b50944f0ecc603437184de31946858d07185219d41b8422798be2e8c1138c22944b27f41ca89da93e72d44539839317e9106e94a932880fb106c20c807d2905270e6268b3f04de1f4c6268cc917ba270c4ebc6cd063256c24e1ccc9189a0e2c5ee494d82be25324ddc91f1d6125360b28f9a91ab2b1c8178f1520763e9c004901e802b0054542417b82f6) (ReplayFast.packedGroup 6 0x14bca7c40a78406198c14e40a39f16511c835406d971a031a020c04100da2f4c5f3859d000501b6020825708b62f6a020c041242e000c020813b00da16741cb86cd045630fa036c0030b3201062d18003039a33a464e813b18ae2c540208ce519ce19f418c84c1181e18243058ce30daa028c65f806d23ee31ea051c7f910be1e94430881b0fda56dc0fe85e3040e19ac63d404199ce3274020806d245231ea036c6770982303c30487f910c2206c3f684e3049e196418c87111316263c2339569225246b41fa8449014e028c5a383cf050a338c3d492ff07ee0484092827310a901063fc885f0f4a1ff4430881b0f2e1fb433b84c1181e138c18c8cbf02521e74adb81fd040e31ec0368b4707d6080c0208b9c80db07f412786591316263caa795d9173a338c14d82ff0c22173c8b9855700d907362d18003039a165c65d42578b2e000a0e6c0030b2e32e409d8c4b06321b340018711162a196412b886110be216443187ed0ffa32cc39b8773191e48a463a88ff0952119459e81cd196a1b8429785ba88cb09bc05489d7090e05f42328d30839b084c3748837189612c40be818d039a0c2413b9383064d12c69148c75189634c431e84650ffe30542418487104e0fd40508b97138a45b430b8baa89530e841de878f172d11c62e7861288df12f4641445b8b32000a22ac39112d510de5508b4085570aac1cb839116c9107e51b821485c310641708bca88330e4c1c48397166d0fae91083c711960fac671436d86da1dfc1cb8b22881b0b4481844038daa187c20644018a6214e47e643fda15e1aa43c1437387b20dcc82a40418082338a1f5c1fd29c50f9e34382ac850b07f432c8677097e0a143c58c0f19ca173caec8ce286e3064c42d88be86df1a1ca77436d98020e4c5b0436787320e5c59185a9162d0d1e1cc839716310cd634382f4863f4f14a0e881e85f31e5caa242e38c424432170c389071a2c820b5c16b27110b0615d839e850b12fc3c5868f07ea1824305955719c509a687385351f91081e33b8659097e466c3c591990d1e338c1fa8207168d089e1d386df044d08ae3178c0c844f0c741c881e59356189431441cd97b654445cb4189872e0e445e14143830623a41b64003800617e209dc12d0b45000e2d18003025b0eec083c19327a6233a02cc6b3120d000e0018059077a342c684865918ce0e845d491d717ed016600183a100b2318c6298c650cea1b748c6886b0e661fe45e3405994b6000c1d080591a0e337436e918f10d61ef41de8ba7104e30a202cc39100060ef402c400394b60624001810718ce2fdc6848d050ce616fc32c8c2b19be1b943668c05132e218426f84db0fda33bc6659229190224046568fa109f2303c5a983f50c120f3c2314107820e04ea02cc93900b2318c1428ba480b31a0449c893116624632001c059025a296c0018d091a0e04ee6318c2717e61b34317400394b61a1c0018d0b18ca30a449c8675177a0e9c415863104d21eb417c400394b60d841a780030276337c6338c2b121e2fdc37286cd180a217c3d28807066a1e4c0fe811f1996050c67f86172572498c20141438dae1e943438143098e2d4c26c830904ee4b2429382f101a2498c49794ee8277296c083c1070d9a2f1c5dc89ab10b24e5a096ca5b00060bac0968d091a0e318c6138cfb0d9218ba096c00305d604b409d8cdd1a1631946148cc919fa0e9c316413b80060bac09d810719be319c6658c2b19fe136c372831d0fb104ee36586c9198504b600182eb00b21ba436b870f0c120734096813b19bd07366858c65185233f433a89ab2a5a195c8ee883f16a2553c63f95508277000c37486d70e1e182417585c50e2204b463384fb185633fc18e83f50dca16f4364907f10be212c26c84df0a4e148467793eb0b0a1c6441b91690dd21714a5688f311fe0d1a096c659020e1b2462f8c23135618a2083c6751272196449f91ec81731b343648bf080b304b44988a5b063e01640f2822b1a16319405c8ba680b3016452d831f06c224c437485c50dae04ec1ee83d1020e077a09dca5b126205f409d81cc80b3296c02c8b350456342c6328ba718521a044b341ef80a615f202cc00305d6089c0be86e90dae1c3c30482c10832100402c8b2d023a07bc42642c18dd2171469888370c8a1ffca43913a844f24c40e6822718ce342467f8c2b0cb21b2418e95b104e22ea2113c9390d02089c32f82e0825b336c66e8cdf18a6276c5cd40b98cf21b7498a812d0d322fd432c80b883df07bc8ef40598832100442682c1165a060c02c42c184e219e414382c11346342c67f8cef0cb21b24424957b232e56c4237847105c50b0636e82c0863f34246318ba51a8e2fca175c6e90daa4e92171c247063d0b8636491ec858304b416042a38e363102115c93104550a16171931484cf104445a40b19fc625d4759406f8d7e1acc037400381620f2c001422f81ee024a001c707000508ae9cb8859221e08ac66f8c671856189c665422ba31e44c436e8c1a8277196409d87230d321a7c42c910f231e2ea48f48c6683cb07340f286590d321a7ca87890e83cb073459a8659027507363508d0a82771c8c42c910f19660dac6338c632262301a001c003099a34b491485a2800702c41e280030776296c44f8b7081631c1c0584117987a0782083ce2d271102c608380b108be))) (q (q (ReplayFast.packedGroup 6 0x1a9c290406da7e20f140ed403f800200b404b83d901f2578c0168097000201041ec8cd701f245341e886eb0a8e003c9c74001805a06840208097000200b462c86eb01f2578c4a9848d268a05e401f83bb0c1d00fe0f1840b10724ce40478a37120a0fcc967919100620754834842f08761a22000c02d0342010401d802d007e0f141e883d5012e14b40d99031207a4154170824d0436042c7d481d50002563c0d8839f050e01b2085c341028900060c783750e360d8c01d906f07aa086c81883d1207a093417083c520aa1bac29681b3267205e446f81e31e2e103410587570a8a13bc0f6810b2042184c5fd9065088212dc2e8800108d1082e021906f0dd606cc35686fb0a8e41cc888844f17a21cfc3aa87e31d750686376914282f303cc0ea81a080db41540d98d591e2e0204168806c82832da45b38b6e8217093419f938b076e1e443e440c3841605e201fd34501f20e74a45814d09e21bac01d914d0a9900b604b802d018600fc64d8cd727e20f2c2be81da807f030c0168097008200fc9ed8d490ad2159c29c403f805a0f6c0618097008200fc62c93f1288a450c08684e50dd61b5c411870f0a4212c458694032b1e2bac900403f805a0f2c1ed80c3012e010407b870d011e4ca415082a9061e042c01f9445021a09e436b8a37063d00fe375810b0a8e2774447803f0e1d042e36184f1095100fe0d986af0df60dec5ab948b029a00fa061c3d5005b025c020810b005a31649f88c9b0147251ca22402d808200ec016804108c64fc44a3402d8082118c9f8811f02162ccc04b9445026e04e4527903d206200b403d807302b220f421982eb1c0212b41268103004a025c020852d03660f140ed80d901460b0c061894509b60e7c14383010f3e1ed43b6835b02820e9c7ea4463808200ec0858097008214b41e888f120d641bc17083d90366116c401849d1eb61da40ea88331f51042e02080970216118c66b8149a7e2251c37581488217010401d83c507a2118c04b8041036613ec9f881db1bfa3efc13b8947026e04e4016810300f620f421982eb2702042c82a9073207a12547d444fba0d640c481e80eb20aa07847df82870562449412682e111e224c416189c312b5118e04b85f708c61c1c38583e1077613ea231c0410dd6183c04b80410bee1bac04783bb146e24141f0835f06c21c248398611259e1b0c2a38051068a230c01883cf27da10a4292863f163a140c4788463171e16a45cf46118bee025c1dd83e10e1241245158b5c8bef025c020803b0dd6183c02083d10076023c1ce8fbf04ca010438d818b2a121bac03994ad0a5a23c424e455f85de140c5c78b9f0b522ea224ec2e111ca40f47ad906b206241bc78b824d006a112c24e453d8a7a480a29cc3cb267222aa27dd04914564a6a01fcfa9138640f47ad803f20a9132e44f897b065a2dda20cc6b1144a057c79c440b83c607840a6948a87e70eec99c81e32b663efc1ce92cf146e1adc458436788161844883844921f907ee0f0814d267207ec6ac84ef08320fca1a3c367068d127602182e888ab230c11d441985de07ec6ac88c307da28fa1dbc2cb067e0eda208c4d92089102e2258626880f4b244fc82ee85c3267c265420785c2106422a41a1a29a1522080c5c51285025e02086eb0b12161c27285650ebe251c39686d7091e05340a58207278a157c4f9840b080e124c208849d09f614e41e883d5078a163c085809703aa1d5c1cf81010341025e02086eb03c202c485b8097073e1f442fb40978e36025c1a245f7873e24c40cf85050d8914e6020856513e6251c0a5814d0dae1d7c27286eb0f76075c0ea84c712ae17944a1830d033e24c227dc5870b12010437584e5091e157c2088493080e0fd42b286d7278a1cb420e8947029605343af81e907ba0f7c1e683d70392073c2c78a430c12042ca5b850905de0adc27d8539169e209452d84190b262faa29cc93111b614e41cc82e089f72c5429c84fa899718a481d4259a82e40ba006c8e50dd614b44cf84cb001a150c4c980cd049618940218f12801b1bac29685470c421ab49c78561251209642fb8623101244f4608800d1e25132e47286eb0a5a112c22d88090fee132c3168543019a042c225824b05d2010c318cf070d1a3c62316c8e516d6112c44d82e88c5305847ac4627888a1134881462585d2540422391008c43110422390fa8c3f14249ae46138ab627e48c44611888e113c880460f811e068400f958f116205340d046018ad2159c03f45098c36142229cc5390b723fec76c81a31ef112c60c584b08bf32c447cd45f592ca220c46d45ef81e645322f6c8f91ea1149629292ce8bcb34641f045df9d62247c81345bf995e1304688457d9f7e0c246fe455fa8fa161a195ca551ec60cac7b7455785a23c8229ccff91eee068c76b452f949e04e497c941b29951496abb92708a23097c10844df8bea1a2226dc76b120113667f381a51ead131e2b284e50dd6151c258c18f0689103662c83731e2e0f5420642d59e16410416a901a8953023c1bd81a0891f4fc49a4854a88cb112c3a04149827204dc97c814888b7112c2b043ef8df6115c5e243eb8b72411217fd3e32b1d0a760c48bd8817b038c05e429b8a920fbc2a58457271d0a162c38fcf214a157c8644257a7ca3c92115c1a31ef5081e292848f0a4d07360b794ac818f) (ReplayFast.packedGroup 6 0x42a00cc029003200040c9818d00120104276852d03660f2c1ed86eb0dea123c0978957005a1bf42b385690e0e525c455830d188a081c81a8251007e07544ab94af27ee108c16a88ed16c500fe81a8b4902163e72016c02907960064020800109da1bac24786f507b6064c4ee8547005a115c30a88ab061a081c045402d8082000427686eb0a8e123c01483db003200240c98579188a1c3c36b86d522221634016866f06224534253402d840e4504823904308463d4c3a1900c805300640008193031a002402084ed0e321bac37a848f025e00a42b386fd0e161c1c2b2949707c231140eb81d927ee2a345a485510d762d6c5da94af056e2fec2ac8207208640d422484330e7a45cc2f587d508e241d2014c041000231a437a812f0dd6064c0c684ed0e32152c0ea81d712ae0f849eb94af27ee0adc17782071376236a00cc00103260634004804109da0f141cf83d526720f44375803b025e123c2a585470032163441b947d0dae163c28285d701950066020800109da1bac01d854b03aa151c1e29339025e0f440c9839f050e0f540c8818d00121c6423e92290cde141401f8545019a264c888801922da343c22a40198012010400084ed0dd6123c29682450d760064814902f205640cc7a79017204a113c27e833f107500665498bd105c20064016873b282e00a43a485732a1a3c3200cc2f71eba417c838801909fa2dca016c44f0892416a004c0010082002407a802d233a192457b402d8012000402084ed0e3206340c9951b03920a2c25083df07ae1bac37a854b0aa204bc37e8d510a7900360c48a9f05390026020800109da1bac37a800929723efc9d981d903aa152c2b385690e1600ec61640098002010437a812f0dd6003437e803b292e0dc4004919d2766077431e8af70176053401640098082000437a800d00760dc40c6812f0dd61bf4a4b85670ad21c2c04b93f703ae15940d9858d079612846a882071e163e74813901b001240d204bc1911a6a0f82006c00100821bd409786eb09da1c642a58547029a00348ce93b303c218f4328864508f211ec57b80bb078a4e6c018807706e252bc0f8884313264d72006c041000213b4375854b029a151c37a812f091e1c642bc819303ae0034914883728fa08bc36b80bb12464fdc19394af03f2106c177866d135a137c2f1402d81ee3542006c041000213b4375854b03ae15e40c8814b0a8e1bd409787190b1a00341ea93e711560abc21d842d0d110036250849f0082000427686eb0a96075c38081930af206440be814d0a8e1bd4097848f0e320034384899307c24fdc1cf802d05de137a006c041000213b4375854b029a1bd40978719012e00344f483e0801b11f404b828707860d9c47280410dd6000427685470a961bd409780a10e3206cc1c283d1005a0ac415282e10e1e53ac45d81fb04961b1c2ff809d0586003407c9039169a40b207cc1ad01f21df443287210b7e16e480985cf20b50036170828711ca003412c804312223c7c777832f1e55027602086eb000213b404e854681f341b42dc9070812f010400084ed0dd6152c0a686f5025e1c641cf820707c24f5c9fb82ef0117410482390450b7224c2033c39f2a0a3162016c2a5056a194a014ca93192d000600083dd03d200a40b78133003e0104a2384e527e2025c37591610aca14842a6870f0a1221c2014c097008200041e683df07ba07a40bc81b300524f4c03387071a6e180411e802d039e2d2c0a091bd28fe290a016c02d028242f486e8f3321e243ac0458ffc805b46f469f90e3005a3502033c001079a00a49e9809700821d6c1ef83dd03d2079c0bc86eb0a5a03040e7806701f2151c0938145001e142408082070876547428182aa81f30304375852d229a150c07c81b10e1e14241f741b18df644440a08101a19242f4126810082834a6c4f381a51aa63e2a080c5f31ef642f479990ef21d600d40b180eb008616e42324067a7a646f41be8a431a7e41a421490e31a821354016cecd05a21cd429f4029812e01043ad8001079a0f7c1ee81e903ce05e4375852d0366072c0e4802d2b1e03042b386fd0e0e34dc4908067047a03e408085510d7e13c427783f1291600a487183fd1a5606c431b93f929de08ec14285031a4e30240a041b1ab1e176c1e18207042e07b2080c1b10a76040421940f99c82067c52d40c18dd6152407c829b00a21424387402d800207240e5809700821d6c1e683df07ba1bac29681b3146e062c0c781a10ace1bf469b80c12b9e154416f8031115a230c01683ed0c6e4fe437c835923160a142818477028225541cb8bae8183063c51b80010392072c04b80410eb60f341ef83dd0a5a06cc36184ef259e0dec027828b26c6157c142847712a22d72016c00100821bac0e48a37031e068469b86fd0ace062c38d80970eb60f341ef83dd03d2079c0d980510a760304461802d05be08f49ef921f1922438c2ed896103da0d1c90a836c83db3dec8648b2b1f9d06862a48051116105e61eb8000828b0b8c47740f98d4e1ab42a540c39db608ac7fe406da1923dc40d28ff4807f09dc20382ba805b0144a68845107d22374438841711a218640614001812e01040168001007e01b464d89b701f24fc48a686ed026613c43ae406da7e201b41e288e303b501b69f8806d01e6453437684d5026604e422c84f10a9a)) (q (ReplayFast.packedGroup 6 0x18e411f84a701ca1634a2784f7047a28c40a280808027374411d81310c961b0431c8011026a0e0400980d3053a0af46df823b0262034c25d8609000e170c2e293f113a2098c08e83e1074225dc10940138c961b0409a8381047604c43048007000a0fd432485c30c72172402b878108ae08346df8013094e34a402492e5079637046e48d992c1e12041b28bc080930124694800507ea192431c84a700ba033c14382bf03fa37346e48d991b8e03a42409473010a0f8c428874b00be181c3e6957b0aaa11bca63404980920b6c0114013847604c435586b300ae1e0422b80110d72170c2e490ad0a5e4fc427b80132876473c6e681d91b8e35ec29b82a0841b08ec1068056847b29b4abd8a72841b04c417d8609000e170c2e28a6d14de29c432b86730d2254f4539405780ba192c09a823b019e04c400385c30c7217241238dbf00ae0af469492e51b9236f4b078db72c2a36ec464875280af04d46df823b0c961b041c080110262001c2e185c900ae4b947df93f1041a0e84109960f0479015e11d813500ad091e09a823b000e170c2e28a6d14de0f8453983a125fa084a09ac23b0262088c1ea8134828b092470f4081800e225c44c81450102225209ac05d042a004411d8131286604d42e285c727e237346bd8045048e13dc12b852d0a6e539c6e342478d561acc35c852e847b170c2e289ff14024bf45024011847604c4003943313e60044a12423b847605c48a1823c847f5014a278898811b0afc00285c3011908f66cc9441000e00141fa864b0d82170c384961b07a20e046df8a2306ca0f246e0423b8e1237546e68d5b000e1f5a11ac0050b860c8452542159b9203ac6dd420d9a3a076c10641d99b6e08fc6dc414580ba001c00280390e76158c3a48e67299a34ea09ac2792c1a091c6ed40cf850a3732024c0490086353a02ec005088a111c7334011800a0fd4a1640078022017469b8641002201741ef8707019e00141fa864b0d82170c2e4800125321ec41e6821501de03d407d837b05ea2d641038145000e17d2067c3d700bb004402e800100221acc35f85c50b8e033c01d856703b208f441c8234819f1a94109405da6923742008c0110d661aac067829b0023017400882cf026a04c4111823a8543001401c8447050a4b7211dc6b30d7e513cad585470006059c43d8c93087a350a09ac05d22a20042046cdb71b7e34a44a58dd48023004435986bf0d821aaca528dd1047616244f883d10541004602e86b30d7e1ae40089405107201a402895cf026a21ec02c898726ae513a008c05d002204c4046829d1ba1023635986bf289e02341558002811b1acc35f808d02ce0aaead58546811b513c35986bf0b8a171c2a594e710f61ca421a8aec80231b0435586bf0d6652946e882c50e120f4402e9441000a0fd435986bf0b86513c15580030a9600440468dc92c36350c25a8ca68557192c36083810d561afc35994a512de366212bc0050072095c96e42a1844604c214ec4990915017602e829d02620a6e000829a853b0f7402e429b8b86171440e92990c4501766e8829d03b21acc355829b054227cc2c3805d25010a962cc859d12c50176325863901a60174a0f825f04b20b02150c29d13e600141fa86490c72565214ec29b13e61acc35f85c50b8e0cf441c854b087227cc00283f519110a6e4f986b30d7e1b0435594a50b0e3742142c1651b7909e6b068dfa84b319242e485c7032e145a12bc15f1af508f66df8d99034a356a11dcdbf1a52069c6cc422f8226227209ac01f00ca04d2116ceeb035239d2115c38d07322b22105c51d092616320fdc393155d07e635b850a836306c41a08b10836306c47cf41f18272147c91d41ed834e3af20f4d35b204d079e32382b718c2461c10a41dd9fbe3c240da8f9a83b334a46df81a91ab5075e1cb8399150d073e814868d20ad07368208bad1f39072e81b81b18686407206dc0dd2b02036a0d6cf2f1f8e06d47fb418f836a3a020c5c94d13da40ea0c4c07500f250e20bcc10d113905be56c9046829b456c219414b8b0e27cc9bb414580020ea44e583048283290c0c78030807f00fc12b412fa8fa2c3439640f78dd603da093c18b098e51f2085c4c10019040659c8b8481f301cc04940f7928e2e4c2a540c19d32069c7c740bb80e6213a051cbef1a4e3f1204ed0c91fea069c7694097878a326a045c5ed2069019e272854c8083129c2c4403f8596155a016d0a321660b34797402187d6411a00cc5b9087d00261e28b1e80030104000800910d245ac00c83df07aa00849f880a2804319246a48c5906222bda00cc001008200248b580190392079c0f483dd10d2191495d84ed0dd61bd4060855111ae1c1c2b38601243e08b4301401980020104004916b031a21a432486450ca218f4aeb84cd19a61c64375801927b600ec37e8067057252bca4b40198dd621a4322865119a645ac276854b11e207540eb82f512624152004c009003200841e583df07aa077c9f887ba804300040208019194a00040208019233a00841ee864927661c6498886eb039a1b5c396947d161a1c3a010c001025a00040208019233a192431e800909da4c443758837128e123c0a687bb0a0a0e7a00cc01907be00641ee81e903ce07240008193031a010427687190dd61bd42a58551025e1bf42b387070a7a4fdc010402982ba) (ReplayFast.packedGroup 6 0xa665568afd0d9a272414c8ac507220c3457d429985320e7417c8a9d07720c2421d93e30e52017494c81e685f32bec57e8aff157227248da886b0e661fe4556429995fe2bf44e48a8b07322bec18f8a9d155a1fe414c886105f22b4214ccafb05fa09ac4e483990d9a1fe4910829910c22be40fe881b0daa19ac94b88ca863f2bec57e89c915160e6445c83b9155a1fe4431877b063e2b6c2d48af324522364170817d24c90c7e4e48afb15fa2ab43fc88610fda2a2c568919915b50c3655c80710fb62bfa182c00313910c0e00089ea85ef000454142f5a9820e1a178c2b70c8e318444341c98226072494641d183a202fa176c665139a1c7a173ca8514be16bc5224207807631aa0e7c207039d092e12591e08533199c91b87990531084e10982e3a49e53aa16dc0cd0daa179c9f98cf329d50b5616d82d485c30b8416ac2d515c90b8616d8cca85bf1bac14e42db8b6a322a16ac0011495037663d8a2d18f216840008ace813349f404c80dc859f1bac36b84e504590b3627286eb0aca1d6c9f8854c84530574114835684fb09f447041cf839e20b20b2d4291452059462e42cb858a27bc4c48a28858b24d450483ab13c9017e496892900be2b2a11ac1850d960c641c5871f007a216431992c48133026411a4269880209a2157d1c105da0aba160c4670fda4e8a0ecc1d912ad07c62d685a915bd001600281f082d700140b542bf800a48ea151c00505450ae60028992856b00149eb42b1800a26c20a8c00502a10abe00282e68123001404842ab800a1832150c0050e9d0a7e002829e816f001405b429d800a525a14dc0052b0d0a16002958884f300143ba4263800a4aca104c0050411096600284e084af00149994253800a1512125c005270d091e00292c6847f001424d423d800a20da11dc00522d108d60028652845b001436242238cb2554210ac27b25e5084e34d812e841f24d4a90420d93c6447450341ff8c1231aa0fdc5ab191d078e3f984c883af075c0fd8a8e83af00040eb41d9838a3e72067c0cf12ad06261cc8188839f0e3c4e9838b139d05069f1814083130e44544408d811a2c2a0b2c1811309052e002871b24750516a308139026e5114039802501ae10d207ed04501fa311209ac3cb078a31a4622868d13be4112098c24f282d04764ab905107aa073a07ec68d18d103ee8c2883081cb23341e288d881a74654a3c40cf838e08b478540b392522aca056c0ad037e071c77e40ad841e3f8a049c9b91451023656f85af15dd02061c589d680df0464692405f836623ea02ec39d0f1901660b2862880af1b5c202404f85861e6a024c6d111cd01061dd8d44804f0cb44ae40238d9e23da009c02706a9004636788f4801f0f341bd4005800a003c003c06300d21352002c011000a0fd4251800f000e22644458889097a39b2008c013001e0144027801f009a00442e185c526fe1c2c38383d7241a358c48a8919120607fc1818e4e8027003c00883dd283e04c2007c011001e34dc009400f8022004c07e83dd001e04c2009c01107be010402480130c720044003864b0d821c1c011856b10f20f341bd8057057a38fca2489d080af00141fa84a30312087a024c01107be010435f80490a2a4c64029404980260104383870b000e00141fa804900b251f402b4059802205dc31c8649000a0fd494e81eb0d5601bc2c340498022001c2e185c90b1a162402e8d63042e03ec0498c94808301047368e71000a0fd425186b900b2001c2dc8234808300441ef8011008204c4009800507ea1904324864b0d7218e41e695ef280607ac02484a700be052ca19864b0c720ae49f8840880bf57bc008940303d61aac037404980221aac09895ef280607ac037858880830f740084023800a0fd4251804880270f5c008cdd100224d24009802328c601046b182fb000e084c2e185c513fe28045029427140619ecaf640239ba2017c01184990082192c31c82bd00221c1c2e485c3042e0232011c05f00820044003800507ea170c2e285c90b8e1aac10a89f1019e13dc28a947d2b26004c3838b87015a358c10b920d175602cc0118080819f010400385c30b8a004c0678a8114fa29dc1f089cd0cbe0e8438e8212819f00443839474815b001ca138dd480bf017c6e84049800e012202fc0110082017c22f85c30b9202b410b9357192902b602f801100821c1c22f94130119017e008836900221c1c020870b000e517402ec9f5140627f4a1384c31cdd01060208dd08093512400285c314a229dc1fd8a32808301049a4801080830f540088707008200ec003804905a6017426685851239012600880410076117c003864b0d8218e49ab82bb00120e7c266804900af16141694049996209642c3404187aa015c02086410092004401d864b078a017403a825305e230bc41a80071352370202ec00507ea1acc35f86b90b861aac5c4404180ae004c2e180490496085431c85c50b8e004401d9593000a0fd4003864b04260f1402e84f700820e7c15d88392876017c05680818206307202fc1e30d49010600283f50c921b0431c92cf00be012c7df82590081017e3208007231227ac6ab9407284d01762c38cb1116e1a9202bc0110076001c32486bf0b060b4a024c7070021004e38580119ba208ec09882230476004400982cf021a04c430480cf000e00141fa86490b86)))) (q (q (q (ReplayFast.packedGroup 6 0x442b880610cbe0154042817d010e02a450c8317138e28643379317055a1f6434386e314fd02a62b8800103021082043ca470002060457040858cde0214523800115c21654656408589ba1c54236945b007a20441c2839714324abc1978a7e80ab018432f840d03f602140be808700aa2cf2043c17d0cbe080c1ca911d007a217c23687a5182a0c5cadb8a46810b10340fd8061006e172c4ac80850ae2146c30482030cbe1c7c42f87a505020ee48de83830d5e0c5440b95b7069e081c1694037967a16ac01b4085870a46f202ad45b102a218c02a406199762a1400085ab1615015692c820c806f2a4400089e2804707ec01180490002060c5588319071200dc42c907f16150126aae8a74804707ec0118a071506195c11a8a84804707ec0118bff1a36197c11a402383f60d8c58a80230b5632ea01bc80f1966523409040238cae06142e589590e3e00f442c8633196625fcad34011802207ea00ac4532825004602a83fb09ba00442068571002a28a400089b302ca52543fd401580aa0fec26e840d0da200544098811102a47e43fe88632582018428383312b762a1200ac01500aa1374206939102fa008c3ca83fb0cc212ac8d18b0a804715c40d98181138d0046024840d0022173c01187fb006e31dc51a806189ba26ca01bc02310b21fec3f480490022173c20682010b9a00dc18c8015050e1b442e5846b0152334426e92e113661fd40b18501090603a4198844f114e1cec3a494650156021c3e54023804602142064023881a01241b18319002200dc2e682010b9e008c407948909ba11ac36885bd0e2a229c96c8a850e4e218442f87ed0ffa120c97081630a0211342dc80e9018e0ba2011ccb3101e31dc51a92830c660482008c0110c660184407802318ee28d4090c4dd0ae9008e03080110c6618ac2068319002a0a1c3688085101e16f438a84dd07f6008c3f292c10fce52243a283fd105214cc3f788010906058c074820508b50216659880f14a600041c48c1902850186008827304ea18ac206831900921b4441087790f4601842ea869525820fe41fb8a531302060c1c483390666049409082510e5656843984011802213740fd4011881a0c6436885bd0e2a02140088744810b103441080612582021452940a987160bb2042cb6d0f864a0a030c7a3063231dc51a83892b6d00462068cb3250628d42068cb32506203c02485bd0e2a11ac330873914a60fec01192c10fce52040088829089e14cc3f7848301d21a2c25981e2802b172c00a840d00020db40308c7716762b4c64381290cc6060492c88630ef606aa030c66100c213741fd913523462d82030cb4115d23344054818110e501260248055946a000456985ab18e901260c3840d0da216f438a846b03f6137424483fb0fd6217413088211052203c40093910fea26cc04281230092169c29885330b821d1418c831b114e55fa024c40d030e07ec38a84dd0fd60984368846b00aa03a4261844b10ba20844079391105220043fa816307f626cc0918085097e12242de85611016200c402880d0fbe1f3c3a485b7015606fc0dc804900c21d1418b831b043a109c2e089410e55087642e88210cae0872030c85d0ac2202c41086570d3e1e9c03086e7043b19cc2078289294101861a888a705d101263ef87ab0cae0a340248329065a103c373842706921704023872b043a01820fdca53000207ec5744187999e321426e840d0da216f438a846b07f619843f5885d04c201544108829089616e4407880127221fd40b189b3010a048c4d1826d10121ddc2b085a70a6657d40c3426d81d200cc3fb874d099202ac25984af0e721704136872e82c713741fd87f502c61402206cbf70b222f6a205c00114cd1026204886719d510262c985ad05310d660cb8358880f071c78b44059fc606947aa4401841222721fec6cf241e1402102c20510090fce2dc8f5687e340ec2dc903887df112c227910482a300ec0b6815086ab0ee4184843b0e520bc200dc581032e006c003423b8476541a003c00706a90cbe003832e84fb001c13e4141800e0502072c00701c90fae003861e87cf001c30043e3800e17921b8c00706e1099e00382668787001c49543bf800e0efa0bdc00702f50ac600382b0855b001c156421f800e087a064c00701910ede00388d88757001c46b43a9800e234a1c7c00711990e3600388c686f7001c4624359800e145a152c0072925072e00386148257001c459407f800e13ba034c0071155019600388a480c7001c4514051800e211a018c00700610136003807e8097001c3a3401f803e2fa40e5401f8bf23e7a00ec589047a1632003c007003a0dec003801d054a26442cb8972800f0d64000875f0dea001c2c38696803b0144026801d0a92007a00ec38d003a48a403280690dea15ba00fc1b3025500760d9806500c6007c00e804b009a066c0f58434871b06cc3b3806900c61344026804b164a0e3447e412b825625cc2d88990854b0a941bd438d8b4216d44b4437b80060a621b4c6572ac106d678281b51fb50d6645488990b26166444986f511210d5e33b9554819b13b438c86eb01990d5608c8d2303310d362da85ab19f10d1eab38720867f19fc371822106990cf699d82b8865f0ee41f39240864306fc0dc8fc6863f110c02f430d81de131217cc2a308fd092e1258541253d) (ReplayFast.packedGroup 6 0x52ba040c08701020806542818d8b3a2912040c087031a05f40eb812d0d9a0804514890f26da286454183470e4219644f588610102498440d826f13c6291c01e9563131a1824aa78a7f0c1629ec06694af0015080604381d7025a080448489c0840300040438001137907ee086817910f907e605681e1095507964df8a1083c70e9c18e86df03c9075e4fb8a070b3a021a00dcd01003608f20ddc47504ce15b47f841b78b32021a044c071011106c62f08f98835b0db45a241a3880a41020cfc37318b1063e00081d6830f018c1ac418583660c7a0c1c4732731060622083ee82eb0754915417381ce06ea0b2c0090e69058e14f888682bf0e246b441438ad615b40264141957a2a941c58ab2827f24cc09f83972b3904fe5bd8397126504ce565838b161504060e4810080bf0e8c02f4125824a0ecc1d28bcc824b2a9c1d38ab081f704549fb40a3814603ea091d1d1224a214c003410186fa0c9494640eb86560b1a061c22b151d025e1908ff7038a3e42023c1c5038e3bda004c0010e520004061830d1fd6002404b83cd0013030c9f880eb008e0f5c0db8fa902124154004906f02be04041e8903d02430d0417a410182020f4481e4009808e03ac1eb83d1207a040402380eb07ae030c7d4905507aa086c81881f902e604240db903d070e1dc43d080010266048416182e506020a1c0044121804a56a49de41018492093480a82a7206103ae06180eb193503ee85480a31faa0d0c867404781864fc407d9021036e3ea4084804702b205c481e81b1048621d43b887b906b640f2023c0c327e203ec7d481092042011c0db8c9b000204e4099810101be03cc078906b206209041e8903d02ba06c409f88af0ede1da408887c120de146482e4101804a000406b40fb818603ae000830c81d30d0411440d39d42069c7e740c387b2034c1eb80c31a2e069c74a40d39e963aa408f80a10352030c1eb83d8818f2aa40948ad4818b09648f040b19f8e070c79740ab9f3e3acc0e187291e19022614c80c501120a640588729015502c60588f4701a6031c043408981a602c414c808925de05a4946829b09e21b5c029900281a73f8c058c08701f6034c05880c50531034e07d8299010e03a434d816903d603bc06940e9903a0a64043810101de13140f581750f6205642fd861d024201140748e8f1da23b7c01a81a508962d3c1e98ec9049a03ac091876481d3011401981a7034603a45a78f831ede0f4c2258f6b22920934091c13d05d1048679e81a31d3d040614c80870202069c1eb81ac8203063c74f40fb85321ca407d9299103a0a940b480aa81f70a6439480ac81a706f477681a31d01022638d87190111031e75381a92555031634d88a1098a03bc055c0ab037a06e477c40ab9e02070c7c940a981520ecc1d78ba881532dd41da8c2a811325b46d1408794e627f4366808714b6288453a862f1425021e53a82dd14e202245318087007a28c2044d52f14e9021e23a854f147a12ac2da8a74807b02a404380c701f600f451d8a53150a1c4423386770cb611f492b919b018a218453d86090fda206c36a84f9090e1a4c1fa93f313c60bf414489eb293a0ef453f86e904fe16341d5403d815200f409080c7007a11f42c581010152119c33b80870cb616a48cd80c524ae182443087ed103613e4243869307ea02ac14487bf099a39aa01ec123020203ec06380a90cee021c32d80d3018a495c2d7886110361a4c1278089010a0eec01e408988ce1fb4243871308fa13342c68e6b19a618d4044859d14420a2413893b081a7034c0544123820202a4435873324ae034a090c5a914d1040606380a90b3a0b5207dc0a9095616d405484ab0b3e29d2063c0a9018e159407d859d0b5e295a07dca750b2e2982063c0fb0dae02a4043810114ea165c53089470cb611f450393f11062031c1608860820302a42d780a90202167452b410181f61c4405484670cee021c32d86eb09ca28ec38c859d0b6a1cb420e81010fda1fc440d878b090e12e4111869307ea182416482db25fe29b2080c861106227f207dc0a9150a034e2ce8a72818f14a429140c58cb6034c92b40ab94ca0f3c4ec4067a4be21c403340a9948a291c51e80a90b3228e2054c47d015216242c684cd147a067c2b282cf128e04541098a0d148e04b450e890913ed02a651e8a470b3228ec2d08a3922d612ac0c98a1d13ee2424506408788fa253a01ec1b306f600f4182401194f60044535408594c227ec50f8a5f1212283a030c905028101264fd8a5f01f600f650780372b7e0b4c0968a1e806f168425540239562080c54840118b9600442b88023007a00dc0248c7117662a14af0827b073a00049798a37161648d4a338cbb018a161c77840498ae207ec01b840d0046018413d839d25e6161c9c2804880c328a40008acb00ab16546334037806e00f403080552bfe346a02ac023007a0184042840d006e080c2e58571010e161c02a8001078a0f5c14182172029021e01b840d072a008c01e8061010a080c2b880870b0e422a043c5cb0ae228dc10b4085820231ba030c40d006e080c01e81fb00c20e5488e886110be1e5c3d2921b04d62df418b95b713d501564f58a83150a2d14106879905e500f6206802303f601546378c710cae021496c803d08da312a042c571145200040b24055881a07ec26e85cb12b2)) (q (ReplayFast.packedGroup 6 0x2b0a015c71906c21bfc14d870b0de64c3c00284e707ba05ec2bb83c90476228414c828d28aa0452002c3dd0e161bcc38c83610dfe0a6c987817b07b60f2415a802b00ee00b4002804b01ca4f8c1bc818700c625f402b858d080655dca5993dd0115012e147890b01be001c06a8683034607e2016c07706be012c485802d01ae10ea025c0772a62214c0bb821d046d00b60e780de80571c6415a83dd0e161bcc1b086ff05364c3c1af83db07921c24025802d0112023401580f30117244c01086a5035900ae38c82ef07c607dc0458b4300560c9a046cb1d05de08dc0fb808b06de0a3c2184089887603b4065402d8e320ad41ee870b0de60d8437f829b261e05ec1af83db07921c2401681f524d255dc2ad94e50cda498c111808d01520f8c00281f30d1226b423c8579024602240c081f88153124c266408da8ce191c04c402d8e320ad41ee870b0de60d8437f829b261e05ec1af83db0792001404680df27c608cc05480210bf600b454d40a9810e0a6405493d928ce255a06fc28f1216001c0f780891a622d0c010408d87ba1c2c379871906c21bfc14d930f02f61c241e483db056a012c00280df06be04a49148527011a0a3c0e7800b082902361ee870b0de61c641b086ff05364c3c0bd800506be0f6c1e4870901ca4f8ca988853068a08cc0f38b5f26261c043948287044a12ac04683970d4a2ac2112c4192756514c112823f22ca00d48ab830682531634029820902920c9c0f38701016a06b43e98115135204a40c741e783ce06b43e985a1031e12aa14accd708023162147c71909e62ed2146c7bb09550a2605681b30e52228434d87bb051203c48e18979004a024c0a791e100f602249fe8114851306cc4508d6507c20a84927427f8e522e84323410b8216118213acf41034a3e52035c06b152d09ce9e5864f27dd09c65588395152109b6004920a84d72ca4597859d164d099e888870e84c309841338ec9051e3b02133c295052641ea130d08721660a4476a425f94c2012452e421b8436335a12cd3431e1909464938912849f18dc99b41bb8b0a06ea101c319075a0daa0f8c2030fba1e942a94051869a328c0f88cba805700ac012820900a109261dc839d087501fe018807f160109060e28fa8807f1a34a29402d807e00b211fd029047b071c78341b9837206f477d4235847e254a118c877086908b601a815b282d08a6154825b0625088e374860484430004928421d8c3601ec03b868706de0fac2158231006106060108411030206942dc8fe8828b511c0a2421b8f76126420842178002020451d42138afe021a106c0011475069e8018ee1034e4372102c39325ad06062dc8f588127174c0494177a67e4e7a0b9c00103ad00a6126802882c755b463a413f9e06070c7ca4129800204a209ed3e303cd04a61d9813e819709dc15e863b05e1022e1199177069501aeaf2908306624322007c05d01ea09ec007806b2a364d7ca5983dd079a4f8c8e8843b0d860c94a7582b10116185c344407d82521ea2035c3cd06fd003e13d800f00d601740bb80f500fa1e543d8407d86460c9407a827b06ee546c9af94b30f0a0ac421d89f900f901ae02e80f504f61ec41dd94f50b0e15942d1405d80d6017413d8d150b110176065806b00ba46fc15b871b146e502c0f383e100f21bf437883a107760afc0cf89c681970adc8df916d18c2191c38d83cd27c64bdc0b181e70fc24a6403ec503060501ae13d8d1518c246fc15b806b041a15ea035c38f06e246fc15b806b06ee4cecabb953280d7017413d8d150de2007202ed1bf056e01ac03e827b1a2a31848df82b70e3604f40658377079a0eec02e91b90226053c1678079040a107a065c2b727c6032c8e8413d856e09ec9ba83810197079c12f94ea817328bc2d28a3480d755dc035408b84be1c6c19e407d84f63454266405d87c20ddc1dd805d04f6345403e86ef003a23c414c923d279901f61f083bb00ba0adc8df916d00fa48f49f788d480fb09ec15b91bf22da300c14386471a2a017403e824526ba2ccc0c583e107760e840658173011604f429a80b882e709ec15b91bf22da01741f0864726ba0a1c68a807d0196300c1228b3306ee062c01088f107e20cb400e83f325e6450c27b807b00f2079c01794a9066e29e496e413d85322aec5d284d31336342409e95011349022e14c8245011605cc55d8ba50442134a0b9c1730171032e1b380cb030105ce29885b318562ea46828317067d02e6174898317222e2c635408b9f6a3ecc7dc8fb11f7a3a6c226868d006605ca03ed16d180645b41228b3307c20ddc0c583bb07420d8c109808b019601f427b884120c6062c05c802107e20d743d987b70f8a46a41cd8135123502e614c890d0ac64fba045cbd106ce1cfc8d487c70f6e0d741f8808b17ee2fcc5fa80b917720e6c3ed42138e36511459982cf02f614748a1821700e6494c109421786ce2ccc122818b05320fc41ae87b7042e300c8d44217972222f2109d45327de4f2c32780391e1d08362738204840f1b5c116850d0e1d08160fe838f032a449c38d858d257615ec01886ad0d6a4f8c2978205079a3162102c4ed040a292452f8a5922f20372102c08706e2166c255410fa2a2490c087837c82934f8c0d74115ab92414a040c12d0e320524040919d27664c4431e812f059e251c4af86d9022a) (ReplayFast.packedGroup 6 0x2a8c027863700061a1c4e2865901862c1405084c11a420da4894860929fa2c0a027c0c7157e041c1ce8acb070a2ac43668347154609dc1ea80bf04f251ac0638ad3157e041c1ce8acb070a2ac4366829909560d1c5518277254e218440d87f10fda0f5439480030576130c3368b0306d22c1448b804f0185022e17d808a819355a425e83f52c0216ea059c3e92952099a051c0b304d5027654c8aa31752167c5cb4099864a0c8c461881880270c8c009408b85322c2c04580c280ef444412940698e3601a202fc18500bd015e0e2805680c7220449d4061873a003a014c3cd0269009e388911d277e2162001c027000616a42c98ca8804f342400185911971000e014800306c62672001c029133a000c013806119ce34242cd8b0880c3018c01395c7044e0212001c077004e000c03080632b8e078c0138ce70b2e32e2030c02700c101de01395c7010a0e44030cc552a9231ba014c0610ea233aa013c02719d6009c014875115e900a62058027804e04b40144027804e01dc1708ccf0b422b9a03bc565128e1a6c91486eb0dae04bc03b406b8a26092a031cc351826309a030c40b15e9009e030806b0b32026404e95c7004e0e444ce4027804e018c0408098804f009c031409d813201acae3809d03c6267204ec061182601aa04cc063000201ac62d806080d70bdc031c09900d6018cae384f717fe2a0c96a817f02bd026603085a100d7018cae38b0901da2aea031c99d00c5019e13180cd064a0c8c344827f0752065c04f4061810e018403380872b8e26741c88c27229e5592034c39d06a9019e0d9806280c3000414c404d83660512014d5c7000205cc02d8a1512122a0a012d041038e3c2a008c3db00220f2c1ef830f06120c440a1802927c601844828025259e4bdc27486b729d601340bd85890562137c0c1404d82861b5c09388eb27e2019c34482b10b1100a6008830f0622050c1ed86d7010a31ac18483cb0596021c1ef93ff022900961e5837b004900461ed8010804b0f2c48283df004900461e583df0022161c0408085120a009688c94f503260b5c14081db132a054a008c3cb0022021448283c3004a013404283cb27c6054c12a80a3005100960088085004a075c1e593e306121574035404d802202141e183cb27c60f7c12a802902f605b40514029941e28442d28a18804b0f2ca8f401180d200944ee801104b60272012c3cb07be518409c8073026e511401281db01b241241848098802301a41e583df13ba02740eb804d209241544d78213002200a411482a90f124e7c0e74029895a4d4422e87030bba00a495a401181020f2c63594eb0daa08640088309259e0b12026c9dd0dd603fc0e5804d271e114c2a34069879602041ef85690ace01a404e825b12e2078417f855c813b075c09c806a8133547c0e7406da7b24f2c19693aa805338041758870804f000452e4009903a4a64004816909fe07ac15280ef079a0264a3080df095605940614009879a026400480c922d6271a004c3d701320f7c00480d705320f7401381a7013a00a403680d31f2901b60ae806d01d20484196824d288e3db2036c103021204149b98f4a8053035c76d8fcf1ffa42f4799815d068203842cb8028804f002406b9299103a0f7c32680f5043e01b469f80f1004e43bc7e790bd0a6a00a2013c00904ea08ac0948f031e963fcc07182d1004d04a61b2810915920e5c07440f1a1ba3e140d290028193021404383b7126d026664f812280a70f3404b402d80a606cc2c384f5193e0f140ab88a0804300b434d8729061a4d2404c8ac705320084079921d041634cc24b82af07c205c4a3b80c929aa4f1c821900d2096177c4a4402d8d360e14186812902660504450802d0132063a016c8a1070a03c44bc802d0612215a0a0c3cb02520e140998099022f045c3e940998e5231843238d33048e19bc04c413f892e0aba099c30d070a04cc917915107c104ce4208385012a04340cc837724e904a618683850e52326c5058095021a001c018819902920e1409440d5a6020352094d2751081045e1b685a1031d02ce1d983af1625017e02f80b3022d049626184c118e5018e2048cf700c62c22007c3df001d048e1288916822f061454a41079616031e061859d0531030e14c80c3022e2b5a061cadd15c219d40e880c715be2b7432c8123020e0a6437586d70aca006c03b80c31599031e14c8adf15aa2b74570859915ae1ebc431877b1552074498884ab02fa0e5c06381aa82472b7c3668aa8822f1664570410795822b7c55a8ae101db089c255408d836a3e5a042c08d0109037e06f8f03037e3cd206fc1c7037a400a06bc1b9027d032e25585a1010d030e304808881530bf41ab8a44811b06dcad28086811713042714037810200da044c4cf23f901de002870e80c71654684405783863c32025c59f0b42058a016c189018500ae2c393c50b11006600c8c42800b0f440024013864a00c2002c36107b60f741e487190de61bfc38580050002041c147802b04120e340c88087010205ac08b8085005a073c0bd8285295e004c15b402d804217bc134402b80021c640ef808102d500161b083dd07921c6437986ff0e160a6c987817b000a1b0c273857706fa08ec450828d053200ac016802126ae114c1348ae3156e2bc45558aef15861b4c317402d8282049409983a70b32))) (q (q (ReplayFast.packedGroup 6 0x1a248c39400808f1c6c062403b97c613b4025402da5e6450c07c89a0804f0e840cf93f12799009601e80b901b900860d98933177e0ebc5b740178e1606cc1f0803b024500561ce80068013008c8204007800e0f3400383d7001100363f0935f05e100260048017001a0084004c007001200540058297004a011c058402580120724003401b835202aa00cc00507c1001e00a80170012006c003802d0031008e9e18f9c8033002c01294c502ea1ca408681d8800f006c00a8009002e002c0038179045e1ca49ec83c9279a01b4380802302162c92003c0190796006c00a80090cd206bc0ce888d002e0154028802718b215e402b851100a6026c00382b880af006c1e483cb002a002c15b81cf0846008c2d085df1645015600c801500122234a62811902360ae2011c02317e9014e32382b7135a50c2028c01b002a00240d7800b27e2450c9ec8079039e50340fd401980320142016c02d0015014600183cb00360054004888d002e0144a6287290236043462c80fd01e604fca48858d0d0a51ea028c01b00060054004801700164f649f8822f00520054004801b0016010e9ec86ed2211009e0ce888d0d5a1ad42bb829480370f141ea80510006009c1cf80150012067444680170016014c2bb801b2052010ca628175023202ac07383d11f3e01147aa904d07aa40a41439037049a08b41618d3d05720472021c02707aa014400d9029002a002c0048053073e0a1c44686bb0be20134786904d1d663d54021808307a240dc0b0824d017a1cfc80e874b01f602bc23e858d059e46e200dc015001601540138009033a005c02880530aee000c1cf8669111a01bc005801b022609f42f881c707aa08fc35d828704423c240a882b900b23c543188f191e26113c02f82c3066a04c4252889a80ab00240ba83d5002a002c5fc94c5023206740298577000622340e282b91f561a342ec8fa480a7415402781c502ea3ea2028c009002a0434a2294c5228601cc03d93db27e20674005922909ae0f143b18051004631fa028c7630b724fba027c40720a9013600d8258809708d43809570804f00540048729045e02841e2800b0156006e02b81c71de500260138019002a002c004801b00a1009e1eb8019002a002c01381bd038e0f347fb402780320054005802702d2014a013c019004e3bfc077801503d5009e00c8017002a002c0df83cd012e3cbc9f8949b169d008600a800b0b3e296a00cc01500164db42d08a5a8013006438c94b500420e1400a800b0012008c6b08caa8043005c00a800b05120f2c013872900421eea013c017002a002c013802d94b6167c0064027884a002a00cc015002e002c02681ef262208c4005872907b200b43dd40098032005400b8009296a0f5c005859f0b42009c0bf8c4a8033005c00a800b009600649f8804e8033002c00c804f878a228200cc00b00321ca4027401980160064027c3c5015900661ec800b0e3200b4698921d00d60062025c017002a002c563842527e21ca43dd402780163f841ef80090b0234c431e865101220af40258ea48037008c00a800b0036009c2d08c5c804f005400b801b004e002c338928f239221949cb8002804f005400583a50046168400d8c2080470054005802317ee16d45ea402394b6005c00a800b0046549c6334023801605fc9538859196655941018c2a8037005400585ad002a005c0058b150006196402a859517ee0c6492c8859196601c494740178006005c54280150195005e0eb80150016016c04385a1002e0e2c32c86cd010a0c6400d817d0126498200dd16b262200f42c28a34802f021c00a86bd00150056000820d01020212005c015018e2afc5588107001609c4548911d10be1e9400b81fd017e0c5c06681070d9a139c0dd85850dae07c45814017820e031c558800b1522447442f87a5017e2afc18b86cd0956005423e8017014a006c581814715d2032414880032662104c30483b1232d006e0838ab11522447442f87a510c247e418b86cd118216f49698023102e0b643d480c906a20d4c1fa844903a6047c574947d07ca009c5784017820e031c5588a91223a218c3bd885f0f4a1ff4430879704e20c5c00b8b0300460b6405387a901920fd4137811f15d22b2c00d858507fd005e23a8299018e051c5748773040a005c57840158956041c0638ab100162a4488e88610fda55ac14c400b817e031c55f8ab1009e01f418b81070d9a031c14c84ab072e4a9c43087ed00162b2c1a38aa306124dc415b86f70caa000c33780a10e524b2456983a1098655f4392400b820e12ac953886110361fb41cb86cd018e000c0348aa30cf2002c131808b0ded002e00180c700d22a8c33c81070cb20a6456984c30112554c30482fb00160adc37b8b0301420da42428b0507ea53bc00a8c3880fb031c55f80bf03fa2ac418b81070d9a01f48be886110be206c3d280050006030c066cae9095603261cb95b680fb041c32f866516062b4c0dd84ab00fa2ba2061c6d70532041c06189171a4215940ff404f817e031c5588abf062e041c3668299070a0e7456584ab254e0d1c430885f10c62a8c3f687a50e6e013c0fe82b32b6e0ce4574811f0186139c36b80cd15a6199406440cd873a11d42c0954f0b0a245c334814d0599013e08380c715620a6425592a710c2206c3f68abf073a2b2c1c286cd068e) (ReplayFast.packedGroup 6 0x3e0008016801b006400680150002001c0028116801b335c006800f0b1a007c10d400f8f76335c00680150dae139c2c0864309b200941cb8bce801b0004006800f0015005600a800100160084007c00f001200d2007c0070e36004c1bb800f000e316439480268043000400a800d8016003401a40158002002c00a801700421eec3948a1b2a72008c9248006804300ac00b8015001646e49ec8007003634f4010402b802e00540058cd718b246e439493d8802b002c00a904900261bac003800b003600241bb801d003e411469e8042804f002c0138be3279900a61399452804b049463f40238022059c0ab815501761eea00fc01f0076048a010c5770016004438c8009000646e41e58377057200a4a338030803f00ec00985770032161400f80070026002c00887190976511401187290041008e009800b00461bf402382df07820132011c71900260654002800b002211d425d937b004209940398fee8043000c004802906ee0ae200fc03b0016001c00dc3b90011006601d801780160056003800d879a002600683d727c6005c0d9800505160f7494c83df00125614108826101d62c6c2d08b22801b006c00b81b30032005400640198022002438d83e100320aac8a8819b011e255a006c0030022005c0d980090e360dd400691090d3646e403982cf04ca41542c384ed05721bb408e400d809a005c1ba801b0366002438d80950e5200348a1944500e605642759253267e0ae48268f9f1d6640a416193e920ae011401980e70d4604c2006c1b30036002481480ab0066039c8268f9f1eaa011400683d1206e09348a48491003e1edc9f4892506b9006e00d83d5002e00f4386802a8037005c0d9922e802f06cc00940098076004c0048011002e00ec0058021004a0054051866724b2218c3bd817d25160dd400183d5006e0e8438d801b0eb22fe417e809c8037002c1d0804d047a46e4167801a80130e8400b8037001244941be832500460e840d98025014600841ca81cd029e493c017400987424f8c01b8017001200ec005946724a61c140128075027a028c0108211072a177a004c009004700ec0054009806e005c1d081b30046442492883e100122652011c017004a00dc011803f01460e64008403f8366001201bc017006e002c01283d7074204041ee83df00224a640108397012e002c0128021254e218c3bd8397074204049f1817d0fc200140d580a304220a2c5aa81c1110900de10b813a805f26541f0401b948210da00bc01b002e0f548de83a107be00ec005922f0099006e00b830b06120f5493a9269064a1b0c35b86af07424f8c8de83db07be00ec00582810e3600bc00d910900f61c3c40c85fd006e02641a28623049e17a201bc08f012a00aa00bc03707ae005a017d1b925cd005e017803b0026002c1d0803f002e03dc091402f806e00ec009837505020e848dc8113221201ec03c8049066a14ac017828305be10cc99140498076004c88480730f0d00fe009800b074200fc88480730f0e013a01fc241001500de1d093e3237a00ec140803f0016023c04a8037005500fe01d9275064a4f8c8de82810336006494c82970a5500f6002803b8002004201bd2990a5500ae0d98011009a1a6c067402580762ecc1d78c368023000c008802b13d500460038011010e0e7401e804b2b4a097a008c02b13d6075c0088025180a21648878037236a021c2cc85a10092002c04081e4806f00ac4f5867903ae00440128c0510c2206c3cb89e324420bf446583c714f618240fe9331010e554c51a402b800e00ac0438a470b2229ac2cb8a61077e167c005402b800e021c2cc80490b42002c1df8a3a804b001c542808705ce00942d0859300160efc5344025950a27ac015886f10360092015d1b5142d004601b8011009606b2012c08713c2197405489ea8023001c00883bb007d0046003827b006e0e1489292cf000a1abc361801129ea018401283e11a2a1c2c8a8802b02f500de1c280070e361bac01b89eb05020ee48de93e300a20924034830905e20a5c04a81d501a252cc1f081a104ba0f9a028c08703ae06b402883950b3a2752028c18d010d00de0438385007a06b401b8a3a807b021c100800704f60b0c01e808700a6015402c8a47146a01442c8864514d6153c0338057000a09fc9ba8381013e48d4192807f016a537a02cc1d70d9a083a02bd119000a019202ac9bd1431014e0eb80070586021c344883110b2443c02891b51379014601e8a47146a16441318a6a8097021c2cc8048807f0014009403b876a0ecc5bd4035833a004a016c3b901a9006e357824a802707440728006801b056c7cf4005803600b400a871b000a0f340064005803600141dc923c800b006c0168095002a4b3c1f08013000a4692016c3090e09006e00d819500120ddc00183c9079a0f2c1248015001609ec38d805d005a00c48dc814f018a00ec375829d09da151c03981590df601dca5983670ab6132c5bb824511ca00d4549917112f500c658793cd0aee1c0459282b9007d006e0048377079a0f2c00a800b0e3601745f193cd001f161c167886c80130054007800900624b3c9828122801300c400a82490e164f6c005800900da4eac0eb8021003500c6967801504921c6c062832505c6053c8dc869b27c6002c8348031032e023c0678a4c80630c94018809907da)) (q (ReplayFast.packedGroup 3 0x7744728b5b18163f941218111007211143db91730e7a0d741a187a1072606c41804017800a003c00a871b001a02dc0bd8013002e0ae41039444802f143c5c94005801e005400686b70dd61ba437886ef24ea4fac0c5801f00f201cc11c80010016002400283cb070200b400c827b24f6286c5ad808d03ba1aec0b780170182113c1a180632291001600780150dd61adc93a800100161ba400f8079047201cc378800d27d6062c377800524a6265413293d916b6514c35d93ef27422c3c2278033052600a40988397160e06c200fc00d2286003402080128033002c670872903d1005e7f681ed2095005600683c9021d) (q (ReplayFast.packedGroup 2 0x511438d800d000a004c00b82cf04ae01cc03d80b70d36003c00a83810256085493d87610df6326c059914d0676007200bc013001600241e5801b001a1a6c00280150e36003c35786c306ee0c8c151870f05f2052c00c852f24ba062c039914d01b6007c28e826c8027002c004801706ee004a00fca1b011a) (ReplayFast.packedGroup 0 0x440018005078a00040058009000d001600380010e3600340098017059e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29351 : (runProg 6 (evenMask 217) (s29351,get4 s29351 0) p29351).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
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
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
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
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h16 h46 h47 h64 h78 h90 h91 h96 h103 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have good : Claims4 f s29351 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3713,Z7364,(R u1 Z4 1)⟩,⟨Z879,(R (R Z4794 u78 78) u90 90),Z879,Z879⟩,⟨Z1736,(R (R (R Z5417 u90 90) u126 126) u127 127),Z1736,Z1736⟩,⟨Z2660,Z6455,Z2660,Z2660⟩⟩,⟨⟨Z175,(R (R Z3989 u78 78) u91 91),Z7513,Z175⟩,⟨(R u117 Z1064 117),(R (R (R Z4899 u78 78) u120 120) u126 126),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1937,(R (R Z5692 u112 112) u127 127),Z1937,Z1937⟩,⟨(R u53 Z2820 53),Z6722,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z384,(R (R Z4254 u90 90) u91 91),Z7806,Z384⟩,⟨(R Z1203 u32 32),(R Z5045 u126 126),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2157 u46 46),(R (R Z5843 u112 112) u120 120),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 Z3092 124),Z6923,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z603,(R Z4587 u127 127),Z603,Z603⟩,⟨Z1498,(R Z5231 u120 120),Z1498,Z1498⟩,⟨Z2346,Z6186,Z2346,Z2346⟩,⟨Z3489,Z7139,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3775,(R (R Z7419 u16 16) u46 46),(R u65 Z26 65)⟩,⟨Z935,(R (R Z4819 u78 78) u112 112),Z935,Z935⟩,⟨Z1787,(R (R Z5487 u91 91) u127 127),Z1787,Z1787⟩,⟨(R u124 Z2707 124),Z6512,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z228,(R (R Z4036 u78 78) u120 120),Z7586,Z228⟩,⟨Z1105,(R Z4935 u126 126),Z1105,Z1105⟩,⟨Z1970,(R (R Z5728 u103 103) u120 120),Z1970,Z1970⟩,⟨(R u57 Z2927 57),(R Z6760 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z446,(R (R Z4306 u90 90) u126 126),Z446,Z446⟩,⟨(R u57 Z1254 57),(R (R Z5086 u90 90) u126 126),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2183,Z5954,Z2183,Z2183⟩,⟨(R (R Z3181 u46 46) u64 64),Z6961,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4670 u112 112) u127 127),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1553,(R Z5291 u127 127),Z1553,Z1553⟩,⟨(R u47 Z2411 47),Z6254,(R u47 Z2411 47),(R u47 Z2411 47)⟩,⟨Z3550,(R Z7194 u16 16),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3827,(R Z7444 u16 16),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z976 4),(R (R Z4854 u78 78) u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1827 4),(R Z5534 u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2742 117),(R Z6556 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z290,(R Z4119 u127 127),(R Z7656 u46 46),Z290⟩,⟨Z1128,(R Z4968 u103 103),Z1128,Z1128⟩,⟨Z2038,(R Z5764 u120 120),Z2038,Z2038⟩,⟨(R u121 Z2943 121),Z6797,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z515,(R (R Z4367 u91 91) u127 127),Z515,Z515⟩,⟨Z1347,(R Z5156 u127 127),Z1347,Z1347⟩,⟨Z2225,Z6022,Z2225,Z2225⟩,⟨Z3355,(R Z7049 u46 46),Z3355,Z3355⟩⟩,⟨⟨Z722,(R (R Z4730 u126 126) u127 127),Z722,Z722⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5328 u90 90),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6314 u16 16),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3594,Z7238,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3877,(R Z7468 u16 16),(R u4 Z158 4)⟩,⟨(R u68 Z1013 68),(R (R Z4875 u78 78) u127 127),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1863 68),(R Z5567 u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2759 53),Z6634,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4175 u120 120),Z7742,(R u4 Z335 4)⟩,⟨Z1165,(R (R Z5011 u103 103) u127 127),Z1165,Z1165⟩,⟨(R u57 Z2097 57),Z5802,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3013 57),(R Z6852 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4518 u103 103),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u124 (R u96 Z1439 96) 124),(R (R Z5192 u126 126) u127 127),(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨(R Z2267 u60 60),Z6122,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3415,Z7085,Z3415,Z3415⟩⟩,⟨⟨(R Z755 u111 111),(R (R Z4766 u78 78) u126 126),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u96 Z1653 96),(R (R Z5378 u90 90) u120 120),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2607,Z6370,Z2607,Z2607⟩,⟨Z3644,(R Z7297 u16 16),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3729,(R Z7399 u16 16),(R u1 Z12 1)⟩,⟨Z888,(R (R Z4799 u78 78) u91 91),Z888,Z888⟩,⟨Z1744,(R (R Z5429 u91 91) u126 126),Z1744,Z1744⟩,⟨Z2666,Z6466,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z182 1),(R Z4004 u78 78),Z7525,(R u1 Z182 1)⟩,⟨Z1079,Z4907,Z1079,Z1079⟩,⟨(R Z1949 u46 46),(R Z5708 u103 103),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R (R Z2857 u103 103) u120 120) u127 127),Z6735,(R (R (R Z2857 u103 103) u120 120) u127 127),(R (R (R Z2857 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4274 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1210 96),(R (R Z5053 u120 120) u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2162 u46 46),(R (R (R Z5849 u112 112) u120 120) u127 127),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u128 (R u124 Z3096 124) 128),(R Z6935 u16 16),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨Z624,(R Z4606 u120 120),Z624,Z624⟩,⟨Z1506,(R Z5251 u112 112),Z1506,Z1506⟩,⟨(R (R (R Z2398 u78 78) u112 112) u126 126),Z6202,(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R (R Z2398 u78 78) u112 112) u126 126)⟩,⟨Z3496,(R Z7148 u46 46),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3782,(R Z7425 u16 16),(R u65 Z30 65)⟩,⟨Z942,(R (R Z4825 u78 78) u127 127),Z942,Z942⟩,⟨Z1793,(R (R (R Z5492 u91 91) u112 112) u126 126),Z1793,Z1793⟩,⟨(R u53 Z2724 53),Z6526,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z248,(R (R Z4048 u78 78) u127 127),(R Z7601 u46 46),Z248⟩,⟨Z1114,(R (R Z4941 u90 90) u103 103),Z1114,Z1114⟩,⟨Z1974,(R (R (R Z5734 u103 103) u112 112) u120 120),Z1974,Z1974⟩,⟨(R u121 Z2931 121),(R Z6775 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z459,(R (R Z4326 u91 91) u103 103),Z459,Z459⟩,⟨Z1294,(R (R Z5095 u91 91) u112 112),Z1294,Z1294⟩,⟨Z2187,(R Z5970 u16 16),Z2187,Z2187⟩,⟨(R Z3233 u64 64),(R Z6978 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z669,(R Z4686 u126 126),Z669,Z669⟩,⟨Z1567,(R (R Z5297 u112 112) u127 127),Z1567,Z1567⟩,⟨(R u47 Z2415 47),Z6270,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3570,(R (R Z7198 u16 16) u46 46),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3835,(R (R Z7449 u16 16) u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z984 4),(R Z4859 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1834 4),(R (R Z5540 u103 103) u126 126),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2747 117),Z6580,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z303,(R Z4127 u90 90),(R Z7693 u46 46),Z303⟩,⟨Z1132,(R Z4977 u126 126),Z1132,Z1132⟩,⟨Z2055,(R (R Z5772 u112 112) u126 126),Z2055,Z2055⟩,⟨(R u57 Z2951 57),Z6820,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z523,(R Z4394 u112 112),Z523,Z523⟩,⟨Z1362,Z5166,Z1362,Z1362⟩,⟨(R Z2237 u111 111),Z6058,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3373,Z7060,Z3373,Z3373⟩⟩,⟨⟨Z732,(R (R Z4744 u78 78) u112 112),Z732,Z732⟩,⟨(R u128 (R u96 Z1639 96) 128),(R (R Z5336 u90 90) u120 120),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6326 u16 16),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3610,Z7250,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3881,(R Z7474 u16 16),(R u68 Z163 68)⟩,⟨Z1023,(R (R Z4881 u78 78) u126 126),Z1023,Z1023⟩,⟨(R u53 Z1877 53),(R Z5576 u127 127),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2763 53),Z6656,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4194 u91 91),(R Z7750 u46 46),(R u4 Z347 4)⟩,⟨Z1172,(R Z5020 u127 127),Z1172,Z1172⟩,⟨(R u121 Z2117 121),(R (R Z5816 u126 126) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z6870 u46 46),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4528 u103 103) u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1469,(R Z5200 u90 90),Z1469,Z1469⟩,⟨(R u124 Z2278 124),Z6138,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3422,Z7108,Z3422,Z3422⟩⟩,⟨⟨(R u96 Z792 96),(R Z4775 u78 78),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u65 Z1689 65),(R (R Z5390 u90 90) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2611,Z6406,Z2611,Z2611⟩,⟨Z3671,(R Z7302 u16 16),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3737,(R Z7405 u16 16),(R u1 Z17 1)⟩,⟨(R Z911 u90 90),(R (R Z4805 u78 78) u91 91),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1755,(R (R (R Z5457 u91 91) u103 103) u112 112),Z1755,Z1755⟩,⟨Z2678,Z6476,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z207 65),(R Z4016 u78 78),(R Z7542 u46 46),(R u65 Z207 65)⟩,⟨Z1088,(R Z4920 u127 127),Z1088,Z1088⟩,⟨Z1959,(R Z5717 u103 103),Z1959,Z1959⟩,⟨(R Z2881 u64 64),Z6740,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4287 u90 90) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1222 96),Z5067,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2173,(R (R Z5858 u120 120) u126 126),Z2173,Z2173⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6939 u16 16),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z640,(R Z4620 u127 127),Z640,Z640⟩,⟨Z1510,(R Z5262 u103 103),Z1510,Z1510⟩,⟨(R u47 Z2403 47),Z6214,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3503,Z7178,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3792,(R (R Z7430 u16 16) u46 46),(R u65 Z34 65)⟩,⟨Z956,(R (R Z4842 u78 78) u112 112),Z956,Z956⟩,⟨(R Z1813 u103 103),(R (R Z5502 u91 91) u127 127),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2732 53),Z6540,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z254,(R Z4062 u91 91),Z7641,Z254⟩,⟨Z1119,(R (R Z4951 u90 90) u127 127),Z1119,Z1119⟩,⟨Z1984,(R (R Z5742 u103 103) u127 127),Z1984,Z1984⟩,⟨(R u121 Z2935 121),(R Z6783 u16 16),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z466,(R (R Z4342 u91 91) u112 112),Z466,Z466⟩,⟨Z1305,(R Z5108 u112 112),Z1305,Z1305⟩,⟨(R u47 Z2194 47),Z5986,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3327,Z6995,Z3327,Z3327⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R Z4701 u126 126),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨Z1571,(R (R Z5309 u120 120) u127 127),Z1571,Z1571⟩,⟨(R u47 Z2419 47),(R Z6278 u46 46),(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨Z3581,Z7215,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3856,(R Z7455 u16 16),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z990 4),(R (R Z4864 u78 78) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1848 68),Z5551,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2751 117),Z6602,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z315,Z4142,(R Z7714 u46 46),Z315⟩,⟨Z1137,(R Z4995 u112 112),Z1137,Z1137⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z5788 u126 126) u127 127),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u57 Z2955 57),Z6830,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z541,(R Z4472 u103 103),Z541,Z541⟩,⟨Z1396,(R (R Z5176 u112 112) u126 126),Z1396,Z1396⟩,⟨(R Z2241 u111 111),Z6078,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3382,(R Z7071 u16 16),Z3382,Z3382⟩⟩,⟨⟨Z737,(R (R Z4753 u78 78) u91 91),Z737,Z737⟩,⟨(R u128 (R u96 Z1645 96) 128),(R (R Z5356 u90 90) u112 112),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2581,(R (R Z6334 u16 16) u46 46),Z2581,Z2581⟩,⟨Z3629,Z7255,Z3629,Z3629⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3886,(R Z7481 u16 16),(R u68 Z167 68)⟩,⟨(R u53 Z1038 53),(R (R (R Z4885 u78 78) u112 112) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1891 53),(R (R Z5586 u126 126) u127 127),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2806,(R Z6674 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z366 68),Z4214,(R Z7764 u46 46),(R u68 Z366 68)⟩,⟨Z1177,(R Z5028 u127 127),Z1177,Z1177⟩,⟨(R u121 Z2125 121),(R Z5824 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u128 (R u124 Z3084 124) 128),(R Z6897 u46 46),(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4550 u103 103) u127 127),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1473,(R Z5208 u91 91),Z1473,Z1473⟩,⟨Z2295,Z6152,Z2295,Z2295⟩,⟨Z3428,(R Z7124 u46 46),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4784 u78 78) u90 90) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),(R (R Z5397 u90 90) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2635,Z6422,Z2635,Z2635⟩,⟨Z3684,Z7333,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3750,(R Z7412 u16 16),(R u65 Z22 65)⟩,⟨(R Z916 u90 90),(R (R (R Z4812 u78 78) u91 91) u127 127),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1763,(R (R Z5472 u91 91) u127 127),Z1763,Z1763⟩,⟨Z2696,Z6494,Z2696,Z2696⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4024 u78 78) u112 112),(R Z7574 u46 46),(R u65 Z214 65)⟩,⟨Z1098,(R Z4926 u103 103),Z1098,Z1098⟩,⟨Z1965,(R (R Z5721 u103 103) u120 120),Z1965,Z1965⟩,⟨(R u57 Z2918 57),(R Z6749 u16 16),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4296 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),(R Z5080 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2177,(R (R Z5868 u126 126) u127 127),Z2177,Z2177⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6944 u16 16),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4653 u112 112),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1520,(R Z5276 u127 127),Z1520,Z1520⟩,⟨(R u47 Z2407 47),(R Z6234 u16 16),(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3534,(R Z7190 u16 16),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3801,(R Z7438 u16 16),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z968 u91 91),(R (R Z4850 u78 78) u103 103),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1817 u103 103),(R Z5521 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2738 117),Z6548,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4096 u112 112),Z7646,(R Z276 u78 78)⟩,⟨Z1124,(R (R Z4959 u91 91) u112 112),Z1124,Z1124⟩,⟨Z2000,(R (R (R Z5749 u103 103) u120 120) u127 127),Z2000,Z2000⟩,⟨(R u121 Z2939 121),(R Z6788 u16 16),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z4356 u91 91) u120 120),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1313,(R Z5114 u127 127),Z1313,Z1313⟩,⟨(R u47 Z2207 47),Z6006,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3341,(R Z7038 u16 16),Z3341,Z3341⟩⟩,⟨⟨(R u47 Z718 47),(R (R Z4714 u120 120) u126 126),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨(R u96 Z1581 96),(R (R (R Z5320 u90 90) u91 91) u112 112),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u47 Z2459 47),(R Z6298 u16 16),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3586,Z7221,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3873,(R Z7461 u16 16),(R u4 Z154 4)⟩,⟨(R u68 Z1006 68),(R Z4870 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1857 68),(R Z5559 u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2755 53),(R Z6616 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z330 u103 103),Z4166,Z7734,(R Z330 u103 103)⟩,⟨Z1160,(R Z5004 u103 103),Z1160,Z1160⟩,⟨Z2083,(R Z5797 u112 112),Z2083,Z2083⟩,⟨(R u121 Z2980 121),Z6843,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z546,(R Z4506 u126 126),Z546,Z546⟩,⟨(R Z1418 u60 60),(R Z5182 u127 127),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2263 u60 60),Z6106,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3388,(R Z7077 u16 16),Z3388,Z3388⟩⟩,⟨⟨Z745,(R Z4760 u78 78),Z745,Z745⟩,⟨(R u96 Z1649 96),(R (R (R Z5371 u90 90) u103 103) u126 126),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2600,Z6354,Z2600,Z2600⟩,⟨Z3637,(R Z7279 u46 46),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z3984 u78 78),Z7502,(R u68 Z171 68)⟩,⟨(R u117 Z1056 117),(R (R Z4892 u78 78) u126 126),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1914 117),(R Z5673 u112 112),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2810 53),Z6718,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4238 u120 120),Z7785,(R u68 Z373 68)⟩,⟨Z1181,(R Z5036 u112 112),Z1181,Z1181⟩,⟨Z2140,(R (R Z5837 u126 126) u127 127),Z2140,Z2140⟩,⟨(R u124 Z3088 124),Z6908,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u68 Z592 68),Z4569,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1490,(R (R Z5218 u91 91) u120 120),Z1490,Z1490⟩,⟨Z2330,Z6170,Z2330,Z2330⟩,⟨Z3451,Z7132,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4789 u78 78) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1724,(R (R Z5407 u90 90) u127 127),Z1724,Z1724⟩,⟨Z2647,Z6442,Z2647,Z2647⟩,⟨Z3696,Z7356,Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3725,(R Z7366 u46 46),(R u1 Z8 1)⟩,⟨Z882,(R (R (R Z4795 u78 78) u90 90) u120 120),Z882,Z882⟩,⟨Z1738,(R Z5422 u91 91),Z1738,Z1738⟩,⟨Z2661,Z6456,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z3990 u78 78) u91 91),(R Z7518 u46 46),(R u1 Z176 1)⟩,⟨(R u117 Z1067 117),(R (R (R Z4900 u78 78) u120 120) u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1945 u46 46),(R (R Z5703 u120 120) u126 126),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2821 53),(R Z6727 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z387,(R (R Z4256 u90 90) u91 91),Z7810,Z387⟩,⟨Z1205,(R Z5046 u127 127),Z1205,Z1205⟩,⟨(R Z2158 u46 46),(R (R Z5845 u112 112) u126 126),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u124 Z3093 124),(R Z6928 u46 46),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z609,(R Z4593 u112 112),Z609,Z609⟩,⟨Z1499,(R Z5233 u126 126),Z1499,Z1499⟩,⟨(R Z2347 u111 111),Z6190,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3491,Z7140,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3776,(R Z7421 u16 16),(R u65 Z27 65)⟩,⟨Z938,(R Z4820 u78 78),Z938,Z938⟩,⟨Z1788,(R (R Z5488 u91 91) u112 112),Z1788,Z1788⟩,⟨(R Z2715 u120 120),Z6516,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z237,(R (R Z4042 u78 78) u126 126),Z7588,Z237⟩,⟨Z1108,(R Z4936 u127 127),Z1108,Z1108⟩,⟨Z1971,(R (R Z5730 u103 103) u126 126),Z1971,Z1971⟩,⟨(R u57 Z2928 57),(R Z6764 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z450,(R (R Z4310 u90 90) u127 127),Z450,Z450⟩,⟨(R u121 Z1279 121),(R (R Z5087 u90 90) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2184,Z5958,Z2184,Z2184⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6967 u46 46),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z657,(R (R Z4671 u112 112) u127 127),Z657,Z657⟩,⟨Z1564,(R Z5292 u112 112),Z1564,Z1564⟩,⟨(R u47 Z2412 47),Z6260,(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3563,(R Z7195 u16 16),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3829,(R Z7445 u16 16),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z978 4),(R (R (R Z4855 u78 78) u103 103) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1828 4),(R (R Z5535 u103 103) u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2743 117),Z6562,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z291,(R Z4120 u127 127),Z7662,Z291⟩,⟨Z1129,Z4970,Z1129,Z1129⟩,⟨Z2044,(R Z5768 u112 112),Z2044,Z2044⟩,⟨(R u121 Z2944 121),Z6800,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z517,(R (R Z4368 u91 91) u127 127),Z517,Z517⟩,⟨Z1349,Z5159,Z1349,Z1349⟩,⟨Z2230,(R Z6042 u16 16),Z2230,Z2230⟩,⟨Z3357,(R Z7053 u16 16),Z3357,Z3357⟩⟩,⟨⟨(R u47 Z723 47),(R (R Z4736 u78 78) u91 91),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R u96 Z1635 96),(R (R Z5329 u90 90) u103 103),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6316 u16 16),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3596,Z7242,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3878,(R Z7469 u16 16),(R u68 Z160 68)⟩,⟨(R u68 Z1015 68),(R (R Z4876 u78 78) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1864 68),(R (R Z5568 u112 112) u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2760 53),(R Z6638 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4182 u126 126),(R Z7744 u46 46),(R u4 Z340 4)⟩,⟨Z1166,Z5012,Z1166,Z1166⟩,⟨(R u57 Z2100 57),(R Z5806 u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3014 57),Z6857,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4520 u103 103),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1447,(R (R Z5193 u90 90) u91 91),Z1447,Z1447⟩,⟨(R Z2268 u60 60),Z6126,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3417,Z7086,Z3417,Z3417⟩⟩,⟨⟨(R Z756 u111 111),(R (R Z4767 u78 78) u127 127),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u1 Z1663 1),(R Z5382 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2608,Z6374,Z2608,Z2608⟩,⟨Z3645,(R Z7298 u16 16),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3730,(R Z7400 u16 16),(R u1 Z13 1)⟩,⟨Z894,(R (R Z4801 u78 78) u91 91),Z894,Z894⟩,⟨Z1749,(R (R Z5430 u91 91) u127 127),Z1749,Z1749⟩,⟨Z2667,Z6470,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4008 u78 78) u103 103),(R Z7527 u46 46),(R u1 Z186 1)⟩,⟨Z1082,(R Z4914 u112 112),Z1082,Z1082⟩,⟨(R Z1950 u46 46),(R (R Z5710 u103 103) u112 112),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2865,Z6736,Z2865,Z2865⟩⟩,⟨⟨(R u65 Z415 65),(R Z4278 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1213 96),(R (R Z5056 u126 126) u127 127),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2164,(R (R (R Z5852 u112 112) u126 126) u127 127),Z2164,Z2164⟩,⟨(R u128 (R u124 Z3097 124) 128),(R Z6936 u16 16),(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨Z637,(R Z4617 u127 127),Z637,Z637⟩,⟨Z1507,(R Z5259 u103 103),Z1507,Z1507⟩,⟨(R (R Z2399 u78 78) u126 126),Z6206,(R (R Z2399 u78 78) u126 126),(R (R Z2399 u78 78) u126 126)⟩,⟨Z3498,(R Z7159 u46 46),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3786,(R Z7426 u16 16),(R u65 Z31 65)⟩,⟨Z944,(R (R Z4838 u78 78) u103 103),Z944,Z944⟩,⟨Z1794,(R (R (R Z5493 u91 91) u112 112) u127 127),Z1794,Z1794⟩,⟨(R u53 Z2725 53),Z6534,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z249,Z4050,(R Z7619 u46 46),Z249⟩,⟨Z1115,(R Z4943 u90 90),Z1115,Z1115⟩,⟨Z1975,(R (R (R Z5736 u103 103) u112 112) u126 126),Z1975,Z1975⟩,⟨(R u121 Z2932 121),(R Z6780 u16 16),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z461,(R Z4330 u91 91),Z461,Z461⟩,⟨Z1299,(R Z5096 u91 91),Z1299,Z1299⟩,⟨Z2188,Z5974,Z2188,Z2188⟩,⟨Z3317,Z6987,Z3317,Z3317⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R Z4690 u127 127),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨Z1568,(R Z5302 u127 127),Z1568,Z1568⟩,⟨(R u47 Z2416 47),Z6272,(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨Z3572,(R Z7200 u16 16),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3837,(R Z7451 u16 16),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z986 4),(R (R Z4861 u78 78) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1836 4),(R (R Z5541 u103 103) u127 127),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2748 117),(R Z6586 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z304,(R Z4129 u91 91),Z7695,Z304⟩,⟨Z1134,(R Z4978 u127 127),Z1134,Z1134⟩,⟨Z2056,(R (R Z5773 u112 112) u127 127),Z2056,Z2056⟩,⟨(R u57 Z2952 57),Z6821,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z526,Z4398,Z526,Z526⟩,⟨Z1363,(R Z5168 u120 120),Z1363,Z1363⟩,⟨(R Z2238 u111 111),Z6066,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3375,(R Z7064 u46 46),Z3375,Z3375⟩⟩,⟨⟨Z733,(R (R Z4747 u78 78) u120 120),Z733,Z733⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z5338 u90 90) u126 126),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2560,(R Z6328 u16 16),Z2560,Z2560⟩,⟨Z3613,Z7251,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3882,(R (R Z7475 u16 16) u46 46),(R u68 Z164 68)⟩,⟨(R u53 Z1027 53),(R (R Z4882 u78 78) u127 127),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1879 53),(R Z5580 u127 127),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2785 117),(R Z6657 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4198,(R Z7755 u46 46),(R u4 Z353 4)⟩,⟨Z1174,Z5021,Z1174,Z1174⟩,⟨(R u121 Z2119 121),(R (R Z5819 u112 112) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z6886 u16 16),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4533 u103 103),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1470,(R Z5202 u90 90),Z1470,Z1470⟩,⟨(R u124 Z2282 124),Z6140,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3424,Z7109,Z3424,Z3424⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z4777 u78 78) u112 112),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u65 Z1694 65),(R Z5392 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,Z6410,Z2613,Z2613⟩,⟨Z3674,(R (R Z7303 u16 16) u46 46),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3738,(R Z7406 u16 16),(R u1 Z18 1)⟩,⟨Z913,(R (R (R Z4806 u78 78) u91 91) u112 112),Z913,Z913⟩,⟨Z1760,(R (R (R Z5460 u91 91) u103 103) u120 120),Z1760,Z1760⟩,⟨(R Z2690 u60 60),(R Z6478 u46 46),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4020 u78 78),(R Z7562 u46 46),(R u65 Z208 65)⟩,⟨Z1090,(R Z4921 u90 90),Z1090,Z1090⟩,⟨Z1961,(R (R Z5718 u103 103) u112 112),Z1961,Z1961⟩,⟨(R Z2883 u64 64),Z6742,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4290 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1231 u120 120),(R Z5072 u127 127),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2174,(R (R Z5859 u120 120) u127 127),Z2174,Z2174⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6940 u16 16),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z641,(R Z4622 u112 112),Z641,Z641⟩,⟨Z1517,(R Z5263 u103 103),Z1517,Z1517⟩,⟨(R u47 Z2404 47),(R Z6218 u46 46),(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3505,Z7179,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3795,(R Z7432 u16 16),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z964 u91 91),(R (R Z4845 u78 78) u120 120),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1814 u103 103),(R (R (R Z5504 u91 91) u120 120) u126 126),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2735 53),Z6542,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z264,Z4066,Z7643,Z264⟩,⟨Z1120,(R Z4952 u91 91),Z1120,Z1120⟩,⟨(R u47 Z1985 47),(R (R Z5743 u103 103) u120 120),(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨(R u121 Z2936 121),(R Z6784 u16 16),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4346 u91 91),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1310,Z5109,Z1310,Z1310⟩,⟨(R u47 Z2195 47),Z5990,(R u47 Z2195 47),(R u47 Z2195 47)⟩,⟨Z3331,(R Z6997 u46 46),Z3331,Z3331⟩⟩,⟨⟨Z705,(R Z4705 u127 127),Z705,Z705⟩,⟨Z1572,(R (R Z5312 u126 126) u127 127),Z1572,Z1572⟩,⟨(R u47 Z2420 47),(R Z6280 u46 46),(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨Z3582,Z7216,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3861,(R Z7456 u16 16),(R u4 Z144 4)⟩,⟨(R u68 Z999 68),(R (R Z4867 u78 78) u127 127),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1851 68),(R Z5552 u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2752 117),Z6606,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z321,(R Z4146 u103 103),(R Z7719 u46 46),Z321⟩,⟨Z1138,(R Z5001 u127 127),Z1138,Z1138⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),(R Z5789 u112 112),(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨(R u57 Z2956 57),(R Z6835 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4474,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1397,(R (R Z5177 u112 112) u127 127),Z1397,Z1397⟩,⟨Z2242,Z6080,Z2242,Z2242⟩,⟨Z3384,(R Z7072 u16 16),Z3384,Z3384⟩⟩,⟨⟨Z739,(R Z4754 u78 78),Z739,Z739⟩,⟨(R u96 Z1646 96),(R (R Z5364 u90 90) u103 103),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2582,(R (R Z6336 u16 16) u46 46),Z2582,Z2582⟩,⟨Z3632,Z7259,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z3974 u78 78),(R (R Z7484 u16 16) u46 46),(R u68 Z168 68)⟩,⟨(R u53 Z1041 53),(R (R (R Z4887 u78 78) u112 112) u126 126),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1903 117),(R (R Z5661 u103 103) u126 126),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2807 53),(R Z6694 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4226 u112 112),Z7770,(R u68 Z367 68)⟩,⟨Z1178,(R Z5029 u112 112),Z1178,Z1178⟩,⟨(R u121 Z2126 121),(R Z5827 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u128 (R u124 Z3085 124) 128),(R Z6902 u16 16),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4552 u103 103) u127 127),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1476,(R Z5212 u91 91),Z1476,Z1476⟩,⟨(R u47 Z2310 47),(R Z6154 u46 46),(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3430,Z7126,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4785 u78 78) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1706,(R (R (R Z5399 u90 90) u112 112) u120 120),Z1706,Z1706⟩,⟨Z2639,Z6426,Z2639,Z2639⟩,⟨Z3689,(R Z7339 u46 46),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R Z7413 u16 16),(R u65 Z23 65)⟩,⟨Z917,(R Z4814 u78 78),Z917,Z917⟩,⟨Z1764,(R (R Z5474 u91 91) u112 112),Z1764,Z1764⟩,⟨(R u124 Z2700 124),Z6496,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4026 u78 78),Z7576,(R u65 Z218 65)⟩,⟨Z1100,Z4928,Z1100,Z1100⟩,⟨Z1966,(R (R Z5723 u103 103) u126 126),Z1966,Z1966⟩,⟨(R u57 Z2920 57),Z6751,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4297 u90 90) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1244 57),(R (R Z5081 u90 90) u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2178,(R (R (R Z5871 u120 120) u126 126) u127 127),Z2178,Z2178⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6947,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4657 u112 112) u120 120),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1521 u32 32),(R Z5278 u112 112),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u47 Z2408 47),(R Z6236 u16 16),(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨Z3545,(R Z7191 u16 16),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3806,(R Z7439 u16 16),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z969 u91 91),(R (R Z4851 u78 78) u103 103),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1818,(R Z5525 u112 112),Z1818,Z1818⟩,⟨(R u117 Z2739 117),Z6552,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z279 u78 78),Z4101,Z7647,(R Z279 u78 78)⟩,⟨Z1125,(R (R Z4962 u91 91) u120 120),Z1125,Z1125⟩,⟨Z2030,(R (R (R Z5752 u103 103) u126 126) u127 127),Z2030,Z2030⟩,⟨(R u121 Z2940 121),(R (R Z6789 u16 16) u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z493,(R (R Z4361 u91 91) u126 126),Z493,Z493⟩,⟨Z1314,(R Z5137 u127 127),Z1314,Z1314⟩,⟨Z2217,Z6010,Z2217,Z2217⟩,⟨Z3351,Z7039,Z3351,Z3351⟩⟩,⟨⟨Z719,(R (R Z4716 u120 120) u126 126),Z719,Z719⟩,⟨(R u96 Z1582 96),(R (R (R Z5323 u90 90) u91 91) u120 120),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z6302 u16 16),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3589,(R Z7223 u46 46),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3874,(R Z7463 u16 16),(R u4 Z155 4)⟩,⟨(R u68 Z1008 68),(R Z4871 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1859 68),(R Z5562 u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2756 53),Z6622,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z332 u103 103),Z4168,Z7735,(R Z332 u103 103)⟩,⟨Z1161,(R (R Z5005 u103 103) u112 112),Z1161,Z1161⟩,⟨(R u57 Z2086 57),(R (R Z5798 u112 112) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3010 57),(R Z6844 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4510 u127 127),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z5186 u127 127),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2264,(R Z6110 u16 16),Z2264,Z2264⟩,⟨Z3390,(R (R Z7078 u16 16) u46 46),Z3390,Z3390⟩⟩,⟨⟨Z752,(R (R Z4761 u78 78) u112 112),Z752,Z752⟩,⟨(R u128 (R u96 Z1650 96) 128),(R (R (R Z5372 u90 90) u103 103) u127 127),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2601,Z6358,Z2601,Z2601⟩,⟨Z3639,(R Z7294 u16 16),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z3986 u78 78) u90 90),Z7503,(R u68 Z172 68)⟩,⟨(R u117 Z1058 117),(R (R Z4893 u78 78) u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1917 117),(R Z5679 u127 127),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2817 53),Z6719,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4240 u120 120),Z7797,(R u68 Z377 68)⟩,⟨Z1182,(R (R Z5038 u112 112) u120 120),Z1182,Z1182⟩,⟨Z2145,(R (R Z5839 u112 112) u120 120),Z2145,Z2145⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z6913 u46 46),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z595,(R Z4574 u120 120),Z595,Z595⟩,⟨Z1495,(R (R Z5220 u91 91) u126 126),Z1495,Z1495⟩,⟨(R Z2342 u111 111),(R Z6174 u16 16),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3456,(R Z7133 u46 46),Z3456,Z3456⟩⟩,⟨⟨Z859,(R (R Z4790 u78 78) u90 90),Z859,Z859⟩,⟨Z1729,(R (R Z5411 u90 90) u127 127),Z1729,Z1729⟩,⟨Z2648,Z6450,Z2648,Z2648⟩,⟨Z3707,Z7357,Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3726,(R Z7384 u46 46),(R u1 Z9 1)⟩,⟨Z885,(R (R (R Z4797 u78 78) u90 90) u126 126),Z885,Z885⟩,⟨Z1740,(R Z5423 u91 91),Z1740,Z1740⟩,⟨Z2663,Z6458,Z2663,Z2663⟩⟩,⟨⟨(R u1 Z180 1),(R Z3994 u78 78),Z7520,(R u1 Z180 1)⟩,⟨(R u117 Z1069 117),(R (R (R Z4903 u78 78) u126 126) u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1946 u46 46),(R (R Z5704 u120 120) u127 127),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2822 53),(R Z6733 u16 16),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4258 u90 90),Z7821,(R u1 Z389 1)⟩,⟨(R Z1207 u32 32),(R Z5050 u127 127),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2159 u46 46),(R (R Z5846 u112 112) u127 127),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z3094 124),(R Z6933 u16 16),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z615,(R Z4594 u112 112),Z615,Z615⟩,⟨Z1500,(R Z5234 u127 127),Z1500,Z1500⟩,⟨Z2379,Z6194,Z2379,Z2379⟩,⟨Z3493,(R Z7141 u46 46),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3778,(R Z7423 u16 16),(R u65 Z28 65)⟩,⟨Z940,(R (R Z4822 u78 78) u120 120),Z940,Z940⟩,⟨Z1789,(R (R Z5489 u91 91) u112 112),Z1789,Z1789⟩,⟨(R u53 Z2721 53),(R Z6518 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z242,(R (R Z4046 u78 78) u127 127),(R Z7593 u46 46),Z242⟩,⟨Z1110,(R (R Z4937 u90 90) u91 91),Z1110,Z1110⟩,⟨Z1972,(R (R Z5731 u103 103) u127 127),Z1972,Z1972⟩,⟨(R u57 Z2929 57),Z6769,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z452,(R Z4314 u91 91),Z452,Z452⟩,⟨(R u121 Z1280 121),(R Z5088 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2185,Z5962,Z2185,Z2185⟩,⟨(R Z3183 u46 46),Z6972,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z658,(R (R Z4672 u112 112) u127 127),Z658,Z658⟩,⟨Z1565,(R (R Z5294 u112 112) u120 120),Z1565,Z1565⟩,⟨(R u47 Z2413 47),Z6262,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3566,(R Z7196 u16 16),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3830,(R Z7447 u16 16),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z980 4),(R (R (R Z4857 u78 78) u103 103) u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1831 4),(R Z5537 u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2744 117),Z6570,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z301,Z4122,(R Z7674 u46 46),Z301⟩,⟨Z1130,(R Z4972 u112 112),Z1130,Z1130⟩,⟨Z2052,(R Z5769 u112 112),Z2052,Z2052⟩,⟨(R u121 Z2945 121),Z6809,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z518,Z4374,Z518,Z518⟩,⟨Z1351,(R Z5163 u126 126),Z1351,Z1351⟩,⟨Z2235,Z6050,Z2235,Z2235⟩,⟨Z3359,Z7054,Z3359,Z3359⟩⟩,⟨⟨(R u47 Z724 47),(R (R Z4740 u78 78) u103 103),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z5332 u90 90),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6318 u16 16),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3599,(R Z7244 u46 46),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3879,(R (R Z7470 u16 16) u46 46),(R u68 Z161 68)⟩,⟨(R u68 Z1016 68),(R Z4877 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1871,(R (R Z5570 u112 112) u126 126),Z1871,Z1871⟩,⟨(R u53 Z2761 53),Z6646,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4186 u127 127),Z7748,(R u4 Z341 4)⟩,⟨Z1167,(R Z5014 u112 112),Z1167,Z1167⟩,⟨(R u121 Z2112 121),(R Z5810 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3015 57),(R Z6859 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4522 u103 103),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1450,(R Z5194 u90 90),Z1450,Z1450⟩,⟨(R u124 Z2271 124),Z6130,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3418,Z7087,Z3418,Z3418⟩⟩,⟨⟨(R Z757 u111 111),(R (R Z4769 u78 78) u91 91),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u1 Z1668 1),(R (R Z5383 u90 90) u112 112),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2609,Z6394,Z2609,Z2609⟩,⟨Z3647,(R Z7299 u16 16),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3732,(R Z7401 u16 16),(R u1 Z14 1)⟩,⟨Z897,(R (R (R Z4802 u78 78) u91 91) u103 103),Z897,Z897⟩,⟨Z1750,(R (R Z5455 u91 91) u103 103),Z1750,Z1750⟩,⟨Z2669,Z6472,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z202 65),(R Z4010 u78 78),Z7529,(R u65 Z202 65)⟩,⟨Z1084,Z4915,Z1084,Z1084⟩,⟨Z1954,(R (R Z5713 u103 103) u120 120),Z1954,Z1954⟩,⟨Z2878,Z6738,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4285 u90 90) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1216 96),(R Z5058 u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2166,(R Z5855 u126 126),Z2166,Z2166⟩,⟨(R u124 Z3098 124),(R Z6937 u16 16),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z638,(R Z4618 u127 127),Z638,Z638⟩,⟨Z1508,(R Z5260 u103 103),Z1508,Z1508⟩,⟨(R (R (R Z2400 u78 78) u112 112) u126 126),Z6210,(R (R (R Z2400 u78 78) u112 112) u126 126),(R (R (R Z2400 u78 78) u112 112) u126 126)⟩,⟨Z3500,(R Z7168 u46 46),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3787,(R Z7428 u16 16),(R u65 Z32 65)⟩,⟨Z947,(R Z4840 u78 78),Z947,Z947⟩,⟨Z1799,(R (R Z5495 u91 91) u120 120),Z1799,Z1799⟩,⟨(R u53 Z2726 53),Z6536,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z250,(R Z4058 u90 90),Z7633,Z250⟩,⟨Z1116,(R (R Z4945 u90 90) u112 112),Z1116,Z1116⟩,⟨Z1976,(R (R (R Z5737 u103 103) u112 112) u127 127),Z1976,Z1976⟩,⟨(R u121 Z2933 121),(R Z6781 u16 16),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z462,(R Z4334 u91 91),Z462,Z462⟩,⟨Z1300,(R (R Z5100 u91 91) u126 126),Z1300,Z1300⟩,⟨Z2189,Z5978,Z2189,Z2189⟩,⟨Z3319,(R Z6988 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R Z4692 u127 127),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨Z1569,(R Z5306 u127 127),Z1569,Z1569⟩,⟨(R u47 Z2417 47),Z6274,(R u47 Z2417 47),(R u47 Z2417 47)⟩,⟨Z3575,Z7204,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3841,(R Z7453 u16 16),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z987 4),(R Z4862 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1837 4),(R Z5544 u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2749 117),(R Z6588 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z306,(R Z4130 u91 91),Z7699,Z306⟩,⟨Z1135,(R Z4991 u103 103),Z1135,Z1135⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R Z5784 u120 120) u126 126),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨(R u57 Z2953 57),(R Z6825 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z532,(R Z4414 u126 126),Z532,Z532⟩,⟨Z1367,(R Z5172 u112 112),Z1367,Z1367⟩,⟨Z2239,Z6070,Z2239,Z2239⟩,⟨Z3376,(R Z7068 u16 16),Z3376,Z3376⟩⟩,⟨⟨Z734,(R (R Z4750 u78 78) u127 127),Z734,Z734⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z5339 u90 90) u127 127),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2573,(R Z6330 u16 16),Z2573,Z2573⟩,⟨Z3620,Z7252,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3883,(R Z7477 u16 16),(R u68 Z165 68)⟩,⟨(R u53 Z1030 53),(R (R Z4883 u78 78) u112 112),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u53 Z1885 53),(R (R Z5582 u120 120) u126 126),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2786 117),(R Z6658 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4206,Z7757,(R u68 Z361 68)⟩,⟨Z1175,(R Z5022 u112 112),Z1175,Z1175⟩,⟨(R u121 Z2121 121),(R (R Z5821 u112 112) u126 126),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3039 121),Z6892,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4538 u103 103) u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1471,(R (R Z5206 u90 90) u126 126),Z1471,Z1471⟩,⟨(R u124 Z2284 124),Z6142,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3425,(R Z7114 u46 46),Z3425,Z3425⟩⟩,⟨⟨Z811,(R (R Z4782 u78 78) u126 126),Z811,Z811⟩,⟨(R u65 Z1698 65),(R (R Z5393 u90 90) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,Z6414,Z2623,Z2623⟩,⟨Z3675,(R Z7305 u16 16),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,(R (R Z7407 u16 16) u46 46),(R u65 Z20 65)⟩,⟨(R Z914 u90 90),(R (R (R Z4809 u78 78) u91 91) u120 120),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1761,(R (R (R Z5463 u91 91) u103 103) u127 127),Z1761,Z1761⟩,⟨(R Z2692 u60 60),(R Z6480 u46 46),(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4022 u78 78) u112 112),Z7567,(R u65 Z212 65)⟩,⟨Z1093,(R Z4922 u91 91),Z1093,Z1093⟩,⟨Z1963,(R Z5719 u103 103),Z1963,Z1963⟩,⟨(R u57 Z2914 57),(R Z6744 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4292 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,(R Z5074 u90 90),Z1235,Z1235⟩,⟨Z2175,(R (R Z5862 u126 126) u127 127),Z2175,Z2175⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6941 u16 16),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z644,Z4629,Z644,Z644⟩,⟨Z1518,(R (R Z5264 u103 103) u120 120),Z1518,Z1518⟩,⟨(R u47 Z2405 47),(R Z6220 u46 46),(R u47 Z2405 47),(R u47 Z2405 47)⟩,⟨Z3530,(R Z7184 u46 46),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3799,(R Z7434 u16 16),(R u4 (R u1 Z37 1) 4)⟩,⟨Z966,(R (R Z4848 u78 78) u127 127),Z966,Z966⟩,⟨Z1815,(R (R (R Z5505 u91 91) u120 120) u127 127),Z1815,Z1815⟩,⟨(R u53 Z2736 53),Z6544,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z270,(R Z4080 u103 103),Z7644,Z270⟩,⟨Z1122,(R (R Z4955 u91 91) u103 103),Z1122,Z1122⟩,⟨(R u47 Z1986 47),(R (R Z5746 u103 103) u127 127),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u121 Z2937 121),(R Z6786 u16 16),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4350 u91 91),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1311,(R Z5111 u120 120),Z1311,Z1311⟩,⟨(R u47 Z2196 47),Z5998,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3333,(R Z7005 u46 46),Z3333,Z3333⟩⟩,⟨⟨Z716,(R Z4706 u127 127),Z716,Z716⟩,⟨Z1573,(R (R Z5313 u90 90) u91 91),Z1573,Z1573⟩,⟨(R u47 Z2421 47),Z6286,(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨Z3583,Z7217,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3866,(R (R Z7457 u16 16) u46 46),(R u4 Z152 4)⟩,⟨(R u68 Z1002 68),(R Z4868 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1853 68),(R Z5555 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2753,Z6610,Z2753,Z2753⟩⟩,⟨⟨Z328,Z4150,(R Z7728 u46 46),Z328⟩,⟨Z1146,(R Z5002 u103 103),Z1146,Z1146⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),(R Z5792 u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6839,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R Z544 u91 91),Z4493,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R Z1415 u32 32),(R Z5179 u120 120),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2243,(R Z6086 u46 46),Z2243,Z2243⟩,⟨Z3385,(R Z7073 u16 16),Z3385,Z3385⟩⟩,⟨⟨Z742,(R (R Z4757 u78 78) u103 103),Z742,Z742⟩,⟨(R u128 (R u96 Z1647 96) 128),(R (R (R Z5366 u90 90) u103 103) u112 112),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2585,(R Z6342 u16 16),Z2585,Z2585⟩,⟨Z3633,(R Z7261 u46 46),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z3978 u78 78),Z7491,(R u68 Z169 68)⟩,⟨(R u53 Z1043 53),(R (R (R Z4888 u78 78) u112 112) u127 127),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1905 117),(R (R Z5662 u103 103) u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2808 53),(R Z6716 u16 16),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4230,(R Z7778 u46 46),(R u68 Z371 68)⟩,⟨Z1179,(R Z5032 u120 120),Z1179,Z1179⟩,⟨(R u121 Z2128 121),(R (R Z5833 u120 120) u126 126),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u124 Z3086 124),Z6904,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4562 u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1479,(R (R Z5215 u91 91) u112 112),Z1479,Z1479⟩,⟨(R Z2320 u46 46),(R Z6156 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3441,Z7128,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4787 u78 78) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,(R (R (R Z5401 u90 90) u112 112) u126 126),Z1712,Z1712⟩,⟨Z2645,Z6430,Z2645,Z2645⟩,⟨Z3691,(R Z7349 u46 46),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3762,(R Z7414 u16 16),(R u65 Z24 65)⟩,⟨Z919,(R (R Z4815 u78 78) u103 103),Z919,Z919⟩,⟨Z1765,(R Z5476 u91 91),Z1765,Z1765⟩,⟨(R u124 Z2701 124),Z6502,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4029 u78 78),Z7582,(R u65 Z219 65)⟩,⟨Z1101,(R Z4930 u112 112),Z1101,Z1101⟩,⟨Z1967,(R (R Z5724 u103 103) u127 127),Z1967,Z1967⟩,⟨(R u57 Z2921 57),Z6754,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z436,(R (R Z4298 u90 90) u120 120),Z436,Z436⟩,⟨(R u57 Z1248 57),(R Z5082 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2180,Z5903,Z2180,Z2180⟩,⟨(R (R Z3179 u46 46) u64 64),Z6949,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z648 u78 78),(R (R Z4658 u112 112) u120 120),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R u96 Z1528 96),(R Z5284 u127 127),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u47 Z2409 47),Z6242,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3546,(R Z7192 u16 16),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3823,(R (R Z7440 u16 16) u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨Z970,(R (R (R Z4852 u78 78) u103 103) u112 112),Z970,Z970⟩,⟨(R u4 Z1822 4),(R Z5528 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2740 117),(R Z6553 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4105 u120 120),(R Z7648 u46 46),(R Z280 u78 78)⟩,⟨Z1126,(R (R Z4964 u91 91) u126 126),Z1126,Z1126⟩,⟨Z2032,(R Z5754 u112 112),Z2032,Z2032⟩,⟨(R u121 Z2941 121),(R Z6791 u16 16),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z512,(R (R Z4362 u91 91) u126 126),Z512,Z512⟩,⟨Z1344,(R (R Z5147 u103 103) u127 127),Z1344,Z1344⟩,⟨Z2223,(R Z6014 u46 46),Z2223,Z2223⟩,⟨Z3352,Z7044,Z3352,Z3352⟩⟩,⟨⟨(R u47 Z720 47),(R (R Z4718 u120 120) u127 127),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨(R u96 Z1587 96),(R (R (R Z5325 u90 90) u91 91) u126 126),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6306 u16 16),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3591,Z7225,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3875,(R (R Z7464 u16 16) u46 46),(R u4 Z156 4)⟩,⟨(R u68 Z1010 68),(R (R Z4872 u78 78) u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1860 68),(R Z5565 u127 127),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2757 53),Z6630,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z333 u103 103),Z4169,(R Z7737 u46 46),(R Z333 u103 103)⟩,⟨Z1162,(R (R Z5008 u103 103) u120 120),Z1162,Z1162⟩,⟨(R u57 Z2089 57),(R (R Z5800 u112 112) u126 126),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3011 57),Z6850,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4512 u127 127),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1420 u32 32) u60 60),(R (R Z5188 u120 120) u126 126),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R Z2265 u60 60),Z6114,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3412,(R Z7080 u16 16),Z3412,Z3412⟩⟩,⟨⟨(R Z753 u111 111),(R Z4762 u78 78),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R (R Z5375 u90 90) u112 112),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2602,Z6362,Z2602,Z2602⟩,⟨Z3641,(R Z7295 u16 16),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z3987 u78 78) u90 90),Z7510,(R u68 Z173 68)⟩,⟨(R u117 Z1059 117),(R (R Z4894 u78 78) u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1924,(R (R Z5689 u112 112) u120 120),Z1924,Z1924⟩,⟨(R u53 Z2818 53),Z6720,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4250 u127 127),Z7803,(R u68 Z378 68)⟩,⟨Z1186,(R (R Z5040 u112 112) u126 126),Z1186,Z1186⟩,⟨Z2151,(R (R Z5841 u112 112) u126 126),Z2151,Z2151⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z6917 u16 16),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨Z599,(R Z4576 u120 120),Z599,Z599⟩,⟨Z1496,(R (R Z5221 u91 91) u127 127),Z1496,Z1496⟩,⟨(R Z2344 u111 111),Z6178,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3458,Z7135,Z3458,Z3458⟩⟩,⟨⟨Z864,(R (R (R Z4792 u78 78) u90 90) u112 112),Z864,Z864⟩,⟨Z1734,(R (R (R Z5413 u90 90) u120 120) u126 126),Z1734,Z1734⟩,⟨Z2649,Z6453,Z2649,Z2649⟩,⟨Z3710,(R Z7358 u46 46),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3727,(R Z7393 u46 46),(R u1 Z11 1)⟩,⟨Z887,(R (R (R Z4798 u78 78) u90 90) u127 127),Z887,Z887⟩,⟨Z1743,(R (R Z5424 u91 91) u112 112),Z1743,Z1743⟩,⟨Z2665,Z6462,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z181 1),(R Z4002 u78 78),Z7522,(R u1 Z181 1)⟩,⟨Z1076,(R Z4905 u90 90),Z1076,Z1076⟩,⟨(R Z1948 u46 46),(R (R Z5707 u126 126) u127 127),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2845 117),Z6734,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4266 u90 90),Z7835,(R u1 Z392 1)⟩,⟨(R Z1208 u32 32),(R (R Z5052 u120 120) u126 126),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2161 u46 46),(R (R (R Z5848 u112 112) u120 120) u126 126),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u128 (R u124 Z3095 124) 128),(R Z6934 u16 16),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z620,(R Z4596 u112 112),Z620,Z620⟩,⟨Z1505,(R Z5247 u103 103),Z1505,Z1505⟩,⟨(R (R (R Z2397 u78 78) u112 112) u126 126),Z6196,(R (R (R Z2397 u78 78) u112 112) u126 126),(R (R (R Z2397 u78 78) u112 112) u126 126)⟩,⟨Z3495,Z7146,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3780,(R Z7424 u16 16),(R u65 Z29 65)⟩,⟨Z941,(R (R Z4824 u78 78) u126 126),Z941,Z941⟩,⟨Z1790,(R (R (R Z5490 u91 91) u112 112) u120 120),Z1790,Z1790⟩,⟨(R u53 Z2722 53),(R Z6520 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z243,(R (R Z4047 u78 78) u127 127),Z7599,Z243⟩,⟨Z1113,(R Z4938 u90 90),Z1113,Z1113⟩,⟨Z1973,(R (R Z5732 u103 103) u112 112),Z1973,Z1973⟩,⟨(R u121 Z2930 121),Z6770,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z453,(R Z4322 u91 91),Z453,Z453⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5091 u91 91) u103 103),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2186,Z5966,Z2186,Z2186⟩,⟨(R (R Z3184 u46 46) u64 64),Z6976,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨Z660,(R Z4678 u120 120),Z660,Z660⟩,⟨Z1566,(R (R Z5296 u112 112) u126 126),Z1566,Z1566⟩,⟨(R u47 Z2414 47),Z6266,(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3568,(R Z7197 u16 16),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3833,(R Z7448 u16 16),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z982 4),(R (R (R Z4858 u78 78) u103 103) u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1833 4),(R (R Z5538 u103 103) u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2745 117),Z6578,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z302,(R Z4126 u90 90),Z7688,Z302⟩,⟨Z1131,(R Z4975 u120 120),Z1131,Z1131⟩,⟨Z2053,(R (R Z5770 u112 112) u120 120),Z2053,Z2053⟩,⟨Z2946,Z6819,Z2946,Z2946⟩⟩,⟨⟨Z519,Z4382,Z519,Z519⟩,⟨Z1358,(R Z5164 u127 127),Z1358,Z1358⟩,⟨(R Z2236 u111 111),Z6054,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3372,Z7059,Z3372,Z3372⟩⟩,⟨⟨(R u47 Z725 47),(R Z4743 u78 78),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R u96 Z1638 96),(R (R Z5333 u90 90) u112 112),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6322 u16 16),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3601,Z7248,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3880,(R Z7472 u16 16),(R u68 Z162 68)⟩,⟨Z1018,(R (R Z4879 u78 78) u120 120),Z1018,Z1018⟩,⟨(R u53 Z1874 53),(R (R Z5571 u112 112) u127 127),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2762 53),Z6654,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4190 u90 90),Z7749,(R u4 Z346 4)⟩,⟨Z1169,(R Z5017 u120 120),Z1169,Z1169⟩,⟨(R u121 Z2115 121),(R (R Z5813 u120 120) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3024 u60 60),Z6861,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4526 u103 103) u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1459,(R (R Z5197 u90 90) u103 103),Z1459,Z1459⟩,⟨(R u124 Z2276 124),Z6132,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3420,(R Z7091 u46 46),Z3420,Z3420⟩⟩,⟨⟨(R u96 Z790 96),(R (R Z4773 u78 78) u103 103),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1680,(R (R Z5389 u90 90) u127 127),Z1680,Z1680⟩,⟨Z2610,Z6402,Z2610,Z2610⟩,⟨Z3651,(R Z7301 u16 16),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3733,(R Z7402 u16 16),(R u1 Z15 1)⟩,⟨Z903,(R (R Z4804 u78 78) u91 91),Z903,Z903⟩,⟨Z1752,(R (R Z5456 u91 91) u103 103),Z1752,Z1752⟩,⟨Z2670,Z6474,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z206 65),(R Z4014 u78 78),Z7533,(R u65 Z206 65)⟩,⟨Z1087,(R Z4919 u126 126),Z1087,Z1087⟩,⟨Z1955,(R (R Z5716 u103 103) u127 127),Z1955,Z1955⟩,⟨(R Z2880 u64 64),Z6739,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4286 u90 90) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1219 96),Z5059,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2169,(R Z5856 u127 127),Z2169,Z2169⟩,⟨(R u124 Z3102 124),(R Z6938 u16 16),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z639,(R Z4619 u127 127),Z639,Z639⟩,⟨Z1509,(R (R Z5261 u103 103) u112 112),Z1509,Z1509⟩,⟨(R u47 Z2402 47),Z6212,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3501,(R Z7173 u16 16),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3789,(R Z7429 u16 16),(R u65 Z33 65)⟩,⟨Z950,(R Z4841 u78 78),Z950,Z950⟩,⟨Z1805,(R (R Z5498 u91 91) u127 127),Z1805,Z1805⟩,⟨(R u53 Z2729 53),Z6538,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z251,(R Z4061 u91 91),(R Z7639 u46 46),Z251⟩,⟨Z1118,(R (R Z4950 u90 90) u126 126),Z1118,Z1118⟩,⟨(R u47 Z1982 47),(R (R Z5741 u103 103) u126 126),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u121 Z2934 121),(R Z6782 u16 16),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z464,(R Z4338 u91 91),Z464,Z464⟩,⟨Z1302,(R (R Z5101 u91 91) u127 127),Z1302,Z1302⟩,⟨(R u47 Z2190 47),Z5982,(R u47 Z2190 47),(R u47 Z2190 47)⟩,⟨Z3323,Z6992,Z3323,Z3323⟩⟩,⟨⟨(R Z677 u46 46),(R Z4693 u120 120),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1570,(R (R Z5308 u120 120) u126 126),Z1570,Z1570⟩,⟨(R u47 Z2418 47),Z6276,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3579,Z7205,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3854,(R Z7454 u16 16),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z989 4),(R Z4863 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1838 4),(R Z5547 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2750 117),Z6594,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z307,Z4134,(R Z7701 u46 46),Z307⟩,⟨Z1136,Z4993,Z1136,Z1136⟩,⟨(R (R Z2078 u103 103) u112 112),(R (R Z5785 u120 120) u127 127),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u57 Z2954 57),Z6829,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4418 u127 127),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1394,(R (R Z5174 u112 112) u120 120),Z1394,Z1394⟩,⟨(R Z2240 u111 111),Z6074,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3380,(R Z7070 u16 16),Z3380,Z3380⟩⟩,⟨⟨Z736,(R (R Z4752 u78 78) u90 90),Z736,Z736⟩,⟨(R u96 Z1644 96),(R (R Z5352 u90 90) u103 103),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2576,(R Z6332 u16 16),Z2576,Z2576⟩,⟨Z3625,(R Z7253 u46 46),Z3625,Z3625⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3884,(R (R Z7479 u16 16) u46 46),(R u68 Z166 68)⟩,⟨(R u53 Z1032 53),(R (R Z4884 u78 78) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1888 53),(R (R Z5583 u120 120) u127 127),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2789 117),Z6666,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4210 u103 103),(R Z7759 u46 46),(R u68 Z365 68)⟩,⟨Z1176,(R Z5027 u126 126),Z1176,Z1176⟩,⟨(R u121 Z2123 121),(R (R Z5822 u112 112) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6896,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4546 u103 103) u126 126),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1472,(R (R Z5207 u90 90) u127 127),Z1472,Z1472⟩,⟨(R Z2290 u112 112),Z6146,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3427,Z7119,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4783 u78 78) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),(R (R Z5396 u90 90) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2634,Z6418,Z2634,Z2634⟩,⟨Z3677,Z7310,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3741,(R Z7411 u16 16),(R u65 Z21 65)⟩,⟨(R Z915 u90 90),(R (R (R Z4811 u78 78) u91 91) u126 126),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1762,(R (R Z5469 u91 91) u120 120),Z1762,Z1762⟩,⟨(R u124 Z2694 124),Z6486,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4023 u78 78) u112 112),Z7568,(R u65 Z213 65)⟩,⟨Z1095,Z4923,Z1095,Z1095⟩,⟨Z1964,(R Z5720 u103 103),Z1964,Z1964⟩,⟨(R u57 Z2917 57),Z6746,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4293 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),(R (R Z5077 u90 90) u103 103),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2176,(R (R Z5865 u120 120) u127 127),Z2176,Z2176⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6942 u16 16) u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z645,(R Z4646 u127 127),Z645,Z645⟩,⟨Z1519,(R (R Z5267 u103 103) u127 127),Z1519,Z1519⟩,⟨(R u47 Z2406 47),Z6226,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3531,(R Z7189 u16 16),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3800,(R Z7435 u16 16),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z967 u91 91),(R (R Z4849 u78 78) u103 103),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1816 u103 103),(R (R (R Z5508 u91 91) u126 126) u127 127),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2737 117),Z6546,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z275 u78 78),Z4088,Z7645,(R Z275 u78 78)⟩,⟨Z1123,(R Z4957 u91 91),Z1123,Z1123⟩,⟨(R u47 Z1995 47),(R (R (R Z5748 u103 103) u120 120) u126 126),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u121 Z2938 121),(R Z6787 u16 16),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4354 u91 91) u120 120),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1312,(R Z5113 u126 126),Z1312,Z1312⟩,⟨Z2198,Z6002,Z2198,Z2198⟩,⟨Z3337,(R Z7023 u46 46),Z3337,Z3337⟩⟩,⟨⟨Z717,(R Z4708 u127 127),Z717,Z717⟩,⟨(R Z1574 u32 32),(R (R Z5319 u90 90) u91 91),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u47 Z2426 47),(R Z6294 u16 16),(R u47 Z2426 47),(R u47 Z2426 47)⟩,⟨Z3585,Z7220,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3868,(R Z7459 u16 16),(R u4 Z153 4)⟩,⟨(R u68 Z1004 68),(R (R Z4869 u78 78) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1854 68),(R Z5558 u127 127),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2754 53),(R Z6614 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z329 u103 103),(R Z4162 u112 112),Z7733,(R Z329 u103 103)⟩,⟨Z1158,(R Z5003 u103 103),Z1158,Z1158⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z5795 u127 127),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u124 (R u121 Z2975 121) 124),Z6842,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4498 u120 120),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R (R Z1417 u32 32) u60 60),(R Z5181 u126 126),(R (R Z1417 u32 32) u60 60),(R (R Z1417 u32 32) u60 60)⟩,⟨Z2255,Z6094,Z2255,Z2255⟩,⟨Z3386,(R Z7076 u16 16),Z3386,Z3386⟩⟩,⟨⟨Z743,(R Z4759 u78 78),Z743,Z743⟩,⟨(R u128 (R u96 Z1648 96) 128),(R (R (R Z5369 u90 90) u103 103) u120 120),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2598,Z6350,Z2598,Z2598⟩,⟨Z3635,(R Z7274 u46 46),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z3982 u78 78),Z7501,(R u68 Z170 68)⟩,⟨(R u117 Z1053 117),(R (R Z4890 u78 78) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1907 117),(R Z5671 u127 127),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2809 53),Z6717,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4233,(R Z7783 u46 46),(R u68 Z372 68)⟩,⟨Z1180,(R Z5035 u127 127),Z1180,Z1180⟩,⟨Z2136,(R (R Z5834 u120 120) u127 127),Z2136,Z2136⟩,⟨(R u124 Z3087 124),Z6907,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u68 Z590 68),Z4566,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1485,(R Z5216 u91 91),Z1485,Z1485⟩,⟨Z2328,Z6162,Z2328,Z2328⟩,⟨Z3446,Z7131,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4788 u78 78) u90 90) u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1718,(R (R (R Z5402 u90 90) u112 112) u127 127),Z1718,Z1718⟩,⟨Z2646,(R Z6434 u46 46),Z2646,Z2646⟩,⟨Z3692,Z7353,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R Z7418 u16 16),(R u65 Z25 65)⟩,⟨Z926,(R Z4817 u78 78),Z926,Z926⟩,⟨Z1782,(R (R Z5484 u91 91) u120 120),Z1782,Z1782⟩,⟨(R u124 Z2706 124),Z6510,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨Z225,(R (R Z4034 u78 78) u120 120),(R Z7584 u46 46),Z225⟩,⟨Z1103,(R Z4933 u120 120),Z1103,Z1103⟩,⟨Z1968,(R (R Z5725 u103 103) u112 112),Z1968,Z1968⟩,⟨(R u57 Z2922 57),Z6755,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z440,(R (R Z4300 u90 90) u120 120),Z440,Z440⟩,⟨(R u57 Z1253 57),(R (R Z5084 u90 90) u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2181,Z5923,Z2181,Z2181⟩,⟨(R Z3180 u64 64),Z6954,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4666 u112 112) u126 126),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R (R (R Z1551 u78 78) u90 90) u126 126),(R Z5285 u112 112),(R (R (R Z1551 u78 78) u90 90) u126 126),(R (R (R Z1551 u78 78) u90 90) u126 126)⟩,⟨(R u47 Z2410 47),Z6246,(R u47 Z2410 47),(R u47 Z2410 47)⟩,⟨Z3547,(R Z7193 u16 16),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3826,(R Z7442 u16 16),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z973 4),(R (R Z4853 u78 78) u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1825 4),(R Z5533 u103 103),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2741 117),(R Z6554 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z281,(R Z4114 u126 126),Z7650,Z281⟩,⟨Z1127,(R (R Z4965 u91 91) u127 127),Z1127,Z1127⟩,⟨Z2033,(R Z5760 u127 127),Z2033,Z2033⟩,⟨(R u121 Z2942 121),Z6796,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z514,(R (R Z4366 u91 91) u127 127),Z514,Z514⟩,⟨Z1346,(R Z5150 u112 112),Z1346,Z1346⟩,⟨Z2224,(R Z6016 u46 46),Z2224,Z2224⟩,⟨Z3353,Z7048,Z3353,Z3353⟩⟩,⟨⟨(R u47 Z721 47),(R (R Z4720 u120 120) u127 127),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1593,(R (R (R Z5326 u90 90) u91 91) u127 127),Z1593,Z1593⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6310 u16 16),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3593,Z7228,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3876,(R Z7466 u16 16),(R u4 Z157 4)⟩,⟨(R u68 Z1012 68),(R (R Z4874 u78 78) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1862 68),(R Z5566 u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2758 53),Z6632,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z334,(R Z4174 u120 120),Z7739,Z334⟩,⟨Z1163,(R (R Z5010 u103 103) u126 126),Z1163,Z1163⟩,⟨(R u57 Z2095 57),(R (R Z5801 u112 112) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3012 57),Z6851,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4514 u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u124 (R u96 Z1438 96) 124),(R (R Z5189 u120 120) u127 127),(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨(R Z2266 u60 60),Z6118,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3413,Z7084,Z3413,Z3413⟩⟩,⟨⟨(R Z754 u111 111),(R (R Z4764 u78 78) u120 120),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5376 u90 90),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2605,Z6366,Z2605,Z2605⟩,⟨Z3642,(R Z7296 u16 16),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z3988 u78 78) u90 90),Z7512,(R u68 Z174 68)⟩,⟨(R u117 Z1062 117),(R (R Z4897 u78 78) u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1928,(R (R Z5691 u112 112) u126 126),Z1928,Z1928⟩,⟨(R u53 Z2819 53),Z6721,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4252 u127 127),(R Z7804 u46 46),(R u68 Z379 68)⟩,⟨Z1192,(R (R Z5041 u112 112) u127 127),Z1192,Z1192⟩,⟨Z2152,(R (R Z5842 u112 112) u127 127),Z2152,Z2152⟩,⟨(R u128 (R u124 Z3091 124) 128),Z6922,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z602,(R Z4586 u127 127),Z602,Z602⟩,⟨Z1497,(R Z5228 u112 112),Z1497,Z1497⟩,⟨(R Z2345 u111 111),Z6182,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3488,Z7137,Z3488,Z3488⟩⟩,⟨⟨Z869,(R (R Z4793 u78 78) u90 90),Z869,Z869⟩,⟨Z1735,(R (R (R Z5414 u90 90) u120 120) u127 127),Z1735,Z1735⟩,⟨Z2658,Z6454,Z2658,Z2658⟩,⟨Z3712,Z7360,Z3712,Z3712⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29351 ok29351)
