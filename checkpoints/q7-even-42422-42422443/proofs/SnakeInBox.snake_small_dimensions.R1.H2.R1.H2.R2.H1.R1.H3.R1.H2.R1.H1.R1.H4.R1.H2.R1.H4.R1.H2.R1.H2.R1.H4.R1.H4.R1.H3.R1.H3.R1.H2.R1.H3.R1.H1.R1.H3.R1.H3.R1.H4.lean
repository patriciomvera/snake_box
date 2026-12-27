import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s41184 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 208914457788476) (lf 8191102044336818536462) (lf 90117)) (node (lf 10773132750418941878276) (lf 1144008871808172039) (lf 8191345257408394657840) (lf 10773132750418941878276)) (node (lf 11584834533905444192282) (lf 8855247897879028072492) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 123709622509769) (lf 8855419042361449857082) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 1253509) (lf 3244315) (lf 8191237155624174780436) (lf 1253509)) (node (lf 11745452195) (lf 918834388467810358) (lf 11745452195) (lf 11745452195)) (node (lf 1613893) (lf 9150395804158429397038) (lf 1613893) (lf 1613893)) (node (lf 15101321437) (lf 126458870415438) (lf 15101321437) (lf 15101321437))) (node (node (lf 1812111379) (lf 3293511) (lf 8117396139432208695322) (lf 1812111379)) (node (lf 62125695688721) (lf 981896877879017548) (lf 62125695688721) (lf 62125695688721)) (node (lf 44535388872717) (lf 9150404814656219037748) (lf 44535388872717) (lf 44535388872717)) (node (lf 909411) (lf 81370504495124) (lf 909411) (lf 909411))) (node (node (lf 1794203) (lf 3408249) (lf 999920069864292384) (lf 1794203)) (node (lf 1499191) (lf 1144031962022789206) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 100061195911222) (lf 1728595) (lf 1728595)) (node (lf 974899) (lf 972891875365814352) (lf 974899) (lf 974899)))) (node (node (node (lf 1204359) (lf 2089185) (lf 8117504219226196017166) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 963865983540641797) (lf 8191291218610912624696) (lf 88859811120682653817520134)) (node (lf 12685107381) (lf 1008908582655574060) (lf 12685107381) (lf 12685107381)) (node (lf 51133398212635) (lf 123158993158220) (lf 51133398212635) (lf 51133398212635))) (node (node (lf 9597722763) (lf 3309863) (lf 6789140491931134230550) (lf 9597722763)) (node (lf 90673421238059478307651596) (lf 1035927978913873974) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 98530627489893313900199942) (lf 8855274920576303972398) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15637979301) (lf 1080983764853276756) (lf 15637979301) (lf 15637979301))) (node (node (lf 10182981044251920580612) (lf 3408215) (lf 936838887815544864) (lf 10182981044251920580612)) (node (lf 16174686381) (lf 9060384846) (lf 16174686381) (lf 16174686381)) (node (lf 130306960662733) (lf 8486421107193269551156) (lf 130306960662733) (lf 130306960662733)) (node (lf 1663147) (lf 972862188551864346) (lf 1663147) (lf 1663147))) (node (node (lf 14832607387) (lf 3441023) (lf 8560226089090658467876) (lf 14832607387)) (node (lf 135802102669463) (lf 126458870415365) (lf 135802102669463) (lf 135802102669463)) (node (lf 51133264076869) (lf 8855401025763917086774) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712114357) (lf 7674521151578461880332) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1220741) (lf 3178761) (lf 972858889278324756) (lf 1220741)) (node (lf 2751782949) (lf 1144009971790233646) (lf 8191291220809935880252) (lf 2751782949)) (node (lf 17114325179) (lf 981879282807242796) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956933029609626) (lf 9371909871923351961676) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 13758734477) (lf 3473717) (lf 7674674279463350894614) (lf 13758734477)) (node (lf 8707709974640019669132) (lf 102260219002885) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436416069) (lf 1116988373153202222) (lf 5436416069) (lf 5436416069)) (node (lf 131407143297191) (lf 9371927891819419615318) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 118209782145171) (lf 3318163) (lf 1044931877552914464) (lf 118209782145171)) (node (lf 12282388643) (lf 136348502523982) (lf 12282388643) (lf 12282388643)) (node (lf 52232238784583) (lf 1008923976355463220) (lf 52232238784583) (lf 52232238784583)) (node (lf 7584211047) (lf 120952923586592) (lf 7584211047) (lf 7584211047))) (node (node (lf 14966841499) (lf 783720902088310828) (lf 8117423167627042734118) (lf 14966841499)) (node (lf 66524279119897) (lf 1080990363466727526) (lf 66524279119897) (lf 66524279119897)) (node (lf 52232641372183) (lf 9372062982216054931510) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130743) (lf 8191183108030599725068) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 598023) (lf 3326223) (lf 7231952420594004721684) (lf 598023)) (node (lf 15637749925) (lf 123157382332421) (lf 8191345265104976052286) (lf 15637749925)) (node (lf 1564861) (lf 1035951071141085228) (lf 1564861) (lf 1564861)) (node (lf 69825364451407) (lf 15033073742) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 5435957263) (lf 3522875) (lf 8117504223624242528278) (lf 5435957263)) (node (lf 97318524477583) (lf 1080966174210916410) (lf 97318524477583) (lf 97318524477583)) (node (lf 1663051) (lf 9150566940944269787182) (lf 1663051) (lf 1663051)) (node (lf 13282196226605859799080) (lf 9150666044325327929434) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 12416393367) (lf 3441003) (lf 990896377800671264) (lf 12416393367)) (node (lf 101716973740181) (lf 136348368306260) (lf 101716973740181) (lf 101716973740181)) (node (lf 62127843418129) (lf 9372062981116543303732) (lf 62127843418129) (lf 62127843418129)) (node (lf 1974385) (lf 882808887701962812) (lf 1974385) (lf 1974385))) (node (node (lf 158331889188880) (lf 963864887183458348) (lf 8191201142220318539824) (lf 158331889188880)) (node (lf 16711622837) (lf 6862972516317008347180) (lf 16711622837) (lf 16711622837)) (node (lf 135804116066455) (lf 1116994970222968890) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775325369) (lf 8560280119092047478796) (lf 136905775325369) (lf 136905775325369))))) (node (node (node (node (lf 548871) (lf 1720444884563509310) (lf 8560081961807954444302) (lf 548871)) (node (lf 11611185315) (lf 819750793317302279) (lf 7969840217733447778360) (lf 11611185315)) (node (lf 9224227824150620029082) (lf 819749695416352812) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136903762043033) (lf 1080987068354396218) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 1384593) (lf 3277089) (lf 8191345242015231868948) (lf 1384593)) (node (lf 12550758539) (lf 100064484294710) (lf 12550758539) (lf 12550758539)) (node (lf 11953832472922519257092) (lf 819750795330633774) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 123709890961617) (lf 1117019159478976590) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 10403094675) (lf 3408207) (lf 8117414153830718210074) (lf 10403094675)) (node (lf 91882494582086001678942224) (lf 123158993625164) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 100344827885064449117683724) (lf 837768492375031860) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 811051) (lf 1130517865612050452) (lf 811051) (lf 811051))) (node (node (lf 14698111115) (lf 3187075) (lf 8560036937906308562980) (lf 14698111115)) (node (lf 34638441930791) (lf 123159933149274) (lf 34638441930791) (lf 34638441930791)) (node (lf 5839151171) (lf 1035927976699084854) (lf 5839151171) (lf 5839151171)) (node (lf 1666396739890462770) (lf 1130525566756962392) (lf 1666396739890462770) (lf 1666396739890462770)))) (node (node (node (lf 1335435) (lf 1974497) (lf 6493929535256949604372) (lf 1335435)) (node (lf 127005338443943) (lf 981880385204600878) (lf 8560280143281303289912) (lf 127005338443943)) (node (lf 1548461) (lf 918828887621337132) (lf 1548461) (lf 1548461)) (node (lf 12765570287955625000986) (lf 1144026463994495052) (lf 12765570287955625000986) (lf 12765570287955625000986))) (node (node (lf 10403045515) (lf 3359023) (lf 6936723451720333836310) (lf 10403045515)) (node (lf 97318390243469) (lf 1116992772072472630) (lf 97318390243469) (lf 97318390243469)) (node (lf 127008023060679) (lf 7896125293534955274286) (lf 127008023060679) (lf 127008023060679)) (node (lf 129757942939812) (lf 131956428636244) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 810731505810817156) (lf 3211609) (lf 891803990382395424) (lf 810731505810817156)) (node (lf 1466419) (lf 119855693643854) (lf 1466419) (lf 1466419)) (node (lf 121509793800333) (lf 98961684283444) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584194637) (lf 138000520839200) (lf 7584194637) (lf 7584194637))) (node (node (lf 14832607373) (lf 94567060045829) (lf 8117360117232259432486) (lf 14832607373)) (node (lf 7010591510958326464662) (lf 131956428808304) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12544200349672429731908) (lf 8486484158687564480566) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 8121147495) (lf 855760899175350284) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 122887) (lf 3293449) (lf 7231862348601457147924) (lf 122887)) (node (lf 3288670245) (lf 819754097288069172) (lf 8560262131081817030716) (lf 3288670245)) (node (lf 1564847) (lf 1116987273641623596) (lf 1564847) (lf 1564847)) (node (lf 51133398294605) (lf 9150566957436944203852) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 9961448974183116652550) (lf 3522871) (lf 7010609507207108591638) (lf 9961448974183116652550)) (node (lf 34637904994343) (lf 963872583899070522) (lf 34637904994343) (lf 34637904994343)) (node (lf 7047094345) (lf 123156979941422) (lf 7047094345) (lf 7047094345)) (node (lf 1071984270166769830) (lf 1144037465016746070) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 1677910037) (lf 3408231) (lf 999900278654697504) (lf 1677910037)) (node (lf 6863008549520194945170) (lf 117656804573268) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232104501263) (lf 1008926175378751540) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523735143) (lf 846766896543399972) (lf 8523735143) (lf 8523735143))) (node (node (lf 14966841487) (lf 810742499852582956) (lf 8117504232420335550502) (lf 14966841487)) (node (lf 11511308765289750265880) (lf 1144040758115811430) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 103367511432038389123694614) (lf 8043699252721969889338) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781975) (lf 7674701295563557027852) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 335889) (lf 3277077) (lf 8191183112428646236180) (lf 335889)) (node (lf 8560118009301034123428) (lf 1035926879268028468) (lf 8560181070686570725444) (lf 8560118009301034123428)) (node (lf 1548465) (lf 9371981911925203976236) (lf 1548465) (lf 1548465)) (node (lf 1576329145188302926) (lf 139646433132622) (lf 1576329145188302926) (lf 1576329145188302926))) (node (node (lf 3288604689) (lf 3309887) (lf 8191345243114743496726) (lf 3288604689)) (node (lf 96218744414351) (lf 1144016568389681157) (lf 96218744414351) (lf 96218744414351)) (node (lf 6107553867) (lf 1117015864568119342) (lf 6107553867) (lf 6107553867)) (node (lf 15638257833) (lf 1117019166458445926) (lf 15638257833) (lf 15638257833))) (node (node (lf 14564139161) (lf 3408241) (lf 999906875724562464) (lf 14564139161)) (node (lf 103916265447589) (lf 139646433132551) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709085556937) (lf 8043618185729653817398) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312605488510795824) (lf 990895278759051324) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11208532131) (lf 123156846141484) (lf 8117423173124600873008) (lf 11208532131)) (node (lf 9150418326558640242840) (lf 1008901985585709100) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 9076770979996205891734) (lf 1035930175722389562) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712016089) (lf 7674521152677973508110) (lf 16712016089) (lf 16712016089))))) (node (node (node (node (lf 286739) (lf 17114718399) (lf 7010609502809062080526) (lf 286739)) (node (lf 12148088997) (lf 837765197262700590) (lf 7969849224932702535736) (lf 12148088997)) (node (lf 1548349) (lf 1008906383632285740) (lf 1548349) (lf 1548349)) (node (lf 1008925627905540248) (lf 9150620990736868098106) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 1646761) (lf 3195173) (lf 792716001010778134) (lf 1646761)) (node (lf 26941055131661) (lf 981884780365135877) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758931139) (lf 9150404811357684154414) (lf 13758931139) (lf 13758931139)) (node (lf 1013431976714764496) (lf 1144050653250650190) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 12013723795) (lf 3539279) (lf 8117504225823265783834) (lf 12013723795)) (node (lf 11879702701) (lf 1117004866700378188) (lf 11879702701) (lf 11879702701)) (node (lf 121510062301387) (lf 8855274923874838855732) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056429) (lf 137998775877654) (lf 2056429) (lf 2056429))) (node (node (lf 12550627467) (lf 3416479) (lf 7674674287159932289060) (lf 12550627467)) (node (lf 93696104730989123407855654) (lf 1080983764853276679) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430134467) (lf 981884780365381686) (lf 14430134467) (lf 14430134467)) (node (lf 2007219) (lf 6493893502061884063756) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1597603) (lf 3227907) (lf 8191029990041315360788) (lf 1597603)) (node (lf 127005875298467) (lf 123156980359214) (lf 8191210156016643063868) (lf 127005875298467)) (node (lf 69823216705591) (lf 9150503889449974857772) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610379350227) (lf 1035940071327039564) (lf 122610379350227) (lf 122610379350227))) (node (node (lf 9887652990688889487364) (lf 3178801) (lf 6789194535126662774806) (lf 9887652990688889487364)) (node (lf 130304007577741) (lf 1144014369836744758) (lf 130304007577741) (lf 130304007577741)) (node (lf 8486466154191170060422) (lf 8855355985369596788782) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731273252903) (lf 1144040757645852756) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10256777027746147745798) (lf 3342681) (lf 828759092217905184) (lf 10256777027746147745798)) (node (lf 3691405347) (lf 126450682937349) (lf 3691405347) (lf 3691405347)) (node (lf 8117504253868195217548) (lf 1116991671688085556) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315497005) (lf 104460248924192) (lf 7315497005) (lf 7315497005))) (node (node (lf 120958896783500) (lf 9060335621) (lf 7674674288259443916838) (lf 120958896783500)) (node (lf 9076653869361651826838) (lf 136354475212807) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761367) (lf 1035951071812173878) (lf 1761367) (lf 1761367)) (node (lf 8523800663) (lf 7305658327697637818380) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1171591) (lf 3244301) (lf 8560036929110215540756) (lf 1171591)) (node (lf 7046832169) (lf 98964972617780) (lf 8191237178713918963774) (lf 7046832169)) (node (lf 12819325111) (lf 8855401020266358947884) (lf 12819325111) (lf 12819325111)) (node (lf 123709890977997) (lf 1117015866581385292) (lf 123709890977997) (lf 123709890977997))) (node (node (lf 9961593105863866925062) (lf 3277113) (lf 8191210135125922136086) (lf 9961593105863866925062)) (node (lf 34637770711055) (lf 981886982408585274) (lf 34637770711055) (lf 34637770711055)) (node (lf 14564270279) (lf 8043744282121173909550) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642343) (lf 9372026971011221946454) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2214797333) (lf 3539303) (lf 972880879511109664) (lf 2214797333)) (node (lf 33538930286613) (lf 15033475156) (lf 33538930286613) (lf 33538930286613)) (node (lf 100949364644900102929465358) (lf 9371927873127721943092) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523735087) (lf 972874283179769904) (lf 8523735087) (lf 8523735087))) (node (node (lf 122058542629006) (lf 837764097616855084) (lf 8560289140584953397286) (lf 122058542629006)) (node (lf 101717107974297) (lf 1144046255204073479) (lf 101717107974297) (lf 101717107974297)) (node (lf 122610110881991) (lf 9150503897146556252218) (lf 122610110881991) (lf 122610110881991)) (node (lf 66527500640313) (lf 8191237151226128269324) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 598057) (lf 3211543) (lf 7969840197942238478356) (lf 598057)) (node (lf 3959808043) (lf 1116991672560844852) (lf 8191327255104513048646) (lf 3959808043)) (node (lf 4765294659) (lf 6862999539014284247086) (lf 4765294659) (lf 4765294659)) (node (lf 15101321431) (lf 1080981565829988430) (lf 15101321431) (lf 15101321431))) (node (node (lf 11879456911) (lf 3195205) (lf 855768595756744730) (lf 11879456911)) (node (lf 8781505959783715651750) (lf 112155421147141) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13758980235) (lf 9372062977818008420398) (lf 13758980235) (lf 13758980235)) (node (lf 16175145161) (lf 1144050659827368056) (lf 16175145161) (lf 16175145161))) (node (node (lf 50031738707979) (lf 3359091) (lf 999907975236206624) (lf 50031738707979)) (node (lf 103915996881045) (lf 123159664697430) (lf 103915996881045) (lf 103915996881045)) (node (lf 132505178579089) (lf 918834384776822838) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175177905) (lf 1130512370872401982) (lf 16175177905) (lf 16175177905))) (node (node (lf 12013854883) (lf 1035922481355735084) (lf 7674737344151785357360) (lf 12013854883)) (node (lf 33539064422427) (lf 6715425585324827770924) (lf 33539064422427) (lf 33539064422427)) (node (lf 48934106603593) (lf 8043744288718243676218) (lf 48934106603593) (lf 48934106603593)) (node (lf 9187586568371679461560) (lf 792711602964267022) (lf 9187586568371679461560) (lf 9187586568371679461560))))) (node (node (node (node (lf 1204357) (lf 17114800353) (lf 8117423154432903200782) (lf 1204357)) (node (lf 30239724216359) (lf 95662746484743) (lf 8117450199120411656248) (lf 30239724216359)) (node (lf 4094074925) (lf 837764093925867564) (lf 4094074925) (lf 4094074925)) (node (lf 1794139) (lf 9372062984415078187066) (lf 1794139) (lf 1794139))) (node (node (lf 1812045835) (lf 3162407) (lf 972859988789952534) (lf 1812045835)) (node (lf 59926672416781) (lf 123157517213750) (lf 59926672416781) (lf 59926672416781)) (node (lf 47834058006599) (lf 837765193840148526) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906709701) (lf 1117010363385823316) (lf 15906709701) (lf 15906709701))) (node (node (lf 7748434236364146507923) (lf 3375445) (lf 8191345245313766752282) (lf 7748434236364146507923)) (node (lf 11879702673) (lf 1144026464464650316) (lf 11879702673) (lf 11879702673)) (node (lf 121509793849485) (lf 918833285667848244) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958091) (lf 1130524462816133142) (lf 1958091) (lf 1958091))) (node (node (lf 12684845205) (lf 3539325) (lf 8117423166527531106340) (lf 12684845205)) (node (lf 93696104730988573316399126) (lf 1144034160575987717) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 981902380672499858) (lf 1144014369366638646) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056371) (lf 6051198665889813790732) (lf 2056371) (lf 2056371)))) (node (node (node (lf 172037) (lf 3416479) (lf 792714901499150356) (lf 172037)) (node (lf 8486322021408760414342) (lf 1080959577006932014) (lf 8117459208518689669180) (lf 8486322021408760414342)) (node (lf 1432213954964668462) (lf 123156845674540) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 121510733373595) (lf 8043744298613848326220) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 11610988683) (lf 3309873) (lf 8191147084731138834454) (lf 11610988683)) (node (lf 6936768500368374268044) (lf 918836587625283642) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 4899528773) (lf 963865983540903982) (lf 4899528773) (lf 4899528773)) (node (lf 131407277777095) (lf 1008926177660452950) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14429659287) (lf 3490139) (lf 891809487940616224) (lf 14429659287)) (node (lf 12550840499) (lf 131950321729614) (lf 12550840499) (lf 12550840499)) (node (lf 8707854109071898083468) (lf 123157382594612) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941709) (lf 138001997414432) (lf 1941709) (lf 1941709))) (node (node (lf 12819062935) (lf 119855827861509) (lf 7010609516003201613862) (lf 12819062935)) (node (lf 66524279136309) (lf 139653010145287) (lf 66524279136309) (lf 66524279136309)) (node (lf 65427317923927) (lf 9150620988537844842550) (lf 65427317923927) (lf 65427317923927)) (node (lf 7986667575) (lf 7674638245168773726220) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 57349) (lf 3162383) (lf 8117360107336654782484) (lf 57349)) (node (lf 12416524455) (lf 98965106884660) (lf 8117504245614475083838) (lf 12416524455)) (node (lf 12819292335) (lf 8486484153190006341676) (lf 12819292335) (lf 12819292335)) (node (lf 123160135155916) (lf 9372026965513663807564) (lf 123160135155916) (lf 123160135155916))) (node (node (lf 1187857) (lf 3391803) (lf 7969885235038023893014) (lf 1187857)) (node (lf 97318524510375) (lf 123157785665594) (lf 97318524510375) (lf 97318524510375)) (node (lf 15638012101) (lf 9371909855430677545006) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642281) (lf 1117015867520909402) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5972959257) (lf 3309929) (lf 882809985133166624) (lf 5972959257)) (node (lf 11363464596172608782356) (lf 126452763508820) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 62127843434573) (lf 1144037462735044660) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114718439) (lf 972878681226281016) (lf 17114718439) (lf 17114718439))) (node (node (lf 158331889188880) (lf 94566926106668) (lf 8191183127821809025072) (lf 158331889188880)) (node (lf 16711622839) (lf 1144050653250650119) (lf 16711622839) (lf 16711622839)) (node (lf 119311441649815) (lf 981886979388588090) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693419987324829752) (lf 8191291194421656813580) (lf 1693419987324829752) (lf 1693419987324829752)))) (node (node (node (lf 1253511) (lf 3326231) (lf 7969849205141493235732) (lf 1253511)) (node (lf 11745468587) (lf 1144013270459334708) (lf 8560280156475442823248) (lf 11745468587)) (node (lf 13624729795) (lf 7896017207143898185774) (lf 13624729795) (lf 13624729795)) (node (lf 17114587355) (lf 1035947767908483150) (lf 17114587355) (lf 17114587355))) (node (node (lf 14027202705) (lf 3342661) (lf 1044919782924877850) (lf 14027202705)) (node (lf 8781505959233624260750) (lf 112159246417996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1679437) (lf 819754093865517108) (lf 1679437) (lf 1679437)) (node (lf 909421) (lf 76972457984012) (lf 909421) (lf 909421))) (node (node (lf 1270064576834265098) (lf 3506547) (lf 999913472794427424) (lf 1270064576834265098)) (node (lf 9002857885867424759956) (lf 1080981567373705302) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1080978823225868432) (lf 1008918478931460150) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16174948529) (lf 1130524465500487742) (lf 16174948529) (lf 16174948529))) (node (node (lf 29140078370853) (lf 1116987274514333740) (lf 8117504237917893689392) (lf 29140078370853)) (node (lf 11584834534455804051498) (lf 810742496564248620) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 66526426865689) (lf 9150548933142830039098) (lf 66526426865689) (lf 66526426865689)) (node (lf 25502253148) (lf 999877188910317582) (lf 25502253148) (lf 25502253148)))))) (node (node (node (node (node (lf 90119) (lf 2089087) (lf 7010555459613533536270) (lf 90119)) (node (lf 99517145063587) (lf 1144008872412823596) (lf 8560289146082511536176) (lf 99517145063587)) (node (lf 103916399648923) (lf 9371756731943835041836) (lf 103916399648923) (lf 103916399648923)) (node (lf 136904298930391) (lf 9150566947541339553850) (lf 136904298930391) (lf 136904298930391))) (node (node (lf 1384581) (lf 3178785) (lf 8191246162823429537812) (lf 1384581)) (node (lf 12550791339) (lf 100064484245558) (lf 12550791339) (lf 12550791339)) (node (lf 46734412128323) (lf 6863008546213539004462) (lf 46734412128323) (lf 46734412128323)) (node (lf 123710025179345) (lf 131956428636238) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 3422724115) (lf 3342663) (lf 8191183115727181119514) (lf 3422724115)) (node (lf 62125695672361) (lf 981896874993221639) (lf 62125695672361) (lf 62125695672361)) (node (lf 51132727140365) (lf 9371765743541136310324) (lf 51132727140365) (lf 51132727140365)) (node (lf 909387) (lf 137998641659924) (lf 909387) (lf 909387))) (node (node (lf 12550627475) (lf 3424633) (lf 1044956066809085984) (lf 12550627475)) (node (lf 34638441930803) (lf 1144031961552699399) (lf 34638441930803) (lf 34638441930803)) (node (lf 5839167571) (lf 963870381587415094) (lf 5839167571) (lf 5839167571)) (node (lf 811091) (lf 990906273875329104) (lf 811091) (lf 811091)))) (node (node (node (lf 1335431) (lf 16712081633) (lf 8191291195521168441358) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 963865986695086126) (lf 8117540271112959230008) (lf 88859811120685952352403462)) (node (lf 12685107373) (lf 8855274919476792344620) (lf 12685107373) (lf 12685107373)) (node (lf 52232909905947) (lf 1035940071326990412) (lf 52232909905947) (lf 52232909905947))) (node (node (lf 10403029131) (lf 3326247) (lf 7674584207470803320854) (lf 10403029131)) (node (lf 90673421238057828838834188) (lf 1080963975053443126) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 98531217785703672605851654) (lf 9150422825756193669166) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443285669) (lf 1117012562409111636) (lf 16443285669) (lf 16443285669))) (node (node (lf 10182981059645284720644) (lf 3424599) (lf 999889283538255904) (lf 10182981059645284720644)) (node (lf 16174686377) (lf 117656670355534) (lf 16174686377) (lf 16174686377)) (node (lf 121510062301325) (lf 8855355988668131672116) (lf 121510062301325) (lf 121510062301325)) (node (lf 1126030764565676202) (lf 990876587061379098) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 12684796045) (lf 3473791) (lf 8191327236412815376420) (lf 12684796045)) (node (lf 100617327796375) (lf 126458870669414) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133264076821) (lf 9150548930943806783542) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007221) (lf 8191029985643268849676) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1351813) (lf 3211529) (lf 990873288056242196) (lf 1351813)) (node (lf 3288670247) (lf 1144009971319816199) (lf 8560226102284798001212) (lf 3288670247)) (node (lf 12819292335) (lf 123156845723692) (lf 12819292335) (lf 12819292335)) (node (lf 9224362949183415074970) (lf 1008926176989364300) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 7527046280383705464964) (lf 3522869) (lf 8117396137233185439766) (lf 7527046280383705464964)) (node (lf 8707709976289488437388) (lf 102263507550266) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5973286981) (lf 1144009971320078382) (lf 5973286981) (lf 5973286981)) (node (lf 135805189808295) (lf 1035951073959657558) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14429905047) (lf 3342687) (lf 855785088431357984) (lf 14429905047)) (node (lf 12282388627) (lf 139646903238734) (lf 12282388627) (lf 12282388627)) (node (lf 44535523106831) (lf 8855401024664405458996) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523751535) (lf 122052435230752) (lf 8523751535) (lf 8523751535))) (node (node (lf 12819030159) (lf 783720896249823239) (lf 8191210143922015158310) (lf 12819030159)) (node (lf 11511025036863824265240) (lf 1117019160351539302) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 103367511432038939215151174) (lf 918836583800078394) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114783975) (lf 7010609501709550452748) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 335877) (lf 3178773) (lf 7674674278363839266836) (lf 335877)) (node (lf 12416589993) (lf 123157382996020) (lf 8560280146579838173246) (lf 12416589993)) (node (lf 1564857) (lf 1080987067414872108) (lf 1564857) (lf 1564857)) (node (lf 69825364418639) (lf 126450682986574) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 2214731789) (lf 3162431) (lf 8191291199919214952470) (lf 2214731789)) (node (lf 131403519221927) (lf 1116994971095728186) (lf 131403519221927) (lf 131403519221927)) (node (lf 5302231115) (lf 9371927869829187059758) (lf 5302231115) (lf 5302231115)) (node (lf 16175145191) (lf 9372026973210245202010) (lf 16175145191) (lf 16175145191))) (node (node (lf 14563877015) (lf 3457387) (lf 999903577189629984) (lf 14563877015)) (node (lf 103915996995749) (lf 136348502523988) (lf 103915996995749) (lf 103915996995749)) (node (lf 12396716465226540220488) (lf 7527109351664846848054) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129454063665) (lf 891816086956720188) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1335331) (lf 981879285692973100) (lf 7305766433879904206896) (lf 1335331)) (node (lf 136901614280857) (lf 7527055302971760164908) (lf 136901614280857) (lf 136901614280857)) (node (lf 9076798002144061571270) (lf 1144016568389845050) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712114393) (lf 8560289126291302236172) (lf 16712114393) (lf 16712114393))))) (node (node (node (node (lf 155659) (lf 1720444884026638398) (lf 7305739393590442262542) (lf 155659)) (node (lf 12148056227) (lf 819750798753185838) (lf 8117414170323392626744) (lf 12148056227)) (node (lf 9224227824150619963546) (lf 819749695819005996) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136904298930377) (lf 1117015865373425722) (lf 136904298930377) (lf 136904298930377))) (node (node (lf 1646737) (lf 3293473) (lf 7674539171474529533974) (lf 1646737)) (node (lf 6862972516324592599178) (lf 100064618512438) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 11953868501719538221060) (lf 8043600166933097791534) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15101305049) (lf 1144040757645852750) (lf 15101305049) (lf 15101305049))) (node (node (lf 12013707411) (lf 3440975) (lf 7969849208440028119066) (lf 12013707411)) (node (lf 11216124826914795126800) (lf 1035940071326973957) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 100344827939109294114947084) (lf 7896044232040197341236) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 614443) (lf 1130525562193559572) (lf 614443) (lf 614443))) (node (node (lf 14698373275) (lf 3219847) (lf 6789194542823244169252) (lf 14698373275)) (node (lf 34638441930775) (lf 1035947767908483077) (lf 34638441930775) (lf 34638441930775)) (node (lf 6107586627) (lf 1080963973643878454) (lf 6107586627) (lf 6107586627)) (node (lf 2023669) (lf 999920070199853148) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1597579) (lf 139654621692128) (lf 6789077440436839301140) (lf 1597579)) (node (lf 127005875314855) (lf 981880385338818606) (lf 8560289150480558047288) (lf 127005875314855)) (node (lf 12685058221) (lf 8043699245025388494892) (lf 12685058221) (lf 12685058221)) (node (lf 12765570287955624935450) (lf 963882476215369804) (lf 12765570287955624935450) (lf 12765570287955624935450))) (node (node (lf 11476787339) (lf 3440943) (lf 7305658333195195957270) (lf 11476787339)) (node (lf 130304007577765) (lf 1116992771199516679) (lf 130304007577765) (lf 130304007577765)) (node (lf 127008023044291) (lf 8043699246124900122670) (lf 127008023044291) (lf 127008023044291)) (node (lf 134155989450916) (lf 136354475212884) (lf 134155989450916) (lf 134155989450916))) (node (node (lf 1237015) (lf 3227993) (lf 936839987327189024) (lf 1237015)) (node (lf 3691421747) (lf 119855827861582) (lf 3691421747) (lf 3691421747)) (node (lf 130305886822541) (lf 123157382545460) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194605) (lf 101161713991712) (lf 7584194605) (lf 7584194605))) (node (node (lf 103364428988556) (lf 98965106622469) (lf 8191147093527231856678) (lf 103364428988556)) (node (lf 9076653869361651925158) (lf 131956428824688) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12544200349672429731860) (lf 8855419040162426601526) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 8121147479) (lf 936825693675978764) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 188423) (lf 3326217) (lf 8117306064141126238228) (lf 188423)) (node (lf 3825541157) (lf 837768490630152197) (lf 8191345264005464424508) (lf 3825541157)) (node (lf 17114325167) (lf 1144008871808499756) (lf 17114325167) (lf 17114325167)) (node (lf 6241869909) (lf 9371927886321861476428) (lf 6241869909) (lf 6241869909))) (node (node (lf 9961593089371192508422) (lf 3178809) (lf 8117414151631694954518) (lf 9961593089371192508422)) (node (lf 26941189316623) (lf 981886979388424197) (lf 26941189316623) (lf 26941189316623)) (node (lf 7047159881) (lf 1080959575597416494) (lf 7047159881) (lf 7047159881)) (node (lf 1108013067185733798) (lf 9150621006130030886998) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 2214797335) (lf 3424615) (lf 1044936275599491104) (lf 2214797335)) (node (lf 1482805) (lf 119855693643860) (lf 1482805) (lf 1482805)) (node (lf 100949364644900102929465414) (lf 8486484157588052852788) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449927759) (lf 846767996055027750) (lf 7449927759) (lf 7449927759))) (node (node (lf 104463940632718) (lf 819749699107340332) (lf 8191291208715307974694) (lf 104463940632718)) (node (lf 11511308765289616048152) (lf 1117024657909678192) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122610110882003) (lf 1008918479199895610) (lf 122610110882003) (lf 122610110882003)) (node (lf 16577781943) (lf 8117423153333391573004) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 598033) (lf 3293461) (lf 8560117993903508357140) (lf 598033)) (node (lf 1400875) (lf 1035926879402246196) (lf 8191291225207982391364) (lf 1400875)) (node (lf 1515697) (lf 9150666019036560490540) (lf 1515697) (lf 1515697)) (node (lf 1576329145188270158) (lf 981902372551442510) (lf 1576329145188270158) (lf 1576329145188270158))) (node (node (lf 5436088337) (lf 3350935) (lf 8560280124589605617686) (lf 5436088337)) (node (lf 105015105872015) (lf 1144016568860000314) (lf 105015105872015) (lf 105015105872015)) (node (lf 5302214667) (lf 1144037462332391470) (lf 5302214667) (lf 5302214667)) (node (lf 136905372803303) (lf 1144040764222718054) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 972878684850667668) (lf 3441009) (lf 1044942872669356064) (lf 972878684850667668)) (node (lf 101716973625493) (lf 139647037456468) (lf 101716973625493) (lf 101716973625493)) (node (lf 132505178579145) (lf 1008908583326662710) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192074449) (lf 999902478013808700) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11476967587) (lf 1035922479140667397) (lf 8191210149419573297200) (lf 11476967587)) (node (lf 1531963) (lf 8855220876281263800364) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061472918) (lf 1080966172667183162) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712016057) (lf 7969669057857863204878) (lf 16712016057) (lf 16712016057))))) (node (node (node (node (lf 548899) (lf 17114587327) (lf 8117414147233648443406) (lf 548899)) (node (lf 12148121765) (lf 918829990421299246) (lf 8117423177522647384120) (lf 12148121765)) (node (lf 33539064504365) (lf 8855256905078282829868) (lf 33539064504365) (lf 33539064504365)) (node (lf 1117015867454570648) (lf 9371981919621785370682) (lf 1117015867454570648) (lf 1117015867454570648))) (node (node (lf 7379454317793767374980) (lf 3227941) (lf 828744798566613014) (lf 7379454317793767374980)) (node (lf 33538393350181) (lf 981884783251111990) (lf 33538393350181) (lf 33538393350181)) (node (lf 13758963909) (lf 9371765740242601426990) (lf 13758963909) (lf 13758963909)) (node (lf 843875) (lf 981902372551442516) (lf 843875) (lf 843875))) (node (node (lf 14161207443) (lf 3244369) (lf 8560226083593100328986) (lf 14161207443)) (node (lf 97318524526737) (lf 1117004865827602439) (lf 97318524526737) (lf 97318524526737)) (node (lf 114912724082829) (lf 9150422829054728552500) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941707) (lf 1130500273559961622) (lf 1941707) (lf 1941707))) (node (node (lf 14698111115) (lf 3441021) (lf 8560118002699601379364) (lf 14698111115)) (node (lf 93696104730989123407855638) (lf 1080983766396960858) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134419) (lf 123157516812342) (lf 14430134419) (lf 14430134419)) (node (lf 2056439) (lf 6936615359831718608908) (lf 2056439) (lf 2056439)))) (node (node (node (lf 7158066364012550996100) (lf 3260675) (lf 8559964871516177481748) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 1035923578652311557) (lf 7969876248729490063420) (lf 127005875364007)) (node (lf 69823216705583) (lf 9371864818334892130348) (lf 69823216705583) (lf 69823216705583)) (node (lf 122610379350219) (lf 1080976068271833164) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 9887797105876965343236) (lf 3211569) (lf 7305703369191469744150) (lf 9887797105876965343236)) (node (lf 103915460010125) (lf 1144014369366392839) (lf 103915460010125) (lf 103915460010125)) (node (lf 1035945575462789254) (lf 9150503890549486485550) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 108203214782563847118798918) (lf 1117024657037197396) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 84023517546404981246148614) (lf 3359067) (lf 846773490995822624) (lf 84023517546404981246148614)) (node (lf 3959840803) (lf 126452763508814) (lf 3959840803) (lf 3959840803)) (node (lf 8707800064226900869260) (lf 1144013269854961716) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1974509) (lf 138001460477984) (lf 1974509) (lf 1974509))) (node (node (lf 990895282450497676) (lf 8926117895) (lf 8117396146029278461990) (lf 990895282450497676)) (node (lf 9076653868811560468630) (lf 136354475335800) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232775721043) (lf 1080987068085960758) (lf 52232775721043) (lf 52232775721043)) (node (lf 8523800631) (lf 8191102043237306908684) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1237127) (lf 3260685) (lf 6789194534027151147028) (lf 1237127)) (node (lf 7046897705) (lf 98961684070405) (lf 7674737351848366751806) (lf 7046897705)) (node (lf 140200551866551) (lf 9150548925446248644652) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101305051) (lf 1144037464345657420) (lf 15101305051) (lf 15101305051))) (node (node (lf 11745239183) (lf 3309881) (lf 7305793441184017317910) (lf 11745239183)) (node (lf 91277957943850287122169894) (lf 123157785034757) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15638012103) (lf 1008923975952810030) (lf 15638012103) (lf 15638012103)) (node (lf 62129454243913) (lf 9372062999808240975958) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 3825410069) (lf 3211625) (lf 990895278289027104) (lf 3825410069)) (node (lf 31339638464533) (lf 15033073671) (lf 31339638464533) (lf 31339638464533)) (node (lf 100949364644899552838074382) (lf 1035951071677956148) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449731119) (lf 1130525564072607792) (lf 7449731119) (lf 7449731119))) (node (node (lf 122058542596238) (lf 837764092583575559) (lf 6936804530807277813808) (lf 122058542596238)) (node (lf 136901614297269) (lf 1144046255808168048) (lf 136901614297269) (lf 136901614297269)) (node (lf 135804653084887) (lf 9371864826031473524794) (lf 135804653084887) (lf 135804653084887)) (node (lf 1693419988264484952) (lf 8560172032700990390284) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 79791760605869320014184452) (lf 3227927) (lf 8117414150532183326740) (lf 79791760605869320014184452)) (node (lf 3154468875) (lf 1116991672695062580) (lf 8191345269503022563398) (lf 3154468875)) (node (lf 13356277955) (lf 7527082325669036064814) (lf 13356277955) (lf 13356277955)) (node (lf 17114603743) (lf 1117010363385823310) (lf 17114603743) (lf 17114603743))) (node (node (lf 14026940559) (lf 3227973) (lf 936833390257373210) (lf 14026940559)) (node (lf 8781442908838841073806) (lf 112159112151116) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698504387) (lf 6863008549512073887796) (lf 14698504387) (lf 14698504387)) (node (lf 16712016073) (lf 9372063008604333998182) (lf 16712016073) (lf 16712016073))) (node (node (lf 1270046982567772170) (lf 3391859) (lf 1044943972181000224) (lf 1270046982567772170)) (node (lf 134702322458773) (lf 123159664713814) (lf 134702322458773) (lf 134702322458773)) (node (lf 132506252353681) (lf 918834385179476022) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175145169) (lf 1130517868430622782) (lf 16175145169) (lf 16175145169))) (node (node (lf 12013887651) (lf 1080958477495304236) (lf 8117459201921619902512) (lf 12013887651)) (node (lf 34638576115755) (lf 6862999537914772619308) (lf 34638576115755) (lf 34638576115755)) (node (lf 66526426882133) (lf 1008923976758116410) (lf 66526426882133) (lf 66526426882133)) (node (lf 2089211) (lf 855761998686978062) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1335429) (lf 2089209) (lf 8191210130727875624974) (lf 1335429)) (node (lf 56628540203047) (lf 95666571952174) (lf 8191237175415384080440) (lf 56628540203047)) (node (lf 12685107381) (lf 837764094328520748) (lf 12685107381) (lf 12685107381)) (node (lf 52233044189267) (lf 112155823816780) (lf 52233044189267) (lf 52233044189267))) (node (node (lf 2885787659) (lf 3211559) (lf 990874387567869974) (lf 2885787659)) (node (lf 33538124849165) (lf 123157517230134) (lf 33538124849165) (lf 33538124849165)) (node (lf 56630151028807) (lf 7896044228741662457902) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906709669) (lf 1144031961552699476) (lf 15906709669) (lf 15906709669))) (node (node (lf 1220629) (lf 3424597) (lf 8560289133987883630618) (lf 1220629)) (node (lf 16174686383) (lf 1144026463994478599) (lf 16174686383) (lf 16174686383)) (node (lf 121510062301381) (lf 7896125296833490157620) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958059) (lf 1130525562327777302) (lf 1958059) (lf 1958059))) (node (node (lf 14832328853) (lf 3359103) (lf 8191210142822503530532) (lf 14832328853)) (node (lf 101717107957911) (lf 1144034161046044762) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133264076883) (lf 8043744286519220420662) (lf 51133264076883) (lf 51133264076883)) (node (lf 1728691) (lf 6493920523659648335884) (lf 1728691) (lf 1728691)))) (node (node (node (lf 303109) (lf 3514795) (lf 828743699054985236) (lf 303109)) (node (lf 8486322024707362447494) (lf 1080959575597105159) (lf 8191246184813662093372) (lf 8486322024707362447494)) (node (lf 12819325111) (lf 1116987273641574444) (lf 12819325111) (lf 12819325111)) (node (lf 122610245066907) (lf 1008923977966075980) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 13758472331) (lf 3326257) (lf 8560081966206000955414) (lf 13758472331)) (node (lf 8707709976289488486564) (lf 102263507501114) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436416071) (lf 981880382318821422) (lf 5436416071) (lf 5436416071)) (node (lf 131407277777063) (lf 8486484176279750525014) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 118209782161559) (lf 3539291) (lf 936845484885409824) (lf 118209782161559)) (node (lf 12148170915) (lf 131948912164871) (lf 12148170915) (lf 12148170915)) (node (lf 44535523139655) (lf 1080962874132299828) (lf 44535523139655) (lf 44535523139655)) (node (lf 1941677) (lf 114355853721632) (lf 1941677) (lf 1941677))) (node (node (lf 14966546583) (lf 126452897726469) (lf 8117414160427787976742) (lf 14966546583)) (node (lf 66524279136297) (lf 139653010219134) (lf 66524279136297) (lf 66524279136297)) (node (lf 52232775720983) (lf 9371981917422762115126) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114800375) (lf 8117360102938608271372) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 139271) (lf 3211535) (lf 8191147083631627206676) (lf 139271)) (node (lf 15637749927) (lf 963869285229969460) (lf 8191291221909447508030) (lf 15637749927)) (node (lf 140200551833775) (lf 8855419034664868462636) (lf 140200551833775) (lf 140200551833775)) (node (lf 1826911) (lf 9372062994310682837068) (lf 1826911) (lf 1826911))) (node (node (lf 1140973581) (lf 3440955) (lf 8191246163922941165590) (lf 1140973581)) (node (lf 105015240155307) (lf 1035930177937129530) (lf 105015240155307) (lf 105015240155307)) (node (lf 14564335817) (lf 1008926174976098350) (lf 14564335817) (lf 14564335817)) (node (lf 13282160193960348811304) (lf 1144037465285181530) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 5973155865) (lf 3342697) (lf 891817184522125344) (lf 5973155865)) (node (lf 11363446580124630417428) (lf 126452897726548) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 62127843434569) (lf 9371981916323250487348) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040911023) (lf 990893079735795768) (lf 16040911023) (lf 16040911023))) (node (node (lf 19327623192) (lf 94563637493765) (lf 8560118009296671146032) (lf 19327623192)) (node (lf 136901614297241) (lf 1144050653854679160) (lf 136901614297241) (lf 136901614297241)) (node (lf 135804250415255) (lf 123157785198650) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130777) (lf 8560226075896518934540) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 1384583) (lf 3375385) (lf 8117423157731438084116) (lf 1384583)) (node (lf 11611234467) (lf 837769595174993974) (lf 8191345279398627213400) (lf 11611234467)) (node (lf 14161600707) (lf 8043591159733843034158) (lf 14161600707) (lf 14161600707)) (node (lf 17114587351) (lf 1080983764853276750) (lf 17114587351) (lf 17114587351))) (node (node (lf 936845489248256140) (lf 3162439) (lf 8191093043734633545754) (lf 936845489248256140)) (node (lf 1450033) (lf 963882479369502796) (lf 1450033) (lf 1450033)) (node (lf 51132727140427) (lf 7896026217641687826484) (lf 51132727140427) (lf 51132727140427)) (node (lf 893027) (lf 846753702403866636) (lf 893027) (lf 893027))) (node (node (lf 1269907) (lf 3539315) (lf 1044949469739221024) (lf 1269907)) (node (lf 9002839869819446395028) (lf 1117010363385823237) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1080987069898653840) (lf 8855355989767643299894) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8892402629997261095088) (lf 1130524465903140932) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 88253503491431971867082756) (lf 1116987273641295879) (lf 8560226095687728234544) (lf 88253503491431971867082756)) (node (lf 11584834534455804051482) (lf 7896017206044386557996) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 12691760790363645214744) (lf 9371909862027747311674) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 25502253116) (lf 1044913185855111182) (lf 25502253116) (lf 25502253116)))))) (node (node (node (node (node (lf 155655) (lf 1720444884563640414) (lf 7674638246268285353998) (lf 155655)) (node (lf 11342749859) (lf 810743599364210734) (lf 7010609525898806263864) (lf 11342749859)) (node (lf 102816351084699) (lf 6863008545114027376684) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709622509721) (lf 9371927876426256826426) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 1646725) (lf 3211553) (lf 8560226080294565445652) (lf 1646725)) (node (lf 11745452171) (lf 100060793061383) (lf 11745452171) (lf 11745452171)) (node (lf 46734412161093) (lf 7527091332868290822190) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321433) (lf 136354475212878) (lf 15101321433) (lf 15101321433))) (node (node (lf 1812127763) (lf 3457357) (lf 7010609509406131847194) (lf 1812127763)) (node (lf 62125695672337) (lf 981896878013235276) (lf 62125695672337) (lf 62125695672337)) (node (lf 51132458639373) (lf 7527109350565335220276) (lf 51132458639373) (lf 51132458639373)) (node (lf 909355) (lf 1130500273425743892) (lf 909355) (lf 909355))) (node (node (lf 14698111123) (lf 3449251) (lf 1044957166320730144) (lf 14698111123)) (node (lf 31339772796967) (lf 1144031962157006934) (lf 31339772796967) (lf 31339772796967)) (node (lf 6107603027) (lf 981884780365332534) (lf 6107603027) (lf 6107603027)) (node (lf 811059) (lf 1130524466708447312) (lf 811059) (lf 811059)))) (node (node (node (lf 1597575) (lf 2040049) (lf 8191345238716696985614) (lf 1597575)) (node (lf 96218610196643) (lf 963865983540641799) (lf 8191327247407931654200) (lf 96218610196643)) (node (lf 12685058221) (lf 9150422824656682041388) (lf 12685058221) (lf 12685058221)) (node (lf 50033349713947) (lf 1080976068271784012) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 11476770955) (lf 3457325) (lf 8191093041535610290198) (lf 11476770955)) (node (lf 97318390292645) (lf 1080963973643681799) (lf 97318390292645) (lf 97318390292645)) (node (lf 98531217821732469624815622) (lf 9371783754641110941742) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 134156258181316) (lf 1144034160575987796) (lf 134156258181316) (lf 134156258181316))) (node (node (lf 12147925139) (lf 3490135) (lf 1044925280483049504) (lf 12147925139)) (node (lf 16174686353) (lf 117653516173319) (lf 16174686353) (lf 16174686353)) (node (lf 130306155323533) (lf 9150503893848021368884) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941613) (lf 1130525562596212762) (lf 1941613) (lf 1941613))) (node (node (lf 14832279693) (lf 3506559) (lf 8191345250811324891172) (lf 14832279693)) (node (lf 105015642742935) (lf 126458870415367) (lf 105015642742935) (lf 105015642742935)) (node (lf 48933972254741) (lf 9371909859828724056118) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 8191048000041778364428) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1613957) (lf 3227913) (lf 1044916484389994516) (lf 1613957)) (node (lf 3825541159) (lf 1144009971924451374) (lf 8117540273311982485564) (lf 3825541159)) (node (lf 1564855) (lf 1035922479140995116) (lf 1564855) (lf 1564855)) (node (lf 9224371956382669815962) (lf 8486484170782192386124) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 1171471) (lf 3424567) (lf 8191183113528157863958) (lf 1171471)) (node (lf 1433647) (lf 102263641767994) (lf 1433647) (lf 1433647)) (node (lf 7047028805) (lf 963865983540953134) (lf 7047028805) (lf 7047028805)) (node (lf 1108016365787996358) (lf 1080987070233444438) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 7896026202252887867526) (lf 3514795) (lf 936849882931986464) (lf 7896026202252887867526)) (node (lf 12550824099) (lf 139647037456462) (lf 12550824099) (lf 12550824099)) (node (lf 52232238784527) (lf 9150548929844295155764) (lf 52232238784527) (lf 52232238784527)) (node (lf 7584211023) (lf 138003608223776) (lf 7584211023) (lf 7584211023))) (node (node (lf 14966513807) (lf 783720902222528556) (lf 8191237165519779430438) (lf 14966513807)) (node (lf 11511308765289750364184) (lf 1117019160485757030) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 103367511432038939215151126) (lf 918836584202731578) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783959) (lf 8117414146134136815628) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 598021) (lf 3195157) (lf 7969822183543728963604) (lf 598021)) (node (lf 15637815465) (lf 123157383012404) (lf 8560289153779092930622) (lf 15637815465)) (node (lf 1564849) (lf 1117015864433901612) (lf 1564849) (lf 1564849)) (node (lf 1576312102422495310) (lf 131948912214094) (lf 1576312102422495310) (lf 1576312102422495310))) (node (node (lf 3288473613) (lf 3211583) (lf 8560226081394077073430) (lf 3288473613)) (node (lf 105015240155279) (lf 1116994970222804999) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107537483) (lf 1035951071275302958) (lf 6107537483) (lf 6107537483)) (node (lf 16712016103) (lf 9372063002007264231514) (lf 16712016103) (lf 16712016103))) (node (node (lf 12416393365) (lf 3285391) (lf 1044939574134423584) (lf 12416393365)) (node (lf 103915996995733) (lf 139646433132549) (lf 103915996995733) (lf 103915996995733)) (node (lf 12396576851988690042896) (lf 837769591484006454) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 13577312605488510992464) (lf 936852083230507068) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2617548835) (lf 981879285827190828) (lf 7674701315354766327856) (lf 2617548835)) (node (lf 16711622825) (lf 783720898397323308) (lf 16711622825) (lf 16711622825)) (node (lf 8191327264458147414166) (lf 981886979388637242) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712114361) (lf 6493920524759159963662) (lf 16712114361) (lf 16712114361))))) (node (node (node (node (lf 286731) (lf 14093884494345342271550) (lf 7674674275065304383502) (lf 286731)) (node (lf 99517413531813) (lf 837765197128482862) (lf 8191201146618365050936) (lf 99517413531813)) (node (lf 9224218816401005428890) (lf 7896026213243641315372) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 136904298930329) (lf 1144037463137697850) (lf 136904298930329) (lf 136904298930329))) (node (node (lf 1384601) (lf 3326241) (lf 8191048005539336503318) (lf 1384601)) (node (lf 1417261) (lf 963870384741597238) (lf 1417261) (lf 1417261)) (node (lf 11953868503918762827780) (lf 1008906383766503470) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 15101305041) (lf 1117024657037197390) (lf 15101305041) (lf 15101305041))) (node (node (lf 14161191059) (lf 3457359) (lf 8191210137324945391642) (lf 14161191059)) (node (lf 11216124826914795094032) (lf 1080976069681348684) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 100344827939107644646129676) (lf 8043618184630142189620) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13355938164704931299370) (lf 1130531059751780372) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 12550627475) (lf 3375485) (lf 8560081973902582349860) (lf 12550627475)) (node (lf 31339772698647) (lf 1035947770123173978) (lf 31339772698647) (lf 31339772698647)) (node (lf 6107586579) (lf 1116992771199713334) (lf 6107586579) (lf 6107586579)) (node (lf 2056437) (lf 1130531064583618652) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1335443) (lf 3162371) (lf 7674521155976508391444) (lf 1335443)) (node (lf 100617059360931) (lf 123156980342830) (lf 7969849227131725791292) (lf 100617059360931)) (node (lf 1564735) (lf 1008918478260371500) (lf 1564735) (lf 1564735)) (node (lf 12765561280206010400794) (lf 981896874993287244) (lf 12765561280206010400794) (lf 12765561280206010400794))) (node (node (lf 13624270987) (lf 3457327) (lf 7674593214670058078230) (lf 13624270987)) (node (lf 103915728511117) (lf 1116992772206690358) (lf 103915728511117) (lf 103915728511117)) (node (lf 963880284776317062) (lf 1008918478394589230) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 134156257886372) (lf 139653010145364) (lf 134156257886372) (lf 134156257886372))) (node (node (lf 47832446984211) (lf 3277145) (lf 999890383049900064) (lf 47832446984211)) (node (lf 3959857203) (lf 15033475150) (lf 3959857203) (lf 3959857203)) (node (lf 130306960629901) (lf 1035926877187457076) (lf 130306960629901) (lf 130306960629901)) (node (lf 893005) (lf 138001057775648) (lf 893005) (lf 893005))) (node (node (lf 120956615032972) (lf 100064484048903) (lf 8560081975002093977638) (lf 120956615032972)) (node (lf 9076653869361651925142) (lf 136354475212805) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12544182333624451366932) (lf 9150566945342316298294) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8121147447) (lf 990868890009731084) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 319495) (lf 3178765) (lf 8191093040436098662420) (lf 319495)) (node (lf 7046766629) (lf 837768495663366196) (lf 8560280145480326545468) (lf 7046766629)) (node (lf 2089151) (lf 8043744281021662281772) (lf 2089151) (lf 2089151)) (node (lf 6241869901) (lf 1035951073288568908) (lf 6241869901) (lf 6241869901))) (node (node (lf 81605370723237347941498886) (lf 3211577) (lf 8191201127926667378710) (lf 81605370723237347941498886)) (node (lf 34637904994319) (lf 981886982274367546) (lf 34637904994319) (lf 34637904994319)) (node (lf 13490512069) (lf 1116988373153251374) (lf 13490512069) (lf 13490512069)) (node (lf 1108016365720617126) (lf 9371981935014948159574) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 3825410071) (lf 3457383) (lf 855787287454646304) (lf 3825410071)) (node (lf 31339638579221) (lf 119855827861588) (lf 31339638579221) (lf 31339638579221)) (node (lf 100948774286038799349235726) (lf 8855419039062914973748) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449927727) (lf 1130525563401519142) (lf 7449927727) (lf 7449927727))) (node (node (lf 122056126677134) (lf 819749699241558060) (lf 8191327237512327004198) (lf 122056126677134)) (node (lf 12416639157) (lf 1117024658043895920) (lf 12416639157) (lf 12416639157)) (node (lf 119311441748167) (lf 8486421110491804434490) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577650871) (lf 8191210129628363997196) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 335897) (lf 3326229) (lf 7010609506107596963860) (lf 335897)) (node (lf 3154485291) (lf 1080962875541815348) (lf 8191345268403510935620) (lf 3154485291)) (node (lf 104466222612656) (lf 9372026947921477763116) (lf 104466222612656) (lf 104466222612656)) (node (lf 123710025195735) (lf 123159664312398) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 5436219409) (lf 3547567) (lf 8560289131788860375062) (lf 5436219409)) (node (lf 131403384938639) (lf 1144016568389681159) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758980291) (lf 9150666020136072118318) (lf 13758980291) (lf 13758980291)) (node (lf 136904835915945) (lf 1117024664016584816) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1269787) (lf 3457393) (lf 936857579513495584) (lf 1269787)) (node (lf 134702591025317) (lf 981902375437156438) (lf 134702591025317) (lf 134702591025317)) (node (lf 132506252353741) (lf 9150422830154240180278) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194321) (lf 1130525564877914172) (lf 16175194321) (lf 16175194321))) (node (node (lf 12013838499) (lf 1035922481221517356) (lf 8560145030894435418160) (lf 12013838499)) (node (lf 34638710399027) (lf 9150368781461153497132) (lf 34638710399027) (lf 34638710399027)) (node (lf 9076798001593970114710) (lf 1116994970223018042) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16711884985) (lf 8191029986742780477454) (lf 16711884985) (lf 16711884985))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9408965512754617893054) (lf 7305766415188206534670) (lf 77978150488493595035746308)) (node (lf 6641602578041397330052) (lf 918829986595848199) (lf 8191210153817619808312) (lf 6641602578041397330052)) (node (lf 4094124085) (lf 9371765739143089799212) (lf 4094124085) (lf 4094124085)) (node (lf 1117012018962432152) (lf 9150666026733141884986) (lf 1117012018962432152) (lf 1117012018962432152))) (node (node (lf 1138699) (lf 3260709) (lf 855766396733489174) (lf 1138699)) (node (lf 26941055082509) (lf 981884780365135879) (lf 26941055082509) (lf 26941055082509)) (node (lf 918844288368394372) (lf 7527109347266800336942) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 811075) (lf 123159664312404) (lf 811075) (lf 811075))) (node (node (lf 12013756563) (lf 3260753) (lf 8117540254620284813338) (lf 12013756563)) (node (lf 132503030849709) (lf 1117004866834595916) (lf 132503030849709) (lf 132503030849709)) (node (lf 121509793849541) (lf 9371783757939645825076) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941675) (lf 846759199962005526) (lf 1941675) (lf 1941675))) (node (node (lf 14698373275) (lf 3473789) (lf 7010609514903689986084) (lf 14698373275)) (node (lf 93696104703966975552176150) (lf 1117012563281772634) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14698569923) (lf 1080963973643927606) (lf 14698569923) (lf 14698569923)) (node (lf 2023635) (lf 7674485122781442850828) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1089541) (lf 3293443) (lf 7674539170375017906196) (lf 1089541)) (node (lf 6715398561535624495238) (lf 1035923580733145134) (lf 8117450201319434911804) (lf 6715398561535624495238)) (node (lf 69823216672815) (lf 94563637772332) (lf 69823216672815) (lf 69823216672815)) (node (lf 122610379350171) (lf 1117004865827668044) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 81000834017446539126980612) (lf 3244337) (lf 7674638250666331865110) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 1144014369970962486) (lf 130303739076749) (lf 130303739076749)) (node (lf 1035945575395639430) (lf 9371864819434403758126) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108203214782563847118798886) (lf 1144046255204073556) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10256777044238889312262) (lf 3391835) (lf 855780690384781344) (lf 10256777044238889312262)) (node (lf 3959840787) (lf 126450682937351) (lf 3959840787) (lf 3959840787)) (node (lf 8707854109071898132620) (lf 963869282075836468) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175177933) (lf 107758783856672) (lf 16175177933) (lf 16175177933))) (node (node (lf 120958896734348) (lf 9060384773) (lf 8191183122324250886182) (lf 120958896734348)) (node (lf 1515577) (lf 139653010145285) (lf 1515577) (lf 1515577)) (node (lf 48934106587207) (lf 1117015865104990262) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986798679) (lf 7010555458514021908492) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1368199) (lf 3293453) (lf 7010555462912068419604) (lf 1368199)) (node (lf 11342766245) (lf 98964972666932) (lf 8117459209618201296958) (lf 11342766245)) (node (lf 12819325103) (lf 9371909854331165917228) (lf 12819325103) (lf 12819325103)) (node (lf 14832853197) (lf 9150621000632472748108) (lf 14832853197) (lf 14832853197))) (node (node (lf 11745222795) (lf 3326265) (lf 8191237156723686408214) (lf 11745222795)) (node (lf 91277957943850287122169870) (lf 123157785649210) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027399365) (lf 8855401021365870575662) (lf 14027399365) (lf 14027399365)) (node (lf 66527500755017) (lf 1035951074228093018) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5972893717) (lf 3228009) (lf 999902477677985824) (lf 5972893717)) (node (lf 33538661720085) (lf 15033491540) (lf 33538661720085) (lf 33538661720085)) (node (lf 1712209) (lf 1080987067951743028) (lf 1712209) (lf 1712209)) (node (lf 16175194343) (lf 846777891659677752) (lf 16175194343) (lf 16175194343))) (node (node (lf 999903581216882830) (lf 918828890909671468) (lf 7674674293757002055728) (lf 999903581216882830)) (node (lf 12416639145) (lf 1144050653250650117) (lf 12416639145) (lf 12416639145)) (node (lf 122610110881943) (lf 102260219166778) (lf 122610110881943) (lf 122610110881943)) (node (lf 1693419988264484920) (lf 8191246158425383026700) (lf 1693419988264484920) (lf 1693419988264484920)))) (node (node (node (lf 1106053) (lf 3277079) (lf 8191201126827155750932) (lf 1106053)) (node (lf 3959775267) (lf 1144013270325116980) (lf 8117540284307098763344) (lf 3959775267)) (node (lf 13624713411) (lf 810743595673223214) (lf 13624713411) (lf 13624713411)) (node (lf 140202699612375) (lf 1144031961552699470) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 11879456909) (lf 3260741) (lf 990876586591125530) (lf 11879456909)) (node (lf 8781505959783715651726) (lf 112159246368844) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14698504331) (lf 7527091336166825705524) (lf 14698504331) (lf 14698504331)) (node (lf 16712016041) (lf 9372063014101892137072) (lf 16712016041) (lf 16712016041))) (node (node (lf 1270064574753816586) (lf 3424627) (lf 972891874627551264) (lf 1270064574753816586)) (node (lf 6936804533563976614036) (lf 1035945570965700694) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1080987069898653896) (lf 7896125297933001785398) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16175145137) (lf 972881979761164350) (lf 16175145137) (lf 16175145137))) (node (node (lf 801734203301724323) (lf 1080958476085460999) (lf 8191246178216592326704) (lf 801734203301724323)) (node (lf 34638576050203) (lf 7527082324569524437036) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426882073) (lf 8486466146488078221370) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056411) (lf 936826793187606542) (lf 2056411) (lf 2056411))))) (node (node (node (node (lf 1597573) (lf 17114734817) (lf 8117459183229922230286) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 95666437783598) (lf 8191246182614638837816) (lf 88858040197222780681601030)) (node (lf 12685107373) (lf 7896044227642150830124) (lf 12685107373) (lf 12685107373)) (node (lf 52233044189211) (lf 963882476215320652) (lf 52233044189211) (lf 52233044189211))) (node (node (lf 5033271307) (lf 3227943) (lf 999881586956828694) (lf 5033271307)) (node (lf 90673421238059478307651620) (lf 1035927976698888197) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 56630687899719) (lf 8043618181331607306286) (lf 56630687899719) (lf 56630687899719)) (node (lf 16443580613) (lf 123159932780628) (lf 16443580613) (lf 16443580613))) (node (node (lf 46732801155093) (lf 3473749) (lf 792723697592205344) (lf 46732801155093)) (node (lf 11879686313) (lf 1144026464598868044) (lf 11879686313) (lf 11879686313)) (node (lf 130306155323589) (lf 8043699249423435006004) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056395) (lf 1130531059885998102) (lf 2056395) (lf 2056395))) (node (node (lf 12684845197) (lf 3383707) (lf 8191237164420267802660) (lf 12684845197)) (node (lf 105015777091735) (lf 1144034160575987719) (lf 105015777091735) (lf 105015777091735)) (node (lf 48933972369477) (lf 1008923976489680950) (lf 48933972369477) (lf 48933972369477)) (node (lf 1126035163149123762) (lf 8191020978444014092300) (lf 1126035163149123762) (lf 1126035163149123762)))) (node (node (node (lf 565253) (lf 3547567) (lf 855765297221861396) (lf 565253)) (node (lf 8486322024707295297670) (lf 1116988374025961518) (lf 7969930291925018607676) (lf 8486322024707295297670)) (node (lf 12819325103) (lf 1144008871808450604) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029675210) (lf 8855401037858544992332) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 11611021453) (lf 3375413) (lf 6936804516513626652694) (lf 11611021453)) (node (lf 8707655931444491223180) (lf 102259816349703) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5973286983) (lf 123156979892270) (lf 5973286983) (lf 5973286983)) (node (lf 135805324288199) (lf 8855419057754612645974) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 12282159251) (lf 3162463) (lf 990888681219162144) (lf 12282159251)) (node (lf 12148170899) (lf 131950455947342) (lf 12148170899) (lf 12148170899)) (node (lf 52232238784587) (lf 1116991671688134708) (lf 52232238784587) (lf 52232238784587)) (node (lf 15906480301) (lf 138002668584992) (lf 15906480301) (lf 15906480301))) (node (node (lf 12819062927) (lf 131950321729543) (lf 8191201136722760400934) (lf 12819062927)) (node (lf 66524279136281) (lf 1080990361923141637) (lf 66524279136281) (lf 66524279136281)) (node (lf 48934106488855) (lf 9150666024534118629430) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130791) (lf 8191147079233580695564) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 204807) (lf 3244303) (lf 6936804515414115024916) (lf 204807)) (node (lf 11879653541) (lf 981883683739484212) (lf 8117540274411494113342) (lf 11879653541)) (node (lf 17114325175) (lf 9150566939844758159404) (lf 17114325175) (lf 17114325175)) (node (lf 52232909938767) (lf 117653516222542) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 2214731791) (lf 3473723) (lf 8560181045397803286550) (lf 2214731791)) (node (lf 97318524510351) (lf 1080966174076698682) (lf 97318524510351) (lf 97318524510351)) (node (lf 15638077641) (lf 8486484154289517969454) (lf 15638077641) (lf 15638077641)) (node (lf 13282196222757367775272) (lf 9150621008329054142554) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 84628054252200188107210772) (lf 3359083) (lf 936853181466918944) (lf 84628054252200188107210772)) (node (lf 11363464594523139899412) (lf 131950321729620) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 62127843434513) (lf 9150666023434607001652) (lf 62127843434513) (lf 62127843434513)) (node (lf 17114718383) (lf 1130524465097834552) (lf 17114718383) (lf 17114718383))) (node (node (lf 19327623184) (lf 94566926155820) (lf 7674692308155511570480) (lf 19327623184)) (node (lf 12416622761) (lf 6641611587432091074604) (lf 12416622761) (lf 12416622761)) (node (lf 118211661586583) (lf 1035930175722340410) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130745) (lf 8191327223218675843084) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1646727) (lf 3162395) (lf 8191210134026410508308) (lf 1646727)) (node (lf 12550774955) (lf 837769590141796359) (lf 8560289170271767347292) (lf 12550774955)) (node (lf 14161633475) (lf 1008905284254859310) (lf 14161633475) (lf 14161633475)) (node (lf 1144037465621479638) (lf 1117012562409111630) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 1204243) (lf 3211591) (lf 8191102050933888303130) (lf 1204243)) (node (lf 26941189365801) (lf 963882479503720524) (lf 26941189365801) (lf 26941189365801)) (node (lf 44535388921869) (lf 8043600170231632674868) (lf 44535388921869) (lf 44535388921869)) (node (lf 893003) (lf 78071969611790) (lf 893003) (lf 893003))) (node (node (lf 1269899) (lf 3252619) (lf 990910671452045344) (lf 1269899)) (node (lf 9002857884217955877012) (lf 1117010364258517078) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1080987069898621072) (lf 9150503894947532996662) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 974947) (lf 1130525565414785092) (lf 974947) (lf 974947))) (node (node (lf 10773096719422698307588) (lf 1116987274648551468) (lf 8117540266714912718896) (lf 10773096719422698307588)) (node (lf 11584834534455803985946) (lf 8043591158634331406380) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 12691900403601495359512) (lf 1008926175781404730) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 25502122044) (lf 7305658328797149446158) (lf 25502122044) (lf 25502122044)))))) (node (node (node (node (node (lf 286727) (lf 1720444884563640382) (lf 8117360104038119899150) (lf 286727)) (node (lf 99517413499043) (lf 819750798618968110) (lf 7231970454783723536440) (lf 99517413499043)) (node (lf 9224227824150620029098) (lf 7527091331768779194412) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136903762043081) (lf 1035951072080609338) (lf 136903762043081) (lf 136903762043081))) (node (node (lf 1253521) (lf 3244321) (lf 8191327227616722354196) (lf 1253521)) (node (lf 12550758563) (lf 100064618463286) (lf 12550758563) (lf 12550758563)) (node (lf 97926090784102505085681668) (lf 819750794927980590) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321425) (lf 139653010145358) (lf 15101321425) (lf 15101321425))) (node (node (lf 10134659219) (lf 3490125) (lf 7969840201240773361690) (lf 10134659219)) (node (lf 11215841098488869093392) (lf 123158993608780) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 100344827939109294114947140) (lf 837768491972378676) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 811083) (lf 846758100450377748) (lf 811083) (lf 811083))) (node (node (lf 12550627467) (lf 3473785) (lf 8191102056431446442020) (lf 12550627467)) (node (lf 31339772796951) (lf 123159933132890) (lf 31339772796951) (lf 31339772796951)) (node (lf 6107619411) (lf 123157516763190) (lf 6107619411) (lf 6107619411)) (node (lf 679987) (lf 990910671921840216) (lf 679987) (lf 679987)))) (node (node (node (lf 1204363) (lf 2040033) (lf 675621310113693716) (lf 1204363)) (node (lf 100617059377319) (lf 963865986829303854) (lf 8191345261806441168952) (lf 100617059377319)) (node (lf 1548469) (lf 9371783753541599313964) (lf 1548469) (lf 1548469)) (node (lf 12765570287955625001034) (lf 1117004865827618892) (lf 12765570287955625001034) (lf 12765570287955625001034))) (node (node (lf 13624254603) (lf 3522861) (lf 6494001593950499291158) (lf 13624254603)) (node (lf 97318390292621) (lf 1080963975187660854) (lf 97318390292621) (lf 97318390292621)) (node (lf 98531217821735768159698950) (lf 918829987132964910) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 134156258181284) (lf 126458870415444) (lf 134156258181284) (lf 134156258181284))) (node (node (lf 12147957909) (lf 3178841) (lf 855775192826560544) (lf 12147957909)) (node (lf 8855234388183685070992) (lf 117656804573262) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 130306960629957) (lf 9371864822732938641460) (lf 130306960629957) (lf 130306960629957)) (node (lf 925805) (lf 96763667415072) (lf 925805) (lf 925805))) (node (node (lf 14832607381) (lf 3539327) (lf 6789194543922755797030) (lf 14832607381)) (node (lf 135801968320663) (lf 126458870685798) (lf 135801968320663) (lf 135801968320663)) (node (lf 51132995510293) (lf 1008926175512969270) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523817079) (lf 792710503452639244) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1105927) (lf 3260681) (lf 7010501419716539875348) (lf 1105927)) (node (lf 7046766631) (lf 819754097153851444) (lf 8191327249606954909756) (lf 7046766631)) (node (lf 17114325175) (lf 1080958476085788716) (lf 17114325175) (lf 17114325175)) (node (lf 1810525) (lf 8855419052257054507084) (lf 1810525) (lf 1810525))) (node (node (lf 43433863536651) (lf 3473719) (lf 8560117995003019984918) (lf 43433863536651)) (node (lf 26941189349415) (lf 963872583764852794) (lf 26941189349415) (lf 26941189349415)) (node (lf 5973352521) (lf 981880382318870574) (lf 5973352521) (lf 5973352521)) (node (lf 1108016365787996326) (lf 1117015867252473942) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 1253401) (lf 3359079) (lf 990893079265738784) (lf 1253401)) (node (lf 12550824083) (lf 117656670355540) (lf 12550824083) (lf 12550824083)) (node (lf 52232104534087) (lf 9371909858729212428340) (lf 52232104534087) (lf 52232104534087)) (node (lf 7584210991) (lf 138004279394336) (lf 7584210991) (lf 7584210991))) (node (node (lf 14966841495) (lf 810742494416699397) (lf 8191246172719034187814) (lf 14966841495)) (node (lf 94300641405253634983526424) (lf 1144040757645852677) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 103367511405016791359471638) (lf 7896125300132025040954) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17114783927) (lf 8191201122429109239820) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 204817) (lf 3227925) (lf 8117396136133673811988) (lf 204817)) (node (lf 15637881001) (lf 1035926877187244037) (lf 7674737355146901635140) (lf 15637881001)) (node (lf 1548473) (lf 1144037462198173740) (lf 1548473) (lf 1548473)) (node (lf 1576329145188302934) (lf 136347495596110) (lf 1576329145188302934) (lf 1576329145188302934))) (node (node (lf 5435957261) (lf 3244351) (lf 8191327228716233981974) (lf 5435957261)) (node (lf 131403519221903) (lf 1116994971229945914) (lf 131403519221903) (lf 131403519221903)) (node (lf 5302214723) (lf 1080987067549089838) (lf 5302214723) (lf 5302214723)) (node (lf 15638257865) (lf 1080990369439416422) (lf 15638257865) (lf 15638257865))) (node (node (lf 14563877013) (lf 3375473) (lf 936856480001851424) (lf 14563877013)) (node (lf 99517816152213) (lf 139646903238740) (lf 99517816152213) (lf 99517816152213)) (node (lf 12396716465226540220432) (lf 837769591886659638) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 13577312605488510992432) (lf 972880880249536572) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3422871587) (lf 123156846125100) (lf 7969849220534656024624) (lf 3422871587)) (node (lf 16711622809) (lf 8043564137036567134252) (lf 16711622809) (lf 16711622809)) (node (lf 9076798002144061571222) (lf 123157785247802) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641238745) (lf 7305586271203111387150) (lf 136905641238745) (lf 136905641238745))))) (node (node (node (node (lf 548875) (lf 17114783983) (lf 8117396132835138928654) (lf 548875)) (node (lf 11611218085) (lf 837765192095219719) (lf 7674701319752812838968) (lf 11611218085)) (node (lf 9224227823600260169882) (lf 8043600165833586163756) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1117015867454570696) (lf 8855473085556978401338) (lf 1117015867454570696) (lf 1117015867454570696))) (node (node (lf 1646745) (lf 3178789) (lf 738672804677025814) (lf 1646745)) (node (lf 33538393350187) (lf 963870384875814966) (lf 33538393350187) (lf 33538393350187)) (node (lf 13490495683) (lf 8855256906177794457646) (lf 13490495683) (lf 13490495683)) (node (lf 15101272273) (lf 1144046255204073550) (lf 15101272273) (lf 15101272273))) (node (node (lf 10403111059) (lf 3490127) (lf 8191246166121964421146) (lf 10403111059)) (node (lf 11216124826914660876304) (lf 1080976068271767559) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 114912724082885) (lf 1008908583192444980) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958125) (lf 82470016122902) (lf 1958125) (lf 1958125))) (node (node (lf 14698111123) (lf 3391869) (lf 7010591500505180471332) (lf 14698111123)) (node (lf 34638307581975) (lf 1080983766262743130) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698602707) (lf 1144014369366589494) (lf 14698602707) (lf 14698602707)) (node (lf 2007251) (lf 639588115048153100) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1597587) (lf 3195139) (lf 7969669061156398088212) (lf 1597587)) (node (lf 127005338427555) (lf 123156979630087) (lf 8117423179721670639676) (lf 127005338427555)) (node (lf 34638576148527) (lf 8855355984270085161004) (lf 34638576148527) (lf 34638576148527)) (node (lf 12765570287405265141786) (lf 123158993207372) (lf 12765570287405265141786) (lf 12765570287405265141786))) (node (node (lf 1155085) (lf 3522863) (lf 8191102048734865047574) (lf 1155085)) (node (lf 130304812916909) (lf 1144014369366392837) (lf 130304812916909) (lf 130304812916909)) (node (lf 1035937878814244998) (lf 8486421103894734667822) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892455) (lf 1117019159478976596) (lf 1892455) (lf 1892455))) (node (node (lf 10256632912558071889926) (lf 3293529) (lf 1044926379994693664) (lf 10256632912558071889926)) (node (lf 3959873587) (lf 15033491534) (lf 3959873587) (lf 3959873587)) (node (lf 8707854109071898132676) (lf 1080962874132250676) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 892973) (lf 103360737280032) (lf 892973) (lf 892973))) (node (node (lf 120958896783508) (lf 112159246352389) (lf 6936804525309719674918) (lf 120958896783508)) (node (lf 9076626847213796245654) (lf 136354475319416) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12544200348022960848916) (lf 9371927874227233570870) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8523800679) (lf 999876089398689804) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 581639) (lf 3195149) (lf 8191102047635353419796) (lf 581639)) (node (lf 3825606697) (lf 918833288956182580) (lf 8560289152679581302844) (lf 3825606697)) (node (lf 105015911309487) (lf 1008923975818592300) (lf 105015911309487) (lf 105015911309487)) (node (lf 6241820749) (lf 1080987069562355788) (lf 6241820749) (lf 6241820749))) (node (node (lf 9961593105863934074886) (lf 3227961) (lf 7674701301061115166742) (lf 9961593105863934074886)) (node (lf 61027123601455) (lf 981886979388424199) (lf 61027123601455) (lf 61027123601455)) (node (lf 14027399367) (lf 1144009971320127534) (lf 14027399367) (lf 14027399367)) (node (lf 1908841) (lf 9150666042126304673878) (lf 1908841) (lf 1908841))) (node (node (lf 5972893719) (lf 3506535) (lf 936852081955274784) (lf 5972893719)) (node (lf 33538930286629) (lf 15033073669) (lf 33538930286629) (lf 33538930286629)) (node (lf 100949364581849158054887438) (lf 9150566944242804670516) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8523735119) (lf 846773493613166640) (lf 8523735119) (lf 8523735119))) (node (node (lf 122058542629014) (lf 837764092583575557) (lf 8191345251910836518950) (lf 122058542629014)) (node (lf 101717107974313) (lf 1144046255673950320) (lf 101717107974313) (lf 101717107974313)) (node (lf 119311441748119) (lf 8855355991966666555450) (lf 119311441748119) (lf 119311441748119)) (node (lf 2039929) (lf 7674728317161321299980) (lf 2039929) (lf 2039929)))) (node (node (node (lf 598041) (lf 3162391) (lf 7231970434992514236436) (lf 598041)) (node (lf 3959791659) (lf 1080962874132037639) (lf 8117504250012521594950) (lf 3959791659)) (node (lf 1597507) (lf 9372062976718496792620) (lf 1597507) (lf 1597507)) (node (lf 15101321435) (lf 1035945568885194830) (lf 15101321435) (lf 15101321435))) (node (node (lf 9731956877) (lf 3178821) (lf 792718200034033690) (lf 9731956877)) (node (lf 7010555477762724118670) (lf 1144016568994218042) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14698520779) (lf 9372026949020989390894) (lf 14698520779) (lf 14698520779)) (node (lf 16712081641) (lf 1144046261780856944) (lf 16712081641) (lf 16712081641))) (node (node (lf 50031738707987) (lf 3482023) (lf 990900775847247904) (lf 50031738707987)) (node (lf 134702591025301) (lf 981902375571374166) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709085556881) (lf 9371783759039157452854) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194289) (lf 1044938474623098940) (lf 16175194289) (lf 16175194289))) (node (node (lf 11476983971) (lf 1035922479140667399) (lf 8191237171017337569328) (lf 11476983971)) (node (lf 34638710399003) (lf 9371729710346070769708) (lf 34638710399003) (lf 34638710399003)) (node (lf 1777753) (lf 1144016568389894202) (lf 1777753) (lf 1777753)) (node (lf 136904835801273) (lf 8117261024846317568014) (lf 136904835801273) (lf 136904835801273))))) (node (node (node (node (lf 1138821) (lf 17114800369) (lf 7674701296663068655630) (lf 1138821)) (node (lf 1368103) (lf 95666437734446) (lf 7969876246530466807864) (lf 1368103)) (node (lf 4094124077) (lf 7527109346167288709164) (lf 4094124077) (lf 4094124077)) (node (lf 1117015867454455960) (lf 9372026955618059157562) (lf 1117015867454455960) (lf 1117015867454455960))) (node (node (lf 1006739467) (lf 3309861) (lf 936831191234117654) (lf 1006739467)) (node (lf 33538393350157) (lf 981884783385329718) (lf 33538393350157) (lf 33538393350157)) (node (lf 1630279) (lf 837765193437495342) (lf 1630279) (lf 1630279)) (node (lf 811043) (lf 1080981565829988436) (lf 811043) (lf 811043))) (node (node (lf 14161240211) (lf 3342673) (lf 8191327230915257237530) (lf 14161240211)) (node (lf 11879702697) (lf 1144026463994478597) (lf 11879702697) (lf 11879702697)) (node (lf 112713566560397) (lf 918833285265195060) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056431) (lf 1130517865746268182) (lf 2056431) (lf 2056431))) (node (node (lf 10403094669) (lf 3506557) (lf 7674701308757696561188) (lf 10403094669)) (node (lf 93696104730989123407757334) (lf 1117012563415990362) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14698569875) (lf 1116992771199762486) (lf 14698569875) (lf 14698569875)) (node (lf 2023603) (lf 666609712812425228) (lf 2023603) (lf 2023603)))) (node (node (node (lf 106501) (lf 3326211) (lf 8191048004439824875540) (lf 106501)) (node (lf 8486285992611741450374) (lf 1035923580867362862) (lf 8191237177614407335996) (lf 8486285992611741450374)) (node (lf 1432179320012849198) (lf 981879282807193644) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 121510733439131) (lf 1144026463994544204) (lf 121510733439131) (lf 121510733439131))) (node (node (lf 9887797121270329483268) (lf 3260721) (lf 8117360108436166410262) (lf 9887797121270329483268)) (node (lf 130304812884109) (lf 918836587491065914) (lf 130304812884109) (lf 130304812884109)) (node (lf 1646665) (lf 95663149400110) (lf 1646665) (lf 1646665)) (node (lf 108203214782563297027211302) (lf 1144050653250650196) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 12282175639) (lf 3440987) (lf 882802288551657504) (lf 12282175639)) (node (lf 12282405043) (lf 126452897726542) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 981883680853753908) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177901) (lf 108858295500832) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403111055) (lf 117656804573189) (lf 8560118003799113007142) (lf 10403111055)) (node (lf 31339772813353) (lf 139653010202750) (lf 31339772813353) (lf 31339772813353)) (node (lf 52232775721031) (lf 1144037462869262390) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798647) (lf 7231916387398939181068) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1630343) (lf 3326221) (lf 7305703368091958116372) (lf 1630343)) (node (lf 11879653543) (lf 98961684070407) (lf 8191246185913173721150) (lf 11879653543)) (node (lf 17114325179) (lf 1008926174841880620) (lf 17114325179) (lf 17114325179)) (node (lf 15101305037) (lf 9150666036628746534988) (lf 15101305037) (lf 15101305037))) (node (node (lf 783705509597364358) (lf 3359035) (lf 7674737329858134196246) (lf 783705509597364358)) (node (lf 91277957943850287122137102) (lf 123157785034759) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14564270277) (lf 9150548926545760272430) (lf 14564270277) (lf 14564270277)) (node (lf 66528037642313) (lf 1080987070501879898) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 3825475609) (lf 3260777) (lf 1044938474622779424) (lf 3825475609)) (node (lf 11363464596172608782372) (lf 126450682986501) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 44535523156041) (lf 1117015864970772532) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175194287) (lf 882806688678707256) (lf 16175194287) (lf 16175194287))) (node (node (lf 158331889188880) (lf 918828887084204039) (lf 8117396151526836600880) (lf 158331889188880)) (node (lf 12416639129) (lf 1144050653720461432) (lf 12416639129) (lf 12416639129)) (node (lf 135804250415303) (lf 963872580610670650) (lf 135804250415303) (lf 135804250415303)) (node (lf 1693419988264353848) (lf 8117504218126684389388) (lf 1693419988264353848) (lf 1693419988264353848)))) (node (node (node (lf 1187975) (lf 3293463) (lf 7674701299961603538964) (lf 1187975)) (node (lf 3959775243) (lf 1144013269854748679) (lf 8191345275000580702288) (lf 3959775243)) (node (lf 14161584323) (lf 810743596075876398) (lf 14161584323) (lf 14161584323)) (node (lf 14967070935) (lf 123159932780622) (lf 14967070935) (lf 14967070935))) (node (node (lf 14026940557) (lf 3293509) (lf 999883785980084250) (lf 14026940557)) (node (lf 8781505959783715618958) (lf 112159112200268) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 981896882577490058) (lf 819754093462863924) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 9150666052579047833768) (lf 138001326563388) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1270064576834265106) (lf 3473779) (lf 990906273405468704) (lf 1270064576834265106)) (node (lf 9002857885867424759972) (lf 1080981567239487574) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008921229187940496) (lf 8043699250522946633782) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 132506789224625) (lf 990896378270679102) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1351717) (lf 1080958477629521964) (lf 8560181059691454447664) (lf 1351717)) (node (lf 32439015923739) (lf 810742496161595436) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426865737) (lf 8855401027962940342330) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056379) (lf 990869989521358862) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 1138823) (lf 2089201) (lf 8191246159524894654478) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 95666572001326) (lf 8117504242315940200504) (lf 88859811084653856798556166)) (node (lf 1548475) (lf 8043618180232095678508) (lf 1548475) (lf 1548475)) (node (lf 51133398278171) (lf 981896874993238092) (lf 51133398278171) (lf 51133398278171))) (node (node (lf 1812062219) (lf 3260711) (lf 1044917583901622294) (lf 1812062219)) (node (lf 90673421184014633310388236) (lf 1035927978779656246) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 56630687948871) (lf 1008908582789791790) (lf 56630687948871) (lf 56630687948871)) (node (lf 16443580581) (lf 1035947767908483156) (lf 16443580581) (lf 16443580581))) (node (node (lf 10182836929063844724740) (lf 3490133) (lf 855774093314916384) (lf 10182836929063844724740)) (node (lf 11879686289) (lf 8926167118) (lf 11879686289) (lf 11879686289)) (node (lf 114912724033677) (lf 1008918478797242420) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056363) (lf 846761398985261082) (lf 2056363) (lf 2056363))) (node (node (lf 14832328845) (lf 3408255) (lf 8191246171619522560036) (lf 14832328845)) (node (lf 101717107859607) (lf 1144034161180262490) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972369429) (lf 8486466144289054965814) (lf 48933972369429) (lf 48933972369429)) (node (lf 2040053) (lf 7305586270103599759372) (lf 2040053) (lf 2040053)))) (node (node (node (lf 1155205) (lf 3383707) (lf 936830091722489876) (lf 1155205)) (node (lf 1384489) (lf 1116988374160179246) (lf 8117504244514963456060) (lf 1384489)) (node (lf 1564859) (lf 963864884029325356) (lf 1564859) (lf 1564859)) (node (lf 9224371956933029675162) (lf 9150548943038434689100) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 13758505101) (lf 3424565) (lf 7305739397988488773654) (lf 13758505101)) (node (lf 8707709976289488486540) (lf 102263641718842) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7047028807) (lf 1080959575597367342) (lf 7047028807) (lf 7047028807)) (node (lf 128108608413863) (lf 9150566962934502342742) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14429642899) (lf 3244383) (lf 999895880608120864) (lf 14429642899)) (node (lf 12550856883) (lf 136348368306254) (lf 12550856883) (lf 12550856883)) (node (lf 44535523139599) (lf 1144013269855010868) (lf 44535523139599) (lf 44535523139599)) (node (lf 1957999) (lf 118753900298272) (lf 1957999) (lf 1957999))) (node (node (lf 14966546575) (lf 139646903238663) (lf 7674701309857208188966) (lf 14966546575)) (node (lf 66524279119913) (lf 1080990361923141639) (lf 66524279119913) (lf 66524279119913)) (node (lf 52232641470487) (lf 9372026953419035902006) (lf 52232641470487) (lf 52232641470487)) (node (lf 16712130775) (lf 8117396131735627300876) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 335879) (lf 3293455) (lf 7010591491709087449108) (lf 335879)) (node (lf 12416524453) (lf 981883683873701940) (lf 8191327250706466537534) (lf 12416524453)) (node (lf 12819341489) (lf 9371927868729675431980) (lf 12819341489) (lf 12819341489)) (node (lf 69825364451415) (lf 119852807913550) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 3288473615) (lf 3506491) (lf 7969930271034297679894) (lf 3288473615)) (node (lf 105015240155303) (lf 1080966172666970119) (lf 105015240155303) (lf 105015240155303)) (node (lf 15638143177) (lf 8855419035764380090414) (lf 15638143177) (lf 15638143177)) (node (lf 108807751488355205487591464) (lf 9371981937213971415130) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10268893333) (lf 3391851) (lf 972881979022753824) (lf 10268893333)) (node (lf 101716973740197) (lf 131950455947348) (lf 101716973740197) (lf 101716973740197)) (node (lf 62127843418185) (lf 9372026952319524274228) (lf 62127843418185) (lf 62127843418185)) (node (lf 1144046262788341934) (lf 855787289937690684) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 158331889188880) (lf 94567060373548) (lf 8117414165925346115632) (lf 158331889188880)) (node (lf 12416622745) (lf 6715398563727063498796) (lf 12416622745) (lf 12416622745)) (node (lf 122609976533143) (lf 1080966172667134010) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905775456473) (lf 8191345237617185357836) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1187973) (lf 3195163) (lf 8560145015501272629268) (lf 1187973)) (node (lf 11611234443) (lf 837769595309211702) (lf 11611234443) (lf 11611234443)) (node (lf 945866985711370435) (lf 8855247898978539700270) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 123710025212121) (lf 1144034160575987790) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 1543675923) (lf 3227975) (lf 8191147086930162090010) (lf 1543675923)) (node (lf 62125695688749) (lf 981896874993221637) (lf 62125695688749) (lf 62125695688749)) (node (lf 51132727140421) (lf 1008906384169156660) (lf 51132727140421) (lf 51132727140421)) (node (lf 892971) (lf 846754801915494414) (lf 892971) (lf 892971))) (node (node (lf 1532059) (lf 3375481) (lf 999917870841004064) (lf 1532059)) (node (lf 9002857885867424645268) (lf 1117010364392734806) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8855446076609772716176) (lf 9371864823832450269238) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 974931) (lf 1130525565549002822) (lf 974931) (lf 974931))) (node (node (lf 10773132748219717271556) (lf 1144008872278605868) (lf 8191327243009885143088) (lf 10773132748219717271556)) (node (lf 11584825526706189451290) (lf 1008905284120641580) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 12691900403601361141784) (lf 8486484160886587736122) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 208914457788476) (lf 8117315068041846112270) (lf 208914457788476) (lf 208914457788476)))))))
set_option maxRecDepth 524288 in
private def p41184 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x500618683c9119e22d2989c1d7109f4c4c42753ff934223164c288c492eb26144ba8788925725f449553fd910621664c48858a7f7076449593f992fa221a9fbc94d11b94fd64c5884ea7e7105c20a89c8a7e3213c4c58870a7df12042d453ed917207844a0888a908f211c090896510d14c66039931912594fae495897d1225224e4be8892a7d303cc04953e782d2024a191c3250646024a9f2c26f082e0ff29f1c14d02b617129c5d38b251d4f861fe93d10c5d4f7e2c7847b09594f7612481faa7771fd4320863f0e324eea9edc6430e464f662cb859504fe4f5e13d8032a57305fc95c53d5834245829e9c347068a4daa9e8c8e111da24ea9e7c4312719248e4c2892292131d142ac870d1212152a9e6c0f901254f2e47688e0a7930c4417853c786220bd2463c8c7129b25bc4a653c588624cda4cdc99b11ae4f0e40393c18f020fe29dfd2c513194ef63b382fb05e14eee3ca8814a7731c44387845d24fd4ede20f818b27394cfe349933ea76b107c9ce53b38f5e1d2440253b1893e1aca9d7c7f7067e10ec207536f89b2024a944c7f7250e10349448345068e4dba43ec98910f94eb644493aba63201ca943c7f70e420a1c1449286919f25f446753a9883e4e4a99dc33f26754e9e20f895f82fe4e72484c95f13222422469c94111a54e9609b8092a7471d0c402496392c61c329b6c7f70f360d141a3936d0c89263e3fb898f0c7d4e863fb86530316190431f8721131f1e6c20748399072263a9cfc5590ed14d4e3969352907f20fc4c687faa73b1fdc141843d08154e6e1418722a7330d141a39397a6d61c8a9cac8211ac118a649a89330c514e4e0bf8612a6cb1cf49b2539184fa108c9b2c0c1057d24ce499883f131a1fe2315c99d126518a631586290e064d929c7c74f10154e363d98808926b266c4cf883f1072263449a938ca63701cc98d83caa71b18ac9c5c6fd0ff14d8e3fb9362a7130ed49c3c2fb08d9184e3fb833f08a21022307c60f011e184a9c2c7f708ae20529c1c7f7032a4d829c0c7cd02860eca2f5c72d26f917962f587950bc94dfe3a887b3086a201a9bec7f926964dee3d78749100d1ade34986b6a6f3096c12a86a6a6ef4a54402495d907e2574386480190024a46386898d133a257249cc791067e4a4496d825b0d4d20ee41d8938a6eb1cb43269372a6934d249b9c6610ff2263441f893313364aa29b8c99112694dbe27a936d89e600ca9b5c4f109da00ca9b4c5590a1515ee2bd8934a6cf4d1c4d053658efe20129b1c41f08154d862c786770c894d7e3d8866310094d764ca890592de24129adc76726b3263c4c88968a6af4a344b348a98e564d0c3b388a9133a259a9aac5850c92189a9a9c99b107e263432687f8a6a31d0c40352ef8e764bba9a7c55505fe1da29a6c7cd02860eb29a5d32b13354d263258d3c915f1e6c2f6483d907a22ba455c8ab268f26144a5534584e20b4a9a1c26d05fe0b4a9a0c9a110094cfe24f86b6a67b2034994d32905a54cee38d87170876101a99cc0c105814cde19783f8a66b09c41978400a667160c2e153318d16185a997c58f0f9a19dc0a185eca65b24cc995c99d131922b64b788aca65322b44b789a2a64f08d43ad8238a64b041c094532380aa08d43ad92daa6431f041ec87f0a63f015426692fb06fd4c761e480732637234498cc965108d1aee1a1879d02260eb21bfc473095d0b8e02a86bb05c608da1bac3750f220dfa98bc1510202047c0ed931590ca4c4e4c5888482f3163c31f417782f2002c0bb531181c6075a987c10d02161e72986c003000a05ca985c339080d4c2619b83aca5071f2c9415307899e15e2982c7970f36178a981c5cb0ba61e72980d3012262094c8a05301849e09448a552ff8082059404952fd8d7e134c97252fb8d821c8a97cc1e9042a4bde3d18378a5e7015c97948d9882e236297ad15b097e4592978d2f122d613048bd52f388f212b2978c4c9098a459a977c7f704fa1c8a976c16909be4baa972c05525c94bae02a825901254ba613c873d25cf13bc39152e5847200c425852e3899e15f2970c6850ee615fa96fc05709a6024a96ec7f30f861e72448c98b11214b6e12a805503d208e216fc2df25b3015412b823a91f7262447d52d78ad2024a1f2c3e507ce024a96ac4dd01254b4e3d8858325a34b3c400898d107e235c4b883f90e121e22967c6fb0dfe1e241fc92cd92ea261446d52cb832a4b2621f92ba8327021c308418f831e064c01952c78b1e1fd432284f3095d4b164ce88d6a5870cbc3d9840125834a9440352bf826e074a2bdc839133d15d62ba808b0af54af60a181d4a50b4a1432252bb8fee4ae613e841d08154ade219875104e2202c95283fca56b050c2f352b386720df2958c87312fa2172957c46d03ee0bec14e52ad8fea13bc32152ab8286073a954c74f09d220143bf8626a5431244019529d8e5e10643fd48d9a54220fc4c6929d11b220e44cf92a790161be43fd52a5933e4a8e4c888d8a543235c4cd83fb0f02202294fc32d07f14a761fe929b8dfe1fea94cc4d90ded4a5e4998935107e20e44c6899f0ff21be440252958e1a267c4c8895ea5270cbc1ff5291867e0d1411c528f8b0a192c313528d933a266a945c83b13494a26321879b08194a1e32192858b2a165c01952838eb608cc366528188f212d293fc7c71029) (q (ReplayFast.packedGroup 6 0x4c2aa4bc4770929525621e9460a9271cf40608534a52f4a5c31386fd0e061fe49a58804a923192c9c592970c4e267c3818804a91f1b3ca46c4970d89522e372947f8d8a1b2c387875b26f251fc11a54898d9e17bc3e95487a6961feaa42c75b0d89520e0f68214a903062c20f9288923f247c4cb547f83d21a9aa3ec473095951ce3d594630be64a3c24b893728e61b12a3dc25b046951e69b88626a8ef26743e99475928e25faa39c9430d9e1f4aa38c73909261a92a37c839130151b613e840ca8d7099c37b546988421032a33c84311420872a32c2f505ee0a0411c54638b0e17cc94785c3124624daa30c283080d517e42188b9061951761098376a8b74cb43ff54598e5e1ffaa26c253048a260a9c5d37110724e2aa21c82f10b550ee099886f106d50a618c83170125509e39687f8a8434cb43fe49338e5a193449994098b0e19349eec4e50c4d4f6e328863ca76316149aac4e90c4d0c7618f831d01254d0e397937ca673163c31e533584e2100297cc26d12c14b8623984b0a58f17cc3e952c389ca4d5295fd44d28514aa63fa93da9213138c48448a985fe22a2942c7f525094a2e02192f8933b1ed49d8499189b64b824c5c057258d262633092a8930b10c496149838d264a2a4bec7cd132125ee025940892f31a4ca1049778e6e510a4b8c737287525be19f942692db00ec9ee493980aa24e24b2c7472685258e39e933892af10bc99a4955888a4afa08fc039023d1ace34986b283fb00ec0fe41ff807607fa0fdc03b03f5122601e8488890f00f4243448b807a122a05ac037016902c601b80b0816700dc05940b7806e02da099c04b026504c60258130826b012c09a412f809604ba064c0490191033602480cc8197012406540d180920342067c049019d087e026821e84430134110421d809a0872111c04d0445048e01c8122891b00f4246420180760802090c0390241128e02784a2894b013c25244a1809e1282253c04f094d1ad634986b4909326744244947933a251a419c965106523d64b288f4913f259444f489592ca2252429c96510a525164b28956916f259445b491592ca2452418c97d106123fe4be895491e725f4479489d92fa2272439c97d10e5219e4be886691db25f447f48c991da2322461c8ed1185229e47688a6924b2514492491f928a247a483c945120d25864b7896292b725bc4b64943930a260a45fc985117d246e4c2891a91d723ac4a148f991d623e24acc8eb12b524c64758930922f23ac48b490391d6240a4a0c94112b123a64a088e89173250445c48a19282228244bc941112d20be4c5882e91e3262c478487f931621fa416c989105924f64c4893c91c726244714899931222623c4c97b0f1121ee4bc8788909725dc3c4484992e21e22386c9610e19057643d815c80e7212c0394843909201ca420c84300e520de4208072802b20dc00a48339066005241ac835002920c64188014905f20bc00a48e191c223b44d3880ca8a3015ca2853918e7a4e42a1cc73528714f7e02b93dea5731fdc95c42e384ae0b8a991c25526454c9e02a9326a64b0104992437f80ae0dfa9afc74f26bd4d863fa936082f31fd40bc530b8fee4c2a97ec25b25f908d602a8234846f015411b423980aa08e211ec055047912c602b84b0896b015c25a44af80ae12ba256c057095912ce02b84b2a503015c94048158fe6205293fc7f324fd08ee02a823a8c831fd4320463f8fea18fa207c7f7081d19163fa86448c7b1fd431e46438fea190a06bc05101ad05160298144818700fc0614129808204a210ac043042912560228494880f1fdc20344098fee1022205c7f7081510363fb840c8ddf1ccc377542d8e6e50b2416c82d0029515e0568722a8ab01cc08f88651085514e258847b0f39164e2c88593006513de23e84f7004e1662051c1b5035e028c061528b8e921ad2487c74f0aa22034945890ea8a311e425742db85b60b641d542f380a2015417952b580ae17924c8c6712569182e3058990a037406c92d854324ad0f6e3e083db026e0eb2a27c3e106e951364e589c1085e2742a23c6930e9a1edca23542993da272c4e089d10d261d343db821b04e250a2a25c271288150963e094249003138c400544188665102a24c3b506ad511e10d86b4a88b00fc021841128864fcc526841913a1510e19082c2a8831d444cd543f82a64c72a1ecab70c9e2b0aa1dc32104fa0af2460c357053a2304452c96f114950e601f80450ada14e2995c4e9251d4a7e138929e93371fec995899a921b25bc48648d78cbe201241fc83f11ad50de10b82f0a86b0d243ce543384e210bc1fc542b8082010ca1554318082010ca17c33908420df2a16c03f00860c5413c82bca8570f842138374a8531ad49fb83f8a59b4b343c4542787b210ec1d5542587b211141d5494b8eaa1b1a485c94b130a242a377c79f0dde1a92a11c88903bd50863a486b2908b25f44228072a83f0584049541d8ba217640e94adb924e21be4c4886e932318340494973932225cc3c44a6b95b610545354847908e01caa0dc1d927f34fe4439486593162192a0cc64d1ca5505e20a8c20a82b300c20a8c26a827130c2ff541180e602c49fa8842a81f221c0f0540d9d3a193c721540b8c9a192c717540981fe04c2a03d4071d0e197476454078cbe198473654059db6500e73b86631d71) (ReplayFast.packedGroup 6 0x16c435786bf224e564cac480b50022558c4285593852a1a8488f558fab1a42542619159097a456c239805709964594091806f00e212dc9b7825b04c2099c893911f228607941c684ad095e16c43578221114221dc09a46bd899645942619159097a456c23984b70d42447c263915d00e212bc35e86af0d7e03dc07c91271f5244d40f282cb2b1d56460808120ab1b12f48ad84c322b212dc1bf84c722ba12f48ad84c322b2132c8b280710d5e1ae435f91270ee6563407980f701f23fcc7d491350d420b2c88f81e52b1f0a5410f957903f9563625b84bd22b6130c8ac8473095a011402b84c722ba132c8b281231e664dbc2bc826104ca13e428f850f0a3a447c89a8fa90e46079414a95891fe602ac06b82812b1704fc019558980d601c41658097043e02d49fa889aab0f1ba49b7558590e2219409046bd895e1b8c2bc41238d7a457c2619159097a456c23984c722ba132c8b2806f00d601c425b849509f2147c35084ad095e3ea488f85b10d5e1afc89381e5024640f40af8165212a450c1c68221113622849fa88770266560e00580b282471af48af84bd22b6132c8b284b70986456423984af0d7e449c0f284c722ba12b42d8851b22c201bc2d1812306a6450c0b09581a12a55fe07f812110c621bc4bd412380de01c40ff9577024555f60ff957b844255e644c888eaaef225c435556d871a0794110406580de0194030886f105a04cc0f283810472449a970c6e525c1214e04b956c8d7b1af425b957722ba214c8ac84c5097245948ad84b32af2021cabd868f0af955ee2b686eb0c1d55e6043957890a71af4abb915d010e12dc42995798d1e15da429c491096e1af4a3e92f52aee45740b1909502ce40f407f8169228601bc0358071092a13e428f8fa90d42447c1a9811f10d2214c44a80b3001a07faabbc4b7097613048ad947d22b11af604384b70c0a1af42bb915d097613048ad91592aeb11cc24a46bdaaea45642d88163212a059c81e80ff02d2450c0378071096e1af48ae84bb0992456c8b2837f0d7e1a84893911f071a07941a9813303fe225c43b46bdaaea4564302816902c6021c04684b70a1e14742be877325ea175c2e8847306fe1af43aa86c72aee07bc03c8081011a1e443539579046a0d0c19b803304fe0852abcc0790102023413c8285042a0cf4019557783de0eb411a82e903a555d63028087096e1314260916522ba1dcc2be557380d601c414b8306aadf025c035956d819655b442d556b8fd21bda440c10502ea04c443988808d7b12dc799857d0aee1cd4391876b0eaa12bc97a4557896e3ccc25d8557098e13248ad915f22ca015c1bf8473095a1af42d885cd0bb2174484a91630a8a3fcc34e879d2ad655bc0e75571aada21c2ab7c04500de01ac054811501ae00cc04380f101de0cec0f691351f52447c14a80b510a221cc4bd8129207955ae79984bb22b6131c8af84b708e612b42e684c922ca0dfc35e869d0f3a176484a85b10d721afc02b804500de01c4162956f21e202a408a803303c60a04ab582f1114203c41328877012625ec0b3903caadf12ec8ad84c722be12dc23984ad0ba217640b681ceaadb4fd4059556b896e12ec264915b22ca0dfc35786bf043e449a9e1d28d258a4f0aab4c77d0f0a559e40392a507f14d6e9ad87f8aacb1f041d5556390e604c29b7c04526dd558605080c2aabf195ca49555d9d4e556e3258ed4aab3250c3ea55578cbe528aaaac6f9100d554e424897eaaa30414097554f81be037489d554d813e032a2b3c0eb01c23fc22b1c56300d6159aaa5c75104e2266aaa4c5a30241551e2c385831d49551639787faaa8751bc3fe55418b26179aa9fc7af26f64d9c4bc553d8f36179aa9dc27105a94b8626692e0aa7309ec391553792862682a9ac045007e14caa93c33f2a4d54ce9a587fcaa63047c4328870aa5f1d44406552d917e0d62a95c24d2755114e19f8453081154a64298868aa4f113c141840eaa4b1394286552384660ecaa90c32b0725547e19f879caa3b1e9ca7d533d8ea24cf2a8dc33f0876101aa8cc32b12e9545e3858400aa2b16143d39490aa270f34a88c33725ed543e20a929ea94f1074a53550d876a0eb2a85c7a912e954261a08236aa0f0cdc1e98376aa0b1e8c3ce550384f21c8aa80c0e3016d30be3968c2ea9ff084c1be54fd8842535aa2ec7a328b953ee3fc934b101153e63e4879ca9ef1ce4a7ac7a30d49522e3cf948aa9e71c1c31354db8e5e536aa78c72d1c9d53be3ae94b6a9db030410982c2a9d71cbc3fc54d1887a5342a74c32b29b1539e2f985c4a9cb17cc2d454e38e5a516aa70c2130d4d30be3978c2ea9bf4d9ca2354dd8f6e231e10d9447118e0e42a6dc4190ffd536634987b712e9535e19c8408a5f31d4c97c54d58512102aa69c6cf0d8d5346141930aa99f250c3eb54cd81821cf4a65c27906220afaa64c8491319531e3c18960a98b1324a61c0eb29834eb40eb54bf8e420afaa5ec6cf0d4d52ee10d91b8a9730ce41bc546d884651b2a5bc44b102952d610994b38e761ab2a58c0870c2d52be0c59288a95b13bca4954ab83165292a54c26f065a0ffaa53c27d080d529627786550c850d3648d894312ea16ac1a687d6a9471e9c94b54a1933e527e41c87f8a93b09f4985549b840e0aeaa4cc58529214f6e27793daa9171ef4a45530b8836))) (q (ReplayFast.packedGroup 6 0x1954a5646bd89a612ca351c70f0e3214d234ec73d2a05182e47c886c8baf0244044857c8ae71fbc37b45638e4e4d6a2abc4bf1089147619b95648a271f340a188af270111be3e5875b04661b1a1d8c7130e420aea1d4c3dd08d9048e28985250e45009e1d887970751004e25b8013226a009c07c915d097613048ad915908e6125427c8013226a009c07c915d0982456407a8fa901e23fcc04b85572add009e0099135096e009c8ac84c5098245948ae87770afa009c8ac84c122ba1af4347915e816f2c7c3308b4a804f004c89a8123008a009c8ae84bb0992456c8b2826525bd009e0228013226a048c25b802704ca024c02a9127096e1af48af8053212a048c05b86110c2e1efc3f7914300aa014c1da838d07622a6a05bc05100a65622013c045002644d435e915f024612dc97a805701260974013851d08dd009e25b9574802702dc8ad84bb22ba004c7d484b922b2147c07b80270d7a457c4c88563016e456c25d915d00263ea425c91590a3e03dc013803f0d7a457c09184b7092a184430a80250dea182a2b1c0b722b612ec8ae80131f5212e48ac80f7004e1af48af8123096e158c029936f0dea08022b1c4b70d7a457c0098fa9004e02dc8ad84b922b212ec8ae851f0ac6048c10045638fbe525c2f640b7816e12dc2b1915d09820dfc8ac456382461af48af84b70402004c7d480270d7a1fa48af40b780263ea4013803f0d7a457c09184b7016e185497086ed22b24b7c26080f722b902de0098fa9004e048c35e915f007e17442ec80b70dd24b7a05bc0ef03a501be0779560804f12dc8b292f5099213148ae91590a3e55d2009c6bd22be048c25b8f33015e004c88f8043016e40f42b1916525ea1324262805722ba456423984950d4613e428d84ad0bae17343ce81ed00de3fcc0138033015206b2037c06b012e55c435e915f00de16c42ec897b2129158e009911f0ac61a848ac4563816e1af48af87e90972456c81e86bd22be048c25b86150c2e56342b14115822a1e72013c027004203cc06b809328fa0dfc3ad82290bae1b1a2b1c6bd22be01bc2d885d92b010dce23d85cd095902de2b18013223e02bc35e915f024612dc79980b722b2131425c84c122ca456c8ae85730d3a04a41b9836706e21e740d885cd10ab1a24308469d8d3e4c3a2b9c7df0bae185205bc013223e1af48af8123096e3ccc05b914d06e204a435086a325ea4c3c2eb947c816f158c009911f015e048c25b8411016e450c1b58129036200bc24a86a10a364594264915c816f158c878809900d60a5c0588855117221444678013223e048c03780712ae60c3c16280b707960f241a58381264a04a484a802d071a449c12a82348ac7004c88f82fb02460424094819906d611b205bc6d70d424592009c56322b21a7481e829500d602dc2b9829500261a7481e886704b6449c0f2807110ad02de05880b701321414878819b22c1158e2b9829500261a7481e886704b6449c0f2826705f6048c03580710ac600bc094834b03f6224c42880b1013243c40cc846c8ac701ac03884b70ac5219e0208123096e024c02a912703ca558a34ec57300260a5435e915f024601bc03584b70d3a003400881e52a5202c4893885100aa096c433936f023e45641a9958d22861fbc30b469d8ae6004c14a86bd22be048c25b869d2ad60d4c8a182670fde185cac691592ac64dbaac6c6bd22be13042d3915d0d124582ab5c06f00d601c40fd889710d6215408f800b0161558e035807100a23fcc04b9592aa5301bc035800d002254a234ec29500de01ac038869d10d20484005959290af214444981fc8d3b01c444a81fc8ae74bd48b284c522b211cc264915d03ee1af48af8123096e125439c846f8d4e1e7c100c68f0c2d004e0fb86bd22be048c25b801322ca4bd426484c522ba456423984950e7215bc353879f0c2d01962ec947c802711bc8ac84c122ba03cc7f980972b2a004c81e846f22b213048ae80f31fe612e48ad8089052a1af48af812300e212dc0f291270d7e0194100835322861fbc30b85730ded019604b806b2b1d004e2379159098245740798ff3012e0a54035958f011211bc8ac84c122ba03cc7f98013002203f414a812312da0d2c0944013812e12e48ad829500d601c40588851109a224c0fe820103c6004c0f2834b224e1afc09184b702524c940179095096216c4032446f852a01ac03884b708de003404b8ff301e6457425d915b08e6158e24a84f903fa224c42880b687430e841cd879c88df022414a86bd22be01ac03884b708de13e405a885110ae224c48b81fd03ca449cab1856f22ba12ec2ab856322b61d8435f956a88df12dc24a847322b611bc25d8ff301e64572237c4b7092a11cc8ad847708de00c4017869d011202bc17d86bd22be048c0358f33018a03ecac690952b2a079489395970d0615cc8b185492b32185437b85b10bb61abc3ce84a7074623b411a885d058a0332accc6030fbe05141d1879cab2f184430b85db0dca1e741d18238ab2b0a5403580712b2707f4ac7c89310a202c2ac6c12b05f602bc06280fb0d7a457cab195898d06074aab1c6bd22be048c25b87e90c2d54a6058952902411af6263915d2b1e03cc7f986bd098e4574ac780f71f5203cc7f9809701f244d4ac690950986456425e915b08e6132c8b2806f00d612dc27c84ad095e) (q (ReplayFast.packedGroup 6 0x5b863ad86c8adbf00ac06156dd84ba0852b6dc5db02895a36b468494adb3131c0768836adaf136c30a56d5899e12ca250c5b70a821282b69c7d107915b463e486caad9f02440478235005a0512b66d4f504295b2e0f281fcad931e7c353545781e2035c16e9456819b003c06656c7850a0bb4a2b56c58c061792aa4c10102aa5522b61c25302b62112b60d5ed0f4651c2b5fc84f26215af62d39314ad771c3c38d82ba9117225c44556b98f7e17b2b5bc0f301ad584607b9610a5ab099496a56b58a3e59e2b59c33b006558ae239962aad6303cc2bb48f58e5a13943268506890f23d424356af89c6141ab56d3590ed156ce19b95b285ef0374a0742ef85ee1c6c17756ab8e8e0b52b54c6930e822572b53c6e508dd5a9633996a38cf639b2b50c9a710155a7e19f843b294d5a7619f9460ad37163c33a863cad330f3498456978f220eb2a3bc7b50be651dab4ac7272ac95a4e1388984a67319dc99c562181fe5882496c92d0bf9584628f80c2822f584436e4115822e0452b48c5032d1f025c06d80b2ad1b1ce4353566d8a8259b2b45c03d09824eaab44c4d1012559660a59658ad0f240c0395685805e5a12161c35307950ae615c871505855a162ec84acad07025c03593f510ca02cc242812091eb23d42fd42398d7e08e2b40c6bf09a612bab3fc4cf095959f60b487ef09be1852b3dc4d30959541619b9504acf311cc2668494acef147c2bb567589ae1842b39c0e70a0202cab38c25b075559be04c80b2acdb12ec250541b8296506c098566b84ce024ab34c14d04a604bc1e488d391a621dab10c1492b0a5882b33c09701b6032ab32c4d10959598e44281e0acc31704250565f84c24b7a2abc04f0aad008600c802101250db60f68348803f005c00f809286bf0db41af879cacbb12ec2a08564acb71414059565980965302b2bc97312921ada1b7c12906c20dbc3ce40a782a25642052c0a5014e1c8ab2ac4db02c61754308565380720784442888710ca21140028120aca3151406555ed84aa57b2b27c0890122030c0158494908f00e4423540da8165032b26c3ef086d592e2de8130ac9304041a9811e816b0a5405a564789a61afca28503d8b4640f2b22c8432c87234c1e1564182960414a0d812eac7f12cc25a808b2c7b00ac06b41938116064ab1dc24103ca07fab1cc26704be1a9aabfc1492afd58de07494c0ac6b15f42bb96338e6a14da16ec0ab05ba035a98ac1d9262a0482a3ec4cd28f958c63f6860ea5ab03e496a562f85c208dc01480d6ac5b00f426193aaac57135428d8494ac53027c064562782ae0f12b12c8fb0945588e0a4962181fe04bab0fc043007e0b02b0ec0e3013202c2b0dc1670c2d586605080d6ac2f05a42688616ac2b258446e83fe95b704c456d85faa627038c04c93130161584e0a58130ac232504421560fa7ea02c2b06c0f70aed582e4d0937aa807200ca0394028eef13743bb960981f215f2b03c7430f4e201a3f3c7a30fcd581632f8df2a6334c642fd56038e1e1c5417a560183e20d22affd5ed2bfb1cec35255fb82c617640a255f982c61764afbc4d10c2957d6004805d00c217ec24588f591ea24b2af9c5dd0bc21e72af8c1df110a219408f55ef8792233ca07532582be4c92af6c1e90429101e1a28287080d51ee366947b0d8957ae35682610d494e0e9c18144abd31ce424886acabcf1cf416055e58fba1f943ce55e38ef211b2944c18b0caa4a220eac05300a20752af0c1952bbb4db4aee55df89de194432055dd832a576c207536d8f364db2aedc721050e0a2494255d982da161c31754918b0a1984a4855d78f66201aab5d56b12fd538e277863ca813502432694e2abab521c402528791f200524cec693133918ee3cd86310c764a1c20755d3a65a18b2ae8c7f9265a4d52ae7c7f928de1f4aae6c675102951de3a286930da251daae5d46f0fad57264a3898cab8f26544ad8764a6db191427a936cab8b163c2f155c38f92178a46bc7b111ad570631d9288ab7f1554adec6cf0ec956ee9c181950e42103aadcc64b26e5547e3fb951eab6f26844a187d2ab6b1e8c10995b3884a0ddaad8c66d02f122ce33693da861302c44598308ab5f039418380b111674fd445955ad900e1c141fc55ab917e250c4ba83590b3e1f5aad4c7d5128625aaad3c7c90d89212e4b0884aab4b54dc40355a3a92e125423985e2ab430cac424559f8dca1fc2acec49f26be198c4d1890d0a95566e19b879cab3309bc1fc55978d9e0bec3b3559583d208d2ac9c79706ed5636109873b05755566aac89a0ab134a344035581867a04941bc5573824e0c72ab8c7950fe155be0959308aad74a344025565882a1feaab1d357100953862c794a48fcf1ceca7047df9886192c62b41118222044c3f387df0f39558606e81d6aa530d4c0fd5503828a4d6e08981110f3921864818860a5eb0a0411785398eb60bc2298c70f0e3214ca296c5390e2614c228cc52d0a321c8a8adc345050e1032435c11f0786234c43551598e761a9a8a6c0eb281d450e0b08259073e0fa2893c03701ce20da88fc6b9095d43c638a87210a694256038806d00d240f69fd85fa9fe70dac094457389be1ab439985729f531e8c3564a0f920621e2504c04f0096436a4c8c759102922e65218a0f08622822457c0f90afd219e07b857c90af04bc008821c8ddb) (ReplayFast.packedGroup 6 0x604bd3c1cf03a24c94bd2c06f03595e8e3da8974aedb52d4bb696ed04f659e4a3d54d3842e534abd0c217076a0eaabcfc6572e695e7636787e6ae4b0cecb92579b8eb21f0c36357998be616aabcbc10902515e5626b8494aedf1924bb7514d908a4532bb6d6ed2ed9486605c81b0a0cb10ac093977aa0c341948309218af2713a4316572584f65c92160c7130e420b029ebc2792eda1cf413c94b504264f5abb6c73b296a5db4bc55791850208bc0fa578f808600fc15c445b8eba116c93f578d89fa1da2bc4cfa92f121a9aa73c7ab29cd5d9e19e9766af1752d43f3978989b21252a7fc7a329fd5e1e15c819706e94b9e39a92e6af0b168c3eb55198f5a5462bc1d6790d515e063d585f30cba1712bbfc0f501855df63988960a42f081c1605065a432168c2d39216a0c341842d09064aef7195c06081b4a73f1d149cf57758ca65dd2bbcc6d10ecd5dde141840a881b576c9b6840caeeb18fc320879b0e421032950c7a325415dce30a8690aee3103c38d8721102a1e5432245178a2e14ac391576f8b0a1394316576d88ea1c8abb5c70f0e3214babb4c7470ecd5d9e1058376aecb1b943de86c6814706d407a80a2a5431ce435292a10d4d5a761058032889f113cb4e5763ae8659c424a491780e6245c2b257618f3e1b94a45975f8d4e1aac26684730e721252baec7ab0be61f5a08bc4c9022d5d6e0b38128aeb3015c2558032aeaf1c6432257558aaa14b24a3c94712cd4026804854923ed14e61198538aa471f2ca915219a446419c2d29218aea716143165751a8f61c6423f574f80a601440e9447d88fa16624c7c98f0e421902ba6cee51d221974769574b8cba3b42766cedf1d9a197474557498dee1a9aba3c61502c605a40135671ae86024426c9670ae8b4de411b5671842a1a9ab2bc17f081151d63d487410da21ad4a3a87d4abbb1cac150546b8a5a14d4022936aa5331a9c35684d9253251acb38492582fe4eba43dc1950cde57722e4c7b90d26127cb2b887b071e24942e452a184164a82ba1c6ad2bd60852ba0c7a70f623a62b9fc28308aa103aa3cc8d70b0e197ca3c899eab271e2cac9549b84f6526ab9ec337040e5ccab9dc2330f9611bc1d586cf076a1f52b9cc75b05e2565c36357378d9e1d9ab9ac0c103615cce140822d03e94f7e237928309a64f7c9798642ae631c14403572f8cde5cb6329972bae52063c31f86410b2e13d401957298b2a13cc31e572789de030439e8536ae4b081c0fa572382fe0ce4a3652d78ade4b5ab90c4f309ea063c0198125035d5c7eaac9606a77b1d6c23782330d9e4ef2b8ed4872deb263438296f4ae37180c2c7897cae3309e439b8722ae2f4a0cb3d846e9167163c45957158e8e1d4475a55a9ab521d9ab89c1810c8954de21a970d2a6e581a453c8a71331521ea438806ae2355949df950eab330cb42099598ae1f0c441908ccaae1b0ee43d687d4acaf1a4cb2b565382a2594aa50c72729415bee39396faad7b0544b5e44878986121ab41c1512d055c2e0ac903c86df05941b7570982a24c52435c15310d5518e3d59462a8a7015ca2949098e522422960c7b325815bb621596ecada7056cb6956c389965b0aa0dc10528355c1e3d395d4ae0b052c0ec5605ac0a37f2acec74f2b3915ce1338572ab8318c4ae0570389aa55d2ab4c7012ad122a63a388a8a62f00e498b528b84aa4a2ab59c32f2d65575e3a195d6894312f425055b3879a56cab24c1532c9102d607280b4aca30384b28564b829e592ab17c0f12c5d5c060a8812090a7036c4295529849654a29c5c64b27155b9e3e196e6adb7058cb6d56558d06595211cc25b04713fce0b28ff2a23f134c88f451d87a614724cec74b1339553e070954e8acf03b42b3544d8f5e5132617c727185d533621494cc93071ebc4c1497b829225ea4bcc7af12f125be3e0896eab2b0954aca42dd81e20b72b0cc0ef2c3126463e18990a96b1e8ca5a56ff899e5142991c1e926450dfe266837ea58310c496093c4ad6709bc21883f8a52b1a4c94a937aa9435284aeb433d867a5acab7ed36b27a6060c20656fba90e575a9ebc69d0a2e0af20c2c0c109de4aa429b8723030a062424893d6adf34f2c4cc87fcadeb4b141fc56ed8f46084c4b195e904fe09ec019833d024a0df2b75c4ef0caa1902a76d6790d894e66b7587271d525bcc3938ea906421cb471793990e4a5bd46f394ed2df25becb7887a72dd95bee216843319921d5c13c82f0adf30cbc1968d932def5bbc69c54ed88221054a768d38adeb1c9c75483210e5a4e4471753d1a7a20ffa9ccc7271d524e64b79c81f1d594e663968e2f0e5e310c3938ea9042e1be439293991b265a7c6f388251d561e9cb778d39065a1054b788433199208cc3ab82791d4e3984b7988050cc23a743fa92e6ade71bec37c86ff134626844cf894d12ea4a8c41c86b707fe1ff424b849f0c3e3a549978e9cade31be437f9566addf0cdc1e695b4a7331c9c754838127325bbcb76c8251d554e663928b5516a210d42188cc91bce5bb43fb82830e4e1cb47548e2f0eae4e62b77cd930f661be440382171b26268c4d0894d118a5bbc69c832b07720e42b77c2170df21c9c3978ea918861f9c36786e30d6a3a9ab76c42d0862379ca5396eb8e5e310ab74c7cb0d995b9e33d8990adcb137c30b56e3a88e3a9a9f3c26327cd)))) (q (q (ReplayFast.packedGroup 6 0x63a439187c70fe61ce4a8286590b325b7c0d858e98f8e1fcc23e9504b0fb4cacc3e58e7866e0f34c3758d99dae5fd476a58cdb1b2347a532ca651a3e35649b6872d0c9e6332c72c18b28d9638e71d8e4f1c4251dc72658e18f9a163c0a186770bcd637e3279426af7b0d04bde58dbb1b65732c6ec18102f1636e0c098daac3f1c8427984f52c3e00cac6dc719319563666aa85591a55635e0ca8178b1ab1f143ce58b1b1623b0a0bcc67702f14f969df93e4aa3b30b4633872d2a39634e5dd8bb700654a46349874b252163463278d78ad3b5e24b4e58cf86c61e72c66c65b29f5632e2c786750c896326390864286fb010c020837cb18f1d74ae6c7c52b99585eb0b85e6b18b1d44a4358c3932e509ac60d7ff13254af622c92bca9db1b8ca7686a4b10b6214b5258bf98ae524461c58bd832a5cfac5dc661276162e632f9498b16f160c3d38181294a5bac3ca865b2ade376c4d0935eb16b5814a8a58b38ea2201ac58ccd32e771164b9d58af931a4a34b0356f98ea25be2c56c7430e4e521aac4d58913194c2622c9308b15715ec9aa58a98cb64ecac53c8db314d1e26ab4878912ea4f2cc53c9a12b5955a63849568b14b192c3fc58a383a6073cc50c0a901ad508676d94211d0d5be63a78cbca53f5be494f589f9a9235643308d2ab13b13a497c539b8eae4e6ac4dcdfd1c1a54543308ddaaa2b37f4a8a8e0cae331d5cb8c589989ae185ac4bc6170b23179c2f28591095d6256b0c81ccb1271a4c2749524b1232edc5c38b2d311f1e9ca48588d831653f2c45cdf31bb651dc70358898cf249fa974c7f30eba4ba2c43c62b2d495086995864b28415dc633c8457032a5dc2c42c5830f5655bac41c6e30ef5620632a8c1115362a640c253858f8a19ec9c256a58cb63ae499596a4aadf250c49185f32add61fe33c97dd83025baab1ac4ef294a16542cb97dd0e4554d60428045007e01fcb1a9534aadf5d741da956f0b8961f6c3a8e6cb0f70c5413c9364a4ff117493f5879815e0ae2c3bc16d035d61d622e867b24fd204e0e58813039954c607f81492a6161cec078ed4b0e35d64a3d586f88ba4d32c36c94d2fe961ae1608536ab431eb4ad05869866e049c1e88378b0cf1d6436255538f56554c96354b78f8a1d74a5b58658cb62642a5bc67b296d5e2602280430d595a76b4e9788b0c7115c9d6586188ae4ae29f7c91b12861f643eb86cf0efe4fbc352585f857206941ba585d88ba050c33d81d2b0b70ed4bae48eb8ada23aabccc5832f315f4e329866f0c7e1e543cd982f08b20754be983aab0b308b4178585783d20af2c28d851132561560b28128b0a7062c1419468b0a3250cbae48eb89de557a00ac8eb0029613e349874b09d22582c26c1d1264a01bc0d5584b9d2260cc76958498dc611baa85c6932a15611e2f99845a58e60942d458438b56454491e80eb2fd1230e3fe88c313314eb60bf94fc872f03a43d6975d0faa1f5ca0d84cb04a217e41cb81d9009a4eb2c20c64f0c96392ac08d2c530755eb61979810af530654bd64507890a141ab99c459277918360c086530cde18fc3cd95df305e5d3c0e881cf2f525cbc99281ad035e586415997330c19157e19e879c8a0f157c283583f8d0e557ac1ec5832f4560ee384878507f160462c19810b0734c3c09458378aaa1a42c1ac76324c91836337972f0ca6060401695b12bbe07440e780d30c1a0514348808f0af116e62dc8974b06719749955831845e5ce23d0c7c10f420f4c3f8582f807e01040d6460d8c1a180c0a257538c965d4ac16c79f2e8555c63c79570a8d30ce4a34582b89922112c14c1950815609e0ca93aeb04b1b3cc11c4810d4960863de86c4b03f054c2d542d7809a012416b581d8f221e5c3f857cf8d2206bc2f797ceb0371ce4b64581989c62582c0bc75312c1605631587270c965e4c27483f52d514966327855924b1604e2a086b2b0231ee4968489f913e2222c07c6cf08dd603602a80570d99602e10e889f10e95ede0f397b72db15de63a097789117222c0ff580989021aa2c03c091046d60160b697c0b007264c3fe57938b0a5e4abffc7ad2ffd6006272850aafff0cacad557fd84362592bfdc64b18b95fe60f483aeafef07a411b57f58e821b443d486b4af230cec1059790afe71f9c68355c58f8a5712bf8c73b0d515fbe2b080e30ed21c0c28557ed8fce31ea7adc32b1eb54ff69fe81d8afd71ce43525531aa6204babf4c1012be30544af857e7807200f42d74913922623cc24457e58da21ea43ea57e38e721aa2bf0c8eb11195f7e3a28766af471a4cbd15435805e00c4a1a57dd850a0a0401957db8ab25ababecc7b912e95f5e27a84f3067a00cc1038376aa0f1e84a8357d58fba0dbabe9c22d2e5d5f4622c9522af9f046c2d557cd817e5f2e06980faaf9310ac878c0c121e24d929d2c1d1039e034c9d24f5b917e250cad583590fae168c7ad57c7830219bc31f57c5a5160dd2be1c58f0f3954963a5895c8c931924a9256398c0a05aaa7fc42b0f4652d43f3821329fe5174b1c84d9057202f497f57c18ce24aaabdfc03109225d0abdec34300655eee3e586caa9cb160ca7257b18e8a5ec2bdcc70b07fd5ede44c821caf6b08cc1d552c78f564b1abd9c66f2bbe5ca40c757b18ab21d92bd7c66f0302577abd6c66f2dd55e16bc28358af574f44bb757a98cde) (q (ReplayFast.packedGroup 6 0x160c3e7860f28822ed45dc87751ab2105419687fd132a264c452891b128625d4be285ab0b525d74963870922a1627e1fa96578cee060495555258d265492a20c2d907ea191c3278e5309de510476496571ab20604b7586430cb61e6c3ca950d13264a74633987388525cd2a86c5831246250ca73950d2eb95ee6a668ceaacaf0b64a208ec90be61f3c3078774abc71c6c9b2544187ea0b643278e5309de191c99c5403863620aa1fac3f50876500c1fa54218e921adaa01c33f07f7107cb2b43f585b20fec969844507e94b4ec5a8e0c87eb50841fd92d30b0a0fd4a0194a2a493109c1e6846d10560c8418d8c4f19a648f620b920984de1cbca2043f58b0a1f3c30782d917722ed476485f30f561dd46ac98f7082a0cb43fe92d1132a264c1fa88a51236250cbe289750b5616a4bae92c722a310a437d8f3f02a60d4c26283bf18ce58dc14e4775976a2ee421383cd08da20ac19087752bc6319c20b91512412492491e815704a65312969d42107f60b6476d8eb90b065ee46a48415065a1ff4c3992d2af730b6476d87cf084e0f34236882b06365ee42198cdaa8430fec16c864b1bfa3b6c75c87a70b0650846a48415065a63bc3c49873932610cc4a197a319b661cc963542185b2192c76d87cf084e0f34236882b0636336c219942087f711141fd57b99db6336c3d38751100e267c41c89212dde315aa10c2d90c963b6c66d87a70ea2201c4cf883912425bbc3ef43fb8f9a0b64a1081432d32073c0b698f307f61614c7b94a331365ee4c4f58f79c1a3564bdcc415065a1ff44c6862b258a5ee4ba943fb9bfa3b6c6a487a7082a0cb43fe8993131a4b141fd83ff08661c241378cdb2b56315c1da98f588520c4423658f38c9637f476d8d490f4e105419698ef131a4b14c79870507fd63be1968415281a559494e98eeb1e7503494692c5100e0ffc219826f31e3336ca6687deaa2b10ccc5954218f9a0b6432d951502865a64c7898f30b0a528c6ac8415284163ce73b8edb1a9254ce3a787a7082a54cc40258f1a81a192c73b8edb1a921d3c3d38415065a575439798efade21f7c21994cd19b563b641c9564b1d7062cc74c41f0c250b6616c841f02fe114aa86c12b2a19636632d85c2b12f0cb494fc27107fd4a661968d5485b3111c16c929f253210a4c4b45c38f5617cc2c189231286170ca4792c6b12f19e40c0845b03a2073cb0c93b9a64a06aa94cc2d9253e4a643ac9888a5331f1c40f87cf0cf262240c093b908b61c640e881cf0c8a5864992878f0f3606ac23383ab2bda4a62c3ace6d189e3b0c3a2826f0f521b44b5487650a761acabe2c5830be61eac7b38974af03381c3688562adbf1b44bf293890ecd4a7e16c87c7066e109c1e6929f0755518e32a9726a53f19e40c0899124ff0744c3e846c9243105caa242d9888e0b621eac415253d0b6616c83d51242207c93f94631321585ebae83511ecd518e21487c728c6192c32d875928e61c9c3fc8993131a18acb6f54638f9e183c6fe8ed71d72352439385830be61eac20a832d2aca3d9ca64527f87aa248440f82d90852585c2c2864b28c61c9c3fc8995132626344ad8923128618acc7383b508da0bec188831f2dbe49fcc51873f02561d9c3688ec32f023a02b6fc64b0b0a196cb6f54639d063b1477384e90cba127ca3156179bfa3b5c75c8ed51a921c9c2c187ab0d26252619694c92ac9248649082d88a7309e41888538924361d433d8143296e1c3c38d842930ba628cb0c80f1057d0f56b7782d98f8e207c16c84472c2e0f5449089910cb61d64a3987271292161432587f91326263431596dfad4a4cac31385f30f5634ac383834c92931c9c3e7860f1bfa315c66d8eb91a92559420b82ff0b0617cc3d5832d132625d47b384691ea12486223881f0f8e6364b6f87273116085c4908949065a3524695865d1a812526c4b85850c961fe44c9898d2a1618ac4a44921b1b21c9c49056dfb1b25b7c393864b0ff226544c6894d0c565fd44a4d8e91d850f5616c84472c2e1f1c3ae845b12926034119971708de4a0c00e84d32f8a009c1ea846b07ae4b7c06982eeaf8b04dc0e2942905dd51ce76b8e831d8a13a4a394949888e207c22d865b0f8e6364393988b1292248649083b531ce260441c938b2aca35224a4c72708b6196c10b97c52dbe192c9c587f912922634bfa862b31d360cc74058e7aeba5f9476158d99c123554196986e92430eac0138329025661bc39398970b0a192c9c587f91242264ca8594e71d85625e6fe8c571d723b5420b9545310b60f44c9586f9dae16146318e091dce105caa2950b13255d263979710ac2f1f1c3e7986f270219ec0a1879b0a26585c0135671842a59c4ba4586fa96e1f1c3e7986f073e0f5c33d96e73146022cc4b586fa96e61bc33d96e702860d04c518089046d61f612b962eaf8b08cc10b96df0c965f1441d89970ff21cbc3938c62af8b116c32d875d30f95b7e62b98d91a92572494e42d9b1ce0b622ccc257064d0b661e68337084e1f1c22383ab2d32207c236825705b20c9c07a85990e4a4ee40dd81b10c8e196c3e387f91326263431598848b33109c1e68447066e1f1c1d597c505b2049419b87c70fe61e8ca82837708fa1664105802b2e8a0a2c3ac872285b3109c1e68447066e1f1c1d597c52d3211b409287f329de1d7416c83190376) (ReplayFast.packedGroup 6 0x63fc7bb86590182084c4bb58ff92e625d45dd899331be5bb472958fdb17e319ac7bd2590f5a37f476d98ef18ae10a4c798d4907721054c538f5f2ffd63ce190842931e663dc3fc898d251a201c3a88cdb31f709e4ac658f7970e2e2439696ed1c854966197989a97470fdc3d6881f31624964c328ba30c96161496884151aaa1c9c3fc8993131a542c31596a31aa561962c28e090c961c9c3fc8993131a25d4a85862b0e0e381cc32862697471eb4325858531de63dc39387f9132626344ba950b0c563ddcb51865918c22e8c5d396ecb1ef161463198f713262634a85862b2d463b9ac7bcba91756637cb768e4eb18317cc7ba5259b16237f476b872731de315c92c84291a920ee420a95651ebe630292cd8ef18ae3b5c5c38b891cee5bb472186590aea4962c79cb8717125bb4a0658ef84de105c49093bf07f162c61978dfd1c12192c39387f91326250cc58975d2fca37ccb738e06b1630cbc6fe864b1c121c9c3fc898d0c5626544a68787070a5fd470389910cb64d546ed43f78206369c6b583f7313f36dcc23c7a7308b52446c343f78b0a192c081881f1b661c9c3fc8993131a18acb518db107ee542ab51c58513221d643e1865b0b864d54b5143f78206361c3c2862b09d21d14bc983f712b90e1e1c3975caefb09bc271977cb087160c2f98f7512e960969528400b02f086cbfa55bb832a19dc9b695baaaab191cc6e497392e625d44cf89932aa90e0e4a1983d07065d72ad0d5a113195f1633c95e0ac6b1e9c9d155678af6235aaa9c74311ad54362c19552a9c7160cc2353df865a0d729a0d325039d2466424891912fe6112924c4332c0d45f62f985831236250c8be85aca3fb0cb43d391e788661d441389566a2fb60949635115888a4d32885c6611c4141e619b83cd075539b6ae687192d352e9614282f891cb5e84bf247758ea6138c4ae45478eae1fd439a963489d713a4c0b44e786360bba1fac41f29290fce9fc813483c3078441988888207111408143358caa538a081c3f531d6040a199c65b0ea25c1a16cc65b0c890a2e3a48693086625341f983350666258427584e70a8e20bca1089791136091c10e4177845a0eaa081c7cf313e183c3ba83f520f20a2c8858e6d020605dc32a934131be2634946935f1bb610cc65e4177830217cc2c187a71f0e44548be817731be264c48d834d262e16aa0bbd6f923ce1f2c924410387ea1dd43d387cf313e183c83c828b1cda160c88585f3030218641c082c505b2195408184371a1e372c47298df10fe264c0bb8f210699040e2f98583070247f4c6f89931236250cbf385ab0b525d749638153090a1b3c129846f02061054196834d2a165f1479f8ba508d258dc7a841039aa621ac081983ca3fb160c68f8415065a1ff44c989432a164b1cc078e4c85b30b641fa87750f4e1f3cc4f860f20f20a2c7368583221617cc0c08f87222a45f49ef882b23ce0c6cc6f91fd132603a448d834d2fd216aa736d10b0f4e37cc5b98b711a8210cc20a832d0302334c3fe8993131a250c946950d0caa38ec39698430cb6074406a8e6d09c662dcc5886932a4a56ac13783b531ea313ac5bc79b2f7a13cc32258438f4e2014b8ec74f1cd954363d38e6d27be1d3c76188052a16196c2c0863ea217191c327910b0302479c3e593df2df2492692493419b9610cc65652498f4e5baca52865b0f3654349a051e7a3ce372c68f8e211c9a0cb49af9211b07a26828f3d6eb294a196c3cd87952a1a26849af93b31d01442e6f98d411c7610cc20a81812dd6334c32d94cd1cda313c883c74f0e5e5c1a145d0790f9e627c307877507ea0b641a592490b0617cc1458427079a0604236882b0ede1dc43bc83210636442c32a910731ee10cc6e5951331be046c8afc993123616aa883c7fd220e247cc21510b830217cc3fa9245222a06c41f780a5316e5dfa145c7cf05b20cdc1fa87f50c8e109c1e68181036211b407a882b0ede1dc4190831b014a030ca5292e70f1e0a2c0f58376a0f31f3cc4f860f0eea1e9c1fa921123ce55bc2c185f31eea63bc32d81812216457c0e7932520f24c5c1a6899313425556aaa87f8aadf37cc6a0956f082a0cb4396971d31bd479e908989f0eea1e9c1fa864f2ade63ecc7e87cf05b2627c30783f50eea1e9c908864f2ade17cc41585830fea2024c7989a10302479c491876f0ee2515ca73812b039563f63e782d9313e183c1fa87750f4e4844327956f0be620ac18d91e731e663ee32d866303025bac71058f387ea1dd43d3989f2422193cab785f30b061f3c3078381101226840c089232216457ca7380e92c8155be6f98d411c7610541968181294a16043c4521185b2627c3e7860f0eea1e9c1c0834b084e0f3492485830be63dd49169211105663ccc7b8751100e268448d894312ea4b1c129956f0c8e16ac081886aaadf1dd43d382d9313e109c1e687cf0c1e49242f9922d10560fd4c7998f70ea2201c4d0956f0cb60604c7cc1b12c5f58640e8556f9246160c1e684272ade539c3e595930256060401381cb08da0954b1758f7993e105c5f4832108d963ce18d846ca49349246f958ef8f4e49747ba94fb1012195439689a1069a347aa01d40308d962d6bac9441892211fa1e0c5f907821f5a8a8c839253906260c484f50c891dd61fa82d90eea63ac706477585b2627c76487ab0be6))) (q (ReplayFast.packedGroup 6 0x18e463345478eae0c6c33b85eb095206040e7936103a204e439080d3012608a417843f787ee207c1fb85471bfa040c6b587ad316261922a3c1031ad648b4c6395cd1cda207c64f87590c8e382470387270da21fe4ae4944687ef38341c383f725a637cc0818d6b086a327c3e7882b15aa2b640c085471b96376c9ecc64f27af509c9a5935e87ef3834c4d81031ad60e1c21a8c9f2aaa0fda9e7d7e507125fd292ed7590ceb0a04c1845eb8f9219dc2c785ed0bc61b1409c96e487ef19dc2c781031ad61eb456a8ad903020cd40c481cf0c8a372c09f8ddb0e261c8438c84f30e5a509c3a78033132a2634482894d12b64a3440283f705e20bec18d939f1c110fde3a781031ad61eb410b822f03d2381ca1086b50a821b3cc0496ae870f17ac1fb8675070e48b640f8e0931c6622a7bad49f13010e1e3e786750c1e17ac6f981031ad638346ed85f30b061eb4331935f1342248c4a19843070e171233ac5eb07ee163c9168f75103e573433a8e6d1c121cfc3ac8ddb066a191c3938e071b961fe436885592b8d3dd60818d6b0f5a1f3c4158e0d1eea381c9bd899f1072637c3b68dca9eeb2b647ba8ddb1b961d3c3279589284d48b62f583f7184248b492e52e78832521a92ec5eb1c1a308439783f7020635ac3d68ddb0e9e201c4cf88392aaa1fe2916c81f318e57347368e09193e1cfc3ac864705fe5e02908c59b12e93dde3a194a09eeb1954908476d8caa63722f5c7cf07ee53244158f770f5a48b4c7785eb25ce1db430793d71eea509c4c9898d251a610c764971d100d3dd63e7860f279e497432a8e3b0b0617cc7ba8972a4bb1f3c307925d27b217cc71d53d78f9e183c62798c132011db63e794c9105648b47bb85eb0eaa63bc3d687f50eda0c84b939427131a4a349629403100e56b43a796f9082a4f5c69554039eee1eb4a6487cf105648b4c7785eb0eaa1db4081972731ba10a4190978f0f9260343fa863919d60f54bb68d588c7313e419084290fea09e4b8c82f109e618cc31c978b2806450c0e7590584e21dd2b93d3cf31ba1954b93898d251a201c3a78e20ae4f1ff420a86e30fce347a9e7ce530caa4f3a3b6cc670eda509c4c6928d100e1d3c61c476d8b1e1db2973c7cf07ee5324415922d1eee17ac3aa98ef0f5a191c32795550c1e4b9c9e793d91c76160c2f98f7512ea2684b05d35f1c414f663aa9727295a4844a3e877300aa1b229e7cbbb2422394a973c7cf0c1e1eb43fa8c67189e30b42c185f325ce3dd4135897511b6268420093cf02da196cb75521188520c84bc787370eaa1fd40c2476d8fea319c6168c39294a4b9c3a7816d04d626122f5c7ad0eda17ac5d192111dd6582c76152118f5a63bc3b685eb174664041908429242219549ec872d284e4df44c9983d1d9148463d698ef0eda17ac5d199010f9e183c92e92110be61cb49be8ec8b203319c627960b8b0625ca2f5c76d0f5a17ac77598dd0caa3934a13898d251a201c3a78e808bd763bc3b6858f0bd60c8421487ad0fea040cc6e865527b21cb4a13937d132a2534a868ceb07aa511cbce8d58aa1b1d5cb8c827907624b6c17853d99ca64dec9be89a32de2253420a8d1f2b1a1f9c13c86cf288e32b22f5cc6718c217aca86476db1de191c32798dd31ee10a4190978f24222e9c726936527b21db2908d60b1ca638ec908937aac170c8421493650eda09fc13d85810b2e1654a85960b31a563de6338c612a1a313c9bd85812f4626823b6d78f0e6e1fd4a568335294a4d943b6865b02da09ac20093cb134e4f3c5dd8184aa1b1fd46338c61185a1d249bd94a5133e05b4951898512ae09ac5f4875725cd53267bb922d103e638cc7798f7320210a43d698db1746641432a950d1c9a3b0ca13858329915436c8387270da21d043fc950d0ac626544c982fb129a250ca23970d19a663ec6a059079c9e3b14c429426b20b1f3c307922f24ba10542f98ec51d86350439386d10e821fe42b1899505f62534ac6944704f2334ac81c7192e25640663187270ff226544c9894d3202638c63059018da260f4a238c4f318e2fa2c7bd8d931c719e44c855358f861d64c0687f509de1cf4a9a8184b1b3191c736864f2b8b61fcc714f77a45a040c3e798ef182257146db882b0f4e6364c8087a702063ddc9be8cff082a5bc2c6cc32108526344a6693652df21c6cc6c8806ab8b040c968c81f1b661c9cc7b87f9132a264c4a689432b8a36c43d492d0ab8b040cae258f7820661fcc68522d82060cbc1968cff0f021f3c9168db7105663dc7bb99019b621d54c4087f931fb263494688070e9e361ac40c7f50e4a1cb439798811af13dde081937d1eee1cb46bc58f782060cbc1968cff15362a643c087f50c8e63447bb8db10eaa4b9cc6c8809100e196c3a8972b05023232c6cc7350fea267c41c892131013dde0818a9b15324dec4cf883912423dda916c103065e1e0440f8db30e4e48b43fc969b932a264c4a6894325a236c4ae2c9910eb21f0c33a98d91b394b4608186d10e824b1c35987d31b3a125c2f786752b8948b6081832f065a33fc2138a9b15321f3c32398d109de5a6c3078d9d0be648b420b8f77adda30425d1c7cf0c1e1a4c7ba85f31d850fde3e783f7174620ac92c98f731361eb47bb85850c964b4420a8d59292234aa7bbc7cf10561eb421385850c9663bcc7e83212f1e) (q (ReplayFast.packedGroup 6 0x4ae43b953838e4e1fe23b9c1dd27fe102c38d877308121e5c40a865b0652527c9c1940d291a1eb461787f928e6161431c547383ba1dcca4f9383281a523461787f9131a18ac4c9894327fe102c38d84090f2e2054a398d4907724e14bae96a4a7075234a3981dd0f9e4ffc39c84070816102438d82890f221e5c1a39382a93f07743b9818b0816102438d8797293b19e440a548d903e1dcaa39c1dd30c61dcaa30c26325fd4ffe0bf81dca7a7021c1935383af125efc9c1539b86424e424a5c41929b63da4ad04773a7361dcc9e9858503ba040c3e7841f080e4eb46ac83b906564ffc72998df1326250ca85975d1dd63b2441587c912954ffe9e981dd275a107c0bf8739080e4aec205840905121e441a397bf31a54e6e9e987730c32077420f939d02da4e6c72993efb1be4cb4bb7539b83ba107ca4a87970f224e740c18187080e53443e7939b27dd4f4e3d68773252218649e9865903ba52640bf865b25765e9a9e9d29127fe077420f84070e721f3c1fd817f0f221e5c1a392bb08165e24bdf871b05124e0e9e99382a7ff1cd43b9861931224a443d681dd083e101ca4c83fb02fe196c3c883472576102cbdf828903aa00ca9f7d4cd0e725efc9c197890eb64f4ec068032a737077420f840705060c6c3ab82f305061fdc39a98912dfa4e6a9c1c7392f1259c4bdf807b00654d0e3a1874f1d054a469d681dc94cb014c02881ca92971b8c3aa873328f629944a54ba3808a00fc29b4a65ab2a5e0a49cd52d13251dce0ee877312723b6c75c93ad1a920ee4bae897f251a4d7c73b49398f9e20ac39981dd083e62340c592bb081610249ce871b0e421e4419487970f361914a55948d0cb653b432389391ab2319c7648eeb310a4a7249cc7912f120ca40ee92bb0f5a29941dc9291086a4c2c5d18938a523334c67285830d262462532cc7d086a299249cd51d13421064bff477383ba107c3e7882b0f5a040c39992911db61dcc72198df131a4a349858cdb0506525418d875705e21e443cb94ed12714c2e21a98b28ee72e1c5c48733083e101c9858ed527063524a68949d0ee6336c62b8647086a4d0a9c1ced5170e2e243d687f707720cac9c193d32736336c21a821b26f64ffc1c853839daa101ca53946118ae336c11e8419086a52ea985c733083e101ca3983fa8ee71ccca7e930b030e060c3908033254212443b9852ea5231f3c415873303ba107c20387ad0b1e62340c594ab291a4aec2058409273a191c135871b0e421e443cb834729da191432d938327de394c7438eeb0e5a637c2719290a7df5be44025383ae8659e42c781031342267c4a18839291e0ee4b8693ef0d9e17bc35385e9042a02349c1548fb1be347aa46c18b3192102aa39c7970eaa60341a3879b0fee52ac5c393d327361c8ca3d82892eb124662f98918a8bf0c44c7d54038d4a59e4a3f53cf8dd21b9c04952d3815e142a916c16f02e2076a7c0c58f29f13d461dc8431065e1e9cc5395692ffd18f6218832f0c7a190c32d816d304a2022736c26f25812ed62c285831d7117ae09c98a28b8b15646ed45478da21eb49a389432fea0e243ea43f78cc6376a1c3c5832c6a268449189430b890de62718765291e152a0eec103070e0fdc2a381dd06f2369c325881f1b661c9c3fc8993131a18acb518db1302a361a1c1c6950d2e3cfc0edc83303b50de61c383f7176a10bc0ee85471f0217aca5b85eb085e0cbc73689931ea2246c49189430706160c2f985c52eba556c2d5865b076a0ee408d94ef1aa61e2c3cb842706f139b6c6f8e6d0e4e61bca668e4e8bd710bc66d864b0bd53e06b7389910eb21f0c32d94730e4e39b44c9898d0b86621a736c9210ff2503432598f0976b207c0ee4639932626344ba862b29e517163d685f32eba0e2c2e241dd8a8e040c0ee989f1b4d07762a387cf0f5a10c42178edb19d618e441541db9112019e0ed806703b918e65da831b0eae192c2c2832f132a264c4c6890d29b225d43158eeb0e0e1c0431397530e661b8c32d816d0ef615540e880c51d0e501c2a787c92919151e08185470c7239b46ce87ab103e36cc3938f811242637c3fc8c111af2191ca9a98d89f03040cb4d4e6d8c72151c7364f519326250c4ca894d1d863b14bfa838931cd39b6197881f0cf22644736899312461eb43e7860f030261fcae281cf0aea1cb40958f510b0617cc1c185c729ce25d474085411f013d464c98943132a256c4a6898d1d863b14c3a874108525b7a736d8df2b8917263a585c88c73151c08186391b3a36dc2198c8d1cda2634946935f1b0d39b649098df182253346bc46398f9e151c30784311d9220ac218842f19d60c6c31c8bb59242637c63394cd1ca518e63b085f30b0610c45dc8bb5085e0cbc3d6899513262294491894312ea5d7496387090df63d441c583bd07760ee436785c71ab21f9c39984bf0f46319ca2f86a7082e03940fb82a28a8f040c2a398c72b9a39b440f873f0eb2191c2f58db3191a36c439386d10ff2158c4ca82c930d917ae2178ce719ca1c9c3fc8995132625344a193ce8a8f1f3c41581030f9e17ac54c8a9b1b6e10cc64685472aaa36c43a48db10d2619dc3ab831b0b1e1fd419a98811af21fe46c389952efa3044214950c8bd710c42178ceb0f9e2edc5dd85471dd61a4c3ab86770b1e637419a8e531d0e637c3a589952efa) (ReplayFast.packedGroup 6 0x11b42a784972da251fc3d191428a4b040c41485251c2d0a4621a842d10521eb4ab787430e4e0a442c2864b293252443fc865b132a264c4c6895b0a8e18ac4a5925d0d9e325c6ee8dc32ede05b40e781d1027e03543e494ab0cea2aecbac494b8f5a195c92e86cf192e533460c894b2e9e0e5cad38abb2542341a148c7ad105210d4ab787430522327292ec7270ff2264c4a187d52712158a148c671159a2b44393842d0f5a0e5c1488dc931be26544c9895b1286151c6ff87c90cea0ea4bac8593295652242f143a982fa03540e84291885a19c41cb8acd0e4e1eb432b82912b4e1fe44ca899312b6250c2a395a11bfe1b3c3e4925d29550e5e0bd813f039d0a46a668c1f0f5a0a4468683b906564a7420c8993117e250cbc242918cae569c3388acd15a21c9c148898712b6046436787650ece155417d869107525f34300860501250a4632b95a70ce22b3456881190d9e1f4c3ea85ef076a1a4423692d50272049c0b541f59532040c0fa8e050c96040c4148e170e4e1fe44c6862b1326250c462891b132a256c482858515d214946e984e525865dbc32d816d25a61a346f18559273e0a4468a83b92a320e5c79d42918e8a15649cf87650a161b3c3f38c27052e0a447b2895ca5a75f3c0d8855525a50cc634b83311091149632587270ff2263431589931286246c4ca895b0b0a1eb432b8de30e8a5e4c9aa816d0cb65cd4be781b12b42309c292851f0d9e252ca7a8d1483eb20a43d6956f2c0e267c41c89a11286231445f89a312b61d0c3d687271eee637c323864b1b922b4456686712b421b3c3688dff0f92569c08c8d0d07720cac3eb8391072617bc2d1821702560d6c36385e72a8207dc38d879b03e9569e05d817d0361046639c87a30d4a1244353820b2542164c19e812502f604fc08c55a18fa61d942f79836ab17164c9b598b50065562605d84f10a69077639c936b03ba00caab7ce012922377aaadc7412dbd17ae04385eaaa5b1b444bc4a99820654b454c5535830206baa96c6530702547422481810cde06c431f81af2c32165c0e6952182be0512a8ec65331b94ffe3d195810e7214d429780bb09225d9c0194a999532040a9a0c653030219bcc7c4a998ca62a640c0866f268206ba54cc65307020604c6e866f0c7e06bc0e78597024e05120eec4910a5d040e08185c303ba4ffc2e181031532611c6d34a998206170c0ee951d088235ac2258c8d153210b4214842718225d2467f551d8b86040c0ee8a99082210b46db87a72a4235aca8e8d9d0b061e24196842719fd5486208842d087a10746468c110ea21cbca4353ff889a36da54cc1dd089a170c0818db70f4e4ffc08185c31b6e1e9c0ee8a9b153210b4a90843d191a1d44403899f1072637c9448d78aa43040c2e18db70f4e1f3c41581dd085a35aca8e8d9d0b0617cca908d7931a21cb4c6f897326fa264c399832d1b62246c67f86e30b521e8cc1155219ad636dc216844903025be43b988071822267c41c8920aa3b040c2e18db70f4e0774216876d1af263f4c6f550d87725482a7cc73329e71e8cb4e54edade2521aa47c585291d539e4c68705258a4f12a64c21b1152319aa5dc271293d0a7e13682ff053d52ae3ad95a68b87077421f85c283b71a5434b81db1e81529e4418066a93f0fe49df87fe8b87077422685c2a91f192c4b954738426617a92cc3bb2db1170e3e7882b28e610a42e187ad03ba10b492c83212f1e1124c4d948f19d63b6c2c2864b07aa35643f398ff0dc61a4c775548fa91e5034a4f858512e725cc37d87012b121fe2a4fccdb31e60f546a4548f864210a4060936512ee09ac10996f92582105469594911a9151ce0ee842d28e6170c3d69259313663bcc5f548d82da255a2e1c1dd0f9e170c226882aa71b046c8be530babc60612948c64f1eed24663a196fa8b87077423087ad03ba10b448c844d089206042e187730e6e0c84948930b19d635647068e530c9e0f52985d56f0b064e341978789082a523c9858c7ca71b372c64f98df26174d2c985529183020774224867726c21c841d882bf2c320734029813f0412587a7a8c8bf06ad3c8620a8f5092331eb40ee842d0f9e0d2c22684490302170c39b83212f1e1dcc948860f271a24647068e531d920cbc32798df0b0617cc4c998ff12363c8498bcf3f262e5e6248cc7ad03ba10b49858807193e32b46698701065e193c2c187a312314e364d0899f128620e4c6f8e3b2f3a4b1a948d78f0302163c33b936103121c8427983b1057e081cb0c81cd00a6562a3b9c6552e69170e3d681dd085a51cc2e1929131be2634946930b193e1dcc5f445c383ba10b4a39818109f213bc32a8735294a5bac9b081af0f1e1e5432d811b271a26844cf8839291a0cbc49098f7189e1d542e1548da2fa37caa39ce0d25a31dcc63352919b9630b43b9c32f31dd0ccebac86cc83bb040c3b9929119fe4b446d3864b0b0a0ccc0ee87cf083e51cc3078d9d0be61eaca4689931236250c1a696172f315236a7592b9182151ce3258d87103e13a46d987270ff22634315975302da4e16205871b27094b4619981030ee64b42199c1030ee636dc3d3833327ff61146d3433382061dcc0ee988d19fe2a6c54c841f03164a2495d939d081635e46088c8d2bb61cb420c83328ee7077420f87729eb71eb41dc8f5aa78f1d749e3477383ba))))) (q (q (q (ReplayFast.packedGroup 6 0x10c44a596071342267c41c94ad0e4e3ddcab296930c8e187c0d881af29b2030405e8d1915f238c43f394b5024e561a0fac1f5065e10c44a59607133e4a8c20086ff04d60a440ae80251072268c4ad8743295a1eb4ab296930a123464a668c7683eb0cbc218894b2c0e267c951840104de09d413b870b0e121bfc148815d004a26843d68f7712ea186c2c6858b0b0e1eb4b0389a1118a04b44d1890d0e86276c41a882f105a228447e892903ea1b6436b86d1043e12941c883bd186a20dc2ae854a83eb581c4d089431346256c3a187ad0eca1f4cb8f84c7077a17ea0aed69b004904b6026804b0731034634b8695105e20c447e888510b62144253806701a23cdc77e868d2cf201bc79d8f352ce63be2012d4ad07d607d4218894b2c0e267c41c87ad12321c9c7bb95650c8e124c0ae816d07e206c40d780af018202f40128e2d1a3252d4bc5847508ee18f2012c11b086224641f88f770c8e1c9cb0389a312b61d0c3d6812d0fce52d4bc581270d9e009423a847726de1d9431e86e909f64a5474f412d886224641f8816d1eee191c3939607133e20e4ab289a11246268c4ad8905251a1d0c3d68d3714a6295cad88d35025a34a20aec4312c0e267c95189a312b626843a194ad0f5a0cbc200826b0e1225d42c0815d0a131f9cacb958c82bb5f1c69b412d8cc625cc2ac939f09c61e0c34a86970eca243c28486d90dae027c06f848b11de23c44168885108204b403393e30bea0572249c94b08623ddc32387272c0e267c41c95652ae62464a5683eb03ea268c4ad874317f227744ef8c412a2e05b41f881b12b6206bc0578c3f186a049433187a3262e124c61453178862581c4d1895b121a24143a187ad0702138c98b8559252a1b3c2a58509188a125c240947f0d4a1e54389863caa2f310432384312c0e267c95189a10f5a0cbc200870912ea53ee2c097c6a62f1d942ac8c348927124c05d95bf254134eea8b862e92e71cb4c0c494b88621eb4197897329f6252c5ae8b5f262e55ccb498415188e34ec719494ba9f625cc21887ad065e55cc414939916aa2d4462193171296105471796ed1a715a4e396894aace3221c03354fbad3625caa7ac829020525cea5684310f5a0fac0fa897329ea4c5cab98415188634e419096930fce63ec4d186cf0dc633244a696e292e725cc4148b5d16be38cc98b9573082a311c69dd6ed1a7525cea5687ad09f220a475093172ae6194c20a8c471a7659c43f38213296a5e2c4d086cf09b2525c27989430faa190c31e83b504e25c3cbc3462593462684312896092971934a7d942712e6188c4c6928d258a252ab4dc4310f5a0cbca475693900e1d3c73056718862201c3a78e648c4b18944ba5573882e4c5aa39c7e7042652d436784d90faa0ed41ba957328e5585e38c8536abc71d4413889609ea33d4446d55db8f061894ae2c26f0e56258216cc58105b14ffe9ff8661315556060298051039953d62e18ea8a9cf09e415d54ad88224c5aa46c2790eae0c5417849a7a796269c46f883b0b0e197c40687038e0618baa44c6d113394ffe3a7866110194c5e3d68f0ea4bb1d3c331880c9e4311240e74f0f865e10c4b7887fb29ce53b268dc7c9189b1d6c3634bfb8112021c1f442a5854a0aac391498586d606d24a5d731080116b6084975a870f04e409383df02d507d64018103105207d41978431070e2fec4a596070b5a346a4a5c431065e1eb475e858331de25cc62d864f1296391a2d6c431065e1eb41c087432c0e26844cf891b128620e4c778f7731be191c6268583258e25d436b8709130a05b434a85f30b06040c3e781af0236049409385ad028a1224478888500ce3cfc78786852bee3d0c2e08f36989b2db45b78c4d2dda38e26a1c5f30206191c345931697f720a45fd8d431e4235326a1c431065e581c68dc99f254620e4c778f211eee637c5fe86471a3a53340608d1b18f52fee5fd84311eee191cb03899f1072637c393832f31de4a8c4d089431346256c3a187ad1a8630ac3f386710d9e56826a1c34b0f5a19c4ad395a10d9e350ca66979f291a5fb26a1c9e513c6046268dd48d03612fee414832f086263bc62d87ad1296391cc6f898d251a201c3a78e7a92975334bcf8cdf02da0a421c3c80303ea040c414951d24ba350c2188f770c8e581c4cf883931be3c8419798ef1342250c48d87430f5a040c1c385830be64b1cbae89750db21b5c1de87090d2a26140b681af02364c944a585ac870f2fec68d83870d0e52b26a1c431065e1eb47908d430b0625cc32797af1a454976081951d0702194c3378181036206bc0928127028a2a660e681cf089258621c3c32f070d252e01e848911e222140338f311e1e3cfc232804b0d1e3c9c42080ed1e75124e2778739017e4ffc29783dd09264bfa1c3d3db2bbe16040b689750e122612148c7512d2507d654c8103105207d41488e051c2e37ec393864b0ff2263431598331bc50a463d68291070e5264a48865f1bad0e1e6f8894b070e450e3318dd892972b3456895d71eee2684323864f12863724bae92c72b4e0ed41dc86cf1a1a4a84292c7a32b010a4670098b91bed07d654c810310521eb41c087cf03ea10b41488e051c2e192c39387f9132a264c4c6890d12b6151c3158e130f9219c42928dd309ca5dbc6f1816d0e8a15649cf81cf03a2497417d80c50d9e) (q (ReplayFast.packedGroup 6 0x946a8894b1dc6167e1dc98512d2916762e188210b86109c2ce80d10c8e124c012864f13b6167c33787a316322c74b94972d2f160cec1058c3306ee24841da985093b75ebc720459faf5e16762e18025092603444a584271dfa191c3d6832f1052192cc208ee3173e2e6c393859f0e1216743d196ed0e72264c4c68c5f22fa4b1420b811b30ee4a4a4a5c64b1d8124a6047892891eb1134a4e45c781d25fba068c0d10777208408141db83025292068d4f501a2170a096c7970d8d034606880250ca604b456d899329f6250c491891b0ca61eb419789752fce3d040ed85f32f325d7496385a91f0e05441dd84c50d1e3e0c07594c10adf013c02585c683b7194c7a080250ca61864033866f11e904b6bd780d1804a124c77e87ad065e252c56d89951326229448d894312ea5f9c38486fb01a22e747608ee30be65e64bae92c70dae15bc08d83b5077a0eec3678d510fce109c1ba8c5f03ee105c14e96371e5d034619787ad004a2b6c4c989750e0e246cbf3898d066218aca6c86392ea605c40b781db025a276c0128adb131a4b1452b849301a23b424edc5f30ade350a068c02515b6263431587072ea605bc0b88995120a124c5c18e411a52109c0d384291a8e03442b741db804a2b6c4c6862b065e1eb44c989750e0e5d4c0b7817102da18e432d86fb12365f9c4ca890514a6076c9698b1a929700942498efd1296264c48d894313b63b042f987390ade538c3d18d5093b70cbc3d680251296264c4ba870712365f9c4c6862b118a195c529975313b63da24a5c7f90ffa53ac393841512953bf62c285831d8138b622698da9a775e3c3fa8655261534d637186a894ef022ca584929810e15e2249c5c32a3a124a487c26f2f55124e24985c29103027c4404875889a5b9a249c8210925199e41085c28927124c2e1456f8f5a0ee420a95430fad124e41485c3004a21d477187270ade243cc20859d132a264c4ad89430c8e1c045cc8b9d0b621eb433884932b4217bc2fb85f90b421b6434885550ed258dc7a18f350cce147c49f8ef901ca2112487c02510ea15bc77187270ff226544c9898d12b6250c962890f004a1a4c76f87c90e021c243938b9b0b621eb419786711252354420a970d14ae0fe43678ce3085a52ac1d4867507e124a65cf8b9b084e51cc62f84171ed63cbc33397e100cd243e0128f410b62019c33888f591063e2c49e86668adf009443a8ee30e4e1eb4197856f0c8e61042cf859b0b3a264c4a184928b3b2e7c5cd859c89272e7c5cd87ad0925167ec208727173e2e6c424898d0b3b5594490859e8adf009443a8ee30e4e1eb419787f9132a264c482894312ea15bc32b859c8adf0cbc3d6802510ea3b8c39387f9132625d44a18995120a15bc2cece4b11ea1674bed8e7e91eb00943d687d70fa60ee43678d510fce317c73f826f0e8a25ca2b7c02510ea3b8c39387f91326250c4ca895b0add167e62f96ed1aa115be5cf8b9b0f5a15bc249c7d70fa60ee43678d51084e124a2b7c6710b022e7c5cc8b9d0bde17dc2fc859f0d2239fc2aa85690ade1d143b287690fa21b4436c8edf2c6e1f2482191470bce4c941ee92fe90eb170c2c285b1004a1eb419789290c8e195c56d89951326263431c8905123622fc462894312ea536431592c506625f9c38386952ea605c40b7812d14ae34a40d38427085234d443a88f5105a034443187d7121e16aa47ac7ad009a012c53b83b90729034634a883101a2221c2ac806711ea169478048758f5a2c6c693883510660ee4b868359114221d436c897b043e0e5269ac7ad17a2357c41a83b92e1a0d5c4a087d7049a17dc36d4d298d2a1a347978f6500ce220c49e882d0cd62c6c2ac8bd0825b1a5401286470cae2b6c4c988c50f5a0cbc1f7812d106220b444380671e621a2c346846508c63cfc79d8f271e5617e492c4c4584a256ba52bc32f286524a6325892914a710442c280250f5a0cbc3fe8993131a246c4ba862b2fce1c1cba9846702e205bc2138f5b14ee076a494c64b14a616143d6832f1251294e3258585004a1eb41978a5714a62b6e3fc94270e4e396252bc585004a1eb41978415082e252c39387f914a7264c4c6891b118a25d431597e70e0e5d4c4edc3ef02e205bc09681da92972f4c5e78d5f2dda31b2494cf69109226343fe490f877a0ee408f47898302073231ec27107f11886394939e8c3705b4969458ba5464dc469d4493ab4e046223ac67d03990fc61cb975887271d0c3b241f58eaa620a0aec0e927da0c3a012c4311296581c4cf88392d2a057401285c32ae6310a0aec4311296581c01285c302ba3ddc32387271346256c3a194ad03ea05b474e8b5516a234e439d85090e361c8495441f58862252c1979607004a170c393899f2546268c4ad8743295a100413585091a710576218894b1eee191c01285c3295a0574c3b804116aa34e4b76940a82bb0cbc3d684312d26252c39380252c0e267c95189a312b61d0ca568291080209ac2848c7d299a347a012c32f0f5a10c44a59607134223144a1802502ba07d40b783f107725c341c987d70dae124c2c384150f110fc623a81f502da0574012843112961d0ca5687ad065e2464ab987271eee5a4c1f886470c424a540d881af305e277c5fc8c29188a049409380bb017e4f3c9504493829e2b6a23ac02503ea05b40ae832f0f5a) (ReplayFast.packedGroup 6 0x4f1c3ae80c50aa2153c32d881513221f14774849f1d8d031e40f8eed1aae0e64bdf898d13261cf40638849092e1d14bdf898d258a264c45f899512b61c9c79f8e0b082a0cb44c887590b861b3c3b3876505f615742a1848d19d209e415d81f7289211b2246cf3f1c1610bc138925d07fe3bfc0e28f152c823cba063c4f9103e3bb43a28d5707325efc4c692c50c56265448687271e7e382c20a8993065a2ec45d6884913221d6432d869d19d209c492e83ff0e0e1a5434b8f6310ea19e42a5855328fa3b1c76c855b018e3d84c19816f250e123234ec7f304f24f1c34e80c509c2154a92ecf3f1c1610bcb498db531123b62424cee9258a3cfc70584151dda0cb4755983d302a3b1c76c92e924ba33a40b6929e87333cfc7058d5707323194acc85bfa796266494e4399903e3bb43938f3f1c16355c20a8f5f2f8a0cb4bdf97111326263467488c50eba5f1c6da97cf1db2573476387b9073221242df867924615f1e79f8e0b103e3bb43938d572e2233a4be38ed92f9f52dca668e851d8e377472857c78f8e5272be2cd571e7e382c10b97c518ca207c77693c919d21c9cb884f51865a543c20a8f50a79309e49e457c59aae5f1440f8eecaf8b3cfc705959927962664bdfcf3f2d2a382a79fc17f083e3cfc19c843f08113cfe6ab817f083e4e7467486131b6a5efc774821b22b608f479f92b918ca10fc20c91b8af7f05fc20f8613273a4ae45d98baf087e102419c947ba2b6102420587910f2e0d1c38a871b051251ea1a2c345050e103aba1c33f0f460f3420d837691af124429b4703a51a18ac2c3865f0e06235a99fc74b267d3cfe79f8d57085a4eb29b1c7432ba93cfe1a592b918ca1cbc2168bb3175e0fec3c883290f2e0cfc1a283471b6a5f147788f3f1db23a14be3899513264d8cbdf94d90e2a1c6c14482831dd251ee019947b08e65d0abe3d2b9253a31929b1cbb3175e3cfc76c84e925723194397899513262634bdf94d90c563ba44c8865b0c5e05b49b157c587f63a1419f8db50f664ae463284190e5e2ecc5d7874f2f8a1d3c19f8db50f664ae463284190e5e3b6433095d4af8b06549b6865b2ba95f0e2c3865f0f624a5abdfc5871d8e1e0ca5b8ce9313a3a129e4c75d27914ae621f92b8af5713a474256f58fea5f0ab78c44305e211aca14813b004d23863c3877f0866238499a490b95b6242c2a954edade253b4b7a87faaf4f19dc955437b8f46010c020837aa8d305fca3454f389ea13bca7952a9866e4aa293fc3cd20f20604213927ea9ff4efc31e54d38e7653fa919c7470e4e1fe44ca88ad05fe2594a698562a0e341c42d392329127092418388b51126211400381faaeaf5d5c40a57a18e7a61aabc3cdef082e312abc2c0d1082e3052bc1c75528f55e062fc981f0fb15d9ebb3852eaedb1cd42b684ef0ca214babb3c1a90a655d26390852eae77040c756573584d64eba6dfcdbf01a2385a223c44713215cc6c70932f09a2262ab94cd85004a3762a2fc45928bd5c9e668866319755c769bf8d64ae1f10d47bb56e7a51a4dfab6fcde7004a364ab69c2a301ca0a72b21d64310ed5aae3c8878f2d555abe3c8973a8af715ec94a56aba69a0ed43eb85ef12fa040a99ec43326795a9618d969c9b1300946c4533d84e24cf2b51c30506065912b4ec44908d95a6e9a5880aad33105c78753c1992210c465148099016202438293c0ad2709c4275566b8c963aaaae4d32b0c96516aadfc78f0f1619c42f655978cc24e3aac3c89511a155ce18085610ed1556623183aeaa871ec4c5c55178e86202aa7dc26d05fe5aaaa7ac5850c965742a73c70b2ea552c6c098764a95b1ecc78754a3b11219e4c8146b59326250c4ca894d0f521e443c586b52f421f52a4ec67929dd51fe2229698a8e705b49f7532da65a637a9f2d3e51241517ea9195f9250550ce3c883faa84351bcc6f53e388860f3418d8e06a79f1ea439386d12b9d4c5e39397f52b921fe2954c3cd22294a563a78661100937a62748de89c271e3c7984e118f4e5564b1a4e0f8e8a1d1c6614e07884e11b26ffc7bf0fe12446214832126c9232646489109beb1374b354de98e9e51e26e6ce071b9a20847094ddd8cba24ca6e6ce0f1bea1ec46f48dcd317237fa6e6cde92f5e3734c6f898d251a383c6fa935f1bb90f5e09b83d70759383e70392951c26383c7088ddd262e37fc3308de90b0a4aa4a514e0f9c0e208c707539f8f4e201298bd51d1c0d4c2e405938b133d383e707872726164aa46f4530ba52a384c985951d1bfd4c2e9b98ddca553193c3258dcd116637fa94ac8211c0d497627798ca9eeb1c9c3258f75258d1eee3dd881490af21cc44e8856a4b3025c064517d83b24fe4b114f8b8b9e1e727c3c83b31853e062c3865d26a93d6e32e94088b93196c2e4484781fe211a18ac279062a10acac64f4389ca258279fc4572f893cde12996d283eb1ccc0fa4f35884a517a798c6532f8d350e3d8925c9a531fd47c04539888614e256dc7af28410fee21f83fa8b3b0f742ce4a538622539a4edd8a301e2074a4a5c64b0c9e391a333c4db0aed18e62c2864b0c721ffc37d86fd12ea24dc94745c38f86619a2cfc2291a351676130837489271becab240d18cce170c012849301a2252c4ed859d1052193c693859f1cb1276e3278e409297199c08188292f5e0344325859d0926))) (q (ReplayFast.packedGroup 6 0x206656c8819158a550c5774ab99d1a2bbc55f8ab926ea2b44339c6731d57014402987889d1b208456c4e8589c6567272bc7a70f522bbc6f48dcc9ca31d3c9cf467395b219cc3378ad08ce719cc3258ac49bd31d643e1980c8ce72afc33986710cde2bbc5648de915a11bae37598209c17010cb2f4db589a25a14afd4cbf80a6015c2f64ba986560ee4ad544559ca2382c32d8455087e36d222ace51032a196c22a81d52bc24e845d444559ca2065432d8e852eea3944742845508a210b42088e57131a4a3474698d7197e36849bf8cd4997f1ec433198b3197d3a3672886531d09395e75586631cae3a32755d7a91c4a637c7324e8daf5238f4c6f8e969d0b115422881950cb63a344cf883917522eac20684111d093a36673937f1b653a1674186631d8a395ec6b86470ff9032ea2180ca9ca338247058e171bbe198ca8e8df69c1711347054e1583024d82705c65b1b7a20847044dbd832a5dc43cb879b2ead36d670b8bd3179e57826aec54510a533b61c6822098d7015cb444ba38e421c545d14bfb97f611b25e6c41f25112ecec6587192b99269e127940091eb48d483985a52489033603988451206217406684a291c3031c6de80c71b6a38544d38ee111c231ac13784170e5e2ecc72b8e8d0e9e266c274874f11ea1fec94a899517971df44b04bb39766031a470cbcd179623846ae8bb32dda395a5d9c9a71c163b82470c4291b6a38544d38ee1082a39443268e57299a2eccbcf8ced1d1a05b4138875109d2198447093e09ca336d470a8415134e3b843fe898d0c564a344c48e8c9c174dd47464db5a7524e9c6da8dbd90423bd26dacced1b7a1ecc3a8843502fe10fc95d93ad18d635746abc72f25cd34a63269426934f194c33789a699d31064aea4c6588625eb21ebc7950f3611141eb49a790423bd40c095b12bbe3b3c7598e5727b23a32483c3ab03720eba47ac90711ea3852483d3a719da10d49d48dbc91eb267c483841718d65334676827111e9241e41c929b11eb20e447a8dbd120e269caa28c6a934f4a8c4d38d5d065a0fe45d9c433299a33b24d3cbcd17965bb2483c417082a31acb778d5c91eb4a8c5e68bcb278a4a7c20a8c6b2dda35722c5c65f0b0e269c2c58401133e1c1440647c7ae6234a49b084f5316d0a2e3da933e818f031c76c87c730fe0a2a3e3c28b018e3b6479f8e0b1ca21cb43e38d57065a55944c989070f2a163c7558ec7307a3ba43ac88f4920f0a2c0638ed92946241a5d8c0c50aa5241e79f8e0b1ca21cb43e38d572aca263496284150516031c76c8db514ae33a4a4e878b0f2e3cfc7058e510e5a1f1c6ab956513260cb414580c71db24b7477494d91d56160c76387c5120d1f1e3e38e508abf1e8c3fa84f50abd241e3fa879c8f8f0a2c0638ed91d56637c4c989071d560a2c0638ed90cf23cfc7058583089a264477497a3065e36d43e3927e975b16542cb871329e5241e7168ec6909316144ba459d85fe1882246c7fb132a2634c089692818f12342ce842905161134063448dacd63cfc7058c65120e3bb4145872f082e09bc2468ee92f565aa44c687fe891b123441d88751091253e41f83fe920f207c145459d97662ebc943828b1e7e382c4838417082a31942ce8d56920f19343968f3f1c161ffc4c689071d8e52dc43a8ce91d0a3ba43499904909321247634907891a20ec424cf811d091676326872d09ca10ac246890717662ebca5a82130fce167424084d9024e143418e98788d3b1cb432698008b3b10a410994b50fce0dd42ce84d907be024c18e8315817a0ae2063c0c71d090a2e145872f18ca1cb472887250d723bb47788f3f1c162ecc19083151aae10a4c3d8d3b19d23b64219966b07a90c565d98baf2dd90a2e7788f3f1c160a2c20a84171aae319418a8db51e6a4974674854badce263218acf3f129e382a145c6b91dda3bc479f8e0b062a10cc2188ce91b6a612477487fb0f5e3cfc705843319d21d5c18d84311b6a10b44ca898d129a4a34962828b04d60bc410b8e8515b64a549af84970a950a2e79f8e0b086633a4218828a862b3bc434e86b91dda3bc479f8e0b133609c41378ce918ca0c544c6928d100e4dec42443159e7e382c1378c6504e233a4ab283148d731d84415428b9d0a4ecc3d78f3f1c1636d45d88bad252a0a2c76c83ff02da1ae292ecbb3175e5bb492e529f882e5aca4c5c4312bad123679f8e0b091a105c63284151aae2ecc5d7898b250f5bb4728498b932e262a92ece511317637c755494f882a355c20b96ef18c912364c58ce9129e31942468eed132e3cfc70596951e6a355a4c5c94f18ca123477688df132e3cfc7058a571b6a5a54b778d56929f265caa246b997662ebc4a78ec731c24cbc33b936109a2262c1198d1b0d721c84b78494fa6be3a12424c7b31dd214e46da47078e4e1fea35bc7b32b590c5618a8d56891b269446f8f3f1c16207c778848d19d24dfc21998b31b6a543c3c08d57247a18f419b83cd18ca1044a2e448d903e3bc44d28f3f1c1612346da87b30862201c34ec74f1d0912362468c65103e3bc44d2894f0a72110c774948d0e921ebc10b86b7092e3a1494a849f0a973b649978ec6891b265c79f89211c150e6636686c708f259ea063cd57103e3bb4bdf8995121a1c9c79f8e0b082a26343a280c71ca215d42ac84e31eca2574c82826b19d2) (q (ReplayFast.packedGroup 6 0x2e6c5b68663165113c62a6865f09e115365c086611645143e3298181035913c632e8b4287e30074b8b437ba8424b1a1b8c79f12b656f435543098f9a1e8c19b96f4860f0c44bc742f9866e0bae1e6837a856f1e8c19b837c855f0cb4aab42ab80aa014c3cd879507650a5e02a80510e421c6417c40ab80a2014c32d845903a5001e0558739000d02b60788598800f02ac39980491fda282400390e300b303cc9834007815a3e8c504805921da001c58782ab055d016614b80ad1f46016405580491fda0134857825b0d321a6c86a90a50a02275c14a90b901e20c9a157c0ad1f46282458785012aea435214bc73b015502b602c80492c323fb202cc059055e3e8a02cc297051a02b402c838100923fb402690af05c242e4002805f052a4294af6834b06d20dc4862886b20610abe14b828d015a01247f680ab00b6018402f806f0352068c29590e9213a40c486a85a72ca50a5e05680ab00923fb41578fa301de028415b829701850abe0248fed009a42bc17090b9058a000c02f95ae8557133c26690e30a024352056d0cd015a427214bc04d215e0164119845b0156013c39e8a011dd227ba056c04d215e01247f682e1217202b405580491fda0a3414b8fa30e7201ba056c0491fda013485782e121720b1402d805d00be56b202cc0491fda013485782eb21a20b8485c82c500b20014001805b00ba018402f80ad25b64294155828d055e433415c8307112622c41aa887d2062065c84683ef02e50abe21482ab809a42bc05692db214a01247f682e1217202ac002805b05560a541498fa3219a01bc29581a903464354874909d2d7a40c2155c2ab015a01247f6804d215e0bac055870f141227bc4fa82af140220543dd87c513f64bf436890ec855f01340278ee88557013485780ad25b642940248fed05c242e416280ab0e26000c02d805f1e361d84b8c873500de3e8c14a8308815b02ac3998a09009a42bc35f90ed00923fb417589910d5e434417090b9015602b43b190e303f703cc26787390af102b6162805b00c2017c0248047009a013c5528bd1137a10c43d9830d15be22d4a6895e111fe2cec5378b910dbe1d3c19584e90772154c4648394815701247f680ab01a601247f680ab01e6438c0778fa301e242e4044804d215e28240568235047656540f786c10d7e429415e90ed0ef60a5400389f4815b111486880491fda02ac07990e301e20224045804d215e282476c82370d821afc4c890ed0ef6001c51d8bd108664ea456f40ab80923fb402690af14123c6c0fd80aa800f001c3b190b88157035c0158029015602b497d9807095d07ee0248fed009a42bc5048f1b05d20b8417582ed2d8e42e4868872309c2591c23c90ed03f60aac3bd8555099e5bfc25686c3045208bc2378991055e26fc1f842af94120abc54289b308625d642788abc855f0124023804f0a9a1d3c48689a3100a39443d989ad1556024c30495408557282423c84e1008e26f459d82ab055e4a04b8b822f13222a940198bd108622b7c278c18d068e5cfa157c049009a013c25494b7177e2f443a5890a855726f423c964728a212b4117846f13225d645528bd10862073c0c68ade83f701247f6804d215e2824004805d1e361d843b190e3099e15e42be84f90d1a1a3c87490e703f60ba4176872325e6143c2d890d50b42121a0fdc1fb01ae1b0427880ab0e45001e02690af00923fb478d8a0928ae1d8402690af00923fb4170825701e20c9c003846b2189001e1588fa300923fb4146800300b6017cac7800683f703cc267963d095d001e02690af1412001c78d9457051a0abc15590cd214a0d3c0fd545785c261f43609456aaef55dcb24459f86fe167ca3e57bf804a34225fccbf9082a306a0f2c1e500d601a4450889712820884b1d83b90db95eb6c05812ea537598c9fa8865253602ca8a6c4bb22995eae0809708af5312ec9d557a3897e4eaabc2c26726dd4fae263856527d617eabbac0c7020634e2bb8c34b26495d5e13392fe908f052442356f19142217ab73c4170ffd2fde683841717ed5ace1c59668ad13150c42948af8ef222bab0dc4db2c355a162fd81030bf959ae04c80e501610046442889110ca054c1258353023e00440ff55cd8202573292cc0db24b1597e07581d8a8ab03fca2a55cd82a2047aad8c0e92b5b4fb4183559d8ece4d64383555786f629d2a79c0992b5d528e197944984de527aa21c0dd28334ff4064541581a23ac2a00cc6f184e5e1462553e99afe38dc72d80d11ba54f86a0a8419082e34529e3d42d13fd4f1612d8236a7431114236430f849e03a4187539f844e09a299fc35310d54ba601d824b29814b9ea0c8edaa5bb1d043a28e8a86af0cb420a8356a53f3a6c734865d1d494a6e0059700a51329dc943c4db0af949feb9d80c6a4bb038c839c15103ad3cfe1448191275d3bd62f385e90cb6125c7744ef189b64fa2776c72726e53ba69d9936715b53b8608180c69db300c411884ae9d9f040c5a84ec78ce2628a759c78f010202142f495bf0c2d11460bf84509caf4fbc5794abf8e761b94b64445188a20cfc0a1973f00fe005c06b81ca9573161caab48198e5a1b44ae394268ce72b642f78ab9157e19cc30188b315ce2b145688e570c9652445778de9103a37349e78ae08ce701e403e8ac90ce62b4440c86149d1b49dc812854324e5) (ReplayFast.packedGroup 6 0x1f6622789931286275c15787a70d9e1f4c2f78035131a4a344ca895b060e008415e872f003629a45268a5b0eb61b8c141843d0f9229b4360c7430ece58d4b9c82fb0cb608e417a93050bca06dcb9f4035889e264c4a1899512b6008415e872f055e275c3d38043008a0d2c3d194d11f521aac39987390d9e1f543e9803515ba2adc3a187650ab22aea01ac15b006a009454489ad154617dc3a196a30ecd113e15e872f00860114360430780420af439782af13ae1e9c02080430d260c1c4d189a1133e25344a18839253a1fe43fd8411089e260c3ea87d3076a0dd45238a55070a4842183c2bd0e5e010c02283070d831fe43fd84170d8253447d4873928791b0615e872f0ff610444af89bc860f0abc4eb8021057a1e9c4c9844f1326250c4ca895b129a0abc4eb937b27661d2401082bd0e5e1e9c3ea897913060c1c1c485411d9e1d944148aa2889f1a4c02180450d9e1b4435486ab0e661e8c5518b5d14da10645d443079326250c4ca894d055e275c9bd87a70faa260c1c48a8280430abc040807f01060214010844f131a4a349d98083010201fc042802113ae0abc227898d251a394418398491665113e15e872f0ff6104422782b713790c1e041808100fe021401082af13ae58d47288b38857b275c157808100fe020c04282bd13ba50b418387d916ba104456187430e4e0094b83802115110af615e841f0d820af43ec94d113920abc4eb87a7010201040228083089e52544e583e906520ee482e8f55240e169cad598028d830af4208895e857b275c15782bd08220c1c4e8802527e60adc4e542bd807e010c36082bd13a11b0615789d7007e010c01286c1057a272a360c2af13ae1e9c040807f0106021401088c90d8227be3a187272ba91b0601f804313de09e4a1683110d822c324f7c9d713e620a476748c98106020403f808500420abc4eb872d2e0e1d0c3a788c893af00fc02189d713f20af613c83110e760af24ebc2af010201fc041808513de275c0108aa90f663c3c57189f5276e2e524fac083010201fc04289d700422aa45b082af0f66524459f49ef8832105c53894d115c5275e3978b61055e275c55487b329322e544f78419082e29c4c298ae293df0abc3d995d50e9e2cfa4ebc72f055e00fc022844313ae1fec4ca898d12b64a349d98bc308de1b3cc2488e10e864e8c9de87650efa09ac38a87210aaa25742998b3f09c62c424ebc41108320adc53849bf8b4a49b24ded29d0ff6105c52649b389ca1934a3c490f809650ea485c4511505232659c942d13b122c63a795d48fb31074183454d8e4e1ffa157c2af10361532382c72729e915365b3854d055e29d4382872f08320a3400d8043008a1bbc3cf982d0d562f3c39c86cf0dca2c645e4864f0e821ffc4ca895b0e5e1d942ac8b428ef71e7ca5947058ae627fa360c73d057915ce21483068a9b50ac1574413885227fa1ddc98d258a0ffc0b68412855f0eec1578413808200fc0d543bb855e4e9c1dd80b716ce104c4148bb68827104423384130a9a26343158083010201fc0428021105660bc32b865316324b0c5cd454da53a1c1c9e38bce882729d419b9556855f0eec5eb93a715d602dc0b6854d0886104c4148bcf0e4e1c1c4ca898d129a256c962857308ce11a436083ff06520aba360c03f008609ac382826f277a27fc5e482bd2fea1c3ca1b457388260adc1838a75295227fa2a6c3bb176d104e20882b7060e29d420989fe87770eec4108bae8a27127c99943bb877620845a840b795622d9c5eb80d115d502ae39794488043008405580930a2602dc0558093003a15340a18043008a4cbc25797d10f221dec70a454d8a260084055854d0125154e596866316e1153658f8663168d144e01080ab0126196c22d8b66804311640558093003a196c22d802102861b042a685130c2e1664257932f176e154c5c345138cb6007422c814311620ed42a685ef08a2116c30185730a264e042578329066e11bc3678539039e06040b688c912162b345ca89e3124251bc3ec490b8cc2395a464cb1915d62e6c4ff93e1121d15ce32d854d003a11640a188b10086011411984af2b7e15cc02180450d5522c63e683ad004e1e6c11984af0bd91eee528866114b91dee38986ac8d8300843e6814308b202ac049801d0086011439c97890d521e443cf8eb32d024e022ccc46f04661fbc01345538cc22cb22a6c7cd0286179c2c883f18f365f421b8c0450cc62ca4bb68b2c85d701142788b6d2eda2dc2010c02108b202ac0498043008a196c22d82eb17022bec39c97890d523ea43cf86cf14b62df41f88b750dee1d24a1686b5253a2782175c0ab0126008400e865b05d6197c3319717008601141b885530f3e153435645538086011437b86a90a9b1ce45794371808a1ccc37797891dc21e3c59493db15e50bae32d845b16321ce4bc4878f09e22e6c9ed8bb6804302ac049801f0042153427c8459003a010c022865b08b65c5c1758b8116462dd43a7864f06e22ddca1687330dde53e44f097890d522df42a98a5a86e31cb4327874f008601142ac98df103226541b88b7c85d70074256971709f2196c22d82eb16862f24327849f176e16642bc8bcf0ab2194c93745998e66384cbc442eb8cc60bac59945538d9e1ad4a6d42ebb1be264cc1e8329317a2aec19682eb14a1153632d845b09e2)))) (q (q (ReplayFast.packedGroup 6 0x2b8a01ac0170e4e2adc219954b2e22104415b8a4e8033008400b8a0d1316006200bc37d055e1cb401a80210086011415e80170dde1ccc354873714aa2d8450e89dd0d5a1b3c5ac8419253a1e9c3a89487085a10d435a8a88803b4fcca25401985f2281a00bc2af09f201d400c8017003a53e2287c7a70fad0af601f8043085225da157c035057a0abc1be89dd0a1e008401f8043143a10cc4b88ac28a1f143c0108043008a295450e86a90e6e1b3c5ac937b1346267c4a692a3288e15cc544969f15851bae3aa86ea86fb00d45ae42af857a010c02282af0a1e3ea2157c2bd0082010c4f982f9084a2a8c1ba83e1055d0af601a837d05791cd620b899a86fb008450e8307247a2b0a15ec035057a008452a929d131a4a349bf8a1c857b00d40108a55253a26349468a1d151248f45618b1f08a24d7c5a34035857a0df4412803485d71044504407f8cc2572201ac03505d601fc3d387af178613c6399873685d7267c951883931be0bac1b8c2f90042284c5278573253a2adcb4f89d485d7267c41c82f9007e011439a82eb08225114a8d87210a6615b477042eb8ffa3b84323943880ff00d44f687bb0ea220144e48433100601fc5798abb12160bac278837080ff111432d8803004201fc9af98a302860bac57d47bb804201145098a1729221eec51449c9804227224f6c0210aa62726c5988070e9e285a042c021010201fc042814331c23b1c30b4553885a154cc6f898d0c5600844e48a292932550cbb7865b144605b49554553885a10cc9d48553159a27264e486531dc1154ec6f898d0c56550cbb78ee1300a2b1a01ac021140e2aa43a887a7006a201c2198a7b0e6650ccbc4403595521e9c4cf883931be2a045419491006a2a4a1bec2bd15460be453689ed161a008451c837d131a4b142b98add1326250c02180450aa61ce447086a90d9e4b1c2288b7693db1cb41be898d258a008451c8751057a2a8c2b98add2d3e27cc20c89ed11c25c1c22a8b8f08a2550c5bb49ed8042006c0218045010625bc11b879f0dca1aaa2b9c4332a1d0df64f698df161a23843d382bd15460df44f98573171e524459c437d804228e4021923d253a2b74ba18a6c857b008402282bd06fa28e44fd88e1004a4dfc56e899f060e20e453698df253a2c34a3189f29413010401f8653036927ee010837d14724dfc4cf883913db637c2a949e3882206d24ecc04100861044a2793f28fb3010c02287330d521cdc367944717850df601087b306fa209451e8025141a008451e8381010200fc0218045010625c44e0830707d2281494e84190772264c3ec94ce93af1e8ca1747378086011469a437d904a0af41be937f133e20e4c6f80450e6e293c3ddd76d1dc11cdec6f804100861e8c157877b29d6551432384111dc250e49598ab68ae70114a31437da6fe267c41c98df0f660e04040804501060d2c94e882507d20df4588946313f1143e39a873713a90df64d08943008201141dc87d70bde040c3299060857b008401f8043057a0df4412850f145229745ca937f004a267c566883912e24a744f1450f8f660084a488a170f66526421a948f06561eea1bec2bd0f66008451c8b8f14da10d4195948e860f1e8ca1842bda8560abc39782bd004a103c3258b94857b1ecc01082bd0822106c506843531890af63d187b300420104021837d25660ca45068acd086a523a157c7a3008200fc02182af004a0af495989d112ee2b7215ec42508362742157c03f008623844fc842512ed0086010942b0a1e0c1c15782bd0ae6275c4f1949113b1275e2b982bd055e1ecc3d789cb13da5a9c01042bd8a1e008439789fb13ae0c1c32594db131a18ac183864b055e62ec15e8b2c93f7143c18382af14ba192c9b98a5093eb4cb496149e78c961cb4a2d92c293af209c5c349c9830260ba4d6c54910a523263cf86aa8aa72c343cf86e28a1f154c020803f0a1d154e2b980212856010401f801b008a06040d584110aa64d84389982c8aa70abc2a98573055e279c5b88b2d0e5e22c63d888b0908f050c013477b8f665a62371c043008a1ce435646c18e861d9a227c043008a1dea207c431082e528a1fac04b108d0c1e5a882bd904e0082095c9e126be276201ac03f008a13bc32a9632804300842278993128626544ad8307057a1cbc15789d70f4e04ac0128a89153e00d436786e30fa64b1c55185ef02062a343a187650ce2155454186910ab2195c5404035857a04ac1378035051a4fcc227898d258a00844eb82af004a291c19683ff02da2a2494687a70086011435586a90f1e1c4c3998aa32c6a196c3228a9329222a0a095c035089e26349468993128623141838021055e275c02180450d821aac354878b0f1e1e4438787150e661ce409583f5149a293c21e840f02da4fbcc5e8a5c87eb113c4c9894300420abc4eb87a711921f5c1dc83f491930af420c80210106020401a83e9089e264c15789d70f4e01143ec83f587ea29ea3ecc8bf07720cacad583590b4a3d5a095c7a715122d6452a8b5d0d8e0ee41959635042e1f5c32d83950bde04ac2dd85e7168d1b0601a844f1326250c01082af13ae1e9c36787d30d8217cc544970d14a91b0622789931286275c15787a70d9e1f4c2f787d5131a4a344ca895b060e008415e872f00361f641dc8a7b153e2a34141843d0eb61b8c3e486c11545) (q (ReplayFast.packedGroup 6 0x1b8ca1e8562802f006c02294b50036010c0228fa90036005c17c89cb003227e406889dc8033006c17c89cb065e010c02287a30d561b3c03a802113b21b9495f40178256105c00b801b05f201044b48019036620fc52b41b38e662a8a00cc01b0f461d1c17f8018808320e43fd40178042005c0208a408257006c02180450e4a3ea201ac4152975006e00d8821103600d2020c821145900fe39085328037005c00d8bcf0e4e00845208747007e0114020899512b62d9c09586470c9e192c58c8b9b28c614b49a789fe8257005c00d8bcf168601044ca895b0256005c0108a410086011436782b70d522c6439d862105fe27fa095c017004229043a3856305f60bfc15789fe8083005c00d8bcf0e4e010401f93830c8e278c3fd40b78f2e0fea042c42f2e21020e1a9911c8103161c316401b904a020420f812b0102104400b80210036020c05b881f15d61ccc2789789065a2d9c11b8bc90f2206cc5cd864b010a104a0d9c017103e06cc3a6869304e210445db8017008a5db45a18b190e5a09f63278800816f04ac0408411002e09f4195837107721eb400b80b7060e20740814371804228f45718a5727ee1f62183c021008601145618a1d0e6613c4354842f16b21b3c463427d903e2ac20d9c0170042207c520412b802e04aa040c825002e020440f8bd68103005c040812b903e29d2040c81f007e010c4bb801713fe02049d4803f008625dc00b89ff08322bac1968017004229041368b6702560eeca2c412b802e192c5db8a091735021600b8021148209b43979459293e264c216983d27022e02040c0170832008452080810036020c11a8ab107d20ee48d7821b09e22f2201acecf175d007610d828a8033010c02297890d561c94b9b401780420064042801d006a005c4e08307140a4a744c98943087609f200bc01d010a006400b874302560bfc0d986470ac61b3c15bc043008a5f8a0d9c727007e01142968ba30aaa1da44b488390e0e1044a8d412b802e006400e80850256267c41c93830e0e191c2088ba32a3504ae00c801d006a04ac00e84510109007604280170e4e06cc15b82f906e200744e84371802e00643a184290e7a1c9c01f8043008a0ae416082fb0a6e14cc32385552d5a4e0a175c6470ac50af620a944a856f008404282b705f2281215bc021002e2834b4a899512b600640d989c10e7a1c9c3a1803f0086011415782fb0ed21554299842905810abe214978e8367021400b87270e86008414681b3141a105c13789211336264c216894305f209f60108a1d010a006400d8043008a1ce4371982d0d5228f436787a72d564b1c51141b3810a006400b87270e86010c02282ff05f226f44ca895b0e725cdc3544085802e01d40d9827d247a0bfc0428a7a84fb06cc03a8021141a1dec50341b380ea00640108045036628745068a0713820cbc3d98431291e518c51441b380ea006400b8727008601140d98a7b139610ccb88873d1f52291a0d9c0170e8600fc0218435010a5bec17d84110572274401289d913f1021600c80170e4e1d0c01f804526fe10d44d18f7712b6191cbaa876880eb107c020803f02fe06aa01ac03f008609f420e95e68033005c3a18019006a01d42168435010a06cc54082af13964b2c95d947315250abec6f899512b622941838a470e4e011413682ff08321da415084fd0a02107c7b0896083674ea400c4085a7522a2203ac0170e4e1d0c03a808503662d445b087a72c0e521c4cf88391a520bac5a541b3810a06cc03a82af003102160d98075002e2c44b038085133d0abe00b98df131a4a34b0393510f6211445be41b380ea005c15781b315022aa4c5798de8367006400b8743008200fc48c94a10822191c327864b03662c02157c019002e1d0c020803f15ee2a2415e891929420adc20886470367062c0d94075855e01d400b82bd056e0dc43278b5115120bac48c437180ea005c393804326fa3ddcbb08a9e857b005c32693751eee2a0a15bc0170e862a4c5a5864f29410abe03a80170e862bdc5838a811232528432582eb160101d600c801700ea02144cf93510f62114457d4085a54620e41b84075803201d44cf883931be34a4c758b4a80eb1f0401a8019002e1c9c3a1935126f61df43d88075168e2dd432782af010a2db2157d8270e3609f491989e0810b637c4ca84e527de25840b6973480eb114400c40358032005c3a1802114262874c6f864f131a4a3401a94a126a2281c3d88451144500d600c80410086275c01a8021104e28b201ac021140a005c5098a1d31be264c4a1801b008601140418a3d006a08d450383b90a8e5c34bae8a350d9e288c3e486c70e1e1aa201ac0211426021450e4019802e008401a8a13143a28b450698df131a4a344c58019140e281403a8827010b28f43d3855280eb005c0108a1d31be2634962928d2b32581c4e0844f147900d600b803500ea50f4b878a7a80eb005c39384332e2201d45408a4f004a50ac588407580ea0214544942b004a2d82042c0170e86637c327898d29424a34b03942b155101d600b8a472522295201ac0170e4e010401f803505f201d4219944b2e22104452a8a63141206aca398a5c80eb0be401a80170ec22b0c56a8075085a02145639543159a18343d885531585021656197c102da4fbc566971b010901d600b8ac331be26349469607104e) (ReplayFast.packedGroup 6 0x30a59dc42f00692ce65fe84171a192cce14a961c9663190c0868128965b040499f44a984ae0e7c02092d909525b3a594c6bf04b603c41708a2d026e08ea591c00d06ee0cec11a46c78d8e503a58fc51f09292c6601b80e527552c460a784bd0b7a5a12503c38b03be4fe4503448782b2121a586c72912b65e344b047d9882a1f62585c10502e92c1e02a81e914dd2c063cf879c90af1cecb64400d866e0dda005c24310ae2174064800b001a5eb257dc1672ce92bde1c5813495e704142dd8130819f15140674aeb81b64ff492c4ae3886654ba56ec25d06ed2b5626796b095a7125c5d84447888e196c30c86611d9a1114758864b275237340a184e92552356c0e7832d082a05b400c97930dfe4f42566c41502da0062223c447159a20840818ea6959b2084563c81b018d111e32d844695871394694864d2ba52b062d587d7153b046c1da92f694f70954bfb40a5814a030a530c45902864a0c119875b2a4612ac55180d51749292e17f9768939f03e43bb94710af90b0606082c12925271e1c69640923f1f6c48e48c3806e00ec01e803920963e642949048883b298420a8ad28547104420f842708520a8c4e388c3139d0a8e01b803b0e5e10741518a4a883b536c4c988bf083a16bc56048c3918616ba151c26f05461ffa14fc72b053d1436396850c887b192c21e891f2705299e26a8578946724a4348441d807600e420e42a3914e0a8a50bc9930ffd27ae4ce936726bd26ee07a8326923b4c3cbad48bb92b222ea45ec435142d21ee21f887a8a1b00dc01e84e50c9a14322d7c03b007210549ef443d8b0a5f9a16fcb57087a299c16f89eb0b5e105c6e6865186720fea2d7c43d14ce0b7c4f5872f006e00ecaa28995114a0a8c135826f28d2373221ec2df13d61cbc01b803b007a00e420c929d132a264c452891b117e0a8c1ae826f04da1e1c1958dcd146616bc54e864b2a4e062c5c5441d923622fcbf3878706b90b7e598803b00720b7c1888ba10ca23734b4f841d29a210f454e8a67065620842368bc7076a1ecc1ad88bd25964a3494a8b8a8ca32e8401d80390ca2299c20a832d06ba22fc4c9969510522ef2328cf3505bf2e8416f8821178d0b7e3288b0b0e5a2cc4519875313764dd45c5866f259637341388433057a266c53384110ca64d040c08a6d088a190413d82072e4a1c4c16f82ba8ca326ec5618bbd0e4e2e844108bc70ebe194448e8b8a8ca31cf43fa84ef0ca254e453d4ac390522e8248ecb3126e6192c5ab46498c961614bf3891d120a00dc01e872d0c910a7e01b803b053d278616689e0895f08ec11e8091006212ba00bc0171de12af600b947a8abf005c2af4abb802e31aa55bc01717991f1e00b87c69563005ca574aab802e562a554c01730e10cce00b83328233005c08c41dd802e0772552c0172bc1103600b840c9547005cbde4a9f802e56ea549c017316d2a3600b972c9513005cbeb4a83802e5d62540c017254129ee00b97b290f7005c43d40a3802e028a53ac017274929c600b92d694df005cb954a6d802e5cba534c0172e41298e00b96fc94bb005cb76433d802e0cf252dc01727cd061600b818494ab005ca40418f802e063a528c01725a918ee00b863a949f005c9b64a4d802e5702523c0172a81164e00b85929483005ca14431d802e0c72191c017064528f600b936a9477005c9424a39802e4baa51ac01725d928b600b92de8067005c0194093802e024a50bc21b142d28a69e08435086635b2511c7f331a928760bf84572709285e14593671a85284eb4d8706941b0aa41e695ec9413005c26d93cc940f05340974a058a3e083cb2749ff81e22fea2e3c7290b8d200602788008d8f0e3c36340b5849202d2207c72f081d00d6196803493f7038cb82458b8f62162a4fcc1032dbd01d6027807493e71cbcb7343998e320e624f6c3192f95278e33b9730823f052408f40ad85c202b24f0c0dd2c51277622b8dbc8897112c9e449d98e86383a4ebc7a330d127563d194b893a31e8cad943778f460dda003c04b000d272e2218317044e0bba4e4c7391a7527060189750937b040c74e49778e26587a4b8c1812fa5242e3d3971e91bf11ccb3f48d38e525f6a463c24f2c6d047e07f811e915f1a7c41fc6bf28a5200607597a88fc314041bc47d990724a8c19695650dfe0fe22a5c54b284d1eee188969c8e6f05640ab87d68e4b015c029858f2d711bf686d854321c51bbe02a805100a6110c013846b05dd1b8e02b805122f23fe42a191708d8f0b2412188568d6b4fecb42462d802e1aec9cb43e5802e0f92306c0171be902d614a80b5001a07f203ac4bf00e9019626b80648aa7054c00893108a6f054c1a983c289fb11c425c848a89e31a7c3ce4451806e036c41b444f82ce04a43d18ff309ae1854b3e87e12d1a11dc1b7443b8f821fc2209c0272a120eb21ddc7a70f5e3b721bec4db115d0de6071966e86e313042649268860f00e401b8f9685f31d144ad890d0ab20de215bc245071a0f244698134855f0b3416591c0846f401c7ff82c9203106ce395826d05fe0a72095c14f029a488a03ac03b2a5501160a781308087237c9e5883b133218b437e87fe8083005c029941e804303842a180ce80370e2cb1140198c96516cba9401780ea008400b8a0d008a006ca5a89d100863ea43998add05fe1d1c3d186ab0d9e))) (q (ReplayFast.packedGroup 6 0x462c12691daa1ab43548bb522384ca2eba157c2af046d46b68d6927921c2487c835838b26390ac6129815726350a9e15382b10e4548868998763229d40ee38994bea05740ac81d521189a212ca903c26f2c2947c601395ed23e148163a192dca3e32ea49cf80928b8747c42e151fb8ec649328f8c5d1132142be85790b4a35f0db458050bda17a48141c791aea36f10546e6512b882a3092879c03902a25302835c4c5097e499a7fac1511fe9418e822912121e62cb48a24ff582ae41aa5e3c15102ae418a066cffd208a45ec5e3914522da3fd48db9125225600e40a984bf0d620332804d009240547961d181f104794706214831d08d90ab60d682ad035d46fe0a19434810740e40419130a36f45e47fa854922d946ce20a84191831459639395c70e0d44a60ab95ee9ffb013c02680491ff94476214841f2bda009c88e50b9885211b27cacf9522c93f9e0278fe6a07f40fc8ae91452242425c879824f225140ee85c9027029a40ea8d8c3812c0242b28d6c04f0096435a8d3c7613199464e11f823b1ead3f3e7e79192a1cf43b48734fcf8296055c8588763218d3ede7e78fb69f2b03a47ca51659f2a03b40728faa9f3300e401d80371f31433e8b2876322b90dc625d8370a15b42b490790cf071a46fa856d1a721820e2485651a787160e3c8d851a187160e3c8d951958e2a5d228c9c14b02ae43028c7c0eb0096052cb459422a13f42443b1909ea1ab44f43b19182a0af4114978930120ae43528c6c0eb03b2221c444884510020dc2855c04b2155452e07480eb23f5159e0748566880b107c20281aea08b411481f5125a0fe159a815c15120550fce0a583f303ad414e1c59052a1f30bec3b1904521b6427c89290f922ca44a61c58b2ca23b0db43ce507f81da41fa889c42900dd43b61288249049e438c8c94fd3812e4c44a0c888505fe583a7e7cfd30ec63f3a873d05d21c708fcaff8f56a0bb092c129918ca08b40e43b19044a0af155482e876320ad41ae829876320d5436e898876322953ffe25f8ffea1ab4bc41fa9096a157013c02690aaa1a322440ff50c580aa095c049508f86a6423a806c5b128f93fa604b965095ef403480b8af71fd142e60a981510292424a7dcc4c109152ebe0288bae9f2b3e5407180eb1f713e567d380e722753e3e7ca90b901ce03847c750b99f56036c7fa4f9581c603ac06e8f94a15f47541c591e4a11b47ec84691f0a0af44ec8a0909109920fd2815c157029640aa802c05101de024a7f2d4ef2c31159eaa785672009007e26a801e9f23076407180dd1f213e6e82d8f9b1fca26b482b50a5871654c238ec7272b39007e07b801e8a6b1c4438e8534a1472e44616508b82a24292842c761172b2e54656507f81be3fd2266c057099a024a828c88520e53e867d090a31666422a7edd1131fb62ccc8d0503382c20e7c0a246c7a10a4114819905120fe03b43634fe780923f9a852c15502924262817c14b02b240ba00fc01f2c2142760118092a11b013cbd1507b821e0512836c2cd28314186442925ca0bb41141fa909ea0971cec824c79f0d492e6e5cd8d58a0631fa4b724fff809600e441b886f0c2216c44bd4fa9ae5239f2645c4310866322a1b3c7a306ce1e727d1c2a92efd3e5e027804d22513d5e7ab8f9704a2090c8db4f979eae469c12391da9eaf0914129824f23593c6e1a88355231d030e09180c29e1f182c27e4ef182ae4ba276ec16315753b66129982a9d9f2aec26f94848587092c1614d4785c2095c11a4c799a16351c2198c78803705241c5964300353acea6a80329caf476491087632455384e7708ea89c1f31246cb8ccd2ffa3aba6fac7c90bd106460c88032957b10242058abd0f2e1c6cc064abda73a4aec55e400b8596002a5a1c27116851d4e397826d09d21d4c6fa8961132a53aa6fac7832ba115fe26a857e947b014403780a1147a11fc0194dbd8f461f2cacd4d5b84f2356a6cfc6d106f5356e39d87228e6b09bc39a46b7a58a4a3419784310d6d350e3d198ce9a7709bc20b92c09a6b537c9bf44d9885652d43f3945d29a613641ef831c98d7014400b4bfd897659825fdc1eb04292f7e129803902a6155a489c0f709aa59da2b2c4c1122615925ebc0eb0a0627ec441888510de4fd4ac196129647565412d8b22979f1d6cbb24bcd811a4f4a5e4d19924260d4c83d4b618c6a072a5aecb5d16c12f1e7fa912b059644ea5e1d103206e0d4c87d4ba19742315a5dfccd30cbe336a5dec7b30f5e1ec46cf4bb78cfa073a5d8ccf5065e34125d2c32d17492d865b08c26975f03c40494ba980a601540134ba5865635aa5bac05504b6024a24acb6d2ec612545ba4ba38ed24d5c9a848c782ae231a5d0c65f189d2e6e6a4865f1a812e56673855919792e462ac8c38971f03fcb594b8b811602441934b879c1217162e28dca9703361c2188e8696fb48ec1f7910e96c32f8421a8c0496bb2d745b04b7796ee38346db842f19d52dde5bb8c9f086a35aa5bbc433086232325bac1ed0d59199e344866696e3501ca024b6d805e00c41a44b67839a3c8406b4b61982a10bc5f74b5d886610c45ef4b59882a52b25abd195240a0d4c8364b51849e53021fec27108660ff22afc4f30abd16d63d593471286542c35985b50fa506361a3818d08112d2e1dc87ad0fad2d1e4af8abc96871d1c4ae4b3f97f6) (q (ReplayFast.packedGroup 6 0x1442eb801680eb06640c0807483db41dc7e4920f0aa6465a03ac46100e9033687190e680eb01d42e985db03a501d6a0e84030ace1d8403a8791226a1f8c9a6867b29de264440a870f0e3217ac30b96e5012212dc26b9193047614bc0ce8ffd281a3edc0f690d480eb01d4a0e84030ec205ec0ce817f084e20ac3f9867b29de61744c881d3102a04e42e791bf0d46288c30b96e52f2a0db48f284b723263edc066940d046d03367fe8567019a07b65e394c081f750347c240758c121fa4303840302f606740bf80fb00ea014c0dd81430b9e024c57b82f50fe653bc2e18a2303da47941b1826885eb050c0bf842703da1c5c38f940d05ea2ddc7bc41ed82fe46fc0f64af782fe067429a879d03da109c5b640758c121fa430387cf283a16c40e985cb084e10a403a902b0f9e159c7ae940d03ae3fdc80788830ec63f444378fd315ed01d621380fb0a5a14d43ce909d00aa024c11f902b0ace3d7488e968d16da0e0489480749e73423c81341ed80f605ec0be80330f3a07c40f68268935b41cc0eb815720cd1b4e01c815116ee53048f684bf23c5100e26d87610b62175c94388670aea4a2403b808701b21f8c3f487db0da6595433d85d1038240ac20189ad1e723e9c21384291f213e9e81593012282424481c8fff22713e463e784f91f221f3c0eb888527ea3ed45bb838121b63d1a7cdc3f3225242c27c8c2ef200657b41c08f4787e601d485d825322513ce63f184030ba240ac0e0867b0fb61fa42d8841102f605f421384291e8e4c0479c930329063e444ec8c8908260d045554f91ac061a9a7a3c7cf1e8e27647c8838121b62e3a7c8c41119113d1e17790032bda0e045c7d03500eb075c1f98889217e431c03a90a0935b1d8494487db0fd21f8c2ba928701b2136c43385d71359100e3fb8403260526b681587cf09f205fc7a38b8f201e3efc0eb8251206a221c1c0900316ee3f2c01b85568da71d8426d88670aea1b4c2eb9289250e03640bf846113593d1e7dd90b7200e4164b4793f112f526b63ed87e90fc613e40e9941d0286400c4d6916f1e8d26b64d690251f22206c5bb4f91a0323f9c2a492548da71d84944857509b6219c2eb86d308c205fc3ed87e90fc613e40e9941d0286400c7c88ff1227e44e42a48fa68da71d84943817f25121f6c3f487e30aea13e406c84db10ce175c23081d3283a050c80186d31f23206c208842913b232263ef82ff1cda3222369c7e90b623e6c01c815120da3e444418885110e24f49fa8fb516ee200c2e1866b047655748c990091ffa1b4c422500385de5214a32932726464494018968c9f6b3ed4b479002a0db47d48ec9203009e094c25f94c0a04b489c7ef9261204a055c04b906c935b3eec9009007135a47ca82ed17b212e5acc8ae500fa45243ac931824f25212c2e04f8b0a8aaf498c2ab9254971f0664821909b27aa460c5c791469fef44f48eb8fbb23d242dc7fb80e3252139b63258cda991332246678e6d19313efe8078fd31f7d40d612791289fef3d5caf6905c9f5b487c87090ad20693cce8fc80eb1e653d1e7fb88531f593cce8eb91a122513cb663382ff19d53c4626486dc97432e846334f039e063c447968f33171e3d1a950c50324ee3f7c280926c978f3fd45e34a2994524a8470c842f1b814a865148cf0a4d75d3493586610cbe39ca935ce7d0cc63afa7f0d35126ae1b027ebd25b306a47aa7e8cfd70ec63f82281c5031fa213fc7ec45038a06141493551458e1e1c5417850dbabda520c1d54f0da30a44fc3b191789e13436c8a24f059e0a3c243b18f0ca04703ac06e9022a483478492787632481430e0ab814b21853e4e06e80e31f254a461c59128a2e70cec1bb41f386da0d240f982baa2db054483351358fc620aa7f3d01910a63f2a7c6d045287e436a7aecfe70ace4c048228f5d228a425c8ae838b22d93d7601c93011fce159c84f90db01fe3cf48678763071645cc25d943e9e7b44d4b5991409e733c4479c8f031ffe3d1a794cf191f1a3de4b598f5c90af3cf479487631e8d083e1078856a2db45b48a2904522f612fc01c943ea50b19346fe526faac61da28d0d1e9234242da84ec02706da0d24134909ca4d349a4937516fa2de46025fec54117f94a0628d81b4a4f3139400c516fa2de15247fb52698a924082933c4db0a592fee5fd8722a49b336c3268caca32310a40da48c7918e53041249190a46746bcb46423583de08d27d3cfa710a63fc28e4c73d057d46a605f81b0a24b1c3cb0b45678ace449281ac14d0792232c4379623025e041481a51a787c20dda87cd02123f2037c87c5085961219345c44bc987de1712157d619035908de84291a7055e08dc8d48bc8a1df45048778fa71db22144b375137869657b2890c295224143e6870921f23924084005c14d00150c1e25f926e807f1c5401f401b8c6a1962009cf95205641149808307213e436c89b801b0025429681594c301074c0487c9045213e436c04190a52269488687c8082a3b74d6ca8f8144a2af48848ab4eb3880e063475951a985a246a28b5c81b1042183a8b3c1072a41002e1c6800aa26f411484f804b28a93f9e0258fe6a0af411486a90570b4e45ac89b876322cd204604891da8ebb1d7440898a2a457022c04386149f6f00f401b8fb6a3b7023430a518b89ae11dcb4650ed82c641ea873d0e721da) (ReplayFast.packedGroup 6 0x24566df8eb4920f00940688eb4918737240128d76861f0c3c07493ec90af1f24bc148159b0e19846d347e3887e073a3e2ced70c9a393a3bdcee11bce4e64756944b19911d769428dca818703dc06145d18e5e174238bcc21220e376a363cd5918ce36dc675872f01091746137894e8b97136cb58453589ae499a22fc1430647089c01341eb98c6382491e8ce681571f34984407f8a025a22009c07f03d6182430380130cee117c29a8e092aaa02aa03fc41f0b9607ac304860700fe2d54191407f8ba219ec2e581eb08221b1c5dd8b89165e01fc397832113d11b1e2e581eb0c12181c19146a3a7965a822e8c5cb03d61824303845f88be5d3c19145cb80263aa40f586090c0e3b5c704864b0157109c94c8bab082210a440d8a4118c63bbc6738433015514d622f85348a9b192c3fe898d0c564a344c445358cee1c9454f45318dca412a295c32d109107ae40d84270852107c23387e9104a11843048607002610447778e091aaa318c196872f04de48f43bd894f19ce36cc0b6814303d6034c8f8449586ae07dcb6443718f5e0d26424899285872e046ed42ad855a5e9215bc7272895004e234801285471f342f6879b120e073211bc7272d5a15320f8c4db0ec25822066d2b124b1004e3b080cd1056004c26f96e5011a21d437b41ed818e040c71741a788e212e425241a19a860db2066c7e90025005e47d84a48027004c52580cd0026005c3b0882b0cb211840d08bb2819b004c3b0882b08c21f1406685d502c62054387871931325d9a066c761002620ac33d80130ec220ac3e28461102a29dc3ae40839106221443793f52b0604c2009c81b002501d60829612807f06245494013802e107c2148461084e06843f187bf0c0e299400986552dea4d843e387130929004e00b8461034207ac532841f084e01d40d48f95034e1f8c3f686090c0e191c2d8865909f2004c38887170e3e1e647828857269a41cc441888910de24544bd803f038a17640418b7713da0bc49bc809281073f5c7b9965d1ee100fe78e8f170ec63c4a009c4f9083e10a47ca87bf0c0e1f3c00981cf072e173c0a185d90a6a1e741b68fb7007e14c4066834903e20bc4041837103da3c248228f971f1a054c9d590ef11a2433c3b182c3071246220f6cff503ae5304442804f009a000c9fa80b31f61020e7db8f9503da2d7453a8bc703ae221444493f5211a3f6c17f89ad11724eaa009c1eb083e3e543df86070f9e16c40e285cb0ba24c0c81582a31186004c1c094352d1a033411b8371010642940eb804f0096000c4428f9f21a64fd4b3942379f2a46c485780fd046d004e8158f950a564c04831922100250a8e81584290f9e57b488e8f57215603f415182b703ae53044418887111221bc09886a3099212ec36391f680eb005c0d0807495130bfc6134a759f56448489d4a6395460eb2525c7612511284e3a18a128f8f19dc3e342c382a60b0a067c0e1019d28f60ac8af294471cac52547bb88521eea228c04908a114de125853693bb0904ab649ad899241aa48fc0e920fd224e0a8902e90cf135458f481984825b2a276c4ed28810df6347837c841f1bd4107480f8cf22772316cba90c59200601d88928da7116453a41858e7606122ebc7411031174e3e48aa88b9b1e8c54443338f920cca2e1c72114c5154e74385591ca514ae5c78f46860f413414a8f9c84d321bc4bd42259ca6193c756401788ce005a0bcce6d1991005e18381a3060e1d840bc8553002e1734415880f1fc9005e18385532226170c183855301de0144304860701261fa43f18179002e11840e781430b9e176409f84610f7e58642138429083e09a42959195147a0894178452b8a561b4c29a42698e2e0bb48d7826882f30c1c00b81790ec216c433d85cb0ba617442ea882b226a1f3c30386090fd2118443381eb01de586480294ab084e10a403791f12fd614ac2eb87170da71c7c9bc82f08baf107c213823f205650d4b469379223a03f415b86d32aba3ccc7d685d70ec6403a15bcf0920ba427c15b8f3d0ec644ba369c6d3229603a407590af216a59a48ea46d3a056075c4418887111221bcb0986a30d8e42ec85986b1214d1b1e3b186c721ba00e440046a3a05a435c8608bdf21c9175e07480eb23f114d6a1a9232860f14d400b8179281a0c1c3b084610bae176e21393248baf059c81881cf0cf620ac89a87cf084e5d6c48f80fd1e51154e00b85528a6b170c183852d0a6a135c0b386170fc6109c48f45cd90561f1433d84611029170e00b80758ec201d42a94557a2be1ffa2a9c46103d5100e5aa864b17110d8ea4b96790bd90c1e00b81ac85eb49dc900876324f908de815903f03ae220c442886f27ea584c7d041ed83da45720f5c1cb0baa074207dc0c713f249fa03ac0f3250d005e03a80a9037e005c3e294ef01ae206c53b40178ec220ac03a81bd0fb618243f486070f9e1d8489a81b7033202a40df80510b6205ec0ce818102fe4704213801701f61e6c2e68593269a07ac7ca902b23163e6429680cd20ae50344d68ff7110e403c2ab8763235907ae7ca87cf20561044af681eb1eae1b2c8559205046e43547fb82a3201e53043b18306846f42ac7ab8f95281a1a8c1788c891f4e1b4c7cd905520a640a207dc4270bda03ec88e975e81f714d478180fb281a59e478c80cd231e3dea00bc76100ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4bf4a4592da861f1f7c20b8f968617209479482b581f61dec1e696a482bb02ec0c0816d1eba05744c48b9b17420cb413785bf07fd057605d8f5d030205b4007924b248e45540bd8067110e0ad441280c724fe3b840ae89bc856b24ac7ae816d1e3a384c2d085a3246e41d40949325032e059400390cd1f8e4834588803701c65b0c91d92e1249d05763b08067111222dc7ae87a70e2e4adc0ae831b23c25a74074830d076a094484a87d50e0625fa0aecf5d2df23dec7b940bb82ba297405d417989d639820aec0bb0302003ca068b710696460493d815900ce107444387cf07c2233c3dd9227078a0f2c1c082450496473caca91a4817705ec146818102da003c0ae84f9018253340da8129028e02ec4c48b9b0ae20cb40bc9153195e3f120bcc17904e23c5c3258eb91db61ec48f340bb9a1202ec8aa8caf1f8d02ee7cb80bb1f0905760c0800f281a0c2c081815d0ae249148a9815900ce221c49582b5247259e41f39235264a130c86585bb2d090ad62db84bd0bf90576770940d02ba20942ba82b524ed0c2e0c0800f0ace2dc40aed24b248e4554973875d1ee205640ae8f8d0f8a0c443dd857524821fac415415d80ce222445b828d0ec20c848f080e9061e057418582491ea1159e2b38571931210545cd45678ace460493d815900ce221c495857110561f3c2ff9413099612f4936927d25c249ca2b8c067111222dc443892b02b20a343b08321240203a4187815d061601c412885ff1f0a1d4458f45678eba10547b8441d818e49fc77089bd15723a521f3cf3d11e90c9612795b0856b2e1c20a98cc801f003c33e412b98ce30442188c20817710547828d412a863522007c0bb0c32295415a8181035e06c4095832522ce003c09280fb07c22db41f392ad2b4e1dc21f3c06f03961124aca84650aea159c87c8b8707ce105c88491532196107490543e7985a2e44631400f9eba442492291532196019c0828883110a21bc43e88f12c962c2c0ba92392026003ca3e806f246a13e42618488864b06c422283251f2a13bc363412b830206c40d78a55017222c4095812501f60f842e68b6d0c86081c2b8412b830206bc458877303620ad452a87f5017603ec1f391672c32072c231916716ee586430c8465025510764e391ba825704ac2ba856714d248fc888902123f245dc93a90e121f23c1420e8049110256542f888c694d32e1cc6683d5172922c60c08a550cb622c24f4c31108863e5215ac2b5030227a419284ef13a127a652a882501f527460d8806f035e111419281cb09ea4c94bbf82e7879a11b215aca550cb6060441288b101f502ee05d8a550cf902ee05d867c83d711245db40bb9e3206bc4e891670362196c07d8825056a07ac09283e116da0b9c95680bb0ee31654105803285cf089403781cb085a4d0c405899f107229dc54989210c9e30b20f5c2b5035e459c07d882503621dc427792ad01762cc42cb859502ca00cc0f581cb08da27a41738bc68ee308940378a6903950ad60d780fb104a1fd40d88773044a2ecc1f08b6d05520ad43b84bb3a2ce29a40e5961907cf1eec1f387e50fba60e2534c42d08925be4534880b133e20e479987d90e0e3822534cf091a711b1e27a977e83d710b422481eb0d8e38324e8c67d088a3c640d881af0cb622c419284ef09ea01bcbbf8d1103950c963fa8445036206bc32187950b2e16541eb8b31079a003483c846d04aa07a407a803301760c944158bf5176522c622281b1035e02e47ce88b11f2a0c44154961913a2308a458c713064220945348ee124fe3c144584f9d8c86165c2ca83d700663e6c59841eb9eba284c0f54f9b879a081c0064f99979a11b27cbcdfd0c96379a429d01110a63f0a7cac46d07b220aa7a8c4331ea13e467e794c09f1b4b9c3ae8f71249a1f14219841514253cce7828f331e113e1670684151ab13dee3d38717100a4adc4cf915117d122c674a9399116239827b9cf5d1a1e35645ff920918f90ade20a82b69ee335243268d1e9ebb3d7420c94169ebb343c20b8bfe9eaf0aa42364f4787c203ea79ed0710b42168c8374f338c9e10546e54e13a4fe3b84ba08e1327323c149b14f299dc2379c20b8c429e3b379c621826f1e2d3c660c0867c9e2f4e646f38d391e0a3c4e196894e9e13193c68f4f059bce105469c4f03a64a2a62736c0870af926f64de8ea29b7f00b40944d1188da0f349924793a23249ec8748d1124e50eb63c9879907593446082964a9a1346047ef8cafad7e54023c6c78d0f261fc2644c4332669245648a88e0939f273c2ba4c23a64a072a5fac06f0396057c379809297bf01bc0e549e9ac32072c236810702be03d44f48265064e0aa45b6812893d31fd4ab889e8813b308c20c8d108137027404d8960978f13bc3fa8739030a1c8c094828117992ece235957110552e3e17f8cce8407080c1bb476f882e106468443258ede0c925b6c3772b261e6c2af86428ee306c405c949b0a4a29a401985950c850c96192877094d3526c5344b5d882a105c5fa4b1f8f4e55ac3ea4af79b9a0af46574af38e86559c3174aa98302190a2a9c5531ddd2a4e62193991cc21d3c39a4a779bce193c6e5412ba18604ac84d4a75b03a0dda2b8c595006515ae2b8856b0125292e13d803293d34c943d1916707430e8421d47718ee202924d6cedb0c963ab24c4d6051c19) (q (ReplayFast.packedGroup 6 0x1ed22bdc6610af64ec265bca631be1321e64b8cc1190e034465b4fb585f63f827d8cc8b1ad24dfc64e4f9f9b5623824a2c72726e63e7c4c58d8c88e311c425248e591ca4c5a496c94512593eb6ac3853684eb4d2c13a4fab8d9e0dea6bdcd7b004a373a6d5cee31b5600947004fa78a8e581a7d0cdd326e6370a0add3831326250c4ca895b0e4e4f3c98b85d72ef25f9402682430ac2056a7cfce1926e637822fac4e50e4e4e0c56194c7132916d69c18993128626544ad87270e821b449e793170bae5de4bf285b50bea0914bdb4385a706264c4a187410da20e1498b415b82b626927cece4b0ab239fa483cd95120e37aa7cdcdbb282a37327cbc46f1b99151e4c585471b993e363e48675150652aa7c3ce5b0ab23a427c2d3592f613dee6f185591ba53c4e3d387d4900f2ef44034ae38cbe2b8a4c7c4151e2518f63a8863c87cf0f9c4c7403f8f3600fa503c14b140d06163fa8184863703e418d445f88b2117a055c1430155024604780909ea31a24b0d46278c9a4d4c9d184e50efe3e1c3134f4782b21ad2457c4d3115d061632a81849d9f03a481a432582ae0c92048c0911d9d1cd63978734890f16842434b2d84962cb200bc017106d296e03b807d0af9180e07c84db14b5004e30180129e7b01f403b85769e6719c48b34f298b42504a78ec3cd00193c6e53d80269e331e8c3cb83372a0505360ab814d02b6426278bc4cf1e093c26047809107d13c16291960c846b096c11a4f03a3be47ec91f4d5b9ab657b275cc7a72b4a1f5a744c9e91c0936e63cd85931b724e021c5c38b217a43241c691b89d0b317417f8ce095132a2465242d58ea20b52736c5492a99384e3e880c6871742f41c58389215136e60f798569b1f1afc9e24d89997a336c3308cea9aff35fc0ab916c9aff451c0a990429aeb1e9c3d98d748bd31e6c2f448938f9a104a20ec8930839291e2f28057148d26fe84489bf24f535d63d78db89a23040c7544d099a1249a25c8cb911a9d34262a08545203933f607992e28a4f050c22281d2883b422c20e814f204d14562938515263d323e07f890e8dcf0a540fe423d8dce024a11dc23d047600a404480d68a7714ec6f14bb78f9a2eda644cff10ec63fea5fdc039007a42025fac6090c0e024a5e3c6e520912ed60a18bb5039d2ede0a1953d26992ed60a1845931290d3e78d9047069e417a5d9c26104292e866508ccb01a2323a5cdc0c7020633225cac04f0092402a4d2c4c7263116e6130873917f516ce2d985b88f6b2694c5d45138f6a144a5c8cd371a1a034467e46a384de549231ec4330d4618f211bc2ff046d2e3e3a8826d26ed2d9e5c78c4a96231e7c3799470961710fc0ea4af38f3e1bcc82584d70fe12b8e2c38af2957f2afc330865f1ce12afe73d86631d792a96b93865f0cc232e238bc6d10e2d1d36349874d1e8512c601884b0918f1ec44634a9382da2b0a53bc7450da252c2463c7b3118d29a69af8d8494c7366c74980d11d7d27a677280d11b5d274675180251b21269641d89a51ca126f627484e51b850a8639582ff04da0a824c4c0d11b1525e68b381ce928f1f9c68a48f582c2540a463c7a71b4502062728080917b00946c146b39afe349cb778c328a773a4473480d11b1d09d63d398b2843b1a4c39386d10f521c1c38e8995132625344ad89432fea1acc3b297e50fa6090c24d855d0a76056c421896126322284138827501a20872458cd891d1117fe37285ff291514c62408530910338fc0128d748f8b08c41cc479384262afa3b8c4e30e524da23aed4ad14ae333a38bd817128e288a1c2d7e5070a16d22c4c6950b1225d21cad79b042e0e5227ac5d71b990a5e27a84f3052e00ca0eac19503aa2a9217cc72905f11c0e7178e611d4e1b1e2ac8e848c873a549af8e608c7f1b4438e463b8e4e1d0c38395d5132a264c4a689430da225e42db87d28bff51f482545fd8f7a1e7cacf45f1a6be3a022dfc0e1122d16ee21f94fc8aff2b8c9528c8881bf1ec46ce400b81be002a2b8cb2f117a28c22b3cba914c51076449908b20810f9e31d86428797097c10a4321811e39b218dc7790afd05d6001800502e90c3e26a94968617013c024901e854f00acb3f415d8e4e53c2085cfa3055200a4b6e40bbafaa042caf240a581ea0a9c052400f8176003c0ae861303d706bc8b387e282bb05fc05dc1eb06362dc405d81af024a003c3208a6f02ba0c8215ac1d1039a11148b341eb8176003c0d781b106160c3c925924722aa056418d834b024e019c44388cf0642503405f82b50f9e0f84412920d2c4e0f2c1c0823f049e459c04991e103d62e2a15ac2b510550c860d881af001e5bac54c89d122cd0c6e00780bb035e3c0c0d8430f861602ec0d7800f1eba0d2c79487cf07c20c3c8c0927b244e05640338883110e21bc467962707960e04122825322ce473c93e92fd0f250c3e00780bb06163d741878641175a18fa185c0bb036206bc00780b9017a2d9c8b3844503a2035c3dd89e9073e52320aec5cd1f363d1a05dc18116e205741a580bb030205b4007830b0636492c7b5924722aa20ac3ef8f9702b21f3c1f0826f241a019c44388cf1256589c1e59293065e01c446d85ff2d0a2ed4bec431b817605741a58181001e3ca43e783e1061e460493d922700ce056444388cf2c4e0f2c1c0824504a6092c8e7927d234a) (ReplayFast.packedGroup 6 0x13d622287271bca13d474986712552149c4be81430f9a5f0469b80a90f36164c1d982bd045a331a27ad383131a4a349af8e5e87fb111432986570c8e392c75298df1326250c1fe86710a4e25f40a187cd2f82209c054879b0b260ecc77288e504623b7a1fec6530cae392c75298df1326250c4ca895b120a2e745cc844507021c9c3238ec11f3a39fc469848107fa5ec467186cf104e11bc77285b51dbd0ff63a387690eca167417d86cf18be412c2148ee530b611b20f3d3a90137005402186530cae191c0f39383131a4a3404d8dc9131635da04dc6470ca61c9c0f383fd0ce21434224839707520b149c1898d251a26544ad89050e8613d44c58d8509c6156431097b10a1609443678f8d1b521a4c351809b2b5d13d632386530e4e079c1fe86710a1a11241cb83a9270626544ad87431bb21564bd886cf1f1a209c27a450da70626349468fb11eee581c4138dac87fb079c3239383131a4a3432983fd131629a46cd43fd8c8e4e0c4c6928d0ca60d366f8823da6be37620f3c6531c0a3a9441389e88087195c34085ba802b195c323823d0bae00540f3834d1c66373c2c284450a1a38f433892a90a4e25f40a187cd2f82348c054879b076605b420a8a4700860ff41168cb0869b1cb4222834d2a864dcc9f7816d2f8239c21a6c34d1d2e143655c882711c1079e72c872d09ca3ad470b81e71da2377474741e7888a4aa4be08acd1abd00562eb823d002a079c39386470cae14343fc898d251a264c4a18995129a550c77684450bea17e44be81430f9a209c3cd95231c4e239471145f98c8e3bb432b8e1c8beb111439385f50ce24aa4293897d02861f34be080a90f36164c2f283b3092e085c1188adb15ee34822facca91b8e10cc41396071c7d14367768e1a83cf00543238eed0e86175c11e865309ca189c4d9850d0b0a19249f7816d31be263494689950cb61c9c1c08445104e5f040e781d1026e375c2fa8aa501a639cc59281e71cde4a0c23786e9145917d621995e30efa4d42286c74313663bb472e834d888a25f454997c0802b1c9c2eb823d0cae191c2228015069a38dc3fc898d0c5614341d485f51c8225f40a187cd0f360fc62c9822d07650d3622287270702194c32384e507e2161421e89f527de637c0b68995104e5f044ad926b069a2e0c73a81e72f62603c223434db1be264c9f783810bf205bc0b8834c87e3194c3238b65104e3adc3ae8e9b02b625f40a183f11d611d762d8929f126500563238657047a175c2228727002a32d46e982710bea390495497c11a4e05b44c745f58e4e1fe44c6862b1f0238a2286c65b276238a200ac6470ca608f42eb84450bea4fbc0b688272f821a343ae98df132a256c482898d27de27d421e84e50e4e33646fd8b830e8e09c4286816f02e2258433586950d2e00523aed8df132627d49f783810bf205bc0b8926b069b250c491891b087a1614bcc85f30f565d747ba856f0706094c1a6886a8bf327d432e8de28beb13943238653047a175c22287271bde333cb8a82710ff217d44ca898d02da258431597c10f064a7c9ee45d7a75208f632b86470d0216ec11e85d7104e238448387b51312377a2ebc827122908f632386570d0216ec2eb823d0bf11a763cf86e50e76500a11eceed104e1a7422483a90eba35946b8844927062634946899512b610f4aa185851dda1d0c39384e527de05b40e781d1128a2a146c1813f0272034c0f3823d11611d769c1898d251a1c9c4c58fa127062634946898b1eee11244ca895b1326550c77687430e4e4fbc0b681cf03a225146eb813f0272034c2a3823d9f1a1ba411e469da706263494689951dda1a743ae87e31afa492464247e38e4e13943f18433190d1f8eb03935119221df4af1475d9dda359234ed383131a4a344c5937f192d17e677688271b3e36040128e668baf1c9c32386570d021a342dd882727d24e0c4ca890512b6175c9f785f9058a112429d8fd70ab23f6c31097b1051a1a740b88c448bf34fa49c18995120a256c4c68fd10a7614369f7850d0e4e15642ce86212f62234c34e825106021214b35885127ea22140338f3b22ea64145768e190bf221122ebc647104e4e0c4ca895b0cae194c34085bb27d21c9c75b8def0bae11241d4853b0e8a15646ee97b11f363a6c36783971f19175e6cc9383131a4b14315899509ca1c9c66785d70eba5c54138841712c2312c3c184d9296a5e2c24793dd0f2e568c94f45bb82fe1f8c20f843f259216ecc264fe5a2ce4bda7ebc72727d214ec3a285591fb63f947cd80d11bba53d49c18fd71b493f962ac87450c9213943938bd918de105c4f9826f13ce3d6c00c8995309e3d0c32d816d02de05c4482890d0d2a1a5c1c181d1105e234c26180c511fa11c42a74fdb8ab21d143938e191f363774a7a93831bf63f5e32d8995072e0ea44ad8f8d1fa71b3cbd84fd1992633c26cfcdef1dda37522ebcd99199e2cec69f45619cfa367c73c44f589ea380a163c65d29e906460c1819083cf509c4c98943123626544ad898d0e5a1b4498b93cf2a165f942eb96a92ef25e040f382450bee158416394669f9f1eb4a8642378e8e08da549c58115253f2e3a1930a93a327446f24fc9920e23827e3cdc51ba217cc6e34fc39e565462649cccf194a03446494fbf81525ada7cdc5d71f353eee39383929f6f1ea453b47b58cc2))) (q (ReplayFast.packedGroup 6 0x4e640f68c4304da106421f93a907f6107c6c983290f6610d440691051ebe18920f6c0912572379a0c9c0910ca2379a0bcc65b0c8a05560488b0b1bcd03ee04893a71bcd02462258d3908ba3aa40488d9302aa3ab43a18d3b18863cd466481551d5a117475480911b26262c4d1894d0e860fac07d8d3b1886112c69c87e70f261b3cb7141559036117475480c702aa52dc43a8cc91d4e1b440c9415588ba3aa40f6844b1a720cc41c18e9d1c5e05e4694935d02a9064e22e8ea90e8202446c9832f085e086ca2394dd12a20ed441e934512ca0bec621844d217102462258d39066e11747549399079a44542228e95084e11b417d80910326509440d82171d5a1ec43608fe112d610cc9a38cc91306188a0c9c1931d51024622e8ea90122064e1ae882a8123190c367844b1a720f3419b9115084e3c74222846d04ba275c27a8e9508ba3aa43e087a11036064c57d86111d5a0c9ca7b80910e05190e22596f68c4708cc753445dade62094401844b1a720fac07d8623199248f422e462390060fac07d844b27c634e2225c62308963ab419683eb2732209407d84152aca11143bd8993131a22fc9468279188609bc4a7816d3092190cc548ea68c47105431146459d3a19847304643839e050c321462388963ab475486a3086633242188d93065a4e64415956507b226343dd928d188609bc4a7816d2d4e3a9c34987af27665aa44a4865b0c4613842c086451d391a8e2258ead0e864e64ab2899b0fb226344b48271199209ac3a19399251a1adc9bd8d932e663a9a225c81f1d520cb49cc84152aca2654482881b03da253c0aa8e9d1c5a0cc21c2c7bf2de90cc674a8181158e1f3c1988d9306ba207c68843318cf2113440f899127760e1468841ed818e040c137827118863324a5b8e9508961eec10b83b5299a3984a3a81ed1d4e37743e1949d1d3905e60638103273205e44c7977482f3031c081838303da2b0c3c1858702f23a54a5b8cc882ab031c081816f02e205543518d3882ab031c081835d1b260cbc3d69399169e2d4cb4a8415010a0ee44c9898d199222fc4a194b706b22d2c74a81550242161c2c48863066220b2351c0c7020605b430c9399084e0e0c0f6940b0cb213940d880af0a1615647304383818e040c1ae8d93065e4e64c3f8e9d0d46310c1c1826f082e3a9c3fd894f0e8226544c995db29b11a8e063810316aa29720bcc271018e040c1ae8d932732255c0bc88dc86bb031c08193992752379c1ae95650ff634e420b845d866e0f34ada8c4286bb031c08193a91bce1a8c74a8e6108ba26544c6894d0c56522475387591322622432d8e9d126613a42c38f8106ba07b43178647188605b4c3946a3818e040c7308745169e2d4c2d8887525523a9cbba841504390e1632383851d4d0e0e06381031d3a0d746f38b55051a0e0c93f845730c605fc20f8b4687071d84401882a86bb105c39780c70ff62634946862b02060e0c43a8e9506ba3e047304383818e040cb9d87a7252a39821aec0c702061cbc20b826f10ea3a542c3916b0c9a2d3c5a987fb131a18ac4c988bf132a11344c8865b1cc21d1427489610c5e1a5434b878502de05c44188833105a0e0c443885110d2223c03395491e5e3c04213846903465dd47938ef9016a0d7233dcde70b0a37f230fc6770ce219ec76d8e870c3e031c32d8ead0b0a192c9958937127620ec9e5899713e6319c3518db7065e536477587931ab210544f38a572f72394a351d2a91ab210543fe461f8ce2040c33d865b07d63ab49cc89f91cc21e9c3a795d5082a4aa469c45998e525ec215dc74b0d2613a4397826f240e1a8c425898d0c3e27ca13cc4290f760c4413c873b076a0aec0fb83568abf050c3e398e113c61e442cc945e855b163c2af936083d738ec0f58e1d0cde38e432d82ad1c7a1c9ca7a8e2a855b20a471d41eb9c7607ac4138e3e83d707ac71d88211c821e9c22282ad1c7238ec4108e411c56524470e41eb9c7620840f58dc71c82209c44041eb808607aa38cc4350f666312156cafd0cde0604536865303a2073c32087210e320ab44729324855b06b415698592c31239657e8a6d084e19bc0c081d10ca64d040d8973d00dd21ae3e58f1a87af3cc4329859707ae04a4a9a409b8676026a3f1d29d083224e23aed6f124b119263a2895c8bf313a457145f5923e245a0f5d3a9083e05fc0f545d78f5218ea2dac27f149515860a780ff12f6168cac2450d882e500227ac4272a25125e39c94e287fb4fbc75b43f18a3a29eca8343ab8f220eaa1ddc82904e90ece3318df086ef1dbc5fc434da772073a13ac8210029026e1038376802b026c00a86531dc6010c70086571c8e3a840f3827519be637c4c6928d069a19c41d9897c869b194c75e935f1cf509d6219882711c209d4c6f41e7904e3e7a04dc0150136079c1a643b38f361f340a1845907520fc21a6c6530c8e11141fe9383132a26344a6928d104e0d34338852712fa050c3e697c101521e6c2c985e50766125c10b822d04622b6c1dd8dcd19ba10cc9a8434d8c8e195c32984f527062634946834d0a1a38e49af8e1e8a1b191c4139383131a4a344ca895b129a1c9c329850d0ac23afc3d396351cd65ec453b86cf08de3aea2b0c647104e4e0c4c6928d0ca64d7c2b08e7d1f5611ba286c50d1d7e4924668450d8f624d7c9a884331975) (q (ReplayFast.packedGroup 6 0x53c1ae83990cb64ecc4cf938b10522d7a1ccc82907310ebe5cb866d16fd0e663378b9286bb209c41082a306ba19c45c2435d829e2f6c4148bd316d651dc5a2414f904e053c59b8de9168a2d043d382a305e7196c59094990cde2caa0a7c35d029e2d6c1ae814f054620a45e0865b0e4e53d43378b8c829f0a8c6f4814f07321d3c340865b00ae0154413882911c20ebc55687b3100a268c4ad82f30d9e5b442488b7e85e71c9c3a797df2f620bec58a855b13fa288c69d8a3f15ce0a0c3ad82f28ab710a487843af91c21c9c02b805525065ba451f871b124a2b9c91e82bd13fa5bbc23b4399904e2f6a0a7cde90d0a196c02b805510521b8c94197bb2dd21b3c38d814f17a629144928aef0e4e0e644b488392d2a1c1c53c84172dde280a1ccca232fbe5ec450182fb163a0aae2149364829f20a402a80572dd21cfc38d97bb0d9e1f2c0298925029e37d43cd95590555053e72889a11286053c1cc8ac8829f39444d08943029e2de49638b5e829f39444cf88391342250c4d1895b0f4e0e0402a804700a61c9c3e99565163e0e4c0a783b50f0a15742ad83af2c8a0cdc4d546e3905237a402b80550dc61b3cb7086cb0e0a2ad45538a0b016e29fc39382bd247a29243f389cc8e0b1c1401287a50f2a196c05b8f3115a252645624705816e1c1457746e38ce237a432d805700aa1c94366873f0ef61eb437187d7887e05fc532477b8f9e2ad454788c70ef51c9632d87a5016e1c9455a8a8f0e9e1dee40289a112864b1c54547258f4a1b8e3718705804a03445b546e395de2b243a788051342250c1ccd2c715890d76414882705460d741cc865b0dc62d2439394f50cde2dba371c67105451ac65cf870516d516363258eec873319c45bc435d85461a141cc835d11c217cc5af435d854620841ae8bdb09232d8caa1866f172d0d763a282a310421a141cc865b0be62dac1ae87272e0e277c20c841714b21944562439980ae014402990df1fd6150c86c435d8b622dac5ad935f0e4e268c4ad835d0f2e1f2c545802507f62b121aec05700aa0e64365955f0d9e5ec457c42a385461134ba742a380a2014c47282a309d20d74248865d0e4a2eea248c35d17760d745b982a311ca19841ae807900ae0154029807d02f21244323861720621efc3f696d1197e16043cd9297075e1ecc3d78aa08923014402b88e505460d7430c840310fd0d7615188e509d2015c02a805100a6241c48781792d8a17bc345887f0c962dac4da8b630cc21e9c72884910dc626844cf90230296506c4a193710fae1f4c31786cf0b1a5b445038b5b06ba1ac43bd91c6921f015c0288b8526ea07ac32b887f0c962d22483c2a311ca19744838b6b105253d43938bd2920f1984274805100a61c969af8587133e4dc4317816d03990a8e1518eab16990a8e47282a31dc22eec5c4872516e64d7c4cf883931be5f7458442a391ca015c02a805100a63aac5cf874f2e9e0734216816d02fe2b444838b6f2d8a05e45cb85ef1d7200941da82a3152d241e21693e513ca4d7c4cf88390fb2637c52f8465160a195cbe448e5965e2394595951d0ca601e403e88272ee5239602b8b4500aa014c4148b3d0e4e239459396c502f22d042f787a71642192cae793cf0d9e5b4459b48e5aa862c82358c05500a21ac480085432395229e2228a64911f163c3fa87bf1601220639c904890ff342474645ad836216b40da48638f4e56dcb034851884e3c7241ec9992d290cf63d1833d0f3915463a284e30ab2154241dc41717e120ce376946309aa58244e4457f865e1ecc2bf480d9052031a23bc0c7105220846b084771a9e238439393491a6111de0639395018e194c23b8a73018e194c52a8d13105223843e18d250e5a34f4406864f0822119ca258c65190225c4680480d94e6194c52a8d131a7a637c4c6928d13160f5c68047c3af5e031a23bd8dd1a89063e3e1946308521dcc23b8597031e16d410489628f8713bcc1f83348f4309d43484785849e094c3b3441ba9fe1fea19cc41b0672469a1f8c42707e105063e693bd04664a0c3ad8675050a12ac1998aa30282548a3c1c72d24f1170e08381452db6170a090cf0f02411dee122838d121d1d6650780748e9716dc7a3471790fe598a381c3650f391bf61c686d582965542258c4d31b1e1afc25846a382b2132ca6045c38b9e0dba0dec4dd16e902a605496b706fe51f40de817b25ea2a0a299d6db1f1513b61338a2c89231bf47f641918322108c0bf915a83234e4421180c10e7a1a8c2e1819125924e6c18f81870066124429986d50f1e4b8c27646d589221cf44e785328d470d1c0c1946c8323108c2e192ef0182195c89281b109220642322c67f0775190e09481ae8bf7168c2fd462580d60762311d2db03d24c9cc10438f820a0e3c097445d8eb60dfa229c415082e2f72225cba111c111060638383820602421aec49b0daa54fa198cb390832105460f420189b6080214ec0ff0b4e04820f6c3bb0d21064e3979545114e0a720bcc053256903ee327872d065a10544248a16812302440f68c428123064c69c80911bce05fc1a580911bce107c0aa8ead08820a3407d8cc916aa114c6c9881f10363aa40638717168e3a9a0aac0fb19924e643a88179032634e41988e9d02aa19dc0f68e9518861ec467443318122379c0c9817f1a7205e407d8cc90ea2) (ReplayFast.packedGroup 6 0x1eea33cc7a71aad19ce0b1856c8cdb1a04346868b0c4d1976b1b94c50ed11916138898e867b4c3cc2a402380460cf2314c0231065063e011818e8c4f008c3d041418046050230cc0230c8907b601181ec8c1b008c5304191804606422afc0230abd0ab601182ac8b6b008c2da4275804609d200ac02300290eee01183ba8c07008c30145f5804636e22f4c02317e90f9e01183e68b9b008ca30400f8046003a2b5c0230ad5164e0118b6c807f008c01f458b804651aa2bfc0231d6515f601191c089b3008c26c4573804621ea2b8c0232f0915b60118a088a5f008c30644e780465d5a24ec023156d126e0118bac8923008c3e3447580462ac2206c0231391100e0118aaa8233008c08c41dd80460772200c02308190f960118976875f008c54f439380462a321aec0230b990cd60118a80863b008c36942f3804629c2155c02314dd0a8e0118a6c851f008c52e41858046061210ec02314a907060118a5082f3008c5274155804629320a7c02326dd053601185928127008c520407d80460c7203dc0231475015e01192fe8067008c01940558046024a029c02307c901463948fd2808f1d1410e402380a6008c22482f28047008c02b807b029a2e4a011c053051e008c3d8814f008e155402a805100f9015e029828f00461ec40a780470aaa0154028805700fb112417782fb0e4e01de3a1926e80af1f5c029814f00aa014422482f305de2b841888b3d13ee1cbc20b95c916bd014e03d882900f6011c03b807d0af2015c343882711c20a3c03b80530fae628c5708445004a2a9a02bc28f0e4e1d0c0238555029e008c3d893a31346256c3b2876900f6209c02b8b4114361b4417f8179166d015e03d8827008e1a1c14787270e8615540a780230f624e8c4d1895b0eca1b3c3b482fb129a055417f817900ae2f144f8970727221f9c53540578046053c02b8051093e0a2c165901e82f301ec41380470d0e0a3c39387430aaa053c01187b12746268c4ad87650d9e1da417d805700aa1b2c36487950e360cd40bc82ab13f905e614787270e86011c2aa814f00461ec49d189a312b61da417d899f10725c1c20887f926ca279432589de82ab01ec41380470d0e0a3c39387430aaa053c01187b12746268c4ad87650d9e253402b8055147e522451b86cb0f2a287c19a95431455008e03d80470d0e008c3eb8ac9029e0a3cac0974f02da11142248a8f0afe289a0a7c023051e196c0a7865f2b0205b40bf974f159211142248a8f0522289a0a7c65b051e014402983af0fae0734ba7816d088a11241ae407b80f61f5c56c407b829e2a6c0118b73051e01ec5c4880300a2014c218832f0b1605b423a414f88820f642228ba880f7011c2208393174e008c5b9828f029e126c54d84490ae1008e023817900ae014c01185e5051e01443eb8527039a5d3c3398a9b02da11241488a308047011c03b807d0ce215f43388b2f051e008c338815502da196c0e082f302fe0a8c03d8433146101ee02a8673142201ec21a938114fd0a8e147938f133e4a8c56c82f3051e015446c82a306520cbc9c08a9a8547100499a826b122227120aac6710545008e0288053039610b422484450ce2011c03b807d0afa015c01188570cee0a3c20184910f662e24597828f27fe16140aa4491950e2a5c5508a8b0f5e52420bcc68f0d0e05e21d7c65b1d550e4e03b805700fa0eba147c491051e011c1c98687093a3aac5cf449d851e0e4c0238b450ada2f4c343805700a61a3c2f28b850c3219743584491808e01dc03e857910520e4a1d7c6eb0af90a3e410881f051d0e4e023807700fa2eec2be881708810a8e79e8046851f296c023414d8cde3aaa03cc57308ed011e02382a3051e0e4c5d58079103619e45cb8b410e4e196ca7a8b6280f3011c5dd8047072620ac1518bab075e01e432d849114ca05b420187d7029a24d45c444918546196c023839317561d0c216880b133e20e441583af00f2100c9c1407980f201f432a84ef267206040ed849b0c221e3c3cd879508c2118c3f895351662469c35087390a5d0ebe32d83af0922545c216849b83022992248c99f10720244c6f8b08875f1f5c32d9085029a0e664cf8839270505363a1872700a2014ca8b8805085a1ecc0e5816d0c522a5c377814c87270a3c0238825018d0d765688a97052228aa179c05500a2139a147c0470705053e0c088a6829b2e7c5688433145501ee02b80530f2e17a2023c2a3029e0d74413839900f6011c0a686c71681053632d93b3134625343d7948905e5011e32d8727276626844a189a312b62534342804700a2014c14794892a5a5f943689779136212740a6944d0bea0e4a147c827092101ee151814f06ba209c1cc86850d02196c03d8627051d01ee03d814f0d5e0a8c1ae882700fa0e643b086f70e4e196c9d989a11286268c4ad894d0f5e1a14023805100a60ebca9697e50da25de40a687d307260bec48f849b097a19b459389b70a862d44644449b808e01444dc8b2b09362d442a18ffa851f1c9c9d989a11286268c4ad894d133e1ebc023805100a64e2c1478b1515ea26bca9697e50da25de424d814d289a1f4c48f9318851f4ecc4cf938b16c64ecc4cf938b0e4e26844a189a312b625343a487af008e014402997e50da25de4b83814d289a1f4c1c982fb123e4fac2ad89a5309e0a3c4d443998546)))) (q (q (ReplayFast.packedGroup 6 0xe7c7aa8f0702c60e0437186d31ec2135c36490731106221c47d88cf0a6e3d240a586c68d93058c36486148da7058c371839f1eaa01fc78380390702050c89486d30f9e013cafc8f628da71b8c03686d3298213147b746e381d603a47b28f4f04ae15b2369c4df16ea185406c86c98f9e44a2363c6a11edd1aa677b824504a6092c7a58f6f1e920e8c1d384f0879f11ac7a7436bab223c7a0a5c6950d2616c42ec8f63097e129203fc07f06d63cba03fc14b1eaa058c77b823f049e0914129824b1e9e3d2c7b78f490ada0e8c1d393250d42137c1b38f651ec201545d785cf01ea3bfc4578efb00fe3d8a1b5d32502963d541c0806d06960f0c46796708297041c0b1806d1dee0e741cf8143264a3d2c28e844f079e0dac026922b1ec22aec7a4967d2dae00f41208f65231a3cba036c6970d2601b4797815102ae052c7838f551e2a1aa41c0839f264a3d2cabd869c8d533cbc0a58f1502a23c1c0ab8f5502b23d9c0a38ef70b851a7634b834b06d607fc7a443438f960d0c3ce468d8e523e14c6f4679909e597a324c7af00ed0b9e6de846f25060b9c23d967a8c77165c01945b39512385a2c7c4e90c91125e1a985aa89031d8431341878512061c20541898b1e0624011418f993e04b664c818f084e1e8c21b8c9b0b6617cc4148ca1092e325432798df06f64f3c4c986cf1b9a246c4a194e329ca5e64bae870f0902046c1da86ab09ea4bdcaca812c892f063c3d188291942125c325863a892f16cc21b8c9b2706264c48d8943092d063e4108ca5031e19e464e418f992e32644108ca5105232843a1872718e210dc64d85b30cc63944b83899f083220e45f098df031e32522aec64b157110de64f8c990b661a743d3868d19421c9c2d8951d193a192c3fc8993131a250c315928d2c0e10b42ae83812552050cbe0843718e205b447388e307825dbc4398883192a04d4033865721351a764108ca48cf319e42d9468d8d3a327c40e8ca50d1a325464b93751e623272346c5b3193e207465288b30d1919e633c8c988d3b16cc64f881d194a163c346cc99193a19e632587b5192d0ab63df82ac8b6716cc64f463baf5e32722d9c827194515762ae87cf10422e6a2aec55d193a329464187ad2922325a2aecc9f085a19bca8e93412f5e194c0c08429039e07448b397a487eb0cb4ad543918f165a5a1adc27b242d0ce6946898a822b4c3c08a81aa86030f3c106800c856f1ef434e421b84361a3471b421b8d6238d410d8ca7056e53446e280251ae6110c18090790f9638c49548e2b079a1e9c31f87bb1852105c31d4301856e1ac471a821b194e53446e280251ae64aa4715863f046638c436889eb1c350ade3588e351a321e9c10d8ca70c7e1d0c15b818306021aa471886930da24e9c6e28e1b252a13a433089a32b8a2c7c61483b50f750c0631f87431c56554c32f899f0e4e20e4b8396950822257c6e242b78436329c22486b11c6a18fc9db81811b8a009470d8d730abe38ac9af899f0e4e63b210dc21b0d6238d210dc2b70d9e086c3f38c29247a19446e2421b856e18fc36b86d90f4e1c9c367821b0e86346419c8679057a581c6148dc513462684b4f895b117e23146b98fcf06560ee41c8821706024564bf8878b2cf21b2a180c63f03ee0d6c1fa8e1b060215743b442b7856e16cc6b986c71b8a10cc31f87430e6a5bbc61445b38d8e371410d80250b6638d2363c651056d16ce31f87270f7a0e043d984351fc20bfc34e8c28856f18fc68c82b71ae654dc9bf8e35133e20e49c196950c8e1b4c6e242b78672346431f85b3056e37122d9c63f2d3e30a439582ff11523f8410b87a712de38d219cc435086616cc6b9421b9c621b1c6e2821b1a6a0ce210dc6c71b8a18fc3938e310da238d410d8d190d921064614969f1ae610d49be86470da70874413940c8d9338c431f86c71b8a1c9c3d78743290e10d419cd3a91ae5086e718863f0da238d43638dc5058a1d0cb918339185229ec13682ff12de35cc10d843526524dfa363c63f0e4e1d0c21982bd0e6a3464614979d0c7e38c421987430e6a30a439382bd1a3234d4b778d72855b060415646a98c1a35cc01293a71b8918fe7198829012116ce9d48dc487db105c1378192872b302c0128c4885cf050cbe841838122060c4108ea48307060c6f280910d8e0b9c3644287905219b20c1d2b9083e4e9c6638c4104da1cbc3588ea307da3a843a382ff0ca234dc20c929d0e3a064c31f89950d9e1b6436b81f71d3e22944ad95dd0ed2039c1ca8d91124a63a499d87cb0e2a0a2414381830d8a1aa42398032872b4a744c6928d132623149d38cc70f5a0cac1dc937f0fc63a941fa839487db31041f686511a6d0fb69d38cc7253a263494693a91b224dfc40f8ea485cf20a475088271d461b4c3d3844310060b9c3e985ef002a110c4148ea1104e3a8c36982e70f4e1c9c3a183eb07da3a7c29c87cb0466310483c876f2a8a5c1c4ca865b12b65682173c727130e26044ad88390d825a5438382fb1a6e104417343ed8f4e1c9c3a187d50fa60ed41f695a12ab6196c208970687db1a4c4b5896912ce4d1c41c928d2fea1c1cb039635042e0fb42d9802702863a4a369c6cf0da211bc74f46c9998e20a491e8ea118821c9c15e96ef1a6d1b1e3468ea513a21ac641380908d1b2084048468ba7962664ab24681879a) (q (ReplayFast.packedGroup 6 0x3d3c07480011ece058c03f806d0072076444188fb113259547b5814b028a41ec0f0802f1e3e219c04c8efa8297058c34a86930b62052c25284a71ede01c42a482231dfe3d2c12d8c6a82bf00047b385d911bd000626a81e502be000200bc6950d2612f400b415f807200dc7838efb02be03dc02a400180023dbc26580411e9e09440f28f2f01d213541648f6308e659fc09c805501e63bfc02486a280033cbc0208f4f00fe3bdc12f80011e9607bc7b182430592092412242c9809e03a403f806d0d2a1a4c9d58837111223ec25285b122ce41cc7834243807609120f7c473223e1a640f740018486000212fc0411e9e3cbc074807f00da3bdc03884bd1ec611cc88f869903de3d2c088822283df08e435f81ef2dfe1c8a111c6970d26088a0f2c0411e9e3cbc074806d0d2e1a4c044808d047e07947b781bd1e96077c44188990447087c16482cb1ebe070c77f41e5847e03a403684cb00023d2c12c8f5505c623fca07400181d201b434b869300023bfc0e18f5f0592087c088c89f03bd000602686970d260b2c10f8899113a20dc42e800101910106797811100823d5403f81e522ce3c1c12f8f670ce643b411f825d1e3e088c7a4425f822201fc0f291671e0e01b412f8f690b460c6c27c851f1df6038c94d431b822203e43bc8a6684bf17bc28d83bb0635079608880411eaa13540f2825f1ecd079607c81630ce60704862823f04ba3dbc7a581e51e910106131804084bf044426a82a51e0e16c412f832709963dbc09c81c0864f17bc03696850bf60b461dd8f6884bf17bc08884d5054a16c4036892f1256225c4a0888705c63dbc3128f0704be01a40ff8244854b16c407c806d02be17340e08055218a3d547b7823f04ba3d2c7a481e51ece08863e884cb125a0b8a088c111044216c47978f651ece131c075807f04be3d1c79981ec84bf3d9c797806d1e0e40f47b483bb0d6908861108eff009201fc8b38f0700723cbc7b281111ece131c075846b1eaa01b4a07806d2d8621147b7824b048b1a847a442219e5e3d940888f67098e0884120d47d1ec5078634b8695028a03f40f041119e5e11ac7aa8f6500fe3bdc0b184d704823dbc1329223029e3bfc07a8efb048a05140888614848b1a542d885d50bb23dac7b18fe910c259b2120c16301d601fc03686970d2a094c26482411e92097402a8baf01ea3bfc77d8049006e449c04b86c9105a03f40a2424184a601fc01d86c921da459c78f8f07044755dc0ff41e580761a4c0a586c903ca2402110cf671eca03ac0e28f6b03da1d2a03fc06d054a3d2c1228161073a3d7c1118f6100fe08fc12382431ede3d3c0a780f101ea3cbc77f8efb05a22baa03fc2411e0e00e41118f61048a0a947a5804d00fe3d9c1c0806d0d2e1a4c11088a106d6097c1d18f4f00823d9426383271085010626a80f900810e8e122836b04be0e0434b8693054a3d2c110889911060904783803904463d84026807f1ece01b4b6c8f6509aa010479780f724ba3bea1b5c3810d2e1a4c1528f4b0442226c44882231ec209140b0807f1ece3d2440c828d06d6131c2658f651ede07041338f4f003e0a5477d40b591224fd4b5a96791df613e405a436b87021a5c34982a51e96088444d88911e9220641228241114625644508f070072088c7b08161009a01b442180d90ae23dbc36d8305079d090612282a51e960e0434b8693020e4c947f9834b1e920904abe4223848a0a947a582231e0e041c1d182411fe63d22111c07f1ece130c122839d1ebe0a947a5838100da1a5c34985a505b623dc47c88a110da088c1688eff036e0daa122c2a51e9601fc7b383810d2e1a4c7aa82450442226c47883c71e0e0f247b083e589860b6a1e4cf55054a3d2c12283810d2e1a4c110889b11220f1c78381ff1e9201fc7b388a312b20b8c36341ff8d2e0d4c0ff43c780fe3d9c7aa83810d2e1a4c1528f4b048a0884451895905c63dbc1d18f61264a0e96350800c87470e0434b8693054a3d2c110889b11e22264026807f1ece01b434a803d098620dc24585a11ed206941cdcf2f01c63bea171c6930fa2094c26586dc854b0e7c7aa807f1ece0e040368693054a3dbc3e8825309961b744ac88d507910b6e34a85a509150a960a182a5073e3d541d383a307023bdc34b82db0f3a541434f93251e923c1c1a98fad03fd0b6e1d383a31dee1e3c17182db1ec6134c41f42e385c63d94193c0eb1e5d0b8e06c813703790b6e03f8f67097a013c152839f1eaa01b434b82db1ec21a840068f49264a00ec783884106a6434216dc07f1ece12f4027838100da1a54349803d2c5a01cc468890311f2129424585f30b4a0f1cbb88f06854b096c1cf8f55074e0e941d18ef700d21aa4125824f0f1e044c7a48f4f03d21a841718f61028622bc1528f632516436c0af869b0736022c378832705b618b4391849b09ed0a9615283e508f90e6e34a81c1244601547b28eff01ea150c77d83138a02159203fc16300fe14dc1cd8f4b073e3d54a8886a904a6092c127878f0b9e3dbc7a48f4f09be2dd4af681e90d421854189869b178e5d121cdc5371dee091412082470dde3d547a48f6f0f9a173c1cd84f08ddf091412386eb9eaa59f47b745379e5e0e0434b86930a6e3d2c1108899294d1b4e26d88548a6f14dc79746c98bb23d8c027806d029612fcb43453780fe) (ReplayFast.packedGroup 6 0x1a4c0cd8f1f020a01c47b183bb007901c6b258a0f014d00f602080691ece0f9478386950986122427c848b0b423da479780011e2a066c78f8105007a012c036869715aa133c78b8eff0aee3bec7c9809f01f220bc4168f4f10b62104426966b05fa4962034cf2f00e23d940008f1500d23c1c07f80410d2a03d43448f690b4e5af4035848a81eb01c47b284db01ea3d540b487ed0c2d03d60348f070082000478a869501ea3da42d3848b09fa5884abf84c51ec60e041c685b11ede4bf47a540f58d2a01040858efb01ea13e424484b91ec613147b780711eca144407180691e0e000478a80ff00da3bdc92e95f1195e22141a58353051a5a0c7a485b91dfe1dac67e40f581c601c47b280011e2a01a478380ff007a03d425c8f6315aa3bfcb419060821701c47b284db1e0903d60008f15009601b45a8837d1e9d01c602086951f72130424480691e0e169c7b485011df601c40cf8f1e80e301a47838f2f01d601c47aa80011e2a5fa4b2083b7231d01c679781690d2a01040348f071f72169c7b480711ede137c3f7933080e303ac0b486950082130424485011df601a47838fb90b4e3da401e80011e2a012c03686930d9e01c43e78117047e091c128824d1e963d3c7a480f5141a2aec311407181d605a40008f15009601b40cf8f1f20a22194ae6834b20e6220c443886f108a1b5411f838107d101a6020803d0d2a059c0348f6f098a122479780711eaa03340008f15009601b434986031e9e0944074807312b2040636e87cf040101c67978695008201a47b784c5091213e401e81111e9e01c41be8f6480d3059c01e806902023d940e08f4f02163d547978111849e000478a80e92cb1043e0cd8f1e821704047b28695008201a424481670fde14bc7a880f71ed2141477d41018d2a01040348071091103367b280718a0213fc77d81a51ed101a6038806b098212e47b28f631e5e002e26f806d00163bfc079811100fd002e0b381c11e9e137c0008f1500d2139c5ba8f5500163d2a034c6970d2603dc77d80691e960b2c3ae821e80d303dc77d80011e2a01b435f9681242200c42d882391b1e0e0416280cd0269010647b88ef11e2228442c88851e5e010425b807100d6130c26084c509723d9c7b28f6f1ec601a47a790731e0e01fc07980f71dfe3bec92c82c505963d2cb4080311b1d01fe0008f150d2e1a4c0b384e716ea3d546768f4a80d301042628f6f09823d942618f6711f221b40008f1500da07040b38f07053a3da4344877680833cbc477886f00023c540208f6700d23c1c0b3810101d203ac371807f1e9e3d947a58f1f0c061bf47aa41019e5e23c444280012e0a3c52076c6950d2603b2034cf2f00823d9c478888500d241ca076c543094501a679788f910da23dc44b80011e2a01b403480e901c603ac7a78efb1eca180c08f829d1eaa0d2c7b481ff0a46042c7a440dd849e094437540419e5e23e443680011e2a010478380ff019f1694b8040a78b7a069a03fc0e300cb065c77d4041807a23bc47c8f2f00823c7c79788f1110a000478a819713f63bea020c86f00023c54025806d0d2e1a5403a8105147a16c42de812f105a3dac7b18381012a027c04c8eff1df603bc06b81c91ebe0e3c7a582e125fa3d3c7b780e904a201ca010cf4b1eaa27747a4400180fe029c78f80011e0e459c03285b100823d8a000c0a71e3e06dc77f80011ec200847b384c31e5e01b416d88f1110a5582053c0011ec200847b384c31e5e033c78385a505b6182c05340cf80023d840108f67098601fc03686950d26459c2d880651ec611c447e88fb11e2249c24596850b420b42032c07f22ce3cbc03280e901d63d3c7b284cf0549019603f91670bba1784797806d1dee1a5c992834b0f460d9caf98f4906c23d54125888b03bd008679780011ec200f403f806d02c6008483d8f1f00ca3dac0e28eff0092037404f81e080cb058c03f80211e5e459c783814501fa00047b0814b00da1a5434984b90242169c7b486d31eca597c2a096251105008679780011ec21a5434985b10baa17647b58f63097211c447e88fb11da23c4441885d127e122427c80411e3e019477f80cf0cca18740108f68819f3d8c2a08f650d1e172a032c0dd1cd901060008f6109721a4c23888ed1e5e01b40db82f71dfd008627c806d03b2597c06c86671ec900060208f4f00023d94076806d004206dc0dc81bb1e5e3bfc7af8f6b059a4ff4067402180823d3c0008f6501da01b478f80211ed607140e38f2f1dfe3d7c9fe89e0804301947b1800100423d9c32d80411e5e07b47b284c71e9e03b403681df110e24ac806968480cb00047b280211ece196c263806d0d2a12842db88fb124e07b4b42402180823d3c0008f6501da01fc77b81631e5e008478f80651e0e041c8b393252bf65b6c2e785c306ce3d8c7aa8f49009e12ec778402180023d940208f4f00fe1a540dd810f037243b40db8f6b2bf63d7c2d88eff1ec60b34b3688610041019601c8f2f09ae058c0208f4f00023d94076806d0202000c04f80991dfe3bec802823f298212ec0328f6282030404797803900023d9403f806d0d2e1a54b2f8883105a013c0a5cdb51ec5000679780411e9e03a40008f6702c601fc0368ef70d2e052c783810722ce5b6c2e785c3264a3d541a58367049e07644458f488297057c7b1804f0082))) (q (ReplayFast.packedGroup 6 0x26612a862281071e6478c407f8f7e182404781390b2101d63fb91da80e341d42d39236803706ac00d81b480db35ac20b8c1080cb019420c8415180901ae608841919fd01a62f48dfe80cb20ec6794063869e2d5a02bc78b0755012e06082b905825e8426a807c808b3c741e68f5680831d8413a403d852a4c4a01bc4691e4d00869fa8952802f192c724400b82ae05647ac4001802e3d9c0008f150082002c78380ff008a21bc441887900da15847978f6903b201ac0384017806e002c78380631e5e005c77d80e300423d8c0008f1500da1a0c0ec8f6b1106170413440378016018c01b8eff002e00f47b092810b9500de34a869700023c540058f0701fe00dc02580171df6025c417887110b620b40108f6300c601b402b897b2c4649642d8849907020b1422882191e9656547a480dd04963d3c3018f5480af000478a800b1e0e03fc01b804b002e3bec04b80db014d008602b803d1ec211cc00b8efb00c659942d8970309f2008202bc017073500860008f1500da020c02b401780163c1c0008f15002e240c43c897b00c600f47b0851f09aa5ad47b180011e2a17047b586832c19005e01e8f6100c65ad47b188670056005c7b784bf00023c5434a8693094a17047b586831225005e031803d1ec2584414680f700163c1c0008f150d423d2400b889510d2047c1a98f5502d214ba00bc00b1e0e1a5c40c95291e9628d47aa400b807a3d8403184d50d2e005c0b3806900163bec28f80f700ca219c02a8f49005e593cbad828d0fce07f4abc807e801700f47b0801702ce018c26a80011e2a01b403a800b1e9e180c07c81c10ada431412e80211eaa3dbc7a58f491136228425f838d112221dc7b1963b11be0d2c2d8812901fa04ca005c07500d600f47b080011e2a0bec0058f6f097e3d8cb3c84f901324fd444280568133018c01e8f6101665a3c04c8eff01523c7a005c069002e059c01e8f6100c6135434b809f10be002c02a807f04c2226c7a488910dcd027e03a806b00023c54797809f11065c12005c01700ea01ac03480631e5e002c7b180f31dfe059cb3385491ed61a0c818409f80c600f47b084d500d2005c450807f01e63bfc04b8897006e000478a804b0d2e1a5442c882d24b203f416282cb2eb63d2c34e83a5164501d60348017006e00f47b0806309aa000478a804b00da1a54349807511f6216444c80211e9e03944218941013e3dbc03f80f31e5e3bfc00596671ec615242528f6b0b621a0c57d409f80d2005c0b380630d260402010c01702ce00f47b0806309aa000478a86930c0603e42b690c504ba008203ac069006e000478a804b00da20dc0718f2e80d300f47b0801702ce018c11f856d1e9e094412482451edd005e031803d1ec2000478a8f670082027c77d80171ed258ac7b184bd00d2240c797887900ea043a04fc04100c600f47b080011e2a5ad40cb8f631e5e3c7c25e875900d1005e32380af002e3d2404f80171e9200f47b08f550d8e01040368220813f3fcc01dc1090361005e01e8f6100c6135400b824904963d3c7aa80f90b99005e02080011e2a01b400b8f6f099608847aa803b1112015e4fd8f2e807700dc01e8f6100c613540008f15009601b49d58b1901b217347a7401780763d547978041006e018c01e8f6100023c54025806d1dee038c00b83f31ec60e041c681ef1e9500ee0208037007a3d8403184d500023c54025806d02ca139c0e08f2f01b23d3c00b81d91ec602d44424037807a3d8403180391e0e00ec7a480371df601947b380f70a3e1a4c16f84d500023c54b5a8a05061e1a847b180571bea3dbc2de8f550bfa1f445bd406581ee13540b38a0500a9018e01e8f6100023c5403686931eca01947b384d71e5e03ac04f8039007600dc0318f071e923bec0b381971e3e506cb2f85b1110e185447f87cf1e221b1a04fcf651e5e03ac01e8f6100023c540368695019a3dac04f8f0701fe076444188fb10de2ff40659612813f3d9479780ed1df6027c075803d1ec201947b384d700023c54025806d1dee059c0cd81091ed207645eb88870b62113c30a8f550fd23b647b740cd819a06fc04f40ed9eca3cbc04f803d1ec203340cb8f0700023c5407f806d2cbe220c43796130216588a066c09f1dfe033478380011e2a03fc7978eff1eca00f47b0806d2cbe220c47d886f2c2616c412084bb01d903367978f6500da065c0cd8efb1ed219e4b48409f9eca000478a8f1f020a03d477f809f019903d679780011e2a3c7c7b280eb007a3d8407a80991df6506cb20810b8b6209047b28f2f00da03ac01e8f6100ca3d9c26b80011e2a012c8a6823f01ba40147a7961902d20b94170838a81eb000478a810500961a5c34a882f110a3cbc0008f151eca03acb82406580ca3cba066c0e1007a3d840008f15009601b434b8695105e029c43885430262032e8068f62814f1a5c34a80ca80cb3d9426380eb00ca3c1c03680a7126201042fd80711ed1029e036888d03b101c601e8f6100023c540368903126201a4b428f630cae59e2020c03d1ec200040208f1480cb3d9407584c7007a3d840008f1500da076444188fb00d23d8cb3c84f928fa16c4a0d808300ca3c7a034c6950d2616f425240418b6216f4120403d8d2a01040348f6709860f942448f07019a01a47b386950082130c24585a11ed20f9478380011e2a) (q (ReplayFast.packedGroup 6 0x569c1899512b6378c3a287270ec200543b285551bde53d432d80730bde189a00acde3012e00542749383131a18ac3b0866d03fd025e3688dcd0d9e00542379383132a256c3a287270ec21f9c6f785b300e653d43b485ef0cb6155431340159bde1d1439387cf0ec235bc3d68dfb00e617bc081951d1c0a192c2c294f509d24e0c32d8995132626340cf890512b6246c4a1862b048e005431397932b42109c0b686cf25a606c46e9851f29ed01ce6fd87cf012e381412880731ba6063cc6f864f132a264c9e7895b128637343e4875b1bc60be42cc865b0d9e521423784ab1ade02a45a58246812f1f3c32585852706264c4c6891b128618ac2d5811b012e374c6f19793276205b432d8e0d0cae06bc0d68bb51ade2d2c2138246812f378c9f7816d0c964e0c2c28993123616ac272811b132a241439387610ab2383428580af0cda06b2039cdfb0e4e09446e998df0c9e2654482895b1bc63dec27185990b3a142c3678c27128e374cc6f899512b6166436c86210b3a264c48d898d0c9e1c9c5748aed00e61dfc3be85a90b561dd4242811d04e602ea039c7271ba6637c4ca895b0336264c4a1890d120a193c9e7874715d22bb4ae786d70db20f046f18f7b00e6138c2ce862111a6142c48184830176129404b854e84a322cc70641ff9bde5d4c0b6928f0cb604b416281ff08c2069a0cfc993128626544ad8def15d22bb419583b90f5a2d2cb86975d0782040c2f785f71bf654741dd8e050c96212437d87011e8220a40cf8e1683fb19747a041d5849638620aec4ab1be9012602485be82ab137c0b4805481cb1fd433b88f481bf0da44c240c58fea18ec011401b87c2119c00d40bb81ca504200dc1d5104e206c1ec846b08c620943fa87dd0fca1fb43f5867711ea003c0aa863500364e74b0c80ba80371fd433b88f5001e055406286470cb6195419e801b083a01bcb0c828d058a037c0ae8d9d1d9235045ac8df282bb05743fc8251132a34ac6aa81fd1a3d094620a8e0d1b964f5c6ed40df8aea09442a98b87319a4d0c0ae8b5901be5752128d14f2486477412895b083ab11ac23187dd0fca06040ea83d90fea073c0e8935b11ea0e149b094e106da0ec4037834c82ab2d840e940bb880205543fa80bb035509361a097f88497091c19684150b06110412a87ab01a2092c12f8263053a09a40b6824d04c21a2c1fc429d8dfe1c244a44269929e0ffc37d92cc84c70cb44d0899f12ea20e4249424d885a097c22085b10499098637c872d0e5e1c9c1218261100a4d7c32d95df1ae109869f488eb1229097e12582550f56091c19684150b06098437d8975132626843fe864b04bd0986125825501a217cc3d58247082a160cab28949132a264c4c687090d2a1a5c00088a5123622fc4918943251a263c2d7856f258e5d741e083bf04be192c0b781710aae5394417842906a6131442096d30485097e4f4935f2e5109562208821048e0cb420a85b104aa097c5ac87b91d1249ac31c425f9b82550c6d64255888209546e097af1afa4f646c642558882091c19684150b0616c45ac87b9049a10b422492cf083633c2126c7f50cde0e4c3298f312f5e060401681ff0f1e1e540e781d10472051406981ed011e20a42bc424788ee0924123824b90421102124c47704925efc67c42498492092c68595431722343cbd78d0527b2341a125c47704921e9c770951d172252446834249849211dc01287a704962e44a488cf6849711dc012951d19fd09264018477048e009467d9543172211dc0128cfb049233d4bd78cfe849311dc012864f27ae33da123cd151a06034469f4245918e4d42090c91511c23e7c7e4855d0241090e1218c0d182220844148c1518261ec43a18245100a267c41c8c0b2a86637c60797af180d09161218c0d0cc63022121c24318225474607864b1815090e1218c15048a304c3938c11048e3034a8e8c0f26e63022123c243182a09146098c0907324d7a122c8291821090e4108c108483459c0e5417d88b24e04116814d02fa035495e423f8bfa5d1211cc1632a0503ae80d80eb202e1524929417988ea63940c5863302f108bec278e90844709b44528b0d0541088618688bb0dbd087e7398e5d1bae03446c1410f821e307a096c6cf0da204b2101cd1b295608bc541412d9f2e04b2100c26f065a56641ff842d3009047e330811e83ff073c0e89325055d07f6486855083df0bec1f641e589ca186c9f741e1885218a20ecc6010c0a01520e4c67f04e9071e1e683370f96110cbda41bf855226ea0d3c1af03624c94c4a41a582fa48620cfc6d90cb9066e3a39572831310ac1808177a0ca1cf406082f306b6162a0b3c44729e9059626f84dd0c4d057e292833481871ef436540a181420bb417480c282b3408c8bc80e11ff104ce083813282971e8c38141338a66459a098c15122f904be09281aa824336840128df6823f613c4d193b28217042c633411791863922088c33b0405043e0128c0e8217031c6088025184100e601c8c8e820b0a5c9b04101829a178a041c0831fc903fe1ef83dd00a903f6072830c81ef0f8c09389d481eb098c56e40ed8ec20c82075c5450a824052071c34102ed03760bf81b081b742241a89226819b0594bcb40cb8c9a193c0c140b5812611b2059c59508fd0116212804481531fd40c440a7a9ae2af204fc33705cd) (ReplayFast.packedGroup 6 0x1d8441595d7133e20e43a18d3b1bda637c7bb82490c965ebc7014193853a03e4514872b19e2370470c8417065e106a06ec43f02fe58bc06e410d850e20aa07cc28d053a09a4086874705fe1cac3b080f508ee106407c82a1032610cc19682632b3255a431e896711ba088c3b488ad1aba54ea0c9d3a9253a26349468193030a4d7c6f0419385fe1d1c39593a9253a26544ad8769131a4a3420c826d039237349d996a90a7a378207cc8a5132a4a7207ac445079a0cdc954842710a2275c23680f510560a1c5c589bb00aa18540d880f90d2206ec435947e821b0a7413482ff27523864086814783262142086c0c704d20a749d48e19082e11dc383899512b6288c17f87470e561da426488a50542039c0578993117e0fb40fc826d131e05b41968bd917aa11141c087612f82061433681ad02360d641da931d028e3adc9928129307a0e441d6810d06863bca0c9c1f707d90086136874705fe1cac94e8995290e064c45288ad12b61df43d781f905420b54511876904460082134c269053a33c43a18735085a105c1378273131a4a344ca88a50e560a1423b898f02da031cbe0818526be3302142c3cd084e4abc4284273a53a11dc3288921031d09a69d4818e80435a3c0108f1084c3107c50e41c983921d0c3a288751d210726063898d251a2084a8e81c904c209a41398285054a36b49d48e02854b4a34315872b0cc24a54acb84e90efe1df4216862f25f205b4be08c90850b4dfc3d9929519c109ce3958cf11c323b9413684eb083e0002134c27304d24e9c70c42738c1a4e9c6b642698f664a549d38e0284c33784748817f275236349bf93b519810726410898d251a256c0e48e9104c6262c660860d1b190726137951d0ce22084962872b04d2183413081c91b82396c99b8599085a1b3c08e426984de4b14395827304d20722139ccf114ae3704134c201255211da130c26f2a3a19c441087c9258a1cac30681c91b824cdc2168675072e0ea420141c9a51a262c6d6858f0efa4a520c2c2691bf209cc14e8ed3030a1cbc137923d19ae203447087431a761cd46d1842d054a26544ad8261277a071c3e5846f250619d414284770d9e134cb3d8e73131e45942cc802f0dd205b42aa81eb018e0c740e481dc854b0614139954484c33b2c34982691bf2061414e8ed3101a23843a195c51ce65df427481eb0f863afa0c2cc53053a3b4c13982691bf2098423b818511c21c9cb4a944b0549061623b82691bf20a747698273030a07ac396944b2aca0a9666b8993117e09e20c2c29d1da609a46fc81850866533466b418584d237e414e8ed316b2368c196827329da1ebc76587553092061466b8e991d7e192c1ea427384d237e420a841704e50a7641080c684e7098423b42698ca209a4769827330c2314a139c2691da6207c470872708ee107c20c929d000226549d3880f1ce6335cc4e8ebe84d3107c9c98da304d24ae4629426988ee1cbc20c8719274e335a131c27108661d449e1426198a6203447080c710423b4c3a1826304c20becbce856284c73a64327828f03d50986212828f31f65bbc0f58cd70a96368a12fc41705750956700832d1a990946a609129172908fe3cf823e8493092412a8dce8493086c1288dd304c207acaa18dc91b96097c6b18dc326be267c41c93830c8e19bc1558f3103021e5412486410f8a3732124c7950f1e07ac1288dd326be268449186632a86372428989eb0bde3f1c367824884c3098c325826084c7370c1288dd32706263431598bb04c33724a8e8dca84bf097c6e888271b95097e12a8dcf04a2374c1c0821b0232372a12ac8291b9509464108dca8493006c3f842058dea0814b6442458f4e263494682451c024a546ef424588aa39446ef42118e72544c4eb8f1d024a082c10882f3033f56240ee419b94462fca08cc7a7104e04640cd95432922087a0cdc19f02320a1c413819b1342267c41c98df0e0e10441228f310cde5f740c086412a6a1e3c0f58713271909166b48cb71b9217cc963975d2b4e2d2c36783b502be09220cdc119050e209c4149635048a196c216819b03ff1fd479897dd03021e3c3ca8597039e08e45198144833f04641438827130225fc41c928d0e0e4e0cb1a82450822192c32d842d033654d40c089788337450c65b41198e4e1d0c143867131ba04644c3898112fe25344ad8839251a637c9c196352c0e192c2168fb11b920e5c1d48dd91f6e37343e486750805046614398dd0ce21c9c3d38743033604644b589a12b421b3c368819f1b99046614398dd033635a4338811912d2259c41c928d31be1c1cb0385471b9210442168fb12b4e0e5ca6684032f220cc208cc28731ba066c6b48acf159619c439387a70e86209cad086cf0dae1b4436c8dcd033e267c41c98df0e0e4e0c6e484112b4e0464123833107720f045a5977b2f3e19742cd80cd1f85067eb03842d1f6204761cb811c833719c439387a70e86192ca489383132a26344ad928d2b42581c36786d1085a37346b2839726fe10dc08ec3a9040502ee60f8c1b2b723062041d16725ee020c0b1981c801b109c9d483cd001a07dc19b8e05088a11b417d83ed28ba317a054c3452eee102c204871b05120d1c19f85d2812f0cfc20440739b7e0e4a00acdfb002a38346f7864b0c9e38144598dd2802b00540818dee802b37ec00a951d1c09))))) (q (q (q (ReplayFast.packedGroup 6 0x1c89f809f009e45c40e191632c323ebc1cf814308da51f4258963f082210a411589910462107c07e8a251432290c4e187b10e9e0a64aea40fda27e03f4500829505fe448c5e887332d9903f689f82cf0866274c14c82ff2e0e2b7c4128ae4813f0134896804d013e58647d9804f238e001c02d805d036e070c87e91c3046a075c1f5888527ea0de427c80fd02860394410899115aa0dfc8e587e12389068602d80611e8d03f6026809f2c323ecc02791c7000651f48e2967323960a9cb5b409f809e01348e38f4d000e016c0db81c321fa44b407e81a106965fa48279167013e0f3428e92112daa1af48da91cd03da384c8e841a1809e01348e380fd28fa001c0e191c3225a06dc87e823507de46f423491ab034209d46da87cb242109d602691c5000e001402d805d239a176c82785a52629068602682c5000e06dc87e81c3238644b411a83ef237a016c02e81d7111222dc23391b501fa10a44428865009e471c02f95b1061a0684b3d803104ea2ecc8c34275852a59247d981a3209d06868e8876323963134b6a40fd800e013409c912d036e43f40d0809301fa0fac11a41a1809a001c02791c70bb247342d8912d027f016c03084cf03da3d1a07ed4b7000e013c02691c70bba17840a1813f0386470c89681b721fa03541628f4d0006016c02e805f235609d41788281006611cc8e2830f1f6608d4a79931107de0a544428889237a461c9fa88b70342596c07e8b01239e04363b0810c861f013402791c701aa001c09f8281006611cc8e285d9239a16c40e191c3225a06dc87e82c500120c6c27c8235090e0fbc8e781a9237909d602691ab000e013c8e385d9239a16c489681b721fa034c162800900b601843ab845d238a0c3c7d9831b09f2121c8e782751e8d0c6e02e805f00de0a34ad8430f809e01348e3800300ba4c4444293f506f259cc27c930723950c16002805b178640dcaf890f68607001402d914920d2489490d85a52e110b6e3e891288577443c90e9083165a467a11ac05b00ba1c5c98640e59172039453e84331565039645c8435085e2bb2052c0a5167d010e21f817f083e102c14487210afe0fec3cd87970f22207c32892b900864e9c11781d1039603942ef83af08fe0aec32c40e58cfa03948b3865508da5dfc0d5422f93fe035a01ac03519d50756c1e8090839304e40e741938f961b12074c6532f5e5e92005c30f1c323adc0c981c91cb6637c4c988bf001631bc214831101d2110c85c83b5079a11dc1ab81f70e76294a074c00b18de3adc0e48193061e3704074816d05b63b94a8e81851e6a0752074c30f1c320cbc0058c6f08523adc0e48e5b032620a408681af023608bc20a80e8845f31bc18898df132622fc32782c522a6477c192835901d33cd423b400b9d6e072472d98df132a256c482864f10522384086830f1c322f645ea826f082e3a447c3874509c618844b980e9060a0c0c0008f411f065304233868f001507260e497af1dc907260e48193299a31bc1878e19082e55144c692c5046a11dc3158eb70402612a0e4c193299a31bc1878e19082e551411a882911c21c9c13789951d6e092c0c2951d03923b941178ef2846b0c3c70c8193299a31bc20b9545131a09bc41488e10e4e109c00097af1dca163c748419390522384393810d061e3864678819318de10a411a8e5b2ef603040d8816d0212191423b906502ee0834025423590522384187819318de3adc27c98df132a256c18d8477064210a467887470e4e1a4c77984d92dde14243f394b50f2e1c6c11a96790d990c8675b882911c2637c4c6830f19e21c9c70c99051d210c6e75b98df132a20a4470830f032631bc2148cf10e8e38641388727082a5c44000842d1e864d04772430f905223840bf841f273a03e495c8c6e8603198472842fd882e174217cc65730e50bde0f488250dca1bcc34d974501263e5200fc51f2c9e007a173d17f230216848b442e5acf21f342f284d706c50b8e405930b26a6086a16fcc5d0cde5f74a8e8c311892314c9ec8c3a8593307c1648c1c85b70ff472d42d59c0638643308de085a3196c0f2c72d0b0a0792166d8df1a52060a165c1810ee606c42c981a51f450b26bd78c1927b2305a15dd325035614a40d742b38e6e53120fcc3bf03f2230214dcbb9145e10cc56b424f85364c4a0a8c4c50dc103a6394850681b749ec8c080e92112054488c80db098e12f426184cb24ee49cc936927d28fa03cc2399681239e271c87481d70272004470591a481b746041da80e92112054488c824f009e013493991cf03ae5eacbf48885002226fc1a580db27ea4694b3c924b2bda13e4159966f1fbd093e127918101d243cc84442b9866e5092157cbc728fa522a155c6cf1f750a76bcc8a9d2eb909ce3ec899f082a20249df92a68447050c3e6852715a617b203cc0f917da1d8411182731d0a192c9c1898d251a4b14063882118de4dfc03c824284e703e43e18c31053a03e46378bed0ec2193cc6f854b131a090c9628079a75203d403c8c248447312407cc0f9053a1d84139846304460434152c18d0fee05fc1fd81af0f2e1e6c1b740f981f20a74208841f1452064c213874308ee1cd4010818e84e71d8414e828d021a088c21f846d179a09a621f818d02fe1944321422381f20a7451481930e86088c39a8d6c8447064c14e80f91452) (q (ReplayFast.packedGroup 6 0x8e88b97e9210d0046002803d013e001c0e1802b0006002416281b700b6017402f81d72b620a34af68023005e36d488b91a3210e5fa41aa8011248e119c912402f809e443c92b9083233e08d40088b7d08ce4872011d325000d00160038005264a00ac01e8009058a017402f95b1084e001c001800522ce0d2c01785e10bba027c01580d50bde041c011803d038600240db804d0526466c87d83ef046901360158007020e027c0e18f6d06de033a017c09f0056035400185ef000e00140839167004600f4162805b00ba0184027919f10020a541498fd5034648ea011d2db03d21f245418100800b027c00381c30056000c06a804f000a3c2c84180230f4600bc96d81e90d864d6c5418033011611ec6a180ce805f0d2c01e802b058a016c02e8061209a2004149842720e9008e00381c3000a41f40db90371e1617bc01e809f0056002417682e9058a016c02e805f03ae56c411a888711120a341f7892b116e57b483a830d060e1d8418d80a10352189c28b908921020e0c7944005807a027c00381c30056002416281b700b6017402f804f000a443c92b97e92f5608d41a585a303ae56c45be9273110a0a349fa95ed233e06a45998fd4800b027c00381c30056000c00480d505da06dc02d805928fa4bf4026808b00460514047808d25ca12b4361847908f6033c00287a31a861aaa002c05b009a001402e8d5b03ae4c5418288850b4a219490d96492339008e04f80070056035400185ef00b2016c0db800928fa0134045803d058a001402e805f005e044c25a86c3004656c498a95f106060a342d283532bda4672045c00704b20584819802f022612d4361950300461f941f440598bde027c003802b0012034c2d8813900b204fc51c405980b6001c0db80090bde01842d8970b007a0164045404d9e4a01347be40cf85c211b2045c0db244d01662d885ef0776068201ec09f000e070c01582e10006002406982e9036e001402d805d00c2013c8fa8f5321fe36d48ff803d00b216c42ee85e108da022c82d970b009a48048f785152cf1022e0a5932480b336d48ff916728fa416c8f7804d8b4a5eaa01ed1ff04b2058451c84cd099e47bc0f681df110a221c432892b2d0a16c48b380cf20b500260038003009e45c46da809f00560b8489f80d3058a002402d806100be013412c8161147213b426684cf230a45a40f68f0d061a22d4479803d0206122a026c0070006013c8b88db522fe027c01582e1227e0b140e181b700b6018402f9149009a023c04681c925ca4bf435791850fa20884001800722920134046804f22e2027c04781c3036e0724972802b05d23d14256847925f64bf4170876103f63c32026c0070006013c8b88db522fe027c01582e1227e3d1406982ed05d20b1402d805f009a06f4267918500aa1f44114859f09665bfc8b485b10e4600f43b080590a420b9cafa403d80b6017c01e404da27e0b14045822904b60dfc026408ba27e28b4266804da30a3c348b487d1007b0c3445a88ff02a1000e01580d3013e0b84162800700b601740278381073e04dc0a182270466000c8b8913f22923b7451696d522fe4614786804c8007001c04f802b05c20e7c22d8233044e050c09b80d3058a000c76e8a2d2daa0e0402d805d00be075c44488b7007a47648ff82db240500f602d805f061a1d8472b8627046220aa001c003000e027c01582e1045a04f406a82ed05d20b140278f7f23ea0c6c28c812303b9000e003809f00560b841cf8381058a016c02e805f009e000c7ea921d23ea075cad88887051a0a54467919f226e0f0a001c007036e070c01580d30702027c1cf8137044e0b8401e823302860b14a3e8edd145a5b54045910300063f02045c38100b6017c045800322360b6c88b408b80b601747ee8fd91fc63ef43b1804d8fa2269a001c00300b60174026804f2622220c442887d11c64fd40ba843906f202c477487310a064dcc59a403d800e016c02f804f24ae485476e8a2d2252497c3e892648057001c01e81b703865864015809f04762644aca800300b601740eb888527ea022c7d2910d21f602c40728295068a351c87f408b80b601740eb888527ea220c43e8005000605cc1f580e51f9a466c1278b33246211a48f5403d8056586400381b7013e01740278143011658fc53d987d221e3f548cf803d23e9022e0038143026e027c1cf8381005658640e181b700b6017402f804f0456022c92b910d1f9a4854a3e84b1262244a49289265110a1f449fa925f0fc231ac92d408b813e08ac00383a7073e0e0401581c3036e013c045910f046a2df4214842721b64c9415d408b800e070c4c88143013e0e7c015961928fa03c42368411085203f4079808b1052209c33692a10a5a2c3c50a8b1b185e2c4c3a397068117022c0038143026e1844003839f08da26441c0805b00be07d441587cf0bb644a418140fd800e027c0e18991045604dc06b8edd00aa3cfc07e423187021f3c76740f1838626441158137036e0b7407890c5275e3b7407ec4cf03da0a6a015d619000e06dc04f805b009e45c487b8faf01fa095c0788b290952035c76e9185229200ac014917f1a8e0e0409b81431e6e1334b3f88cd22d245e49fa85012cdd03f6003809f009e45c40e191632c323ebc0db913f01fa12bcaca89912246039414a92bb1386280421a824281fb) (ReplayFast.packedGroup 6 0x552047c4f30165000e001830a811b1ce4105819e803f007c732808d01b6023405b808f013a4dd433084e9003e209c4708e51133e4dc406680dd0c7e10a4047801f2f3e576474b40dd803e311a066c09d003e311c0478661104e238472889a3121a4dd43a7801f04361cf43388827104219b404784e9003e086c7e484450446050c21494cd034a03044ed85f4816f02dc046801f013a332c3a7808f0cc21cbc41388e12e0e105c9d380cc813b208404e40b7811a007c41080db1d6a48f46f540ab883e037203ac0b7089a206c3f993a902fe4ae49d383fb083e102c3c8879b051208bc409807511ea3e6204ec01f1d69023e072808f0702007c046809d10423f2204ec09d0156203c2b9805a81cb007c35840cd803e37aa055c01f0306007ca8e8090813b007c0c1408f803e060c00f8d95009a023600f809080bb1604b894059888a595a02bc1392c71007e02e801f01b62084327864b0c8e015c4a58e011dc60164222882711c202346a68255082a47f466f94cd18b639ec39785d10e9e05b4b8397c1157d02362138851079a07dc236852505f606241f68c5a80b320840f3405790425ebc413804d1cb235ec470401f80ba209c47080db104219b407e801f00b224546bd87a731be263494695150896112402b8427011a19bcc6e81fe811b637c4c9891b132a241447081211b5619c40f2405791c203441258da12a3a015a02cc05d009a0162037c44503a2073c0d881af00de0114992404d888a01343378181039e02341eb9341079a25c2046c1810852176c074405980ba111400f80db104e03f433688e1104202343d380591c8e39ecc6f93d71326263475e8943251a4aa4a8a8d4d19be10540808467019901663d3844500b21574a4884151ce23894c028782811b3b8c72c858513ea0394561401f80ba209c47080db01fa034433688212f5e015c00f94eb0ffa104420a808d00b231b4b778d5e811b08446a640598f4e1574a488e71255234ba02bc8e1122a36acc478d8a803f263431589931286017406d88270cda03f4bd788e11042111402c82c5299a02ac04e80cd08ce040400f865b01e63b8c7478efd26a9007e02e882711c219b406d80fd2f5e111416294cd013a03342338469011e07b42b4808d05e60c8c4e58227264a06dc02b9145035a007caf5408d811a04dc0b581990639023e02e84450752209c470866d01b603f4bd782c5299a02740668467020211a434788110206023cba3831d045a05ec0ee4103888a0ea430a853509ae067454c976b232a04f4178822d03b9040622286710a4e117c5db80d303b103360689153245e019c441886f11c610e43d380f30e6e492c55f85b1028604d486540ab9286246c213885100120f3419b969d03ee0a7417d83ed18a101664108059084e0f3407a852503110166222899312362634bd788e1104202ac21481a501825e7cbbd85ad0236033499297972f3242e404689db00b203cc76840aba58a2084080809d1dc633bc6368e8f1abe1d4c10080aa820323843d38821251a4b14a8a844b17d6337c07a84170aba31fc1008cd481fb23844108e170f4e03f4bd7956e81fb208470b88e104920914c6f40f38f4e196ca4c8e7b2a663532072c16d2f8202aa06dc43f0fee19441fd92b9274e05fc20f87910f2e102c33682a508da10145e6983880bb017477780e51c12036c22080f31aaa109c07e8ce7086604048d3885106521e6c6d987b30a960a44a478e4f02da529476b410181ca382491e821318c503f60798d5501ca382406d80fd1b66103c79a8c6281fb03cc6aa842708820f840728e0910a207dc3dd969d03de318a079c0e51c12036c2208415065a2d643fe8db3132626341318ce7088603cc63185d102da03f4b538ee681fb1a4cc1e87af10923b142af8ed681e703947048b591b66105406d87fd131a098c673844101e30f643dd40e581e6393cc6f899301ca4ea46d9880f08ae618c76b8d550b0a03c44fa40e581e6039476b85bb0cee016a079c49d01ca3b5a078d4e90cb6264477340e5888203949d48db301b61ecc2bd8e8281b7192c3278ed71c9e1274704864f1c9e036c21680f11b660cbcc778c630c963b5c2328429081903c622280db8c963b5c3278e4f09de191c06d8e0901e2318c490898d251a017477780f331ba3b12079d35f1d0503c63258ed70c9e078472740e590363bba06dc18b07cd033e3cf86e52d925d7c387982081572afcba58e8e813b027420a841718010026338845900110136337804c8143111485c4027888a009c09b857c813f522cbb286e528fa1c3c824405b887e107c02d846d003620aa045c6e529165d942ff947d2bda2322030ce7727de388202fc82100bb206c220405b88ca063402792cb3052065416e82830c26072c5e6814480b31f3488a88930ace1e6c0ae404f904a20a4220404d83020742017d40913ce3a6a015c02f005500f63b089ba805f106423b402ba25611da011c25d037d00466a08419189d002619b80ab02861f349c0817d04b20f440e985ed0bce034c55d40078b6a4722002c4d106e5000e04f800700b6013c0db81c30056000c004800500220d2c3d1802322ce00f46da85dd0bc23e243ce814b005d00f601580070006013c02d81b70012027c0e1800500220d2c01187a31efe49c40998365005f0d840674023804636d488797e92105))) (q (ReplayFast.packedGroup 6 0x13468e40a38cc2345a022c095049210c43d98017008a523c10d4095802e092467a8d79012a01346bb4095882a35c42a6821a80ef105494e826f0e5e26545e595d4802f005c6bc821b002e209c6be87a7009a045ca488d70802f01dc124802508621ecc413809526a21c9c4cf821b10721fe40268016812b02a403bc24908620cbc3d9844101e61d0c9a88735134230b403b94d90f26393203bc4270492086c03b844107c21494a06843101e61d0c39a8c2d06ba191c2c08aa880ef09242188f7701e63b8203ac7a72b9501ce94686b726fe063a01ec41f009e10b420393a702fe4aeca7e840908161c543c8807301fa03dcb6e86a7244609940e5803d277101ce216840700ea05fc95d94fd0812102c38a879100e611b435c83cb0fd61a9a039c043015101363378028805b11a40514029aa3a00b41c98029009a01ccb5b878880e701341c980290ca600b43488181039e0734b0c80d7036206b4043922b00e603a42158004809b00b40c08f20805b1fd4bee86531e621e3c3ca802d009a1a42016c02d054501360268238805b00b402680a902260512031cd8701221a346bc406180c21c9c51480631dca38647798eb7065e1a4c3db83493149018e39380f92bae268c4cf883900ee62946f68eaf199a2d64138874d08ee018c10d40779c0631740c18ce10522637c0b680c705f23922031d5d7134622b41478e0e80c31c9c5148dc11b5a35d49a8899f107262946cb404584920cb45d8402384120772001c16300be1ae43f687db0fd21f3c030861109ae136c2688063264a459c1a5865107023c7415c844503ee07a408182fb0006196c0e281bb0cfa06c404782cb00460314b6087272d4e0b1404a8045044a01c405580770f5e1ec476140ab87da428a038cdcd0b8a1922022c04500e2454c8b090f5179245da038c157078a510c465901320323fbc471964c808b482c90991011792487a001d167088a040c9928f1d160e2dc400181b1056a0114056400382c618442688003264a0d2c26d84d7096e06dc0cb8f8f0a6a4a84a06887f2302489c93e8af10561018e0b1861109a2136c26b84b70f9e06bca9a81bb21da06dc5b8838102b22fec0318d7f2302489c93e825304a1018ea8981af02fe54d40da940d018202447ae807080c3017c35c87ed0fd2018c03081b90361018602f86b90fda058c30380990fd2018c236807d03e2050c2ea85d9015663740d8816d036e018427c8b7701d6214c6ed841718710186a06887f00c2024204cc4490169018e0a185d90c0e058c08c8063013204d4224809305dd04d62ea802308da06e40d38005041a02f42f4406382c6181c08c81430baa018c23681b90892069c3f3800480c701f4232809304d207440cb83751ee62ddc0314119838602d4b0c410b8e16253a070c1810cb1030e3a18bbd1745029e3dd8c72811b19841d94049811a45cc0ee4005889a10b42328449087e1114024807908c6029c09f80c3247a0a440b6813f065e0094aeb899f10721c9c002810b072a629416f4005904e0012061c727027e1ecc7f087432bae268c4ad87690992155405388ad05ae229436787a302321ae4610829f12ca53ecbfe8217043203846e687bd01861fc46da8ddb1f2204d208cd5d71342250c4d187270f663f843a188271eee04f460d8119184904f64ad8769099222b416b88a504da0a7c4b294fb01f2086407082b31e4e04f4898413f8e86090c39a8d671ad6209c08c80f8827b25841de84fb0a7e245a09ac5450a7e3c9c5c740798092111421f8449085a01e4053c18f0e861cd41218025014e209c5f440798092111421f842d05fe090caeb899f107201e460d87270ff2637c610864b04920b243b68c1e80f310b4024844505fe090c224844d004a0a44197816d00f2209c17f800581221c9c41383e10486575c4cf883913421ecc213948f0ff2637c62b8647185a0ab42c981db001e313caca87950fd20014c1e86cb18c1012622684270092209c222843f085a38349688db68093111421f844908ca10b47e8813508c61ae4143800b027a35bc6138aed15d237bc024938331be192c9f497af1c09012613687ad0e4e1d1c4ca8993115a256c4a1896529f61d9c3b482190dae0acc89e8f272262193c4b083bd0a7e012209ec00b0e4e1d1c286871d0e0e106c8e991330db21b5c4ca832f02ae256c5578ab30cb904d67e8807915122d9c17f80d1048504cec1c81ac82471e1c1948781158104863e0821713063bd4367839f0f1a0e8206dc76103c1010e3b080da803f010c00f40238ec2008a027c04f003d03d63b080f4823f1d840b2411b8ec219b2089c7611251041e2b5801e82071d847ca40fd8ec22f3207bc761171502b63b080ac81e7209400f40e99046007a06ec7610ebd02a6414801e80eb207c03a405b809e10fc9d6843f02fe0d149d483fb083e061c205805b0152037407286572352101406b824081cb107c20583fb27524aec2dd8619080a06c48b38bde81bb4ea420f843f02fe0d1402d80a9030e19c441380cd845e0742054c17f087e4aec03a801f019a10fc0bf840b04d602a403a801f19d6336c6728727023e32f2066cceb191a31f45f48743177e1c9c3d98ce880b701d415183af00b5029e07c8bec80eb618c1308074809710a40254039829200e204bc097014d02de21080f68167108c0bc409d84ce) (q (ReplayFast.packedGroup 6 0x75446d401d80be029467597fd11560072016c05f07c2109c3d180930ca200b45bb969d06320c5c034805f00da0f84328802d084e2ddcb4e82fb012e04ac21680f301521d0c0498091177a020c05b954300e202d205bcdf308623672038c7430e4e06040e581cf01aa196c0af95d5082e01c2036c05f07c21944016842716ee5a7417d83170632025c095842d01e602a43a180910a4a522c2fe80cf179e57ec2f481f7015a0fb40e58df30302550c05a402d87c201b42fe948b09a2109c29295fb0ca202a4049809701e602dc002861108da049c07e8bcf015a51f40e5888101c200b2036c6510152024c0618097084e02441f0852501e602dc002938700d9030e213820b0676469a05bc42707c203cc3a180910f460ab46ff80b50c0e182432580991eee04fa036c7430e4e2ef440380c3315a267c2aa806d10723ddcc6f86470012569c0ee40b598ae369c69d8dfc8153017c0498097084e0f840798c67015202d477580cf03ee0fb43288e0c816b017c21380f307c202440548c671b6e02d43288e0d065e63bc49083ed16ee264c0fb8319062e60f453a85e91d9102d607983e1084e02d2054c05f05f65a74796409380be025c21383e101e61b3c3728093016e049c1ba87e903ee02a46338e0d000a4e1c1f640a980be049c0b584270e8602a4216846d02720bec175800e8153109c39380a905f602d2049c6e50de61b3c04b842707c203cc3938093016b0014236409380be0bec04980a5015233ac6db94c91dd502a67f087b30f5e36c204bc3e1084e084c3f3820f06ea1bcc093805500fa0c52040c41f087e05fc04b40758852532a037cc370c9630d2017d1b317ed00ae1268214803f007c05496308053060c94f802e803f45ac00f87ed0219007e3f6801f02d259f430a84d729ee05a430a8f092752007c29a80c12dae183c8b5967d0bde01bc3428727076a00a4235846701020cc4015837700ea6292040c7072482264c93589430a1d01be0b495f72cfa5b5c00f861509ae5dac7848193275214d4060860f22d64f8438389951326256c4a1868508c600a4393846b08ce002c920955b1d99007e8b581692cfa0ed42f780090fda183cb6b861509ae1a1423584670052007c78485ad275202bc037816d014e43547818067110624f417a9383132a264c4c68905128618ac9468771016a19a4040866a816b143c0c284772aa61054701401f879a1e8c014801f01be1aaa00fc009003e032c0579427132a2634482928d0ee202ae10f853b2aa63ea2053c0cb0011029601e8b76814710f45b24095999e0b1c66c405b99ba512c6e6401fae46007a023c05b031d007e00293ac80331bb406086550fea060402681db0f1e1e54076828f0265005e27487270c96629400c899502da5714009c6970d2a3c8c9168f408013017c00980091ca5004e05488270e4e0024410801704920134725801f088a004c20a832d008e07acbe0821b02da042c00c40478012208400b8249003e004cb4a898d258a264c19684150702396c393804d1c962c5c58d85870f5616244ba87090d2e60ec000898f085205c40b78c33106a20bc47488850872019c022c2ff006d007e004801727d1004e0048d27084e0e041e6885103ee02a435983ed05f60bfc23684431969002600980090fee05fc9d4841f0ca24ae421f8187081603cc38a871b0e42007c05281b0802f05fc21f80e50ce2209c0bf93a9083e4e9c328843f030e0332009c009007a086c009865b0b760022009c0092a2e3f2c509899f082220e49c1864708ea010c72140098026005c02280a9104e002440196ef01e901160098827002600241248047012a1054196863d196601343d380451955025600980ab008e09240048c7308661d4417140598f4e0ed43e880a927421c9c7da40478026196c014804701463472023c0130cb600a40048249082a0cb40238429000202a439396952896264c6558cb30f4e212410d404784920cb4009865b0052002400b804719562f8c32f82fd03d605b422297c0808f105491e91fd1861002600988270026002432d8029002e09240238417082a016432f866103d64aa468b405998561a0468e404780b2005c009800901521c9c12480470cbe19840f592a902021fec7138e231a2e086c1da89930f4e1a4c1fa40478026002432d802904922c0c57f8e491c8a175c0238e1e80b3005c00980090cb602a43938743088600a412481c70a722d743838995131a256c946814103d64d7c32f8e1e80130164009804d1c3e005c12488271c9239444d1899f129a20e40549695012a347400481ea812b5a54a448d1d038e391202cc01700b2183404a40598026209c00b801300b2002404ac1eb2a86086a02cc0130492016423b8e55082a1ebc4f780a880b31e9c022d4990435004e22080170492011402c83d30866109c00993a1082e32b41888c2c80b309240228433002e01641ec801384920114219842d002e03cc3838995131a253494680132c1607aa009c143269a211c1c8879b195a183404a86070c12004c04c40958242393202cc3d9049210540538b5c808b1104124801700b209cc02281eb01e6545c4cf88391a3e0c24a06938280b301140f580172216016472140459c421104124874f002e1cd433182731a3e30b419b83d32b69005e00b8249012a2d6468f8017049202545ac80450157) (ReplayFast.packedGroup 6 0x264cc1e85f0803b00449d4801d1bfa00449d48019088203cc39380030696006c7ae87fb131a4a34aa98df307b211149a68847065257b401080cf1b99007602f844101e61c9c001801900361d0c15e801d005a2fa465e8d89004d00b600880190006006c22080f3065a1d0cb53802118c23a04223802789d201da010c011088203cc393800300320d2c9d4801b1eba1fec4c986930f5e2124048401d80be0064008844101e61c9c00182bd06964ea400d8f5d0ff62634962928d19b6315c22196a729523b540b693b30cb6073c0a18b7080370044220801b00be03c439d87c107b22bcc1078429088a009c9d0857d063e0f6c09b8341047e17a433e89da8037004422080f307b210a43e080190e86000c1078af30696006c2fe879f08761b3c9d0805f08520bec232807d0622158c20986470276003a00dc7c10f3e1fd421487e9123a456400d82a90b5a06ac32a80e080370f64050400380be004422087c107b203cc222801b0f46109c27a8851255251fc83c89d72742007405682f726422bec35288810e22000ca8286590c6e18c40e8401dadde004200dc011088a006c00c84410f820f649d48d0f1a921e7c0c084911a821ec400e8af32172009c2be98f505f6085c1ed8c7d267a196c01f401d803211043cf8011003635240c084911a821ec407993a91eba27bc3318d2a8037024400880192752550c00d8d0f255237ca00dc011088203cc00c8727314a2654452864b1dda550c222801b003a34ac008844508824aa41f88793189d007602f8011088203cc39393a9051a09bc20b82851ee5006e008844107b21eec695842710a24aa49d081f703de313a00cc05f002211041ec93a91c1a00646ac8427012e214463381f707da0bec9d0401980be006476d801108824ea470683d901e61054b4a89951326229448d80910c96161400d8ceb003a3bac06785fd03ee17bc0d985a90a62319a00ec05f002211049d48e0d01e61c9c00d8ceb04e2006476d9695132a613c743401b80be006476d80112752383422080f32d2a264c45f898d0e4e5a9c13c8eeb18ce1a4c137801a8033017c0488011275238340108d59065a11040798019003a3cb46758c670f3e1c9c322969507da05b44c981f70922033c764983d1dd5008602f8011088203cc00c801d1e5a319c9d481471c19007602f801918ce110400893a91c1a0f6400e8d59084e21440fb81ef2d39007602f8011088203ccb538eeb0e821a4c9d48e0d0032319c20b826f0e4e0cb4b4a898f132605b4048983d1d92538400e401980be004422083d9003233ac22198f48033017c214801127523834b778d59082a000422080f30e4e09c43a3801900d5007603480088037163c7434011888200b40798727002210a400e8035003617fc5de8091007a267c41c98df314a002406d80211a9100f602f874326a2201405b86630585006e01a801108521cec3cf87bf00360c7c05e82bf0e3e09ec13f8115029a07cc580401b806a0074008842901e600f400d805316220adc0108f711a923bb4695403d8022083c2f487bf006a03cc00e84290e4e2bcc2fe805500fe196c33b802101223524a7a8d2a806b4ae40084021974a1c9c04880211ad619ec6fe8dcd314a53a44c9402196b21054b4a8db11b4e00041b8401d802203cc00e80db00be0074008873b01e600849d380b325de0adc06e402180be00246ac8db71c1a089402f84150e4e2cec3ff8ceb132a01d448280af0ee23a1a00ec05f1ab20044079872700c6007402f8edb001236dc04882b71dd61a4c3db80fb2572383200ec05f1ab20644a668e0d014a00d2008c05f01e61c9c00e80211ab2319c20c8011007a4e9c675874704da01b403194db132a229445681b32ffa07dc0678eea80db017c20f8001093a01ae004809100d309f4743401180be00846ac8c6701e638340089599279620f2031c05f1359004602f80211c1a00746ac832b18ce00442168b770c3e0e5c1d480691db63a1c0318eeb0f6e097a031c6e50405008602f801d002203cc39387b30e8600847ae806316b21c1c48c95d5131a10b45bb865b251a01a405a92951bb501a61cb879f111e38540c0810506da1c4c0e881c9040a1ab4b6480d3029d018e5ff8d3b1a1d008600e80f3007a4e9caeb89a3133e22b441c802117fe31f4bfe80811aa5008694e80712705007602f801101e61f3c6db824300d633fc00e803d274e0084646401d80be33fc0798db70e862e946b5873505fa10b40b68d87003a01dc27084e91c2a369a00ec05f01e636dc3cf865b102a0e5cb75888f1c2a018c1b687132979004602f80f3002236dc121806b1b3a33fc3d8806913de62b43318b80802303cc00e87b300da35040088b59315a00f46f9406d81e600740368bff16b2308401e8f7700e3191c10e87de80db03cc3a187b31a7601a4687803d274e575c63e89a304da0bfc45682d32ffa085c04f8d5280d31d0c3938419315a575401e83f6803b017c633805f1d921ee46ac8419065603cc3938e870e8a01a438787130e72022c0048eeb1eb6138c349849f003a3b6c9d38e0d04de5854484884b02da0b62034c05f01e63a1c3a28ec90f72356420c832b0e4e0abc7758693003a4e9c706825f04de3b6c034959907fe05b403689930e1a27cc2708647155219042c085c880db22fc9a3828b133a0e24367849480d3)))) (q (q (ReplayFast.packedGroup 6 0xdda00fc00b0e0e001420b802508224e0c02180330c9634a400480070486007c1f78377255230fc2fc8c348067002c3838005082e00949c186470822000c021804d059a002400383310422090a00fc0030016242c02c8862800b4e0c001800500120134065400580161c1c9c180070c8e1044ad38033003e012c00287a70e86000c021804d0e4e084401186cf0eca25ac4b38943251a3c4c3e983b50bde381c02481c1070e0234055404b8822002cb1a89a312b60aac011401fa706001c38380030086013400f40338aaa002c9c186470e0e1044ad380070006010c026872700660bec3b1804b00f2381c05d83b505fe3844023865b0902008cbe6809c809710440018043009a002c0178331060219844d18e1112b60ed49d0969d00ca011c1dc819a806715549c186470e0e1044ad380070006010c0268033076a007c9c186470e0e1044024c525009100ce00593830c8e1c1c20895a7000e1e9c3a180030086013439395a90d9e007c011c7a302be51c419a80ff02f602fc097401f8662192c1bb400b8006002c05883eb003e0614011803308ee092c5ac8d96806700cc011801f030a000c02680b10e4e1fe4be1898d067236b2019c023003e000c02680b10e861c9c00780c7018201bc62494f518b9008e00f81850f62000c02680b10e861c9c011842710a20f340fb93a105f6031c402899f107200cc1f693832ff63122019c00f0ff1008e0c287b108ee105406395d4803f000c0588743003e104421384290e0e11dc9df8032803f000c02680b10e861c9c00f8477057a0cb4ab2841516b226544c9898d117e4b14019809901c6256c482804d0096050c0808023299a0ed48a990cb00120d642e3813080672d6420a804d006608046248c5d0a9a30ea019c0c10485007e001804d01621d0c95480c1003e032407181a4803f1d0c0588003009a4aa4060867107d6038c00f8009019602e4019846b08c60e5c79a92a90696031403091e922c23de403388851122015c0f1820712da466202bc7c9029a174c1af96ba80674aa4026852500ae1eec04d80610066053454185d30f92270438d848f00fa5632060cd3b082e02666cb8dad0a9a363200fc0030162030400f8057824e015a00fc0b10006030429292a90ce201341f5801f09020bcc2b48111013200cc0a680610956570a00fc0e30006013434786010132007c07c80c9989231742c68c3a8183038c954867108d60f7c1ee82f30902156c30080ff235202fc0b689ed01f22fb41488242817331749ba8c3a8163000c0218727009a380c6f080db29ea37b2021c04301c1025e9d382c5025a110c36093891e25023e2f78040810f637c4c6862b1326246c4ca89050c9e0b44961405f8076002416689950097256c482803b00124ea40c78429088a046c02581b1035e5864611404b8852032c393828d02da012c20a898f22a609dc03385c71106221442c93f5019202c48098fc501de6282025cc7727de31ea01dc4290cae0304bbd81b102125e5c043801f31421a1c4aa4023814e001e06084290c8e001c01d81b4800f03042148647036a013c003800f025203b400fc73d003d001ea66873d018210a400786472ef606c49928109000e11944ed8687003f0b04ac48022800f1cf406086472076235c003400f8c8e10ac02f800f20ca007c0258125041a05da007c00f014d017e0078647012e503421580c10e7a0d6c00f8127024a012c2c5820d01c2041a00fc0c12321003e026842b0c8e017cc6e8181001e0494093842b15f6184400f81b109a2026c05c808f0065017e323842b2a6900a602f80288157017c05540a380be028a04ac05f0129018602f806081cb017c5b340e380be0432070c05f0d71002e02f800a81bf017cbc3401580be005206ec05f01e9003602f800c81b7017c16a40d780be143206ac05f1925033e02f853a819b017c4f4400f80be003a063c05f24d5031602f8a288187017c63c40bd80be4f8205bc05f13b102d602f95468167017c5ce40af80be2e62056c05f1b3102a602f8b68814b017c6dd40a180be2aca04fc05f155d024e02f8e748123017c5c1408b80be3a2a041c05f1985020602f8de280ff017c6d2407b80be381203bc05f1aa101d602f8ce280e3017c760406d80be3b7a035c05f1b5d01a602f8e7e80c7017c699405d80be300a02ac05f17dd014e02f8c3c807f017c62f403d80be315201ac05f18d100b602f8d3e804f017c625402180be37ba00ec05f1cd1006e02f8e9a8033017c758401180be333a001c0112752110407983d90f821c9c00c80030696006c7ae87fb131a4a3400e87f50f3e008461080270886038cb5386bb052e37349d9865b03020ea403d402781e61c9c3fd899512b622943a193a9031e288c17f81b30d9e1da40fb981b0b89008600e8011088203cc393800300320d2c9d4801b1eba1fec4c692c5251a1d0c15e802117d21cd4a54842d02da5e9c669935f19790086220879f003a1fd400880f30e4e000c00c834b2752006c7ae87fb131a4a343e083d90886038cb5386bb052e00840138c6080430044221844107b21f04071801d0f3e1fd435d82972d4e000c19680f30e4e00641a593a900363d743fd898d258a4a34a54816d2f4e02440108ec3004f1a4c3d793b31292196c02e4021802211040798727000600641a593a900363d743fd898d251a) (q (ReplayFast.packedGroup 6 0x625c163801e803b000c0218005009a004c003898d0c561114393801d00a6009c27482c72ea6007ec02803c803b000c0218005001e02f400980a300160134003899312862634222872704de007400c846f250608cc30697170d9e134cba3803100822ecc00f801b00521eac00496af2bd1007e7ba809301221d1400b401d8d261ea4c4980630a56007200cc01902ce022a007c00b0006013402180050026001c4c98943132a256c2228727084e0f34428804b2ab64e840fb802103de00d2003c7270e0e4e0c00380bd001a629406f4007801e001c004864d00f6559403b4013800a000c0268021003e004c0108449000a000c021800b0e4e033c3a284e90046629406894f5058e26544c6865b00fe25344ad862b07520e5c7db9753014a05b43ad811d0f9207440e4811f0cea034c5ba833280470014021800b0026008406784e90e8a028c39380ad01520cbc0118009299a035c013870704de0bf44ca896102de05c434a8697000220c42138467110e00b403383b91e55008e00280a30892000c026800b0c9a3774166801b02b62654338801912b6014408e4021800a000c021804d001601ec00ac02101021c9c1638014802700140018043009a002c39380cf0026005403d82c70041004e002800b0006010c06a80cf009a1c9c00980d1010a10bc0c1802d091a037c0079383132a256c3f3828f0d9e16640044013800a002c001804301aa033c0268727013e028403580ad314a192c4ca898d2d2618ac0099792803f03340c140058086002c3d38005131a4a34b03801f252a008c0128c8708665c72012c005131a4a3400580490d9e58d432d9607085a00ac08e80248057008c002898d251a007caa9800b0f4e4a5402188bd1bad00960118005131a4a3400587a7003e4a5402486d1008622c46e64023800a2634946801f2aa6002c3d3929500921b443679607085a18ac00180430e4e008c162846f025a009473797c11cc605b469694e7131d00969548e6e804700144c6928d003e554c00587a7252a008c9248025255232e2012c00b000a263494680232492000c026805f001600144c6928d0046492400f87a7252a2f940018005131a4b14005928d003e1e9c94a80232492114c012820118e900960058005131a4a34924801f2aa6581c96289930f4e010c0618cc51442289419694a90c962124009c16d01c6004a011c005131a4a3400f955300161e9c94a80490d9e581c216862b0006010c0118025001600144c989430006263494696350cb61d0c393899512b6010c024812d003e1e9c94a8c1905fe1da42aa84810bde143c48d88a5005e341c6ea81b30c96161424b40259bae5f0401d8dd502da26f4ba9402380860d2cbf980dc803f01243678023003e00943f380dc804b008c00f83cd0006109c9d082fb10a207dc00580490da200144c98943132a256c0268727038e025c3dd83ed18b1007e011801f0016012436886cf000a26349628993117e000c021804d00560b142378025025a352c100827918b100ae011801f001600144c6928d2c6a4b14001804d0e4e00aca258c7b00be2f9c1008aa48057008c393800b00921b440018043003e013402d87cb03060e0436c86d70d9e00144c6928d2c6a196cb03842d1326250c4ca895b0f4e1d0c5678acb1a1a0f0432e823d1be25f042f581430a4e5e5c76389db1f7e411404480d922ae00e42148467212600ac79c40258046002c02486d10d9e00144c6928d000601342378ebb26be39e2011c0470006013400580490086007c3678005131a4a34b1a865b2c0e10b42138025086201cc1d480330046029a012c003009a060c213800b0092010c36886cf000a263494696350cb6581c2168d691b522a545488c8b075204740118a630012032c0124047803e002c02486d10d9e00144c6928d2c6a196cb03842d1326250c0018043009a060c12380571f4e0ee4039975d008d015e0c1842d1ad236a4645824b008f047465b401f801601243678005131a4a34b1a865b2c0e10b44c98943132a256c0018043009a1c9c208955b003e015c0c18247082a46dc6b4937f0772011cbae811d1be101260058005131a4a34b1a865b1326250c4ca895b0f4e1d0c00187272b42191c024405780061c9c00289931286002c4ca895b082201344c6928d2c0e10b4aad801f00860cc402b80972c6a196c3d386cf1bb2198c6f88143030600ec17296ab2bf9015e20a92491a9614e463d401f803e012436787e7003e000c0268183001600144ca895b131a4a34b03842d1326250c39384112ab6246c02b804b25520cdc14e8eba80af002c00f80490d9e1044002898d251a000c021804d021e105c6b4803326fe011a024c00b000a263494696350cb6264c4a1899512b61e9c3a180030e4e573c04795a08067002c002898d251a581c21696350cb60ea44ca895b1326250c393955b0006010c6e6804d15962b3c0c18023001204746f8837b004b038c00586d90dae00144c98943123626544ad87a70e861c9cbcc85f30b065d740a9812303fa25d200fc003009a10440058005131a4a34b1a865b1326250c4ca895b0f4e1d0c39386470196568400486cf2b4e008a002c003008601340058707270600140128417003e1b440198049001e3164121804b838e0372024c04d0662001c16680088067191c208864b1a52002400382430422) (ReplayFast.packedGroup 3 0x2f400880b300f602bc03b803f065a080403887ab030602d4c1e92c7078225d403686cf0dae1b64380800108de197402280748023010c002800b002a001405180030086003c05e800b009a004c003898d258a264c4a1899512b61c9c00e801701520044013802d01ca1d1c1388a23065a1914100876903f2576c00d87ab12920acc01b8000802f192c00e800f000a000c02180bd001601340098007131a4b143158993123626544ad88a5088a1c9c05b801f0046005c041806301260a8411b832d0f561624a7280e70625005e0518727058e0254048859d002e195c0044023af8208040b6979300c5007e02a805300ba))) (q (ReplayFast.packedGroup 2 0x845a18001001a000c162800f002600ec00480050852105401680e3010d00360058003009a010c0028013000e26544ad899312861114393800f0852556c4c6807b001a01b403b8539082a01d4000864502da5e7c004990500d1003e0058003009a010c0028013000e26349628993128626544ad8727001e) (q (ReplayFast.packedGroup 1 0x10c0028013000e26544ad899312861114393800f0852556c02f853900310006006800f0852000c0268043000a004c003898d0e4e0b1401d800909ca) (ReplayFast.packedGroup 0 0x9e000441380028003004c00796ef000200340058003009a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41184 : (runProg 6 (evenMask 217) (s41184,get4 s41184 0) p41184).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4207 := (m.poolC true [22, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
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
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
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
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h48 h58 h62 h64 h78 h79 h96 h103 h106 h114 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s41184 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u62 (R (R Z3183 u58 58) u61 61) 62),Z6968,(R u1 Z4 1)⟩,⟨(R Z890 u50 50),Z4187,Z7682,(R Z890 u50 50)⟩,⟨(R Z1473 u61 61),Z5084,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2273,Z5562,Z2273,Z2273⟩⟩,⟨⟨(R u68 Z165 68),Z3445,Z7149,(R u68 Z165 68)⟩,⟨(R u117 Z1062 117),Z4322,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1712,Z5205,Z1712,Z1712⟩,⟨(R u128 Z2483 128),(R (R Z5733 u48 48) u103 103),(R u128 Z2483 128),(R u128 Z2483 128)⟩⟩,⟨⟨(R u1 Z392 1),Z3649,Z7349,(R u1 Z392 1)⟩,⟨Z1192,Z4482,Z1192,Z1192⟩,⟨Z1937,Z5324,Z1937,Z1937⟩,⟨(R u53 Z2726 53),(R Z6109 u80 80),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z3859,(R Z7483 u80 80),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1341,Z4618,Z1341,Z1341⟩,⟨Z2083,(R (R Z5454 u103 103) u106 106),Z2083,Z2083⟩,⟨(R u57 Z2922 57),Z6653,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u128 (R u96 Z3300 96) 128),Z7023,(R u65 Z25 65)⟩,⟨Z941,Z4217,Z7720,Z941⟩,⟨(R u78 Z1532 78),(R Z5108 u48 48),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2304,(R (R Z5656 u48 48) u103 103),Z2304,Z2304⟩⟩,⟨⟨(R u65 Z202 65),Z3505,Z7204,(R u65 Z202 65)⟩,⟨Z1100,Z4352,Z1100,Z1100⟩,⟨Z1787,Z5231,Z1787,Z1787⟩,⟨(R u114 Z2602 114),(R Z5764 u106 106),(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R Z462 u14 14),Z3718,(R Z7405 u80 80),(R Z462 u14 14)⟩,⟨(R u96 Z1223 96),(R (R Z4516 u103 103) u106 106),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z1964,Z5358,Z1964,Z1964⟩,⟨(R u117 Z2751 117),Z6273,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z688 78),Z3883,Z7555,(R u78 Z688 78)⟩,⟨Z1377,(R Z4653 u48 48),Z1377,Z1377⟩,⟨Z2147,Z5477,Z2147,Z2147⟩,⟨(R u121 Z2976 121),Z6758,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3351,(R Z7077 u80 80),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z973 4),Z4250,Z7756,(R u4 Z973 4)⟩,⟨(R u96 Z1583 96),(R Z5149 u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2345,Z5679,Z2345,Z2345⟩⟩,⟨⟨(R u78 Z274 78),Z3568,Z7242,(R u78 Z274 78)⟩,⟨Z1127,(R Z4381 u106 106),Z1127,Z1127⟩,⟨(R u4 Z1831 4),(R Z5265 u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2658,Z5795,Z2658,Z2658⟩⟩,⟨⟨Z535,Z3756,(R Z7432 u80 80),Z535⟩,⟨(R u121 Z1276 121),(R Z4544 u103 103),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1982,(R Z5383 u48 48),Z1982,Z1982⟩,⟨(R u53 Z2807 53),(R Z6333 u80 80),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u79 Z747 79),Z4122,Z7601,(R u79 Z747 79)⟩,⟨Z1410,Z4696,Z1410,Z1410⟩,⟨Z2207,Z5507,Z2207,Z2207⟩,⟨(R u121 Z3029 121),Z6836,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3390,Z7120,(R u4 Z147 4)⟩,⟨(R u68 Z1012 68),(R Z4285 u48 48),Z7791,(R u68 Z1012 68)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z5173 u48 48),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2415,(R (R (R Z5710 u48 48) u103 103) u106 106),Z2415,Z2415⟩⟩,⟨⟨(R u4 Z341 4),Z3596,Z7279,(R u4 Z341 4)⟩,⟨Z1161,Z4408,Z1161,Z1161⟩,⟨Z1871,Z5289,Z1871,Z1871⟩,⟨(R Z2692 u50 50),Z5832,(R Z2692 u50 50),(R Z2692 u50 50)⟩⟩,⟨⟨(R u68 Z580 68),Z3805,(R Z7457 u80 80),(R u68 Z580 68)⟩,⟨Z1317,(R Z4578 u106 106),Z1317,Z1317⟩,⟨Z2046,Z5416,Z2046,Z2046⟩,⟨Z2859,Z6537,Z2859,Z2859⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z4154,Z7649,(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u96 Z1433 96),Z5059,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2235,(R Z5539 u103 103),Z2235,Z2235⟩,⟨Z3088,Z6879,Z3088,Z3088⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3234 u61 61) u64 64),Z6980,(R u1 Z11 1)⟩,⟨(R u114 Z897 114),Z4195,Z7692,(R u114 Z897 114)⟩,⟨Z1496,(R Z5091 u103 103),Z1496,Z1496⟩,⟨Z2278,(R Z5568 u48 48),Z2278,Z2278⟩⟩,⟨⟨(R u68 Z169 68),Z3472,Z7167,(R u68 Z169 68)⟩,⟨(R u117 Z1069 117),(R Z4330 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1735 u50 50),(R Z5212 u106 106),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2491,(R Z5744 u103 103),Z2491,Z2491⟩⟩,⟨⟨(R u65 Z418 65),Z3682,Z7358,(R u65 Z418 65)⟩,⟨Z1205,(R Z4488 u48 48),Z1205,Z1205⟩,⟨Z1947,(R Z5330 u106 106),Z1947,Z1947⟩,⟨(R u53 Z2732 53),Z6148,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z634 78),Z3866,Z7499,(R u78 Z634 78)⟩,⟨Z1346,(R Z4624 u48 48),Z1346,Z1346⟩,⟨(R u57 Z2097 57),(R Z5459 u103 103),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),Z6680,(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u128 (R u96 Z3310 96) 128),Z7041,(R u65 Z29 65)⟩,⟨Z950,Z4222,Z7728,Z950⟩,⟨(R u96 (R u78 Z1540 78) 96),(R Z5128 u106 106),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R Z2318 u61 61),(R Z5662 u103 103),(R Z2318 u61 61),(R Z2318 u61 61)⟩⟩,⟨⟨(R u65 Z212 65),Z3536,Z7217,(R u65 Z212 65)⟩,⟨Z1114,Z4358,Z1114,Z1114⟩,⟨Z1799,Z5249,Z1799,Z1799⟩,⟨(R u114 (R Z2609 u113 113) 114),(R (R Z5770 u48 48) u106 106),(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩⟩,⟨⟨(R Z490 u106 106),Z3726,(R Z7416 u80 80),(R Z490 u106 106)⟩,⟨Z1235,(R Z4522 u103 103),Z1235,Z1235⟩,⟨Z1968,(R (R Z5363 u103 103) u106 106),Z1968,Z1968⟩,⟨(R u53 Z2756 53),(R Z6304 u80 80),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z698 78),Z3902,Z7574,(R u78 Z698 78)⟩,⟨Z1388,(R Z4658 u48 48),Z1388,Z1388⟩,⟨(R Z2157 u58 58),Z5483,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u57 Z3001 57),(R Z6784 u80 80),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3357,Z7087,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z982 4),Z4256,Z7761,(R u4 Z982 4)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R Z5154 u106 106),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨Z2353,Z5684,Z2353,Z2353⟩⟩,⟨⟨(R Z302 u15 15),Z3579,Z7248,(R Z302 u15 15)⟩,⟨Z1134,Z4388,Z1134,Z1134⟩,⟨(R u4 Z1837 4),(R (R Z5270 u48 48) u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2662 u113 113),(R Z5801 u48 48),(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R u4 Z548 4),Z3786,(R Z7441 u80 80),(R u4 Z548 4)⟩,⟨Z1282,(R Z4556 u106 106),Z1282,Z1282⟩,⟨Z1995,(R Z5390 u48 48),Z1995,Z1995⟩,⟨(R u53 Z2817 53),Z6361,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u79 Z751 79),Z4126,Z7619,(R u79 Z751 79)⟩,⟨(R Z1419 u32 32),Z4706,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2215,Z5524,Z2215,Z2215⟩,⟨(R u121 Z3039 121),Z6850,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3417,Z7125,(R u4 Z153 4)⟩,⟨Z1018,Z4294,Z7801,Z1018⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5186,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R (R Z2425 u15 15) u48 48),(R (R Z5716 u103 103) u106 106),(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩⟩,⟨⟨(R u4 Z351 4),Z3611,Z7287,(R u4 Z351 4)⟩,⟨Z1167,Z4417,Z1167,Z1167⟩,⟨(R u53 Z1885 53),(R Z5295 u48 48),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u114 Z2696 114),(R Z5844 u48 48),(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨(R u68 Z592 68),Z3827,(R Z7465 u80 80),(R u68 Z592 68)⟩,⟨Z1325,(R Z4587 u106 106),Z1325,Z1325⟩,⟨Z2067,Z5423,Z2067,Z2067⟩,⟨(R Z2883 u64 64),Z6553,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4164 u48 48),Z7656,(R u65 Z840 65)⟩,⟨Z1444,(R Z5066 u48 48),Z1444,Z1444⟩,⟨Z2239,(R Z5546 u106 106),Z2239,Z2239⟩,⟨(R u128 Z3095 128),Z6911,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z3246 128),Z6992,(R u1 Z15 1)⟩,⟨(R u114 Z905 114),Z4200,Z7700,(R u114 Z905 114)⟩,⟨Z1500,(R Z5095 u48 48),Z1500,Z1500⟩,⟨(R Z2290 u106 106),Z5578,(R Z2290 u106 106),(R Z2290 u106 106)⟩⟩,⟨⟨(R u68 Z173 68),Z3489,(R Z7190 u80 80),(R u68 Z173 68)⟩,⟨Z1079,Z4337,Z1079,Z1079⟩,⟨(R u114 Z1744 114),Z5219,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R Z2502 u80 80),(R Z5751 u103 103),(R Z2502 u80 80),(R Z2502 u80 80)⟩⟩,⟨⟨(R u65 Z427 65),Z3688,Z7384,(R u65 Z427 65)⟩,⟨(R u96 Z1210 96),Z4502,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z1952,Z5336,Z1952,Z1952⟩,⟨(R u117 Z2739 117),(R Z6176 u80 80),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u79 Z639 79),Z3875,Z7516,(R u79 Z639 79)⟩,⟨Z1363,Z4635,Z1363,Z1363⟩,⟨(R u121 Z2123 121),(R Z5465 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2934 121),Z6719,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3321,Z7050,(R u65 Z33 65)⟩,⟨Z958,(R Z4228 u48 48),Z7738,Z958⟩,⟨Z1566,Z5135,Z1566,Z1566⟩,⟨Z2322,(R Z5667 u106 106),Z2322,Z2322⟩⟩,⟨⟨(R Z249 u14 14),Z3545,Z7227,(R Z249 u14 14)⟩,⟨Z1118,Z4366,Z1118,Z1118⟩,⟨Z1815,Z5254,Z1815,Z1815⟩,⟨Z2623,(R Z5782 u106 106),Z2623,Z2623⟩⟩,⟨⟨(R Z515 u15 15),Z3732,(R Z7423 u80 80),(R Z515 u15 15)⟩,⟨(R u57 Z1250 57),(R Z4533 u103 103),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z1972,(R Z5370 u103 103),Z1972,Z1972⟩,⟨(R u53 Z2763 53),(R Z6313 u80 80),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z3930 u103 103),Z7582,(R (R u78 Z702 78) u80 80)⟩,⟨Z1392,(R Z4663 u48 48),Z1392,Z1392⟩,⟨Z2189,(R Z5489 u48 48),Z2189,Z2189⟩,⟨(R u57 Z3011 57),Z6811,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3375,Z7105,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z989 4),(R Z4270 u103 103),Z7773,(R u4 Z989 4)⟩,⟨(R u79 Z1591 79),Z5161,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2376,(R Z5690 u48 48),Z2376,Z2376⟩⟩,⟨⟨(R Z307 u15 15),Z3585,Z7262,(R Z307 u15 15)⟩,⟨Z1146,Z4392,Z1146,Z1146⟩,⟨(R u68 Z1853 68),Z5277,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2671,Z5813,Z2671,Z2671⟩⟩,⟨⟨(R u4 Z557 4),Z3792,(R Z7448 u80 80),(R u4 Z557 4)⟩,⟨Z1300,(R (R Z4562 u48 48) u106 106),Z1300,Z1300⟩,⟨Z2001,Z5396,Z2001,Z2001⟩,⟨(R u53 Z2821 53),Z6473,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),Z4134,Z7630,(R (R u79 Z755 79) u80 80)⟩,⟨Z1423,Z4719,Z1423,Z1423⟩,⟨Z2220,Z5529,Z2220,Z2220⟩,⟨Z3072,Z6860,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3424,Z7132,(R u4 Z157 4)⟩,⟨(R u53 Z1038 53),Z4302,Z7824,(R u53 Z1038 53)⟩,⟨(R u1 Z1663 1),Z5194,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u79 Z2434 79),(R Z5721 u103 103),(R u79 Z2434 79),(R u79 Z2434 79)⟩⟩,⟨⟨(R u68 Z366 68),Z3633,(R Z7298 u80 80),(R u68 Z366 68)⟩,⟨Z1177,(R Z4469 u103 103),Z1177,Z1177⟩,⟨(R u117 Z1907 117),Z5311,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u114 Z2704 114),(R Z5851 u48 48),(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨Z619,Z3833,(R Z7471 u80 80),Z619⟩,⟨Z1331,(R Z4594 u48 48),Z1331,Z1331⟩,⟨Z2072,(R Z5443 u103 103),Z2072,Z2072⟩,⟨(R u128 Z2900 128),Z6576,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u65 Z851 65),Z4172,Z7667,(R u65 Z851 65)⟩,⟨Z1455,Z5073,Z1455,Z1455⟩,⟨Z2244,Z5551,Z2244,Z2244⟩,⟨Z3102,(R Z6934 u80 80),Z3102,Z3102⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3296 128),Z7005,(R u65 Z21 65)⟩,⟨Z922,(R Z4211 u103 103),Z7708,Z922⟩,⟨(R u62 Z1518 62),(R Z5104 u103 103),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2295,Z5585,Z2295,Z2295⟩⟩,⟨⟨(R u1 Z180 1),Z3498,(R Z7197 u80 80),(R u1 Z180 1)⟩,⟨Z1092,(R Z4342 u48 48),Z1092,Z1092⟩,⟨Z1770,(R Z5225 u106 106),Z1770,Z1770⟩,⟨(R u114 Z2598 114),(R Z5758 u106 106),(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨Z436,Z3707,Z7392,Z436⟩,⟨(R u96 Z1216 96),Z4510,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z1959,(R Z5353 u106 106),Z1959,Z1959⟩,⟨(R u117 Z2744 117),Z6220,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z684 78),Z3879,Z7535,(R u78 Z684 78)⟩,⟨Z1367,Z4645,Z1367,Z1367⟩,⟨(R Z2131 u106 106),(R Z5472 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2941 121),Z6734,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3331,(R Z7070 u80 80),(R u4 (R u1 Z37 1) 4)⟩,⟨Z967,Z4238,Z7750,Z967⟩,⟨(R (R Z1578 u15 15) u32 32),(R (R Z5141 u48 48) u103 103),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2330,Z5672,Z2330,Z2330⟩⟩,⟨⟨(R u78 Z262 78),Z3550,Z7235,(R u78 Z262 78)⟩,⟨Z1123,Z4376,Z1123,Z1123⟩,⟨(R u4 Z1822 4),(R Z5259 u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2645,(R Z5789 u48 48),Z2645,Z2645⟩⟩,⟨⟨(R u79 Z526 79),Z3739,(R Z7427 u80 80),(R u79 Z526 79)⟩,⟨(R u121 Z1268 121),(R Z4538 u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1976,(R (R Z5375 u48 48) u106 106),Z1976,Z1976⟩,⟨(R u117 (R u114 Z2785 114) 117),(R Z6324 u80 80),(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R u79 Z743 79),Z3942,Z7588,(R u79 Z743 79)⟩,⟨Z1398,(R Z4671 u48 48),Z1398,Z1398⟩,⟨Z2195,Z5500,Z2195,Z2195⟩,⟨(R u57 Z3015 57),Z6823,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3382,Z7114,(R u4 Z143 4)⟩,⟨(R u68 Z1004 68),(R Z4276 u106 106),Z7783,(R u68 Z1004 68)⟩,⟨(R u79 Z1596 79),Z5167,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R (R Z2395 u106 106) u126 126),Z5704,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩⟩,⟨⟨Z334,Z3591,Z7273,Z334⟩,⟨Z1156,(R Z4396 u48 48),Z1156,Z1156⟩,⟨(R u68 Z1860 68),Z5284,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2684,(R Z5820 u48 48),Z2684,Z2684⟩⟩,⟨⟨(R u4 Z564 4),Z3799,(R Z7453 u80 80),(R u4 Z564 4)⟩,⟨(R Z1311 u58 58),(R Z4570 u106 106),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2033,(R Z5402 u48 48),Z2033,Z2033⟩,⟨(R u117 Z2843 117),Z6513,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z4146 u103 103),Z7640,(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u96 Z1427 96),Z4727,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2224,(R Z5534 u103 103),Z2224,Z2224⟩,⟨(R (R Z3078 u58 58) u64 64),Z6871,(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3430,Z7140,(R u68 Z161 68)⟩,⟨(R u117 Z1053 117),Z4312,Z7838,(R u117 Z1053 117)⟩,⟨(R u65 Z1698 65),Z5199,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u79 Z2443 79),(R Z5727 u103 103),(R u79 Z2443 79),(R u79 Z2443 79)⟩⟩,⟨⟨(R u68 Z379 68),Z3641,(R Z7305 u80 80),(R u68 Z379 68)⟩,⟨Z1181,(R Z4476 u106 106),Z1181,Z1181⟩,⟨Z1924,(R Z5317 u106 106),Z1924,Z1924⟩,⟨(R u53 Z2721 53),(R Z5969 u80 80),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z3840,(R Z7476 u80 80),(R (R Z623 u14 14) u15 15)⟩,⟨Z1337,Z4608,Z1337,Z1337⟩,⟨(R Z2079 u103 103),(R Z5447 u48 48),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u128 Z2905 128),Z6588,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z875,Z4178,Z7674,Z875⟩,⟨(R Z1469 u61 61),(R Z5078 u106 106),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2258,Z5556,Z2258,Z2258⟩,⟨(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),(R Z6943 u80 80),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3211,Z6973,(R u1 Z8 1)⟩,⟨Z892,Z4188,Z7685,Z892⟩,⟨Z1479,Z5087,Z1479,Z1479⟩,⟨Z2274,Z5563,Z2274,Z2274⟩⟩,⟨⟨(R u68 Z166 68),Z3469,Z7155,(R u68 Z166 68)⟩,⟨(R u117 Z1064 117),(R Z4326 u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1717,Z5208,Z1717,Z1717⟩,⟨Z2485,(R (R Z5734 u48 48) u103 103),Z2485,Z2485⟩⟩,⟨⟨(R u1 Z395 1),Z3651,Z7350,(R u1 Z395 1)⟩,⟨Z1195,Z4483,Z1195,Z1195⟩,⟨Z1939,Z5326,Z1939,Z1939⟩,⟨(R u53 Z2728 53),(R Z6112 u80 80),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z631 78),Z3860,(R Z7484 u80 80),(R u78 Z631 78)⟩,⟨Z1342,Z4619,Z1342,Z1342⟩,⟨(R u57 Z2086 57),(R Z5455 u103 103),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2926 57),Z6657,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u128 Z3307 128),Z7024,(R u65 Z26 65)⟩,⟨Z943,Z4218,Z7723,Z943⟩,⟨(R u78 Z1534 78),Z5111,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2308,(R Z5658 u103 103),Z2308,Z2308⟩⟩,⟨⟨(R u65 Z206 65),Z3506,Z7209,(R u65 Z206 65)⟩,⟨Z1101,Z4354,Z1101,Z1101⟩,⟨Z1788,Z5232,Z1788,Z1788⟩,⟨(R u114 Z2606 114),(R Z5765 u106 106),(R u114 Z2606 114),(R u114 Z2606 114)⟩⟩,⟨⟨(R Z466 u14 14),Z3719,(R Z7408 u80 80),(R Z466 u14 14)⟩,⟨(R u96 Z1226 96),(R Z4518 u103 103),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z1965,Z5359,Z1965,Z1965⟩,⟨(R u117 (R Z2752 u113 113) 117),Z6277,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u78 Z695 78),Z3884,Z7558,(R u78 Z695 78)⟩,⟨Z1381,(R Z4654 u48 48),Z1381,Z1381⟩,⟨Z2149,Z5478,Z2149,Z2149⟩,⟨(R u121 (R u114 Z2981 114) 121),Z6761,(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3352,(R Z7078 u80 80),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z976 4),Z4251,Z7757,(R u4 Z976 4)⟩,⟨(R u96 Z1584 96),(R (R Z5150 u48 48) u106 106),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2346,(R Z5680 u48 48),Z2346,Z2346⟩⟩,⟨⟨Z277,Z3570,Z7244,Z277⟩,⟨Z1128,(R Z4382 u106 106),Z1128,Z1128⟩,⟨(R u4 Z1833 4),(R Z5267 u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2659,(R Z5797 u48 48),Z2659,Z2659⟩⟩,⟨⟨(R u79 Z538 79),Z3757,(R Z7435 u80 80),(R u79 Z538 79)⟩,⟨(R u121 Z1277 121),(R Z4550 u103 103),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1984,Z5386,Z1984,Z1984⟩,⟨(R u53 Z2808 53),(R Z6337 u80 80),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u79 Z748 79),Z4123,Z7602,(R u79 Z748 79)⟩,⟨(R Z1415 u32 32),Z4698,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2210,(R Z5521 u103 103),Z2210,Z2210⟩,⟨(R u121 Z3036 121),Z6839,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3412,Z7122,(R u4 Z150 4)⟩,⟨(R u68 Z1013 68),(R Z4286 u48 48),Z7792,(R u68 Z1013 68)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5174 u48 48),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2418,(R (R Z5712 u103 103) u106 106),Z2418,Z2418⟩⟩,⟨⟨(R u4 Z345 4),Z3606,Z7280,(R u4 Z345 4)⟩,⟨Z1162,Z4410,Z1162,Z1162⟩,⟨(R u53 Z1874 53),Z5291,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u114 Z2693 114),Z5834,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u68 Z581 68),Z3806,(R Z7458 u80 80),(R u68 Z581 68)⟩,⟨Z1319,(R Z4580 u106 106),Z1319,Z1319⟩,⟨(R Z2051 u48 48),Z5419,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨Z2878,Z6541,Z2878,Z2878⟩⟩,⟨⟨Z811,Z4158,Z7653,Z811⟩,⟨Z1436,Z5061,Z1436,Z1436⟩,⟨Z2236,(R Z5541 u103 103),Z2236,Z2236⟩,⟨(R u128 Z3090 128),Z6881,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3235 u61 61) u64 64),Z6985,(R u1 Z12 1)⟩,⟨(R u114 Z899 114),Z4196,Z7693,(R u114 Z899 114)⟩,⟨Z1497,(R Z5092 u106 106),Z1497,Z1497⟩,⟨Z2285,(R Z5569 u48 48),Z2285,Z2285⟩⟩,⟨⟨(R u68 Z170 68),Z3473,Z7182,(R u68 Z170 68)⟩,⟨Z1070,(R Z4332 u106 106),Z1070,Z1070⟩,⟨(R Z1736 u50 50),Z5214,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u128 Z2492 128),(R Z5746 u103 103),(R u128 Z2492 128),(R u128 Z2492 128)⟩⟩,⟨⟨(R u65 Z421 65),Z3683,Z7365,(R u65 Z421 65)⟩,⟨(R Z1206 u32 32),Z4493,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z1948,Z5331,Z1948,Z1948⟩,⟨(R u53 Z2735 53),Z6160,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z635 78),Z3868,Z7501,(R u78 Z635 78)⟩,⟨Z1347,Z4629,Z1347,Z1347⟩,⟨(R u57 Z2100 57),(R Z5460 u103 103),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2930 121),Z6689,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u128 (R Z3311 u126 126) 128),Z7042,(R u65 Z30 65)⟩,⟨Z952,Z4224,Z7730,Z952⟩,⟨(R u78 Z1543 78),Z5130,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R Z2319 u61 61),(R Z5663 u106 106),(R Z2319 u61 61),(R Z2319 u61 61)⟩⟩,⟨⟨(R u65 Z213 65),Z3539,Z7220,(R u65 Z213 65)⟩,⟨Z1115,Z4359,Z1115,Z1115⟩,⟨Z1805,Z5250,Z1805,Z1805⟩,⟨(R u114 (R Z2610 u113 113) 114),(R (R Z5771 u48 48) u106 106),(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩⟩,⟨⟨Z493,Z3727,(R Z7417 u80 80),Z493⟩,⟨(R u57 Z1239 57),(R Z4524 u103 103),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1969,(R (R Z5366 u48 48) u103 103),Z1969,Z1969⟩,⟨(R u53 Z2757 53),(R Z6305 u80 80),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z3910,Z7575,(R (R u78 Z699 78) u80 80)⟩,⟨Z1389,(R Z4660 u48 48),Z1389,Z1389⟩,⟨(R Z2159 u58 58),Z5484,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u57 Z3002 57),(R Z6787 u80 80),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3359,Z7091,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z984 4),Z4257,Z7763,(R u4 Z984 4)⟩,⟨(R u96 Z1588 96),(R Z5156 u106 106),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u62 Z2354 62),Z5686,(R u62 Z2354 62),(R u62 Z2354 62)⟩⟩,⟨⟨(R Z303 u15 15),Z3581,Z7253,(R Z303 u15 15)⟩,⟨Z1135,Z4389,Z1135,Z1135⟩,⟨(R u4 Z1838 4),(R Z5273 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2663 u113 113),Z5808,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R u4 Z551 4),Z3787,(R Z7442 u80 80),(R u4 Z551 4)⟩,⟨Z1288,(R Z4558 u106 106),Z1288,Z1288⟩,⟨Z1998,Z5392,Z1998,Z1998⟩,⟨(R u53 Z2818 53),Z6409,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),Z4130,Z7620,(R (R u79 Z752 79) u80 80)⟩,⟨(R Z1420 u32 32),Z4710,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2216,(R Z5525 u48 48),Z2216,Z2216⟩,⟨(R u121 Z3040 121),Z6852,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3418,Z7126,(R u4 Z154 4)⟩,⟨Z1023,Z4296,Z7805,Z1023⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5187,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R (R Z2426 u15 15) u48 48),(R Z5717 u103 103),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩⟩,⟨⟨(R u4 Z352 4),Z3613,Z7288,(R u4 Z352 4)⟩,⟨Z1172,Z4418,Z1172,Z1172⟩,⟨(R u53 Z1887 53),(R Z5297 u48 48),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2697,(R Z5846 u48 48),Z2697,Z2697⟩⟩,⟨⟨(R Z595 u80 80),Z3828,(R Z7466 u80 80),(R Z595 u80 80)⟩,⟨Z1328,(R Z4588 u106 106),Z1328,Z1328⟩,⟨Z2068,(R Z5424 u48 48),Z2068,Z2068⟩,⟨Z2891,Z6557,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z843 65),Z4169,Z7657,(R u65 Z843 65)⟩,⟨Z1447,Z5069,Z1447,Z1447⟩,⟨Z2240,(R Z5547 u106 106),Z2240,Z2240⟩,⟨(R u128 Z3096 128),Z6912,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u128 Z3247 128),Z6997,(R u1 Z17 1)⟩,⟨(R u114 Z908 114),Z4206,Z7701,(R u114 Z908 114)⟩,⟨Z1505,Z5098,Z1505,Z1505⟩,⟨(R Z2291 u106 106),Z5580,(R Z2291 u106 106),(R Z2291 u106 106)⟩⟩,⟨⟨(R u68 Z174 68),Z3491,(R Z7191 u80 80),(R u68 Z174 68)⟩,⟨Z1087,Z4338,Z1087,Z1087⟩,⟨(R u114 Z1750 114),Z5221,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5753 u106 106),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z428 65),Z3691,Z7386,(R u65 Z428 65)⟩,⟨Z1211,Z4503,Z1211,Z1211⟩,⟨Z1954,Z5337,Z1954,Z1954⟩,⟨(R u117 Z2740 117),Z6188,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u79 Z640 79),Z3876,Z7520,(R u79 Z640 79)⟩,⟨Z1364,Z4636,Z1364,Z1364⟩,⟨(R u121 Z2125 121),(R (R Z5466 u48 48) u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2935 121),Z6721,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3323,Z7051,(R u65 Z34 65)⟩,⟨Z961,Z4233,Z7743,Z961⟩,⟨Z1568,Z5137,Z1568,Z1568⟩,⟨Z2323,(R Z5668 u106 106),Z2323,Z2323⟩⟩,⟨⟨(R Z250 u14 14),Z3546,Z7231,(R Z250 u14 14)⟩,⟨Z1119,Z4367,Z1119,Z1119⟩,⟨(R Z1816 u103 103),Z5255,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2634,(R Z5783 u106 106),Z2634,Z2634⟩⟩,⟨⟨Z517,Z3733,(R Z7424 u80 80),Z517⟩,⟨(R u57 Z1253 57),(R Z4534 u103 103),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z1973,(R Z5372 u103 103),Z1973,Z1973⟩,⟨(R u117 (R u114 Z2780 114) 117),(R Z6316 u80 80),(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨(R u78 Z703 78),(R Z3931 u103 103),Z7584,(R u78 Z703 78)⟩,⟨Z1393,(R Z4664 u48 48),Z1393,Z1393⟩,⟨Z2190,(R Z5490 u48 48),Z2190,Z2190⟩,⟨(R u57 Z3012 57),Z6815,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3376,Z7107,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z990 4),(R Z4273 u106 106),Z7776,(R u4 Z990 4)⟩,⟨Z1592,Z5162,Z1592,Z1592⟩,⟨(R u78 Z2378 78),(R Z5692 u48 48),(R u78 Z2378 78),(R u78 Z2378 78)⟩⟩,⟨⟨(R u79 Z315 79),Z3586,Z7265,(R u79 Z315 79)⟩,⟨Z1151,(R Z4393 u48 48),Z1151,Z1151⟩,⟨(R u68 Z1854 68),(R Z5278 u48 48),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2672,Z5815,Z2672,Z2672⟩⟩,⟨⟨(R u4 Z560 4),Z3794,(R Z7449 u80 80),(R u4 Z560 4)⟩,⟨Z1302,(R (R Z4563 u48 48) u106 106),Z1302,Z1302⟩,⟨Z2003,(R Z5398 u48 48),Z2003,Z2003⟩,⟨(R u53 Z2822 53),Z6484,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),Z4135,Z7633,(R (R u79 Z756 79) u80 80)⟩,⟨Z1424,Z4720,Z1424,Z1424⟩,⟨Z2221,Z5531,Z2221,Z2221⟩,⟨(R (R Z3073 u58 58) u64 64),Z6861,(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3425,Z7133,(R u4 Z158 4)⟩,⟨(R u53 Z1039 53),Z4304,Z7827,(R u53 Z1039 53)⟩,⟨(R u65 Z1689 65),Z5196,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u79 Z2437 79),(R Z5722 u103 103),(R u79 Z2437 79),(R u79 Z2437 79)⟩⟩,⟨⟨(R u68 Z367 68),Z3635,(R Z7301 u80 80),(R u68 Z367 68)⟩,⟨Z1178,(R Z4470 u103 103),Z1178,Z1178⟩,⟨(R u117 Z1914 117),Z5313,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u114 Z2706 114),Z5867,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3835,(R Z7472 u80 80),(R (R Z620 u14 14) u15 15)⟩,⟨Z1334,(R Z4596 u48 48),Z1334,Z1334⟩,⟨Z2076,(R Z5444 u106 106),Z2076,Z2076⟩,⟨(R u128 Z2902 128),Z6580,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u65 Z854 65),Z4174,Z7669,(R u65 Z854 65)⟩,⟨Z1458,Z5074,Z1458,Z1458⟩,⟨Z2245,(R Z5552 u48 48),Z2245,Z2245⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6937 u80 80),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 (R u96 Z3297 96) 128),Z7006,(R u65 Z22 65)⟩,⟨Z935,(R Z4212 u103 103),Z7709,Z935⟩,⟨(R u96 Z1527 96),(R Z5105 u106 106),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2296,(R (R Z5653 u103 103) u106 106),Z2296,Z2296⟩⟩,⟨⟨(R u1 Z181 1),Z3500,(R Z7198 u80 80),(R u1 Z181 1)⟩,⟨Z1093,(R Z4344 u48 48),Z1093,Z1093⟩,⟨Z1771,Z5226,Z1771,Z1771⟩,⟨(R u114 Z2599 114),(R Z5760 u106 106),(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨Z440,Z3710,Z7395,Z440⟩,⟨(R u96 Z1217 96),Z4511,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z1961,Z5354,Z1961,Z1961⟩,⟨(R u117 Z2745 117),Z6224,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z685 78),Z3880,Z7536,(R u78 Z685 78)⟩,⟨Z1370,Z4646,Z1370,Z1370⟩,⟨Z2137,Z5473,Z2137,Z2137⟩,⟨(R u121 Z2944 121),Z6736,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3337,(R Z7071 u80 80),(R u4 (R u1 Z38 1) 4)⟩,⟨Z968,Z4239,Z7751,Z968⟩,⟨(R u96 Z1580 96),(R Z5145 u103 103),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2334,(R Z5673 u48 48),Z2334,Z2334⟩⟩,⟨⟨(R u78 Z263 78),Z3551,Z7236,(R u78 Z263 78)⟩,⟨Z1124,(R Z4378 u103 103),Z1124,Z1124⟩,⟨(R u4 Z1825 4),(R Z5260 u103 103),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2646,Z5791,Z2646,Z2646⟩⟩,⟨⟨Z529,Z3741,(R Z7428 u80 80),Z529⟩,⟨(R u121 Z1270 121),(R Z4539 u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1978,(R Z5378 u106 106),Z1978,Z1978⟩,⟨(R u117 (R u114 Z2786 114) 117),(R Z6325 u80 80),(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R u79 Z744 79),Z3954,Z7593,(R u79 Z744 79)⟩,⟨Z1403,(R Z4672 u48 48),Z1403,Z1403⟩,⟨Z2196,Z5502,Z2196,Z2196⟩,⟨(R u121 Z3026 121),Z6825,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3384,Z7115,(R u4 Z144 4)⟩,⟨(R u68 Z1006 68),Z4278,Z7784,(R u68 Z1006 68)⟩,⟨Z1597,Z5168,Z1597,Z1597⟩,⟨Z2401,Z5706,Z2401,Z2401⟩⟩,⟨⟨(R u4 Z335 4),Z3593,Z7275,(R u4 Z335 4)⟩,⟨Z1157,Z4404,Z1157,Z1157⟩,⟨(R u68 Z1862 68),(R Z5285 u48 48),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2689 u50 50),(R Z5822 u48 48),(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨(R u4 Z566 4),Z3800,(R Z7454 u80 80),(R u4 Z566 4)⟩,⟨(R Z1312 u58 58),(R Z4572 u106 106),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2036,Z5411,Z2036,Z2036⟩,⟨(R u117 Z2845 117),Z6517,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R Z4149 u106 106),Z7641,(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1430,Z4728,Z1430,Z1430⟩,⟨Z2225,(R (R Z5535 u48 48) u103 103),Z2225,Z2225⟩,⟨(R u128 Z3084 128),Z6872,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3432,Z7141,(R u68 Z162 68)⟩,⟨(R u117 Z1056 117),Z4314,Z7843,(R u117 Z1056 117)⟩,⟨(R u65 Z1700 65),Z5200,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u79 Z2446 79),(R Z5728 u103 103),(R u79 Z2446 79),(R u79 Z2446 79)⟩⟩,⟨⟨(R Z384 u80 80),Z3642,Z7317,(R Z384 u80 80)⟩,⟨Z1182,Z4478,Z1182,Z1182⟩,⟨Z1926,Z5318,Z1926,Z1926⟩,⟨(R u53 Z2722 53),Z5989,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z3841,(R Z7477 u80 80),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1338,Z4609,Z1338,Z1338⟩,⟨(R Z2080 u103 103),Z5450,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2908,Z6616,Z2908,Z2908⟩⟩,⟨⟨Z885,Z4179,Z7676,Z885⟩,⟨(R Z1470 u61 61),Z5079,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2264 u48 48),Z5558,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R Z6944 u80 80),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3232 u61 61) u64 64),Z6976,(R u1 Z9 1)⟩,⟨(R u114 Z894 114),Z4190,Z7688,(R u114 Z894 114)⟩,⟨Z1490,Z5088,Z1490,Z1490⟩,⟨Z2275,Z5565,Z2275,Z2275⟩⟩,⟨⟨(R u68 Z167 68),Z3470,Z7161,(R u68 Z167 68)⟩,⟨(R u117 Z1065 117),(R Z4327 u103 103),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1723,Z5210,Z1723,Z1723⟩,⟨(R u128 Z2486 128),(R (R Z5735 u48 48) u103 103),(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨(R u1 Z398 1),Z3675,Z7353,(R u1 Z398 1)⟩,⟨Z1198,Z4484,Z1198,Z1198⟩,⟨Z1942,Z5328,Z1942,Z1942⟩,⟨(R u53 Z2729 53),Z6124,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z632 78),Z3861,(R Z7486 u80 80),(R u78 Z632 78)⟩,⟨Z1343,Z4620,Z1343,Z1343⟩,⟨(R u57 Z2089 57),(R Z5456 u103 103),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2927 57),Z6660,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u128 (R u96 Z3308 96) 128),Z7031,(R u65 Z27 65)⟩,⟨Z944,Z4219,Z7724,Z944⟩,⟨(R u96 Z1537 96),Z5112,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2313,(R Z5659 u103 103),Z2313,Z2313⟩⟩,⟨⟨(R u65 Z207 65),Z3531,Z7212,(R u65 Z207 65)⟩,⟨Z1103,Z4355,Z1103,Z1103⟩,⟨Z1789,Z5234,Z1789,Z1789⟩,⟨(R u114 (R Z2607 u113 113) 114),(R Z5767 u106 106),(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩⟩,⟨⟨(R u78 Z472 78),Z3722,(R Z7409 u80 80),(R u78 Z472 78)⟩,⟨(R u96 Z1228 96),(R Z4519 u103 103),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z1966,Z5360,Z1966,Z1966⟩,⟨Z2753,Z6284,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z696 78),Z3885,Z7561,(R u78 Z696 78)⟩,⟨Z1384,(R Z4655 u48 48),Z1384,Z1384⟩,⟨Z2151,Z5480,Z2151,Z2151⟩,⟨Z2999,Z6776,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3353,(R Z7080 u80 80),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z978 4),Z4252,Z7759,(R u4 Z978 4)⟩,⟨(R u96 (R u79 Z1585 79) 96),(R Z5152 u106 106),(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨Z2347,Z5682,Z2347,Z2347⟩⟩,⟨⟨Z281,Z3575,Z7245,Z281⟩,⟨Z1129,(R Z4384 u106 106),Z1129,Z1129⟩,⟨(R u4 Z1834 4),(R Z5268 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2660 u113 113),(R Z5798 u48 48),(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨Z543,Z3763,(R Z7438 u80 80),Z543⟩,⟨(R u121 Z1279 121),(R Z4552 u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1986,Z5387,Z1986,Z1986⟩,⟨(R u53 Z2809 53),(R Z6340 u80 80),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u79 Z749 79),Z4124,Z7609,(R u79 Z749 79)⟩,⟨(R Z1417 u32 32),Z4700,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2212,(R Z5522 u106 106),Z2212,Z2212⟩,⟨(R u121 Z3037 121),Z6844,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3413,Z7123,(R u4 Z151 4)⟩,⟨(R u68 Z1015 68),(R Z4288 u48 48),Z7794,(R u68 Z1015 68)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5175 u48 48),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R (R Z2423 u15 15) u48 48),(R (R Z5713 u103 103) u106 106),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩⟩,⟨⟨(R u4 Z346 4),Z3608,Z7281,(R u4 Z346 4)⟩,⟨Z1163,Z4411,Z1163,Z1163⟩,⟨(R u53 Z1879 53),(R Z5293 u48 48),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u114 Z2694 114),Z5836,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u68 Z586 68),Z3823,(R Z7459 u80 80),(R u68 Z586 68)⟩,⟨Z1320,(R Z4585 u106 106),Z1320,Z1320⟩,⟨(R Z2052 u48 48),(R Z5420 u103 103),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R Z2880 u64 64),Z6545,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4160,Z7654,(R u1 Z814 1)⟩,⟨(R u96 Z1438 96),(R Z5062 u103 103),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2237,(R Z5543 u106 106),Z2237,Z2237⟩,⟨(R u128 Z3091 128),Z6889,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3237 u61 61),Z6986,(R u1 Z13 1)⟩,⟨Z901,Z4198,Z7694,Z901⟩,⟨Z1498,Z5093,Z1498,Z1498⟩,⟨Z2287,(R Z5571 u48 48),Z2287,Z2287⟩⟩,⟨⟨(R u68 Z171 68),Z3475,Z7185,(R u68 Z171 68)⟩,⟨Z1076,Z4334,Z1076,Z1076⟩,⟨(R Z1738 u50 50),(R Z5215 u48 48),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R u128 Z2494 128),(R Z5747 u103 103),(R u128 Z2494 128),(R u128 Z2494 128)⟩⟩,⟨⟨(R u65 Z422 65),Z3684,Z7367,(R u65 Z422 65)⟩,⟨(R Z1207 u32 32),Z4498,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z1949,Z5332,Z1949,Z1949⟩,⟨(R (R u53 Z2736 53) u61 61),Z6164,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u79 Z637 79),Z3873,Z7510,(R u79 Z637 79)⟩,⟨Z1349,Z4632,Z1349,Z1349⟩,⟨(R u57 Z2102 57),(R Z5461 u103 103),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2931 121),Z6696,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3317,Z7047,(R u65 Z31 65)⟩,⟨Z954,(R Z4226 u48 48),Z7736,Z954⟩,⟨Z1553,(R Z5131 u48 48),Z1553,Z1553⟩,⟨(R Z2320 u61 61),(R Z5664 u106 106),(R Z2320 u61 61),(R Z2320 u61 61)⟩⟩,⟨⟨(R u65 Z214 65),Z3540,Z7221,(R u65 Z214 65)⟩,⟨Z1116,Z4360,Z1116,Z1116⟩,⟨(R Z1813 u103 103),(R Z5251 u48 48),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u114 (R Z2611 u113 113) 114),(R (R Z5773 u48 48) u106 106),(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩⟩,⟨⟨Z509,Z3729,(R Z7420 u80 80),Z509⟩,⟨(R u57 Z1242 57),(R (R Z4526 u48 48) u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1970,(R Z5368 u103 103),Z1970,Z1970⟩,⟨(R u62 (R u53 Z2761 53) 62),(R Z6308 u80 80),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z3915,Z7576,(R (R u78 Z700 78) u80 80)⟩,⟨Z1390,(R Z4661 u48 48),Z1390,Z1390⟩,⟨(R Z2160 u58 58),Z5485,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z3003 57),(R Z6789 u80 80),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3372,Z7092,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z986 4),Z4258,Z7764,(R u4 Z986 4)⟩,⟨(R u96 (R u79 Z1589 79) 96),Z5157,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R u62 Z2356 62),(R Z5688 u48 48),(R u62 Z2356 62),(R u62 Z2356 62)⟩⟩,⟨⟨Z304,Z3582,Z7254,Z304⟩,⟨Z1137,Z4390,Z1137,Z1137⟩,⟨(R u68 Z1848 68),(R Z5274 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2665 u113 113),Z5810,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R u4 Z554 4),Z3789,(R Z7444 u80 80),(R u4 Z554 4)⟩,⟨Z1291,(R Z4560 u106 106),Z1291,Z1291⟩,⟨Z1999,Z5393,Z1999,Z1999⟩,⟨(R u53 Z2819 53),Z6440,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),Z4132,Z7624,(R (R u79 Z753 79) u80 80)⟩,⟨(R u96 Z1421 96),Z4712,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2217,Z5527,Z2217,Z2217⟩,⟨(R u121 Z3041 121),Z6853,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3420,Z7128,(R u4 Z155 4)⟩,⟨(R u53 Z1027 53),Z4298,Z7812,(R u53 Z1027 53)⟩,⟨(R u96 (R Z1653 u80 80) 96),Z5189,(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨Z2428,(R (R Z5718 u48 48) u103 103),Z2428,Z2428⟩⟩,⟨⟨(R u4 Z353 4),Z3620,Z7290,(R u4 Z353 4)⟩,⟨Z1174,Z4419,Z1174,Z1174⟩,⟨(R u117 Z1903 117),Z5307,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2701,(R Z5847 u48 48),Z2701,Z2701⟩⟩,⟨⟨Z599,Z3829,(R Z7468 u80 80),Z599⟩,⟨Z1329,Z4590,Z1329,Z1329⟩,⟨Z2070,Z5428,Z2070,Z2070⟩,⟨(R u128 Z2893 128),Z6560,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4170,Z7658,(R u65 Z845 65)⟩,⟨Z1448,Z5070,Z1448,Z1448⟩,⟨Z2241,(R Z5548 u106 106),Z2241,Z2241⟩,⟨(R u128 Z3097 128),Z6914,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3263,Z7002,(R u1 Z18 1)⟩,⟨Z911,Z4207,Z7702,Z911⟩,⟨(R u62 Z1507 62),Z5101,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2292 u106 106),Z5581,(R Z2292 u106 106),(R Z2292 u106 106)⟩⟩,⟨⟨Z175,Z3493,(R Z7193 u80 80),Z175⟩,⟨Z1088,Z4339,Z1088,Z1088⟩,⟨(R Z1760 u106 106),Z5223,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z5754 u48 48) u106 106),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z430 65),Z3692,Z7388,(R u65 Z430 65)⟩,⟨Z1212,Z4504,Z1212,Z1212⟩,⟨Z1955,Z5339,Z1955,Z1955⟩,⟨(R u117 Z2741 117),Z6193,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u79 Z641 79),Z3877,Z7522,(R u79 Z641 79)⟩,⟨Z1365,Z4638,Z1365,Z1365⟩,⟨(R u121 Z2126 121),(R Z5469 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2937 121),Z6725,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨Z35,Z3325,Z7062,Z35⟩,⟨Z964,Z4234,Z7744,Z964⟩,⟨Z1571,(R (R Z5138 u103 103) u106 106),Z1571,Z1571⟩,⟨Z2325,(R Z5669 u106 106),Z2325,Z2325⟩⟩,⟨⟨Z251,Z3547,Z7232,Z251⟩,⟨Z1121,Z4368,Z1121,Z1121⟩,⟨(R Z1817 u103 103),Z5257,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2635,(R Z5785 u106 106),Z2635,Z2635⟩⟩,⟨⟨(R Z518 u15 15),Z3735,(R Z7425 u80 80),(R Z518 u15 15)⟩,⟨(R u57 Z1254 57),(R Z4535 u103 103),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z1974,(R Z5373 u106 106),Z1974,Z1974⟩,⟨(R u117 Z2782 117),(R Z6317 u80 80),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R Z3934 u106 106),Z7585,(R (R u78 Z704 78) u80 80)⟩,⟨Z1394,(R Z4669 u48 48),Z1394,Z1394⟩,⟨Z2191,(R Z5491 u48 48),Z2191,Z2191⟩,⟨(R u57 Z3013 57),Z6820,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3378,Z7109,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z999 68),(R Z4274 u106 106),Z7778,(R u68 Z999 68)⟩,⟨(R u79 Z1593 79),Z5164,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u78 Z2383 78),Z5699,(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨(R u79 Z321 79),Z3587,Z7269,(R u79 Z321 79)⟩,⟨Z1153,(R Z4394 u48 48),Z1153,Z1153⟩,⟨(R u68 Z1857 68),Z5281,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2674,(R Z5818 u48 48),Z2674,Z2674⟩⟩,⟨⟨(R u4 Z561 4),Z3795,(R Z7450 u80 80),(R u4 Z561 4)⟩,⟨Z1305,(R (R Z4564 u48 48) u106 106),Z1305,Z1305⟩,⟨Z2030,(R Z5399 u48 48),Z2030,Z2030⟩,⟨(R u117 Z2833 117),Z6493,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u79 Z757 79),Z4142,Z7637,(R u79 Z757 79)⟩,⟨(R u96 Z1425 96),Z4725,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2222,(R (R Z5532 u103 103) u106 106),Z2222,Z2222⟩,⟨(R (R Z3074 u58 58) u64 64),Z6866,(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3427,Z7134,(R u68 Z159 68)⟩,⟨(R u53 Z1041 53),Z4310,Z7833,(R u53 Z1041 53)⟩,⟨(R u65 Z1692 65),(R Z5197 u103 103),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2439,(R Z5724 u103 103),Z2439,Z2439⟩⟩,⟨⟨(R u68 Z372 68),Z3637,(R Z7303 u80 80),(R u68 Z372 68)⟩,⟨Z1179,(R Z4472 u103 103),Z1179,Z1179⟩,⟨(R u117 Z1917 117),Z5315,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u114 Z2707 114),Z5870,(R u114 Z2707 114),(R u114 Z2707 114)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3837,(R Z7474 u80 80),(R (R Z621 u14 14) u15 15)⟩,⟨Z1335,Z4602,Z1335,Z1335⟩,⟨(R Z2077 u103 103),Z5445,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u128 Z2903 128),Z6581,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R Z859 u113 113),Z4175,Z7670,(R Z859 u113 113)⟩,⟨Z1461,Z5076,Z1461,Z1461⟩,⟨Z2252,Z5554,Z2252,Z2252⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6940 u80 80),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 Z3298 128),Z7018,(R u65 Z23 65)⟩,⟨Z938,(R Z4214 u106 106),Z7715,Z938⟩,⟨(R u96 Z1528 96),Z5106,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2299,(R Z5654 u103 103),Z2299,Z2299⟩⟩,⟨⟨(R u1 Z182 1),Z3501,(R Z7199 u80 80),(R u1 Z182 1)⟩,⟨Z1098,Z4349,Z1098,Z1098⟩,⟨Z1773,Z5227,Z1773,Z1773⟩,⟨(R u114 Z2600 114),(R (R Z5761 u48 48) u106 106),(R u114 Z2600 114),(R u114 Z2600 114)⟩⟩,⟨⟨Z456,Z3712,(R Z7399 u80 80),Z456⟩,⟨(R u96 Z1219 96),Z4512,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z1962,Z5355,Z1962,Z1962⟩,⟨(R u117 Z2749 117),Z6228,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z686 78),Z3881,Z7543,(R u78 Z686 78)⟩,⟨Z1373,Z4647,Z1373,Z1373⟩,⟨Z2138,(R Z5474 u48 48),Z2138,Z2138⟩,⟨(R u121 (R Z2945 u113 113) 121),Z6745,(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3339,(R Z7073 u80 80),(R u4 (R u1 Z39 1) 4)⟩,⟨Z969,Z4242,Z7754,Z969⟩,⟨(R u96 Z1581 96),(R Z5147 u103 103),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2342,Z5676,Z2342,Z2342⟩⟩,⟨⟨(R u78 Z268 78),Z3563,Z7238,(R u78 Z268 78)⟩,⟨Z1125,(R Z4379 u103 103),Z1125,Z1125⟩,⟨(R u4 Z1827 4),(R (R Z5261 u48 48) u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2647,Z5792,Z2647,Z2647⟩⟩,⟨⟨(R u79 Z531 79),Z3750,(R Z7430 u80 80),(R u79 Z531 79)⟩,⟨(R u121 Z1271 121),(R Z4540 u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1979,(R Z5379 u106 106),Z1979,Z1979⟩,⟨(R u117 Z2789 117),(R Z6328 u80 80),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u79 Z745 79),Z3959,Z7594,(R u79 Z745 79)⟩,⟨Z1404,Z4693,Z1404,Z1404⟩,⟨Z2198,Z5503,Z2198,Z2198⟩,⟨(R u121 Z3027 121),Z6826,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3385,Z7118,(R u4 Z145 4)⟩,⟨(R u68 Z1008 68),Z4282,Z7787,(R u68 Z1008 68)⟩,⟨(R u79 Z1598 79),Z5169,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2412,(R (R Z5708 u103 103) u106 106),Z2412,Z2412⟩⟩,⟨⟨(R u4 Z339 4),Z3594,Z7276,(R u4 Z339 4)⟩,⟨Z1158,Z4406,Z1158,Z1158⟩,⟨(R u68 Z1863 68),Z5287,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2690 u50 50),Z5829,(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨Z569,Z3801,(R Z7455 u80 80),Z569⟩,⟨(R Z1313 u58 58),(R Z4574 u106 106),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2040,Z5412,Z2040,Z2040⟩,⟨(R u117 Z2847 117),Z6520,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R Z4150 u106 106),Z7646,(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R u96 Z1431 96),Z5057,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2230,(R Z5537 u103 103),Z2230,Z2230⟩,⟨(R u128 Z3085 128),Z6875,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3441,Z7142,(R u68 Z163 68)⟩,⟨(R u117 Z1058 117),Z4315,Z7849,(R u117 Z1058 117)⟩,⟨(R u65 Z1703 65),(R Z5201 u48 48),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2448 u103 103),(R Z5729 u103 103),(R Z2448 u103 103),(R Z2448 u103 103)⟩⟩,⟨⟨Z387,Z3644,Z7329,Z387⟩,⟨Z1183,Z4480,Z1183,Z1183⟩,⟨Z1928,Z5319,Z1928,Z1928⟩,⟨(R u53 Z2724 53),(R Z6041 u80 80),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z3854,(R Z7479 u80 80),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1339,Z4610,Z1339,Z1339⟩,⟨(R Z2081 u103 103),Z5451,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u57 Z2920 57),Z6620,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z887 u50 50),Z4180,Z7678,(R Z887 u50 50)⟩,⟨(R Z1471 u61 61),Z5080,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2267 u48 48),(R Z5559 u48 48),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),Z6964,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3233 u61 61) u64 64),Z6978,(R u1 Z10 1)⟩,⟨Z895,Z4194,Z7689,Z895⟩,⟨Z1495,Z5090,Z1495,Z1495⟩,⟨Z2276,(R Z5567 u48 48),Z2276,Z2276⟩⟩,⟨⟨(R u68 Z168 68),Z3471,Z7164,(R u68 Z168 68)⟩,⟨(R u117 Z1067 117),(R Z4328 u103 103),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1734,(R Z5211 u103 103),Z1734,Z1734⟩,⟨(R u128 Z2488 128),(R (R Z5737 u48 48) u103 103),(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨(R u65 Z415 65),Z3677,Z7357,(R u65 Z415 65)⟩,⟨(R Z1203 u32 32),(R Z4486 u48 48),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z1945,(R Z5329 u103 103),Z1945,Z1945⟩,⟨(R u53 Z2731 53),Z6129,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u78 Z633 78),Z3862,Z7498,(R u78 Z633 78)⟩,⟨Z1344,(R Z4622 u48 48),Z1344,Z1344⟩,⟨(R u57 Z2095 57),(R (R Z5457 u48 48) u103 103),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2928 57),Z6673,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u128 (R u96 Z3309 96) 128),(R Z7038 u80 80),(R u65 Z28 65)⟩,⟨Z948,Z4220,Z7727,Z948⟩,⟨(R u96 (R u78 Z1538 78) 96),Z5114,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨(R Z2316 u61 61),(R Z5660 u103 103),(R Z2316 u61 61),(R Z2316 u61 61)⟩⟩,⟨⟨(R u65 Z208 65),Z3534,Z7215,(R u65 Z208 65)⟩,⟨Z1105,Z4356,Z1105,Z1105⟩,⟨Z1791,(R Z5248 u106 106),Z1791,Z1791⟩,⟨(R u114 (R Z2608 u113 113) 114),(R (R Z5769 u48 48) u106 106),(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩⟩,⟨⟨(R u78 Z478 78),Z3725,(R Z7414 u80 80),(R u78 Z478 78)⟩,⟨Z1231,(R Z4520 u103 103),Z1231,Z1231⟩,⟨Z1967,Z5362,Z1967,Z1967⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z6301 u80 80),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u78 Z697 78),Z3886,Z7567,(R u78 Z697 78)⟩,⟨Z1387,(R Z4656 u48 48),Z1387,Z1387⟩,⟨Z2154,(R Z5481 u48 48),Z2154,Z2154⟩,⟨(R u57 Z3000 57),(R Z6781 u80 80),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨Z88,Z3355,Z7086,Z88⟩,⟨(R u4 Z980 4),Z4254,Z7760,(R u4 Z980 4)⟩,⟨(R u96 Z1586 96),(R Z5153 u106 106),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2348,Z5683,Z2348,Z2348⟩⟩,⟨⟨Z297,Z3577,Z7246,Z297⟩,⟨Z1130,Z4386,Z1130,Z1130⟩,⟨(R u4 Z1836 4),(R Z5269 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2661 u113 113),(R Z5799 u48 48),(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨Z546,Z3784,(R Z7440 u80 80),Z546⟩,⟨(R u121 Z1280 121),(R Z4554 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1988,Z5389,Z1988,Z1988⟩,⟨(R u53 Z2810 53),(R Z6344 u80 80),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u79 Z750 79),Z4125,Z7615,(R u79 Z750 79)⟩,⟨Z1418,Z4705,Z1418,Z1418⟩,⟨Z2213,Z5523,Z2213,Z2213⟩,⟨(R u121 Z3038 121),Z6845,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3415,Z7124,(R u4 Z152 4)⟩,⟨(R u68 Z1016 68),Z4293,Z7797,(R u68 Z1016 68)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5177 u48 48),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R (R Z2424 u15 15) u48 48),(R (R Z5714 u103 103) u106 106),(R (R Z2424 u15 15) u48 48),(R (R Z2424 u15 15) u48 48)⟩⟩,⟨⟨(R u4 Z347 4),Z3609,Z7284,(R u4 Z347 4)⟩,⟨Z1165,Z4412,Z1165,Z1165⟩,⟨(R u53 Z1883 53),(R Z5294 u48 48),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u114 Z2695 114),(R Z5843 u48 48),(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R u68 Z587 68),Z3826,(R Z7462 u80 80),(R u68 Z587 68)⟩,⟨Z1322,(R Z4586 u106 106),Z1322,Z1322⟩,⟨(R Z2054 u48 48),(R Z5421 u106 106),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R Z2881 u64 64),Z6549,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4162 u48 48),Z7655,(R u1 Z825 1)⟩,⟨(R u96 Z1439 96),Z5065,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2238,(R (R Z5544 u48 48) u106 106),Z2238,Z2238⟩,⟨Z3092,Z6910,Z3092,Z3092⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u128 Z3242 128),Z6988,(R u1 Z14 1)⟩,⟨(R u114 Z903 114),Z4199,Z7699,(R u114 Z903 114)⟩,⟨Z1499,Z5094,Z1499,Z1499⟩,⟨(R Z2289 u106 106),Z5577,(R Z2289 u106 106),(R Z2289 u106 106)⟩⟩,⟨⟨(R u68 Z172 68),Z3488,(R Z7188 u80 80),(R u68 Z172 68)⟩,⟨Z1078,Z4336,Z1078,Z1078⟩,⟨(R u114 Z1741 114),Z5218,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u128 Z2497 128),(R Z5749 u103 103),(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R u65 Z424 65),Z3686,Z7380,(R u65 Z424 65)⟩,⟨(R Z1208 u32 32),Z4499,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z1951,(R Z5333 u48 48),Z1951,Z1951⟩,⟨(R u117 Z2737 117),(R Z6173 u80 80),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u79 Z638 79),Z3874,Z7513,(R u79 Z638 79)⟩,⟨Z1358,Z4634,Z1358,Z1358⟩,⟨(R u121 Z2121 121),(R Z5463 u103 103),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2933 121),(R Z6716 u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3319,Z7048,(R u65 Z32 65)⟩,⟨Z956,(R Z4227 u48 48),Z7737,Z956⟩,⟨Z1564,Z5134,Z1564,Z1564⟩,⟨(R Z2321 u61 61),(R (R Z5665 u48 48) u106 106),(R Z2321 u61 61),(R Z2321 u61 61)⟩⟩,⟨⟨Z228,Z3543,Z7224,Z228⟩,⟨Z1117,Z4365,Z1117,Z1117⟩,⟨(R Z1814 u103 103),Z5253,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2613,(R Z5780 u106 106),Z2613,Z2613⟩⟩,⟨⟨(R Z514 u15 15),Z3730,(R Z7421 u80 80),(R Z514 u15 15)⟩,⟨(R u57 Z1248 57),(R (R Z4528 u48 48) u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1971,(R Z5369 u103 103),Z1971,Z1971⟩,⟨(R u62 (R u53 Z2762 53) 62),(R Z6309 u80 80),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z3926,Z7578,(R (R u78 Z701 78) u80 80)⟩,⟨Z1391,(R Z4662 u48 48),Z1391,Z1391⟩,⟨(R Z2161 u58 58),Z5487,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u57 Z3010 57),(R Z6790 u80 80),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3373,Z7104,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z987 4),Z4266,Z7766,(R u4 Z987 4)⟩,⟨Z1590,(R Z5158 u48 48),Z1590,Z1590⟩,⟨(R u62 Z2365 62),(R Z5689 u48 48),(R u62 Z2365 62),(R u62 Z2365 62)⟩⟩,⟨⟨(R Z306 u15 15),Z3583,Z7259,(R Z306 u15 15)⟩,⟨Z1138,Z4391,Z1138,Z1138⟩,⟨(R u68 Z1851 68),(R Z5276 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2666,Z5811,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z555 4),Z3791,(R Z7447 u80 80),(R u4 Z555 4)⟩,⟨Z1299,(R (R Z4561 u48 48) u106 106),Z1299,Z1299⟩,⟨Z2000,Z5394,Z2000,Z2000⟩,⟨(R u53 Z2820 53),Z6453,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),Z4133,Z7627,(R (R u79 Z754 79) u80 80)⟩,⟨Z1422,Z4718,Z1422,Z1422⟩,⟨Z2219,Z5528,Z2219,Z2219⟩,⟨Z3052,Z6857,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3422,Z7129,(R u4 Z156 4)⟩,⟨(R u53 Z1032 53),Z4299,Z7819,(R u53 Z1032 53)⟩,⟨Z1659,Z5191,Z1659,Z1659⟩,⟨(R u79 Z2431 79),(R Z5720 u103 103),(R u79 Z2431 79),(R u79 Z2431 79)⟩⟩,⟨⟨(R u68 Z361 68),Z3632,(R Z7295 u80 80),(R u68 Z361 68)⟩,⟨Z1176,Z4420,Z1176,Z1176⟩,⟨(R u117 Z1905 117),Z5309,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u114 Z2703 114),(R Z5849 u48 48),(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨Z618,Z3830,(R Z7470 u80 80),Z618⟩,⟨Z1330,Z4592,Z1330,Z1330⟩,⟨Z2071,Z5430,Z2071,Z2071⟩,⟨(R u128 Z2894 128),Z6561,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u65 Z849 65),Z4171,Z7664,(R u65 Z849 65)⟩,⟨Z1450,Z5072,Z1450,Z1450⟩,⟨Z2242,(R Z5550 u106 106),Z2242,Z2242⟩,⟨Z3098,Z6928,Z3098,Z3098⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 Z3295 128),Z7003,(R u65 Z20 65)⟩,⟨Z917,(R Z4210 u103 103),Z7707,Z917⟩,⟨(R u62 Z1509 62),Z5103,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2294 u106 106),Z5583,(R Z2294 u106 106),(R Z2294 u106 106)⟩⟩,⟨⟨(R u1 Z176 1),Z3495,(R Z7196 u80 80),(R u1 Z176 1)⟩,⟨Z1090,Z4340,Z1090,Z1090⟩,⟨Z1765,(R Z5224 u103 103),Z1765,Z1765⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5757 u106 106),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z431 65),Z3696,Z7389,(R u65 Z431 65)⟩,⟨(R u96 Z1213 96),Z4509,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z1957,(R Z5352 u103 103),Z1957,Z1957⟩,⟨(R u117 Z2743 117),Z6212,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z683 78),Z3878,Z7533,(R u78 Z683 78)⟩,⟨Z1366,Z4640,Z1366,Z1366⟩,⟨(R u121 Z2128 121),(R Z5470 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2938 121),(R Z6733 u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3327,Z7065,(R u4 (R u1 Z36 1) 4)⟩,⟨Z966,Z4236,Z7745,Z966⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z5140 u103 103),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2328,(R Z5671 u106 106),Z2328,Z2328⟩⟩,⟨⟨(R Z254 u14 14),Z3548,Z7234,(R Z254 u14 14)⟩,⟨Z1122,Z4374,Z1122,Z1122⟩,⟨Z1818,(R (R Z5258 u103 103) u106 106),Z1818,Z1818⟩,⟨Z2639,(R Z5787 u106 106),Z2639,Z2639⟩⟩,⟨⟨(R u79 Z525 79),Z3737,(R Z7426 u80 80),(R u79 Z525 79)⟩,⟨(R u121 Z1265 121),(R Z4536 u103 103),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1975,(R Z5374 u106 106),Z1975,Z1975⟩,⟨(R u117 Z2783 117),(R Z6321 u80 80),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u79 Z742 79),Z3938,Z7586,(R u79 Z742 79)⟩,⟨Z1396,(R Z4670 u48 48),Z1396,Z1396⟩,⟨Z2194,(R Z5493 u48 48),Z2194,Z2194⟩,⟨(R u57 Z3014 57),Z6821,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3380,Z7111,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4275 u106 106),Z7779,(R u68 Z1002 68)⟩,⟨(R u79 Z1595 79),(R Z5165 u48 48),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u78 Z2389 78),Z5702,(R u78 Z2389 78),(R u78 Z2389 78)⟩⟩,⟨⟨(R Z330 u103 103),Z3589,Z7272,(R Z330 u103 103)⟩,⟨Z1154,(R Z4395 u48 48),Z1154,Z1154⟩,⟨(R u68 Z1859 68),Z5282,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2683,(R Z5819 u48 48),Z2683,Z2683⟩⟩,⟨⟨(R u4 Z563 4),Z3797,(R Z7451 u80 80),(R u4 Z563 4)⟩,⟨(R Z1310 u58 58),(R Z4569 u106 106),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2031,(R Z5400 u48 48),Z2031,Z2031⟩,⟨(R u117 Z2836 117),Z6501,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4143,Z7639,(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1426 96),Z4726,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2223,(R Z5533 u103 103),Z2223,Z2223⟩,⟨(R (R Z3075 u58 58) u64 64),Z6870,(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3428,Z7139,(R u68 Z160 68)⟩,⟨(R u53 Z1043 53),Z4311,Z7837,(R u53 Z1043 53)⟩,⟨(R u65 Z1694 65),(R Z5198 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u79 Z2440 79),(R (R Z5725 u48 48) u103 103),(R u79 Z2440 79),(R u79 Z2440 79)⟩⟩,⟨⟨(R u68 Z373 68),Z3639,(R Z7304 u80 80),(R u68 Z373 68)⟩,⟨Z1180,(R Z4474 u106 106),Z1180,Z1180⟩,⟨(R Z1919 u103 103),(R Z5316 u103 103),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2717,Z5914,Z2717,Z2717⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z3839,(R Z7475 u80 80),(R (R Z622 u14 14) u15 15)⟩,⟨Z1336,Z4606,Z1336,Z1336⟩,⟨(R Z2078 u103 103),Z5446,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2904,Z6585,Z2904,Z2904⟩⟩,⟨⟨Z864,Z4176,Z7671,Z864⟩,⟨Z1464,(R Z5077 u103 103),Z1464,Z1464⟩,⟨Z2256,Z5555,Z2256,Z2256⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6942 u80 80),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u128 (R u96 Z3299 96) 128),Z7019,(R u65 Z24 65)⟩,⟨Z940,(R Z4216 u106 106),Z7719,Z940⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5107,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2302,(R Z5655 u103 103),Z2302,Z2302⟩⟩,⟨⟨(R u1 Z186 1),Z3503,(R Z7200 u80 80),(R u1 Z186 1)⟩,⟨Z1099,Z4350,Z1099,Z1099⟩,⟨Z1782,(R Z5228 u48 48),Z1782,Z1782⟩,⟨(R u114 Z2601 114),(R Z5763 u106 106),(R u114 Z2601 114),(R u114 Z2601 114)⟩⟩,⟨⟨(R Z461 u14 14),Z3713,(R Z7402 u80 80),(R Z461 u14 14)⟩,⟨(R u96 Z1222 96),(R (R Z4514 u103 103) u106 106),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z1963,(R Z5356 u48 48),Z1963,Z1963⟩,⟨(R u117 Z2750 117),Z6253,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z687 78),Z3882,Z7549,(R u78 Z687 78)⟩,⟨Z1375,Z4648,Z1375,Z1375⟩,⟨Z2140,Z5476,Z2140,Z2140⟩,⟨(R u121 (R u114 Z2974 114) 121),Z6757,(R u121 (R u114 Z2974 114) 121),(R u121 (R u114 Z2974 114) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3341,(R Z7076 u80 80),(R u68 (R u65 Z62 65) 68)⟩,⟨Z970,Z4244,Z7755,Z970⟩,⟨(R u96 (R u79 Z1582 79) 96),(R Z5148 u106 106),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2344,Z5677,Z2344,Z2344⟩⟩,⟨⟨(R u78 Z269 78),Z3566,Z7241,(R u78 Z269 78)⟩,⟨Z1126,(R Z4380 u103 103),Z1126,Z1126⟩,⟨(R u4 Z1828 4),(R Z5264 u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2649,Z5793,Z2649,Z2649⟩⟩,⟨⟨(R u79 Z532 79),Z3753,(R Z7431 u80 80),(R u79 Z532 79)⟩,⟨(R u121 Z1274 121),(R Z4542 u103 103),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1981,(R Z5381 u106 106),Z1981,Z1981⟩,⟨Z2806,(R Z6329 u80 80),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z746 79),Z3971,Z7599,(R u79 Z746 79)⟩,⟨Z1409,Z4695,Z1409,Z1409⟩,⟨Z2202,Z5505,Z2202,Z2202⟩,⟨(R u121 Z3028 121),Z6835,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3388,Z7119,(R u4 Z146 4)⟩,⟨(R u68 Z1010 68),Z4284,Z7788,(R u68 Z1010 68)⟩,⟨(R u96 Z1634 96),Z5171,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2413,(R (R Z5709 u103 103) u106 106),Z2413,Z2413⟩⟩,⟨⟨(R u4 Z340 4),Z3595,Z7278,(R u4 Z340 4)⟩,⟨Z1160,Z4407,Z1160,Z1160⟩,⟨(R u68 Z1864 68),Z5288,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2691,Z5831,Z2691,Z2691⟩⟩,⟨⟨(R u68 Z574 68),Z3803,(R Z7456 u80 80),(R u68 Z574 68)⟩,⟨Z1316,(R Z4576 u106 106),Z1316,Z1316⟩,⟨Z2042,Z5414,Z2042,Z2042⟩,⟨(R Z2857 u103 103),Z6533,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),(R Z4152 u106 106),Z7648,(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨(R u96 Z1432 96),Z5058,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2233,(R Z5538 u103 103),Z2233,Z2233⟩,⟨Z3086,Z6878,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3443,Z7143,(R u68 Z164 68)⟩,⟨(R u117 Z1059 117),Z4316,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1706 u113 113),Z5204,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2481,(R Z5731 u103 103),Z2481,Z2481⟩⟩,⟨⟨(R u1 Z389 1),Z3645,Z7340,(R u1 Z389 1)⟩,⟨Z1186,Z4481,Z1186,Z1186⟩,⟨Z1935,(R Z5320 u48 48),Z1935,Z1935⟩,⟨(R u53 Z2725 53),Z6061,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z3858,(R Z7480 u80 80),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1340,Z4612,Z1340,Z1340⟩,⟨Z2082,Z5453,Z2082,Z2082⟩,⟨(R u57 Z2921 57),Z6644,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z888 u50 50),Z4186,Z7679,(R Z888 u50 50)⟩,⟨(R Z1472 u61 61),(R Z5081 u48 48),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2268 u48 48),Z5561,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z6967,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41184 ok41184)
