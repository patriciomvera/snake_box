import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s19475 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026915279751708700) (lf 90117) (lf 90117)) (node (lf 91277957943850287122137102) (lf 126450683002964) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 107598678058756990325784612) (lf 1044939579771912254) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3375445)) (node (node (lf 1171471) (lf 1144046255204073500) (lf 1171471) (lf 1171471)) (node (lf 34638307680295) (lf 87970460434446) (lf 34638307680295) (lf 34638307680295)) (lf 1941733) (lf 86870344319004)) (node (node (lf 1302667) (lf 1080958476085542956) (lf 1302667) (lf 1302667)) (node (lf 21475295280) (lf 103364025892884) (lf 21475295280) (lf 21475295280)) (lf 17248755897) (lf 837765197128482862)) (node (node (lf 3288670245) (lf 9372080995515052818484) (lf 3288670245) (lf 3288670245)) (node (lf 114363102445710) (lf 107762877710404) (lf 114363102445710) (lf 114363102445710)) (lf 3178773) (lf 1144027564110495822))) (node (node (node (lf 1155205) (lf 98959670804508) (lf 1155205) (lf 1155205)) (node (lf 8781505959783715651750) (lf 1144052852273938518) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131407143297191) (lf 17181409374) (lf 131407143297191) (lf 131407143297191)) (lf 3318163)) (node (node (lf 3288473615) (lf 6862999530218191224862) (lf 3288473615) (lf 3288473615)) (node (lf 1414197357364863026) (lf 828740403070435342) (lf 1414197357364863026) (lf 1414197357364863026)) (lf 16175194343) (lf 113258623778844)) (node (node (lf 10551960982613777367054) (lf 1080958476085805100) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 126457663250566) (lf 972865490509299734) (lf 126457663250566) (lf 126457663250566)) (lf 1711436585663037532) (lf 927840488345157684)) (node (node (lf 1400875) (lf 139646433132598) (lf 1400875) (lf 1400875)) (node (lf 1712329) (lf 7231916400593078714404) (lf 1712329) (lf 1712329)) (lf 3309861) (lf 126450683002885))) (node (node (node (lf 598057) (lf 138546787041308) (lf 598057) (lf 598057)) (node (lf 132503030849709) (lf 87970326233100) (lf 132503030849709) (lf 132503030849709)) (node (lf 16175145189) (lf 140750776664134) (lf 16175145189) (lf 16175145189)) (lf 3457387)) (node (node (lf 1220629) (lf 8486340030305348829214) (lf 1220629) (lf 1220629)) (node (lf 4228341807) (lf 1044913185855602702) (lf 4228341807) (lf 4228341807)) (lf 132507191877809) (lf 774706006252159006)) (node (node (lf 11476983971) (lf 837765193974366254) (lf 11476983971) (lf 11476983971)) (node (lf 15638012101) (lf 140750106050582) (lf 15638012101) (lf 15638012101)) (lf 140754603065534) (lf 125353251864630)) (node (node (lf 90673421184014633310388236) (lf 8486430117691059191866) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12618104422856315822102) (lf 103365233836070) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 3522869) (lf 1080990361923141637))) (node (node (node (lf 1646761) (lf 125351037141020) (lf 1646761) (lf 1646761)) (node (lf 31339638464533) (lf 1153025967607234572) (lf 31339638464533) (lf 31339638464533)) (lf 109412288176133264657432618) (lf 3375485)) (node (node (lf 1253401) (lf 1144001175227121694) (lf 1253401) (lf 1253401)) (node (lf 69823216607263) (lf 846766899831537684) (lf 69823216607263) (lf 69823216607263)) (lf 811059) (lf 810742499852582956)) (node (node (lf 1368103) (lf 1026919677798301748) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 140748495519780) (lf 1695823) (lf 1695823)) (lf 3383707) (lf 1135009369000722437)) (node (node (lf 130304812884133) (lf 9371972912422530613306) (lf 130304812884133) (lf 130304812884133)) (node (lf 14564335777) (lf 1153030368069730352) (lf 14564335777) (lf 14564335777)) (lf 3440961) (lf 810734797835190300)))) (node (node (node (node (lf 548883) (lf 1144008871808172060) (lf 548883) (lf 548883)) (node (lf 105015240155303) (lf 1144039658134208596) (lf 105015240155303) (lf 105015240155303)) (node (lf 129757943210148) (lf 140750643232836) (lf 129757943210148) (lf 129757943210148)) (lf 3359063)) (node (node (lf 81605370723237347941498886) (lf 774706002963824670) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 93696104730989123407757334) (lf 738668410522861582) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1941677) (lf 95660598853637)) (node (node (lf 51129237020685) (lf 8412553061706957799468) (lf 51129237020685) (lf 51129237020685)) (node (lf 97926681115941660810297348) (lf 855765299369590804) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 17181638840) (lf 95666572001326)) (node (node (lf 7046832169) (lf 1026922976333217846) (lf 7046832169) (lf 7046832169)) (node (lf 1712209) (lf 114359947477072) (lf 1712209) (lf 1712209)) (lf 3162391) (lf 125353251864660))) (node (node (node (lf 122887) (lf 98961818288156) (lf 122887) (lf 122887)) (node (lf 8781505959233624260750) (lf 9372026979807314968678) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130857387475110) (lf 891817186132803646) (lf 130857387475110) (lf 130857387475110)) (lf 3424613)) (node (node (lf 5436219409) (lf 9297969747952281223198) (lf 5436219409) (lf 5436219409)) (node (lf 12685107371) (lf 140750105985038) (lf 12685107371) (lf 12685107371)) (lf 17114718439) (lf 5771591685)) (node (node (lf 105014166282383) (lf 8855464070661142249516) (lf 105014166282383) (lf 105014166282383)) (node (lf 7047028807) (lf 140748227002390) (lf 7047028807) (lf 7047028807)) (lf 140754468831420) (lf 1026919680013271092)) (node (node (lf 11745468587) (lf 138546787303478) (lf 11745468587) (lf 11745468587)) (node (lf 16174948497) (lf 972880884611612708) (lf 16174948497) (lf 16174948497)) (lf 3326247) (lf 138546787303429))) (node (node (node (lf 1253511) (lf 102260353220636) (lf 1253511) (lf 1253511)) (node (lf 1080961229026328744) (lf 738667311011233804) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16175145129) (lf 17180639324) (lf 16175145129) (lf 16175145129)) (lf 3441009)) (node (node (lf 83418980840614172431630340) (lf 927828390294700062) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4228309023) (lf 720658413683654676) (lf 4228309023) (lf 4228309023)) (lf 141303419117745) (lf 927828393717252126)) (node (node (lf 88253503491431971867082756) (lf 9371783754641110941742) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5302214723) (lf 855766398747000854) (lf 5302214723) (lf 5302214723)) (lf 17249067249) (lf 131950455947318)) (node (node (lf 97318390292645) (lf 102260353433658) (lf 97318390292645) (lf 97318390292645)) (node (lf 12691760790363645214744) (lf 1153025969352065062) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3522871) (lf 1144040757645852677))) (node (node (node (lf 9597722763) (lf 139646433132572) (lf 9597722763) (lf 9597722763)) (node (lf 11363716796102272647188) (lf 1153002877996924942) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 15973843114) (lf 3473789)) (node (node (lf 3825410069) (lf 9298194927933650157598) (lf 3825410069) (lf 3825410069)) (node (lf 140200551768223) (lf 846773496901402644) (lf 140200551768223) (lf 140200551768223)) (lf 8389566517) (lf 94566926155820)) (node (node (lf 88859811120685952419553286) (lf 837768492509249588) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535523106831) (lf 855780696961564720) (lf 44535523106831) (lf 44535523106831)) (lf 3260681) (lf 1144016568994218042)) (node (node (lf 8707655931444491223180) (lf 9298239979323086733370) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14497218720) (lf 96763332231216) (lf 14497218720) (lf 14497218720)) (lf 3195205) (lf 1026907583170199580)))) (node (node (node (node (lf 1138823) (lf 927837185984806940) (lf 1138823) (lf 1138823)) (node (lf 131404458762415) (lf 1144046255204073556) (lf 131404458762415) (lf 131404458762415)) (node (lf 1892455) (lf 140750777450566) (lf 1892455) (lf 1892455)) (lf 3490135)) (node (node (lf 113811198828687) (lf 9371720695450234617886) (lf 113811198828687) (lf 113811198828687)) (node (lf 31339772813353) (lf 1153012773601722382) (lf 31339772813353) (lf 31339772813353)) (lf 7584211023) (lf 98964972404764)) (node (node (lf 1279072873654419468) (lf 8412643133699505373228) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1630279) (lf 891794096388620308) (lf 1630279) (lf 1630279)) (lf 1040507) (lf 1080959577006932014)) (node (node (lf 12416524455) (lf 113255335444534) (lf 12416524455) (lf 12416524455)) (node (lf 1513271052884099088) (lf 17181179996) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 3326231) (lf 131948912214021))) (node (node (node (lf 1171591) (lf 1144013269854748700) (lf 1171591) (lf 1171591)) (node (lf 3288719401) (lf 720654015100207116) (lf 3288719401) (lf 3288719401)) (node (lf 62129454243881) (lf 1044939574134669374) (lf 62129454243881) (lf 62129454243881)) (lf 3408231)) (node (node (lf 14026940559) (lf 86867056181278) (lf 14026940559) (lf 14026940559)) (node (lf 139100906021045) (lf 855762000834707470) (lf 139100906021045) (lf 139100906021045)) (lf 17114718383) (lf 126452897726492)) (node (node (lf 855771900802154638) (lf 810743596075876398) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 5973352521) (lf 792716004097916950) (lf 5973352521) (lf 5973352521)) (lf 14093884496544902529086) (lf 1135006070465789957)) (node (node (lf 11745452195) (lf 1144039658134208566) (lf 11745452195) (lf 11745452195)) (node (lf 51132995510293) (lf 891802892347424804) (lf 51132995510293) (lf 51132995510293)) (lf 3522861) (lf 1035953265466703877))) (node (node (node (lf 1253509) (lf 1135009369000722460) (lf 1253509) (lf 1253509)) (node (lf 1080961228892078224) (lf 1153018271025725452) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 1007725) (lf 3359091)) (node (node (lf 98966248267908) (lf 86867190644766) (lf 98966248267908) (lf 98966248267908)) (node (lf 8523341855) (lf 675621314274443284) (lf 8523341855) (lf 8523341855)) (lf 9445818464107209818288) (lf 1035914782559158277)) (node (node (lf 125905692565667) (lf 1144009971320127534) (lf 125905692565667) (lf 125905692565667)) (node (lf 15906513037) (lf 891795195900248086) (lf 15906513037) (lf 15906513037)) (lf 2105597) (lf 139647037456438)) (node (node (lf 103915460059277) (lf 1135009369000935482) (lf 103915460059277) (lf 103915460059277)) (node (lf 1777817) (lf 972880885416919088) (lf 1777817) (lf 1777817)) (lf 3391803) (lf 1135039056553410672))) (node (node (node (lf 11476787339) (lf 138546787303452) (lf 11476787339) (lf 11476787339)) (node (lf 103915996881045) (lf 7305586271203111387150) (lf 103915996881045) (lf 103915996881045)) (lf 7584194605) (lf 3383707)) (node (node (lf 10805780631) (lf 9372080983420424912926) (lf 10805780631) (lf 10805780631)) (node (lf 1144019321196232862) (lf 1153018271562596372) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 8523800679) (lf 1035922479140667397)) (node (node (lf 8486285992611741450374) (lf 927840484922605620) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 52232104501263) (lf 101165807927352) (lf 52232104501263) (lf 52232104501263)) (lf 3244301) (lf 113258758062158)) (node (node (lf 1433647) (lf 1080977167783460942) (lf 1433647) (lf 1433647)) (node (lf 140751985574048) (lf 103366441795640) (lf 140751985574048) (lf 140751985574048)) (lf 3227975) (lf 1144001175226662940)))) (node (node (node (node (lf 106501) (lf 1035923578652311580) (lf 106501) (lf 106501)) (node (lf 131404458746023) (lf 1135033558256894038) (lf 131404458746023) (lf 131404458746023)) (node (lf 108203214782563297027211302) (lf 118759873036376) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3277145)) (node (node (lf 7600842271574581174406) (lf 8855220868584682405918) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 101716906541208) (lf 792711605917188110) (lf 101716906541208) (lf 101716906541208)) (lf 7449927727) (lf 9060139036)) (node (node (lf 52231030431767) (lf 1080958476085788716) (lf 52231030431767) (lf 52231030431767)) (node (lf 127007486189767) (lf 140747421220884) (lf 127007486189767) (lf 127007486189767)) (lf 1711436586065756268) (lf 1144009971790233646)) (node (node (lf 15637749925) (lf 1144027563506122806) (lf 15637749925) (lf 15637749925)) (node (lf 14027448465) (lf 6789149506826970382372) (lf 14027448465) (lf 14027448465)) (lf 3359007) (lf 138547391594580))) (node (node (node (lf 204817) (lf 5771804700) (lf 204817) (lf 204817)) (node (lf 7583703057) (lf 7010438364923710062604) (lf 7583703057) (lf 7583703057)) (node (lf 15638257893) (lf 1153030369411907652) (lf 15638257893) (lf 15638257893)) (lf 3539303)) (node (node (lf 11879587985) (lf 1134993975837900830) (lf 11879587985) (lf 11879587985)) (node (lf 138551150198956) (lf 1153030365788028942) (lf 138551150198956) (lf 138551150198956)) (lf 13577312605488510992464) (lf 138547525812252)) (node (node (lf 1335331) (lf 1080959575597170734) (lf 1335331) (lf 1335331)) (node (lf 14027399367) (lf 891816090379272214) (lf 14027399367) (lf 14027399367)) (lf 141304358887615) (lf 5637586949)) (node (node (lf 1417261) (lf 1135039055815114806) (lf 1417261) (lf 1417261)) (node (lf 52232775720983) (lf 8560081975002093977638) (lf 52232775720983) (lf 52232775720983)) (lf 3457327) (lf 1135032459349426276))) (node (node (node (lf 1384593) (lf 1080977167783411740) (lf 1384593) (lf 1384593)) (node (lf 3959840803) (lf 972880883000999948) (lf 3959840803) (lf 3959840803)) (lf 909387) (lf 3252619)) (node (node (lf 84023517546404981246148614) (lf 1134993975838146590) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638576082975) (lf 87970863087636) (lf 34638576082975) (lf 34638576082975)) (lf 958515) (lf 1134993976576671774)) (node (node (lf 125906229502117) (lf 8855473078959908634670) (lf 125906229502117) (lf 125906229502117)) (node (lf 129756332327052) (lf 140747555438614) (lf 129756332327052) (lf 129756332327052)) (lf 3449251) (lf 1026922978548154426)) (node (node (lf 103915728511117) (lf 1080966172667199546) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232641437727) (lf 855780692398161968) (lf 52232641437727) (lf 52232641437727)) (lf 3522875) (lf 1144052852743716988))) (node (node (node (lf 9887580933094851559428) (lf 1144039658134208540) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103366241058964) (lf 792721504877281294) (lf 103366241058964) (lf 103366241058964)) (lf 16175177957) (lf 3506559)) (node (node (lf 14563877013) (lf 9371756731943835041836) (lf 14563877013) (lf 14563877013)) (node (lf 175926021652528) (lf 882808890990297108) (lf 175926021652528) (lf 175926021652528)) (lf 7986798647) (lf 1135001673023848492)) (node (node (lf 2751782949) (lf 1144013269855010868) (lf 2751782949) (lf 2751782949)) (node (lf 131405666967751) (lf 12617777246) (lf 131405666967751) (lf 131405666967751)) (lf 3211535) (lf 1135020364117164037)) (node (node (lf 34637770711055) (lf 8855473096552094679118) (lf 34637770711055) (lf 34637770711055)) (node (lf 64328477483045) (lf 1044936275599786040) (lf 64328477483045) (lf 64328477483045)) (lf 3178833) (lf 837764092583575580))))) (node (node (node (node (node (lf 155659) (lf 1035922479140667420) (lf 155659) (lf 155659)) (node (lf 97318524510375) (lf 131948912230484) (lf 97318524510375) (lf 97318524510375)) (node (lf 107598678076771388835266596) (lf 140750240579646) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3424597)) (node (node (lf 43433863667727) (lf 1144052852273938460) (lf 43433863667727) (lf 43433863667727)) (node (lf 30239992635415) (lf 87970460450830) (lf 30239992635415) (lf 30239992635415)) (lf 15906676909) (lf 86870478536732)) (node (node (lf 1532063) (lf 1135001672419295276) (lf 1532063) (lf 1532063)) (node (lf 4765294659) (lf 140750106034196) (lf 4765294659) (lf 4765294659)) (lf 15638143161) (lf 927837189676056622)) (node (node (lf 3825541157) (lf 927843783054671926) (lf 3825541157) (lf 3825541157)) (node (lf 1071971074416623758) (lf 140750643003460) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 3195157) (lf 5772050437))) (node (node (node (lf 1220741) (lf 837768490630152220) (lf 1220741) (lf 1220741)) (node (lf 8781442908838841073806) (lf 9298240002412830916708) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130857454854342) (lf 140753059151976) (lf 130857454854342) (lf 130857454854342)) (lf 3514795)) (node (node (lf 5435957263) (lf 7600869293167915466782) (lf 5435957263) (lf 5435957263)) (node (lf 1414197357364863018) (lf 1153022669206519822) (lf 1414197357364863018) (lf 1414197357364863018)) (lf 17114734831) (lf 113258757996572)) (node (node (lf 10805829783) (lf 1135001672419557420) (lf 10805829783) (lf 10805829783)) (node (lf 4899528773) (lf 87970997305366) (lf 4899528773) (lf 4899528773)) (lf 141304224653501) (lf 98961684070405)) (node (node (lf 3154485291) (lf 125351037157430) (lf 3154485291) (lf 3154485291)) (node (lf 1974481) (lf 792723700545093668) (lf 1974481) (lf 1974481)) (lf 3162407) (lf 126452763508822))) (node (node (node (lf 79791760605869320014184452) (lf 139646432886812) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 132503030833321) (lf 140748226920460) (lf 132503030833321) (lf 132503030833321)) (node (lf 132506789388489) (lf 140750776680518) (lf 132506789388489) (lf 132506789388489)) (lf 3285391)) (node (node (lf 46732801187861) (lf 8855274911780210950174) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228341791) (lf 140747018567694) (lf 4228341791) (lf 4228341791)) (lf 132507057660081) (lf 783713205641134110)) (node (node (lf 93469629776035) (lf 8486340039101441851438) (lf 93469629776035) (lf 93469629776035)) (node (lf 14564335817) (lf 7231979443291280621590) (lf 14564335817) (lf 14564335817)) (lf 17114710206) (lf 126450682740741)) (node (node (lf 11068532859376786292748) (lf 8855364999165921312826) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12618104422856248573974) (lf 140750106181670) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3408183) (lf 1080990363466727526))) (node (node (node (lf 7379454317793767374980) (lf 126450682986524) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11363716797751741530148) (lf 1153030365653811212) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 1958125) (lf 3391869)) (node (node (lf 1677910037) (lf 9298185920734395400222) (lf 1677910037) (lf 1677910037)) (node (lf 105015911243935) (lf 7305649324896429572116) (lf 105015911243935) (lf 105015911243935)) (lf 13651140118578578866226) (lf 94566925910060)) (node (node (lf 56628540203047) (lf 1080962874132054068) (lf 56628540203047) (lf 56628540203047)) (node (lf 52232238784587) (lf 91270203293734) (lf 52232238784587) (lf 52232238784587)) (lf 3178761) (lf 1135009369605242938)) (node (node (lf 130304812884109) (lf 8855473085556978401338) (lf 130304812884109) (lf 130304812884109)) (node (lf 17248755873) (lf 936845485825196080) (lf 17248755873) (lf 17248755873)) (lf 3473729) (lf 86865042718748)))) (node (node (node (node (lf 77978150488493595035746308) (lf 810743593928343580) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318524477583) (lf 1080990361923141716) (lf 97318524477583) (lf 97318524477583)) (node (lf 1062977070777794724) (lf 972886383780364358) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3408215)) (node (node (lf 81605370723245044590043142) (lf 8412490003615593103390) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 93696104730988573316399126) (lf 1153011674090078222) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1957999) (lf 95666437472284)) (node (node (lf 156132597465100) (lf 9371783753541599313964) (lf 156132597465100) (lf 156132597465100)) (node (lf 11953940565910847266820) (lf 1153025968144105492) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 15571026104) (lf 1026916381478387758)) (node (node (lf 7046897705) (lf 1035930175722176566) (lf 7046897705) (lf 7046897705)) (node (lf 62127843434513) (lf 118757993971800) (lf 62127843434513) (lf 62127843434513)) (lf 3211543) (lf 126450682986501))) (node (node (node (lf 188423) (lf 1035926877187244060) (lf 188423) (lf 188423)) (node (lf 1450033) (lf 9372081023002843512934) (lf 1450033) (lf 1450033)) (node (lf 1908841) (lf 1153030369009254462) (lf 1908841) (lf 1908841)) (lf 3457381)) (node (node (lf 9731956877) (lf 9371756724247253647390) (lf 9731956877) (lf 9731956877)) (node (lf 12819325099) (lf 7305766415188206534670) (lf 12819325099) (lf 12819325099)) (lf 16040911055) (lf 125351036682245)) (node (node (lf 10671546511) (lf 9298185928430976794668) (lf 10671546511) (lf 10671546511)) (node (lf 5436416069) (lf 846766899965755414) (lf 5436416069) (lf 5436416069)) (lf 16980476092) (lf 1035926877187244037)) (node (node (lf 11611234467) (lf 139646433148982) (lf 11611234467) (lf 11611234467)) (node (lf 51133264076869) (lf 140750106165284) (lf 51133264076869) (lf 51133264076869)) (lf 3375405) (lf 138547391594582))) (node (node (node (lf 1384583) (lf 1026922976333217820) (lf 1384583) (lf 1384583)) (node (lf 8855234388183685070992) (lf 1153011673955860492) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8855486620552901755048) (lf 3457393)) (node (node (lf 98966248267908) (lf 8855364983772758523934) (lf 98966248267908) (lf 98966248267908)) (node (lf 8523341879) (lf 846759203250028564) (lf 8523341879) (lf 8523341879)) (lf 9445818464107210014928) (lf 86870478979102)) (node (node (lf 88255274378863047984037892) (lf 8855364992568851546158) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5302214667) (lf 855766398881218582) (lf 5302214667) (lf 5302214667)) (lf 2105599) (lf 138546787041285)) (node (node (lf 103915728511147) (lf 1026922976333430842) (lf 103915728511147) (lf 103915728511147)) (node (lf 1549287205854838808) (lf 1153029267886997542) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3178809) (lf 1144040758115811430))) (node (node (node (lf 1155211) (lf 125351037157404) (lf 1155211) (lf 1155211)) (node (lf 103916265447589) (lf 720658413281001486) (lf 103916265447589) (lf 103916265447589)) (lf 1941613) (lf 3506557)) (node (node (lf 5972893717) (lf 9371981904228622581790) (lf 5972893717) (lf 5972893717)) (node (lf 105015844126878) (lf 7010555462912068419604) (lf 105015844126878) (lf 105015844126878)) (lf 7852564565) (lf 94563637493767)) (node (node (lf 127004935774371) (lf 8855274923874838855732) (lf 127004935774371) (lf 127004935774371)) (node (lf 52232238784527) (lf 96767761416240) (lf 52232238784527) (lf 52232238784527)) (lf 3293449) (lf 113255335444485)) (node (node (lf 8707709976289488486540) (lf 9372026955618059157562) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 17181638816) (lf 140749300269104) (lf 17181638816) (lf 17181638816)) (lf 3227973) (lf 1035914782559158300)))) (node (node (node (node (lf 1335431) (lf 95663149137948) (lf 1335431) (lf 1335431)) (node (lf 131403519221903) (lf 1144052852273938516) (lf 131403519221903) (lf 131403519221903)) (node (lf 57731273252903) (lf 114361826508880) (lf 57731273252903) (lf 57731273252903)) (lf 3539287)) (node (node (lf 6420178585566483398790) (lf 783713200205316126) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11511025036863824265240) (lf 846773496498749454) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 7584210991) (lf 98965106622492)) (node (node (lf 1302559) (lf 94563772039212) (lf 1302559) (lf 1302559)) (node (lf 56630687948871) (lf 1153030366190682132) (lf 56630687948871) (lf 56630687948871)) (lf 1007675) (lf 1080959577141149742)) (node (node (lf 15637749927) (lf 113255469662262) (lf 15637749927) (lf 15637749927)) (node (lf 1513271052884049936) (lf 127554087092318) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 3391773) (lf 131950321729620))) (node (node (node (lf 1237127) (lf 102258474139676) (lf 1237127) (lf 1237127)) (node (lf 3288719377) (lf 1152999579327774732) (lf 3288719377) (lf 3288719377)) (node (lf 13282128667113555558440) (lf 140750239793214) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3424615)) (node (node (lf 10805715085) (lf 86867190399006) (lf 10805715085) (lf 10805715085)) (node (lf 139100906021037) (lf 1153029266276384782) (lf 139100906021037) (lf 139100906021037)) (lf 16040714415) (lf 131948911755269)) (node (node (lf 10805829785) (lf 837765192095285294) (lf 10805829785) (lf 10805829785)) (node (lf 7047094345) (lf 1153018271696814102) (lf 7047094345) (lf 7047094345)) (lf 14093884496544902398014) (lf 1135006071070359604)) (node (node (lf 12550791339) (lf 1080990361923141686) (lf 12550791339) (lf 12550791339)) (node (lf 12544308436063486509076) (lf 1153030367264423972) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3359023) (lf 1035953267547095140))) (node (node (node (lf 1384581) (lf 1144016568389681180) (lf 1384581) (lf 1384581)) (node (lf 3691421747) (lf 846777894411108364) (lf 3691421747) (lf 3691421747)) (lf 893003) (lf 3391859)) (node (node (lf 47832447049751) (lf 1026907583170641950) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638576148527) (lf 792721505279934484) (lf 34638576148527) (lf 34638576148527)) (lf 9445818464106941382832) (lf 1080950780913909790)) (node (node (lf 125906229436579) (lf 1080959575597432878) (lf 125906229436579) (lf 125906229436579)) (node (lf 15906414733) (lf 936831192174034966) (lf 15906414733) (lf 15906414733)) (lf 2105585) (lf 102260219002885)) (node (node (lf 103915728511141) (lf 1144016568389894202) (lf 103915728511141) (lf 103915728511141)) (node (lf 68725718556701) (lf 103365904924720) (lf 68725718556701) (lf 68725718556701)) (lf 3440955) (lf 1144046255673950320))) (node (node (node (lf 1400971) (lf 139646433148956) (lf 1400971) (lf 1400971)) (node (lf 103366442524836) (lf 675618015605342222) (lf 103366442524836) (lf 103366442524836)) (lf 8389501029) (lf 3408255)) (node (node (lf 12416393367) (lf 783720896786710572) (lf 12416393367) (lf 12416393367)) (node (lf 139650795946142) (lf 846777894947979284) (lf 139650795946142) (lf 139650795946142)) (lf 8523800663) (lf 1035922481221517356)) (node (node (lf 1035920284480454790) (lf 8855364995867386429492) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100949364644900102929465414) (lf 101165807943736) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 3260685) (lf 1026933973664432206)) (node (node (lf 34637904994343) (lf 1144027563506171982) (lf 34637904994343) (lf 34637904994343)) (node (lf 827491) (lf 140750106329144) (lf 827491) (lf 827491)) (lf 3260743) (lf 783720896249823260)))) (node (node (node (node (lf 172037) (lf 1080959575597105180) (lf 172037) (lf 172037)) (node (lf 131403384938639) (lf 1144040757645852758) (lf 131403384938639) (lf 131403384938639)) (node (lf 131407277777095) (lf 140751985410136) (lf 131407277777095) (lf 131407277777095)) (lf 3293529)) (node (node (lf 7600842271574514024582) (lf 9297942726354516951070) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1531963) (lf 792711606051405838) (lf 1531963) (lf 1531963)) (lf 8523735119) (lf 102258473926661)) (node (node (lf 52231030431759) (lf 1144008871808499756) (lf 52231030431759) (lf 52231030431759)) (node (lf 113263121064070) (lf 792721505414152214) (lf 113263121064070) (lf 113263121064070)) (lf 1711436586065756252) (lf 98964972421172)) (node (node (lf 12416589993) (lf 5772050486) (lf 12416589993) (lf 12416589993)) (node (lf 14027448521) (lf 7010510435711887654948) (lf 14027448521) (lf 14027448521)) (lf 3440927) (lf 139646433132549))) (node (node (node (lf 335889) (lf 125351036895260) (lf 335889) (lf 335889)) (node (lf 91882494582086001678942224) (lf 792721504743063564) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16175145191) (lf 936857580318883910) (lf 16175145191) (lf 16175145191)) (lf 3309929)) (node (node (lf 14027071633) (lf 1144001175226859550) (lf 14027071633) (lf 14027071633)) (node (lf 138551150149804) (lf 936826793993306126) (lf 138551150149804) (lf 138551150149804)) (lf 13577312605488510992432) (lf 139646432673797)) (node (node (lf 2617548835) (lf 1135002771930923054) (lf 2617548835) (lf 2617548835)) (node (lf 14564270279) (lf 972880883672088598) (lf 14564270279) (lf 14564270279)) (lf 17181958382) (lf 8926167094)) (node (node (lf 26941055082509) (lf 1144046255204073526) (lf 26941055082509) (lf 26941055082509)) (node (lf 48934106488855) (lf 7231952430489609371686) (lf 48934106488855) (lf 48934106488855)) (lf 3309873) (lf 1135032459483644004))) (node (node (node (lf 1646737) (lf 1135020364117164060) (lf 1646737) (lf 1646737)) (node (lf 3959840787) (lf 103363489005580) (lf 3959840787) (lf 3959840787)) (lf 909355) (lf 3449251)) (node (node (lf 86871620378758) (lf 1144001175227105310) (lf 86871620378758) (lf 86871620378758)) (node (lf 69823216705583) (lf 87970863104020) (lf 69823216705583) (lf 69823216705583)) (lf 974947) (lf 1144001175697211422)) (node (node (lf 6641602578041397330052) (lf 9298194936729743179822) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15839395980) (lf 140747555454998) (lf 15839395980) (lf 15839395980)) (lf 3482023) (lf 1035930177802911802)) (node (node (lf 130304812916909) (lf 1135009369000951866) (lf 130304812916909) (lf 130304812916909)) (node (lf 69825364418591) (lf 1153029268558086192) (lf 69825364418591) (lf 69825364418591)) (lf 3350935) (lf 1144052852877934716))) (node (node (node (lf 11610988683) (lf 1080990361923141660) (lf 11610988683) (lf 11610988683)) (node (lf 31339772796967) (lf 103364831592462) (lf 31339772796967) (lf 31339772796967)) (lf 1974509) (lf 3539327)) (node (node (lf 12416458905) (lf 94563637575724) (lf 12416458905) (lf 12416458905)) (node (lf 21475344440) (lf 936852086518841364) (lf 21475344440) (lf 21475344440)) (lf 7986667575) (lf 1144008872278605868)) (node (node (lf 3288670247) (lf 1080962874132316212) (lf 3288670247) (lf 3288670247)) (node (lf 114912858267791) (lf 17181409440) (lf 114912858267791) (lf 114912858267791)) (lf 3244303) (lf 1135020364721520718)) (node (node (lf 91276186993368266130636814) (lf 9371981930616901648462) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 57731139018789) (lf 972881985733853246) (lf 57731139018789) (lf 57731139018789)) (lf 3211601) (lf 927836086473162780))))) (node (node (node (node (node (lf 286731) (lf 1080958476085461020) (lf 286731) (lf 286731)) (node (lf 105015240155307) (lf 139646433149012) (lf 105015240155307) (lf 105015240155307)) (node (lf 128108474179749) (lf 972885284268736580) (lf 128108474179749) (lf 128108474179749)) (lf 3473749)) (node (node (lf 81604190059559036492267526) (lf 6420241643651337650206) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 34638307581975) (lf 1044923084010487822) (lf 34638307581975) (lf 34638307581975)) (lf 2072813) (lf 94566925828124)) (node (node (lf 1532043) (lf 1144008871808253996) (lf 1532043) (lf 1532043)) (node (lf 1613893) (lf 7969849205141493235732) (lf 1613893) (lf 1613893)) (lf 17181769944) (lf 95663149137925)) (node (node (lf 7046766629) (lf 102260219002934) (lf 7046766629) (lf 7046766629)) (node (lf 130855844044942) (lf 108862389338182) (lf 130855844044942) (lf 130855844044942)) (lf 3277077) (lf 9060401236))) (node (node (node (lf 1351813) (lf 927840484519739420) (lf 1351813) (lf 1351813)) (node (lf 8781505959783715651726) (lf 9372081021903331885156) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130857454854310) (lf 1153029269497610302) (lf 130857454854310) (lf 130857454854310)) (lf 3375461)) (node (node (lf 3288473613) (lf 810734799982854174) (lf 3288473613) (lf 3288473613)) (node (lf 1414197357163462698) (lf 855787292823371790) (lf 1414197357163462698) (lf 1414197357163462698)) (lf 16175194319) (lf 5637373957)) (node (node (lf 10805829775) (lf 1144008871808516140) (lf 10805829775) (lf 10805829775)) (node (lf 5436416071) (lf 87970997321750) (lf 5436416071) (lf 5436416071)) (lf 17181941996) (lf 98964972666932)) (node (node (lf 3959791659) (lf 126450683002934) (lf 3959791659) (lf 3959791659)) (node (lf 1712273) (lf 1153018272636338212) (lf 1712273) (lf 1712273)) (lf 3211559) (lf 131950321729622))) (node (node (node (lf 1106053) (lf 927843783054671900) (lf 1106053) (lf 1106053)) (node (lf 132503030833297) (lf 7305649320498383061004) (lf 132503030833297) (lf 132503030833297)) (node (lf 15638241481) (lf 114355518275664) (lf 15638241481) (lf 15638241481)) (lf 3375473)) (node (node (lf 83417800140907063963435012) (lf 9297996769550045495326) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8523341883) (lf 140747018584078) (lf 8523341883) (lf 8523341883)) (lf 141303419314353) (lf 810734803271188510)) (node (node (lf 1351717) (lf 8855274920576303972398) (lf 1351717) (lf 1351717)) (node (lf 15638077641) (lf 7674701301061115166742) (lf 15638077641) (lf 15638077641)) (lf 17249067261) (lf 126452763508790)) (node (node (lf 11068532857727317475340) (lf 9298086856935755857978) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1777753) (lf 7231979452087373643814) (lf 1777753) (lf 1777753)) (lf 3424567) (lf 1135033558256893957))) (node (node (node (lf 1006739467) (lf 131948912214044) (lf 1006739467) (lf 1006739467)) (node (lf 11363716797751741530132) (lf 720657313769357326) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 1941675) (lf 3416479)) (node (node (lf 3825410071) (lf 9371972897029367824414) (lf 3825410071) (lf 3825410071)) (node (lf 140200551866543) (lf 8560027921910960783380) (lf 140200551866543) (lf 140200551866543)) (lf 8389566565) (lf 837764097616855084)) (node (node (lf 88858040197222780681601030) (lf 1144013269854765108) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535523139599) (lf 140748629737510) (lf 44535523139599) (lf 44535523139599)) (lf 3211529) (lf 1135009369739460666)) (node (node (lf 6936768500368374268044) (lf 9298194943326812946490) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 17248690337) (lf 1153035865627951152) (lf 17248690337) (lf 17248690337)) (lf 3522881) (lf 837756396002066460)))) (node (node (node (node (lf 1138821) (lf 95661135872028) (lf 1138821) (lf 1138821)) (node (lf 131403519221927) (lf 1144040757645852756) (lf 131403519221927) (lf 131403519221927)) (node (lf 127558718357668) (lf 108864268369990) (lf 127558718357668) (lf 127558718357668)) (lf 3424599)) (node (node (lf 96217938927759) (lf 8855211861385427648542) (lf 96217938927759) (lf 96217938927759)) (node (lf 1515577) (lf 846767998940528654) (lf 1515577) (lf 1515577)) (lf 7584211047) (lf 95660598853639)) (node (node (lf 156136825397268) (lf 927836086876094508) (lf 156136825397268) (lf 156136825397268)) (node (lf 15369576645) (lf 7305793440084505690132) (lf 15369576645) (lf 15369576645)) (lf 140753059381432) (lf 1035923578652311557)) (node (node (lf 11342766245) (lf 1080966172666970166) (lf 11342766245) (lf 11342766245)) (node (lf 1513271052884099144) (lf 118757993988184) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 3277079) (lf 126452763508820))) (node (node (node (lf 319495) (lf 1080962874132037660) (lf 319495) (lf 319495)) (node (lf 3288719405) (lf 9372081028500401651824) (lf 3288719405) (lf 3288719405)) (node (lf 62129454243941) (lf 936853182406590526) (lf 62129454243941) (lf 62129454243941)) (lf 3506533)) (node (node (lf 10805715087) (lf 837756396002263070) (lf 10805715087) (lf 10805715087)) (node (lf 104466222637226) (lf 7674701296663068655630) (lf 104466222637226) (lf 104466222637226)) (lf 16040911023) (lf 125353386082332)) (node (node (lf 12819095703) (lf 9371972904725949218860) (lf 12819095703) (lf 12819095703)) (node (lf 5973286981) (lf 7010501420816051503126) (lf 5973286981) (lf 5973286981)) (lf 2089087) (lf 1035926879268028468)) (node (node (lf 12550774955) (lf 1080989262411497526) (lf 12550774955) (lf 12550774955)) (node (lf 51133264076821) (lf 855774095462613028) (lf 51133264076821) (lf 51133264076821)) (lf 3440941) (lf 138547525812310))) (node (node (node (lf 1646727) (lf 1035930175722176540) (lf 1646727) (lf 1646727)) (node (lf 1080961229026328720) (lf 846773496364531724) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 909421) (lf 3482023)) (node (node (lf 10201768068) (lf 9298086841542593069086) (lf 10201768068) (lf 10201768068)) (node (lf 4228243487) (lf 7010438369321756573716) (lf 4228243487) (lf 4228243487)) (lf 9445818464107210014896) (lf 86870478995486)) (node (node (lf 99517145063587) (lf 1026916379263664174) (lf 99517145063587) (lf 99517145063587)) (node (lf 15906513093) (lf 1153025968278323222) (lf 15906513093) (lf 15906513093)) (lf 17249067249) (lf 138547391594550)) (node (node (lf 97318390292621) (lf 1035930175722389562) (lf 97318390292621) (lf 97318390292621)) (node (lf 1549287205720621080) (lf 891803991993270310) (lf 1549287205720621080) (lf 1549287205720621080)) (lf 3309881) (lf 1135039055815114757))) (node (node (node (lf 11476770955) (lf 126450683002908) (lf 11476770955) (lf 11476770955)) (node (lf 103916265447573) (lf 846759202847375374) (lf 103916265447573) (lf 103916265447573)) (lf 7584194661) (lf 3539325)) (node (node (lf 5973155865) (lf 9298239963929923944478) (lf 5973155865) (lf 5973155865)) (node (lf 139650796044462) (lf 7305703368091958116372) (lf 139650796044462) (lf 139650796044462)) (lf 7852564533) (lf 1026915281966759980)) (node (node (lf 127005338427555) (lf 9297996781644673400884) (lf 127005338427555) (lf 127005338427555)) (node (lf 52232104534087) (lf 96767761432624) (lf 52232104534087) (lf 52232104534087)) (lf 3326217) (lf 113258623828046)) (node (node (lf 8707709974640019669132) (lf 9372080998813587701818) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 17181573280) (lf 140749300285488) (lf 17181573280) (lf 17181573280)) (lf 3260741) (lf 1080950779503951900)))) (node (node (node (node (lf 1335435) (lf 95663283355676) (lf 1335435) (lf 1335435)) (node (lf 96218744414351) (lf 1080989262411497558) (lf 96218744414351) (lf 96218744414351)) (node (lf 108203214782563847118798918) (lf 140751448539216) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3178841)) (node (node (lf 7600770206283894702214) (lf 6862972508620426952734) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12416622761) (lf 7305703364793423233038) (lf 12416622761) (lf 12416622761)) (lf 8523735143) (lf 3624108037)) (node (node (lf 34636696838159) (lf 1026915279752036396) (lf 34636696838159) (lf 34636696838159)) (node (lf 98530627489893313900199942) (lf 972858889681436692) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2072701) (lf 1135002771930857477)) (node (node (lf 11879653541) (lf 1080977167783411766) (lf 11879653541) (lf 11879653541)) (node (lf 1712335) (lf 17181179998) (lf 1712335) (lf 1712335)) (lf 3490077) (lf 131950455947348))) (node (node (node (lf 1368199) (lf 113254932594716) (lf 1368199) (lf 1368199)) (node (lf 7583703087) (lf 846758103201513484) (lf 7583703087) (lf 7583703087)) (node (lf 13282160193960348811304) (lf 140750239809598) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3457383)) (node (node (lf 11879456909) (lf 1026907583170396190) (lf 11879456909) (lf 11879456909)) (node (lf 139100905971885) (lf 891790797719519246) (lf 139100905971885) (lf 139100905971885)) (lf 9372026984762097385646) (lf 131950321729564)) (node (node (lf 10805829777) (lf 95663283421230) (lf 10805829777) (lf 10805829777)) (node (lf 7047159881) (lf 7010591492808599076886) (lf 7047159881) (lf 7047159881)) (lf 14093884496544365527102) (lf 1144013270325116980)) (node (node (lf 12550758563) (lf 1135033558256894006) (lf 12550758563) (lf 12550758563)) (node (lf 12544308438262509764628) (lf 846773498109362214) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3408175) (lf 1080989263820882020))) (node (node (node (lf 1646725) (lf 113255335444508) (lf 1646725) (lf 1646725)) (node (lf 3959857203) (lf 855787292689154060) (lf 3959857203) (lf 3959857203)) (lf 892971) (lf 3424627)) (node (node (lf 84022336846697872777953286) (lf 1035914782559600670) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638576148511) (lf 103364831641620) (lf 34638576148511) (lf 34638576148511)) (lf 9445818463007429755056) (lf 1080950781048127518)) (node (node (lf 99517413531813) (lf 1135002771931185198) (lf 99517413531813) (lf 99517413531813)) (node (lf 15839396036) (lf 972859989193064470) (lf 15839396036) (lf 15839396036)) (lf 3195139) (lf 102263641767994)) (node (node (lf 97318390243469) (lf 1026922976333447226) (lf 97318390243469) (lf 97318390243469)) (node (lf 191321265045532) (lf 140750106263600) (lf 191321265045532) (lf 191321265045532)) (lf 3473723) (lf 1144046255808168048))) (node (node (node (lf 1155085) (lf 1080989262411497500) (lf 1155085) (lf 1155085)) (node (lf 103366442524820) (lf 675618015739559950) (lf 103366442524820) (lf 103366442524820)) (lf 7315693613) (lf 3441023)) (node (node (lf 10805780629) (lf 783720898799976492) (lf 10805780629) (lf 10805780629)) (node (lf 4228325425) (lf 8560117993903508357140) (lf 4228325425) (lf 4228325425)) (lf 8523800631) (lf 1080958477495304236)) (node (node (lf 1035923583082487942) (lf 9298086853637220974644) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 100949364644900102929465358) (lf 104466222415934) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3293453) (lf 1035941170838618117)) (node (node (lf 26941189316623) (lf 1080977167783477326) (lf 26941189316623) (lf 26941189316623)) (node (lf 843875) (lf 855785090578890808) (lf 843875) (lf 843875)) (lf 3457359) (lf 810742494416699420)))) (node (node (node (node (lf 303109) (lf 1135002771930857500) (lf 303109) (lf 303109)) (node (lf 131404458745999) (lf 1135039055815114838) (lf 131404458745999) (lf 131404458745999)) (node (lf 131407277777063) (lf 12617236572) (lf 131407277777063) (lf 131407277777063)) (lf 3342681)) (node (node (lf 1187857) (lf 9371729702649489375262) (lf 1187857) (lf 1187857)) (node (lf 34638576115755) (lf 1153018271159943182) (lf 34638576115755) (lf 34638576115755)) (lf 8523735087) (lf 102263641554972)) (node (node (lf 1288081174635470870) (lf 1026915279752052780) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 126457260597382) (lf 103364831658006) (lf 126457260597382) (lf 126457260597382)) (lf 1711436586065690716) (lf 837768495663366196)) (node (node (lf 15637815465) (lf 125351037141046) (lf 15637815465) (lf 15637815465)) (node (lf 16174948559) (lf 1153012775078117412) (lf 16174948559) (lf 16174948559)) (lf 3490079) (lf 139646903238740))) (node (node (node (lf 598033) (lf 126450682740764) (lf 598033) (lf 598033)) (node (lf 97318524526761) (lf 103364831576076) (lf 97318524526761) (lf 97318524526761)) (node (lf 15638257865) (lf 1153035867104346182) (lf 15638257865) (lf 15638257865)) (lf 3342697)) (node (node (lf 14027202705) (lf 7600896314765679738910) (lf 14027202705) (lf 14027202705)) (node (lf 1564735) (lf 1153035863346249742) (lf 1564735) (lf 1564735)) (lf 111225344864161882050265136) (lf 139646903238684)) (node (node (lf 11208532131) (lf 1144009971319881774) (lf 11208532131) (lf 11208532131)) (node (lf 15638012103) (lf 103364160094230) (lf 15638012103) (lf 15638012103)) (lf 140754603065534) (lf 9060384822)) (node (node (lf 11068262641749675245580) (lf 1144052852273938486) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 52232641372183) (lf 8560118003799113007142) (lf 52232641372183) (lf 52232641372183)) (lf 3375413) (lf 1144039658604183652))) (node (node (node (lf 1384601) (lf 1144027563506122780) (lf 1384601) (lf 1384601)) (node (lf 1482805) (lf 103363489021964) (lf 1482805) (lf 1482805)) (lf 811051) (lf 3187075)) (node (node (lf 10201784454) (lf 1080950779504410654) (lf 10201784454) (lf 10201784454)) (node (lf 69823216672815) (lf 140748226986004) (lf 69823216672815) (lf 69823216672815)) (lf 974899) (lf 1144001175831429150)) (node (node (lf 8412490009117514285188) (lf 9298239972726016966702) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15839297676) (lf 792723705108496420) (lf 15839297676) (lf 15839297676)) (lf 3514795) (lf 1080966174076698682)) (node (node (lf 130304007577741) (lf 1144016568389910586) (lf 130304007577741) (lf 130304007577741)) (node (lf 69825364353055) (lf 7674737344151785357360) (lf 69825364353055) (lf 69825364353055)) (lf 3375425) (lf 774706000279355420))) (node (node (node (lf 11611021453) (lf 1135033558256893980) (lf 11611021453) (lf 11611021453)) (node (lf 34638441930791) (lf 855771899660582926) (lf 34638441930791) (lf 34638441930791)) (lf 16175177901) (lf 126452897726469)) (node (node (lf 14563942553) (lf 94563771793452) (lf 14563942553) (lf 14563942553)) (node (lf 21475344432) (lf 972880883537870868) (lf 21475344432) (lf 21475344432)) (lf 17248887001) (lf 810743599364210734)) (node (node (lf 3825541159) (lf 1144013269855027252) (lf 3825541159) (lf 3825541159)) (node (lf 131405666967695) (lf 104464342810686) (lf 131405666967695) (lf 131405666967695)) (lf 3260687) (lf 1135020364855738446)) (node (node (lf 91277957943850287122169894) (lf 9298239990318203011150) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 107598678076773038304280644) (lf 104466221858878) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3244369) (lf 94563637493788))))) (node (node (node (node (node (lf 548875) (lf 1135001672419213340) (lf 548875) (lf 548875)) (node (lf 97318524510351) (lf 1080989262411497556) (lf 97318524510351) (lf 97318524510351)) (node (lf 129757943210180) (lf 107764756742212) (lf 129757943210180) (lf 129757943210180)) (lf 3490133)) (node (node (lf 81605370651179753903570950) (lf 774706000950558750) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 93696104730989123407855654) (lf 140748226936846) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 16980484269) (lf 94567060045852)) (node (node (lf 12483543178) (lf 837764094328520748) (lf 12483543178) (lf 12483543178)) (node (lf 11953868501719538221060) (lf 855765299235373076) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 17181769912) (lf 95666437783598)) (node (node (lf 3825606697) (lf 102260353220662) (lf 3825606697) (lf 3825606697)) (node (lf 130855776862350) (lf 140750777221190) (lf 130855776862350) (lf 130855776862350)) (lf 3293461) (lf 125351037140997))) (node (node (node (lf 1613957) (lf 98961684070428) (lf 1613957) (lf 1613957)) (node (lf 8781505959783715618958) (lf 9298240003512342544486) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 127558852591782) (lf 7674737351848366751806) (lf 127558852591782) (lf 127558852591782)) (lf 3391845)) (node (node (lf 5435957261) (lf 8855247890182446678046) (lf 5435957261) (lf 5435957261)) (node (lf 12819341499) (lf 103363623223310) (lf 12819341499) (lf 12819341499)) (lf 16175194287) (lf 9060384796)) (node (node (lf 12819112095) (lf 8486529189186280128556) (lf 12819112095) (lf 12819112095)) (node (lf 5973286983) (lf 1044923084547358742) (lf 5973286983) (lf 5973286983)) (lf 140754468831420) (lf 98964972683316)) (node (node (lf 3959808043) (lf 131948912230454) (lf 3959808043) (lf 3959808043)) (node (lf 16174948553) (lf 891816091318796324) (lf 16174948553) (lf 16174948553)) (lf 3309863) (lf 131950455947350))) (node (node (node (lf 1187975) (lf 102260219002908) (lf 1187975) (lf 1187975)) (node (lf 797232803100295312) (lf 7969732107153134878732) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16175145161) (lf 140751447769168) (lf 16175145161) (lf 16175145161)) (lf 3408241)) (node (node (lf 83418980732527781374738436) (lf 9371783745845017919518) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228309039) (lf 1153049057485979662) (lf 4228309039) (lf 4228309039)) (lf 132506789224625) (lf 86870344515614)) (node (node (lf 55528894341157) (lf 9297996778346138517550) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638143177) (lf 7969849206241004863510) (lf 15638143177) (lf 15638143177)) (lf 17249067261) (lf 131950321729590)) (node (node (lf 11068532859376786243596) (lf 9371873833230728282170) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 48934106603545) (lf 855775194840023078) (lf 48934106603545) (lf 48934106603545)) (lf 3473719) (lf 1135033558861054054))) (node (node (node (lf 5033287691) (lf 138546787287068) (lf 5033287691) (lf 5033287691)) (node (lf 93091568007182266614972436) (lf 666610816484802574) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 1958059) (lf 3441021)) (node (node (lf 5972893719) (lf 8855473070163815612446) (lf 5972893719) (lf 5972893719)) (node (lf 140200551866527) (lf 1153011674492731412) (lf 140200551866527) (lf 140200551866527)) (lf 8389566549) (lf 94563637493765)) (node (node (lf 88859811084653856798556166) (lf 837768492375031860) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 52232238784583) (lf 103365905481776) (lf 52232238784583) (lf 52232238784583)) (lf 3227913) (lf 1144016568860000314)) (node (node (lf 8707709976289488486564) (lf 9371981919621785370682) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 17181638864) (lf 1153040263674527792) (lf 17181638864) (lf 17181638864)) (lf 3547567) (lf 86867055984668)))) (node (node (node (node (lf 1335429) (lf 837765192095219740) (lf 1335429) (lf 1335429)) (node (lf 105015240155279) (lf 1135039055815114836) (lf 105015240155279) (lf 105015240155279)) (node (lf 129757741613220) (lf 108864268386374) (lf 129757741613220) (lf 129757741613220)) (lf 3473751)) (node (node (lf 113810124972175) (lf 9297933719155262193694) (lf 113810124972175) (lf 113810124972175)) (node (lf 3825655861) (lf 747675609643401230) (lf 3825655861) (lf 3825655861)) (lf 8523751535) (lf 95666571690012)) (node (node (lf 156136825397260) (lf 927836087010312236) (lf 156136825397260) (lf 156136825397260)) (node (lf 125357748953220) (lf 891794096254402580) (lf 125357748953220) (lf 125357748953220)) (lf 1024123) (lf 1035923580733145134)) (node (node (lf 11879653543) (lf 1144016568389681206) (lf 11879653543) (lf 11879653543)) (node (lf 1513254010252492816) (lf 10738188380) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3293463) (lf 126452897726548))) (node (node (node (lf 581639) (lf 1135006070465789980) (lf 581639) (lf 581639)) (node (lf 62125695688749) (lf 81370504986644) (lf 62125695688749) (lf 62125695688749)) (node (lf 62129454243913) (lf 104459913625662) (lf 62129454243913) (lf 62129454243913)) (lf 3359079)) (node (node (lf 11879456911) (lf 927828389891850270) (lf 11879456911) (lf 11879456911)) (node (lf 103916399665325) (lf 855762000700489742) (lf 103916399665325) (lf 103916399665325)) (lf 17114718415) (lf 126450682527749)) (node (node (lf 12819095695) (lf 9372080991117006307372) (lf 12819095695) (lf 12819095695)) (node (lf 7047028805) (lf 747680007824130070) (lf 7047028805) (lf 7047028805)) (lf 14093884496544902529118) (lf 1080962875541815348)) (node (node (lf 11611234443) (lf 1135032458745249846) (lf 11611234443) (lf 11611234443)) (node (lf 48933972254741) (lf 1153025969217847332) (lf 48933972254741) (lf 48933972254741)) (lf 3457325) (lf 139647037456470))) (node (node (node (lf 1187973) (lf 1080966172666970140) (lf 1187973) (lf 1187973)) (node (lf 1080961229026295952) (lf 792710506539778060) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 893027) (lf 3539313)) (node (node (lf 12080816260) (lf 9371873817837565493278) (lf 12080816260) (lf 12080816260)) (node (lf 8523341871) (lf 675621314140225556) (lf 8523341871) (lf 8523341871)) (lf 8892402629997261095088) (lf 1026907585385365534)) (node (node (lf 99517413499043) (lf 1080959575597416494) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027366541) (lf 882787996645490710) (lf 14027366541) (lf 14027366541)) (lf 17249050865) (lf 139646903238710)) (node (node (lf 103915460059301) (lf 1080966172667183162) (lf 103915460059301) (lf 103915460059301)) (node (lf 1777865) (lf 855787295105073200) (lf 1777865) (lf 1777865)) (lf 3359035) (lf 1135039056419192944))) (node (node (node (lf 1171595) (lf 131948912230428) (lf 1171595) (lf 1171595)) (node (lf 101716973625493) (lf 7010438366023221690382) (lf 101716973625493) (lf 101716973625493)) (lf 8389533805) (lf 3359103)) (node (node (lf 10268893333) (lf 9372026940224896368670) (lf 10268893333) (lf 10268893333)) (node (lf 139650796044446) (lf 792714904586289172) (lf 139650796044446) (lf 139650796044446)) (lf 7852433461) (lf 1026915282100977708)) (node (node (lf 783718705347707014) (lf 9371783757939645825076) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 52232104534031) (lf 140749300826160) (lf 52232104534031) (lf 52232104534031)) (lf 3195149) (lf 113258758045774)) (node (node (lf 8707709976289488437388) (lf 113255469711438) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 140751985574048) (lf 1153049059767681072) (lf 140751985574048) (lf 140751985574048)) (lf 3293509) (lf 1134993975837704220)))) (node (node (node (node (lf 89069703970948) (lf 1026916379263352860) (lf 89069703970948) (lf 89069703970948)) (node (lf 105015105872015) (lf 1080990361923141718) (lf 105015105872015) (lf 105015105872015)) (node (lf 108203214782563847118798886) (lf 118759873019992) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211609)) (node (node (lf 7600842263877932630150) (lf 783713202218582046) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416622745) (lf 7674638246268285353998) (lf 12416622745) (lf 12416622745)) (lf 7449927759) (lf 8925921308)) (node (node (lf 52228882882575) (lf 1035922479140995116) (lf 52228882882575) (lf 52228882882575)) (node (lf 98531217785703672605851654) (lf 81370169442324) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 14020088513050675347548) (lf 1135002772535476270)) (node (node (lf 12416524453) (lf 1135020364117164086) (lf 12416524453) (lf 12416524453)) (node (lf 16174948559) (lf 140753058922600) (lf 16174948559) (lf 16174948559)) (lf 3522845) (lf 138546787287045))) (node (node (node (lf 1630343) (lf 5637586972) (lf 1630343) (lf 1630343)) (node (lf 7583703085) (lf 720658413146783756) (lf 7583703085) (lf 7583703085)) (node (lf 132506789404901) (lf 1153049060707205182) (lf 132506789404901) (lf 132506789404901)) (lf 3506535)) (node (node (lf 14026940557) (lf 1080950779504148510) (lf 14026940557) (lf 14026940557)) (node (lf 138551150198964) (lf 891790797853736974) (lf 138551150198964) (lf 138551150198964)) (lf 1974385) (lf 131950455947292)) (node (node (lf 88521290481808) (lf 1026916379263418414) (lf 88521290481808) (lf 88521290481808)) (node (lf 13490512069) (lf 855787293360242710) (lf 13490512069) (lf 13490512069)) (lf 115457101795695841518534718) (lf 102263507337270)) (node (node (lf 12550758539) (lf 1144040757645852726) (lf 12550758539) (lf 12550758539)) (node (lf 52232775721031) (lf 792724800056721446) (lf 52232775721031) (lf 52232775721031)) (lf 3440943) (lf 1135032458745249797))) (node (node (node (lf 1253521) (lf 113255469662236) (lf 1253521) (lf 1253521)) (node (lf 3959873587) (lf 936852085981970444) (lf 3959873587) (lf 3959873587)) (lf 909411) (lf 3539315)) (node (node (lf 84023517438318590189256710) (lf 1080950779504394270) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 69823216705591) (lf 855771900063236116) (lf 69823216705591) (lf 69823216705591)) (lf 974965) (lf 1134993975837704197)) (node (node (lf 125905692598437) (lf 1144009971320143918) (lf 125905692598437) (lf 125905692598437)) (node (lf 13960249484) (lf 82469681070102) (lf 13960249484) (lf 13960249484)) (lf 3416479) (lf 102263641784378)) (node (node (lf 130304007577765) (lf 1035930175722405946) (lf 130304007577765) (lf 130304007577765)) (node (lf 69825364418639) (lf 7969849220534656024624) (lf 69825364418639) (lf 69825364418639)) (lf 3506491) (lf 1144052852273938437))) (node (node (node (lf 80999653353768227677749252) (lf 1135032458745249820) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101167217803412) (lf 1153003977508569102) (lf 101167217803412) (lf 101167217803412)) (lf 8389500973) (lf 3473791)) (node (node (lf 12416393365) (lf 8412499018511429255212) (lf 12416393365) (lf 12416393365)) (node (lf 175926021652528) (lf 855787293226024980) (lf 175926021652528) (lf 175926021652528)) (lf 7986798679) (lf 1135001672419213317)) (node (node (lf 1384489) (lf 9371873829932193398836) (lf 1384489) (lf 1384489)) (node (lf 100949364644899552838074382) (lf 12617777244) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 3162383) (lf 1080977169327194190)) (node (node (lf 34637904994319) (lf 1135020364117229646) (lf 34637904994319) (lf 34637904994319)) (node (lf 1876069) (lf 8560172056890246201400) (lf 1876069) (lf 1876069)) (lf 3490127) (lf 94561624227868)))) (node (node (node (node (lf 565253) (lf 1144009971319816220) (lf 565253) (lf 565253)) (node (lf 7010555477762724118670) (lf 1144046255204073558) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128108608413863) (lf 17181409372) (lf 128108608413863) (lf 128108608413863)) (lf 3195229)) (node (node (lf 1140973581) (lf 810734797969588254) (lf 1140973581) (lf 1140973581)) (node (lf 11585104751532957909034) (lf 7010591488410552565774) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 7449731119) (lf 113254932381701)) (node (node (lf 10551960982613777367054) (lf 1035922479141011500) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1035941177416278150) (lf 855771900197453846) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 14020088513050675347548) (lf 927840488210939956)) (node (node (lf 15637881001) (lf 131948912214070) (lf 15637881001) (lf 15637881001)) (node (lf 132505178595473) (lf 846773497975144484) (lf 132505178595473) (lf 132505178595473)) (lf 3195173) (lf 139647037456468))) (node (node (node (lf 598041) (lf 131948911968284) (lf 598041) (lf 598041)) (node (lf 97318524526737) (lf 855771899526365196) (lf 97318524526737) (lf 97318524526737)) (node (lf 15638257833) (lf 108857960136774) (lf 15638257833) (lf 15638257833)) (lf 3391851)) (node (node (lf 1543675923) (lf 837756397747126302) (lf 1543675923) (lf 1543675923)) (node (lf 4228341815) (lf 78071634558990) (lf 4228341815) (lf 4228341815)) (lf 13577312605488510795824) (lf 139647037456412)) (node (node (lf 11476967587) (lf 837765193840148526) (lf 11476967587) (lf 11476967587)) (node (lf 14564270277) (lf 103364160110614) (lf 14564270277) (lf 14564270277)) (lf 17181958334) (lf 5771804679)) (node (node (lf 11068532859376786292772) (lf 927843783457488954) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12618104422856315822150) (lf 855787294433984550) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 3424565) (lf 1144039658738401380))) (node (node (node (lf 1646745) (lf 5772050460) (lf 1646745) (lf 1646745)) (node (lf 31339638579237) (lf 140750105968652) (lf 31339638579237) (lf 31339638579237)) (lf 614443) (lf 3219847)) (node (node (lf 10604437638) (lf 1134993975838162974) (lf 10604437638) (lf 10604437638)) (node (lf 69823216672799) (lf 6493992585651732906004) (lf 69823216672799) (lf 69823216672799)) (lf 1007667) (lf 783720902088310828)) (node (node (lf 8412526037914533249156) (lf 9372080992216517935150) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 129756332327052) (lf 90170691665956) (lf 129756332327052) (lf 129756332327052)) (lf 3547567) (lf 1080966174210916410)) (node (node (lf 103915460010125) (lf 9298185936127558189114) (lf 103915460010125) (lf 103915460010125)) (node (lf 17248755921) (lf 891809489551409200) (lf 17248755921) (lf 17248755921)) (lf 3408193) (lf 783713199668314140))) (node (node (node (lf 774698310208405636) (lf 1135039055815114780) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 31339772698647) (lf 972865489972428814) (lf 31339772698647) (lf 31339772698647)) (lf 16980484325) (lf 138547525812229)) (node (node (lf 14564139161) (lf 1026915279751790636) (lf 14564139161) (lf 14564139161)) (node (lf 175926021652528) (lf 103364025876500) (lf 175926021652528) (lf 175926021652528)) (lf 17248886969) (lf 95666437537838)) (node (node (lf 7046766631) (lf 9372026952319524274228) (lf 7046766631) (lf 7046766631)) (node (lf 130855844044998) (lf 104464342827070) (lf 130855844044998) (lf 130855844044998)) (lf 3326223) (lf 1144027563976278094)) (node (node (lf 91277957943850287122169870) (lf 9372081009808703979598) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 107598678076773038304280612) (lf 104466221875262) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3342673) (lf 94563771711516))))))
set_option maxRecDepth 524288 in
private def p19475 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d3c38c87bd0f960bb43b382c707e6126427c8163178a2e6c0d383fb1a1a34cc20b42f7808a014c007816f19c633fc01180250e9e1c6439a87cb058e12640b1827904ee0abc14686fb034608b40fe82f71a0a16ca31cc1a1004e3524022800f00a605bc6718d510c710e0e25283829aa313a46a884e90a1e0b3c24e8b9909ea0a3c2988d59989e0bea6a8c70b0dfe1c3c2398d4d859618325ccc7410e8a11cc3064639808a014c007816f19c6009c6a48cff00a209740298299008a003c0b7874f0e321ef43e582c704a60a3c1f9849909f2058c5cc82870856172420b85e70c71344e0d38d0c8a37143c28d4c55834e3152671c43b1a9932ce21d84a1099930de28c8c259966344a5decc3707f630922fac64d0be9195616782c50e0115862b085ce8c6719b42af82f88c1b143c671851889db051c27641a183421744253860d08761f1c0138d490f721d3427c86f919ee1d8c28982570c52174c32d86550f320fcc27584e28c53069468645d18042009412081a903d113b627683f308ea08b40d183ff037e18a432d85ac8343183421d87c70e2e126421580271a921ee41f98bbd0e9a13e40b184170c6218cc31a86650cb619342e885b70b8e355c39981a11aa21be43d5c22d0f55068638b804f00420094029822b048e07f40d081a703da0abc3b14d5784a60a3c1434d5599621752638cc7109c532fe24c84f902c632fc1004d538ce216ca6a8c021004a07a40d081ad0ec634343a64bbd857a0b3c67887d89777008c01280c305762b825ccc025004e2e645de83fb1775353625084248c1b183467f87d89a9731ac2ee460d8c1a1dec5e5c4a5072e132a5cec3f3004a009c5ce841707f62f2a3d5c1a303f9183630683d70f55183624d85111a9e128425387c70e2e13c416785370cea196c30685051a9635326a7c3a3099535361e287ab09e60efa6a5c3130f55352622084068c5719343154d47892a10522b3c6590ace010a6a2c6290cb6199a6a1c0f300c535066978d2d0a1134fe30a85898cba162269ec3d100c534b607d8d2c8ca7199432984e29a77185c2c1c65f0b0534e619683cc9a6f02fc06b4d3187a20ea40314d2b9a5634c44af45c58cb6171269ac65b0caa138a2bbc65d0aed34ce68b85d49a630b4c4de455b89ee0efc2ad84148adf197c2b74d2f81fa34b605c80629a570b5c16d893a8ad30f3402185690c310e4e02183930ace19642fe4d2984ba0a623dfc7bd0f7e018a693cc4f05f1349607f80629a47129c1124d2181ca03b41e041818302052229ec4b10a790a2e27d828a9a3f196c3064d1d81fe066c05e80629a37179c2ec4d198b8e345e3268634996b144c16b8cb49a2b08b40ff4d138cde173c688c5110a62137414f4d0f98d61982686c513057e32d2663c471198d16e61fa85b89a1713c424a852e8517034c1454d0986261052683c42d0975341633885dc87070e5c1c14d038682018a680c5690085173631085cc8c8311ec26544618c82118267fc4a30a7533f60698b5a99f7143c27985328aaf155c3314cf989ca15862b086610a3133de0d9846899eb02441c24ce599ca1832180c28d060114d6288853499e7126c29a4cf189461502677c2fd19db198c33285de99d7129464f4ce989ea14ca126c2e70a85092612680590491339e24e851109ea0b742984ce58cb619d228bc5110a2e338e6608ce18a2213c424a853088330fd420c452189ce148229ec2e50a79337e0c9818d0811337603a81e899b708241274cd9846e12ea66bc42d082d335665d867499a713cc1eb852e8a5312142944cd18cc619943234ccf989a1912666c489193d332e2478cc98a2214c2663c237097d33162408468998706cc1124cc1996619ba65fc417197b16dc65dc65b0c6532e60d1822f03f918fe31f84608b730c4c20c455b8c6a1934307455987ea122c298866f0cea19dc2b085590ab6191431985b9083207f4100831108aa02041c08389097d32de05a824e996b095c14f452f8a2214ba659c6710cc132c632685b8995f16e43268676995b05bc2568172995700d40b784ad18fd15a63218568883b00d420e820d02e132a6012818d027a057a03fc02103b201fa653c02301ee018a652c41f067a326a210c42108d1328e09e815c99430cdc19c8354993f06b42344c9d895611a2000c00700020ec41834c9b806a0c725aec189030a2d7264cc0350322018a64bc2eb09620bba065c0f7019532566408c93835212242344c9181f604da647c037067a018a646c1df1901322e13780ca99133204643c48903cd32161538106990702cc09b4c81804201fa2cfc65f0b3d31fe0c68035027a05ca63ec209006a063c0ba4c7b8742018a63cc51109ea0b7c29b4c77868a018a63ac44f0a3e31ce33085610b9e194414f845d09c5113e227845509c60a7c638c6550cb6174a637c4b3070d31b6080801698d719c42e74c69845a0bf2633c28f05f531960d282a28bcb19ec17e855f8abe1792631c33f0a093186242852a823b034c08e4c5f8a3a115414f4c5d89d211dc28c4c578a22315c2b0866118a617442ab86730a6614d426b844d0a31314e15084d918a5316e3398c598cca174262bc5110b9e19bc15084dd0a65315612a829e98a70a8c22a85188c7f199431f4c51845a127416782f90a62313e2ee8c4d8ce219ba2aec55d0cf1312e02b805d04a1) (ReplayFast.packedGroup 6 0x139c28d4d9f88aa147a6cec1a908d1366e18983769b3311cc23b89289b2f12c417285429b2b056413c4d938a3e3304299465b8106196a6c8c4e90a3d363e24d8c789b1b034c18983c29b1705642044d8982c607f268cc4f902c614c468c82869b0f0b544f54bbb893e2eea6c2c42b0849360e274851a9b03020c24f81fe8ad715ac330428b84ae0a2a6bdc257054135962e084e29ac306440ba4c55855611a245bcc550aa222da682c3dd1ac122de4cf89b9116e35ec4dd8d651a0a22dc6bd89bb134e139c168851b198233ea6bfc3e507be2e326bec0f101b535ee2a58c549af305646bbc483081d35d6240830e9ae70ac42954d71896611a26b7c2a705dd35b633985570a3d35ae23984e50a3d35a60d682ac9acf03ec0314d6587b6269a6b1c39507d935861688c5c9abf12a429d4d5d88ee0682672cce5078134f621c8d3c9ab7030c0864d3d8846109c23184ad19be34f40b74d51998206826a4c0c31a8f0ed428f86078c0e19aa69ec13d081134de0d08d0f054134ce1e7843d0a0934c60c9816e9a5b030c580495b888a256a684c481061a101a651c06f0125315662a8ca3133e3124682c3d3107d315645b8c55134d33e607980da99ef0b4417d4cf383360a62674c1b30559335e12a82a099a701bc04d4cbf82b209ca65cc4770a3d32ce0378094995b0e541bf4cab896214ea316c6070c59328e4dc8c8b890a149263ac1a70a3e319668782a298bf02c404c4c5587b60f644dd86711329314e05780989777068c2304671895e14ea2acc5110ab1199612e8bba8cbf143c63a455b8a1e317a038c03100e111461fa855a874f0e9c698444f88a2113a32ec50f18a5196e1fa8cbe8cb313dc684455d87ea157232bc51318a919460158d368c9b0fd46a3464b833634b2321c51318c9060600e81808c7b124c65c463b8a2233a2317c0f71915189e0358c848547144c15143fd87e60ff2062c01b018910561fa8414829700740a54149803a0522183c01f060d0c2600f830880ef006403b4079803201e206cc02b01b1035e01580d681ab00ac06a40c980360322042c029010902260148088810f00a4043408b8052022a0b3c02d02cd059601681648617007c1854169805a05a2063c01b018d0c5e0178316862b00bc18a45338a2214ca20bc3f5082d164e33285928c471994313456b8ce215aa304c6710c5d17ce33886088b3319c42cc45ed8c8617b22b9c6430ae515f6321857c8be3190c2f945eb8cb217aa2f3c6590be117262f385c88b83179c2e045b18bce16c22cbc5e70b2d184631186108c0f188c303459d8c4616722cac6230b29118632684608c43193432545bf8cb616fa301c65b0c05176e2ed863c8c3b176c30e45ff8bb617fa30fc6210c7516ee31085ba8b4f18842d345a18c421682005c65f001517a632f861e8b47197c2f4456d8cba168a271c65709c515ae32884e2808715b402145658ad6010a2b1c565008515562b18042801715540054c63891a0fd466b4c5d8a2233ca14fc513053d0a8628982a0854b144c152451f8a1e147a28ec50f0a3914de288853687ff0fcc1ff440187e61002201c3f308050e7e23e839e8c730e5c31c42f788f60bda20ec18f083931460c68caa986f00d4656407f816a01fa616c49b19a52f260c68ca28197008c065416f806a05ba0b8c03502e105ce01a8172863b00dc18e4321806e0c8218dc03706350c7e01b831e82eb00d40ba415d804a0572067c023019d033601180cc812f00c404b409b8062026a06ec03301b9037e01980de813300c404c40938062024a04ac0310129036e01980da81a3008c068415b804a056a0afc02502bd0c3e013830e978b143c62e45f788f235222e8c47d0ba101c6049807108d1157624a841686eb144424d83750a6e15742fb4bbd87b627da5d7c4410a092e7623a8147037d0e7e122839e956313c42798a1892b7318c203466f893a12544ad4663879e34f21f7c3d107dd18e625283848bb32d7c56d826116e516ce51f8ad702122df22b0cab1185a0da4614439f894a0e7c268453187ea126427c8163082d14662878c368843139423981a18a1e1462022c0450ba2129c0138d490c7215840d087590dda06941628741196a17642f3867b19c21ecc21d84251966108c1018420834306842b080450ba218e40138d4908e6139429885b30b9f0b2c16287368b67143c23984e50a32198433885cf004a009c3068baf0b6610ec5de45318ba2143c28c86610ce2173c0138d49057a183429885b38b661bcc314875a8ac3068402285d10c7233fc28780271a921d9c3de86fb0e9e11cc27285610c51195633186650bbe0bea31cc0450c6b129c67b45af8c9a16ba298c4a7087610941048cb286bf2eac581826117e50bde010802707460d7a022c1a1004e352431c82f70c6a14b4022800f00a619540b782ed19c62f245ce849d0a1e16cc27a81630a621ecc337847319f118d617b80271a920114007805302de338c31a82cb059e1bfa31ac04500a6003c0b78635173b1c2c387847309ca183231ac50f0046009431a872d0e8a2e6c27a8277055e0a3462886f28c6b1274011802509e2338433786770ce219342ee8635173a09dc14682fa973b1ca438d816317392e6e011802504f116ce3a084e517310bde17b804500a6003c0b78ce3004e352467f804500a6003c0b78025004e)) (q (ReplayFast.packedGroup 6 0x52e19783fb190206e418585a102953a1e0348dcb1d0b12cc0494e838256159c2598ca28acf04ac65944078056039c2b3415d880e0572740c06100b6091c2538250829705fc1fd813b0295022e1b581170115057e202815e9cff02d47354e7d88c6119c0f34c77833a31da73dc07308d1106e20d837986f20c7a020c13d008139e62528e7788f611a220fc41f060d01c60e380af00e1334611b8d5d19a212fa6c8c2350975089e6c882530ad503d607a8136843f089c233821e83ff124c0ff4e758ce631646bd4e699cd20d5247ac3db11e939ce0a881429aeb0d5c6ba835a9ce319a431584029bdb11b46f64e6f815a32ca47acda711ea167433c4e6d816639ae0358c809cd312246408356973f051c5cf40d5817e0352733c3811b8612ac1c24e658636390c18e4e638212019404f80789cc312042044e5f80ba016409b4e5d827605926e8c3391ba107be6808619079507960f2846503dd396e07e8e3c8bdb04946f1441f8bda0f220b9c41f02e539661a0830e9caf0cf418e4e5581663202729c19f00c50356071858b01a939460c882988af3027c1b585789c9f048c06d44cd888211e42664e4d8a9233c2725c33b0635323e0cc8c8e9c931b7436d8062991301ac6444e47801a00440314e459b860c6c721c4ab0849204e13680ca80db01b4234418d831a204a2b8c01b0ae10c5e1818413062d39060978ca29a6311f46984e3f8156320271ec0210166018a71dc37d08d138e616086569c6f0b140d28d109c6b13d4165828f1a4e3322719c2b50a55081e23c8bca838f081c1098468837b06f422a81c69c6303ac1d68d3b818e34ec1e4458b8b16031a63bc0bd18ed09be06780cd04de03e42854e2f81c6035605f80d48ae334042c280c68ac702ac034809283db009401081ec8a870ba42a140038ace158c2b88583000538b603480969c57163406b4e2981ea0342713c0d71a7e0f222decc6b0b79353e04783849a63091426846918d221a4c0314c9b8d161a3c0314bb58ce60a8662c82a096b70afc3148d4b05f92066015881914ed207e231846504492066017802d15722a4440c841f01e6141a40dc26101a229a240cc02d152200bc55c881901b917b62f686189033017c64d4813827a056a408c0b51901202e0fc8bb4855b06d4156468d885234c42114565891207b21e3ca83164a04545bf4373815a328a17fc1b5002d08ee7058e071a9e207c08187df05a2205427983db0a6619cc2ab8d5d0fe619ec2af86751a3e19dc68b85f50aca206c346868916b611342298ccd0942129440c881110160dcc189881d08320ddc199817f0146204c1df83c704760bfa6a7c565103633fe2a68cfe89ab13d466444d389aa118c2694c2988f6353a5adc6730aae381c0d0481d87ea19622b2c81d103e159417387df102a203406980df1c3e12bc29c881107b22d6a2b2c815103a207c2a18565095e206419088110626040c66987df07b230a455b811516a235f45c24e25895e0932711cd5d19a23362710c54b0a7d387e2a5853a9c3b19a431084b8903b123c704881d08de387427988149c3b382440e8e071bf2386e6a88cc89c33053c6fa4e17890607aa6a6cd510a5d205e68d867b1991202e6a6846f1036202c2208e17102d202e6a6846b08e611dc40b87f308120564405828f1019385e2398d4d9c0e35344064e1585963322709c42d091a3362708c249046e2f52707ccc908b60a7a706c237037d33662388cd89acb098c1298d649c0f381c40b84e51c172074704c5511915381e702881d09ce204a702c47f1c0715442924e018872142a1b9c313185a0f5c33b85f506e537fe6a582f89bfb08dc17c4dfb885608ac25d4df985962032498c39506a91c26210870891eb0b7c08e470988de123c384851d07a624fc0d084d7058a33243398c590cb91c2623787090a3a06841e984d709d224c4157848f11ea08dc4a68103112d253616885e519911c262378df307a606842748931129a1c2438381051bea37de0a980169beb09e413980f781ee03326f9c46f0a3937c60ac848303cd37be6268cc89bdb10b41fe4deb82060bca6f4cccf0a5d362e2418d8a9bcf112402280629bcb0c7464e831a81e703cc06e4de380d202ac6408dcb012637862598c929bbf02b4092813681930ebc05f80c89bbb118c1ac45ef81ea03322d0c5a10bdd059e2098166998b331418745bb81f602b468145658952150a11dc5650b7608ea6edc2cf05820b1c4c74daf80ba36ba6ecc24f033606742864dd7867a0c7a2a0c4b105d215026eac46306b5374e6338ced0b0f11bc2bac4e9034114ae243852a82930d442344041831a05ba01fc03f007a01040a485a10b0e15d4001c0c5000601da6d8cdb1018d37461bd831a9b9f16842c34dcd9b8610e4187457980ca021c03c856f0af1022603280889b9701a405580949a2331346358d1089b7136c2708dc99992371e62d829e84c7094c14782629a07009c681439182f605a21c6c38d007a0e426a4c4e91a9137162788ce119aa19326e1c337063937060d584689b7f04ec0a44dbd88e611dc48e4dbb9982146a6dcc0ad0131162e2c1858a9b6f13bc132c28f04a6030c1324db599da319a6d9c4e7197136c62b985849b5f015c1274dad890e0acc2934dab89ea22da6d4c0c1051a09d26d3c2df0c75369617085329b470b8424e85349b43) (q (ReplayFast.packedGroup 6 0x16fc33486211a2e263c42989dd04ca25bc77d89e107e623e46498de1095a271c4f3842d083523e6244894905da08d42498bfd17b212fc0e581d907123754234434192ee1f6c273846f1dda147c336855f0cd6165433385bf0a960d0417e8237120a0994492810311f2037c76280d31b5336a44bec2a7169125de3ed84e708de3bb428f866d0abe19ac2ca854b068225f4081810d021e030c03a848901be3b844bb497d855e36a24bbc965115625f44bb80d307b22d5a781c2650e9d36a617d8da902193c0645d826511553bfe199838e9dfb0e5467a4efb8906180c2738eef9b16056427f8eee9ddb1f6c2a584e707a60d0677d88531086203c0d988730206037c3f880d306822d2c1ec885d09662c141ca8eed1bc6170e17f83568683040c3f88873054e2cfc1ec885d09662c141ca8eed042e378c1ab83410b853bee237823519de068277ccd0f1ab93b4e27d865e9d7300d401b84289bfb08d417e4b5b85920bea4c0c2cd1b01257e6ae8ced1bf924be17a8b7c876b006c00f83b48817120420548119b16212a3edc5531022152c77c8efd0aa21f6c4978b5b13791f6e2a585511dfa28844088ef90a261f6c4c084ef04aa3ae44af8ed30ba60c045158edd895a324a769c5511df53ae67698d6c8fb7122477c855114421f6c3ec8edd12be06a44de8ef509f6175468b8eb911e231b474a84691bc205840b6848b13fe16e45154eb9822623c45108469096612b408389ff064228ac75c83d906260f945c24edd8fb61f6416081a7046a124c76e88f118da3a540b081fd1aaa3bda65ec151061d0c061fa8cbc8183030418082769dfb15445164efb9dea26f24afc55112bd3be62a889ec9def0b040d382a29deb0afc6bd4ef387ea125c2304edd834e0b0476e4ef1824e04da777c40f04ee0c1406083b49ddb0e546c2c4b306fd18f62498cb10c4218f46c28cd8997b13dc69a441783fa32f420b4eeb996218840fe84bb1b0b05846c24dff834e08d46ff829e964f12a42124a8597262a1408b8b269d2b06ac74a4b5b846e2d6a774c23705f93b9e0d8816d02853b96012802103c93b7676e85df18b20a8a771c3a1061d3b861ca835a9dbf138423048118aa6204276ec2cd05f92c860cd82469023152c4084a7f9642045c53f4b1d971e0eb45c64a7b94f62c7408b8b789db704245bb4ed991da08d444d4ed795022c8c08b8b8e95932b2456d811714c928de5208a31022e28da76ac2af1ad13ab65b68b1b022e29e2582c39507092b5e47488b902c6226a565c3f509f2058c2d0481195ae20442a88acb1bea053c3ed87d91d652b2e4418981019e030c0818a2115aa0f8c6be8afd16020ee45654ad79d5a20442a88883055e260406182a7019e040c5108ad707c635f45828b0907722b32769c28f13793b466d78eba97a30ec457a48118aa228b44088bd104922bac47889bd18963af406e8b1d01a62882767c46306a93b3619f830e9d9712144984ec9892612ea763c43908492f46497823717a137de2408df708112f465b383e30bde2f445e983ad15d13b16477823711212bae1718ce890233ab476282b1145a24bc11b8103054e2bac6258ebd1106041440880cd0b652bae5b485ef15d5010e02185ff071d398621c8e6097af016c02f813695d72f645758b69075a0f8c5eb4ec58aa20aea761c0b71cd53ac65e48221045206547584ec187120d5a75fc6090c893af66258ebb817204da75cc06b06b53ab62a88eac9d6f02f41284eb587020cfc09283e89d67041400b4cdf93760b24477489d913a0b34164893c913b227416388ba82e3337c0b841c388e2070a758c0af04a13ab60818eac9d5f345c20c4ead8a9623c416489bc9d570b441ed8cfa9d5311ec252863906fe38fc748835899eb12cc67a4ea785961352752c47b0c7238fc1ad4ea3834e095c0b185c7850e07f465885c6930b261416282bf134126164e982cb130937ee25682211bf61092750c42b09753a7e27a8c4d18d6332422d8d0c9d3b11ec62a4e9b88e613941ff44db8926136a74cc48906b93a5e0d9816d1d2b053c0a14c7b874a31ea749c48f046e38d25cec22d03462e72746c1a70842343c6864e8b8342198463582c509ea343422d8e1a9c8b198422d8e8a9bcf06a423e84689a0f08d46834ceb88fa33aa32bc49d046a179429a45b1834608bc5e28b9d0b6219b22bac5751a1e195a6e6c42d0a6136462238de69aa311bc6a84d3b88de34ea20fc32d083d0bfe19b8cc4836f06dc17f481789ea205a668c46f19a1136e2378d9088af115c26d465984ae3a3226ac48f09a90c5e19783168b870cdc72245bb833e16ea064c0e70191059e0bf816686830d046e6441b892e19620ccc0b50b85057e0cc815e867b0cf420d4e8781f203320b9c19302e536fe0bc8dbe903b125c40e4089813e02226d9c3d31b6536662378d989b1f0f746c7455d89e21572328c0e30ca11936278864c8c5f008c317480f8476203a055c0ab1d0d38fe0348e3e903300a440c4e91866e0c3a716c0ab1c593a3e19b831a98a304f46284cb5866e0c7a5e4c0251791205e16b881719693a360d282d7053d35b611a8e8c8c6708d431985869aa335b426a4d3b9aa21352075c0eb1a753a361608dff1c713a2e635829e8a4f0ad42934e89889a11546e44d25833634922e1c19503aa09422d0c6530b860a1a185ce61061d) (ReplayFast.packedGroup 6 0x133623c8441099a2ebc4ad84cb1a3a141a729c0b904a125362478237129931761ee8c5c93c70d14729412d9c1204b24a1c54f1915195e1678656825b04b44f2439b811a2732096c94313ce152c4a189e713ae14fc33889cd109a04b41e98b59064231241de8c408123024467a8c6f07360c724a1c9cd09ce275c279884d07a6278c62483d711ca250a4f1c9cd09ce275c279855313c6123c2378e1b1a9a0b3c1eb89429e0b0adc57f465384a613bc3294ef9846a068c0e149439df2250a77dc4f51c293be677e89c0810b0b44429406580ca0212777cc4b049202e473f8ebb04a23754092818f04513b8e0468c8a8c830e5c25286409dbf06cc6b84571817e15c2769cef90c51343662c85571a1a11540d04ec589ce138a045c0a3011510de23c84369bcf13cc6f3441989e210621acc47b06b116ee01885ba8a8f151c762455989e21562113c4e9044d3b265c78adb02122902143c257050e344a762c52508c614ea757c38906b53aa629d8c970a7d3a9624182b888ff11fc22c422182da0882713c09118dd385e24684b89c1f069c14f4437894210da706c0e71c4d1186289849d034e11826fdc25b129d149e2438526992b01b464a4973893625ca6f3c49b07ae14da4b7c25705ae25ba0e4c1c903ae11a26e4c3a309a536a61d183ec9b0706b470b4c6598ca138a63ac3d318e935467448e1a9a7712cc2a141c1834608bc0e0464d891e34ea307c46f0a3d174e0d28816850f058c2e985c5050d170e757860e8b7b06c42e1434b87a60d2a1b6c3d3021d0d2e2478d5086930e5c754429d8b7a09a212dc2db093a069c6e4425987a6360a0bfc46703d5002e24a83f505b6345c14e825b04b211841a5834906da002c20c864d0b4a05fc0b24419892a10626cec46d08c1362622c80629ab702b404a4cdf835235c2654cca9044533761628c5698e738dc2d546439a1e190a5bbc1a3045a36224f0c2cf12c926de62d8ef488af144422b496f9d123a2a4b2c49d1991242e247846f1c3523ae6f7866089c70f4c28d445d8ba6117222bc45709c634d468d845d8cea383a22bc45d08ad239624e82cf1b76332244ecc1b18120ebc581481f88ee386a3edc4a71bcd1d462588c928dbb308455481171681133e1cb8ea4886f10dc2674359872e0d622e0c2e519d1150e2438d9c89c308d4764445f846a124c25f4459804e0094207444f8962150a046c55301190d062e0866c8183129c179408d811a152c06089eb0fb6139c50f8123137509961ad8ee306b9048e28782bf04ae13ec2278c730341043e12b84e71da503063ed84e7011a152c44083d30a3619b42af866b0b2a199c2df89bb04ca25fc0818cdf143e26ec47780d301be36a2046c7db0a96139c237808d034219843358c6b0b2a043c36e80c0821f1f6c273846f011a06843308c6b0246117c686810f0cd2345c28a854b06820b04270845908be0a6c3a78751127a3bf463689ab13320a9426e881f05723a540b0816d0b7226da40fcc1d06c60db46098c0d07420c6a1a0c7db09ce11bc04681a10cc231ac091845f0545048e3ed84e708de02340d0866b0b2a152c09183410dbb0afc421896507a6356a1a0c08d0fb6048c23784e703421984635854b0181048e046810f0a960d0415f87db0a1e11bc27381a10cd2198463581230cce24f477e89ab1332124436e8edf05491b760d2829d120a0c0464984ad136d0d0604687db09ce11bc0d086690cc231ac336855f0a96043c774834109c2199c3018d171dea34dc3a78751120a137436e89b118da3a540b0816d18c626da36ec4831ddd0d063ed854b011a139c23781a10cc231ac287866902460d02270c3d309c1048e16081a70926048c230410f811a152c08787db09ce11bc0d0866118d63bd445d410f811a1f6c16184e708de06843308c6b0cda157c6fe866b0b2a0a6c2a582ef068234dc12b884307a63ba4482810f16fa324c03a83e51ba9138677a884286833bd449e430189ce143c180412388ba138414f40c19dea335c4b2408d8182152c3ed84e70a2a0d043b387690dba376c4a48853131e11bc1e9851f0cce16fc132896f020202344e38cf501220f941cd8c6f063a2ddc00b816d1d2a0ae2046c4e710a6263c23783d30a3e199c2df826512de1244080846f0a3e19ac2ca86690c42345c15e87670ed2376c4a48853131e145400b81b1011a048c09580dd07d20e2466884bf121608ac0a7881f19ba043a046c1b10922277427d88e5113a04d4046813091cb05840b685b913cd227674a814312160ae40a6823704a22f4a36ec0c10682152c46382c9131d04362158f0081830d043ed854b113a06cc15e846f09ce040c0828f0507a6147c33486670cd619b42d786210b7e16542af8efb1daa3b144f080c10dba1244467839502191b7636e86db097610ac6fb88e5002e384c47585c382da37ea086c4b3070a0dfc71f85c281830af4164874f0ea2043408780c100ea0514706845b097e005c1c481531baa3ac277dcf051df60b246ad89649e0b1fc41648842913b040c44e4f01851a142a77dcf010fe103761e880dc9ddb0bfc1bf49e193c22242762c2371d8a2786164890492ef2df447cc2a716ed106e0698b3c86831f6c2a584e71dda0d0420d85151216257c1468237131e0a3c4b782b917a609d462580cc8837152c1a087db09ce11bc776851f0cce)))) (q (q (ReplayFast.packedGroup 6 0x1ef66cb81068d7b382435e474f890e380a35ec74f0d791e7624481e88e9f1d3c3ce87d907a61cd46d086670b7e13bc781474f8f3a02343a7879d19161f6427387cb0f7a11cc65f86fb1b121d9c62182571a6d32fe273874f1da632fc3b34b9b85622e6a65fc25d197e0a3427381030d7a273436d4ea586260efa751c75908fe1d8a738c74108fe1d3270cc2b303d936261578b9a8f970094013847f0bee39843ec87d30f961164206848d090610ac71186fa9a07120422c4b3d8042009c59e41ed8352121c0f647718ee21b341eb86c88ee30f6c1ee87708887340c6bc825108f2110c6c443af85a20b0c4a440d5875e0352194c3291a0102be0578e189c9f067c6814ca790be218c18988548ae7067c65340778ae601da723c0bb026d15c607185709c8302cc07e813681e303c47274e19841e39022bdc0fb1de1101e203857a9c0b03ec75d4dbd83b20922499c2cb126536ae2f28ce09aaf00c401a82289a2b0b2415f88c69a170f4c4d04cbf9a961cd2647c2a7056d018627c849905a63a8a02fc05f00c20a62623c47309ca39c46b54c4583363ada621c2bf0ecd30f67238c80848f014c0278246980f023450949fb891a12444fd4a4394862b72590c0b9164110666858cd50831290e0848a429783030c0a38ae695ff118c1c24acf890610e42044abd845a08dc3884447888e11240314a2f988a2afc1b48c3e945b0e541c0497d957a0dc461e4977988e310c1b48ac492d710e421348e589523ae2369cb9308262e121a0c43b084509a61a082688bcf0094647441b834634521c6c4f50596355a17fc2cf197d06de20d82ff036e0c5c7048a1d07b6040c4764317945a3b8c5084221859633820dbc96b08360bfc4be87a50da6301c0828221062e06dc1ca85e7071a0abc4f345e786ae3754776438d872a378c7358b050702016c255831c862f0f6c3f688a711ae030c06783d309ce13cc2878a2f0a36199c69a8253116d088617f896b11ba21bc50183d30442033c4bd80c315fe0a9c5838119159e35f456c422192d6106c17f897d0f4a1b4c6038105002e06dc50184e710de0f4c46e8361072a36ac18b82a7055e248416888e5103e11dc28b897712a6122c50b8eef04410c5e00b8a0309ce21bc1e98df513ce304c0a2813d02a624841c68bc11b7a285465c85fd0cd2179c31583ff080610ac18283171cd2303402d8e648f4b1e941ed83d711951e9646e83dd13e91b4e36983db0f49301e36a83db0f4d25f6508888107a625f445b4b3d872a0d5a4beca1f11de0b2406980df12fa2cf24b5c10305ff106c4f582ff13860f5c4ec42ff980e27a420d89eb139e27641ed88c3109e0f4c17f896b019e030c782475f891224c217fc9e90ebe1d7463682ff02a637d4752815313b213cc75a8e05081d0bfe4f4875f0eba31b408089d909e60bfc75a8e1912613ad64e7884f07a6139c0d58d7111ca251217fc46508c60e541cc837f05fe39a2603c41b13d627641ed83d71186301c4e14e199d220e547708e3f070138161ca8ee11c7e399a603ce051d963a4418783951d69106e2a58e2108360b9c1748945131a357c09681630a8e27a460389c3109e386431885571d8a273a70ccf1513b1301e710841b05ce301a20dc41b1186301c4e183d913b1301e60389ce8837168420d4c07909a19c22d0c54b0ce1106e710841b0b42301c1ec85471439301e2a388ec8b43388460382e511320af415385a111b9279e70c80168b4322dc27d87ed0a1e152c46b8d5f13ce0f4c1fa81630b42229c6fa8c7f1781301e71082e5054e334c06f854b0db9106e42c854713fa0a9c20d83d313e1106e46588b701be106c4fa445b82c63c543188c591a2508066038aff075e305a0fdc20108b607ea2d0c25309de0a3c2d041fd893207f278dc49d0a310a2e16a828a870f12bc1c34f1989ae332229bc4f307b614da78bc4d903413c5627b85b89a1f343c7624e4589e6115a143c4f9050d36761f98d9c9bdf13947454dc7858a146628c8def09b2371a6f7ccc909ae14626cac2d709a9355623781a0854b136415241fd85a6344c0b18d5503f90646020816f032209ca676c06d00fd32fe24e8c6919da177426b8dee8b73125c2dc4633858e18ca07bc2af1b2a03dc65f4d51893a0b3c29b4d4f9d12354472281a09a970094011827687330e646a74885846e22124f3c52d13ce239a602cafd07623012643c1ad055e321a5adc6291a962d6a676cd5d19da31a25ddc3f317753c4e23d83a306a931d616c8c74974b2f6c1fd8ba49cdf04947374f11858a386a787cc4d19cd3c3616588b0977711d45dd4f0b894212b44ae463b859618ea660ccc10a69147e1e9851e8b87170c1e14f0989ba34da783c48f0a69385e11781fe9b7710b440e4d9f885a385a68ec235058233f66778420984b31642ab8d9f0545190e3218db292df13d44b749e7811a357a4f2c3d311c9275e24e81a705b6309476249cd87a6146c6768b5a938311ec31a498b85ce14fa460c6690c42136a426c52d0119017602f805d08961432266c44109a50e6e25184cc825b04b470489e4825b2734273812d1182275c4c5839b109a0f4c6dd8eaa9317275c09688c11316279c1ed89cd18920f4c426498b93ae04b4460898b07b219c44e0498b93ae04b446080df19fa262a297c48f07b613cc2974baf86760c724adc06f020d) (ReplayFast.packedGroup 6 0x1b0475a86f30bee1be427684588bef051c027805305ee093c75a85f70d691bce460858688ff051c17b86c70d823ad438b87110e0613a42488e2308fe1b7a374c75b085a1d62371c37117b91b862a58d5e8d8f1684362c34b0d82051c38c8eb50fb20bdc3e985870cc231ac71c87670cd2188426d842b0b5e0144027805300aa102c2fb87bf173a1bea360c1470dfa1b141a587350d821c6c029800f02de12bc17b872f046a3ad43998e250e3a34740fe87291d8e1cb2360c71f001a013c0a3809705ee1cbc37e823500a6093c1a5873500aa1b0454e8d5f17da0dc418f8be08d8b0bdc39781470dfa08d40278053049e003404986c50d8e1c7c0418a9b07b21c9a363c34b0e6a19c4360c34b011a1c9235ac2b71dc90a1e15f82868d17051c55e82350dbd1a160b78b2683fb069c0fe460d82c63c521a5ceb50695138e23682cf093a341c6678ce088b3340c3dc4359804a009c22c840d08d63a821a5c34b06b21f3c2718235059e0bf42ee8f0f0e990d6627182cf0c1a08b41ac85e513c11836271849d06963ad437c847d0c1a069c40b874c8c1b138c24e834b004200943b181ad1b1207a4399822b1d95138e0a3834b1d6a1c5a205c025004e102a1a5c60d0d82138c0a386850e0e1c0437f82d706961a2a342c60d09c611bc34285cf0e6d1a1635a84e28c1b1b0427184b70bee1a1430686e30d6b08d435a46c189ce139468187888c1b138c342822f034611bc2478021004e1ad41678d5d19a2183433483890e8a377477546b589c611bc2478021004e339c33b86211d8212fa342c4e3096e17dc24781470e0e1bfc36f84e709ea0b2c40f466589ce0d2a2fbc147009e00840128053091206b412781e88b9f0b6c2e745d18aae3552271c2f709c50d66010802706b213cc278805506361e8c1a0c4a10681173e0d38f1a89c7138c3c9454f851a352a271c54f09c6139c0a386ff059e014c007816f004e17dc6718b988a9f1d1c271c14705ee1c442738ce70ce6155c27186b4890f009c2fb8ce30f65097e273896e83db340c3da41478dd21ef42888027028e097c2e88d791b1207b42a7874d0f9e1ee43b184f51d4e0fcc2758257090d153e0a3825f1b12174437487bd09ce32fc2a7875d1d161d1a2a7c25f028e1ef46c485cf0dd210ec3308c4d1d4e338476e87448877139c6aa41ed84be051c15a81ec84bf097c0a386e90f7a199427584e71ce210ec7518b9b0e76352c146869688771ef473882cb0ba63a7c247849b092a191439d8bc5090a1dcc3da87b30a9e10ec5e546658f7a097c0a38d4b051a19943428697059613d401080271d6a1f3c1ac877b093635646644697859608dc6938ea68d0b3ad43a64665828e1ef46ae866d0abe19946a5828d0d0a1cdc0818cf70d8d1a160a38d4b051a1ef416282fa8ccb1ef427a82cb1da619346ae8661189a14cc17b81b684bf051c3de86e31d6a1be437484e712de1b946a5828d0d0a040c4e686c0828f0bdc0a3825f0f7a11fc37086f50b0e19846268ea70dc511fe01080271d310e3624784ba84bf051c12f86e10e9e1cca12fc25f028e0e3476e86f8871b1d3c0a3847f0dea051c374838d09d60fcc3de85110dc613d416582531996121e69a867484bf051c23f838d07ee014c02a844b04be1bcc3a787c684bf051c3de8021004a097c37087330352121c70c81e90e3a08ac1628daa84bf19943de84f1028e11fc374838d09d6097c3b182c504aa115a12fc7bd092a13c40a386e9071a13ac1f9805100420094029829904be10b437a87470352121c3c681e884bf1ef42888023004a1a5c5728af5051e097c69a8737058a117234bc6e9004e030c3b6828f0d2d1db65fc83b117ed19960a3847f071a1ba40288023004e014c14d82990eda386461b86650dc51db601180270f9e1d34332c42d051e2fe45e88bf688ff17444a186f8828f0e3423f876d0cca051c37484eb07e62b7c34b4665828e06e43748023004a2f042a7866495bf1ef42888ade8edb11fc1c681470eda1ba427583f30f7a14443a38adf89ea35923b6c1b90dd2013c0118025004e014c25b823704a22e8456f83b1174511fe23f8eb50e6511fe1c684750dd213ac3de8021004e11fc397871b09ea0b2c70d849b06b21c7a23fc6e909d635743308c4d0f7a3a9c38d438d8dd21ef40128027071a1ca423f85f7081a1db4399872f08561b84273848f1c450e363de8021004a0e3468186ed1c0606a42478d770f72121c0f4822b1c6a1d026bbc7bd1dc2161a1c6c7bd071a35dc23f873b1d261d326bbc38d1d6a1ee25e2c7bd004a009c23f840d0e7610ac3cc438d804a009c1c68481081d0e361c687bd0f6a3a4c3a0438d804e17dc1c687408f33123c66c476d804a009c6bb438d8f7a0b2c23b8bc509d2199c30685c50f660e340b08ce28e77009c3dc85f70f9d15c601585708dd31db43de8025004e1cec3c485f70f261034207842b09061ba42478cd9199e3a9a3b6c76d1c1210843cc478d845638d23b6c661189a1ef439d84f51c2a1ef4245848f093612543c9876d0f1a338c21d8553073a134c10583849dc319846268ea70e81380e70186ec9d9738d43a64eb5890a0084013835c986f1d7470c86f4844b089461b821e823b0b2408e4e038ba21ed265fc46b08e611bc22c87b48f7b1ef435e4c4389ce048a3dec44f001a1ef23e5c4b11c3d)) (q (ReplayFast.packedGroup 6 0xb4c68c444381de1de41658442876b0b241da87150f961f5c221cdc506261ea21dac2c9046a196a131c49506260f5c228424b87b6034c6728262816b02d41254301803a007c00d8ae3080a2c3216ec31307b22ada14ec01d003e30e42028bb285070e541aa8dc3072a358c1ad85ed1459081e220820684d3347c18082830785064e16e819284c70f6c63c41c1803e006c1e283b281df03bc70487c481df03bc3788477095d03be077812d045e1ec407b872b09d21abc3c58ec507a6042e30383b481df198c11787b101de1c34085872b1b1610ac0ac84830582069c0e08775093e006400e82630cd219843108d1109b61f243e083a30a9a128c2688bab19da292a131c22f0f6205646aa80210f81042e00e801b09d238e412a829c81df007400d810b025a03bc39584e904aa09a42ca40ef8fb6042c096822f0f6207046bc8cb501de056424181a90f82098c0f4807d03821dd42488c9509621f243c582c509ce1e841eb848c84c705646c5867d003200740ce81d9047e2924522850d148e0edc3d040ef82b2362c0d4867d003a006c6f8819d047e110c5708ba70a1a03bc5d48b2b07761e82117c47308423514117410b83821dd400c801b04c61cac1578aeb0b821b443e48d050ce6164c08586ae84c7007427485950cce16fc13187428b2b13a46aa87db0f8107162448dc10be1070600c801b038a1abc0e085d7088f165408841c183821f0425284af08ee1bc4649870d19d6111c09644af8f16139c0e2801f0036351a0e2c1c50f1508be00e801f09ca100a0e2c3d30d5d07060e0812d08de07143788de10e1a1e2c2738d550cc231ac22341c5803200740d281c50b5616bc6358669045d07060e086690cc635520e0c6630b5e18ac237801f003a100c3d884811dbe1c340e086f1193e12bc3e4874305ba19320e0c019003a0702331c4e70f15111e6898742801b0034223464b801a279a1cdc00d073517de0068df68be3003463645b1801a31ea2bec00d1d6515560068d248a9f003463b450d801a198a276c00d1a81137e006864a874f00341d344c7801a326200bc00d002d018e00680628327058c0c941bb94be06ec5d540c1894603020c9cf1519aa379a0bac1751ac2064c28643ef82660fba246ccc11aa9121e2738c64845f11dc117447f89ce31d21acc46d06b1103e2398dee881b0b2c68a40c581c6031204ac0b1012905e60bc8e5c80cb027c0324373824a0dca005c4df0015089e287822686b31234683434b925e2daa1a3c3d31a910c560068347033a34ba062c0bf018906fe08b80e3017e0ef40df8e2a85ef2d441b48b52854b00dc0188b8915060da45c2424d9d1e0c6c19c833b19420d5c1f484891cd9091e1ca8cad070202ac6ea422f834a0a940d041ed801a278a0dfc57d0be2021c0038314831b11b423789ae828f006404f8554812b0dec04a40d7801a1414284819f1acd024e0068c77098e312a03dc0bb01e901560fb81f5178d014e54c8a8f03e62aba028c471034608bc0df404f891206bc03d81e8808b039c06b40278aa63722012c00d00c634940ce8506804712b4763818d1cc1008623c84410811003e00680331a85003600681ed028e0094013800f0e021bfc010870b081e10346bc8479008a1b7c3888629087217543878621091a0d62010c00d028e003c38086ff04ae0084126847309ca34da010c00d028e003c38082bf0dfd003e17b824d03da009c0078021046a01143a38d791d1a1ed2010c2c1049a32fc0278421034213642738e0f0baa18843c9878909260d62007c00f001a09340f680270dca1d7439b8d79046a0b1c67e8758801f003400782c1058e1cda007cd03028e0934010800d001e014c011875909ca05bc17b875d0926388c2158b270dd1008e681822d049a051c00780530046013c21087b502de1d040fe8486809f07b4336855f0a9e0be2011c24d03da008c2a7895e8047340c12684e709ca1e22010c34b0d79003659e8103069600843bf800d009e051c04b81ed0e32008c0128279055e1bec116824700a21b6c09b847e808b051c55e868b0de900860f68023004a09e41578021028e015436f80451579015601081ed0046009413c82af046a08b437a82a71c99008608185a103da013c0288023004a09e409b8147055e091c010845900a207b40278023004a09e409b800d028e024c157824700a6015464d86810d4211fe0418a7888b328ec569810916d5102e2a5898a849b3ad41a587d91a0609343e7804588f63ad42a48044849b3ad40a38717046a12dc0a3804f00a6093c75a834b0fb21ee425b8147001e014c02a824d089612a43468eb506961f64205845909fe19c222ccd4b03d9102e02a831a849b3ad43a68053028e003c0b7871706961f6459387c7085a058c5dc41ed9d6a051c007805305ee1b140f6842b049a1f3c20587b9085a1a143e3424d83da10ac0a3804f00a60bdc12786c5004a009c20585f7049a1bd436f86ed046a1162126c1ed0856102c0a3804f00a60bdc12786c5004a009c126870b157a11662a58ba4849b07b4215840b0d8211641178493034613a436286c70042009c2c38cd10cd219842d88389196231ac3b98ddd130238e4367824d0eb111662fb81ed0856102c0a3804f00a60bdc12786c11d6a00943da8abd05762e7a0f6c2f70d8211fc22c85f70dea13b40f6445988fe) (q (ReplayFast.packedGroup 6 0x7e60fc8bb688a300ac22841e1867e0c2a0e7c1e1039e327202ac05500a507760e681dd08d105fe231817e8a9328f476d8ad483c7078c0e884688a4f0cec18f451d89120d6a28ccb6d05ea2dfa269c40d115a0b1445d44cb891e27ea257c46f1c3a161a228c02f08a1129e5b48b6d02322c6a0a3c235110902260a385770111128e015802914d5127e13f829288eb29e404f8a3a829b053413b4195832a066c13b427998fe09e2223c035088d11460148a70889302840528a3081b302fc06c4447802e04f413c4329805e0ca2125c4f3049506fe1928367037d11064bb836b06ce2ae220ec5410ffe107440187f70ff2116c3f941bb83762f5220ec6710ff510262a28526880713cc41c42d988060b6416a880c88071f7c16987e2853f069423b8f17053d0e6e2a4839a87ff0fac1f381ed81f602ec0f643cb834a146203cc19503a60942000c32b014e0e3c2fe85fb0bd615bc00080788007006c00140ff816200c407f81ec839304f420e840503922f221dacd2105f50ece27d8d8c875313d427884f313490e7e247897286eb020c1ba428389d60ffa138c2d7104107ee23284631aad026e04d892d04e22424081888b123a0f6c1cf892b03f60aac14186770bea0ecc235844d08a6366462a8e791382128448883a911ed0ece1d98801073e24ac1e98914876709c448481031116026c496891d07b60a0c3398557073e1474495428381360a0c49643a98106366c49343a78ce6155c7624271874e07ec15e827111fd0e9e495891509ce026c496896f11fd0c06274896e83f723fc0fd830112510e7e0fd894312510c06180809b125a0b2c27a8801013624b43778943125624541378495093a249c47b8ce302da15f2180c09b125a0b2c4a182b90aa6300a0fdc8ff1c1224ac400809b125a0b2c332891482df316477a409b8a9607ea04cc09b0132005402c816e83f7357c4938cff195614fc338892911ee0af4488823506022424205888b11fe020c27c816303f616dc65d85b912390c0611a81fd11fd0a8e0d382db05450a764db8ea68507369c47f4271928624a42a3892d1cea3652137c8eb1d89015e02b829884d313bc12a8e4484cf06946e3426398b6335a122c26b02b5090e0d58e72845f00640528d008443039c1e58d3f0089081e25b8e1083870a9c61941c1890610220dec1a5091e08dc63981c2832713646aa411188de08d4677851c821711046c540ef80d6041a013c1970531007e1628cc90ce631642ab851b09b2156a006c00d01de007c0858361004e1a9435484f7062604441eb8c2d083219d413486948223006400e86bb011a33fc655824d0d661a2411a8bb314c606645f0402782160f4c077878306260d8400e801b045e1e1c013879b0a9609345d9829d04de2c4a013c22f0f0e03bc3c18443185a10ac33b86730b5e155c0888705004e1b9c6c587db0e46161c3c84027803200740de822b046e009c3c8411183261ce2085c10b07a61dac2d083950f3608bc3c3848106aa0a0c6e18553048e389c3c881030e0a11bc2e7875282171a7c2d086bb072a08bc355848106aa0a0c6e18553048e389c35981030d1211bc2e7869a803f003400f86a509ce042c6d0401f801a145408881c10f22007c3b583a308f63c4c1ad878301de007400d83131b862ec45878c0d03be09c415d401f8aa6007400f8207188e1e1a0e0c019003611bc28e84470cd505461608dfe8223006400d81110b2e19b4762400d9c1203bc33f8267078a1ea427b81510f9a154c00686f7074607043db820708f20e6c3bc87d706260f5c1df86110cf211042658d51094e1c520e0c797003a007c2758475080618b40e0400d8aa603bc33f800d04421434121802684430ea412284d2801b19fc1e882210ef2154c3d483c5085611240068263074e34c425187d6844311f42a9839f001a2f2a0a8c797079e0f441e280ef003e007400d83b50dee054433b86750c56180c20083b30f6e13bc3988d8b02b213f47438ae682a303bc0a882210ef1054607787a909ee1e5c1e783d1078a19fc00f836106260c7c244830103821814300862b1a2e17cc200881d077e1edc21583d908121b5c0a885f086031e5c27584ef0f6e1cc46c580cd06010ed625b87970f5203bc27b801b037208dc1da8779063e0c4c22885ad1a3e0efc2578249019a2bb2228c237003200740de43b5846e006400e84510441099e0778267076a1e5a228c6770b5e06f21dac5a10fae125400f82210cee19cc31585af1a2e18841da87cd08021edc228842b19b21bdc241874b0a62337c38a44518b421f5c278851107ea006400e874b0ca61cc46c586f7046e06f2200c4eb1bd90ed600e801f0aa6081c25287b709d610042158c2884431d2c2d082210fad099e077877908a20ed43d4874b04ce1edc216849f0f9913461c483e684cf1e5c13384d1011a1412268c2cb1bcd099e18984f70cee19d43398d170b7e347c62c85b902c61c5413387311b161bdc3148761095e0f0c06981030dad12be1eb83d90fae02342a086d684cf007400d828f04a613bc13343b588a20ed424fc5530a09114622887b708561de4077849f0c4a182440e87a8893f10ac00e801f080213ac3cb448d826604d40314451885611041dac7cd076a1d2a221c81d19aa30b21dac77901de0ed436b84430fae152c20585410a121d8438a828d04ae) (ReplayFast.packedGroup 6 0x386c334873f00160692150c39f13dd05be162826e82572804273896f134900b6016812b0202284c4ff8a2b062627b404689bd057e0c845c38127185504ae080802d025628a427b83f513d628443428257137504ae0b789c70256274a0d2c50f09ce0f4c2b5852082df0a8426582d702560c4c27b846f0a1e26844c2868d12f21064504816f0bbe182c318881d1e2a10ac6c5891b046e1a240d2864f046e18a425f85d506c63bca20cc4e51b763434318438b981e302c1dc8b3885af2834095c3d3011a04aa150c9990aea27ca016c02d05421a6c4f442a1805a040415089c5025a0f5c3b28443085615942f880150bee1a82150c2a107ae30b433b8d1705ae0c4c2218dbb1e2a10ac0b0838b049a303c15b8d8b1d2a1eec2f8438b8572093460742d7854230b43398c59058a35ec4da42a189e60b14665867318b23bd44cb402d8542194c08082a1025a125400682d707ae0c4c2218419086210bc61686751a3e00b41eb846f09e6353427383bf0786039c2b4838b0472107216bc983059619944df42a182020a8427982c505ae0f5c66e42d793e227e424a826e854313cc265846f05420f5c6a684d90a690a86237866b1322071616b82a0820304042308a2113ba1ebc50f8a0507a614843308c6b1356344c4ab84ad0c520714492446188c227dc4ed849b1352095c27a825b0ba6255476e892288c311844ec89a704be280a230c46113923b143308c4d1d4e261a230c46f058a0a8426b8f08873f139c4b7899282030e7c08089ed0a26284c1268d3d137a289477a84fb04ae198a095c24d02550406080876913a60f4c04684610be209343524461931e0bb44a482c71865040623081010c4b28444dd8575857e0db2080c24d02020f4c046812b988231241de837116b204ac5614101820211bc3cf85f10d4a25441608d1d0aea2824312897888c327cc273812313310e7e1cf84610eca27144f483d70be209343528657128d1a96256816d08511a864e882b712da033c696446188c21a6e4fe8c2d0ce6316477a89b888c30b142798ccb0ce619ec62c855f1dd23bd477b893b1dba240a0ffc2c50c4232c40d3823508be11841b281fe873f0e7c34d86539386194c4e7469b8d36123c23784f30596260c1eb8d4d09ce261234dc4f3199619cc2ab869b1216139c34a87550d511a6e2c3896709ce1a6a1cfc39f058a13cc350896f06da13943528795140e1aa62f881531cc11a9673a8cca8d4313cc15086a513290a86237848f1996386c33984d9054105660ac8ace873f0adc27986a1057a0e7c352c3d718ad1a8616284f317fe0f5c1cfc6a11a9e09541cf826f12e11a8627384e912e11a7e2378ccb0b9e19cc2ab87088a3f139c28f469b8b0e183c1e989668d2b139c27289ca89c319242704633851e18ca088c2c102211a3615f8dd28d17306c5a083b91841193e327855f1dd11a261e1827f05f11a1628784e70ad63b12340c28f04a60b1c565467f89f6095c69a467d859609ba290c46f0a4114ae159852a8a6b0b145da8534829f0adc15c814f04ed19ae2738f108cc70fcc2758c70836b06d40a140898052022232dca4f02122fa2329c3a7185918b600d80191469189e39e80d30f09189621c85f686a302fc706420186a208022b7c56f16f918262fb84810a9e0d6a011ce910046370a1a8cc0507560eb457c42d9817a07741a840d5850a0352166c2d9059a203a303c4f51071119623288b71b0e23ba232c8b705ae0b7c461422382da088a1cbc4650445025e1cb80968c0b3a4c3f142cd859e0b343f8426788de123c133460388ee099a14fcc590aae0a7a2dbc2970b6d18060d580168bf736bc67945f396122fd41308bac86970d2c5b845d7806200dc1c045c1858a0b3c44a45b98582383a2dbc29500c5165e00a8106840b081410884688b2b082c12741fd846a07f226ec18f19b5036607180d8848b065c122400b89ba002a249c4931dd51596096842d13bd146608c8a6a875f0b341d7408585860212283ca310212299223ac51916e50e366658ccf0719112e3af8e3e81532db40548b88847b08fc11e8062888303bc2a4435186a2165220ec48f075207e66f484be816f165c61d40259d0e00942a581f90a7e02dc3138b7a83f3009405980fd016e04da0a5c44112fa25da05bc1f9004a107405b8e090296152c28180250a7e39ac5bd81df04ee323a0a5c025083a0d3c2a58d5f016e07e42a0806b1cd6141c6b08b7b03be2b745c8814b07622e0a20ec54b03f20fb2103c0a301522a720fcc54b024e14fa0a3ca43172103765948b95022e2a1a012c54b096e19c4655853b08ce11d406e8025040e334c2d681f9083a09240a3420788ea152c29d802508ce32ac29f8d5f05ce16b40fc8207083b15940ac8ecc840f1524103841c804b152c29f80251c121532012c4b70a9614ec29f847503f20cfc23384631abe32ac157844b18fa0bac0128e95008e17c2225c1e904d605540ac844b0a0d0d1e237834688eb152c29d85b70b5a2dea0a3cb6714f6051a224c44908e916de2a5853f054e322c15b45ad87c237522d5ced7146e0424564459786e22aea012c3d1079e00920a5cb9716c22e0c0a58b648b2b01b46404593891207aa0fcc46306b90096012804b049d01565f58af107622f6a029c05500a607e45ec456f96460454540455b8dc62a5a2a6c2a70571))))) (q (q (q (ReplayFast.packedGroup 6 0x1c5ed8337001235d202ac00717b600242f78af117d60eb45f3833f00aa17b46ba40558bde2bc45f6800917ca2a7410381bf17c2001c5ed85ef15e22fac1d68be70012399c7254007860a17bc02a85ef15e200245f280e7000e17b4528800117d5001e0048be501ce0cac54e8207071e17f42fc85eb0aee0c1c0038087022e2fb2073c3611cde2a741b58bec812b04246d88e62801302ec1f08bed17ce2fac07383b9012a2f6c1d5832d06a22bc407a8e0d0012107a04acbed07c22f9c1dc8beb0ca617bc5788351066a0d3c5f78a51069a0cf40848e7b0b16044c08b80951539194e5f683e117ce2fac5f0832706a2193e2f78af081eb044c07a435187720eb405f835101d6045c0848a9d0bda2942320cc931c7d0d461d6835085ef0bdc53a409f813e2a0a137c2d104dd18de1d683c8882f12640b184168c4b2a4413f8a768c230a3c6ac8d9487f30fe469a4529856214a20d0c2df09ea13a430881a1089a3324305c60b0cf5184616f8db48c17157c63345b9989e3ba20c9cc590aae064c2dc46078a8a36b2300c54b1d51048e40a8e0b101e381c091880c8bef0b2c44345d78cea369a0d7c1af0c01171e1a684688b17039c05f8651075a162a2e1c385070212ac5d745b3945a3a14656456b87b62d2a2b2c853057e210a1d1c47d193d0e2e07b897a86330e2c18c83a286eb0b841ba455d8246210a058c0b1196515661758e4c8aab0b541b6454d859e37e226ac2df09a9101e19a84068a6b278477d893a8a43123c6608df2847714f411d4517838e314a283ca7f171913de16288328807332c26a840289b7332c29b8606899f0f745de44cd810a0b143f2422795fe089a265c3dd07b6215a25fc48f09362162252c08d10d1107604688da844f32741134399872a10720c2c18507310b4e24e82d2892b039424a4223895a088a24fc4f70b850f2e23b83ca892b05f424f4001821200021d9c3d907650d0e05e83430aa9124e02480d088f7066c2648eb688c30eac69c41e984d607a2122c1df0489112e02480cc8867141c54041f388662ff202cc1f300b110fe60f8a5f02122c0a219ca5502122bda1d3caf314a604245f841f383e60e9a218cbbf179e07d455240e981da03a457e441d86ae3b3c2258b04883302fc11040b7816e0d9c1b58ab487eb0dac1b38a9487df01046288cc2876f00ac0148a6c874f07dc54643a398320eec59f405990162a4a02bc05900ad094e27c849904a50e7e27b8ea487330fec219437f888a342218cc3b7077a2cea17fc65b15dd0b5e15385b285a70b3c4b28caf0f55094e0b182c704a60a3c2e34281811a2812134c2c709322dda0e2c2cf18d105ae081800a825702344f9400b9c12002a080c2c504d101d625f802d80ea3aba005c00b0b42002c77e8101005a27b40058947025607144f4412b805a002c080816b025a0b3c3b2823509c6277c24083950be20d541408dc3195a28b42ac812b1c7d05ae1ca8765095605aa016c02d0b42002a016c00b1dfa00b2111c1b104450a8e0aa827685432984619810916150a066ea83571b8632b2113ce57070100b60058395001604041138281005a0f9c0928baf07010a060058101044e358c016cd2b180e19bc5588cc918b60a8c0164227872a089a12ac4f31351089e2558eb902d70dfc18c85f1022212342558385011e3ae42f881110a1a0fa2088c43f02d6390a080c00b0b42002c0888100838b0e742eb84a51cee17c40d584ce822312941cc847b073a175c2a983ef1b221902080c1010222287c31289ea82230404005811113a60f4c6d0866d0abe3bf44a48ddb1bf90446080800b08de04444d58a0504ae0afc2738d36834b16dc28441118222071477e81a4838b11bc0d382d31a260db42ea81fd046a28342558492834b15d44a8411193420f4c0888efd1279040600581a5020226344ec82cb036e273c1d38cfa82033bf408082c509e6071412b836d1bf5071649c89d7133d0696005848f034a07144c389c909ea19f20e2c4f31dfa071466586770ce618842ab8d5509ce13a434a8967127e136c17f842b1b16241a0e2c2cf126506960e28efd08de173c49a84f5034907162798efd034b0b1434f410192a6275c501400b801a002a016cd7b127500362a9847b1e260e8c6d4835b07ce39b4766802103aa1332005c00b001a00b408089e8805b152c2278d5f005a287450c895503fa26a2016c54b1abe113c08089fd144e257422d89b8801b002c006802d02022762016c54b089e14fc0168953134e280c6878d12801b002c006854b089e357c09684f7020226344e181b7128a0c4c0b18f150c6e18441df83c5064205d45e6416f99420c7a006c00d001504ae0b08242801b152c29f82bd1abe1504080812b02de139c1e9836d13661d2427b83130cbe09542f8824d12c6049c0068c0d0a9a0fb41e883cf1d0e053c74a83a5098d05be4cf894f08b6282a095c9950aea27c2080c54b0a7e00b6012800d824e0faa005c101005a002c50d83f51442287c4ee8a05135613e412b81a4801700b40058a1d13b60a744d4400b805a0404288800b13b21d5c096846f07ea13c44e484e707a6183c28b86690cce345c2f880151a6a261c14082270aba318c4b4842b0bee2752005c12b092a13c4005816f1405002e278800d0542002c0e2899a801711bc278849507ea139c762896f1a9a) (ReplayFast.packedGroup 6 0xad616b843302363b220e8c1d102910ace1d785c083270b0411a81930bbe0bf2158c5450a8106be5b680a5148101d615a87ed00ea1fbc1588661189a06bc15987f0856b06bc3f882dd024601d43f782b10cc2313415a42dd85ba1f7403a87ef0562198463581af0fe21f8c32c89c10fc90b7603a87ef0562198462681af0fe21f8c6738ea702461f6c3f642b599ce1f8a03ac74f0fba01d43f081af0fe2250c30287ec80eb01d471987dc85673a9c3f14075890a01d44a187ec80eb06bc3f88d7300ea1f92158c7e7087600343f642a5846a001a0d7ccff0fda1f9c296808d096e151c3f787e31abe1fac754853d024618cc11a83070fc2001c3f480f70491004600881ae850f00441a141a5802206920f6c01103d909a6008848c84c70044304423d802216da11dc011047908be00883fe83f7004472740d78022035a0fcc0111cb502de0088314812700440494095802215ca031c0110c95014e008839a809b00442f8404b802216c2024c0110af9011e0088e3c806f00442a7403580221432019c01109d900c600884de802f004400b401380c60046018803700220e040fd801304c61b22009c011006e00c40a585510066004c0fd8031006e00441c0816b0d9100ce0fd8011006e00c413186d9008e02da008ce0904c607ec008822f0d85004613181fb0db2011c04a8011006a00c4029822b0065011e0fd801307a61b2a019c1fb0092012c023804d04c6392436684f300661b64237838903f20e543b8422f83f601240258047009a098c04a8e490d9a13cc01986d908de00441c48037006a00c410f8c6f04561dc40fc40958a96004429f4033801a07ec13186d4802300441318107054e02545bd83df03f600dc01983190d9907ee0898047006e00442d9811303f6011c704822f047609a42a5850919220faa11dc013089600dc01981fb04760a1c5888ad1162a2c5c1dd83d30f590a1e11d81fb022601240238137163908ee01b80330f0a1dbc3c783130c4e2d42117c113006e00cc0fd80350062239421382690872396411d8507045e1e145c283bb164908be0fd8031006608bc76b41fb8226011c01b80110b6607ec2258047006e00d40088031006609a414384270872396473483e11dae2b245928b810762189a134c11304d10a1e08981fb009a0124704828700260044083804700960ac47348305061e12041ad8c3d054a03dc3be876f068e1c82152c0490226011c09b82a485630f14018803307c235fc06e4287801a004c01b87d50f4e1e543d287770f861f4418983d3187d07ee0068037006223941c380250f86387c258800d004a1e9c38981fb0eed09a63b8878107b21eba131c16b0025094e173800a83f3123c0fc422d88da367a0fdc083006e00c416e40c186562f7a04ac04700923bc2009c0950026318435c4095818207ec34e8095057a004c35c8049008e012c026869904a61a1c15a8691051e09a4131822c84d3025447282e90d620a1c09142538d3203040fd869d012a18a42ea8d1b196219ec11688e505d21ac41348122845b1a6404a82bd006e1afc75386b70682338435841fb812a004c35c8049008e00dc025804d05ce0b8c15982b10d7e048c34c86870d2208b40d18e9304a60d62060c0950022321204ac0130d72030435b85510a4a02540fd868e8183004c4a186b880271a6406086b700261afc75386730aae10ec35340c180261afc01b803107061a8c24d869905963bec339867b18b2157c633869301821a74314840f0d0e042c35640c1820600dc01883830d46004c35f80110d060f7411d81070d320b7c5bf80c11d3908ee0248047026d004e0098cff0d6d004e008854b00260254347844f020d025625b8047009607c411a809480271684351854b006208ec20586830106004a1acc6b106821ada1a9c4770b9e048a1a8c5450a1102de05b8a2e86572a6c1b48be2865308b44024323846a048a17cc00b024505460a882f909b217442ef410d98b2155c32e4061846a0c8c0868060864713e411a8531082e32ec22a84e0860f373475f8358848b127429b41bd8a4e375c2824075891e11c411b8e37037a191403a422f8a0e0eac5c0420781a60bda0c0cb4914720424566415f85a2263a0adc2c9057e230a07ac249000d039e1468d6c81cb0b14774401395520124026804b008e039c61e81b901ca2a8c01a8a91006629dc0098813048a07645348a8b000e04ec07a8d29018a373c0c040f581ca2a8c0238a8702d63242073ca3301ca2a8c024804b1a52039455180e714d2032c1368aa881cf03945518037157200cc53b804701ce03142c08589150e324408980f50ca1039e0848ac281cb00d4548803314ee189410380e5089629a406c858f0b9a1252072c013009609740738a8b02b603940ef8aa881cb012c12e801301ce2a2c0ad8207006a00cc3128a9102fa29dc0728037157220645198019060e29a406c858d1552074c00380a5045e0ca41918ac702be2aca073c25d01cd0c1e12e8492840f00cc53b8037157203d61de8ac481cf012440d4095849e001e5b7800701e22cca003c00716dd01562e18e4a801305ac09b400780122f940738a9d040e001c02a8af117da06fc1268be080ab002474383e6800f193c5f5800901ce2a7402a800717b6038c05f809514a20d4c1c28a2d08ce0cdc6f240e780120dcc7378d850bda)) (q (ReplayFast.packedGroup 6 0x2ee1b583671555022608d811914e5008e0b58bd71cbe011c011854b0a8e0344110853e804738a4101816b026e02ec056809d17ae397c02381e71d7606b40b581f305de0bcc0f881e5074e18b410681bf01d203c40c383b7011207bc0118afd02122962011c331004507be52b810915f5008e0f785690632008c1004089982e2a9c52d8c1306620dac04441e5836607940bf8d83195107ce1d381f305ea06fe0df8bd2835b080c0b58137017602b45eb8e5f008e3aec1f38551056e0aec0d68c8f009208a41f7879c8453090c1878356840705ac5eb8e5f008e03441014221991e10fa106cc1d1602042452e420387c610fc70482b7057616b466641f788c60e5a0f3c16b002507266178117155d06fe526810915d106ee07d802681af06ec6b48127033e035c1f28bd7016606b464482f319263b3c65e8048837735a406b85391999035e0cf80b31ad2049c09b80fd17ae02cc06b419f835a164a0c2c2ad0b2d05f6156801682ef079c59a414180622c84740822881d710b41c640e382ee038c41880eb105e250c416803f000a19cc3fa8c590a5634ec41181231a262082075c0e3106214540be80eb0282209a0bec17702f70e541cc8247066e399c6f18d7482ef05dc704882e82ef00340718831105a209441483d709e611bc24d882702e7139c6a64157860a0d520a8c2b70005038e413884d19fe20b40a8802507d60f9c5eb80e282a30544338882482a320a42a08d5f1042048c415845b0816208a075c10301d5050641484f3105e139c006890b105903ae138882281c702ec1f080d681b33aa417740c982460c8c194405d81f60172063c5130cfd031611a815080c70abc03140bf865e061202ec0fd00b902de45c83d31161022e68589bc80e311e40388436808b38ec716401380ae04da001cb7b0026022c01e8003183607245a08203160602fc071868b0dba01142c8861d0c6e307a045c5ed002600f40018c1b040607245a08b03017e1a2c0cf40138006072434580b70026022c0018c1b03922d041018b03017e08845bd81c91682308436e8119015a15ec60140b78026022c0018c1b03922d041018b0301c6006c01581ef17e6000c60d81c91682080c58180e302fa302444e83c90c2a185c2c4858301b20a44064408b8006306c1018331065a3054604834f087d004e0018c1b0406004c0458b03075a307a045c003183607245a08203160602fc07180eb018e0cc41968335064e160460a8c09184630442c480d902822f0c13f8bf303da2dea009c00303921a2a001cb7b03922d041018b0301c6006c01580fd07c230546108c1f00261b7408c80ad18060dcc2f68e6f015e085c52f843f06c2001c5e180a7000205ec0218c09064a0ccc6088c230b76179c5f98bab0376000a009cc2107c230540e48b4104062c0c00985810b1219441de8c110676031403a8c2104d205dc2c085770b0a07245a082031606038c00d802b024a049c5548c030146022c68081f7016e2f52062c16b05ad004e0e48b4104062c0c05f80e305c60834171816b01fa0b8c09a82031606307c1d88c09067e004c0bb8c2107c230540e48b4101c6006c01580c5024a2aa4051836b0af206fc52f8c111cda3a440ab804302e60d7a171c07505af03f41018c83087d08360b580c6840717bc5bd41cd841a080c0a441c981e22dea0e3c1b905ad05f65f9818302fa2eaa0cfcb03183e10fc718418b9c7e12240e68e3b038e38b20becbf302fa061c0c58bc317aa07246114173833e308c19983e1182902de1998331184602dc60d4141867a0d340b9814108d10b765ff8b37022e2a920cac19504a108ee5bf8b1f147e045c6f18a7c83cf2fd408b8a9e82ab08ec0d484890b26079c03e815500250ac61ee83d910e503d606983d90626127a072ccab024501de2c38661189a00fe75380771d4e123c29680e709e63324162803f099901de247810300ea0b4429b8838800b123c0028603056201dc11b82cb01e90016002887105c6154429488291d2620e2002c0e505620012072c2dd05d219cc62c80e50c520c1e704885085d313cc1588075091e3a9c66482c5007d0b761588075091e17746268e371d4e00fa158c48f05a20ac42ee8c4d09b50ac61688ee881eb0bf424785df0bba155c6268f191ab90396072883280ef01d401fc103106500160818074800700ac0c182610006031401f8585000a01da073c31501ce0c1c42482e91071039e18388731092151418a80250a120a3407384b1056201d441c8b5b05b9039e25b8123046a039c07a4315860e21cc67f886e860f0b8c006886e85c7123c424830705c61ffc2e98838860f212441482c50c2220e2073c40910520094303835101ce2122178c0bd07e10ba615f887110e60ba432a843b10bd0ba614680250a961422171c2e31daa0af4174867708050bae082806285d3188431582e301ee21ac236848f05d238cc43882eb09763a6c1158145828a321a175c0f710d610b44368e9700910ba61718ed50a5a37aa171c2e310e2212441c82c50c9a139c42f42e390920b8c339883918b218a471987fe85c73a9c41c42dd8a861ffa104c20908490b5e25b823701e90ace17c82d705e22524159889512820f6c16e89471d5630d4339855705ae25242a989450e12048a16ec89505ae25244a083db05e20acc2a88c3485af0be4160c2eb1c41) (q (ReplayFast.packedGroup 6 0x2d345a5854b07c62d1c1d6886907b6217a021c5ef163d0076596801d02ed00062f78acd1692256c1b98e6f0bda06cc2598361147200a45a2800116862f5c662402987ca2d3200ec183003a29bc0518b4b06d62c7c0148b4d07c62d1c0768331008502fe2a58ed103dd02ee7048ad6816b382415d40af91f215ba036cc5f1b720fc2034ce09120601a43fb83d311f501a647e8e0900da24140068901120602bc443806907b61482057c16b0fed01b62a580a90a7a01b42a58cf101570a9c00140a98a96029a036c90100da23ca053ce0903cd027e7048150813b1794299402f8956108a015c02f00560f0a04bc847025a20cc2778680812b056c45b407990de01e4439409389d6031a043c40d09a60b0c0af40678ac202ec5568371184d014627880ea805b021c0f881c700a2148c01685e3038900b624785af0c423be40168cc680a3024c04a84e3059e08dc238848f00a226d475384f50cee0e343108cc7129a019a028c2cf091e0144255863d0cee3bec12a8cca80a3025416783f3046e11c428889971d4e13d434b86770cea0e34169827b0b5e0fe4028408798c207c4238848f012e117c3228c4d010d025e167823708e2025c1c684f504a9025e25b81f10a5a06e412482cf046e025c08982f3179d025e0f88093012a0b3c24780670cee021e77d82550a69019e0d1848f0a2232c46ce8e170146019c043857f0bfe3bfa04ac1a3059e0fcc238848f0a22025422f86470c8a18fc6268d531e0e0dbc70b409583460b3c1f98471091e144404a86771e0e0d8c1b5863f0b6a106a04ac1a319622eec1b28e16812708dc049848f05fa17746268efb00b9024e165805c80f300143ff406d84920a92034c2d10bed0166060805587ea156a022c2af000500f61ca895b048e01541f3403b80b210c201ccb6916da046c53c40378a9201d412480c91d59003e01c800f036201a4054807f16f1003e01c803b08c600f42338045150602845b6800f16c6063c01b809d049d00ee01d803903a22de201ec03b001e2d8c01c81a9007a2a0c05081cd16d900f610d8148807700dc0078b63007200ec54180a116da063c0e680b4807738fc01c4037801e2d8c01c809d01262db40508a8300d200dc04b400f80f22a0c0508b6d0072003c01d8dbd16f100ee03c8a830142024c5b6400f80f22a0c0508b6d0072003c26184c1048201b404f400f807a2dcc05381f100f22a0c0508b6d007200ec04a8211069e2dfc5c0827d02d216a42ed8039001e2e4c05f819916bd00f603c8a8301422db401c82d900f22a0c0508b6d033607c401c800f1726118c0558b85069e2e0401e8167027204ec5af81d502b900f62d285a306060a1c5c68039001e2e4c01e8b8f07d60eac23d830903aa0fec5af40ab895a12cc19c831e814f003c20886d306720de404a409f80720274640409580f22a0c0508b6d05b200e203cc0790822003c369833906f60c7a03cc03900f20e54716407980f2190401c40798072118c2338045042608741be8475043a2dfc10981f1013a01e41428e83164901e65b680390156044c04e83910b4e163c5bc88130ace2c947178ada8073025401c854b172900e652080a71712027c0d7809d01aa00e45b98c450336093c1098c92807302740d7803900f22de201cc1af1482027c14680af16fe2d8c13e803900762d7c09d80f90492312c0f881650ada172c149825d01a2176207ccb6316be06bc520809f014e2e2400780af16fe09f45c981c100ba0fec5bc8b8103b6072c71d85170b8e05ac10981be81ab063c2ca4095835e29040538b89012713245ca4037843608540a4400f801e00dc5b681af014238fc5414037801e024c0ee400f801e2a0c0508b6d013e29040ec8b78801f077400781af006e38b41be81e316f100de0ee800f035e00dc0d48149043a11d201bc0ff09fe0faa007c1dd068a00e404e8037033a062c24481eb1c76145c08981f30416083c1098b6316fe171c5c080f901fe02540078b8d15b63b2406a8b2481f32d8c0f88b8f03722dcc13e80f903a62de207ccb5f02f216942d4859f0c3a36fc2ec80f908c22e320f5c1a903e507765c480a7148207ac0fd80a90362084c0ee41fb83622e240538e3f148107ae5c480a7148202a40ce8cb703d602a20f9c19d013a093c0f5c4c5172907a6233846303d207aa0d8cb8901462a0a052c2ef192e387a032c8051bc2216200cc189003202942038064831b2a8453382611511017602e800d135901760d8818d136212dc2a580251956357c1f5893700ba08d475d800683df00941f5418d9c1206344d741b182d620ea0c6c18d036219820c6c58712c2268c0f789af031a20ec0b588b50a5e19cc2ab851f133907be719809b1076268c279816b129a22d20d8c48f189a06c445a81ef058a040c4c441ef891e332427989a283630b4429b89a281f703ec0f241959b1607ec6bc40fb83de06c415e8ed501f60b2c3fb40fb83620af476a820319d209b407d80b9001a065207dc0fb057a080c0d98ddf1a4607cc0f742038a9a07ba0f9c005059620fa0f7c843059201d40d882bd03ca3b540df8e6d024a03ec14a804b001a394c6ea8cc283cf0ae400141b1836207962b282cb09ed06fe091854d058e210a0d8c0fb0206004a0d6c0fb03cd04de2408931048e0e541ad806b061a379400b8e670362158a074c4c900f1) (ReplayFast.packedGroup 6 0x38c03b8301107d00ce02e8033002201e4042887502b2362c43d842b0886039a042c40f107d01e602e849b06c200cc01f86770ce6345c2ab84210876355426b886102b2362c431842b194e1052035c49d01b6007c33084d70a350176008806b058a003402e883f007e0434339405d802200cc006806b00f2095c4b784f5081e139c12d8123035201744304079858a216441a864d09ce2152035c01100d61684037c07901cd01ae006885910ba00942a58509045e141202ec4831ae100ce05481e5014e00cc035805d002212941e583531dfa12fa035c13d014e01742a98809100a00fc03b867301c60134000855704e610840a9809a80bb01d4035880901ce3aac339855700ba201421d87fc80d7004403a8085053e19cc05384a51d56039a02ec553014d00ce2a98017814e33fc00b8123002200cc001806b0216017443c8e8d108501760d385cf093a11cc40b805c8067069c06480f9093a205a00bc7db014d0046019885319fe00cc429854b060e005c0088845109e1244012850507e20e941d0842b0712069425780e2806700cc006884e8067004442280e7060e0f5c279849b08de05cc423401781ce005c2a588530aa6213c01f86730aae0c1c03b80e3000a1fe4019812d02b2108442540338a96214c2a9884f007e19dc68b80050ff20c1c03b80e3002221142218dbb0856204200bc011108a005c01988531c4233fc6af8129037a213c0a58025003100ce00b8133026a029c04f8033079e17bc01a823d054500ce0088845093620cc77d86770c420694699812d0a1200340ca884f10961344116401780ea00444228e5f17ae00cc429808507ba005a019ccab19fe00cc09182a5109d005e1778c348023004400b839507cd004603785a110a60c1c2a9884f00ee038c00880010bde01340a78274802316844298553109e00143fc8017072a0004285895b0022089a037c017072a0fa200bc395060e143c1e885c31d0e01bc6ef8107002e0fb467a808f0002048c01a814d0222025c07140f583ea29d206dc1a705b612746884095916e02dc46b88dd012a043a05ac0af116e02dc03f809100c6010a056ce6d087d029605a800280f3032443484e70ab901ce1d58b4e80c7058c24c80f4809702e46ec403b822e29f200cc50903da141200acd6b0c1e2852000c001052a0a5c025850107d2005400c8001052e00ec27f8c911c8e2f5c059818504d60c2c1ab40158032000400a803b00e6018c6488e051caa17bc2a580ad05e6088c1538df504f2054c0fb826480e7152c177401980f2000414b803b01b60a5428084ff0a96154c7298ddf1cda012408380a5010e04f4039822503220b7400c407980760f9464880b30a3900ee01d80790356013203cc03b0002040c09e8df5027e013201dc001009a00540938103024a17bc03c813d088e050410f803b05f101e62a98489000204940818127052a152c1f2826902d6328407d84a50702019c4228859053a20d200cc03b166e2a9452a8bfb180200645e7400180f2040c000408b9c12022a0a8ce09099d053e704814e8293382478541439c123b6209ece09057104ee70488de8273382446641319c1225d2097ce091135042670488b881ff382440340f99c122102079ce0910e103b6704886681d7382443e40e19c12216a06ace0910fd034670488d88197382447840c99c12220a063ce091189030670488e8816f382447640af9c122872051ce09137102867048a22812338244fe407f9c12257202fce0913fd015e70489e88087382451340399c1222a2014ce09111d009e70488e28037382443b400f9c12283a000c07900520a9c70480290576015c0008ca31bc232ca000ce09005201e402b8c9105520124013805f19f2204c28082bb008613fc2838a850a960004007831b063a073c773400f815e2b241d680e1066a0f3430b85e90036041422883d5056a042403f81df16ba129c11d85690142146400740019c120cd402b8c91015e2b241d6802701c20aec0488d610286074c0ef80390b5611240c482cd0ae20002048c411012212841d14091866a0eb400d8057192217ec01c8189079a186c30c84a30c3e340411c843480f3382415b802880d7382415b40439c1200a402182b6804f009c7288142808733e470480290a0213fc1468813054e0aec03a81ad0a9610740218b8b00d60b2c44f88b101862b62035cb0718622d24617833507721062021c075199a122c01b82cb1ab23bea01bce09016d00a62a58553005200dc28084ff019601ac0d6804280d7154c01b80cb005201ac0b5844080d7140427f8043894a017c1858201108e219414e88368053154c2a580370a0206ec07983e9008600a40b5813101ce374418c404385de04bc02182ed02d60134111809101ce0c8418c4037820a05f40818cf9006e06ec02f85010c5e154c08284ff002e04f4732804300d6040c2a582f280d70b941f4806b1d86152418c807880d70fa40cf8de3069e29ec18c820111a1010e02b81970bf609440eb8204806f154c02b803700d6137402140378196040c2a98057192233e401b81b31912152403a8ce90086085c53d40378206324467c8ca300d60aac644819f006d01ae082817c808704140da80168053021c5ba401d89960ac442e400180862c7c5668b490146044c0008029168a0604059806b166e3244646801c8147)))) (q (q (ReplayFast.packedGroup 6 0x334c0b7859713ea05c408380ef01063604547835d156a08ac209804f080a2b02009c7cb002600142a580170226003c45b8555056619c46af89c300c604b2009c017022622dc069854b0ce2365c14d81b71abe004c4a589590626037c1908b5080270a6c0db8113116e034c27d854b0ce2365c08e854b1abe166c68f83c1078a0fac03681751afa3b440098b308023008c008808d008a003c0118881002e044c01f8db30cc2166414d81b7143e047445b4011910225fc061800f07a602340088e291631008e00b8113143e003c4f588810aaa22da00bc01700ea008c01a854b11ba003c45b85750ce201bc27380430dc2239a021c8c31b2e22642a5867111ba003c28784110c1a0c4c3408631114e155c65c81bd036e00fc1578c0e806b01d4007802311de3b143308031036e0a6c04a4031989a18ec45b4017801e05ac08180168047003c1e9806900e900460678ad8801f028c00780b702d60352007c00f062e044c2a58022801f02bc1ed800f05be14b4069811301be0bcc5a5400f815e0f6c089800f00ae00442eb400f815e0f6c6d380af05be0f6c06984fb0cea19e468f859d0786047c188808118de14b40578091001e0c4c021400f81220c5c6c786751a3e02bc069809107b2044c27d800f07860c4401a8428801f02dc057809107b222dc06984fb02c2011c021800f014200c418b82df1b1e126c33a824b0b8a0f14144828d1c01003e05b88b7059202bc04880b7116e034c1ec8161008e003c02140478626125c24f400f916e0fdc0b080b7015e02441ec80d309f600d40078311194a0f0c30985c91c963c04144400f801e0c5c018cd9701be02dc057809107b222dc069807f0132020c53a400f916e02dc057809107b2003c069849b04960f1421180df087a0c3c0184035816e0f6445b80d309f612a40a483171b4a0b8404186790b3a0482008c0b7116e003c057803501220f640084035816e22dc16a829b015e034c2d0831707b6037c1778b4a8023171414581611a3e034c27d83b300220f0c02180a1062225aa011c5a10a76357c25880b4802703d4597400b81de35d2004c3e301fa002400580130046397c02385ef087e0012011c00b002602741f180fd026a027c2638e950099004e00d8bd68017002404e809b01ad002600483cf001604d413480fd098e065c0da804c8017027400482af01fa004a004c5ef00120f8c002802302d6002c04382a0804705ac7204009804602741f180090336065c73e853a801302741f180fd006a035c0028009016605fc29d4035817200d2011c09b1c42008c052800505ce397a052c09d01fa001415782988047388404e83e301fa008c1298c8303d214ea04ec3e3013a06ec135800280bf054402f409d87c60f8428183cf01fa029414a804703c20d5a005c0050016036204dc0b9033600d2042c019019501f640e806e8033152c00c4073985a01f2038cdb700e901be09c88af00de22f403888cf12de139c46440718c0201be46488af0272003446584e71aaa199c33085bf189a3a9c467808d1b2e000c0e3807500e236dc15788a280b307245a4403196aa01cc5ab401999fe14ec24584631956357c338813b028604e406080b7004a01b41f580d10032009c216846d1b7618c465d86230c92100403784bc8033357c3388505088a375c28480190062016203ecea7116501c601f808502d62022034c103000900fe047803f05a201a437386eb122613cc1ed8eab013a19d4339867b1a3e155c2af842105f60ed404d8187026e00341bf890d12320c6c11c8d3d122e110c189842f0ad20efa01fc069007e246a034c0691d8a139c6aa800d100901a6047807d00d20234001813d007e20241e981c280d31984626808f05a231746708eab121e247c255806912420e74038863880d31984626808f09aa01a2038c0710691025e118823306ee0c941c9409387ca0062047c06900ea021444882cb011e154c44686651111023e4488003059601d46b78c3307a62222042c033007d01f61648068807f00fc03cc2c100c3152c0558e20807f152c6cb80a68067040c00d402f8a9600941f3401b82d60012008c3f3012500160738017001a035401780c9007e19cc62c801101f200146898122800b005c0088005001a00bc04f80d50192029c01f86770cea03e468f8d17058a00cc030801b1bc203846dd80eb1a66142414b81a9034a08fc03e815504d61e72030cd8b02b210ac07584431bc20382019c25709e6003406a848f078a03b4125845700ea13ac77e801b01c205641eb839f01d500be00b80050022039c07c85a101c232ac6af812308b603aa002c0170a9603242a980d5000a03fc008802f01da00cc2158d8b01c604040734033802e152c064855301aa001407f8011058a00fc3398c59005e0184019812280c338e407181591b1603ac27e806101f100ce00b854b0192154c06a800501fe12240d48edd1ae2039c075844301c100be00b854b0192154c06a800501fe122401f86770c4218ac247801100360fcc23680ed09d600bc07081ff024600cc25c83fd00df0e240ab4033885a00ca017c01b01da13ac236875f060a3a4420083fd01d610ac01740339dba03aa00bc03300ba005c019806f0021005e00b8e21057a004403c80250a120a3406280e480f3039c0088865188620fa02ec54b094900ce008800d0066) (q (ReplayFast.packedGroup 5 0x640028267005606e414d80a6803300140848019010a00e427a82cb0c16332a00cc085021213d41658ccb0cee18843158021004e11b402b80d1006a00b4060801908561e64014402d88da384c2168029802205141414019803200fc02b40198042015c00c808505e604bc76a802d005100fe256842502da012201ac0570032021408484f50596332c33b86210042009c236848f045600d41c680c1085600fc76a803b0b7a012201fc2f304220822010c1090042018c014808509ea0b2c2dc8cca8043018c0148057007e00840278085021213d40978041008e0b4a032cd7100dd018e02b810901ee00e4147807500c616fc6db80d080c7021416585e105f5015e0028109018e0a740424047808e02ea012c4b70049003625b8ebc800b003400240538ab20012010c021000901460298004809f18d4002404d896e3ac2025c4b70331011e6718004808b154c002404388fa001201fc479000900f625b84b4807712dc124402f896e312a012cd97004a048c08180050a9638840178013017e0a9c06b807b015900962a581f1000a009411a800700960bc46ec403588da0142018c54b050100ae2a5841c8047152c095401b87c2024a00bc1190075005615782ea8027152c0f74011811e00a2007c0bd01d100160088005002600545018005001e23d4508400f800a16846cb8e1f13e2003c4a740158026040c00288d68027004c00d801503e20b0200ac013000a1f2c4a7400f80c6003a009c01b000a235c0028a0300360044177846501a6037c002856b14210046002899e801f12a450540058026005c0898005053606dc008800f002a21bc76280310cc1005600a8013002e044c008800f09ce3aac33a86731a3e155c6ae8ec500463b74032887b076622da00ac013002e001414d81b7002a004400784e712a6048c27983d305a200d2002c017022622dc0098465000a003c1e98013002213d400b84e7005606dc01acd93089a09ba015c0130022097c0074015802a069c14d801700260044170800f090e001200ac0130022005c0db802b13b2368c339855710de003c1e984e71972248400a8259071500ae0158017022605ea015c0130022005c17082450ce6155c0db80350106004c008801705c209143398557001e13cc273803513ca13cc17082450cea347c015867b0abe19dc2fa8cb1093a003c35983b51a9a11542298d81012e0dd201ac00f1d8a2162011c03f001d004e2a580170226003c009886f07a6008c14d8d970ce206dc4a989f50106334c55f40238026152c6af8a17001e21bc1e98e21057a005c08984e713b2190c61289210b6a32ac4a981a708fe11ac2398a15007a) (ReplayFast.packedGroup 4 0x1c012800d1156161c33385bf117601c446d400d8032000c0068d550cc23134039817b00dd003600c84e909ce2292003c0190006007c45085870cc231344568ea70042231a001c01f0006001c463854b003e000c0038ea9118d001e29680050006007c00c88ad010e193427388be8007000c00a8010800700140018001037208dc082800d000e09d4066802f16cd003603a8e550bde0f94006817b049a0bfc0378d5b00a9001e00c8005000600040038277046e06e40158075020a0a9c154800f00960d2c5b483d31e19003e22c803b005e003c1318dd50099001e00282370372000c000802b00ea033401782a706962da41658036800701d400182af002208dc0138007005e39fc0668146804f08dc00680068043152c04f401f80320084008802d003e1d440138892803f00b4014802100220a6c00c8087117622cc279890b0086007c01b8074803f0064035801f1126126c0d48064805b01d415f8019005225bc01688db06da2382016c02100221d4403c40298032139c27488a500320084008802d0052136426b829b010e3a2422e8cbb0b9e006427384e511a6225c2418d8b02b223440d48d71085601f446a402d8032139c27484e50042004445888d3114a01440ac88d503fa1d4444b40298032139c46d4027853607c40c980528043))) (q (ReplayFast.packedGroup 3 0x3c00380230062022c1ec8206800f000c00483a9000e004c1688066802704c41378970800f000c0048013000e0b442f9401387ba0bdc0338115031900460198105001a2f5c72f80030012006c6ba80011cda02cc0fc8e690a1200542858e5900ba038c2158e010032004422188f51079003600680090066372c65980b100b635d2006c01d002600cc0018017001a044c6b78a7a803b00cc001804501ba005e01980de801300cc0bd4001800200241f3400d878e003400b8b1e803320e40d080f2802301dc070400f80b2022455f811516ad003600b811b14d5001e001805f003a0f4c4f783db13e5000e00280190006) (q (ReplayFast.packedGroup 1 0x44019810500c200345eb8e5f01e200247378003049a17bc00d80491aea000473680b303f239a42848ccd002a142c72c848b080a3804121803d0432) (ReplayFast.packedGroup 0 0x140008033001a2f5c00d800a8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19475 : (runProg 6 (evenMask 217) (s19475,get4 s19475 0) p19475).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h64 h78 h91 h96 h102 h109 h111 h112 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u38 := (R u102 Z1924 102)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u112 (R u109 (R u102 Z2376 102) 109) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u101 := (R u117 (R u109 (R u102 Z1905 102) 109) 117)
  have u105 := (R (R (R (R u109 (R Z2342 u101 101) 109) u110 110) u111 111) u125 125)
  have u77 := (R (R (R (R u109 (R Z2345 u101 101) 109) u110 110) u111 111) u125 125)
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u73 := (R u105 (R u77 (R u65 Z431 65) 77) 105)
  have u13 := (R u77 Z599 77)
  have u41 := (R u105 Z2083 105)
  have u106 := (R u121 (R u109 (R u105 Z2115 105) 109) 121)
  have u107 := (R u121 (R u109 (R u105 Z2121 105) 109) 121)
  have u97 := (R u121 (R u109 (R u105 Z2126 105) 109) 121)
  have good : Claims4 f s19475 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4762 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1154,(R (R Z5756 u106 106) u107 107),Z1154,Z1154⟩,⟨Z2584,(R Z7739 u30 30),Z2584,Z2584⟩,Z3707⟩,⟨⟨Z281,(R Z4900 u78 78),Z281,Z281⟩,⟨Z1352,(R (R Z6942 u16 16) u110 110),Z1352,Z1352⟩,(R u117 (R u102 Z2785 102) 117),(R Z3974 u78 78)⟩,⟨⟨(R u109 (R u77 Z640 77) 109),(R Z5098 u91 91),(R u109 (R u77 Z640 77) 109),(R u109 (R u77 Z640 77) 109)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R Z7134 u30 30) u111 111),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,(R u124 Z3097 124),Z4198⟩,⟨⟨(R u4 Z982 4),Z5417,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R Z2025 u101 101) u111 111),(R (R Z7465 u16 16) u111 111),(R (R Z2025 u101 101) u111 111),(R (R Z2025 u101 101) u111 111)⟩,Z3412,Z4552⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4784 u78 78) u91 91),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1177,(R Z5816 u107 107),Z1177,Z1177⟩,⟨Z2658,(R (R (R Z7767 u30 30) u64 64) u111 111),Z2658,Z2658⟩,Z3756⟩,⟨⟨(R u4 Z340 4),Z4938,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1470 u13 13) u30 30),(R Z6989 u111 111),(R (R Z1470 u13 13) u30 30),(R (R Z1470 u13 13) u30 30)⟩,(R u117 Z2833 117),(R Z4006 u78 78)⟩,⟨⟨(R Z731 u13 13),(R Z5161 u107 107),(R Z731 u13 13),(R Z731 u13 13)⟩,⟨(R (R Z1817 u97 97) u107 107),(R Z7197 u16 16),(R (R Z1817 u97 97) u107 107),(R (R Z1817 u97 97) u107 107)⟩,(R (R Z3184 u30 30) u64 64),Z4272⟩,⟨⟨Z1023,(R (R Z5472 u91 91) u106 106),Z1023,Z1023⟩,⟨(R u112 (R u102 Z2067 102) 112),Z7504,(R u112 (R u102 Z2067 102) 112),(R u112 (R u102 Z2067 102) 112)⟩,Z3495,(R Z4601 u107 107)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4811 u78 78) u91 91),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1212,(R (R Z6790 u16 16) u111 111),Z1212,Z1212⟩,⟨(R u124 Z2703 124),(R (R Z7829 u64 64) u110 110),(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3806⟩,⟨⟨Z440,Z4974,Z440,Z440⟩,⟨(R u32 Z1555 32),(R Z7032 u110 110),(R u32 Z1555 32),(R u32 Z1555 32)⟩,Z2895,Z4050⟩,⟨⟨(R u65 Z849 65),(R Z5226 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1860 68),(R (R Z7256 u30 30) u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R (R Z3261 u111 111) u125 125),(R Z4346 u91 91)⟩,⟨⟨Z1099,Z5537,Z1099,Z1099⟩,⟨(R Z2212 u41 41),(R (R Z7593 u30 30) u110 110),(R Z2212 u41 41),(R Z2212 u41 41)⟩,Z3570,Z4693⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4862 u78 78) u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1302,(R Z6855 u64 64),Z1302,Z1302⟩,(R u53 Z2736 53),Z3873⟩,⟨⟨Z546,(R Z5028 u107 107),Z546,Z546⟩,⟨Z1573,(R Z7085 u30 30),Z1573,Z1573⟩,(R u57 Z2927 57),Z4126⟩,⟨⟨Z917,(R Z5321 u91 91),Z917,Z917⟩,⟨Z1977,(R (R Z7410 u16 16) u64 64),Z1977,Z1977⟩,Z3341,Z4413⟩,⟨⟨Z1120,Z5576,Z1120,Z1120⟩,⟨(R u112 Z2498 112),(R Z7672 u64 64),(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3616,(R Z4735 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4767 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1160,(R Z5778 u106 106),Z1160,Z1160⟩,⟨(R (R Z2608 u113 113) u122 122),(R (R Z7747 u30 30) u64 64),(R (R Z2608 u113 113) u122 122),(R (R Z2608 u113 113) u122 122)⟩,Z3716⟩,⟨⟨Z304,(R Z4911 u106 106),Z304,Z304⟩,⟨Z1366,(R Z6956 u111 111),Z1366,Z1366⟩,(R u117 (R u102 Z2789 102) 117),(R Z3981 u78 78)⟩,⟨⟨Z670,Z5109,Z670,Z670⟩,⟨Z1736,(R Z7142 u111 111),Z1736,Z1736⟩,(R u124 (R (R Z3101 u122 122) u123 123) 124),(R Z4216 u106 106)⟩,⟨⟨(R u4 Z989 4),(R Z5425 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2030,(R (R Z7476 u16 16) u111 111),Z2030,Z2030⟩,Z3422,(R Z4566 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4790 u78 78) u107 107),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1181,Z5865,Z1181,Z1181⟩,⟨(R (R Z2665 u113 113) u123 123),(R Z7779 u111 111),(R (R Z2665 u113 113) u123 123),(R (R Z2665 u113 113) u123 123)⟩,Z3778⟩,⟨⟨(R u4 Z353 4),Z4950,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u77 Z1481 77),(R (R Z7000 u30 30) u64 64),(R u77 Z1481 77),(R u77 Z1481 77)⟩,(R u117 Z2843 117),(R (R Z4013 u78 78) u107 107)⟩,⟨⟨Z739,Z5179,Z739,Z739⟩,⟨(R u4 Z1828 4),(R (R Z7201 u16 16) u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R (R Z3208 u110 110) u125 125),Z4290⟩,⟨⟨(R u117 Z1053 117),(R (R Z5479 u91 91) u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u112 Z2076 112),(R Z7526 u30 30),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3506,(R Z4613 u107 107)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4817 u78 78) u107 107),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1230 u96 96),(R Z6803 u111 111),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u124 Z2710 124),(R (R (R Z7850 u64 64) u110 110) u111 111),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3828⟩,⟨⟨Z464,(R Z5002 u106 106),Z464,Z464⟩,⟨(R u32 Z1559 32),(R Z7038 u16 16),(R u32 Z1559 32),(R u32 Z1559 32)⟩,Z2905,Z4080⟩,⟨⟨Z885,Z5234,Z885,Z885⟩,⟨(R u53 Z1883 53),(R Z7261 u110 110),(R u53 Z1883 53),(R u53 Z1883 53)⟩,(R u124 Z3295 124),(R Z4356 u91 91)⟩,⟨⟨Z1103,(R (R Z5542 u106 106) u107 107),Z1103,Z1103⟩,⟨(R Z2264 u48 48),(R Z7604 u64 64),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3579,Z4705⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4867 u78 78) u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1313 u30 30),(R Z6900 u64 64),(R Z1313 u30 30),(R Z1313 u30 30)⟩,(R (R u117 (R (R Z2752 u101 101) u113 113) 117) u125 125),Z3877⟩,⟨⟨(R u4 Z560 4),Z5049,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1599,(R Z7108 u30 30),Z1599,Z1599⟩,(R u57 Z2953 57),(R Z4150 u106 106)⟩,⟨⟨Z942,(R Z5331 u107 107),Z942,Z942⟩,⟨Z1984,(R Z7425 u16 16),Z1984,Z1984⟩,Z3355,Z4420⟩,⟨⟨Z1125,Z5582,Z1125,Z1125⟩,⟨(R u112 (R (R Z2502 u110 110) u111 111) 112),(R (R Z7682 u110 110) u111 111),(R u112 (R (R Z2502 u110 110) u111 111) 112),(R u112 (R (R Z2502 u110 110) u111 111) 112)⟩,Z3633,(R Z4745 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4773 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1164,(R Z5785 u106 106),Z1164,Z1164⟩,⟨Z2613,(R (R Z7753 u30 30) u64 64),Z2613,Z2613⟩,Z3722⟩,⟨⟨Z327,Z4920,Z327,Z327⟩,⟨Z1396,(R Z6970 u64 64),Z1396,Z1396⟩,(R u53 Z2809 53),(R Z3986 u78 78)⟩,⟨⟨(R (R Z677 u13 13) u30 30),Z5142,(R (R Z677 u13 13) u30 30),(R (R Z677 u13 13) u30 30)⟩,⟨Z1765,(R Z7155 u111 111),Z1765,Z1765⟩,(R u57 (R u53 Z3116 53) 57),Z4238⟩,⟨⟨(R u68 Z1004 68),(R (R Z5454 u91 91) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z2054 u38 38) u48 48),(R (R (R Z7485 u16 16) u64 64) u110 110),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,Z3430,(R Z4573 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4798 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u32 Z1187 32),(R Z6716 u16 16),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2673,(R Z7792 u110 110),Z2673,Z2673⟩,Z3786⟩,⟨⟨(R u68 Z367 68),(R (R Z4956 u91 91) u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1533,(R Z7006 u111 111),Z1533,Z1533⟩,(R u117 Z2847 117),(R Z4032 u78 78)⟩,⟨⟨(R Z756 u111 111),(R Z5198 u106 106),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u4 Z1836 4),(R Z7235 u111 111),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R Z3233 u64 64),Z4305⟩,⟨⟨(R u117 Z1062 117),(R Z5498 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2154,(R Z7548 u110 110),Z2154,Z2154⟩,Z3534,Z4673⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4824 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1234 u96 96),(R Z6828 u64 64),(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R u53 Z2723 53),Z3833⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z5012 u106 106) u107 107),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u32 Z1563 32),(R Z7050 u111 111),(R u32 Z1563 32),(R u32 Z1563 32)⟩,Z2909,Z4101⟩,⟨⟨Z897,(R Z5276 u106 106),Z897,Z897⟩,⟨(R u102 Z1966 102),(R Z7275 u111 111),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u124 (R u112 Z3302 112) 124),(R Z4368 u91 91)⟩,⟨⟨Z1110,(R Z5549 u106 106),Z1110,Z1110⟩,⟨(R u124 (R u112 Z2287 112) 124),(R Z7647 u30 30),(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,Z3591,Z4716⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4874 u78 78) u107 107),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1331,Z6910,Z1331,Z1331⟩,(R u53 Z2757 53),Z3881⟩,⟨⟨(R u68 Z577 68),Z5056,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1603 u96 96),(R Z7117 u64 64),(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u57 Z3010 57),Z4169⟩,⟨⟨Z966,(R Z5363 u106 106),Z966,Z966⟩,⟨Z1995,(R (R Z7440 u16 16) u110 110),Z1995,Z1995⟩,Z3375,(R Z4520 u107 107)⟩,⟨⟨Z1129,(R Z5713 u106 106),Z1129,Z1129⟩,⟨(R u112 (R Z2506 u110 110) 112),(R (R Z7693 u30 30) u110 110),(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,Z3645,(R Z4750 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4779 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1173,(R Z5809 u107 107),Z1173,Z1173⟩,⟨Z2639,(R (R Z7760 u30 30) u111 111),Z2639,Z2639⟩,Z3729⟩,⟨⟨Z332,Z4933,Z332,Z332⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z6978 u110 110),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,(R u53 Z2819 53),(R (R Z3992 u78 78) u91 91)⟩,⟨⟨Z724,(R Z5153 u106 106),Z724,Z724⟩,⟨Z1797,(R (R Z7169 u64 64) u110 110),Z1797,Z1797⟩,(R (R Z3180 u30 30) u64 64),Z4250⟩,⟨⟨(R u68 Z1012 68),(R Z5463 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u102 Z2060 102),Z7490,(R u102 Z2060 102),(R u102 Z2060 102)⟩,Z3460,(R Z4582 u106 106)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z4804 u78 78) u91 91) u107 107),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u32 Z1202 32),Z6755,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u124 Z2694 124),(R Z7802 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3792⟩,⟨⟨(R u68 Z377 68),(R Z4964 u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z7021 u64 64),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,(R Z2880 u64 64),(R Z4044 u78 78)⟩,⟨⟨Z811,(R Z5218 u91 91),Z811,Z811⟩,⟨(R u68 Z1851 68),(R Z7250 u30 30),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z3246,(R (R Z4329 u91 91) u106 106)⟩,⟨⟨Z1076,(R Z5504 u91 91),Z1076,Z1076⟩,⟨Z2196,Z7576,Z2196,Z2196⟩,Z3540,Z4686⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4855 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u57 Z1253 57),(R Z6843 u30 30),(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R u53 Z2728 53),Z3854⟩,⟨⟨Z517,(R Z5019 u106 106),Z517,Z517⟩,⟨Z1567,(R (R Z7078 u16 16) u110 110),Z1567,Z1567⟩,(R u57 Z2918 57),Z4116⟩,⟨⟨Z908,Z5303,Z908,Z908⟩,⟨(R u102 (R Z1973 u101 101) 102),(R (R Z7289 u64 64) u110 110),(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,Z3333,Z4398⟩,⟨⟨Z1116,(R Z5555 u107 107),Z1116,Z1116⟩,⟨Z2419,(R Z7656 u110 110),Z2419,Z2419⟩,Z3596,Z4730⟩⟩,⟨⟨⟨(R Z250 u38 38),(R Z4893 u78 78),(R Z250 u38 38),(R Z250 u38 38)⟩,⟨(R (R Z1339 u89 89) u122 122),(R Z6934 u16 16),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,(R u117 Z2780 117),Z3885⟩,⟨⟨(R u68 Z587 68),Z5087,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z7129 u30 30),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,(R u57 Z3014 57),Z4182⟩,⟨⟨(R u4 Z973 4),(R Z5381 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2009,(R (R (R Z7450 u16 16) u30 30) u111 111),Z2009,Z2009⟩,Z3384,Z4545⟩,⟨⟨Z1146,Z5743,Z1146,Z1146⟩,⟨Z2575,(R Z7728 u110 110),Z2575,Z2575⟩,Z3689,(R Z4754 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4763 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1156,(R (R Z5757 u106 106) u107 107),Z1156,Z1156⟩,⟨Z2585,(R (R Z7740 u30 30) u64 64),Z2585,Z2585⟩,Z3710⟩,⟨⟨Z301,(R Z4903 u78 78),Z301,Z301⟩,⟨Z1355,(R (R Z6943 u16 16) u111 111),Z1355,Z1355⟩,(R u117 Z2786 117),(R Z3976 u78 78)⟩,⟨⟨(R u109 (R u77 Z641 77) 109),(R Z5100 u91 91),(R u109 (R u77 Z641 77) 109),(R u109 (R u77 Z641 77) 109)⟩,⟨(R u1 Z1663 1),(R (R Z7136 u30 30) u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u124 Z3098 124),Z4210⟩,⟨⟨(R u4 Z984 4),(R Z5420 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2026 u101 101),(R (R Z7467 u16 16) u64 64),(R Z2026 u101 101),(R Z2026 u101 101)⟩,Z3413,(R (R Z4553 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4785 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1178,Z5858,Z1178,Z1178⟩,⟨(R (R Z2660 u113 113) u123 123),(R (R Z7768 u30 30) u64 64),(R (R Z2660 u113 113) u123 123),(R (R Z2660 u113 113) u123 123)⟩,Z3763⟩,⟨⟨(R u4 Z341 4),Z4941,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1471 u13 13) u30 30),(R Z6991 u64 64),(R (R Z1471 u13 13) u30 30),(R (R Z1471 u13 13) u30 30)⟩,(R u117 Z2834 117),(R Z4008 u78 78)⟩,⟨⟨(R u77 Z732 77),(R Z5163 u107 107),(R u77 Z732 77),(R u77 Z732 77)⟩,⟨(R u4 Z1822 4),(R (R Z7198 u16 16) u110 110),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z3199,(R Z4273 u106 106)⟩,⟨⟨(R u53 Z1027 53),(R (R Z5475 u91 91) u107 107),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u112 (R u102 Z2070 102) 112),(R Z7508 u110 110),(R u112 (R u102 Z2070 102) 112),(R u112 (R u102 Z2070 102) 112)⟩,Z3498,(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4812 u78 78) u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1221,(R (R Z6792 u16 16) u64 64),Z1221,Z1221⟩,⟨Z2704,(R (R Z7831 u64 64) u111 111),Z2704,Z2704⟩,Z3823⟩,⟨⟨Z459,Z4975,Z459,Z459⟩,⟨(R u32 Z1556 32),(R (R Z7033 u64 64) u110 110),(R u32 Z1556 32),(R u32 Z1556 32)⟩,Z2901,Z4056⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z5230,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u68 Z1862 68),Z7257,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R (R (R Z3263 u111 111) u123 123) u125 125),(R Z4349 u91 91)⟩,⟨⟨(R Z1100 u30 30),Z5538,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2215 u41 41),(R (R Z7596 u30 30) u64 64),(R Z2215 u41 41),(R Z2215 u41 41)⟩,Z3574,Z4696⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4863 u78 78) u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1310 u30 30),(R Z6868 u64 64),(R Z1310 u30 30),(R Z1310 u30 30)⟩,(R u117 Z2737 117),Z3874⟩,⟨⟨(R u4 Z548 4),Z5045,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1593,Z7088,Z1593,Z1593⟩,(R u57 (R Z2929 u41 41) 57),(R Z4130 u91 91)⟩,⟨⟨Z935,(R Z5323 u91 91),Z935,Z935⟩,⟨Z1979,(R (R Z7420 u16 16) u111 111),Z1979,Z1979⟩,Z3351,Z4414⟩,⟨⟨Z1122,Z5577,Z1122,Z1122⟩,⟨(R u112 Z2499 112),(R Z7675 u111 111),(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3617,(R (R Z4736 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4768 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1161,(R Z5779 u106 106),Z1161,Z1161⟩,⟨(R Z2609 u113 113),(R Z7749 u30 30),(R Z2609 u113 113),(R Z2609 u113 113)⟩,Z3718⟩,⟨⟨Z306,Z4915,Z306,Z306⟩,⟨Z1367,(R Z6958 u64 64),Z1367,Z1367⟩,Z2806,(R Z3982 u78 78)⟩,⟨⟨(R (R (R Z673 u13 13) u16 16) u30 30),Z5114,(R (R (R Z673 u13 13) u16 16) u30 30),(R (R (R Z673 u13 13) u16 16) u30 30)⟩,⟨(R Z1738 u38 38),(R Z7144 u64 64),(R Z1738 u38 38),(R Z1738 u38 38)⟩,(R u124 (R (R Z3102 u122 122) u123 123) 124),Z4230⟩,⟨⟨(R u4 Z990 4),(R Z5426 u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2040,(R (R Z7479 u16 16) u110 110),Z2040,Z2040⟩,Z3424,(R Z4569 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4794 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1182,Z5868,Z1182,Z1182⟩,⟨Z2666,(R Z7781 u64 64),Z2666,Z2666⟩,Z3780⟩,⟨⟨(R u68 Z361 68),Z4951,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u77 Z1487 77),Z7002,(R u77 Z1487 77),(R u77 Z1487 77)⟩,(R u117 Z2844 117),(R Z4025 u78 78)⟩,⟨⟨(R u77 Z742 77),Z5181,(R u77 Z742 77),(R u77 Z742 77)⟩,⟨(R u4 Z1831 4),(R Z7205 u30 30),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R (R (R Z3209 u110 110) u122 122) u125 125),Z4293⟩,⟨⟨(R u117 Z1056 117),(R (R Z5480 u91 91) u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2147,(R (R Z7530 u30 30) u64 64),Z2147,Z2147⟩,Z3527,(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4820 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1231,(R Z6805 u64 64),Z1231,Z1231⟩,Z2715,Z3829⟩,⟨⟨(R (R Z487 u73 73) u78 78),Z5008,(R (R Z487 u73 73) u78 78),(R (R Z487 u73 73) u78 78)⟩,⟨(R u32 Z1560 32),(R Z7043 u30 30),(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2906,(R Z4084 u106 106)⟩,⟨⟨Z887,Z5264,Z887,Z887⟩,⟨(R u53 Z1887 53),(R Z7262 u111 111),(R u53 Z1887 53),(R u53 Z1887 53)⟩,(R u124 (R u112 Z3296 112) 124),(R Z4361 u91 91)⟩,⟨⟨Z1104,(R Z5545 u106 106),Z1104,Z1104⟩,⟨(R (R Z2267 u48 48) u60 60),(R Z7611 u64 64),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,Z3581,Z4706⟩⟩,⟨⟨⟨(R u77 (R u65 Z206 65) 77),(R (R Z4870 u78 78) u107 107),(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1325,(R Z6902 u16 16),Z1325,Z1325⟩,Z2753,Z3878⟩,⟨⟨(R u4 Z561 4),Z5050,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1600 u91 91) u96 96),Z7109,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,(R u57 Z2954 57),(R Z4151 u106 106)⟩,⟨⟨Z947,Z5336,Z947,Z947⟩,⟨Z1986,(R (R Z7430 u16 16) u110 110),Z1986,Z1986⟩,Z3357,(R Z4513 u106 106)⟩,⟨⟨Z1126,Z5583,Z1126,Z1126⟩,⟨(R u112 (R (R Z2503 u110 110) u111 111) 112),(R (R Z7684 u64 64) u110 110),(R u112 (R (R Z2503 u110 110) u111 111) 112),(R u112 (R (R Z2503 u110 110) u111 111) 112)⟩,Z3635,(R Z4746 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4774 u78 78) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1165,(R Z5788 u106 106),Z1165,Z1165⟩,⟨Z2623,(R (R Z7755 u30 30) u110 110),Z2623,Z2623⟩,Z3724⟩,⟨⟨Z328,(R Z4922 u91 91),Z328,Z328⟩,⟨(R Z1418 u60 60),(R Z6972 u30 30),(R Z1418 u60 60),(R Z1418 u60 60)⟩,(R u53 Z2810 53),(R Z3988 u78 78)⟩,⟨⟨Z705,(R (R Z5148 u106 106) u107 107),Z705,Z705⟩,⟨Z1782,(R Z7157 u64 64),Z1782,Z1782⟩,(R u57 (R u53 Z3123 53) 57),Z4240⟩,⟨⟨(R u68 Z1006 68),(R (R Z5455 u91 91) u107 107),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z2056 u38 38) u48 48),(R (R Z7486 u16 16) u111 111),(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,Z3452,(R Z4574 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4799 u78 78) u91 91),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u32 Z1190 32),(R Z6730 u64 64),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2690 u60 60),(R (R Z7793 u64 64) u110 110),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3787⟩,⟨⟨(R u68 Z371 68),(R (R Z4957 u91 91) u107 107),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1535,(R Z7015 u64 64),Z1535,Z1535⟩,(R u117 Z2848 117),(R Z4033 u78 78)⟩,⟨⟨(R u112 Z791 112),(R Z5208 u91 91),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R u4 Z1837 4),(R Z7237 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R Z3234 u64 64),Z4306⟩,⟨⟨(R u117 Z1064 117),(R Z5499 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2160 u41 41),(R Z7551 u64 64),(R Z2160 u41 41),(R Z2160 u41 41)⟩,Z3536,Z4674⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4825 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u57 Z1239 57),(R Z6829 u30 30),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u53 Z2724 53),Z3835⟩,⟨⟨Z512,(R Z5015 u106 106),Z512,Z512⟩,⟨Z1564,(R Z7070 u16 16),Z1564,Z1564⟩,Z2910,Z4106⟩,⟨⟨Z899,(R Z5281 u107 107),Z899,Z899⟩,⟨(R u102 Z1969 102),(R Z7280 u111 111),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u124 (R u112 Z3307 112) 124),(R Z4381 u106 106)⟩,⟨⟨Z1113,(R Z5550 u106 106),Z1113,Z1113⟩,⟨Z2367,(R (R Z7648 u30 30) u110 110),Z2367,Z2367⟩,Z3593,Z4718⟩⟩,⟨⟨⟨(R u77 (R u65 Z218 65) 77),(R (R Z4875 u78 78) u107 107),(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨(R (R Z1336 u89 89) u122 122),(R Z6913 u110 110),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,(R u53 Z2758 53),Z3882⟩,⟨⟨(R u68 Z580 68),(R Z5058 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z7118 u30 30),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,(R u57 Z3011 57),Z4170⟩,⟨⟨(R Z967 u91 91),Z5369,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1998,(R (R Z7441 u16 16) u111 111),Z1998,Z1998⟩,Z3376,Z4530⟩,⟨⟨Z1134,(R Z5716 u106 106),Z1134,Z1134⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7696 u30 30) u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3647,(R Z4751 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4780 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1174,(R Z5810 u107 107),Z1174,Z1174⟩,⟨Z2645,(R (R Z7762 u30 30) u64 64),Z2645,Z2645⟩,Z3730⟩,⟨⟨Z333,Z4935,Z333,Z333⟩,⟨Z1447,(R Z6979 u111 111),Z1447,Z1447⟩,(R u53 Z2820 53),(R Z3993 u78 78)⟩,⟨⟨Z725,(R Z5156 u106 106),Z725,Z725⟩,⟨(R (R Z1813 u97 97) u107 107),(R Z7190 u16 16),(R (R Z1813 u97 97) u107 107),(R (R Z1813 u97 97) u107 107)⟩,(R (R Z3181 u30 30) u64 64),(R Z4254 u91 91)⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z5464 u91 91) u106 106) u107 107),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u112 Z2061 112),Z7492,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3463,(R Z4585 u106 106)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4807 u78 78) u91 91),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1205,(R Z6781 u16 16),Z1205,Z1205⟩,⟨(R u124 Z2697 124),(R Z7819 u110 110),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3799⟩,⟨⟨(R u68 Z378 68),(R Z4965 u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z7023 u110 110),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,(R Z2881 u64 64),(R Z4045 u78 78)⟩,⟨⟨(R u1 Z814 1),(R Z5220 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1853 68),(R Z7252 u30 30),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R (R (R Z3258 u111 111) u123 123) u125 125),(R (R Z4330 u91 91) u106 106)⟩,⟨⟨Z1088,(R Z5505 u91 91),Z1088,Z1088⟩,⟨Z2198,Z7580,Z2198,Z2198⟩,Z3550,Z4688⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4857 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u57 Z1254 57),(R (R Z6844 u30 30) u110 110),(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u53 Z2729 53),Z3861⟩,⟨⟨(R (R Z540 u73 73) u91 91),(R Z5020 u106 106),(R (R Z540 u73 73) u91 91),(R (R Z540 u73 73) u91 91)⟩,⟨Z1568,(R (R Z7079 u16 16) u111 111),Z1568,Z1568⟩,(R u57 Z2920 57),Z4118⟩,⟨⟨Z911,Z5305,Z911,Z911⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u110 110),(R (R Z7291 u64 64) u111 111),(R (R u102 (R Z1974 u101 101) 102) u110 110),(R (R u102 (R Z1974 u101 101) 102) u110 110)⟩,Z3335,Z4402⟩,⟨⟨Z1117,(R Z5557 u107 107),Z1117,Z1117⟩,⟨Z2420,(R Z7666 u64 64),Z2420,Z2420⟩,Z3613,Z4732⟩⟩,⟨⟨⟨(R u102 Z264 102),(R Z4894 u78 78),(R u102 Z264 102),(R u102 Z264 102)⟩,⟨Z1343,(R (R Z6936 u16 16) u30 30),Z1343,Z1343⟩,(R u117 (R u102 Z2782 102) 117),Z3886⟩,⟨⟨(R u68 Z589 68),(R (R Z5092 u91 91) u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R Z7131 u30 30),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,(R u57 Z3015 57),Z4186⟩,⟨⟨(R u4 Z976 4),(R Z5386 u107 107),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2010,(R (R (R Z7452 u16 16) u30 30) u64 64),Z2010,Z2010⟩,Z3385,Z4546⟩,⟨⟨Z1150,Z5746,Z1150,Z1150⟩,⟨Z2576,(R Z7736 u30 30),Z2576,Z2576⟩,Z3690,(R Z4757 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4764 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1157,(R (R Z5760 u106 106) u107 107),Z1157,Z1157⟩,⟨Z2602,(R Z7743 u30 30),Z2602,Z2602⟩,Z3712⟩,⟨⟨Z302,Z4904,Z302,Z302⟩,⟨Z1358,(R Z6944 u16 16),Z1358,Z1358⟩,(R u117 (R u102 Z2787 102) 117),(R Z3978 u78 78)⟩,⟨⟨(R u109 (R u77 Z645 77) 109),(R Z5101 u91 91),(R u109 (R u77 Z645 77) 109),(R u109 (R u77 Z645 77) 109)⟩,⟨Z1712,Z7140,Z1712,Z1712⟩,(R u124 (R (R Z3099 u122 122) u123 123) 124),(R Z4213 u106 106)⟩,⟨⟨(R u4 Z986 4),(R (R Z5421 u91 91) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R Z2027 u101 101) u111 111),(R (R Z7471 u16 16) u111 111),(R (R Z2027 u101 101) u111 111),(R (R Z2027 u101 101) u111 111)⟩,Z3417,(R (R Z4556 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4788 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1179,Z5862,Z1179,Z1179⟩,⟨(R (R Z2661 u113 113) u123 123),(R Z7775 u64 64),(R (R Z2661 u113 113) u123 123),(R (R Z2661 u113 113) u123 123)⟩,Z3775⟩,⟨⟨(R u4 Z346 4),(R Z4942 u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1472 u13 13) u30 30),(R Z6992 u30 30),(R (R Z1472 u13 13) u30 30),(R (R Z1472 u13 13) u30 30)⟩,(R u117 Z2835 117),(R (R Z4009 u78 78) u106 106)⟩,⟨⟨(R u77 Z733 77),(R Z5164 u107 107),(R u77 Z733 77),(R u77 Z733 77)⟩,⟨(R u4 Z1825 4),(R (R Z7199 u16 16) u111 111),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R (R (R Z3205 u110 110) u122 122) u125 125),(R Z4274 u106 106)⟩,⟨⟨(R u53 Z1032 53),(R (R Z5476 u91 91) u107 107),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u112 (R u102 Z2071 102) 112),(R Z7511 u64 64),(R u112 (R u102 Z2071 102) 112),(R u112 (R u102 Z2071 102) 112)⟩,Z3500,(R Z4606 u107 107)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4815 u78 78),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1224,Z6799,Z1224,Z1224⟩,⟨(R u124 Z2706 124),(R (R Z7837 u110 110) u111 111),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3826⟩,⟨⟨Z461,Z4977,Z461,Z461⟩,⟨(R u32 Z1557 32),(R (R Z7035 u64 64) u111 111),(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2903,Z4058⟩,⟨⟨Z864,Z5231,Z864,Z864⟩,⟨(R u68 Z1863 68),Z7259,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u124 Z3291 124),(R Z4350 u91 91)⟩,⟨⟨(R Z1101 u30 30),Z5540,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2242,Z7597,Z2242,Z2242⟩,Z3575,Z4701⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4864 u78 78) u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1311 u30 30),(R Z6886 u16 16),(R Z1311 u30 30),(R Z1311 u30 30)⟩,(R u117 Z2741 117),Z3875⟩,⟨⟨(R u4 Z554 4),Z5046,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1594,Z7093,Z1594,Z1594⟩,(R u57 Z2951 57),Z4134⟩,⟨⟨Z938,(R Z5326 u91 91),Z938,Z938⟩,⟨Z1981,(R (R Z7422 u16 16) u64 64),Z1981,Z1981⟩,Z3352,Z4416⟩,⟨⟨Z1123,Z5579,Z1123,Z1123⟩,⟨(R u112 Z2500 112),(R Z7677 u64 64),(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3619,(R Z4737 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4769 u78 78) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1162,(R Z5782 u106 106),Z1162,Z1162⟩,⟨(R (R Z2610 u113 113) u122 122),(R (R Z7750 u30 30) u110 110),(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩,Z3719⟩,⟨⟨Z315,Z4917,Z315,Z315⟩,⟨Z1394,(R Z6961 u30 30),Z1394,Z1394⟩,(R u53 Z2807 53),(R Z3983 u78 78)⟩,⟨⟨(R (R (R Z675 u13 13) u16 16) u30 30),(R Z5138 u106 106),(R (R (R Z675 u13 13) u16 16) u30 30),(R (R (R Z675 u13 13) u16 16) u30 30)⟩,⟨(R u102 Z1750 102),Z7145,(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u124 (R Z3103 u123 123) 124),Z4233⟩,⟨⟨(R u68 Z999 68),(R Z5427 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R Z2051 u38 38) u48 48),(R (R Z7480 u16 16) u111 111),(R (R Z2051 u38 38) u48 48),(R (R Z2051 u38 38) u48 48)⟩,Z3427,(R Z4570 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4795 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u32 Z1184 32),Z5871,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2667,(R Z7784 u111 111),Z2667,Z2667⟩,Z3782⟩,⟨⟨(R u68 Z365 68),(R Z4952 u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1495 u89 89) u125 125),Z7003,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,(R u117 Z2845 117),(R Z4028 u78 78)⟩,⟨⟨(R u77 Z743 77),Z5182,(R u77 Z743 77),(R u77 Z743 77)⟩,⟨(R u4 Z1833 4),Z7206,(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z3211,Z4294⟩,⟨⟨(R u117 Z1058 117),(R Z5495 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2149,(R Z7536 u111 111),Z2149,Z2149⟩,Z3530,(R Z4616 u107 107)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4821 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1232 u96 96),(R Z6819 u30 30),(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R u53 Z2721 53),Z3830⟩,⟨⟨(R (R (R Z488 u73 73) u78 78) u106 106),Z5010,(R (R (R Z488 u73 73) u78 78) u106 106),(R (R (R Z488 u73 73) u78 78) u106 106)⟩,⟨(R u32 Z1561 32),Z7044,(R u32 Z1561 32),(R u32 Z1561 32)⟩,Z2907,(R Z4088 u107 107)⟩,⟨⟨Z892,(R Z5271 u106 106),Z892,Z892⟩,⟨(R u102 Z1962 102),(R Z7264 u64 64),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u112 Z3298 112),(R Z4362 u91 91)⟩,⟨⟨Z1105,(R Z5546 u106 106),Z1105,Z1105⟩,⟨(R (R Z2268 u48 48) u60 60),(R Z7615 u111 111),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,Z3586,Z4713⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4871 u78 78) u107 107),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1326,(R Z6907 u30 30),Z1326,Z1326⟩,(R u53 Z2754 53),Z3879⟩,⟨⟨(R u4 Z566 4),Z5052,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1601 u91 91) u96 96),Z7111,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,(R u57 Z2955 57),Z4166⟩,⟨⟨Z956,Z5338,Z956,Z956⟩,⟨Z1988,(R (R Z7431 u16 16) u111 111),Z1988,Z1988⟩,Z3359,(R Z4514 u106 106)⟩,⟨⟨Z1127,Z5586,Z1127,Z1127⟩,⟨(R u112 (R (R Z2504 u110 110) u111 111) 112),(R (R Z7686 u64 64) u111 111),(R u112 (R (R Z2504 u110 110) u111 111) 112),(R u112 (R (R Z2504 u110 110) u111 111) 112)⟩,Z3637,(R Z4747 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4775 u78 78) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1167,(R Z5803 u107 107),Z1167,Z1167⟩,⟨Z2634,(R (R Z7758 u30 30) u64 64),Z2634,Z2634⟩,Z3725⟩,⟨⟨Z329,Z4923,Z329,Z329⟩,⟨(R u124 Z1435 124),Z6975,(R u124 Z1435 124),(R u124 Z1435 124)⟩,(R u53 Z2817 53),(R (R Z3989 u78 78) u91 91)⟩,⟨⟨Z722,(R Z5151 u106 106),Z722,Z722⟩,⟨Z1787,(R Z7164 u111 111),Z1787,Z1787⟩,Z3158,Z4245⟩,⟨⟨(R u68 Z1008 68),(R Z5460 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u112 (R u102 Z2058 102) 112),(R (R (R Z7487 u16 16) u64 64) u111 111),(R u112 (R u102 Z2058 102) 112),(R u112 (R u102 Z2058 102) 112)⟩,Z3456,(R Z4576 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4802 u78 78) u91 91),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u32 Z1191 32),(R Z6738 u30 30),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2691 u60 60),(R (R Z7795 u64 64) u111 111),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3789⟩,⟨⟨(R u68 Z372 68),(R Z4960 u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1544,(R Z7018 u110 110),Z1544,Z1544⟩,Z2857,(R Z4034 u78 78)⟩,⟨⟨(R u112 Z793 112),(R (R Z5213 u91 91) u107 107),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R u4 Z1838 4),Z7239,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R Z3235 u64 64),Z4310⟩,⟨⟨(R u117 Z1067 117),(R Z5501 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2161 u41 41),(R Z7568 u30 30),(R Z2161 u41 41),(R Z2161 u41 41)⟩,Z3538,Z4678⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4849 u78 78) u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u57 Z1242 57),(R Z6839 u30 30),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u53 Z2725 53),Z3837⟩,⟨⟨Z514,(R Z5016 u106 106),Z514,Z514⟩,⟨Z1565,(R (R Z7072 u16 16) u30 30),Z1565,Z1565⟩,Z2911,Z4108⟩,⟨⟨Z901,(R Z5283 u107 107),Z901,Z901⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u110 110),(R Z7284 u111 111),(R (R u102 (R Z1971 u101 101) 102) u110 110),(R (R u102 (R Z1971 u101 101) 102) u110 110)⟩,Z3319,(R Z4384 u106 106)⟩,⟨⟨Z1114,(R Z5553 u107 107),Z1114,Z1114⟩,⟨(R (R (R Z2370 u38 38) u45 45) u48 48),(R (R Z7651 u30 30) u64 64),(R (R (R Z2370 u38 38) u45 45) u48 48),(R (R (R Z2370 u38 38) u45 45) u48 48)⟩,Z3594,Z4720⟩⟩,⟨⟨⟨Z228,(R Z4890 u78 78),Z228,Z228⟩,⟨(R (R Z1337 u89 89) u122 122),(R Z6914 u111 111),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,(R u53 Z2760 53),Z3883⟩,⟨⟨(R u68 Z583 68),(R Z5063 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1611 32),Z7126,(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u57 Z3012 57),Z4174⟩,⟨⟨(R Z968 u91 91),Z5371,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2001,(R (R Z7444 u16 16) u30 30),Z2001,Z2001⟩,Z3378,Z4533⟩,⟨⟨Z1135,(R Z5721 u107 107),Z1135,Z1135⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7702 u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3684,(R Z4752 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4782 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1175,(R Z5812 u107 107),Z1175,Z1175⟩,⟨Z2646,(R (R (R Z7763 u30 30) u110 110) u111 111),Z2646,Z2646⟩,Z3732⟩,⟨⟨Z334,Z4936,Z334,Z334⟩,⟨Z1458,(R Z6981 u64 64),Z1458,Z1458⟩,(R u53 Z2821 53),(R Z3996 u78 78)⟩,⟨⟨(R (R Z728 u13 13) u16 16),(R Z5159 u107 107),(R (R Z728 u13 13) u16 16),(R (R Z728 u13 13) u16 16)⟩,⟨(R (R Z1815 u97 97) u107 107),(R (R Z7192 u16 16) u30 30),(R (R Z1815 u97 97) u107 107),(R (R Z1815 u97 97) u107 107)⟩,(R (R Z3182 u30 30) u64 64),Z4258⟩,⟨⟨(R u68 Z1015 68),(R (R Z5467 u91 91) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u112 Z2064 112),(R Z7500 u64 64),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3465,(R Z4586 u106 106)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4808 u78 78) u91 91),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1209,(R (R Z6783 u16 16) u30 30),Z1209,Z1209⟩,⟨(R u124 Z2700 124),(R Z7822 u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3800⟩,⟨⟨(R u68 Z379 68),Z4968,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1553,(R Z7026 u64 64),Z1553,Z1553⟩,Z2882,(R Z4046 u78 78)⟩,⟨⟨(R u65 Z840 65),(R Z5221 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1854 68),(R (R Z7253 u30 30) u110 110),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R (R Z3259 u123 123) u125 125),(R (R Z4332 u91 91) u106 106)⟩,⟨⟨(R Z1097 u30 30),(R Z5508 u91 91),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2207,Z7586,Z2207,Z2207⟩,Z3563,Z4690⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4858 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1288,(R (R Z6845 u30 30) u111 111),Z1288,Z1288⟩,(R u53 Z2732 53),Z3866⟩,⟨⟨(R (R (R Z543 u73 73) u91 91) u107 107),(R Z5025 u107 107),(R (R (R Z543 u73 73) u91 91) u107 107),(R (R (R Z543 u73 73) u91 91) u107 107)⟩,⟨Z1571,(R (R Z7081 u16 16) u64 64),Z1571,Z1571⟩,(R u57 Z2922 57),Z4120⟩,⟨⟨Z913,Z5308,Z913,Z913⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),(R Z7399 u16 16),(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,Z3337,Z4406⟩,⟨⟨Z1118,(R Z5558 u107 107),Z1118,Z1118⟩,⟨Z2421,Z7667,Z2421,Z2421⟩,Z3614,(R Z4733 u78 78)⟩⟩,⟨⟨⟨(R u102 Z270 102),(R Z4896 u78 78),(R u102 Z270 102),(R u102 Z270 102)⟩,⟨Z1346,(R Z6937 u16 16),Z1346,Z1346⟩,(R u117 Z2783 117),Z3954⟩,⟨⟨(R u68 Z590 68),(R (R Z5093 u91 91) u107 107),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R Z7132 u30 30),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,(R u124 Z3095 124),Z4190⟩,⟨⟨(R u4 Z978 4),(R Z5389 u107 107),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2013,(R (R Z7457 u16 16) u110 110),Z2013,Z2013⟩,Z3386,Z4548⟩,⟨⟨Z1151,Z5748,Z1151,Z1151⟩,⟨Z2581,(R (R Z7737 u30 30) u110 110),Z2581,Z2581⟩,Z3691,(R (R Z4758 u78 78) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4766 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1158,(R Z5775 u106 106),Z1158,Z1158⟩,⟨(R (R Z2607 u113 113) u122 122),(R (R Z7744 u30 30) u110 110),(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩,Z3713⟩,⟨⟨Z303,(R Z4906 u91 91),Z303,Z303⟩,⟨Z1363,(R (R Z6945 u16 16) u64 64),Z1363,Z1363⟩,(R u117 Z2788 117),(R Z3980 u78 78)⟩,⟨⟨(R (R u77 (R Z646 u73 73) 77) u78 78),(R Z5105 u106 106),(R (R u77 (R Z646 u73 73) 77) u78 78),(R (R u77 (R Z646 u73 73) 77) u78 78)⟩,⟨(R Z1734 u38 38),(R Z7141 u110 110),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u124 (R (R Z3100 u122 122) u123 123) 124),(R Z4214 u106 106)⟩,⟨⟨(R u4 Z987 4),(R (R Z5422 u91 91) u107 107),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R Z2029 u101 101) u111 111),(R (R Z7473 u16 16) u64 64),(R (R Z2029 u101 101) u111 111),(R (R Z2029 u101 101) u111 111)⟩,Z3418,(R Z4565 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4789 u78 78) u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1180,Z5864,Z1180,Z1180⟩,⟨(R (R Z2663 u113 113) u123 123),Z7776,(R (R Z2663 u113 113) u123 123),(R (R Z2663 u113 113) u123 123)⟩,Z3776⟩,⟨⟨(R u4 Z347 4),Z4948,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u77 Z1476 77),(R (R Z6997 u30 30) u110 110),(R u77 Z1476 77),(R u77 Z1476 77)⟩,(R u117 Z2836 117),(R (R Z4012 u78 78) u106 106)⟩,⟨⟨(R u77 Z734 77),Z5178,(R u77 Z734 77),(R u77 Z734 77)⟩,⟨(R u4 Z1827 4),(R Z7200 u16 16),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R (R Z3206 u122 122) u125 125),(R Z4278 u107 107)⟩,⟨⟨(R u53 Z1038 53),(R (R Z5477 u91 91) u107 107),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u112 Z2073 112),(R Z7524 u30 30),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3505,(R Z4608 u107 107)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4816 u78 78) u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1229 u96 96),Z6801,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u124 Z2709 124),(R (R Z7841 u64 64) u111 111),(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3827⟩,⟨⟨Z462,Z4978,Z462,Z462⟩,⟨(R u32 Z1558 32),(R Z7036 u64 64),(R u32 Z1558 32),(R u32 Z1558 32)⟩,Z2904,(R Z4062 u91 91)⟩,⟨⟨Z882,Z5233,Z882,Z882⟩,⟨(R u68 Z1864 68),Z7260,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u112 Z3293 112),(R Z4354 u91 91)⟩,⟨⟨(R Z1102 u30 30),Z5541,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2246,(R Z7601 u110 110),Z2246,Z2246⟩,Z3577,Z4702⟩⟩,⟨⟨⟨(R u1 Z188 1),(R (R Z4866 u78 78) u106 106),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1312,(R Z6898 u111 111),Z1312,Z1312⟩,(R u117 Z2745 117),Z3876⟩,⟨⟨(R u4 Z555 4),Z5047,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1595,(R Z7094 u64 64),Z1595,Z1595⟩,(R u57 Z2952 57),(R Z4149 u106 106)⟩,⟨⟨Z940,(R Z5330 u106 106),Z940,Z940⟩,⟨Z1982,(R (R Z7424 u16 16) u30 30),Z1982,Z1982⟩,Z3353,Z4418⟩,⟨⟨Z1124,Z5580,Z1124,Z1124⟩,⟨(R u112 (R (R Z2501 u110 110) u111 111) 112),(R Z7681 u64 64),(R u112 (R (R Z2501 u110 110) u111 111) 112),(R u112 (R (R Z2501 u110 110) u111 111) 112)⟩,Z3620,(R (R Z4741 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4770 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1163,(R Z5784 u106 106),Z1163,Z1163⟩,⟨(R (R Z2611 u113 113) u122 122),(R (R Z7751 u30 30) u111 111),(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩,Z3721⟩,⟨⟨Z316,Z4919,Z316,Z316⟩,⟨(R u32 Z1395 32),(R Z6967 u110 110),(R u32 Z1395 32),(R u32 Z1395 32)⟩,(R u53 Z2808 53),(R Z3984 u78 78)⟩,⟨⟨(R (R (R Z676 u13 13) u16 16) u30 30),(R Z5139 u107 107),(R (R (R Z676 u13 13) u16 16) u30 30),(R (R (R Z676 u13 13) u16 16) u30 30)⟩,⟨(R (R Z1762 u97 97) u106 106),(R Z7154 u110 110),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,(R u57 (R u53 Z3110 53) 57),Z4234⟩,⟨⟨(R u68 Z1002 68),(R Z5430 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z2052 u38 38) u48 48),(R (R (R Z7483 u16 16) u110 110) u111 111),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,Z3428,(R Z4572 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4797 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1186,(R Z6153 u110 110),Z1186,Z1186⟩,⟨Z2672,(R (R Z7791 u110 110) u111 111),Z2672,Z2672⟩,Z3784⟩,⟨⟨(R u68 Z366 68),(R Z4955 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1531,(R Z7005 u110 110),Z1531,Z1531⟩,(R u117 Z2846 117),(R Z4029 u78 78)⟩,⟨⟨(R u77 Z745 77),Z5192,(R u77 Z745 77),(R u77 Z745 77)⟩,⟨(R u4 Z1834 4),(R Z7224 u111 111),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R Z3232 u64 64),Z4298⟩,⟨⟨(R u117 Z1059 117),(R Z5497 u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2151,(R Z7538 u64 64),Z2151,Z2151⟩,Z3531,(R Z4620 u107 107)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4822 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1233 u96 96),(R Z6826 u111 111),(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R u53 Z2722 53),Z3832⟩,⟨⟨(R (R (R Z491 u73 73) u78 78) u106 106),Z5011,(R (R (R Z491 u73 73) u78 78) u106 106),(R (R (R Z491 u73 73) u78 78) u106 106)⟩,⟨(R u32 Z1562 32),(R Z7049 u110 110),(R u32 Z1562 32),(R u32 Z1562 32)⟩,Z2908,Z4098⟩,⟨⟨Z895,(R Z5273 u106 106),Z895,Z895⟩,⟨(R u102 Z1963 102),(R Z7269 u111 111),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u124 Z3301 124),(R Z4366 u91 91)⟩,⟨⟨Z1107,(R Z5547 u106 106),Z1107,Z1107⟩,⟨(R u124 (R u112 Z2285 112) 124),(R Z7643 u30 30),(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,Z3589,Z4714⟩⟩,⟨⟨⟨(R u77 (R u65 Z212 65) 77),(R (R Z4872 u78 78) u107 107),(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1328,Z6908,Z1328,Z1328⟩,(R u53 Z2755 53),Z3880⟩,⟨⟨(R u68 Z574 68),Z5053,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z7115 u111 111),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,(R u57 Z2956 57),Z4168⟩,⟨⟨(R Z964 u91 91),Z5339,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1992,(R (R Z7433 u16 16) u64 64),Z1992,Z1992⟩,Z3373,(R Z4516 u106 106)⟩,⟨⟨Z1128,(R (R Z5708 u106 106) u107 107),Z1128,Z1128⟩,⟨(R u112 (R Z2505 u111 111) 112),(R Z7687 u64 64),(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,Z3639,(R Z4749 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u97 97),(R Z4778 u78 78),(R (R (R u65 Z34 65) u73 73) u97 97),(R (R (R u65 Z34 65) u73 73) u97 97)⟩,⟨Z1172,(R Z5807 u107 107),Z1172,Z1172⟩,⟨Z2635,(R (R Z7759 u30 30) u110 110),Z2635,Z2635⟩,Z3726⟩,⟨⟨Z330,(R Z4927 u106 106),Z330,Z330⟩,⟨(R u124 Z1436 124),Z6976,(R u124 Z1436 124),(R u124 Z1436 124)⟩,(R u53 Z2818 53),(R (R Z3990 u78 78) u91 91)⟩,⟨⟨Z723,(R Z5152 u106 106),Z723,Z723⟩,⟨Z1788,(R (R Z7167 u110 110) u111 111),Z1788,Z1788⟩,(R Z3179 u64 64),Z4246⟩,⟨⟨(R u68 Z1010 68),(R Z5462 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u102 Z2059 102),(R (R Z7488 u16 16) u64 64),(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z3458,(R Z4581 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4803 u78 78) u91 91) u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u32 Z1197 32),(R Z6749 u16 16),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2693,(R Z7796 u64 64),Z2693,Z2693⟩,Z3791⟩,⟨⟨(R u68 Z373 68),(R Z4962 u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z7019 u111 111),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,Z2859,(R Z4036 u78 78)⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5216 u91 91),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u68 Z1848 68),(R Z7248 u30 30),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z3237,(R Z4314 u91 91)⟩,⟨⟨(R u117 Z1069 117),(R Z5502 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2194,(R Z7574 u110 110),Z2194,Z2194⟩,Z3539,Z4685⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4850 u78 78) u107 107),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u57 Z1248 57),(R Z6842 u30 30),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u53 Z2726 53),Z3841⟩,⟨⟨Z515,(R Z5017 u106 106),Z515,Z515⟩,⟨Z1566,(R Z7073 u16 16),Z1566,Z1566⟩,(R u57 Z2914 57),Z4113⟩,⟨⟨Z903,(R Z5284 u107 107),Z903,Z903⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u110 110),(R (R Z7287 u110 110) u111 111),(R (R u102 (R Z1972 u101 101) 102) u110 110),(R (R u102 (R Z1972 u101 101) 102) u110 110)⟩,Z3331,(R Z4388 u107 107)⟩,⟨⟨Z1115,(R Z5554 u107 107),Z1115,Z1115⟩,⟨Z2418,Z7655,Z2418,Z2418⟩,Z3595,Z4729⟩⟩,⟨⟨⟨Z249,(R Z4892 u78 78),Z249,Z249⟩,⟨(R (R Z1338 u89 89) u122 122),(R Z6916 u64 64),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,(R u53 Z2762 53),Z3884⟩,⟨⟨(R u68 Z586 68),Z5067,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 (R (R Z1627 u16 16) u30 30) 32),(R Z7128 u30 30),(R u32 (R (R Z1627 u16 16) u30 30) 32),(R u32 (R (R Z1627 u16 16) u30 30) 32)⟩,(R u57 Z3013 57),Z4181⟩,⟨⟨Z970,Z5372,Z970,Z970⟩,⟨Z2003,(R (R (R Z7449 u16 16) u30 30) u110 110),Z2003,Z2003⟩,Z3382,Z4540⟩,⟨⟨Z1137,(R Z5723 u107 107),Z1137,Z1137⟩,⟨Z2560,Z7710,Z2560,Z2560⟩,Z3686,(R (R Z4753 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4783 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1176,(R Z5813 u107 107),Z1176,Z1176⟩,⟨Z2649,(R (R (R Z7765 u30 30) u64 64) u110 110),Z2649,Z2649⟩,Z3743⟩,⟨⟨(R u4 Z335 4),(R Z4937 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1469 u30 30),Z6983,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u53 Z2822 53),(R Z4005 u78 78)⟩,⟨⟨(R Z730 u16 16),(R Z5160 u107 107),(R Z730 u16 16),(R Z730 u16 16)⟩,⟨(R Z1816 u107 107),(R Z7193 u16 16),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R Z3183 u30 30),Z4270⟩,⟨⟨(R u68 Z1016 68),(R (R Z5469 u91 91) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2066,(R Z7502 u30 30),Z2066,Z2066⟩,Z3489,(R Z4588 u106 106)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4809 u78 78) u91 91),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1211,(R Z6784 u16 16),Z1211,Z1211⟩,⟨(R u124 Z2701 124),(R (R Z7827 u110 110) u111 111),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3803⟩,⟨⟨(R u1 Z389 1),(R Z4969 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1554 32),(R (R Z7031 u110 110) u111 111),(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R Z2883 u64 64),(R Z4048 u78 78)⟩,⟨⟨(R u65 Z843 65),(R Z5225 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1859 68),(R (R Z7254 u30 30) u111 111),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R (R (R Z3260 u111 111) u123 123) u125 125),(R (R Z4335 u91 91) u107 107)⟩,⟨⟨(R Z1098 u30 30),(R Z5532 u106 106),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2210 u41 41),(R Z7588 u30 30),(R Z2210 u41 41),(R Z2210 u41 41)⟩,Z3566,Z4692⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z4859 u78 78) u106 106) u107 107),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1290,(R (R Z6847 u30 30) u64 64),Z1290,Z1290⟩,(R u53 Z2735 53),Z3868⟩,⟨⟨(R (R (R Z545 u73 73) u91 91) u107 107),(R Z5027 u107 107),(R (R (R Z545 u73 73) u91 91) u107 107),(R (R (R Z545 u73 73) u91 91) u107 107)⟩,⟨Z1572,Z7083,Z1572,Z1572⟩,(R u57 Z2925 57),Z4122⟩,⟨⟨Z914,Z5312,Z914,Z914⟩,⟨(R (R u102 Z1976 102) u110 110),(R (R Z7408 u16 16) u111 111),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,Z3339,Z4408⟩,⟨⟨Z1119,Z5575,Z1119,Z1119⟩,⟨(R u112 Z2497 112),(R Z7670 u111 111),(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3615,(R Z4734 u78 78)⟩⟩,⟨⟨⟨(R Z275 u78 78),(R Z4899 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1349,(R Z6941 u16 16),Z1349,Z1349⟩,(R u117 Z2784 117),Z3966⟩,⟨⟨(R u68 Z592 68),(R Z5096 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R Z7133 u30 30) u110 110),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,(R u124 Z3096 124),(R Z4194 u91 91)⟩,⟨⟨(R u4 Z980 4),Z5414,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R Z2024 u101 101) u111 111),(R (R Z7458 u16 16) u111 111),(R (R Z2024 u101 101) u111 111),(R (R Z2024 u101 101) u111 111)⟩,Z3390,Z4550⟩,⟨⟨Z1153,Z5752,Z1153,Z1153⟩,⟨Z2582,(R (R Z7738 u30 30) u111 111),Z2582,Z2582⟩,Z3696,(R (R Z4759 u78 78) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19475 ok19475)
