import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s37650 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178773) (lf 1044949469739221024) (lf 90117)) (node (lf 30239724216359) (lf 116557159006292) (lf 30239724216359) (lf 30239724216359)) (node (lf 13624713411) (lf 137999850168358) (lf 13624713411) (lf 13624713411)) (node (lf 17181638864) (lf 828740400520101902) (lf 17181638864) (lf 17181638864))) (node (node (lf 1253521) (lf 3350935) (lf 1153024870511509552) (lf 1253521)) (node (lf 90673421238059478307651620) (lf 95665565319214) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1679437) (lf 846759199962005526) (lf 1679437) (lf 1679437)) (node (lf 1958091) (lf 7231799298206673846292) (lf 1958091) (lf 1958091))) (node (node (lf 1204243) (lf 3375473) (lf 1153043563014766652) (lf 1204243)) (node (lf 132503030849705) (lf 981884782378696758) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430134467) (lf 999895880944042032) (lf 14430134467) (lf 14430134467)) (node (lf 974965) (lf 8191237155624174780436) (lf 974965) (lf 974965))) (node (node (lf 1269899) (lf 12214255621) (lf 1269899) (lf 1269899)) (node (lf 1515577) (lf 131956831289446) (lf 1515577) (lf 1515577)) (node (lf 66526426865689) (lf 7231790286609372577804) (lf 66526426865689) (lf 66526426865689)) (node (lf 2072701) (lf 1153035863883120662) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1335431) (lf 3178785) (lf 7674674287159932289060) (lf 1335431)) (node (lf 8486322021408760414342) (lf 119855693889626) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14295867589) (lf 828739303894351884) (lf 14295867589) (lf 14295867589)) (node (lf 57731273252903) (lf 8191102044336818536462) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13624254603) (lf 3457359) (lf 140749300269104) (lf 13624254603)) (node (lf 130304812884133) (lf 1144016568389681204) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724033677) (lf 972862188551864346) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177901) (lf 936830091722489876) (lf 16175177901) (lf 16175177901))) (node (node (lf 14161240211) (lf 3473785) (lf 7969930297422576746566) (lf 14161240211)) (node (lf 3691405331) (lf 139650460008506) (lf 3691405331) (lf 3691405331)) (node (lf 102762974726246480931749908) (lf 140749837197368) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023635) (lf 828744798566613014) (lf 2023635) (lf 2023635))) (node (node (lf 12684796045) (lf 1089614) (lf 12684796045) (lf 12684796045)) (node (lf 34638576050203) (lf 9298194953222417596492) (lf 34638576050203) (lf 34638576050203)) (node (lf 52233044189259) (lf 7674584201973245181964) (lf 52233044189259) (lf 52233044189259)) (node (lf 14093884496544902529118) (lf 1153024869035114522) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1613957) (lf 3326247) (lf 7674638259462424887334) (lf 1613957)) (node (lf 12416524455) (lf 8855274919476792344620) (lf 12416524455) (lf 12416524455)) (node (lf 1035945575395639430) (lf 828740403405979662) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642343) (lf 846754801445732366) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11611021453) (lf 3277145) (lf 8560145035292481929272) (lf 11611021453)) (node (lf 25841409253391) (lf 116556286296116) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644899552838074382) (lf 17180680224) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523735087) (lf 7231871355800711905300) (lf 8523735087) (lf 8523735087))) (node (node (lf 118209782161559) (lf 3506559) (lf 1153043564356943952) (lf 118209782161559)) (node (lf 93091568025198314593222676) (lf 119860458373196) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48934106587207) (lf 891820485003231300) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023543) (lf 738672808435154966) (lf 2023543) (lf 2023543))) (node (node (lf 14966841487) (lf 983045) (lf 14966841487) (lf 14966841487)) (node (lf 9224218816401005428890) (lf 139646433427534) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956382669815962) (lf 828739303424589836) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304359002353) (lf 140748628738080) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 598021) (lf 3408183) (lf 8191246172719034187814) (lf 598021)) (node (lf 11745468587) (lf 963865983540690990) (lf 11745468587) (lf 11745468587)) (node (lf 14027399365) (lf 828743701940862996) (lf 14027399365) (lf 14027399365)) (node (lf 893027) (lf 8191291195521168441358) (lf 893027) (lf 893027))) (node (node (lf 1140973581) (lf 3359079) (lf 8560262128882793775160) (lf 1140973581)) (node (lf 131404458745999) (lf 126456051843126) (lf 131404458745999) (lf 131404458745999)) (node (lf 16174948553) (lf 855775195309785126) (lf 16174948553) (lf 16174948553)) (node (lf 141303419363505) (lf 7305739396888977145876) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5973155865) (lf 11678048302) (lf 5973155865) (lf 5973155865)) (node (lf 105015777091735) (lf 126458065109076) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441649815) (lf 140751984681048) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577650871) (lf 7305739397988488773654) (lf 16577650871) (lf 16577650871))) (node (node (lf 11476967587) (lf 981896874993221639) (lf 11476967587) (lf 11476967587)) (node (lf 1432179320012849198) (lf 9372026971011221946454) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 14967070935) (lf 666610816350584846) (lf 14967070935) (lf 14967070935)) (node (lf 3227913) (lf 101161244229664) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548871) (lf 3293461) (lf 127550328897568) (lf 548871)) (node (lf 88859811084653856798556166) (lf 1144030862511161428) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14161633475) (lf 138001863434308) (lf 14161633475) (lf 14161633475)) (node (lf 15906709701) (lf 936826793187606542) (lf 15906709701) (lf 15906709701))) (node (node (lf 1646745) (lf 3227973) (lf 7674728336952530599984) (lf 1646745)) (node (lf 103915728511147) (lf 9298140893534214635566) (lf 103915728511147) (lf 103915728511147)) (node (lf 59929625501773) (lf 972859989528608790) (lf 59929625501773) (lf 59929625501773)) (node (lf 1663147) (lf 693635708623208468) (lf 1663147) (lf 1663147))) (node (node (lf 3422740499) (lf 3482023) (lf 1153040264614051902) (lf 3422740499)) (node (lf 797232803100295312) (lf 9372026953419035902006) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8043744303020015894674) (lf 140754334122032) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 974947) (lf 8191291198819703324692) (lf 974947) (lf 974947))) (node (node (lf 14698111123) (lf 954863185486839862) (lf 14698111123) (lf 14698111123)) (node (lf 66524279136281) (lf 16107110512) (lf 66524279136281) (lf 66524279136281)) (node (lf 103972048106303450790821912) (lf 1153002877862707212) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 14020088513050675216444) (lf 828746997589868570) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1597579) (lf 3326241) (lf 846766896073637924) (lf 1597579)) (node (lf 2751782949) (lf 1144046255673950320) (lf 2751782949) (lf 2751782949)) (node (lf 56630151012419) (lf 891789698677653516) (lf 56630151012419) (lf 56630151012419)) (node (lf 131407277777095) (lf 7674638246268285353998) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11476885643) (lf 3244369) (lf 7231970454783723536440) (lf 11476885643)) (node (lf 8707709976289488486564) (lf 14362001460) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 936861435992506508) (lf 90166597550112) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16980484301) (lf 1044916484389994516) (lf 16980484301) (lf 16980484301))) (node (node (lf 83418980840614172431630340) (lf 3375485) (lf 1153035867104346182) (lf 83418980840614172431630340)) (node (lf 12550824099) (lf 9371900854828492554298) (lf 12550824099) (lf 12550824099)) (node (lf 134704738771141) (lf 936852083230507068) (lf 134704738771141) (lf 134704738771141)) (node (lf 1728691) (lf 891795194289324054) (lf 1728691) (lf 1728691))) (node (node (lf 12617728140) (lf 14362001413) (lf 12617728140) (lf 12617728140)) (node (lf 94905178115550791936065562) (lf 1144030862041055310) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52232909905947) (lf 7674593209172499939340) (lf 52232909905947) (lf 52232909905947)) (node (lf 115457101795695841518534718) (lf 828752495148040224) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 319495) (lf 3457327) (lf 6936804525309719674918) (lf 319495)) (node (lf 15637749925) (lf 117659287601196) (lf 15637749925) (lf 15637749925)) (node (lf 5973286983) (lf 936826794463068174) (lf 5973286983) (lf 5973286983)) (node (lf 66528037642281) (lf 1153025967741452302) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7527046280383705464964) (lf 3391835) (lf 882806688208945208) (lf 7527046280383705464964)) (node (lf 105015240155307) (lf 1144031961552699444) (lf 105015240155307) (lf 105015240155307)) (node (lf 62127843434513) (lf 846766896543399972) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194287) (lf 8191102047635353419796) (lf 16175194287) (lf 16175194287))) (node (node (lf 14429905047) (lf 11543814188) (lf 140752387293276) (lf 14429905047)) (node (lf 34638441930775) (lf 138552156323916) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232775720983) (lf 1044942872669610052) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147447) (lf 6789149499130388987926) (lf 8121147447) (lf 8121147447))) (node (node (lf 122058542629006) (lf 16912449541) (lf 122058542629006) (lf 122058542629006)) (node (lf 68723570860085) (lf 8486484175180238897236) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718556749) (lf 1153024868095590412) (lf 68725718556749) (lf 68725718556749)) (node (lf 141304291885296) (lf 891809487940616224) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 335897) (lf 3211577) (lf 1153040263003439142) (lf 335897)) (node (lf 11745452195) (lf 112161863598126) (lf 11745452195) (lf 11745452195)) (node (lf 15638077641) (lf 891794096724164628) (lf 15638077641) (lf 15638077641)) (node (lf 909411) (lf 1153040261392826382) (lf 909411) (lf 909411))) (node (node (lf 2214731789) (lf 3178857) (lf 140749837140024) (lf 2214731789)) (node (lf 8781505959783715651726) (lf 139650191573046) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5839167571) (lf 972868785621631014) (lf 5839167571) (lf 5839167571)) (node (lf 141303419347121) (lf 8191183112428646236180) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12416393365) (lf 100064484048948) (lf 12416393365) (lf 12416393365)) (node (lf 105015642841255) (lf 139652204838996) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804116066455) (lf 140753058463843) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496543863466164312) (lf 8191183113528157863958) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12013887651) (lf 1144026464464650316) (lf 12013887651) (lf 12013887651)) (node (lf 140200551866551) (lf 9298194960918998990938) (lf 140200551866551) (lf 140200551866551)) (node (lf 1827031) (lf 6051207674188580175886) (lf 1827031) (lf 1827031)) (node (lf 3178765) (lf 936852081955274784) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 286739) (lf 3227927) (lf 140753058463776) (lf 286739)) (node (lf 127005338443943) (lf 1080981567239487574) (lf 127005338443943) (lf 127005338443943)) (node (lf 11953832472922519257092) (lf 639588119544446988) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15906414757) (lf 6493992582353198022670) (lf 15906414757) (lf 15906414757))) (node (node (lf 1006739467) (lf 3162439) (lf 7674737344151785357360) (lf 1006739467)) (node (lf 103915460059277) (lf 981884780365135924) (lf 103915460059277) (lf 103915460059277)) (node (lf 100344827939109294114947140) (lf 738675007928172570) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584194637) (lf 6789095454835348815892) (lf 7584194637) (lf 7584194637))) (node (node (lf 10134659219) (lf 3473779) (lf 8191246189211708604484) (lf 10134659219)) (node (lf 1080961229026295952) (lf 12482887738) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 51132995624981) (lf 882806688678707256) (lf 51132995624981) (lf 51132995624981)) (node (lf 811059) (lf 8560289130689348747284) (lf 811059) (lf 811059))) (node (node (lf 12550627475) (lf 12483338298) (lf 12550627475) (lf 12550627475)) (node (lf 11511308765289750265880) (lf 17046683768) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 119311441764505) (lf 6789095450437302304780) (lf 119311441764505) (lf 119311441764505)) (node (lf 141304224719037) (lf 6936804518712649908250) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 7158066364012550996100) (lf 3260709) (lf 8560145024297365651492) (lf 7158066364012550996100)) (node (lf 3288670245) (lf 1144052852877934716) (lf 3288670245) (lf 3288670245)) (node (lf 98531217785703672605851654) (lf 140746884407308) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143297191) (lf 6936804512115580141582) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9887652990688889487364) (lf 3424597) (lf 846777891189915704) (lf 9887652990688889487364)) (node (lf 8707709976289488437388) (lf 983092) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523139655) (lf 103360737280032) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584211047) (lf 7010501419716539875348) (lf 7584211047) (lf 7584211047))) (node (node (lf 954846693886673028) (lf 3473789) (lf 8560289158177139441734) (lf 954846693886673028)) (node (lf 33538930286613) (lf 981886981401952314) (lf 33538930286613) (lf 33538930286613)) (node (lf 1098997070630109380) (lf 1044938474623098940) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8121131093) (lf 999881586956828694) (lf 8121131093) (lf 8121131093))) (node (node (lf 12819062935) (lf 14630821978) (lf 12819062935) (lf 12819062935)) (node (lf 105016045559963) (lf 1035947767908483150) (lf 105016045559963) (lf 105016045559963)) (node (lf 104576584825608357357961242) (lf 7674638245168773726220) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304358887647) (lf 936838887815544864) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1368199) (lf 3260721) (lf 8560118003799113007142) (lf 1368199)) (node (lf 8560118009301034123428) (lf 11543707692) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7047028805) (lf 140747018625038) (lf 7047028805) (lf 7047028805)) (node (lf 15638257865) (lf 1153029266276384782) (lf 15638257865) (lf 15638257865))) (node (node (lf 9961593089371192508422) (lf 3539291) (lf 8191246182614638837816) (lf 9961593089371192508422)) (node (lf 131403519221927) (lf 8043618185729653817398) (lf 131403519221927) (lf 131403519221927)) (node (lf 12396576851988690042896) (lf 936838889090973732) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1974385) (lf 7305703368091958116372) (lf 1974385) (lf 1974385))) (node (node (lf 2214797335) (lf 963864887183458348) (lf 2214797335) (lf 2214797335)) (node (lf 93696104730989123407855654) (lf 14630469710) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151174) (lf 1044943972181237830) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798679) (lf 6789194535126662774806) (lf 7986798679) (lf 7986798679))) (node (node (lf 158331889188880) (lf 17046683653) (lf 158331889188880) (lf 158331889188880)) (node (lf 16980091067) (lf 1135023662652391508) (lf 16980091067) (lf 16980091067)) (node (lf 1567320846287667276) (lf 140746884349964) (lf 1567320846287667276) (lf 1567320846287667276)) (node (lf 3260675) (lf 1044931877552914464) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1187975) (lf 3359035) (lf 7010591507102250238000) (lf 1187975)) (node (lf 12550758539) (lf 119858445107246) (lf 12550758539) (lf 12550758539)) (node (lf 6107537483) (lf 1044916484390543380) (lf 6107537483) (lf 6107537483)) (node (lf 811083) (lf 1153043559927758862) (lf 811083) (lf 811083))) (node (node (lf 5436088337) (lf 3309929) (lf 1153029269363392572) (lf 5436088337)) (node (lf 62125695688749) (lf 963870381587415094) (lf 62125695688749) (lf 62125695688749)) (node (lf 5839151123) (lf 846773493613166640) (lf 5839151123) (lf 5839151123)) (node (lf 132506789224625) (lf 7674692292762348781588) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1269787) (lf 1105972) (lf 1269787) (lf 1269787)) (node (lf 135802505322647) (lf 14362280022) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076770979996205891734) (lf 7305550241306580729868) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1024123) (lf 7674692293861860409366) (lf 1024123) (lf 1024123))) (node (node (lf 88253503491431971867082756) (lf 131950321729614) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819292335) (lf 9372026979807314968678) (lf 12819292335) (lf 12819292335)) (node (lf 17114587351) (lf 7305586271203111387150) (lf 17114587351) (lf 17114587351)) (node (lf 3293453) (lf 936856480001851424) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335429) (lf 3162395) (lf 6936768495413189017636) (lf 1335429)) (node (lf 127005875298467) (lf 1135024762902249558) (lf 127005875298467) (lf 127005875298467)) (node (lf 13758931139) (lf 76972457984012) (lf 13758931139) (lf 13758931139)) (node (lf 129757942939812) (lf 6789149494732342476814) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 1812062219) (lf 3293511) (lf 8560226095687728234544) (lf 1812062219)) (node (lf 103915728511117) (lf 102259816349748) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082885) (lf 846761398985261082) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315497005) (lf 828743699054985236) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403111059) (lf 3375481) (lf 8560226106682844512324) (lf 10403111059)) (node (lf 3959857203) (lf 126456320278586) (lf 3959857203) (lf 3959857203)) (node (lf 48933972254741) (lf 101161714286648) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056437) (lf 7305604289999667413014) (lf 2056437) (lf 2056437))) (node (node (lf 14698373275) (lf 954865384510095418) (lf 14698373275) (lf 14698373275)) (node (lf 101717040758936) (lf 954875279242330188) (lf 101717040758936) (lf 101717040758936)) (node (lf 14564368537) (lf 882782497342226444) (lf 14564368537) (lf 14564368537)) (node (lf 1153060609606975676) (lf 828747000005984282) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 565253) (lf 3211559) (lf 1153035864822644772) (lf 565253)) (node (lf 7046832169) (lf 94563234906156) (lf 7046832169) (lf 7046832169)) (node (lf 963880284776317062) (lf 78071969611790) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1071984270166769830) (lf 828740402936217614) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 9731940491) (lf 3490135) (lf 7674701319752812838968) (lf 9731940491)) (node (lf 26941189349391) (lf 1080976068271767604) (lf 26941189349391) (lf 26941189349391)) (node (lf 52232104501263) (lf 118753900298272) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523735143) (lf 8191093040436098662420) (lf 8523735143) (lf 8523735143))) (node (node (lf 84023517546404981246148614) (lf 3383707) (lf 999913472794525776) (lf 84023517546404981246148614)) (node (lf 93091568025198314593337380) (lf 1144016568390189114) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098995421161226388) (lf 882809987213590590) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7852433461) (lf 6789140491931134230550) (lf 7852433461) (lf 7852433461))) (node (node (lf 14966841499) (lf 15435874311) (lf 14966841499) (lf 14966841499)) (node (lf 105015911211163) (lf 1080990361923141710) (lf 105015911211163) (lf 105015911211163)) (node (lf 1126021967331868874) (lf 7010591487311040937996) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 9445881521099734106302) (lf 828753594659684384) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 335879) (lf 3424565) (lf 1153024869840420902) (lf 335879)) (node (lf 3020251147) (lf 8855401020266358947884) (lf 3020251147) (lf 3020251147)) (node (lf 13490512069) (lf 81370504495124) (lf 13490512069) (lf 13490512069)) (node (lf 16175145161) (lf 8191246159524894654478) (lf 16175145161) (lf 16175145161))) (node (node (lf 11745239183) (lf 3211615) (lf 8560226100085774745656) (lf 11745239183)) (node (lf 105015105904807) (lf 12214452278) (lf 105015105904807) (lf 105015105904807)) (node (lf 14027432137) (lf 140748495020068) (lf 14027432137) (lf 14027432137)) (node (lf 13577312605488510992432) (lf 8560081965106489327636) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3825410069) (lf 837765197128482862) (lf 3825410069) (lf 3825410069)) (node (lf 105015777091763) (lf 16912449614) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311441748119) (lf 140754334384208) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114783959) (lf 1153018271696814102) (lf 17114783959) (lf 17114783959))) (node (node (lf 158331889188880) (lf 112159112151116) (lf 158331889188880) (lf 158331889188880)) (node (lf 34638576148527) (lf 1035945570093285462) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825364451407) (lf 6493920524759159963662) (lf 69825364451407) (lf 69825364451407)) (node (lf 3514795) (lf 882806686598234144) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1187973) (lf 3506491) (lf 1153022671488221232) (lf 1187973)) (node (lf 26941055082509) (lf 138550143057966) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980235) (lf 738672808904917014) (lf 13758980235) (lf 13758980235)) (node (lf 1958125) (lf 6124994653782087483412) (lf 1958125) (lf 1958125))) (node (node (lf 14026940559) (lf 3441003) (lf 1153035866433257532) (lf 14026940559)) (node (lf 11216124826914795094032) (lf 8486466144289054965814) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14698586323) (lf 936845486160740400) (lf 14698586323) (lf 14698586323)) (node (lf 8892402629997261095088) (lf 855765299235373076) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1270064574753816586) (lf 117656670355508) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 9076653869361651925142) (lf 131956025983066) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882133) (lf 666609712812425228) (lf 66526426882133) (lf 66526426882133)) (node (lf 2072827) (lf 7674737329858134196246) (lf 2072827) (lf 2072827))) (node (node (lf 11611185315) (lf 981901275925528660) (lf 11611185315) (lf 11611185315)) (node (lf 1144019321196298414) (lf 137998642208788) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 17248755921) (lf 6789095451536813932558) (lf 17248755921) (lf 17248755921)) (node (lf 3244303) (lf 1044943972181000224) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 155653) (lf 3195157) (lf 140751447654432) (lf 155653)) (node (lf 30239724199971) (lf 116556286296071) (lf 30239724199971) (lf 30239724199971)) (node (lf 14161584323) (lf 138000521257008) (lf 14161584323) (lf 14161584323)) (node (lf 843875) (lf 846754799298019342) (lf 843875) (lf 843875))) (node (node (lf 1384593) (lf 3547567) (lf 7674701315354766327856) (lf 1384593)) (node (lf 90673421238059478307651596) (lf 1135002771931119662) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 51132458688525) (lf 855766399216762902) (lf 51132458688525) (lf 51132458688525)) (node (lf 1958059) (lf 7674521155976508391444) (lf 1958059) (lf 1958059))) (node (node (lf 1543675923) (lf 3408241) (lf 1153049060572987452) (lf 1543675923)) (node (lf 132503030849681) (lf 8855473083357955145782) (lf 132503030849681) (lf 132503030849681)) (node (lf 14430134419) (lf 1044931877553332272) (lf 14430134419) (lf 14430134419)) (node (lf 958563) (lf 8560172037099036901396) (lf 958563) (lf 958563))) (node (node (lf 1532059) (lf 12214902838) (lf 1532059) (lf 1532059)) (node (lf 31339772813353) (lf 15436021862) (lf 31339772813353) (lf 31339772813353)) (node (lf 12691900403601495457864) (lf 7674512144379207122956) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 68726792364093) (lf 140747555438614) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1597575) (lf 3211553) (lf 828752497564123172) (lf 1597575)) (node (lf 8486322024707362447494) (lf 1144034161046044762) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 7822338331541218279556) (lf 846753702403866636) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108203214782563847118798918) (lf 1153012773601722382) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10403045515) (lf 3490127) (lf 1153043562209460272) (lf 10403045515)) (node (lf 130303739076749) (lf 13690830900) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323533) (lf 84669039869978) (lf 130306155323533) (lf 130306155323533)) (node (lf 2072813) (lf 972858889278324756) (lf 2072813) (lf 2072813))) (node (node (lf 1220629) (lf 3539321) (lf 936857580318883910) (lf 1220629)) (node (lf 12550856883) (lf 9371864826031473524794) (lf 12550856883) (lf 12550856883)) (node (lf 119311307530437) (lf 855787289937690684) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023603) (lf 846759197344530454) (lf 2023603) (lf 2023603))) (node (node (lf 103364428988556) (lf 1105998) (lf 103364428988556) (lf 103364428988556)) (node (lf 94905178124558541550665770) (lf 1135019264605880396) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52233044189211) (lf 8560027917512914272268) (lf 52233044189211) (lf 52233044189211)) (node (lf 14093884496544902529086) (lf 140747823874074) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1105927) (lf 3440941) (lf 792724800056721446) (lf 1105927)) (node (lf 15637749927) (lf 112161729380396) (lf 15637749927) (lf 15637749927)) (node (lf 1646665) (lf 846754801915494414) (lf 1646665) (lf 1646665)) (node (lf 62129454243913) (lf 1153024868229808142) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 13758505101) (lf 3293529) (lf 1153025970560024632) (lf 13758505101)) (node (lf 34637770743823) (lf 1135023662652096564) (lf 34637770743823) (lf 34637770743823)) (node (lf 1712209) (lf 747687704741068836) (lf 1712209) (lf 1712209)) (node (lf 7449731119) (lf 7305658332095684329492) (lf 7449731119) (lf 7449731119))) (node (node (lf 12282159251) (lf 3539327) (lf 999917870841036888) (lf 12282159251)) (node (lf 1499191) (lf 126457528238156) (lf 1499191) (lf 1499191)) (node (lf 48934106587159) (lf 972885278296047684) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523817079) (lf 8560027923010472411158) (lf 8523817079) (lf 8523817079))) (node (node (lf 104463940632718) (lf 1089656) (lf 104463940632718) (lf 104463940632718)) (node (lf 9224227823600260169882) (lf 1144052852273938510) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51133398294605) (lf 8191183108030599725068) (lf 51133398294605) (lf 51133398294605)) (node (lf 17249067261) (lf 828759092217905184) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 204817) (lf 3424567) (lf 1153030367398641702) (lf 204817)) (node (lf 11611234467) (lf 100067235512366) (lf 11611234467) (lf 11611234467)) (node (lf 14564270277) (lf 846758100450377748) (lf 14564270277) (lf 14564270277)) (node (lf 1007725) (lf 8560226076996030562318) (lf 1007725) (lf 1007725))) (node (node (lf 2214731791) (lf 3408231) (lf 1153040264211398712) (lf 2214731791)) (node (lf 7010555477762724118670) (lf 131953610063926) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16174948497) (lf 882796793074057254) (lf 16174948497) (lf 16174948497)) (node (lf 132507191877809) (lf 7674674278363839266836) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10268893333) (lf 954858787440328750) (lf 10268893333) (lf 10268893333)) (node (lf 135802505339063) (lf 131955623329876) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804250415255) (lf 127550328954972) (lf 135804250415255) (lf 135804250415255)) (node (lf 1144050110474928310) (lf 7674674279463350894614) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 12013838499) (lf 1080976069681348684) (lf 12013838499) (lf 12013838499)) (node (lf 1432213954964668462) (lf 1144031961552978006) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 17114587355) (lf 8559955861018387841038) (lf 17114587355) (lf 17114587355)) (node (lf 3260681) (lf 999900278654697504) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 155659) (lf 3326229) (lf 17180622880) (lf 155659)) (node (lf 88859811120682653817520134) (lf 1144030862645379156) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 945866985711370435) (lf 138003205611608) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 16443580613) (lf 999877188910317582) (lf 16443580613) (lf 16443580613))) (node (node (lf 1646761) (lf 3260741) (lf 882802290162434096) (lf 1646761)) (node (lf 97318390292621) (lf 1135002771931463726) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132727140365) (lf 82470016614422) (lf 51132727140365) (lf 51132727140365)) (node (lf 1126030764565676202) (lf 6051225691885624573972) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 5570224147) (lf 3359091) (lf 140750239793214) (lf 5570224147)) (node (lf 1080961229026328744) (lf 1135007169977974838) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1744981) (lf 846777891659677752) (lf 1744981) (lf 1744981)) (node (lf 974931) (lf 8560226080294565445652) (lf 974931) (lf 974931))) (node (node (lf 12550627467) (lf 1080963975053443126) (lf 12550627467) (lf 12550627467)) (node (lf 66524279119913) (lf 138554572243056) (lf 66524279119913) (lf 66524279119913)) (node (lf 12691900403601495359512) (lf 675616912067182604) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 14020088513050138345532) (lf 936833390257373210) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1335443) (lf 3178789) (lf 1153024869706203172) (lf 1335443)) (node (lf 3288670247) (lf 138547391594616) (lf 3288670247) (lf 3288670247)) (node (lf 56630687883331) (lf 972854491970469900) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407277777063) (lf 792711605917188110) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 13624369291) (lf 3260753) (lf 7305757431078695960632) (lf 13624369291)) (node (lf 8707655931444491223180) (lf 14630469684) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062963875027697804) (lf 91266109194272) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16980484269) (lf 140747420729364) (lf 16980484269) (lf 16980484269))) (node (node (lf 10182981059645284720644) (lf 3391869) (lf 8191327255104513048646) (lf 10182981059645284720644)) (node (lf 12550824083) (lf 8855401027962940342330) (lf 12550824083) (lf 12550824083)) (node (lf 119311307415701) (lf 972880880249536572) (lf 119311307415701) (lf 119311307415701)) (node (lf 1126035163149123762) (lf 936831191234117654) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 103364428988556) (lf 14362386518) (lf 103364428988556) (lf 103364428988556)) (node (lf 94905178124557991190806554) (lf 1080981565829988430) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52232909840411) (lf 6789194529629104635916) (lf 52232909840411) (lf 52232909840411)) (node (lf 141304358953199) (lf 846766893925957664) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 581639) (lf 3178801) (lf 7010591501604692099110) (lf 581639)) (node (lf 12416589993) (lf 119858310889516) (lf 12416589993) (lf 12416589993)) (node (lf 7047028807) (lf 972855591482097678) (lf 7047028807) (lf 7047028807)) (node (lf 13282160193960348811304) (lf 7305793436785970806798) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1171471) (lf 3440987) (lf 1153029269094957112) (lf 1171471)) (node (lf 97318524510351) (lf 1135039055815114804) (lf 97318524510351) (lf 97318524510351)) (node (lf 62127843418185) (lf 855774095798157348) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718439) (lf 6789194534027151147028) (lf 17114718439) (lf 17114718439))) (node (node (lf 7896026202252887867526) (lf 11543830572) (lf 1153049062854688862) (lf 7896026202252887867526)) (node (lf 31339772698647) (lf 139651667968076) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 140750642503748) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800679) (lf 6936723451720333836310) (lf 8523800679) (lf 8523800679))) (node (node (lf 122058542596238) (lf 16912523388) (lf 122058542596238) (lf 122058542596238)) (node (lf 68723570860077) (lf 9371927890719907987540) (lf 68723570860077) (lf 68723570860077)) (node (lf 1567303803656110156) (lf 7674701295563557027852) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 3162371) (lf 936845484885409824) (lf 3162371) (lf 3162371)))) (node (node (node (lf 598041) (lf 3227961) (lf 140748629180454) (lf 598041)) (node (lf 12550791339) (lf 11677581358) (lf 12550791339) (lf 12550791339)) (node (lf 15638143177) (lf 936830092997951508) (lf 15638143177) (lf 15638143177)) (node (lf 1007727) (lf 999877188910809102) (lf 1007727) (lf 1007727))) (node (node (lf 3288473613) (lf 3211625) (lf 1153043562746331192) (lf 3288473613)) (node (lf 8781505959783715618958) (lf 918834384776822838) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107603027) (lf 1044926379995193382) (lf 6107603027) (lf 6107603027)) (node (lf 132507057660081) (lf 8560117993903508357140) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14563877013) (lf 102263507337268) (lf 14563877013) (lf 14563877013)) (node (lf 105015642841239) (lf 119861129461846) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061571270) (lf 140754334580840) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13872496543863466164280) (lf 8560117995003019984918) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 801734203301724323) (lf 116557158711374) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 12819325103) (lf 1135026961187274842) (lf 12819325103) (lf 12819325103)) (node (lf 2089183) (lf 6124994650483552600078) (lf 2089183) (lf 2089183)) (node (lf 3195149) (lf 103360267517984) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277079) (lf 6789149506826970382372) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 117655797940229) (lf 127005875314855) (lf 127005875314855)) (node (lf 11953868501719538221060) (lf 666609717308719116) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16443285669) (lf 7674584203072756809742) (lf 16443285669) (lf 16443285669))) (node (node (lf 1812045835) (lf 3211591) (lf 1153030368069730352) (lf 1812045835)) (node (lf 103915728511141) (lf 1144014369366392884) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827885064449117683724) (lf 747682207182929946) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584194605) (lf 738671705165398036) (lf 7584194605) (lf 7584194605))) (node (node (lf 10403094675) (lf 3506547) (lf 8560181070686570725444) (lf 10403094675)) (node (lf 1080961228892078224) (lf 116560715481146) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 46734814781461) (lf 891813887933464632) (lf 46734814781461) (lf 46734814781461)) (node (lf 679987) (lf 6051225692985136201750) (lf 679987) (lf 679987))) (node (node (lf 14698111123) (lf 12482723847) (lf 14698111123) (lf 14698111123)) (node (lf 101717040758936) (lf 139654889193596) (lf 101717040758936) (lf 101717040758936)) (node (lf 14564384969) (lf 1153006176397639692) (lf 14564384969) (lf 14564384969)) (node (lf 141304224653501) (lf 7010591495007622332442) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 106501) (lf 3309861) (lf 7674728330355460833316) (lf 106501)) (node (lf 3825541157) (lf 95669054717996) (lf 3825541157) (lf 3825541157)) (node (lf 98531217821732469624815622) (lf 666610816820346894) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805189808295) (lf 7010591488410552565774) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9887797105876965343236) (lf 3473749) (lf 8191201146618365050936) (lf 9887797105876965343236)) (node (lf 1433647) (lf 16912449588) (lf 1433647) (lf 1433647)) (node (lf 52232238784583) (lf 107758783856672) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523751535) (lf 7231862348601457147924) (lf 8523751535) (lf 8523751535))) (node (node (lf 1237015) (lf 3506557) (lf 1153043563685855302) (lf 1237015)) (node (lf 31339638464533) (lf 9298140900131284402234) (lf 31339638464533) (lf 31339638464533)) (node (lf 972894631594852500) (lf 140750105632828) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8121131061) (lf 1044917583901622294) (lf 8121131061) (lf 8121131061))) (node (node (lf 14966546583) (lf 14630838362) (lf 14966546583) (lf 14966546583)) (node (lf 103916399648923) (lf 1080983764853276750) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825608357357895706) (lf 792710506405560332) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304358887615) (lf 999889283538255904) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1630343) (lf 3309873) (lf 1153022670817132582) (lf 1630343)) (node (lf 1400875) (lf 138550008840236) (lf 1400875) (lf 1400875)) (node (lf 5973352521) (lf 140754333843470) (lf 5973352521) (lf 5973352521)) (node (lf 15638257833) (lf 7674737325460087685134) (lf 15638257833) (lf 15638257833))) (node (node (lf 81605370723237347941498886) (lf 3244381) (lf 1153030368606601272) (lf 81605370723237347941498886)) (node (lf 105015240155279) (lf 837769594302578742) (lf 105015240155279) (lf 105015240155279)) (node (lf 12396716465226540220432) (lf 972867686110003236) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 62129722499121) (lf 7674638249566820237332) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3825410071) (lf 1080958477495304236) (lf 3825410071) (lf 3825410071)) (node (lf 93696104730989123407855638) (lf 15435874382) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511405016791359471638) (lf 140750776721478) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986798647) (lf 7231916392896497319958) (lf 7986798647) (lf 7986798647))) (node (node (lf 19327623192) (lf 17046741118) (lf 19327623192) (lf 19327623192)) (node (lf 16980091053) (lf 8855419057754612645974) (lf 16980091053) (lf 16980091053)) (node (lf 1826911) (lf 1153043559793541132) (lf 1826911) (lf 1826911)) (node (lf 3293443) (lf 140749299908640) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1253511) (lf 3391803) (lf 7674674293757002055728) (lf 1253511)) (node (lf 6862972516324592599178) (lf 126455514972206) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107553867) (lf 140747421278228) (lf 6107553867) (lf 6107553867)) (node (lf 811051) (lf 1153049057485979662) (lf 811051) (lf 811051))) (node (node (lf 5436219409) (lf 3342697) (lf 891816086486958140) (lf 5436219409)) (node (lf 62125695672361) (lf 981884780365332534) (lf 62125695672361) (lf 62125695672361)) (node (lf 6107586627) (lf 855780692867924016) (lf 6107586627) (lf 6107586627)) (node (lf 141303419117745) (lf 846758099980615700) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 50031738707987) (lf 112159112134708) (lf 50031738707987) (lf 50031738707987)) (node (lf 135801968320663) (lf 138552827412566) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061472918) (lf 7674485122781442850828) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1040507) (lf 1153024868766679062) (lf 1040507) (lf 1040507))) (node (node (lf 10773096719422698307588) (lf 138547525812302) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 140200551833775) (lf 1135033558257041510) (lf 140200551833775) (lf 140200551833775)) (node (lf 14967054545) (lf 7674521152677973508110) (lf 14967054545) (lf 14967054545)) (node (lf 3326221) (lf 1044942872669356064) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1597573) (lf 3195163) (lf 7674638258362913259556) (lf 1597573)) (node (lf 127005875364007) (lf 1144031962022789206) (lf 127005875364007) (lf 127005875364007)) (node (lf 14295802051) (lf 738667311346778124) (lf 14295802051) (lf 14295802051)) (node (lf 134155989450916) (lf 7305658328797149446158) (lf 134155989450916) (lf 134155989450916))) (node (node (lf 9597722763) (lf 3342663) (lf 1153035865627951152) (lf 9597722763)) (node (lf 130304812916909) (lf 963872580610506804) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912724082829) (lf 855768598240018458) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974509) (lf 846758097832902676) (lf 1974509) (lf 1974509))) (node (node (lf 12013723795) (lf 3408249) (lf 1153035866970128452) (lf 12013723795)) (node (lf 3557187619) (lf 131953878499386) (lf 3557187619) (lf 3557187619)) (node (lf 51132995510293) (lf 101163324899384) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007251) (lf 738672804677025814) (lf 2007251) (lf 2007251))) (node (node (lf 10403094669) (lf 1080966174076698682) (lf 10403094669) (lf 10403094669)) (node (lf 12416516248) (lf 9371900864724097204300) (lf 12416516248) (lf 12416516248)) (node (lf 977398781112287384) (lf 936825693675978764) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 1153060609606910140) (lf 8191183115727181119514) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 1155205) (lf 3227943) (lf 1153040262869221412) (lf 1155205)) (node (lf 7046897705) (lf 1080958476085526572) (lf 7046897705) (lf 7046897705)) (node (lf 1035937878814244998) (lf 738668410858405902) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1108013067185733798) (lf 8191183109130111352846) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 11610988683) (lf 3178841) (lf 7969849224932702535736) (lf 11610988683)) (node (lf 34637904994343) (lf 112158239719476) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644900102929465414) (lf 6644531232) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449927759) (lf 8560027921910960783380) (lf 7449927759) (lf 7449927759))) (node (node (lf 10256777044238889312262) (lf 3408255) (lf 1044949469739319376) (lf 10256777044238889312262)) (node (lf 93091568025198314593337364) (lf 13690847308) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098997070629994644) (lf 936853182742134846) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 2072821) (lf 6936714444521079078934) (lf 2072821) (lf 2072821))) (node (node (lf 12819030159) (lf 15436144742) (lf 12819030159) (lf 12819030159)) (node (lf 9224227824150620029098) (lf 126451891093582) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1126021967331868826) (lf 7231952416195958210572) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 9445881521099733975230) (lf 891803990382395424) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 598023) (lf 3473717) (lf 855775194840023078) (lf 598023)) (node (lf 3959808043) (lf 981879284820557868) (lf 3959808043) (lf 3959808043)) (node (lf 14027399367) (lf 738671709393289236) (lf 14027399367) (lf 14027399367)) (node (lf 16175145129) (lf 8560181040999756775438) (lf 16175145129) (lf 16175145129))) (node (node (lf 11745222795) (lf 3244383) (lf 1153035866164822072) (lf 11745222795)) (node (lf 96218744414351) (lf 116560447045686) (lf 96218744414351) (lf 96218744414351)) (node (lf 132505178579145) (lf 792724800526483494) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312605488510795824) (lf 1153018271562596372) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5972893717) (lf 11677319173) (lf 5972893717) (lf 5972893717)) (node (lf 101717107957927) (lf 17046683726) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610110881991) (lf 118753900331096) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114783927) (lf 6936804516513626652694) (lf 17114783927) (lf 17114783927))) (node (node (lf 1335331) (lf 963882479369502796) (lf 1335331) (lf 1335331)) (node (lf 69823216705591) (lf 9298194958719975735382) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364418639) (lf 6789068429939049660430) (lf 69825364418639) (lf 69825364418639)) (node (lf 3383707) (lf 891813885987192864) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1253509) (lf 3522875) (lf 7231970450385677025328) (lf 1253509)) (node (lf 33538393350157) (lf 139649654702126) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698504387) (lf 747680008159674390) (lf 14698504387) (lf 14698504387)) (node (lf 2056429) (lf 6493929535256949604372) (lf 2056429) (lf 2056429))) (node (node (lf 11879456909) (lf 3457387) (lf 1153040264479834172) (lf 11879456909)) (node (lf 11216124826914660876304) (lf 963870383869182006) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14295916739) (lf 936845487771353136) (lf 14295916739) (lf 14295916739)) (node (lf 9445818464107209818288) (lf 8560145015501272629268) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1270064576834265106) (lf 131950321729588) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 9076626847213796245654) (lf 14630715482) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426882121) (lf 6051198665889813790732) (lf 66526426882121) (lf 66526426882121)) (node (lf 2089211) (lf 8191246163922941165590) (lf 2089211) (lf 2089211))) (node (node (lf 11611218085) (lf 1035944471454072916) (lf 11611218085) (lf 11611218085)) (node (lf 1597507) (lf 137999044861978) (lf 1597507) (lf 1597507)) (node (lf 14899937488) (lf 1153006176531857422) (lf 14899937488) (lf 14899937488)) (node (lf 3260687) (lf 140750776483872) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 90119) (lf 3227925) (lf 999917870841004064) (lf 90119)) (node (lf 56628540203047) (lf 116557293224020) (lf 56628540203047) (lf 56628540203047)) (node (lf 13624729795) (lf 138001058127928) (lf 13624729795) (lf 13624729795)) (node (lf 811075) (lf 882783596853854222) (lf 811075) (lf 811075))) (node (node (lf 1646737) (lf 3178821) (lf 855780692398161968) (lf 1646737)) (node (lf 90673421238057828838834188) (lf 1144009971320078382) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 51132727140421) (lf 882787996981035030) (lf 51132727140421) (lf 51132727140421)) (node (lf 2056395) (lf 7969669061156398088212) (lf 2056395) (lf 2056395))) (node (node (lf 1812111379) (lf 3441009) (lf 1153030369009254462) (lf 1812111379)) (node (lf 132503030833321) (lf 1035927977907241014) (lf 132503030833321) (lf 132503030833321)) (node (lf 14698569923) (lf 140749300326448) (lf 14698569923) (lf 14698569923)) (node (lf 958547) (lf 7674737328758622568468) (lf 958547) (lf 958547))) (node (node (lf 1794203) (lf 12214255623) (lf 1794203) (lf 1794203)) (node (lf 66524279136309) (lf 138553901154406) (lf 66524279136309) (lf 66524279136309)) (node (lf 12691760790363645214744) (lf 7969660049559096819724) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 14020088513050675347548) (lf 8560289131788860375062) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1204363) (lf 3244321) (lf 1153022670682914852) (lf 1204363)) (node (lf 8486322024707295297670) (lf 1144040758115811430) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630279) (lf 855760901658624012) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798886) (lf 6789194530728616263694) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11476787339) (lf 3178833) (lf 1153049059767681072) (lf 11476787339)) (node (lf 130304812884109) (lf 639028) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886822541) (lf 1044919782925426714) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941709) (lf 81370034733076) (lf 1941709) (lf 1941709))) (node (node (lf 10182836929063844724740) (lf 3187075) (lf 8191291226307494019142) (lf 10182836929063844724740)) (node (lf 12282388643) (lf 963872580610670650) (lf 12282388643) (lf 12282388643)) (node (lf 119311307530389) (lf 882808887701962812) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056403) (lf 855766396733489174) (lf 2056403) (lf 2056403))) (node (node (lf 10335977612) (lf 14228168788) (lf 10335977612) (lf 10335977612)) (node (lf 94905178124558541550665754) (lf 1144026463994839116) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398278171) (lf 1153011673955860492) (lf 51133398278171) (lf 51133398278171)) (node (lf 14093884496544902398014) (lf 747687700647411744) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 122887) (lf 3457325) (lf 8560081975002093977638) (lf 122887)) (node (lf 11879653541) (lf 11543363628) (lf 11879653541) (lf 11879653541)) (node (lf 4899528773) (lf 882783598934523918) (lf 4899528773) (lf 4899528773)) (node (lf 66527500755017) (lf 7674701296663068655630) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 112711552868493) (lf 3342681) (lf 7674728341350577111096) (lf 112711552868493)) (node (lf 34637770711055) (lf 1144030862041055284) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843434573) (lf 792723701014855716) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194343) (lf 7674593213570546450452) (lf 16175194343) (lf 16175194343))) (node (node (lf 14429642899) (lf 116557292929029) (lf 1044953867785830488) (lf 14429642899)) (node (lf 31339772796967) (lf 131955086458956) (lf 31339772796967) (lf 31339772796967)) (node (lf 52232775721031) (lf 107758784053316) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147495) (lf 1153011674626949142) (lf 8121147495) (lf 8121147495))) (node (node (lf 122056126677134) (lf 983047) (lf 122056126677134) (lf 122056126677134)) (node (lf 1548349) (lf 9298122900026426048596) (lf 1548349) (lf 1548349)) (node (lf 68725718605909) (lf 8560117989505461846028) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249067249) (lf 846773490995822624) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 335889) (lf 3473719) (lf 8191291208715307974694) (lf 335889)) (node (lf 12550774955) (lf 819750794927980590) (lf 12550774955) (lf 12550774955)) (node (lf 15638012101) (lf 855765299705135124) (lf 15638012101) (lf 15638012101)) (node (lf 893003) (lf 1153035863346249742) (lf 893003) (lf 893003))) (node (node (lf 3288473615) (lf 3424615) (lf 999900278654992440) (lf 3288473615)) (node (lf 8781505959783715651750) (lf 12214796342) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1080978823225868432) (lf 891803992328814630) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 132507057856721) (lf 7969822183543728963604) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12416393367) (lf 963865986829303854) (lf 12416393367) (lf 12416393367)) (node (lf 101717107859607) (lf 14228062292) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 17180680284) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440295513) (lf 7969822184643240591382) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 11476983971) (lf 112159112495180) (lf 11476983971) (lf 11476983971)) (node (lf 105015911309487) (lf 9372081014206750490710) (lf 105015911309487) (lf 105015911309487)) (node (lf 1827035) (lf 1153002877996924942) (lf 1827035) (lf 1827035)) (node (lf 3293449) (lf 1044936275599491104) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 286731) (lf 3162391) (lf 1044957166320730144) (lf 286731)) (node (lf 88859811120685952352403462) (lf 981902375437156438) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1613893) (lf 16845135964) (lf 1613893) (lf 1613893)) (node (lf 16443580581) (lf 1044913185855111182) (lf 16443580581) (lf 16443580581))) (node (node (lf 7379454317793767374980) (lf 3293509) (lf 8560172052492199690288) (lf 7379454317793767374980)) (node (lf 103915460059301) (lf 12214255668) (lf 103915460059301) (lf 103915460059301)) (node (lf 51132458639373) (lf 1044917583902171158) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941613) (lf 6125012668180596998164) (lf 1941613) (lf 1941613))) (node (node (lf 3422773267) (lf 3391859) (lf 1153049060707205182) (lf 3422773267)) (node (lf 8855234388183685070992) (lf 1144014369366933558) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 51133264076883) (lf 1130506872911527992) (lf 51133264076883) (lf 51133264076883)) (node (lf 974899) (lf 1153035863748902932) (lf 974899) (lf 974899))) (node (node (lf 14698111115) (lf 1135007170716205110) (lf 14698111115) (lf 14698111115)) (node (lf 66524279119897) (lf 139654083887216) (lf 66524279119897) (lf 66524279119897)) (node (lf 12691900403601361141784) (lf 6051207673089068548108) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 114852565098911132447113276) (lf 1153011674895384602) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1597587) (lf 3195173) (lf 7674701308757696561188) (lf 1597587)) (node (lf 3825541159) (lf 138547525812344) (lf 3825541159) (lf 3825541159)) (node (lf 56630687948871) (lf 999876089734742028) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805324288167) (lf 8560081961807954444302) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 7453250302387237781643) (lf 3342673) (lf 7674692312553558081592) (lf 7453250302387237781643)) (node (lf 8707709976289488486540) (lf 15435874356) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062962225558880396) (lf 96763667415072) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906480301) (lf 6125057704176870785044) (lf 15906480301) (lf 15906480301))) (node (node (lf 14295408787) (lf 3416479) (lf 999907975236386886) (lf 14295408787)) (node (lf 837769598262853778) (lf 963872582892437562) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134704738771093) (lf 103360737542204) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007157) (lf 972859988789952534) (lf 2007157) (lf 2007157))) (node (node (lf 12617678988) (lf 14362001415) (lf 12617678988) (lf 12617678988)) (node (lf 105016045559987) (lf 117655797940302) (lf 105016045559987) (lf 105016045559987)) (node (lf 50033349713947) (lf 6936768482219049484300) (lf 50033349713947) (lf 50033349713947)) (node (lf 141304358953183) (lf 855774093314916384) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1171591) (lf 3211569) (lf 7231952430489609371686) (lf 1171591)) (node (lf 15637815465) (lf 126455380754476) (lf 15637815465) (lf 15637815465)) (node (lf 5436416069) (lf 78071970103310) (lf 5436416069) (lf 5436416069)) (node (lf 13282196222757367775272) (lf 7674728318260832927758) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 43433863553039) (lf 3473755) (lf 7674737348549831868472) (lf 43433863553039)) (node (lf 105015240155303) (lf 102266795671606) (lf 105015240155303) (lf 105015240155303)) (node (lf 62127843418129) (lf 882795693562429476) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040911023) (lf 6936768486617095995412) (lf 16040911023) (lf 16040911023))) (node (node (lf 1253401) (lf 918828890909671468) (lf 1253401) (lf 1253401)) (node (lf 34638307680295) (lf 14227767374) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232641470487) (lf 972886377807675462) (lf 52232641470487) (lf 52232641470487)) (node (lf 8523800663) (lf 7305658333195195957270) (lf 8523800663) (lf 8523800663))) (node (node (lf 999903581216882830) (lf 16912449543) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 68723570810925) (lf 9298194957620464107604) (lf 68723570810925) (lf 68723570810925)) (node (lf 1567320846287716436) (lf 1153029266142167052) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 3195139) (lf 96763197653024) (lf 3195139) (lf 3195139)))) (node (node (node (lf 598057) (lf 3309881) (lf 1153049059096592422) (lf 598057)) (node (lf 11745452171) (lf 116559910174766) (lf 11745452171) (lf 11745452171)) (node (lf 1663051) (lf 972858890016981012) (lf 1663051) (lf 1663051)) (node (lf 909387) (lf 140747018567694) (lf 909387) (lf 909387))) (node (node (lf 5435957261) (lf 3228009) (lf 855787289467928636) (lf 5435957261)) (node (lf 8781505959233624260750) (lf 918834387595395126) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6107619411) (lf 140754334040102) (lf 6107619411) (lf 6107619411)) (node (lf 141303419314385) (lf 1153022669609173012) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14564139161) (lf 425989) (lf 14564139161) (lf 14564139161)) (node (lf 100617327796375) (lf 126458199326806) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191327264458147414166) (lf 639588115048153100) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872496543863466033208) (lf 1153022669743390742) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1351717) (lf 117656670355534) (lf 1351717) (lf 1351717)) (node (lf 140200551866543) (lf 1144034160576233562) (lf 140200551866543) (lf 140200551866543)) (node (lf 14967070935) (lf 6493929531958414721038) (lf 14967070935) (lf 14967070935)) (node (lf 3244301) (lf 140750105313312) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138821) (lf 3293463) (lf 1153012775078117412) (lf 1138821)) (node (lf 100617059360931) (lf 117656670634070) (lf 100617059360931) (lf 100617059360931)) (node (lf 11953868503918762827780) (lf 675616916563476492) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 134156258181316) (lf 8560027918612425900046) (lf 134156258181316) (lf 134156258181316))) (node (node (lf 2885787659) (lf 3227975) (lf 936845485690978352) (lf 2885787659)) (node (lf 97318390243469) (lf 12482723892) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947084) (lf 792718203456716826) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389501005) (lf 747678904554356756) (lf 8389501005) (lf 8389501005))) (node (node (lf 12013707411) (lf 3539315) (lf 1153030369411907652) (lf 12013707411)) (node (lf 1466419) (lf 117660227125306) (lf 1466419) (lf 1466419)) (node (lf 51133264076869) (lf 936849884207251512) (lf 51133264076869) (lf 51133264076869)) (node (lf 111830139851395718072385586) (lf 6493947550754970746902) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12550627467) (lf 12483354682) (lf 12550627467) (lf 12550627467)) (node (lf 12416630952) (lf 981896874993238092) (lf 12416630952) (lf 12416630952)) (node (lf 14564384921) (lf 792710503452639244) (lf 14564384921) (lf 14564384921)) (node (lf 1153060609606975724) (lf 7674674281662374150170) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 172037) (lf 3326245) (lf 7674737337554715590692) (lf 172037)) (node (lf 7046766629) (lf 11543150636) (lf 7046766629) (lf 7046766629)) (node (lf 98531217821735768159698950) (lf 675618016075104270) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108016365787996358) (lf 7305739393590442262542) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 81000834017446539126980612) (lf 3424599) (lf 8560136028093227171896) (lf 81000834017446539126980612)) (node (lf 26941189349415) (lf 17046683700) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535523106831) (lf 108858295500832) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211023) (lf 7674584206371291693076) (lf 7584211023) (lf 7584211023))) (node (node (lf 10256632912558071889926) (lf 3539325) (lf 1153049061244076102) (lf 10256632912558071889926)) (node (lf 33538661720085) (lf 9372026955618059157562) (lf 33538661720085) (lf 33538661720085)) (node (lf 1098997070630109332) (lf 140750105829436) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8389566549) (lf 140747554947094) (lf 8389566549) (lf 8389566549))) (node (node (lf 12819062927) (lf 15435874309) (lf 12819062927) (lf 12819062927)) (node (lf 103916399583387) (lf 119854821228622) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584816600607743361050) (lf 1153018271025725452) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 141304358756543) (lf 140748494503968) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 139271) (lf 3375413) (lf 7010609516003201613862) (lf 139271)) (node (lf 3154485291) (lf 139649520484396) (lf 3154485291) (lf 3154485291)) (node (lf 7047094345) (lf 675621314609987604) (lf 7047094345) (lf 7047094345)) (node (lf 132506789404873) (lf 7969885230639977381902) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9961593105863934074886) (lf 3342685) (lf 936849883737489464) (lf 9961593105863934074886)) (node (lf 131404458762415) (lf 9371783759039157452854) (lf 131404458762415) (lf 131404458762415)) (node (lf 12396716465226540187664) (lf 90166598008868) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 62129454063665) (lf 792714904452071444) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5972893719) (lf 1135001673023848492) (lf 5972893719) (lf 5972893719)) (node (lf 93696104703966975552176150) (lf 16107044942) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038389123694614) (lf 140754334302278) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986667575) (lf 7674638250666331865110) (lf 7986667575) (lf 7986667575))) (node (node (lf 19327623184) (lf 17046683655) (lf 19327623184) (lf 19327623184)) (node (lf 138551150198956) (lf 981902374564741206) (lf 138551150198956) (lf 138551150198956)) (node (lf 52232909938767) (lf 666610812324053006) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326211) (lf 846777889042399264) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1384583) (lf 3440955) (lf 828759094633889840) (lf 1384583)) (node (lf 1417261) (lf 131953073193006) (lf 1417261) (lf 1417261)) (node (lf 13758980291) (lf 693636812631130134) (lf 13758980291) (lf 13758980291)) (node (lf 614443) (lf 675621310113693716) (lf 614443) (lf 614443))) (node (node (lf 9731956877) (lf 3359083) (lf 1153030368875036732) (lf 9731956877)) (node (lf 62125695672337) (lf 1035927976699084854) (lf 62125695672337) (lf 62125695672337)) (node (lf 6107586579) (lf 882802290632196144) (lf 6107586579) (lf 6107586579)) (node (lf 9445818464107210014928) (lf 1153024868632461332) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 50031738707979) (lf 116557158711348) (lf 50031738707979) (lf 50031738707979)) (node (lf 7010591510958326464662) (lf 139652339056726) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 8190993956846249820172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007707) (lf 1153025968278323222) (lf 1007707) (lf 1007707))) (node (node (lf 10773132748219717271556) (lf 139646903238734) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 17114325175) (lf 137998105337868) (lf 17114325175) (lf 17114325175)) (node (lf 17248805081) (lf 8191029986742780477454) (lf 17248805081) (lf 17248805081)) (node (lf 3162383) (lf 936857579513495584) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1138823) (lf 3244315) (lf 8560081973902582349860) (lf 1138823)) (node (lf 6715398561535624495238) (lf 1080983766262743130) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13758963909) (lf 747674510601535500) (lf 13758963909) (lf 13758963909)) (node (lf 134156257886372) (lf 7674593210272011567118) (lf 134156257886372) (lf 134156257886372))) (node (node (lf 10403029131) (lf 3457357) (lf 1153040263674527792) (lf 10403029131)) (node (lf 130304007577741) (lf 981886979388424244) (lf 130304007577741) (lf 130304007577741)) (node (lf 112713566560397) (lf 882790196004290586) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980517101) (lf 855765297221861396) (lf 16980517101) (lf 16980517101))) (node (node (lf 14161207443) (lf 3424633) (lf 140750642446404) (lf 14161207443)) (node (lf 3959873587) (lf 12483231802) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726248130400632900) (lf 999900278990553144) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007219) (lf 747680004065984534) (lf 2007219) (lf 2007219))) (node (node (lf 12684845205) (lf 13691297868) (lf 12684845205) (lf 12684845205)) (node (lf 1531963) (lf 8486484170782192386124) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 76971988221964) (lf 1794139) (lf 1794139)) (node (lf 1139548161054703804) (lf 8560117997202043240474) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1220741) (lf 3260711) (lf 140748494962724) (lf 1220741)) (node (lf 11342766245) (lf 100067101294636) (lf 11342766245) (lf 11342766245)) (node (lf 8486466154191170060422) (lf 747675610113163278) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1108016365720617126) (lf 8560117990604973473806) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 13758472331) (lf 3211609) (lf 855785090444673080) (lf 13758472331)) (node (lf 26941189316623) (lf 1135019264605519924) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364581849158054887438) (lf 122052435230752) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7449927727) (lf 6494001592850987663380) (lf 7449927727) (lf 7449927727))) (node (node (lf 12282175639) (lf 3441023) (lf 140751447752784) (lf 12282175639)) (node (lf 93091568007182266614972436) (lf 116561923440716) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1761367) (lf 972881979761164350) (lf 1761367) (lf 1761367)) (node (lf 16980549845) (lf 7231862349700968775702) (lf 16980549845) (lf 16980549845))) (node (node (lf 14966513807) (lf 16107217008) (lf 14966513807) (lf 14966513807)) (node (lf 9224227824150620029082) (lf 1144046255204073550) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1126021967331803290) (lf 7305739392490930634764) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 9445881521099197104318) (lf 936839987327189024) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 139269) (lf 3522869) (lf 1153025969352065062) (lf 139269)) (node (lf 3959775267) (lf 8855473077860397006892) (lf 3959775267) (lf 3959775267)) (node (lf 14564270279) (lf 747678908648046612) (lf 14564270279) (lf 14564270279)) (node (lf 1080992019110232232) (lf 1153030365788028942) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 783705509597364358) (lf 3318163) (lf 972878680756518968) (lf 783705509597364358)) (node (lf 105015105904783) (lf 117659958689846) (lf 105015105904783) (lf 105015105904783)) (node (lf 16174948557) (lf 828753597545512998) (lf 16174948557) (lf 16174948557)) (node (lf 132507192074449) (lf 7010591491709087449108) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3825475609) (lf 11678031918) (lf 3825475609) (lf 3825475609)) (node (lf 101717107957911) (lf 117661971955796) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804653084887) (lf 999917871176597592) (lf 135804653084887) (lf 135804653084887)) (node (lf 16577781975) (lf 7010591492808599076886) (lf 16577781975) (lf 16577781975))) (node (node (lf 2617548835) (lf 981896874993221637) (lf 2617548835) (lf 2617548835)) (node (lf 69823216705583) (lf 9371981935014948159574) (lf 69823216705583) (lf 69823216705583)) (node (lf 1576312102422495310) (lf 7231790287708884205582) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3178761) (lf 936849882931986464) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1384581) (lf 3162431) (lf 846773493143404592) (lf 1384581)) (node (lf 33538124849165) (lf 981880382318821422) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698504331) (lf 792716004433461270) (lf 14698504331) (lf 14698504331)) (node (lf 1941707) (lf 6789077440436839301140) (lf 1941707) (lf 1941707))) (node (node (lf 14026940557) (lf 3506539) (lf 1044938474623041596) (lf 14026940557)) (node (lf 97318524526737) (lf 9371909859828724056118) (lf 97318524526737) (lf 97318524526737)) (node (lf 14295916691) (lf 972874283179769904) (lf 14295916691) (lf 14295916691)) (node (lf 9445818464106941382832) (lf 1153025968144105492) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1270064576834265098) (lf 8053489671) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 9076653869361651826838) (lf 138553095848026) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426882073) (lf 6493920523659648335884) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056411) (lf 8191291199919214952470) (lf 2056411) (lf 2056411))) (node (node (lf 774711505958748292) (lf 1035944471588290644) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 4765294659) (lf 16845135904) (lf 4765294659) (lf 4765294659)) (node (lf 17181688024) (lf 738668406630514702) (lf 17181688024) (lf 17181688024)) (node (lf 3293455) (lf 114355383959584) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 155655) (lf 3277077) (lf 140751984590880) (lf 155655)) (node (lf 88858040197222780681601030) (lf 1135023663390621780) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14161600707) (lf 138001326563388) (lf 14161600707) (lf 14161600707)) (node (lf 811043) (lf 891790796242812942) (lf 811043) (lf 811043))) (node (node (lf 1384601) (lf 3195205) (lf 1153025970023153712) (lf 1384601)) (node (lf 97318390292645) (lf 981880384332185646) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 891795196235792406) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056363) (lf 8559964871516177481748) (lf 2056363) (lf 2056363))) (node (node (lf 1812127763) (lf 3457393) (lf 1153035866567475262) (lf 1812127763)) (node (lf 132503030833297) (lf 9371981917422762115126) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569875) (lf 140749300523056) (lf 14698569875) (lf 14698569875)) (node (lf 958515) (lf 8560181044298291658772) (lf 958515) (lf 958515))) (node (node (lf 12550627475) (lf 12214919222) (lf 12550627475) (lf 12550627475)) (node (lf 66524279136297) (lf 139653412798566) (lf 66524279136297) (lf 66524279136297)) (node (lf 12691900403601495457816) (lf 8559955859918876213260) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 14020088513050675347516) (lf 792718200034033690) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1335435) (lf 3277089) (lf 7674692301558441803812) (lf 1335435)) (node (lf 1384489) (lf 1135039056419192944) (lf 1384489) (lf 1384489)) (node (lf 56630151028807) (lf 882782499422896140) (lf 56630151028807) (lf 56630151028807)) (node (lf 108203214782563297027211302) (lf 7231916388498450808846) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 13624270987) (lf 3211601) (lf 7010609525898806263864) (lf 13624270987)) (node (lf 6936768500368374268044) (lf 14227767348) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062963875027697860) (lf 140747823931418) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1941677) (lf 999880487445200916) (lf 1941677) (lf 1941677))) (node (node (lf 10182981044251920580612) (lf 3219847) (lf 8560226107782356140102) (lf 10182981044251920580612)) (node (lf 12282388627) (lf 102262635085882) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 891816086956720188) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056371) (lf 882787994900365334) (lf 2056371) (lf 2056371))) (node (node (lf 12617728148) (lf 14228185172) (lf 12617728148) (lf 12617728148)) (node (lf 94905178124558541550600218) (lf 981901273039798350) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398212635) (lf 6789149493632830849036) (lf 51133398212635) (lf 51133398212635)) (node (lf 14093884496544365527102) (lf 792723697592205344) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 188423) (lf 3522861) (lf 1153018272770555942) (lf 188423)) (node (lf 12416524453) (lf 116559775957036) (lf 12416524453) (lf 12416524453)) (node (lf 5436416071) (lf 891790798189281294) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642313) (lf 855762000700489742) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13758734477) (lf 3359067) (lf 7969876246530466807864) (lf 13758734477)) (node (lf 91277957943850287122169894) (lf 1080981565829988404) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843434569) (lf 828752498033885220) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114734831) (lf 747678908178284564) (lf 17114734831) (lf 17114734831))) (node (node (lf 118209782145171) (lf 131950455947269) (lf 140751984623704) (lf 118209782145171)) (node (lf 34638441930791) (lf 13691191372) (lf 34638441930791) (lf 34638441930791)) (node (lf 65427317923927) (lf 999906876060319812) (lf 65427317923927) (lf 65427317923927)) (node (lf 8121147479) (lf 6494001593950499291158) (lf 8121147479) (lf 8121147479))) (node (node (lf 122058542629014) (lf 1106040) (lf 122058542629014) (lf 122058542629014)) (node (lf 33539064504365) (lf 9371909876321398472788) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725718605901) (lf 1153022669072302092) (lf 68725718605901) (lf 68725718605901)) (node (lf 17249050865) (lf 882802288551657504) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 598033) (lf 3522871) (lf 1153035864956862502) (lf 598033)) (node (lf 11611234443) (lf 102266258800686) (lf 11611234443) (lf 11611234443)) (node (lf 14564335817) (lf 882786897469407252) (lf 14564335817) (lf 14564335817)) (node (lf 892971) (lf 8191327224318187470862) (lf 892971) (lf 892971))) (node (node (lf 5435957263) (lf 3457383) (lf 1044936275599786040) (lf 5435957263)) (node (lf 8781442908838841073806) (lf 138550679928886) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728595) (lf 936839988602601510) (lf 1728595) (lf 1728595)) (node (lf 141303419347153) (lf 828743701471100948) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14563877015) (lf 1080959577006932014) (lf 14563877015) (lf 14563877015)) (node (lf 135802102669463) (lf 138552693194836) (lf 135802102669463) (lf 135802102669463)) (node (lf 122609976533143) (lf 1044957166320771166) (lf 122609976533143) (lf 122609976533143)) (node (lf 66527500640313) (lf 828744800982728726) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013854883) (lf 1135019265209892940) (lf 12013854883) (lf 12013854883)) (node (lf 12819325111) (lf 1035947769116541018) (lf 12819325111) (lf 12819325111)) (node (lf 17114587351) (lf 675618011578810382) (lf 17114587351) (lf 17114587351)) (node (lf 3326217) (lf 140749836845088) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548875) (lf 3211543) (lf 140752387293216) (lf 548875)) (node (lf 100617059377319) (lf 1035945570965700694) (lf 100617059377319) (lf 100617059377319)) (node (lf 97926090784102505085681668) (lf 138004279394403) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15637979301) (lf 140747018076174) (lf 15637979301) (lf 15637979301))) (node (node (lf 1138699) (lf 3342661) (lf 1153029268558086192) (lf 1138699)) (node (lf 95119232770189) (lf 918834384642424884) (lf 95119232770189) (lf 95119232770189)) (node (lf 59929625468941) (lf 84669039378458) (lf 59929625468941) (lf 59929625468941)) (node (lf 8389533805) (lf 6493947549655459119124) (lf 8389533805) (lf 8389533805))) (node (node (lf 5570256915) (lf 3424627) (lf 7674737355146901635140) (lf 5570256915)) (node (lf 1080961229026328720) (lf 112162668904506) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 48933972369429) (lf 855785090914435128) (lf 48933972369429) (lf 48933972369429)) (node (lf 811091) (lf 1044916484390486036) (lf 811091) (lf 811091))) (node (node (lf 14698373275) (lf 12482723845) (lf 14698373275) (lf 14698373275)) (node (lf 11511025036863824265240) (lf 16912449656) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14564384981) (lf 6789077436038792790028) (lf 14564384981) (lf 14564384981)) (node (lf 14020088509751603462204) (lf 1153018271965249562) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1597603) (lf 3227941) (lf 855774095328395300) (lf 1597603)) (node (lf 7046766631) (lf 1144052852743716988) (lf 7046766631) (lf 7046766631)) (node (lf 98530627489893313900199942) (lf 1044912086344032268) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608413863) (lf 1153018271159943182) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1155085) (lf 3375445) (lf 7969840217733447778360) (lf 1155085)) (node (lf 8707709974640019669132) (lf 16107044916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062963875027648652) (lf 101161713991712) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1957999) (lf 6493992585651732906004) (lf 1957999) (lf 1957999))) (node (node (lf 14295441557) (lf 3441021) (lf 140750776664134) (lf 14295441557)) (node (lf 33538930286629) (lf 9371909862027747311674) (lf 33538930286629) (lf 33538930286629)) (node (lf 134704470204565) (lf 999902478013808700) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389599349) (lf 82469546360854) (lf 8389599349) (lf 8389599349))) (node (node (lf 10403111055) (lf 14362402902) (lf 10403111055) (lf 10403111055)) (node (lf 105016045559979) (lf 1135024762163740750) (lf 105016045559979) (lf 105016045559979)) (node (lf 104576584825608357357961290) (lf 7231916387398939181068) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141304358953151) (lf 891802890870751264) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1237127) (lf 3244337) (lf 828753597075750950) (lf 1237127)) (node (lf 15637881001) (lf 131952938975276) (lf 15637881001) (lf 15637881001)) (node (lf 5973286981) (lf 1044913185855660046) (lf 5973286981) (lf 5973286981)) (node (lf 16175145191) (lf 8191237152325639897102) (lf 16175145191) (lf 16175145191))) (node (node (lf 9961448974183116652550) (lf 3490139) (lf 7969885253729721565240) (lf 9961448974183116652550)) (node (lf 97318524477583) (lf 837769591484006454) (lf 97318524477583) (lf 97318524477583)) (node (lf 12396716465226540220488) (lf 891802892817186852) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 17114718383) (lf 7231916391796985692180) (lf 17114718383) (lf 17114718383))) (node (node (lf 1677910037) (lf 954857687928700972) (lf 1677910037) (lf 1677910037)) (node (lf 34638307581975) (lf 14362001486) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641372183) (lf 108858295681094) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800631) (lf 8191102048734865047574) (lf 8523800631) (lf 8523800631))) (node (node (lf 158331889188880) (lf 16912539772) (lf 158331889188880) (lf 158331889188880)) (node (lf 12685107373) (lf 9372026969911710318676) (lf 12685107373) (lf 12685107373)) (node (lf 1567320846287716428) (lf 1153035863212032012) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 3227907) (lf 999895880608120864) (lf 3227907) (lf 3227907)))) (node (node (node (lf 79791760605869320014184452) (lf 3326265) (lf 6936804530807277813808) (lf 79791760605869320014184452)) (node (lf 12550758563) (lf 117659421818926) (lf 12550758563) (lf 12550758563)) (node (lf 5302231115) (lf 999880487781253140) (lf 5302231115) (lf 5302231115)) (node (lf 909355) (lf 8560289127390813863950) (lf 909355) (lf 909355))) (node (node (lf 3288604689) (lf 3260777) (lf 1153025970828460092) (lf 3288604689)) (node (lf 1450033) (lf 9371864823832450269238) (lf 1450033) (lf 1450033)) (node (lf 5839151171) (lf 828759095103651888) (lf 5839151171) (lf 5839151171)) (node (lf 141303419314353) (lf 7231970434992514236436) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 972878684850667668) (lf 1089588) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 105015642742935) (lf 131955757547606) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571222) (lf 6493893502061884063756) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643491687329514818043960) (lf 7010609507207108591638) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 29140078338083) (lf 119855693643854) (lf 29140078338083) (lf 29140078338083)) (node (lf 17114325179) (lf 9372081016405773746266) (lf 17114325179) (lf 17114325179)) (node (lf 17114587355) (lf 6789077437138304417806) (lf 17114587355) (lf 17114587355)) (node (lf 3260685) (lf 936853181466918944) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1204357) (lf 3326231) (lf 6789194542823244169252) (lf 1204357)) (node (lf 127005338427555) (lf 1135024762768031830) (lf 127005338427555) (lf 127005338427555)) (node (lf 117111747289283) (lf 693631315072991244) (lf 117111747289283) (lf 117111747289283)) (node (lf 134156258181284) (lf 1153011674090078222) (lf 134156258181284) (lf 134156258181284))) (node (node (lf 5033271307) (lf 3260743) (lf 8191291214212866113584) (lf 5033271307)) (node (lf 130304007577765) (lf 918836583665713204) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114897932) (lf 828747000475746330) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8389500973) (lf 792714901499150356) (lf 8389500973) (lf 8389500973))) (node (node (lf 14161191059) (lf 3252619) (lf 8191291225207982391364) (lf 14161191059)) (node (lf 3691421747) (lf 119859250413626) (lf 3691421747) (lf 3691421747)) (node (lf 51133264076821) (lf 972878681226281016) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023669) (lf 6789095455934860443670) (lf 2023669) (lf 2023669))) (node (node (lf 14698111115) (lf 918836587491065914) (lf 14698111115) (lf 14698111115)) (node (lf 12416630936) (lf 1135019264605536332) (lf 12416630936) (lf 12416630936)) (node (lf 14564368585) (lf 828739301008474124) (lf 14564368585) (lf 14564368585)) (node (lf 9445872513900345131196) (lf 7969822186842263846938) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 303109) (lf 3162407) (lf 1153030367264423972) (lf 303109)) (node (lf 3825606697) (lf 918828887084269612) (lf 3825606697) (lf 3825606697)) (node (lf 127008023044291) (lf 693632414584619022) (lf 127008023044291) (lf 127008023044291)) (node (lf 1108016365787996326) (lf 7674674275065304383502) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 9887797121270329483268) (lf 3473751) (lf 1153024871048380472) (lf 9887797121270329483268)) (node (lf 34637904994347) (lf 1035940071326974004) (lf 34637904994347) (lf 34637904994347)) (node (lf 52232238784527) (lf 114355853721632) (lf 52232238784527) (lf 52232238784527)) (node (lf 7584210991) (lf 738671708923527188) (lf 7584210991) (lf 7584210991))) (node (node (lf 10256777027746147745798) (lf 3359103) (lf 8191327260602071187536) (lf 10256777027746147745798)) (node (lf 64324987297813) (lf 1135009369001230394) (lf 64324987297813) (lf 64324987297813)) (node (lf 9002984002601856041108) (lf 140754334220348) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8389566517) (lf 6493992586751244533782) (lf 8389566517) (lf 8389566517))) (node (node (lf 14966546575) (lf 15436128358) (lf 14966546575) (lf 14966546575)) (node (lf 105015911276699) (lf 1135026961187029070) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825607806998102042) (lf 6936804511016068513804) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9445881521099734106334) (lf 792724797103849504) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 204807) (lf 3391797) (lf 846767995585265702) (lf 204807)) (node (lf 3959791659) (lf 1080958476085739564) (lf 3959791659) (lf 3959791659)) (node (lf 7047159881) (lf 693635713119502356) (lf 7047159881) (lf 7047159881)) (node (lf 132506789404841) (lf 891790797719519246) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9731956875) (lf 3162463) (lf 8191291218610912624696) (lf 9731956875)) (node (lf 131403519221903) (lf 112162400469046) (lf 131403519221903) (lf 131403519221903)) (node (lf 12396716465226405969936) (lf 1044925280483565604) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 13577312605488510992464) (lf 8191147083631627206676) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2214797333) (lf 819750798753185838) (lf 2214797333) (lf 2214797333)) (node (lf 93696104730988573316399126) (lf 983118) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610110882003) (lf 114355853819984) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114783975) (lf 8560081966206000955414) (lf 17114783975) (lf 17114783975))) (node (node (lf 158331889188880) (lf 17046757502) (lf 158331889188880) (lf 158331889188880)) (node (lf 1564735) (lf 9298140915524447191126) (lf 1564735) (lf 1564735)) (node (lf 69825364451415) (lf 6051198666989325418510) (lf 69825364451415) (lf 69825364451415)) (node (lf 3416479) (lf 855785088431357984) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1646727) (lf 3473723) (lf 8560118009296671146032) (lf 1646727)) (node (lf 33538393350181) (lf 11677925422) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698520779) (lf 82470016122902) (lf 14698520779) (lf 14698520779)) (node (lf 109412288176133264657432618) (lf 6051207677487115059220) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11879456911) (lf 3391851) (lf 936852082760745020) (lf 11879456911)) (node (lf 11215841098488869093392) (lf 100063611830326) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430150867) (lf 891809489886953520) (lf 14430150867) (lf 14430150867)) (node (lf 9445818464107210014896) (lf 7674701299961603538964) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1270046982567772170) (lf 116553870114823) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 9076653869361651925158) (lf 126458467762266) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 1152999579327774732) (lf 1777753) (lf 1777753)) (node (lf 1007675) (lf 7674728322658879438870) (lf 1007675) (lf 1007675))) (node (node (lf 10773132750418941878276) (lf 963886877416013908) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 17114325167) (lf 137998239555598) (lf 17114325167) (lf 17114325167)) (node (lf 17248805073) (lf 1153003977508569102) (lf 17248805073) (lf 17248805073)) (node (lf 3211535) (lf 999907975236206624) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1204359) (lf 3277083) (lf 1153018272636338212) (lf 1204359)) (node (lf 8486285992611741450374) (lf 1080983766396960858) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14295834821) (lf 792710506875322380) (lf 14295834821) (lf 14295834821)) (node (lf 1892455) (lf 747675609643401230) (lf 1892455) (lf 1892455))) (node (node (lf 11476770955) (lf 3440975) (lf 999895880608481328) (lf 11476770955)) (node (lf 103915460010125) (lf 1080966172666970164) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323589) (lf 891797395259047962) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175177933) (lf 891794094777696276) (lf 16175177933) (lf 16175177933))) (node (node (lf 12013756563) (lf 3449251) (lf 1153049061109858372) (lf 12013756563)) (node (lf 3691405347) (lf 138550948364346) (lf 3691405347) (lf 3691405347)) (node (lf 102762974726248130400632852) (lf 1044936275599843384) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056439) (lf 792716001010778134) (lf 2056439) (lf 2056439))) (node (node (lf 12684845197) (lf 13691314252) (lf 12684845197) (lf 12684845197)) (node (lf 34638710399003) (lf 981896877006602316) (lf 34638710399003) (lf 34638710399003)) (node (lf 52233044189267) (lf 140746883858444) (lf 52233044189267) (lf 52233044189267)) (node (lf 2089087) (lf 1153022670011826202) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1351813) (lf 3309863) (lf 6789194543922755797030) (lf 1351813)) (node (lf 11879653543) (lf 102266124582956) (lf 11879653543) (lf 11879653543)) (node (lf 1035945575462789254) (lf 792711606386950158) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1908841) (lf 1153022669206519822) (lf 1908841) (lf 1908841))) (node (node (lf 112711552835723) (lf 3227993) (lf 8191210153817619808312) (lf 112711552835723)) (node (lf 34637904994319) (lf 138546787237940) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364644900102929465358) (lf 127550328954912) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523735119) (lf 6789149498030877360148) (lf 8523735119) (lf 8523735119))) (node (node (lf 14429659287) (lf 3473791) (lf 8560289163674697580624) (lf 14429659287)) (node (lf 93091568025196665124454420) (lf 117661435084876) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232775721043) (lf 1044939574134726718) (lf 52232775721043) (lf 52232775721043)) (node (lf 2007253) (lf 7674584207470803320854) (lf 2007253) (lf 2007253))) (node (node (lf 14966841495) (lf 16107233392) (lf 14966841495) (lf 14966841495)) (node (lf 9224227824150619963546) (lf 138546787582030) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1126020317460381850) (lf 7674674273965792755724) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 9408965512754617893054) (lf 1044926379994693664) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 335877) (lf 3359031) (lf 7674737338654227218470) (lf 335877)) (node (lf 3959775243) (lf 11677368366) (lf 3959775243) (lf 3959775243)) (node (lf 15638012103) (lf 792714904921833492) (lf 15638012103) (lf 15638012103)) (node (lf 909421) (lf 936826793993306126) (lf 909421) (lf 909421))) (node (node (lf 1187857) (lf 3514795) (lf 8191327247407931654200) (lf 1187857)) (node (lf 105015105872015) (lf 119858981978166) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432081) (lf 846767996055027750) (lf 14027432081) (lf 14027432081)) (node (lf 141303419363537) (lf 7231952420594004721684) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 5972959257) (lf 11677319175) (lf 5972959257) (lf 5972959257)) (node (lf 105015777091751) (lf 119860995244116) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610110881943) (lf 1044953867785887832) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577781943) (lf 7231952421693516349462) (lf 16577781943) (lf 16577781943))) (node (node (lf 11208532131) (lf 981896877879017548) (lf 11208532131) (lf 11208532131)) (node (lf 69823216672815) (lf 9298239994716249522262) (lf 69823216672815) (lf 69823216672815)) (node (lf 1576329145188270158) (lf 7674512145478718750734) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3211529) (lf 972878680487821344) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1646725) (lf 3309887) (lf 8560136023695180660784) (lf 1646725)) (node (lf 59927477723149) (lf 1035923578652573742) (lf 59927477723149) (lf 59927477723149)) (node (lf 981896882577490058) (lf 828744801452490774) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1941675) (lf 6936651393026784149524) (lf 1941675) (lf 1941675))) (node (node (lf 14027202705) (lf 3285391) (lf 140750105575484) (lf 14027202705)) (node (lf 132503030849709) (lf 8486484158687564480566) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698602707) (lf 96763667775536) (lf 14698602707) (lf 14698602707)) (node (lf 9445818463007429755056) (lf 7674728321559367811092) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1269907) (lf 138547525812276) (lf 1269907) (lf 1269907)) (node (lf 9076653868811560468630) (lf 139652607492186) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426865737) (lf 6789068428839538032652) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056379) (lf 8560226081394077073430) (lf 2056379) (lf 2056379))) (node (node (lf 1368103) (lf 1080980467727859796) (lf 1368103) (lf 1368103)) (node (lf 13356277955) (lf 137999715950628) (lf 13356277955) (lf 13356277955)) (node (lf 17181688016) (lf 792711602964267022) (lf 17181688016) (lf 17181688016)) (node (lf 3326223) (lf 999913472794427424) (lf 3326223) (lf 3326223)))))))
set_option maxRecDepth 524288 in
private def p37650 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22ac47f88268fc3245c3f0806ea53322b40e88881105149de037927703e14a5e4108116a52b0594046455b8ab615840e548bb91762036492880c921b24b44868714a5274a4451f83c914694a461e583cd15291f8e3f1806ea51f074493ed27d1021200e4938802a51b113c2c6528b976e1f7a944c82503b14a1e42988dd0ff946ce08181368fd746cc3f5528589c60232941cb9307ba29e26b5cd6b1725218e48f8862921f247c487871490af24b442b48bf922e22fa940c8210feb24943fa527f83a222fc93ec917104935ae58f83db15cd35564738876976f249c3f54baf976e175c5d74bb797ae176c5db4ced9ad633b43108d54a4f70304156527980de07cc93bc82d0fbd216e473885a8fc71f8c09388ff100d49d62c691bd80de46f4460527382ae0742417c917105d49c607c808ca4df05b40464baf8bb22eba936c2ff24d71b241745269a2be1cd43328784a2b71de48ad453b89fe101c21c45338a661c6c29d52538efa16f42dd868124a5499e2df868b0a0e1414133926584c600c2931c40707fe14c2930c18322cf0f3c8b3523b86560ca48fe51c78ef2471a3dcd23b0f7122d648f88b4a4bf13e42dc525d91be228a92dc6b30bae1d3447a525981fe023243dc88310f5239e48488e6a39f1ddc1ed91ce926f24dc43887a38ee61e8c38683a2a4af460c49452558db20bbc17252538e421efa928c67b0cf20fd48a751d78c06475a927c74b0d721e82926c42d0c45492e125839aa4031194046515788ee13e42df51558efe45541e0915706520cac900524982ee491e4108819924a2062922c1d10892490e4139241a37a01ba8aac77f0d1209bc138915490d7245c435523f84921972436c8dd10d9488e2c79222a47b04f4046523b8e460eea91cc6b30f4123ee47d8676a46f1b1c3db52358d920b92919c7590f6d47fe3bf872906520cac8ff85c095831dfc56085baa4631dfc0c785bd0b761a24560c729078524ae39a8ac08faf1f5c495522f898a1b6a916c32323bd48ae35084dd095547ae3ba84710d2a47aa3edc7db12521e1a914c26b0d15489e3bf826b07da1b3c3df87230785489621084a6877b060c1de522389ee15ba910c71d0e5214d290fc77f04d60fb436783bb0e461efa90cc6ad243148762bb8534a43709941e79219818e0ab2463c939118d1e9e3b987a68f331cf43cc52178d7e1e9a90ac6c70f79474e3bf832323a50ef63bf832307ce0ef2187c4fb09fa00c2185c30f01060c2a2b9c76102920dfa2b6c5730e4215b2909c6c10ee61d3c1ef87a2a4231dcc3a586b90f45189e3018626a41f163c2fd478f8d2a1cd43c7520d87e61ee247bc243047a185a47ac8f70f41233e3ed88f50ced1f663ec88cea417166404652098d2a171c903c5d90ee648143c289290fb6231c49b9176a40b176423986bf0ee61c0438287a122fe16ba901c92d1191480623e91ff88f600c28fec47908ea00c28fdc7a122ff45fc46451f9a3b624f28fbc74d0bb61e8244ec909113947d6354879aa3e71b648f8c92b125a240a8f7d15d120147b627585c30b5d47ae49d87d7119224dc3ed89290b8e1e1438285aea3d31acc8f3c7730f45479639d86a30c2d478e0f383230449478613582e8a34b1a9c8d251df8ec205241bc51dda38224da8edc91f11c9476612a82f1058d0e5e1cb8676a3af10b431351d581f60c428e9c3e70775474606382aea39f0c741d151cd84b60c741d551cb89d215422f6c4ff0ec217b40a485748f431dcc3d051c989861b5a8e3c73d0f2947160b6839aa387231c8e0c939125121264848848a37f044409851bd91fe1f8a315c3ff08750b46028862b05a2087a8ddc0410142127406451b986c20e4a8dbc157020a04940e991b5900646ce493882282fb13fc2dd417b82fa002c0bd411781d2073a08ac117022a1caa8a8c75f22a1157622d84e48aaf155c2ae872aa36346c47e1823b1fa146c611b82391fc946be01e8169011946b6317845f232946ae0ef81fc8773014c1dc51a9847e08f415451a7a34e3fcc22690008773101421c42d985b20ee40f28272a34f11542288ff0a34b1dfc132868aa34705b4235919c9f4b08ac1188fa4a34300ec15184a3019146560289194a33f08e411a8fa6a33b0144120808ca33708dc1c751998336067c74d519784c21ab423b868aa32b0884017843ca327014c22f808ca023404436a9002a3231dec3ab872a905b249c416518f847a01440ef8220a31b014411f82229123249444844d989b202328c5c5eb0bf91e5e3bc86a30e761e5a8c4c4690119461e8c2878d12521f6c438890b074619cc38a51858cc2199c38a83a3032f243c48f88748327064c0cb8030a30724e443851818ee60c743a783ab22de1e8a8bfc7d71275454e8a985c0a2fb05242b7517b9022245c3fc51798ec21caa8bbc7730d7e11cc3d0870b0b5d45d6210861ca2e71cdc34b83cd0f0d45c63b987a50f4e1c0432f8786a2df24ec439c92d10e545b618c83a2a2d7119432e51698ee6231c46487db0fae24a449d87850cbe1e828b3c265077d45963fa8925114923de33b893b072f24b447b4395872e021c1ca51638e5e1a543c35161863a0ea28afc77509d617142d7515d927224da8adc73d0f3945663ec8940a2af16fc39483c0a2ab16fc8a9c5050a0e00c28a8c6cd043618f28a7c75b0f7d453604080870625) (ReplayFast.packedGroup 6 0xe9298cc6cb0eae11742358634a62f13dc2984ffba0063fec25a8e0ea62b38fc73987671cd14c4e121821ca62305a41c9530fa40616ba986c40f111e01ba985c5790aa14c26351873b0f294c1e49c8769260b238448c5007a00e3fec2a58f34a607243449d53018fb223f296fc6a325bd4bfe3eb891aa5fb09941e052fb849e197297cc24b07254bde276857922be4bd62a888b511954bce11787e0a5e309ac1dd52efa5d616ca429c7df10a60be2976c93b240623ba7bacf750a964422975d1c30f194ba611d822d12494b9e2108530a2b3480c3eb9158a5cb1f343fb52e3827220343ea52e18e7e185296fc73b0c294b7621084f70b1e1cfc29852258d4a489296dc67d0f294aae34a8784a54b1a9439f84210c294a7e35191c6a4d31cbc933c6950b8e49348e18784a4b71aa43ca524d89da171c906c4710b5d47b627591d988e616ba8e8c5e109fe16e28e6c25b075546e6126865c913f227c8d9c8b50aa146ae12a88faa30f0ffc21e51858af21da2477c47111dd460601992aaa2ef1df4933516d8ee6496a8b0c771230d45663b89268a2a71df48a9505d807e46aa331c663230924e63a8924c8f731dec3dc492d8bb245da493c3db230124963019158923f1d8482e491d8ef6483248bc77722d9245602391b29227180c94f49118ef64a922d8c7730b61242e0b291b892131adc8ec49078d5a474247fc3d9239923be3ba91ec874f1ddc1d34125806a0492311c6030c4507ce01b81f283eb00dc0fa41f1806e07c2208c0390821103e01c840e882700e420940b5806602d2058c033016102ce01980b2816f00cc05b4139808e04e209bc047026d04ee023813a826b011c09a4129806a04a2067c045019d034e02280d281a3011406840d5808a0352104c0490411082e024820a840f0124103420d80920832095c0350255105601c841483ef00dc0fb4127806a049a476c77722c110c602584308867012c219442f809610ba21ac04b08691e963b987a48c4b180c31247e792721f9a470c93911c1217e49c885e8fa323fc3e8488b91fe222a41ec8ff107920c647f88308fdf23fc3f748df91fe23ba428c8ff10a11fee47f87fa915723fc455489791fe225a3e7c9170f9d225648b88ec9113245c444483b922e20ea408c9171021201648b88049107245c44a48679106219a42ec88310b9211e44188469173237c45c48fb921223ea479c909120d235648f891c90b3247c42c48b1923e22c2440c88111a9223e440888e91e3220447948c591022312456c8811159226e440889a91bb2374478487f91ba21fa429c8dd10a520fe46e883e9067237441947cd924e1f32443c927110d206e493881a8f9724943e548d7924a235a43ec92510f920de49288368e2b245438a48fd92261c5247cc9110e291f9e48587148cef23f433b47e591f219da037c7e700dd1f7e3f2806e8fbb1f7c03747d58fba01ba009c7d500251f463e880128fa71f4c00947cf8f9e004a3e6c7cd0025232649d892d119216da90bc773242d0e8e3bb83a287571ddc1d543a58eee0e921d4c77707511e163b887848f1b1dc43c6478b8ee21e2a8b1c77122c51ea63b987a88b671dd42d945b78eea16da2d7c7750b5d16d63ba85b4a58f014c963521b8d5a486a95dc69f257514ee029853aa2cf1dfc8b352618efe4982936c26124d948563bd9214a46f1dec91b52338ef648ca8f1c05123c50b4611f82d08f331de43cc51bf807a46fa315c0530c5547d63bc91f4a3ef1afc8fb417d8efa05f216cc0a905b146b612191aca34303f48d0421d80a2087210fc051043d08860288220844b0144112443d80a610f2220c053088110ee029843a8873014c21c443f80a610fa3ddc77b0f751ef63bd87bc8f6f1dec3db47bf8ef61efa8a7c77b229d088e02882228b7b1df42de45bb8efa16ea1e1c77f078517063be85c08b731df42dc45bf8efa16fa92fc77d24bd037602680dc8297013c0a540c980760322098c03d026107f601f81fc8847010421143bb8efe0eea1dfc77f077d0f063bf83c0a2e71dc48b9479d8ef21e723cdc7790f351e563bc879496671dc45994bef8ee22fba8abc77d22ad4abe35092aea5b309ec13b8da48f971f2c00952d781de03cc7ee52d5814e1a2a969c06f024a200c3ef52d1971629e41788a52a59f10f4203872a8a0714042818030a59b0ddc0df837aa59700b4012847ea59306b40d3809d019143ce879862120ad456635c862491471dcc35f84bf0f52456445152c7880a10ea599c7750eee2cca2b9c32307ce15ca5f7c7750ee62fba8bec0530ad941762f4917c9c93392415e905ca58b1174231840aa58705b41c952c1970a10b45b94fb39f663a9c1998fe28fb71dc43ed52bf8c061af43a982050c4924de3b889368f0f1dc43c348459212211295ed02b1dea0ccc85b52bb8076010426e84aea57311cc8af47898ee21e228b6c25b22d94ade144868aa56b07fc17782c6a3831b1437b45b189da175c2d849378f0e470449b48a192122282959c5d70f4121c601e803b03591f6e3ed8870a5631ddc12d83d907454a8601d803f25414abe01d803f05fe098415552ad8d061bea0cbc1970e294a2e945806ea55701bc94580b6a543099495052a98d060aaa953c6c50c6d4a962f89236a54713e429c48e591ca247c44f52a1879e0aba94fc6b90c454a7694c84d4a537)) (q (ReplayFast.packedGroup 6 0x15a4395836d03ce01541108243048239cc71f8767138901560258e5d0a7a39a40248e230c5e39cc02a8767287638fa93fc1d71046200c092405580aa015c02d927f0b1552b673480491c46012c72e94ad0c3e18bc73980491c46015402b805b00b250ec71f876703ae209444a864ca95b0124711804b1cba314c8c394ad231e46b430d54ad86e60db43958407088152ae0448087087a465420393f386e64fcaa54c04b1cba015402b805b029614f42b081cf1cd2209445f8584a37f058c8df54a78e7a496aa52c23f049a18ea989c63d262618d2a51c61d04921852a50c6eb0dc61a2a0e6c04f009a07328a9d1ff22a5527e23b85bca2a706648a983c2a3ff1ca48ff51538d1209bc1389152a93b13b42db549b87d2453a997c4eb0bb24cbaa4cc74f23cd5176a2e8918a6d324643b6524da49a171c9b446ffa64e1e8237ec6ff0cf21bf2a4bc69f09ba1bd249cc603127152568e185b4a9271e148e191d8a9231e14a47d2ff0ed1523618b87550fcd522e3118769084a15dc2b5548980560872a43c45b087d4c1e35a86030c824c1aa42c8e11251520e49888f30dad47fe2e0847d23fd4ace3a692b2a7171dfc9c55481927a23543b4517590f6250c8f345e18e7e45d20bec5e102f951fe1228308a8fb178499d484d81d60bdc0588bb7109951ee8f3866f0745143e42c88d5121e0cec287876ca8f31dac46a8904a8ef1d7431a54758c9e1b1437a547391f623e2a38d3ad23cd51be2f187b6a8db0c5c3f3546b885a47dc2ed893f28d3228425d546784ae0e8aa32c63f05de1b62a31c47122d951860ef821ca67f1ca4a27933f07814f1e9e3893ca8bf45748f3545da2ba1e82a2dc73707921e1a8abc18f22ad51662108538a8af1cd43c2545587ea052aa29c0e3039d07c619981f0a8a3052c94cc11d02361caa3ffc89b0ffd12be36682e4895312bc33e84a889a303c494c84d0a89f0ca413783c0a89b0e3ca25c86d1011512622283fd024e5064207544790662232a22c6210411510e01380c90e7e51060fc943f8d4e185aa1ec0f1251150ee0b2824106ca0e62a1cc80d026950de01980ed0fa918a6314843aa86b19fc34484aaa8671b9436e868aa86349fc2c2542f88be18bc21d48179136205aa16c6cb0f7d50ae44787f2a73b021c9ce5429826a509e0088206a84b13e40c285baa847117c21f542188ee497aa0fc7170e4214d2a0ec6cf07ee1ef2a0dc6790d0212aaa0cc88f1015505e41681f2a3e71a3c8f9541588961f82a09c08b062150463af86cd043618daa07c67d0d120aa2a06c49b09461a2a1bec233006e011c0a9924086eb0df43918374a817148c294872aa81327ac2ec89f8a80f013c02681caa80b239c47c540381ea4f22a00c8050ff14ffe1ff84230b1e4c729fec11f0e554fee0818126a7f30d0c10553f78ac24c729fac36706ba1caa9f9c36d0e554fc60f993ef90661fc29f6c82f0fda02c29e7d3cf0fd94fae08281268acf159c21c53e9901e200c09353e7801602ca9f2c103024e20044068914a7c701ac03681f527be04aa9f0c83710554f7e4198808a7bb0d2c0ee820aa7af02449eb53db976e1fda9ecc6a70d160a3c30b53d781a24f5c3fb481d820e05e409b881110394f5e5db80b28f471ddc9ea88fb10ee24fc3d153d58e121c449e9d1e727a345bc1d151f3a3e61e129e7c811026d48060209200a79b4a4c55993cb94a60f1c58f53c9813603229e3c8d50ed54f1632f91e6a7871f9c48c470d8e1a0e8a9e0c10702694efe07280e31f954ef60b4839aa777026406853b981e2039c6ff44d3806a00e401b8eb2899f133c03384d2a76f145c0934ac58e621ccc56253b5a5fe1e229d9c5030add4ec63a5921123f2244a9d7c7290add461e22c9186a75b235449e53ab83ba07c29d4c4250aa94e9e3bf832322f14e6e191939aa74b0494401880ea7471b043d453a190b20cea9cfc72f0f111fbe3f78806a73b0204188539b87ca4e6613583c2a72f1d0c3d247b987da1ee29cac21b06fd4e4e18b8352a72309941e783baa71f1a0c1e1538d83da0d029c5c3230e554e2633a83aaa70f0f2448b53858d821e9a9c1c7350f1124763ad86cf12394e063a2890ea6ff0c9410f537da4ce2d12156c26105594dee13082e8a6f303a405b537788e61b0c26053758f0a47743d253738eba1caa9b8c6710b5d4d9e39b869726cd4dbe34b8784a6db1cdc955536b862e1cdc3a953698d2a4baa9b3c3cd0f191d4e3018753121d46ae36191aaa6cb18fc31b53638e6e1e229b0c7e712514d7e0789243a486073a980c4ed260249329aec68905594d6e31f86168f731b3c13587b8a6b319a43d053578e7e14d29aac52b0bf54bf61e792fca00b17e4802535385421a2a985c4e926154d46353861ca69f063c8aa534d88ee4cd29a5c25706320ea29a4c6ab07a61e729a3c6ad018e12ba9a2c7d912821e929a1c93b0fae1e129a0c26f267f09c4187533d89d64cba99dc4770b714ce62018422a66f1d5c36587b6a66b1ab406384aaa2d345a42d786650cda1e148ee87a0a6671ce4487532f8e6a17148ac91690b5e24ec9975331a2ba16bc997c66d0f414cb631f84250c694cae869854b1ed94c8631a863b0cf21b3447b932104394ca62bb8768a64f47743c353258d9a18d2991c1e303f94c860ef8616a63f0f2498d531d87fe10e298dc78724ae) (q (ReplayFast.packedGroup 6 0x52aab8c90d10c20d422c3d5710845160e2c1806b0b0d572622980f30fa9571e39f861aab8b119c2cd479d8d521e72460c8df1181570e1b38398ab83149c297872a80ab01542c255bf8ece0e42adec75d0c7556ee0458089043a00ac0a555b9845e56de0ee81f2ab6b03dc06e94df25a950ae0368065016e50ac20840d3801e034aad9c4b701a94ede082815b276d56c611d95af82c21f82ad6c6a10df156ae0b087670b1956a63f58116ab4f0ccc09555a58a3646d2ad1c48d27ad56860b881a8ab3f0af4a6c559d8cf21a0c154559b90a2209aaccc0f901b94ff607e93fca31309348c45597815602a434555958e7e55daac9c0ff049a1bc4186488b889a1454242888b081d56462378490ab1f47c436d558d88b610eaac5c0e32511562634e91c685d71fd440680d1001604d2171c2eb0d060b8aac3c6cf0d9629faac2c6030d62233a2c4c6a30b11560e4a187a6a5e30c8c97855818e3a0de2983c7510af24c1a89bc68f28b544ae39786fe924f096c4934e679cce44dc25a912aaaff1b1431a553d820654f2abec44d07fa12cc1b153fb829e4feaabdc8c10b1555e65db9548aaef1a6c30b53fd89420322090c12127f955d62459573812255ca2f0c6a50bc155ce07080b2aae31a9430b556f851e1a2aaa2c4b32a8955b60ee8206aad700e42269240aad352d4059556788ba0232a83c0992a0d55960a888e2aac7226c0375561904e0742aafc45124850ac6016955e854f0a9c33f82b0aabf158421c555d8272205c219488b91161612a7fc43329fe104a8b2d16509a9556e3178220aab3116c21c555782da547aaaac45f0879554ea5481fcaaa305b4aa7c46b0b35553622f8438aa970ffc22c8422aa93024c059554782ae54b2aa2c447085d550e0a8928f026d5506127808caa7f13e42df553d829e534e9f494d2aa7709041c95539896e4f5aa9bc09101c20342a9ac44d2a4a54baa99c8032a5d0dae1b583710e5554c622e8438aa5f208c0ec552d820646d2a95c485081d474e13291d286c7153c217435986c60d64395552987d65312a93c249232554965db88872a35548e3ad87baaa4313e42dd53e58a9e4f92a8fc24f073554769fa814aaa371234207800f016550560259414aa33078c196544b802a0074046519b82b20cc48cd944b0255545e24680b291c7011c9214627921a238c313530d80960ff49865515809600e42229242aa27055c9f55511813e0284345550f806a0764411882510061f840038126aa1b12dc068550b81e2039c7005509858a033a82ec23d20b9541e25a80d0aa0b0af406755038106022c064802908451f8e01a87e2a95f1a84a5753c989464f22a80c44507fa10bc20794ff910e224aa7ec3f507ee087216bc2cb05ae1a2aa7dc54b026d53e607e849b01420322a7bc1050666049205ac279016953d604380890c5e1972a79c517286121b63ef886d071d53c6024844b0c421f7c41f820aa9df0544083928f026953b6082815b0a2e52c6a588126a9d710fc220808529d300a406e54e7845207740fa54e5849e091c30b53e5829e4f92a71c0ef2485538634f84aca9bf029416580dca36b07448da8126a63b116498e518981fe4622a6ec2cf043e009c06e54db8072113c92054d98132033aa6bc33102b20492a6ac14f29a7040c09a54d1866a4eaaa67c807024d533601f803b055d532e07494c9812602c293bc1dd24ed531e3ee88030255531604d80dca987204c09b54c191f621dc1d454bf810602041cd54bd8112022c1cd48bb826e22ec2c254bb81c24902a5cc7f5019d52de0748093016252d63f581d0a967054409b46758cea16d2a57c3070df552b646e87dea9572edc05851bd860a093c37b4a0385fe1bda4bbc24f072518ce1e985898e761e7202dc6b30e86479a004c047001237da02cd1bd0b09015644b88c08013314c0248e23009639744bb863314064a64317800900aa39a44be836d0426502ca5540558092388ca1d8e3f18a6012c72e89770c66280c94c862f1ce6187c02b805b00b21d9c32688f111be21bc46080550b12052c1a1839092ef00240248e23009639740278c5312ee0dcc1b694ad0e7e1592a56c73f009639748c380491c46314c967808b08be52ae30d905d29531a9c30a49778092388c0258e5d18a625dc110802b03ce280c2b294ab0295280e39f800892fb059c2b0814a92ef0124711918f1c2e012c72e808b010e25dc7348561087a00b40a549778092388c1208e3f048639cc04380090a161d9c4be83331bca0444a548e0e8b130024285805700b6059c2c68e6880ab0024285804b1cba015c02d853d0ac2162473440098096397400489c51cd100268df8de50092388c00483651c7e01544bb8519295a39424bbc9770666385c3068e730ece280aa56d1bf1bca52bc02a400980aa012c72e94ad0ac239a48df8de500123944a57c60b295e39ca004d1bf1bca012c72e94ad0ac239a429e8519001152c640588c50b090026004805700b61614209888b91162302a56d4ad1cd2012c72e80491c4646b473994b10296058c0b28de51c7e1d9c50185171cd952c60888de5295f01540248e23287638fc3b38a0312fa14641998e510c26385aa56c04b1cba059c2b440558096397402a89c582ce15842b4c45d0b35015602a8e0e8acb15942b4872a80ab39a40248e230096397462994ad0aca) (ReplayFast.packedGroup 6 0xf40d256c188aa490a5f6c5c517d95afe22a87e0ad7b0664b0856bb8c7e103430a56b987d60efab5bc5d509a15a1e2fd81a70aee5a1ab5ac46f11f55ace36188faad6312cc31156af8eaa458241ec83d104d5ab602880530c795aae34482aaad53081c41e8812ac831ac4b205417a82e208ab53c1712ced5a96b4f892f0f115a8e40d8176aca713acb29569f8e925a7ab50c47109295a7e18b850ead3b0814484569b879e4d3ab4cc6b10c821d1431256978d4e18621e0c18f0781125e01c8033092d59fe18b967ead2b0344940d28103a155a604980e92ad15a4e3528614a74b4e9409a527f820a055c93f4521806a00e429056918c821d143b5568f8d4a1862a4dc32307d24e3ca4d48b98ea2180c23985d5085a22e433b45ab8b4e16aab2fc6032cbd5a3641f87d2ad170854b01568987e24e52b43c1230a3d5a161f891dead0704f40b752b58ebe4ad2b40c7d1102548f60e481c701b248f2b3fc73110b22354287833b0eda145c68c567d830a17942dd567b833e0aaab3cc6bb119d59de2f48149038d59d601784192c2959ce1938030a30b1cc48c25671a0ba1d7c98e863aacdf1d7c31d56358e6258d2b2dc7312cb559ae35a966aacdb086c1bb51858e8e46120c9c5e5293e14140c9487f90fe2052b35c4c50dad59a62f29667830a527ab32c1c7039246fcb31d40303495986338890ea6d3346c9b45657acae42bab2fc751121d0b1e42488f3058e1b649b2c1ff26c959760ff838106ed494e0c29252acb7180c3a2961eacb31b2c3ab8636acaf1ddc46588d1121e21ec33983aa8a1f1cc4287565588c6108a857c5c3215d50f63f0943cac87178cb0050c9817606a2863d0c72c864322b29c4730b690abe33e8689055d494e2f19252aca315e45eb42a7807e00ec15343f38d9e0fcc8a7564f83fe18dab26c75d254d592e04380810611592607d80c8ac8f1a6447d5645880211fa863d0c90a2e146c86356439dbe1454772522f8d6a48ba982c2052609590632086d8878316ec2de87290d120f02252c49d094a1a2a9ccc3ed273158fe47986daa15f13ac23885b4a13f17d4857485f86a6217c48c45ab8b56427ab1ec6792c771a0425356398d6e1b62978c1ad01f64b221f2c3e525e158de2008422ac6b1d1c2bc876cac6718fcb18c1ed0c2d58be0b58130ac5b014c21b8030ac57022c2cd5621830617acb10961091c3238448044af843612ba9cac75f2729346e68d8d190fcd433e86f8f650a9e433a864d0dd1dce14648644bed89d616d2204c4090a112f8e0cc85e515832b0434485bc97832fb45e085d517c52f862ea8be0ac5323dc1105627a946197430a562591ee087ab11c183077d5886341914ea60b1d1435886410c4a4c143b5561f8eea13ac486561d91ee586e30b916b0c39586635382930c2e187423291b8ac2f0bb407b8312a60f1cc498351538306584247ec1990bca454a313c7550c0610b431388fd069e22e645c8554ac2b1874a5181fcac27060c9cd561186460f9c1e1560f84d60fac1e1530fa56613b42eb930f1275583635086faa56b1b1437c92b5254d582e10d875f28220ddc31f83810ed5519636682e528ca18dab04c0c70351581ea08915108be14ec1dc85beac0b19bc8f356038bca580628281930b7616f4283847d00611416282847b0b7157fe23b80c70d5a12b2af0c03100a6578226cc4df09b157f63508265055157ee9e3805aa9831ddca6052558d9a504410d863f24a957e699395db925219bcaed55f784c21a84345547da2a25534a0844ff89fe51f2977c4710b8e4bbaa3cd4790db1211e4238934a64f4c9c8f3528589c24a12afad45b24ae4e1aa33c319078e519aaf9c3850e921daa313c6030c4d543e0ab950eabe3118c2cd53438d1e4d0a932c68f24c956960ab95a4abdf057ca79530d888a4c32a78c22f29e146d60ab91b4a5ef1d1c97b52cf80a64b3a8bac74f22e956fe0b095beab63115cad855a381c2568aa9cc0e92a71550e0839542a2571d0c895552581d25492af6c15103a157ae0ae9452a8d71afca3553ff88c24ffa9eac66927a946de01a91b6abc31b2caf054998d665262ae1c1652b8556ae22b95aaab4f0564ad354f782b253daa83c0e72a0d02d607580b4aa1b039ca8654fb82aa53eaa68c22929a157a60a894b6a9bb03dca6e51bd8d4246f2af3c157024d4f5e07093d6a88b08bca2241f1846607c2802c5f7200945662e29158aba71d5cae955cf81f6573aae5c1672b954f2607a93c8aa5303d4a94555b849e4b0aa5cc2432ab54eae11493aa8c671a8c319547582d204c2314c45f0c5124e635d8938a77f1a6ca3a456788b6159a9dcc0e7277d4ba607993b8924b1d2c97449158e962492489c14f122924463a5891291ff1d64488484b8eee23fa17cc0e505f252e442555898f8e5622a30c23d28c1537e07b94de8013011400454c581ea5312a16c75728595796354915aabc7116c963462b88b218aa8bac3db22ea473aaf0c75726254d0e9a19498a96347f491d8187078149969939498a2ef13b43a3890e831b056ca584189818e11dc8bb84ad0d1606240c6841924c90ab617f82acabbf0f4c3cd55dd90f624d43c455dba3060e8a2d9c5d90b6557668bf87a8abaf197c33393d2abab1d7c31e55d38be250b2937c24b24dd57463668638ab9f091414a8312ab9b09140fe55cb8ac6)))) (q (q (ReplayFast.packedGroup 6 0x1d743158536afcb163c2fe57e18e921cbc8e757df8c8224e28bad7df22ea1cccbf257dfa2ea1ccc1e297dea2eb0f141ed831d0e925c8446a88592e46139cbf0873d22ea0e14bf1833aa2eb45d4bf257e98bca54828bad7e9078a095c8ba86bf0d662d52bf4d5892fc15f961e98a34afc35f84bf257e7906607cabf2d3d5154d5f8e3b6921d82464872bf0c3c50e920f6c18e97232e422354431885927aa0e14af9833b0eda0d4c08184570a860632becc25722ea1afc5ac53d5afc20f1439897d927aa2acabf0c3c527aa0f4c1e28a352fbf095c8ba86bf15495f762ed8b6aafb71afc2ec87a8afb31d248e752db8b7616f438d92daafaf1afc2ed87a8afab05ac0d24a838d822a0a8e7c31d07b6575c3c391cf2f715f4e13082e6afa317940c282970bfa05ac0d357cf852e05b42fe57cd8cfa1a0437b57cb8eba1b3431b57c9810602041cc42978bfa57142ff4287850e0a5c3454a838d7e2a0ab02d60507555f1e36c86d72b921da2bd4c1132c5d50163628638a57f4c7431c4bdf8c06501495f4acb89ba17fa563d1bf03892ae61ed831d0ee61d243988ab915962f7c1c284e92c6a246c48c890d22ba19a48f34ab987b60c743a487312f522b1c27493c50b9259a455c49278d82249abe2c18101b60722bcdc17f028a071ab43d6870352130cbcd431f8c0e0c7c3f356c98ed21b5c2bb96c8aeb3140c8fe975900615f0e05e847909555efe35291fd2f7e00c242fc749070a0c5c42f57c182c6052abdfc419094d5b7639896dca7270e149c957bd84ca0c22bddc39528ce59fc43a57b9abae4c9abd6c4eb2f59473e494866f2306473abd7c25b2f5d51de3669476af6f1b143ae864f0c695e8e18e83aa803f007cbd157b58c0a181c0ea8cbaaf6720840e957b18d421bdabd7c3a324ae1e32bd6c5c527895eaebb28cc0a8bf091cace53c5a78a1984334945f0f09217e42f9634a4cb1acc932564f8d961d5cb2757a987924f52ba8c6c52ea15e9eb16863cacff1d241c2967eaf4b1a3c3c257a380e604c2bd0c24b235d5e7e027804d03855e76020803b09594e869d0892eadb715e439896daacb7596c48d9690a6431854aa59320af3702bc24a576582e605d40ea569faeca016a9eac38507b60c743a187772e424f54b4f578387b60c742dc85bf0ba605c4bc187a4af33095c8ba532d88de1b5c99684ba83ab1f440ea5371925e24a448788c726e1075641381d383a6018c0ea57938c065e4a313c6bb0c4d5e5e2e492ab23ba47daa32c26928c95e563e595c8af271904b7d57919096355495f577d8ee25df2bc7c16502951436286890eaf1b1acc9a1578b84b65d8abc4d18f05c919d633a83aaac4709ac1e89622af0f131468a57858eee095cb23c46f2c8d5e0e8b783aaaf03090c111577f840a5a629e2c771121a243c49d892f27895df68b9946d12515dee3208622aef31afc3d057778e8648e2bbad17f25655dce35992b2ae671dd43d0893d2e6624eab7dc73109d25beabb8d16f00b55b7627496dcadb71f9c45789192db55dbe1ee805aaedb1b143af9750aed70c643a193d387ba1b0412d93d2aed3243c46585aeaecf032c1765765927621cca3357638d8611bc46756b388e65aca8d9d1b312795d86360912aaebf1a6c30a575d8d420aaa9e2d3c50f095d6ea6281c8aeb358b420c840aaeaf1cc42c0838d0ed951ee8ae918328f559e63019678abf30c64aeb95f928b55d561ee972caea70c6412d83a8aea31d1c2bc84e9116a23542a8932d230957761e495dca6c30c649b0945aa9bb08fca6e574f847e0c32ba6c18f25f95d2e2e492aaab3f0394acf5673864a59caba4c18502f95d1e344847b08fa533401857458e76185aba1c1ed06714b1e2ba845d258d5d062e99374ae7f0f0c39187beae7b24cc955573b8fae4aaab9cd1fb11dd5cde0cc960eae6b17648f65733921e480c9b857238ee65c8ab98c3d107795c263bb88732e115cbe2eb933ca68b175c9a285b0ae5b1b048f3560b87e2582ab95c75f254d5ca60c7949eae4f1acc3479326a8bf517c4945725a2fe4762b90c8752e415c8e9ea8715121e21ecb90c93d28f55c7e908965b12754f5633993d4ae3b072c0e3971b81460372aeed5dd122d5c663649228ae2f43ec87885191de957de36495f68a0315bc2b6850108755c560d29713a98a0712b88c23f06115c3e30184732cf1504e0429412ae1b16e439087be8f371aa41e8879aae170ed43455709ad962432b83c64f0df15c162f79666ae070fd48a7570183da1cec9ad56ff83861ed40e253a58206053c9d2546d8e9251b2b7ec6cb0c695bee3a393c323095a06b408136addb1d6436796ecadf31cecb7bc6a30c395bb62f896ecacaf13acb2b56f58d6e1b6ab79c041007e18722b5c7590ad55bc61f79260addf1b3cb76c3f70f7d5bae1fa81490be2072ab74c3171a355b0e26e934cad1717942dd87210e525b0c1f881cd2d160ddab73c63f23095b9649788d52c695b8eb468206adc3180c35d847311f55b7e3279410a703180c9c056dd8af25b6e8c296bb0a395b6605781a8adaf217449a56d582ca492ab69c57f0b02490ab68c23924855b3e8c196caad5f0c7439a96ae91fb0f9c47e56cd87e24952b2fc4e92cbd5b2e339871107455abe27496aead93130c2fd56c7811213922a3c547121d5b162ea92b8a8cb085ca3256c38076) (ReplayFast.packedGroup 6 0x35961c296e5226d355e1c482030e6206243a4831d0eee0d0c5ba8395156a13a42bc83852c6a246c43987d7121a19cc3308d1728b617d45c98d1d0b120f141d496690b462dfa33acb73170a5e4c5c545538baa2d621c4c553071213a41018aa88aa7154c1c4870f0e621ddc1c283c92d49154e1c484e9245d14863e18b728a3b1f0c3e28b8a87131cc49b48dc1276a1ddc18e91b704060e2449792ab0f0a19d455486610d8e1f14b7d863f292e2a8a1c4c73126d237049da87490eee0c7410188b1116a235448785210a3a1db43b4845107120e1c55485531aca356c2fc8d5726be32ea6e0c73126d20c743a482030af25aec1a183951b822aa2b69c5eb28595aee3bb890f125e1e24b2bc3c915514da6b2b91b70e621d2418e8343115e0e549b48ab2acaf15e4917d1b7040622bc5b951b7831248bc8db8b92a45f06241018b750af21cc49da8ab48aa7012c0238552a36f06241018b7509d21d2418e877706861cec35196db072a2ad46e0c3851a3123fe35196f28ce3193c30c4203ae92080a2c0d2572561080e917831f245e16041018b790d1e19c453883d92bea2aaa338d6ed245d1606917820316fa22bc91743ab87922aaa101c203063f1f1447f42038e621d242758777063a0eac2e28675125e24a448788c70ce22fb40ba81730e621d243bb831d0cea24a418f892f0ea6243c46a8863116224c447996ed1b82080c9da851f236e32ea101d6ed0cd2181433087310a421d2418e853d0b02080cae983d706ae5ed2101c749063a29cc4dc83d90f96080c1c387672f8d370653a83d92bba2aba33ac7850f121a3c2d3c3c9155d0eae33a88af1716170c5a489cd1392179c27587590e621d2418e96ed14f20f6412d86b70b4e180c330979b170a0eac365887710ea23cc43188d52d9218fc31b81ff2ffe0d422d3c777121e23e443a83ab074605c42d383c52fe6582452948af8f864c223c1c38514bd19d63a4873109d60c743bb8675139227345c596ed14f20f6412d86b7115e2d2423886912cae1e0ca3948af94f20f643a4873109d627344e4831d0eee0d0c45780c715660e541c28d191a363f84ab88dc11232080407496d30ed922be53c825b17161d2418e877714a60c2c968869319fe23e4b598b588ceb179c3a4873109d61d6418e87770f861eec6b283d72c3e243c3f3918b123621d446588af201615dc3b686750a3e0e148db53b58e920e141e493b50ed948be0c4922f16fe0624bac84eb0e620624b5d97e10cc219c43c2892f125222c4463852117da05d40b989d52f695f86398874909d61ddc18e8189121e24bc3c497bb87922ad2958c31d25615e6e303860502ea05cc2d187cb2f6632f2bacc5c517255aee0c48b92a6d30e149b4522fa45e59963e39308a45f17a4b5d97bb07b20f5c0c48b7f0a16062418e8777068616241e989d313ae2ad452a8b8d072a29ec1c282570d2648bcb3f97c5170e21d4482979b0eba0ea40b896652eb22d6c35a9464af775aec2c481890eee0d0c1e98ab52f762952b5dc3c50b11596e0c281c4a6eb096c1d1522f8e62596a27fc691245d062627f8188a2eb19f48ad4ab988ae016245ec2ff2b5906261ed87490312479c35f8b59154a0f24bf0478382ea05ccbda4189831213fe8ba858888ef1c6cb3e4189873a22f4bf0929326ea22f4bf083c90e5e24ec3eb893f11e645d41ed8749063a25bc4b88aa72f5a5d2c5558aa30efa11dc9a686ad2d76130c0c487830d061abc90c84ff09ba0bbc36d8ab8a6eb22f4bf083c90e5e24f446a83db0e920c7439f86a72de625c4c0193751546178421080c7265207e42568479061d600ebf083c92ffa2aaac00c26304394e26439920327115fee39f94a8917b0d0c1ca88bd2ff624ec439893d11aa0f6c3cf8749063a1ddc1ce8b73156613b42eb83850e66519caf9890f27023474529863f1a42343c5c287c90bee0fe435386c505fe1be245ec8bd2ff60c743a483db127a218c1ab893b10e627245b387312c3e19cc30286070bd20eac0ba81730f9620840e98cbd0bb22d6245ec53d0a162acc49d8873127a2354431885907b61d2418e83850e66519caf9835306a21db422b822f02aa161446188bd10064fecbf3833caff72df4bfd893d2ffa23545b98b672c6a5ffe1c28ab2affb13e4b3e4a038d421b2450157fbae922df2bf1c6b30dad5e0e35f9646a32f1df43669196ac631cfcb1884f90e7e5d0642c88d52fc60cf2b83c6c52e0d5aee1ed831d278a139cbc185b90cce5d02affc4212bfd5ad607782fb2b37566c0e753298e7e4a94210863f265214c245dc15511750d5e024804706ad482e36b96bb0925107e39f85390a6a107c9055389a71216da53ec6bf14f9581634a96b4a6eb1a542e3937525564f142d4892922ba460cb0257f98d0212b2bfbc7770d82096c47d56818e6657ca101c74906a20d4c3b6820302aa5a02bfac389070e490a2d6c70f0b5a5fce3bb82570d2623eabecc69f09ba11ac231963b292d5f460b881c4a5db4bb43d45725afb61764b925721809e04fc94253d5830a1794ba495212fa145d61e291752fc25f6455983c507b60c743a4972111aa218c42c93d5070a1cccaf9833b06720d4c1a8822f2fce20249fd57e783ba5f9abf8c4570fc15f661e297e122ea5f62bf7c2610d920bfc17257ed8ade1d7431557eb89ee163c2b6856f0e2e)) (q (ReplayFast.packedGroup 6 0xc5c6e08343072a241c5a585c70e5e1dc43a48d1921ca17a49808b74821f13c45908b5b021e29ec55a83171b820d0c1ca89071696171c39787490ba617545ba81ef14aa0f3ca3c92610e461ca419583d7034604cc1a9973b10c1068e0c181c50ade54a42c785950262068a0f7c5c708de1a543b89367126234648d5410f956a0c5c6e089071696171c34a8b5b0e5e13c459087492be60f141e7878d14aa24bc42c833b0672048c0f7818307d6583c194832b021e174c40fd6630391043e4768b750d2a171c3c68929126211bc3b889d313aa27449779371021e1c3c279881f011e0964b2396790d6a2e1c5c6962d2f6d207e3e8881f02ed57ce2788b2126df09ac0c196b8a2af1a7cb07923b2e31241e4838a550d2e1cbc4eb89d309e22c849b78b7f269e455c1e2892f0f0d4dbe9b7890714aa1cbc2e28b691b822ad418b83cd22e624bc42c833903da17829b7c90714aa1cbc3a4936f125e2354af98b691b824b9c3b555f3920e2954397936f125e455c5bf892909d648ae3a48343072a3704b748ab4a2af1dc44eb89d309e22c841a1934f22ae0f145b483952cfe2ad2483c9d713a613c459083cf269e2dfc1328907018e1e041a195f316d217140fc83951b8252c491587c921d157ce2788b2113ae274cae8c6ad04ca0f3c48380c7084207e4a5884aca8f3060c97e52e78c7e4a928ecc7d92e7941c627685d523b1346e45d800300b123b62ea924c8e2b4c74ae844f1831213c438a8a7b07b2080c0c48b690e5e0c743a497bb156a4ac4afa88750cc61a5446a84e726522d2a421c1030fc51c560c4820316d22e4cac4818904062da45c983d314aa13c453d83d906860e741fc8b8d06160bc41ca8dc120e113c60c4839d0686210c3c0872f072a3704bdd8ab509e20f5452a8d0b04ae45ccbbe892909ce460c858967d2dca23b2278c189156a210cbdd8dc104062da439784f1063a1ddc3a486a11a362dd439f92e70e2a13b45bf95ff1696458c49788d52c6218fcb4052e78c0619845c387870c9e24bcba186169a37062455a88432f7637041018b69063a1cfc27b872f0b1e4b9c29a8b4b02464e848b1485789ce346a421c4f10312080c5b495891725202623888fa89e3062418e82030eee0e743a483432be6210c3c0872f0f920e546e097bb1a4242dc1ea8275156a2dd45c69137125e216443188d5121e0ce419d96810eda13c42a1815b024e19241aa97e71011210eaf98189063a080c3bb874906860e546e096db2e8a295455a8b93171a0f1c12b86930e661cf4351884309ce1c8438a86030cd22e1c366885d0c7e1daca3c891b05ea21cc42b88ed067604148da8cae90bb479482e86368e2b1ccc38a890d10ba246cb19484383122dd44218d1b89da59f45bf4843a6121cf43998257078e06244ea89d1063a1ddc3a48843123624644398857121a346c476833b024659f429a8b7f0bea5e6a421c73d0e661a4c12b83c7063a1ddc3a4876d0ed615dc2bd857d0c7e192429a91e5024607b419d974110aa210ca36828129c632baba1c8592e855d16b6d818907a62e4aaf9c189073a0d0caf987810f925b6c1ca8dc12f7642dc1ea81892f763704397831d0e922ad45c691370e7e1a9c497885911aa58ce19c96330ed557ceaf9873303122ad2b87c7752e1d5c663bf9718ac430f9cb1056758d4a59d2ad9c0e72b6556fe11d95beae0f1a6cb8357158e9a5f5ab80c7352e955a962f497e4abe706245c993092db61f1c1e984f70e7a062418e858f1b8214d40918b8d2e022ad41e386a30676217449195f32d2218fcb5297cb20ba5d12b80c18914a95bf634f86f687a70f4c355915aadf7193c95256e58b4a2dfab6dc20303122da2b5dc69f0d92031c17f82612b5b0aac254860f2b595a960c48b86abbf055c3f152e789ee163c97353b5ae3a03dc0e5476f90b2235419c97010edd35569588d552efd4da639085b8a5b717aca0e52338bce48ca917c7530fc946de0539644a2bf0f5c90a4dc1870a2ad26b2c1850bca4b6a6abc6ab2bbd232e27585c526e21e343308665121e232c8af48d18eae5bf233ac2112f95154e26e94970dfa1b24b25452191962344487887b0ce60ea21c4c5eb1595080e6ab820309d219d429083890e621d2418e877706860e542a98aa30b922aca6abc5212611080e10183890cea35942e48b3e8ceb370427487310e920c743bb91b71aae0e248db85c50cea5c1455551b79b8213a429087310e920c743bb8343236e0e14b1a891b121a0e5469051b78a424c245594dc18cea0e241018d650b8a5c145b54d658a42080c9848b729aaf0e14b1a891b0fae243442fc66128b519d629082030e6206243a4831d0eee0d0c1ca8b75156a13a42a9c3852c6a34849e1452184060e242a98d570a421f1433a85c9154635945a246759aae1f0c3e282030712154c290857909d20d0c1ca87310a161d2418e87771396273c559867516920e142f5942d0b8658d41eb83f716fa246c42f9643030a2434099802b1a2e58bcb8a4521967e17242904d5786860e542a9838904061cc40c48749063a1ddc5a58b75156a17242748579070a2e4cb1a87c712362e344868d1716b617e4bc345539aae5c146ab87c50712080c2a985c515562dac6b28b788aa7355c3e18343072a080c3988749063a1ddc2908b7d156613a41c29635123617ac48685531a39) (q (ReplayFast.packedGroup 6 0x627ec5085d7313d628650d85d913d9627e2ea89f4af275e4c8c2589d807a01042c7853291ff1cec47f46ab84c21aaca66589b80a20134344868105d96266026804f0ba60fc40e5574f81ee5d3ac4bc0f90ab9625607c84e483230644195960ea9d303e422d94e90875624e16794dd0c6256d2a5dc033008a52eac48c1f1311f4f7ca7b588d857a0bda33ac62b0cea4c72429c6d508aa214ac45c0e72ad562268df85250a5a1caa888d889222e12d48885889897212dc887588783ba019c032883f1066237410594e7070a1932b54d6a902696216c3d9512b10754bcc1ecbb7100660f4059543d888e50f2c40c105236961fe2239240b0fb112c920587b900661e641181d2aa6754cc0955579aaf21f7293ac4570ece08ec93a5877849e4802c3ac54b00b161ce0de85fab0e3089412848bb820e22eaad7c24f235d0be604882f89087053c42147fd907e1ff240ec5a30a9e207255fc4492b5d2a661e5878c94730cd454c8abf079628e2c37c6b90dfd61b69ed80b0b0d72034bd9586981d2550ac33c04f00a615c2c32c04524812cb658c8b2d085a2c9ac31c0ef039d618604980eb0161617e48d8768b057208c416880302b208cc199982b0249617604880b0b0b7122c05b585986865352c2bc0e12601615607881d0b0a7012411787dca5a7040c969585182ba045ac27c15d309b03bcacd82f6b097013402882eca3e31b648f8981cb093038cc23d281019d611694094d8974b20840e74b9b978e2e32591d77d17212bbe5778b9b174a080c591584388a6135abddcb932f762c82c20c243043d0bee11b80ef05f5472647991c8b07f00dc119924297972e1c2168b5a978f29ec1788a5497532f1c5d485d5179522e627688b8b07b002caf3502986620ccc814583b862e0d42c1cc67f0d061bdac1bc5e70f7560d60749272832b09c40ca96109dfb3bf476d82bf1bc94e9e27b873f274d60ce2f4856ca4e3119c93858318d1e481ac17ca7105e2292a916d09b207209e46e7457380f615cc1f3922d04820e6ac16c3e7245a0c8c0a48183297e583c1e1827101ba070a9d0d3a10f1945e6b399178a2731a54397864129064aaa896c7170e3660a234ec69d09c939ae89c8e6b096a44b2894ce65097244a2a48c72f292144ce8a09133096a39c23cac6bf0f295ab636587572d595b5eb6b833eaa4f2b9c1ec8a789b9700fca9342b188ba0ac44be4da99b52372c6df835f04820872094c129305700440fa5829809e014c2ba5827862e0e1428752e5a5ca034213fc27f016126964d289a7011960960489694aa3b05ac08891bf0abe1494296951cb047122cc10c4b727ad607e1a5820aaacf014cab3579d8d1219fcbce576783fe5d9ac01c8bf0b19034e03787e111361fe406984308e0f1b04383562387d6588ab91c5c72555499e39b9266ad9f48448fc8914a3af1d448eb56a189d21d34b91421984325752999c4eb266545863bb8787126224a4b6797e68fb71f6c1d4470f8e1e1c0c384871122c14f4634a85c72d4124dec0189288e0f24dcc0f870727a1607e8f38701126d52661ed9498b03b1a3c3c3581b8b8e1e32aa6c63d0c6e1014aa65819865209bc1e15817883614e28ebc6bb23ad4d6e3c9935b0db15ee62ec86feabb71d3437f516989da175c3a691688b6711cc2d955d7abae5ee4aed8786aefb043c5745365aefa2b82484c6b70d1e1e14498884905e224249b291f2b02b080c5885813b0262b8ac08d8111629604e1018b1ab023080c56e580f963e080c5735277809249dac06cb1904b629cac05cb732ba62e12c04c5eb2ddd4c4e3629312855b1a84156578b8eee5e2aa45c1e104e52cd63a2948a894f1a242534b099612080c59a530b8e8e4c2ac03c3dd07be2b32c02c5d91621600e8ae9212ac170a140758280a663247c5b5528f9ffe17e4807517f8e5a1c74b05507d918e4cc282bd17f2bb139060a8928f02752bd60c48af48f4f15dc26186008f4b47743d3470da0fa390415e90568cdf1e9c3d2866f0e195ffe2f796eeafcf096cb594b998b8a171c5cc57e1a572171497557d789ba180291bc7c50bd648dab97c74d2e5d524e27585c529255f1e07f84e4ad635ac436b51cf8e9e473ab2ec92f11aa24c447387450e5a1c7438b86252cba1daabdac1712f3742bc8e1d1c32e0159b638e87172cd95e4e97f9700af0f1a7cb8c577d84062c62a48c7450d1e1904a4854858d1e5a64a428784abb31afc2ec87a08b63175caec85b0ae7711ccb9d575987de17ac3dd574b8bd6548a9e3c743278e5ddaba2c6d10f9145d6a90925f033a45d293dc6a124f51fbe3f793faae8704bc29957418e7e108425494a309b15cf626e84a8aa8311a4aa0573b8d7e4c3ab74c6b3261d5b963a69238aa470fd4a9156db8baa499ab5cc5e5267559fe2eb92668f2b1d0c3d0469d8d3a1e52b19c73f0c2d58c63d39159127557fe8ee9700abe7163c27b891ea85346149d6d3ad256549de1149276a6e3204441d9428a6030244067522b852641728aac4812a9537061e7936e881b1034299490781f60c4a430c1832c1d215e34f84dd0df107be31f8618821f13c4590810f1726068e1e88588821f13c4590810f16fe063c4838b4b0e5e068c1e2817d16ea218449481ef10ae48aa0f7c18f03dd218634a872f0f1a07be2e497e916d1068e0c789d713a64552087c10f156a) (ReplayFast.packedGroup 6 0x253c4ce857314021d0c02d932712761f5cb9181ab13f115ce4ce88710c6e186cb80892922ba016c8f4874d0ae628524a7c72f0e6a280231bc2e90c6e2572438c99d054e01ec03c807d00fe269430d86b30e6a17249a189828c6f186c347863707ba264231bc637054e2664b808929230625aa383c743264d19c61ee87068c6f186c347899707ba57d44b942a7807e178402086370e7e186c359803f13ca1cbc4ed863f2b8d06ae1e282e900f200f401d807d03560c440c782a7252518de39f861b0d66283c4f5897a8c3719c430d89ff0c6e6274508463785d219c44b386c10c3627fc31b874d13ce287443889f08ce318dc34a861b05d200fc020895913161f0434d86190ce225d45008963129e187431f89fb079a45cc3a186c1264e0f5c1ef965d1311256631b869512b2210c4b48991abea25ba4b4c9691321262e39b897492b318dc174895907ba25724acc6a105d2262c950895893171b041ef899104ca260cc1696bd12f726ac4f389b08c6f18dc4de470784b61c1a4bac7c112e91b6634d86708c3726f436c89830c3625324b5c991122a25ba4a6c2e9138625744c8874307ba5cb449d8873270e25ba30dc32312de25acb8091731292186c13294cd078a5c049c185c52576277cba6894c92d724a48ae8573141125a635092a0922b0f749c346d9937a0ba436c895c8ce300fc020867090870ba44ae46d9a42624ec3eb97010c6f4aec4ce461b8d3e1a844a6450fa38623ba286c5c50e6a1a5497588ee88ef1acc36c43998fae262a1aac04710850ba6514892922ba24bc46a88630a1a11dc1748a1b13861cbc4f1803f0082245430d86190e2e1c6c33c869b06aa25bc514892f11aa11dc1748a1b13861cbc3a18399142e1db21ccca1b14460f3423b807d00f60e64514892f05d2270c39787430ee601044c18859070a0c5c287833b0a3234421aac743131227ec4ba89ff0c6e0e1418b977703fe1db42e983550aee04cc2a4856f13ed2456514892f11aa286c4e1872f05d21d0c31f876b08ee285c4b7450d88ee286c511869705d2270c397874313c61dcc301897b127e24f449d88e711aa1f5c8b9878512d624543b5876912d225d41a2850c92f725ec514ca1b1446262e8b9896e92f70ba450d89c308ee288c3a189e30ee624bc4b5892f11aa24c447382e91436270c90884770e5e1d0c3b58915068e260a4b5c603007e010431f86410c321a6c4c589ff12f60f34c13447785d201ec03c807d00fe11dc4b5892922ba493c4b5892922ba28a4b6f89b692d7286c511869713861cbc3c383c507ca25aa514c07d00f601e403f847705d2270cbbb89bc944b1a6c30c4a2392924abc4de826105d2286c4e1872f007600fc02086b30d1e1a9c15594cd05de0f14c0e893111e607bc36c4a218d661a3c37f4a1b91fe272a50bc3851305278e39f89e292d745cc3c383cb12d528264d091f71355278e50789eb136223fc1748a0913c626ac2eb92691395283e01e80410a6f13dc2c7853690e3176c4f5872d0d7e1a5437f83c510e128362eb924c9413278c174803d0082627450a88ff0e7e1f045158539171213e43598a2113cf11c42e3930e93c700fc4f185e113c9278e174803f0082282447f95c70e7e1f044f3863f13c61cbc35989db8e8600f40208533313a14e42bb89db09f21da49d689de941300fc2f049f5870a0c5c19c49ef808e4b8a4f6c6bf0dfd1f0601f80410e7e1a6c30e42e985d2274c3e0980893d700f402092a293d31a3c3c549d98d2a4bba4bcc4872ae525467d483351fa9247639485388f8300f402087b98e2e1c8429c45ed82ba3b92174c9d305d217b41df89c31322247410189828bdb17b44e146ab885a472a2f6c7c5137a0ba41df801b1322080c4c183f30bce26aca3e89a1260e26da174c2e9077f01fc03d807d00f22692174c2e907a2272c4e983ed04d6060c1e187232ffe274c0c1826b0d9e0fb4b9f83c30e3a17b2174c9d307da09ac1dd83bf243e1ee438e818f05d217b639a85d30bda2684a4989b085d30ba435589ca85d3272c367807900fa1f0418981b705d117b601f80410d1a18722bac09101c261b4980447788ee6264046803d0ba625444bc81490aea5faca0445758ba66264046801b07e225e40a485750bda10eca8f941092f3254423b9899011a174c1f9989f141a174c4bc942513d525e62e985db284a27da4a8c477313202342e983f314122544c4f97fd14452546c4c808d0ba60fcc23b95f3141111dec4c808d08ee174c00d83f102920e6c2bac76106f20dd4394821b087615d2280c761029215bc28087292d1111de23b83f13132023401f80410ba60fcc47f89d91436276c50b86a52de6186431f8979142a27a4507865d0d724abcb2e917312a127a635296f307e20e6cb3649d9b132023423b801b0ba627a42eb85db28fa27b401f80410cba186435289d893db1a6cb79871b13de4cec4ec49e98ba60fcc4f486a52de61c6cc4f933b144511dec4c808d314223fc1f8801b007e01042e983f328fa11dc50d89ed142e283c35f85c913ea2844957869b12a25bcc30c8a15314625e24fac8ff142e172435f84c52272285223bc01b087251f447f84810ba60fccc528a2f13ea28942e4842d08ee139451484c5224511de34d84772de562962ed89a0b14718fcb2e9366b143174c1f9989f1446283650685db13dd))))) (q (q (q (ReplayFast.packedGroup 6 0x4eca281c0150a0535c600a92c89a77005491d4cfb802a47f2187c015061d33e600a919c99cf00548d14cd1802a464a018c0150061023600a808c873333441cc9095090e422a1ccc48d073133466d98db1090a36ba624c205189131ae6e48279205511fe055847e937b5a044de89189893475c8fc97148f4b1e94c0e421f8d9e1b2c10f4bdf802a119c92c4abf82a604d254cc4a103f6540a465c771119522e635d88b89333012c4cc4a2f8eea4cca4b7c34f12dd02d611880b494570394c464a2981d260f200cc3190031289e07495ec944b012c55f4a23806e49da50ec6b3285116c63a685b094371dd4bf34a178e6a524a50ac7352fc10c36262830c94230114c454a0f8d2e2a62504c6812a9928063979484824b053c09249ff859e5d3a4fdc2292ad927e607194d893ef1d64c1b49f18a5a51d24f5c7352f592796074951a93c71dc4b0249df8ee65e0a4edc7372bb9274e33e974693971dd4b5949c3830a5a2a4dec73328d926de3a195fa936300e498649ab87fe55621c4c7c507112696940950c934308dca714125820604924cec60d133718bc967499981e261fa4cbc14f0206153c00794c293231f5c439831928b6199c1d14937926e4aaa05fc015084213f418791fd017e12b245bc4ed0aaa4ddc45088b69317146c081814f2891262638b871b0ae1260e0af815d0ed925ee7bd84b51ef925d6029804d1ffe382c25a8ff692e70774c48496f857608ac9b8496b82be07624b4c6572381259e00a954092c7153caa140b584f202d400681f292bb0124b46820892b3118c9fb4955806655e244bc0e331011fee0719844885f0564c158116801f1fec44b80d1001e10ba1c7c15906660e3a4a9c3fd088a104a4a7c60d0e55253612093109293113401c80f102ba1f7249ac52b02d657c243fc13510fe0f82495c75f0ec21c8438b9187087e117429848ff810a020c32e48e58e8e1ad421686410c46239425d487986ea4dfc1bc4871802a4624378914c908750d4a0d95ac8f0b1d0c3a58be68c371cbc39b892a8b6b03a4aa444bd889a115488943e98d6a23cc45084c526590efe46a88630e920e14b408351066f18fcb27430d88de1ad425d42e9857e0af482d42c39c56387c15d8e4685731a4c12a82f105010ade00a8727247648a215ac155026d01fe43c887b0fb224d42da86650f1501f67008fb9057a3f0a03dc4052aa901e600a804f2529010607384b501a900fe39a85c525d62fb201ec6550de900ee9588017a4ae458a00ac015133a005c31f83be802f005c4de8843002a25bc47f86b71396267439b868f007625241e682f123e100ee174807900fa005c188803b007e1ab4bce82aa80374434162906c80331cdc1e497ae802b26844218041002e005426289bc802b01e400b82e900fa006c186807f0902139400a80dd12de00ec01e82f10f0a09e400c8d72807b1a6412a8079002e0ba403e801b061a1b0c237807f090213944b788ff007a00fc67d8ed3203633e419b8335072e591c48189310db61e1c51340418036005c47f8953056a255200cc2e9007a00ec00c803f1b0636846d88333057e0af46d4401b8c3625bc00b88ff097a289c39b807b056e0f5c15c801b0bce178c50896db1439006e03c807f002e1204272861b002a0ba406e803b00360104a16843b0ae6121c6ba84b31ae10ae61eb861b05d2006400d807d00fe12dc25a82c50bd650b410f843b20c10ade25e887080f7005c47f84bd144e1a544b787370ee21b0c03c807f0902139430d801505d2037403d803d00fa1e141618ddf18920ae419992ab1c6e24c449496052f160c441c9899b1c520fa415b8e44858712f400b88ff144e1a544b787370ee201e403f848109ca21c41eb82bf05862534bb1892928b65c8c4cd8be31439253600b82e900f201f41888cf890e3005c47f8a270d2a186c4b795f52de2266a3c2c01711fe289c34a896f0e6e1dc4361807900fe1204272861b002a0ba406e803b007e010466890331c26368424692ab126224a4b02978b0586266c1f7902c897b286c15ac4c50d2201e403f8017090213944b7803d007e01043b88737056a1e1c3c284bd091a40cc19a8efe897b00f401d803f1b060cd46d042b980760104726848d1ae50ad626286910d8611bc03c807f002e1204272861b002a0ba406e896f003201f44988929114223cc36d86d70c7e0ae425e8c49084a5d8c46882b5043e387215cc4c50d220ba401e8019007e01f415f82b9057a5d8c6738d3b18d6334410e835f066634523e0c7470ed11b66347851387b257d20d5c3331f4d005e4b781ab13a601f403d839b05d201e400b8019007e010403f8a1b0ee21cdc4ae89c310e218fc3e0869b0db218744d2821f136e1c5c38e851313060dec1bb831f28a9144e3a2803d00820c5c1c28bdf040a41342898ebe90e300fc0208a248c6f42046da827d203d186e0d589d28ae744447268e4f0966392a1ccc48b211106ae0d58a1a83df0c649e941ab908606ac30d86b303de0bc41cc43bf807e0104b4743998d1e00ec02084a909861b6c1cc890283df186c36881ab129a07bc4a442a7879219c20f7c2e900f200ec01f807d0d5a099418882aa8357210c0d583df1306267430d82a70c6e210c0d583bf0b920c8c39a83d70d6600fc02093911292060c178961123e619fc0f741ab854e186c34786b30da2) (ReplayFast.packedGroup 6 0x1440465715a1321144844560184765802b79c34f2a7936c623384e49ae735cc07480f11b6135ce6ca80ed1f9535be6b78dff01c236526b6cd732de603b40738d6cade7366c0708e089ae703a407880e31ae53e1e7e68f871f9e172e2d185ca8f5b1f243d787ad038d4676a9980f101c6387471b919d1be554e684c960521213cc67e58fd11e3e11541aa4d7d9daa3b4c6be8e971bb23b5c24595389b17362c79798231e6150066cd8f2b30ae50040924e7d82ba054473e56bd87ee072aa80ced51da639ec76b8ecf1da25af4242854f2a015b7e02680f501194ee60718e649c534ee49748e28ad7f17ac0e28e8703915af676b8dd909723b42b12c4612c4935be07480e31add5ace98e909290972c645888939162901fe5728b8f168e2c745bd8a771096171c03f52eba5d62c8a8f8c68f0e5e47c2b12c0fd2c495aa62f585fead470bc453b4dbf92c20bc44a547ef9dc636fc71b87ef1ec54b2617892c914c60c745334017a59228fc5218a3314a2096c00b52c98da20bc49648a6714ee095c00b564382ae590aaafc0e51c114a6694c8a43098a291294cc6d105e24bbc9644f0f8cba5ab4046445980a611640464f07804a052a75dd31d1e0d3a0e7418eff008e0544aaf4e878ef651543d792989b0f03bc7878e871b0e3aec245969b0fd6289a7bfcf0b2a8e3dfab50c16506ca052ab4dc279016d25be0a8896ead1f01146f8568b81ca03ac6b65673820604e2b36c0df039d59762258354880f4c7421c84070a71593eb7780dcac7303bcb1c555f8072557a13dc27b30b91fbe04887eeac8f0114921564382b6053c7964e8582a2057c742563981ca383ab16c9bb0c82271ab12d44b27f95816025987cac0703bc0758d96ac0311441aa55fb8232052a755cea31d4217e47554d859b12360c2fc8d84aa67055ca9955e181de53baaeec347289b0564a26812aa0a33aa41aa8f3286e30dc4ae55045852a59227ddc04b00923eea81fd045207e08e41159050a07f411481f822f20ed4116116823b046e4112ae8d053045641e2ae6c6ef059a4e72ad6c22f04763ee27dfcfbf045a3f92abcc3612f1d55b6a0680c8aacf50644a9555582ba60faaa6c16722f1384e11d96be95930ccc70982952b992a6e11f821c94c32a6c56483dd14c155263ae857086a30e141028350a27b4544a3e931d005e5852006c2bd0019447625c89969e9308ac11b8f488fdf1fbc05847e382b21f8a6e6cee31de23ad413b8ed2890f44f42438dd1090a3732243c4870916447289ed11b1b9e123489e55419c5e12d484952d9a26612dc2598e5c98d708cc11b901e8c6f18dc96c8c6aa6ff096c9bf4417882e00c200bc01707514bd627692f520e12cd63208b34aa572c7c4258ae6aa371a9c34552c7a58e35d22c5c1550a96162a00ac04d0029540e122829306250d8e2238362851f0a3c0f0c1e103f9534638e87290a6153361fe952aa98708ec01a8159282952c60ad815f02c23a62094c159066604a2a18c15f2861525607f86f1292711a4272548581e2122c5138821104620345db93e729654d8608194b2a05f1dc49b04ef9a05e42f41998ef891df175c477546d9c123ef415e8fcaa8d305640ae8e7495270c6418e8a92a89305449554a978e9e1d2c3a68af8951f2a3c18e8a96a85303dc0465425809e01441ba542180a2090c046540982ba26827d6c2572f4529fe35b86b50d6229fa77dc67f0cf2612a1a8c74f06a13a767eb8fad06663a7256ac02d005e0cb2568cefb0666430254eca9d062e2b42550cad5062e2a829fbc7370792473a9d9c3dd13b54eb62f485fca74b08dc92143a784b60f741d345ef8bde50929d1d469119915063a391db11aa4e0431185410ed14e1e1c287490ed94dfe35b88cea6ef1ce418c96a080330f6400c53718c9e5d7a9a1d34316be4d3e2e38b3ca68717142e48b4084ef09dc1978a34a6831d843af9186a67f0aec426533b84f2532a999c26130014cb607494ee92df25bc944530d8206535a980c4a108454bc601980eb24812afe1a481d724fa2afa4c8c3c913214bbe2628a6a8cdb19b43349768a5d7601c53183db14cd4b265a282f114d14aee02881df1ef9214e11c8852801b08ac9b887f9019e002c00696a8a55f041c2a48136a55703849409856a5470f749d1486d82c221b2950d6a30fed4a5623897230b8e5252942d62506e949dea8880c8a4e3084c32b972aa4df0bc4b1c48098eea2022157c0c7055e4cd292cc34b29dd43ce87990fca47b11c4987523b8d724aca914c461243f03f4272521188c213928ffc247072547f627183070df947e649c91f923ed47ce1eb9386a3970454b174c4987be31228e1c5e32841470658783c91545468e15f89f8a33b0d2c9d2519381d608ac9459860a313534419a8831100e049221dc223044a022c017843a913f1d4421686bb0baa11cc276889f0975005600a9270a2f30054ab35163802a45e28abc0152e81453600a9156a2270054ae8441f802a107a888c0152e41425600a97a6a1170054bdf506d802a59ca0c9c0150325416e00a969a91fb005447e504d802a590a819c0152c5940b600a92f09f53005491e44d9802a13627bec0152c01393e00a95e09c970054b014e47802a4a12722c015296138ae00a926e9c3f00549a74e0b802a46226d7c015268136a600a933e9b4300548ff4d75802a)) (q (ReplayFast.packedGroup 6 0x89cc264e79872a0e6ca2f914e9cef50b4ae7829d2372185a70ac0f101c638da6f4c5f51e6207a6295852308c614a4031858f0bf217d408f80c10b321dec28586d10f5e1cac6f481a70242385473b81e3288607a430482a89cef0edc1fa832c84a30df48c391790d4e07ec32988f704a10df6023837d1dae3b2c7688ed30a9e111c07889a91c825fd45b84e15ab9e0a7480e86169bd3030413a84630532067c14f81db28423c3caab82270ca6461c03d8de91c2a03bc0e88823100620b473e8e792b6e39da73ed5132a663c5c1998f129c2b3c547a88e7b1e6e25cc7a34de99bd203bc0e88823100620b49fd8e151cfa4964adb8e8a9cfb3a3476489631d8538567488ee912c63b826f4c37d1d1e3b5c7688ed301e2258a1bed3fb020620048da880d01e2244c848854f212d047ea0181cb0f863fe403d877b0a161b443d987af1fa21cac0d3902d1ae2047c1db808301be4c8cc0483f503a20cb441181e710060df405c8e7b1cfe4a4c968437d80f635c406f8083264607444118803104e6024816850b27f6373499186d1263a18f432e8f391c2a4a641be8eae83ef413492f81e70cfa2824b0d40b99bd204aa03dc1571cf9018e29484630a4614ac28586d100c60bbc2c785990bf217d405c8275018202ec791860f2aae3c3ca10890700f650b48c386091e363a9c0cf8dfd055203cc13080dd03ee3a6474f84471b453a9e7d280f31d4d3c6e7908e751e4a3c6c78e83470666513203dc0c108c61664a10858f05de14a4291852b0ef6142c3d987af0e5601ec0d3940f076e04841fa832d03d2546a03dc2750bea17e43bd819f054a0a44345865300f63e940798ea71e4239d478d8f291e3a51a4199844714453a9e7dd81f71d323a7c7498e951d4e3a240a984470a9e00dc1a5810725c507de1aa93fb088e201c7ed8faf10620ccc0fb4fa59e563a8494793e51fe93c8e29585230a52018c2c785990bf217d405c82ef0ef63c8c1ca839b06b2453c1238f312b393c8e295852308c614a4031858f0b3217e42fa80b90182142c36889071e4650b48c38f311e8203cc96b8f2b1d423fbc7f4834923353cc60cf81c69e4714ac291852900c6163c2cc85f90bea02e406094430ef61ecc3d7872b03b6069c1db81212e060cb20edc29f054a185a05cc7c305de1dec28586d128060b2c7fc8f310c1e3f2403880b911fe1d5c3659191285a106c7e8906d034e0edc090832d03b6079c0f48fa505ce4b4494991991e463eac1aa895127c53fe61ca94bf0eb64e2c1ea8d709e63500c16582ef0a1646c47e4808300e202e4798942d230e3d02798c7c30ef61ebc3958fd1034e0edc991877b02420b2c28586d108364c7401898091e62079c9688dfd25223fa27e8c7c31f6e0f527e4d40301920274b5f4fb78ef61ebc1d6872a9e833cc47fa8f2b1d4259748004f318daa3d02165c0f32abd018e231852b0a161b4403182270b3217e41cd8907018203ec1658fc30c1e08cc7d34907844e3c3c48342cb80ca3f44780905d233d018e29484630a56142c36880630b1e16642fc87c305963a5c78f8fcb1e624fec1aa860f2a3e201c2238fa71f8620c47e48333230e18bca738fb6859703ecae782cb1ff240761268f0e9ff303ec7fc4f8786aa3a626d1cda31cea37a4a3490989b47054c1aa8e931b46288c74a406388c614ac28586d101be018c7c385991e1e5084a8f824d1f6e3f0c74b8f1f0696040ca694f878bf214a4295850b0bea1f0c80e8e971f9a3c7c7148fcb27f6500c266880b11023e1c2e8819f1f8a5bc48e0501d81be1b44ae782cb1ff335c414e86169bfb3fe47954abb81ce13346fe8aba9ff33a847f48fb123123ef27f2c091022e611c41182f129553c0e77f86d51e053dae7b597149e8341442238ff89e773d0479d4f6b889a11548464f0b846608ec80e4eef889a490a13bceb304ee3bba741ce831e153d368628f6321b2114411c83549d533a5c36a8ea89e87130c82886d51e613ce62858f3901e23cec7128f410daa54b47b54f4181e2551c7a84f3b9d961b547754f399f861b547f243ed831600c2165c2cb07d93cbe8d383551e553c9e02580491e9937ae02480451bd5105626191a71e5e543420a4e03905a07d26fecdfd065e380a75dc051047e023220acf1b1e3a3c9c0ee848503ea511c20a4e15889a11542238ebb1e0537a679d8f39066a3d6a6e2c4c3234e1154223931d1ff125464a8833106663eaa165c77b033e0a64185940307aa1b3c1659399094a24726d1d1991d320cbc7494d8d81ce03c46ea4a29945211542638d8d06663714c128e3c9b1b368cc128e14945328a46c6952d1ed608d479c4d8d846608ec1c1953d1e8528a601a835514520ccc7b38def1b1e55d4022928a94530d5401a8d8d1bd23d04245804514521f72ad6cfe11b2e55d47004f3b86620ccc79d550d9e363c841978f229c23039ca8580f10662380a483c2272e4238421f6c2990616241c1ea86cf047e09ac1f682eca98f06cc7c7509986aa42640228de6a77303b40708e64a13300d4a6345eda96217b2780ce971f6e3f441178f309bbb36046ee8f011f7f0244a864e2d81e24ee2713c43f081538960ac8157029e3c82708d5ad1f7d37b66f68e2d1c4a3844713845106f9422622684129eab3b4c84c908920e658047aa556580725592a14c04d2851512ea2580c8ae43) (q (ReplayFast.packedGroup 6 0x1dec20d861103c61eacacb87c3039601341d9c18302fe0f540fc8030865b11fc32089b483c71844a1685290ef61efca0581210d9e078c1d992850659366e031852b034a06b42948523002e1dec3d78fb7281604846c3c3f52a3135ce6b98d9a802f17d400b4d8380965a3a6bece251cea054c74c47ef9ae601ec3f781d11046200c6be8ed31b063f946ef4d7da7f6569c79f412b80f637ac0e888211046209c3fa88032ad637749fd812b1ebe0ccc79e4a2980f628a46be86d51b0d28a66b98a292a6535ce0778d729b3735cc07980eb1b350f6653b83d9163935ee01a8037006635ea6cac3991f9636547e798211bfd38a6b2c91910db3079c1b4832c802f018c368873f0bc2005ca1685f90b2e1f0c36c852b2b8e18749a891b90cba19e433e867f0d1a090c8a787bf24be0b9439180190786379e0ce83ba80331b441ea81a902e237341cc92d1305e4a4c96485c7147e28cc51e8019146937365348b4915ae2c3c2898aa28db3018c0d281ad002e060c3e1942d0e7e1b441ea86a72c32185c15588ff04c25c720fbc2fd098a2b645ac8aa50db22c4200bc5e10e7e018c3bd87b30f5e17e43e181f70a4a14ac39593511fa206a4b8183b702e20c5436896ef06160bf41cc92d12526005a17eca6916922b5c58786d9154507de3e185970b32163c3d787b307ae1cfc031877b0da206b40d28171076204841ea93510d4e106ca0586172b2e07dc83680752d5a45aa0fbc73f07aa1a9c30b863f062a0f142f086d1065a008413182ab05de586480e824d05fa07dc6f386b700fe47c45738ab31b9a54aa03fcb7116f613b403f4de794f229dc533868f0e5e4c6a6e6c3bf10e9362e7958d8b1bcd12f622384bc923b1c7448e4da3806a00e477f44a78cfe129a43cc75b10f128e604c9694942308dc1158fb880c717d4031839504ee0b2e1fa81ca84ef1d6c6fe406380c60b2c714819b0f72163c2cc85f90b2e37f4368819f0336030c0638e7b2d7a0c2c5648277011a3c3c6df8a3884ef01ec0e888231006142c13b8a11049228e482e8da2942302e46e64277844e01ec0e888231006209c2858e7d2842417451c80b9142209da73ec22700f607444118803104e142c6f5956b04ee09246d18a3884ef02e476782771dbd39ee368819b0186031c28596bd061607a46f48f0f1cf309242f04e298da25bfc3e182e69bc703c402381512ad65582165c0630596378c0cd87b91bfb03d404d964e9bdb11148934de385961b44a0183d305cd241e78f86d51e651eb67e686d520110b9e07a809b01ba1eb4c0442cb8b2e018c165858f0b3217e4b7f89070f860b9a269cecf1d963af4116956a86fb5fec82e42e7833601ec56481d11046200c04e819f0a161b441be82e709a60144a1080c111fe417439f80b90a72373418782172531134e26980c91e1e092439f93509bb33b7c7408ec127ba3aca269c8ff0eae1b2c31e873f080d0b9e0cd819f06fa01ec56481d11046200c413850b05ce03046d18051011a089c11e84d301723c0c5088f7f1bbe1144b234a118daa28446f14da380f607444118803104a596481f843f1576368c7bf8dd91e063c1401c94149bb354cc9fd8f4d06623dc26d1c1d1104e55ac70680351e050b9e0cd807b159207444118803033e142c173905d01723734b5e929885cf067c0cd8d71010601ec56481d11046200c28586d12cb240fc21f8abb1b460a3c39f96270cf20b9c968929903063a0c94993fb1ee1368e03d84d3017238346e6437d80f62b240e888231006209c28586d114720df40608f0f044e092405c8ecf1bb2284476940b9a7f602e21bec07b1592074441188030a1635c447f87570d961cfc203863d2a020df482e80b8947301ec0e888270a163dac7aa8f3b1472368c82e82a325c1368e2698ded1e16619251cc07b2cb240fc21f8abb2a0200d4706490780c60b2c2fc96ff0f8616642c7850b033607a46f4819f0da228e413a80c1120e508478782491bfa38a46d184cb098e2cea714c19f1fb23c842268e289473142c0f48de90da235c447f87570d965af40c1873f080e18f482e8a3925324b449498fe8947337fc7e28fcb1f9e54047d384b7147137a66f482509bd7011c6f54e779f7a3f747c589731f6137a68d391b11e863cba20ac65d04925bda165c1cb0da217e40318de904ea0a2c14e858f0b32105416596fe88ff03c4b6042cb81f63aec368901d2cb210fc55d819b00f6573c26987b30ef6142c0c283f723aa089c345847f005e383470880e3059646746ef4e1189a62aec70681d11efe208c4129415105a417cadc90349c1b03c40e88825104e1f844cc84bc9b1b00e40788eee9577011c79344cd8972433220ac0fb0da2018c6f485991d760a6413a87af0bf2573c28589072dfe066c6fe96ef23aa0934b2c91a7082a38a407384cd1b1a542c7088abb1c1a190455b4e298336368c7c34de98f5e5bbc1854ac981de38a2031c42100c50b2e07880e31bbe2b2471b42519d523a820f4c2cb1c51047e7a08f0080c737a42c785f503d214ac29184630a52018c2fc811f0176030413a85990ef6142c36882511cee39e403d81d31046494ca03971d1006591404682b30d9e0984113868b309a0a8c05c8e7a84a337a42c785f503d214ac29184630a52018c2fc811f018209d42cc850b0da2054473b8e7904a2501cb8e808d0566) (ReplayFast.packedGroup 6 0x5af4111903f1d863a4c70840ab8bf235cc08f8401002e0f3c6c080ab1aa90df6706837d2485107612887ad1bd2146c7f98fc70daa3fc2055c681044217d42fc97031d523ac405587572cb26024a3040ab80f61f0c0c286812e0610743409703231e07444128185015619f40b887c3078a18541d98717080a602476184bd1d260df47bf441d8f5a10746f448d188c658da08fc01708c6047c30cc1670b3516e60458eb2851b1d5cc048ea6844301dc039859a823f17e46b98401002e02142fa84632a964ce421196370b3616e4043814d02da047c01780290b7223446b981710f860f1413a8879044240fc55d83cf15aa1864130828d01ba35ec9218e9314521fba749c2fd00fe60443239793301d1866353877b0556546c30987ab0e55047e01788d10f8646c43d683cf10f2088408f841da686603c5c7440188021074152801708d6166c0b386d11d6a02142fa8e932859100620e80c7083a0a94148829f002e02142fa877b0c32118c211859b0802059ca8d8e4d8d9e1eccb8e4085810a02042cd441d8bf2005c726841d1d8211ac75e441d8d4e50d4254841d0c26166c155816b03553b0600b8e4d0d4e17d438d85bb0ef606940b591bf0262166c2318619051a3b043d992cb0d153b0e81f8abb0fc13b062fa81c69d7b5f542cd4eb588d61974759c0870b35393600b8e4d0bea1ebc0d291bf038d393600b877b1c993ac60b6962b258539368e581a4932f504c9ce859a8ae7443c7bb8573222e393488c844b132d3aa60b395fa9d4f4c644689659087200bc10e421f83be087a750c29b256d1eb63d68ffc85d30934a14429d85d20b0a145c28b053a1a2a74fd70302953a7633e935c9cff0c3c73f4e9b8e662434c2f4e9987de072a6bed7032bf501ee03d8d7c9d2f117421f4e95851a4d4a749c7b30ef65bfc1fb80dd04ce4b521f9d42d0d9e0fccbc44e8f8d5a12aa746d70324a24aa2745c257298118b65288a3d09e228fa0f3d61d0c5a079c3954e89ad462942743cb571d0313145a34e7f8e7e605c0184e7d8e7e50fa73dc3cd1485389e94983c714a5389680c906f06663b32568cad1206137fe54683cd1479377e94993ca9b373d6c853834f20910a8e151956e9aab19f4b55495192a20bc4528487987e60fd443c495185e228f45268d55147d00ee25c95a2802f00ec00b943b02ce1dec2c785970bea0e54aab839b06ba1d6c1b0914f2cb2091c341843f03d6502cc44914f0d02013c0a188510302069413b81c890a300c4187840a807717d401d481f9f7a4004a368ff50c4229ca1bec4510896443a17bc15702ba3b8a01dc01702ce0df417b858f002e0df40b39455002e046401d837d07de1f0c0d281a7053e0f521bec58f0da200eca1683b706fa14ac09680172f82494497047e3a5822d62346d42d02ce013cafd875b229e0ddc83686810e524b1471340d380320944800946d1fba3fd47048e7703d23ef401a815908961884069437d8076005c0b3858f0d1a0df448e87b906ee1efcafd86cf2eb60692346c58f0076005c0b385290842106c34681a5034e5afc14f94028d1b059c027877b2bf606043ad906d28150bde096858f28a900ee01d801702ce163c39f8e86807700ec00b81670e7e18742c78679229e1efc0a5812d0f71078e4a88e931d320cbc74d41db9c4a078c7788333204d06ae0d28299034d00ee3e186d1002e366ca1684630a56076c47f91b90bc206ac01d96f10306207a0d5c167034e35c408c959d0b1e453c0a5403b8b1e00ea08dcddf1d4100ee36880171b3650b40ed85e10bf2118c32e8243044e46e430485290a56059c3bd850b230e494c1ea82750236502c3d5875b2bf6052c0d28101052206ac172803a83571a340d590831da641cc8208dff2bb906ae07791b51dee3b8c76282bb309d00ee1ea8275078a142c0d58a95151a2acc5588a5f00762a8a0d5c1ab01e2074c8da8823104e20b442887e30da60bdc6e684cb1cf63b0c7568ebf0096555273dc2bb2b6e3ac23f1ceaf2b6e3af20d5cfbb1d3a3ecc0d580f30da637342658e7b0fc63a2474a8ea50b460d1c56f4e7b9f123f847dc85a3057629c20d5ce9703563f0a08dc72302361efc0a586832cf639f20edc6d1002e366ca1684630a56059c0ed96f1030606940e4949b3032489c18598712dbd076e2c781da9cef3ffc70484b91fe938960f18331065e3ad20edc01702ce14a42958e771cf638940ed4e7d8eb606946fe96be83b757ec0ed81a49cf70f5473bc1a72bf6389692886169bff3b4c83983332035379e347948306d1377e7ee83331f61366e29481670b1e3a1a346ce771d410da639b981c83c740847718335215900660258049008a386a00bc017003205b4031c247073500662fa801700c61b440f18369285a0edc1be83751b3614b42fc87c309521b4430a94a90cf219f433f868d0f7e5c343918ddf05ca00646f3973e9bbf0914b0b830a9b37078c00b86d106d250b41db87b90f7e19e49704d8785260c2a1dbc46b247d0da60f1801700c6366c2968525025a163c2cb87c30f5e1dec368872b054206a41db8d8685431dec3d7872b0f663edc1ea828d05425464a8d962706d228226cdc7b303c6005c031877b0da2165c3e181ad034a0ec41ea82a12b2e366a6c0c035007200cc6c04d9b8e7e589c0fc85392d5a0c3a0f1cd9b002e018c29581ad034a)))) (q (q (ReplayFast.packedGroup 6 0x139403888ff0c21284600c96a893830fbcbac87bd0e464e3a1b1c4b306c50df61be8d6e920f2c645888b15113e2c5a08fd03f023e003492188cb223e111489a48cb88a2112c88a481f82ae057477647ef8972397a3dfc46709511ece7c090670696436a20ec41d1c49184673e81f91cfd07860f086110d151ebe235865d1d6a0edc03a824303d639fa3d6cd9f2016122c80147ab81c603a46bb472d857a41aa369d2931c4e2aca346d0871eb2411cb798eda801b3f4c707868d1e6a00347e0468d9fce3cd41a58fc08ae711ac75a8e790cb9134e0f2821c85cf0b9c85244a58e6a232a20ec68d1d960cbc75744018a5612a21bec0ef2d150b2e16581a685cf411c310909285b314ac2b942cb834a031c1ea42c38d5a098c15542a18cf25fe20f4cac903d10a3e84d906721b63e041478e64853b0394006428f81ca054c006428da6862d9c5a485c316f907de8508edb0a36423a0f3d24702f1076e1249322825753140d240d3853a0b0c095908480ff40447e9401981a617d400c819b051a1ebc6fe81c5022201fa00cc01701a605ac1508019002e02142fa87c308020f540d440d3802e16e4110808501a6059c04684630bf217d400c81db03ce57ec6be86cf24a258ea0f3c7c308020f540d341db8f8600640d281830839034e00c8017010a1b442dc87c30bea1dec17380d30146037472681b503065bbca1687171d6a10740fb86ce81a717d4368801701a63ad4a1683d70eae1b2caa885b905ce0064042831304421f0c2fc877b02fe060c0c081852d7a0b2c14786cf21161a9401795310a1218f416c946103ce1a2c396846d033e05c4368832d03b6134cc1792d10da64a4c01f8b4d14da4584589432d952a2a9c546820315610a3e0c187aa83ef1a9430b9693051e1292069c2e70032005c04286d10b720c4c3e185f90bea1dec2bb8e4d030606040c281cb2d7a0b2c1eb8eb11d4e088c03d8e971bd640fc3d586cf033e034c56481d11046209c40186d1065a0df49688e89305e1cbc0fb80b90ed2524449085c510922b6c523969d14d90df676c8f5720fe4c3483b432d865a1eb41be8e888f5b3b4c01a9538865b11fc19689c08f571f0c20ec3d503590b9e3e185f50da2069417381c48243054c09040d383d21074069948b09491b3e04e80c88ae7068425440ad88f202b2269cddf1c4912f62f084bd244901fe0e2807f039112f682e8a0888030fbca4d92270392071c06e81671e0d04ae1629042803304ac063801887e7603c5b3437d8c8202e69b28b608033005c09580b900310a360e481c704ee094608897c08173066c3e186d1237e0b9cb7f407f82ce515200cc017080200641fa8eb0803304ac00b83f30bea10043d787b30f861b442fc85b900fe006431f846b1d6a166c0a681670d4e187c0b88dfd0ef61b440c283f707ea0fbc8ea828d04a20aa499980b915462acc553979b155502e66f581db03c64ba474381d91042208c41387f5106e200c05c84d3097a08c46c68dd8817302e41be9810897b375c75c8eaf1d5a0af4ad9437d8d1a02e436984bd301d09461519461141107de3a387490e8a2be200cc12b002e0fcc2fa84010f5e37f43d987c30da217e42dc807f0ef606c41fb83f507de01ec8ea8ea704463a5c81f8019023607dc40f81db15920a8c4688da31d06490c1be8ded0ae507de5568aa50d9e2ac208dc2fd03ee4bba069d03f00f609440f480d31b8a078c01a811a8803005c2dc91c50801132e3a3874516d9100636880170bea50b475a812b099637f43d584008d9f2aa49838aa68997005c2fa86d1025601fc26581a688031dec3df8717080252a2265c09d0b7205fc0e581671d3e166c367846323aa132c10f959c8d1b389419a8331202d132e34681ca898f059c0e5440191a24f621f9c07f034d04ae00b812b02d601fc0d482a1822604c2095c07f035904861a5800c82370944483804725a502ae166831080ff10040ce819f002e088420080850bea17e4368807f1d1e12a4231859b02ce02ac4cb811b1d6a1d5ca1682cd1411046e2fa86d1002e17e40428401044201fc25484630b36059c0558997052650fc38b9808815712a474786ad286a1dec155861303f233ec09087af07e65c7203fc0170b7202142fa877b0da202ac2358eb51e1e1d5c365942d0d4e01fc14495cd14121a2a03fc4010bea1b4400b80ab1d6a16e423580851e1e059c0a695510bf215dc6b987c3285a0ec414686a70ef61b2cacb87570c7e05c41e282750da205fc0c298092e0606d415082ab04c64ccc72783fb0236074441088230fea200c443807f0fde42240958ddd27f63d247a9407f80fe6044c07868f097b5e4c6e6411b9ae6362c6ca8a11023612f422684cb098e38149eb8d98897b37ac6c087dd0faa2edc401880d0979046e7048eab023651b4a0044bdab5a12f47528d792aea375225ec12529aa0e1474342a18ef6183474a840905410a36a1686cb0eae552c211863d005e53f2055c01701560a4c368899705361dec14486cf0d162344b4b411f808e360a055c11f002e16e420085f502fe0604055816728aa57ec6be839b1d1a087c34640ab880206040c280ab023e0f3c00b85b9010a17d41e2877b1c9a3a54b81828d0bf235cc6c085f9002e17d40428e4d2e063ac42dc817104ea1dec74b84bd01ba0984a8d44bd80f610740e888250f86) (q (ReplayFast.packedGroup 6 0x265a488c68f0e5e1accc0e86ff126224bc47388d512210e9e1ee9771074d244632089110a8a1da2779c737205d3bc6397948f273d3bbe13597bc9dc31b2417f960c9bbb0f746ee89169dbf0ec41fc412181ca048276cc67d0d021bd276bceb124d53616a128d849da735ccb218ea29da308b411b90469d9f1eac0708e0e8db3478c36c4ecd85920c22765c45f29ea5082764c12f07253b160fd84588cb72dccb2b8b148cb3196c32c808c9d87118499c4ec188c258da75ec67d0d021be2056c26d01593ae698e83b929c137a634f8de89d6f1194a104eb588ae114c89d4eb3abee3a12758c67f0d061be2757c0fb051649da54ec8ab30852a465488a9c85871a9c1614ead8e6e0c643ed4ea782aa3a9a755c23b28293a9e0b08f209d3f05740a88f649d3b451c7c1854b225d1c9e38f872706f12c26ad49378882f1c8429842638d5a3a7490c84ad04ce098c20b4a9f96122e2204bca41079a2a7a04ac097012a23ea74ac0fd0d9d3a4e0a98f2c9d1f1a2ca88948a9d1b1d0ca2e876a9d0f1accbba85b69d0b1b7c73f4a3981c628e2741c107254139fe3738e7981fa49da730c1830351397e23988c92fb5384655583cd14952f3e36f8e1096132c245e74e4f8cfa1a0437d4e279c4e2e22724cb8915c60e145574e4596462c5c56f818916f50bee17d80ef2b35389ec098b629c4b05b49254e118dce1a2a706cf8320163e8c6e88151020e4f3c2da499784c2280c36489969b671a5c12b87da9b3b36cc7e680eb1b3936ce07780e91b651efe23187be9c132c6c2788ae29c0f2b641c28aa495871ccc3988ac2860721ecac1430186020c0c0464305860a0c1c0464e0587b62b8a6fec5c5125937b63b9874b2606493a6f5c6c901b24dea6f4d41b0df1377e0b88e8a925b48143c48929118e45744964a91863a0c6454842f9857e0be26eed16f2545376618c874b07ba4a8c8b793749baf4ce496f442f9b9e400c78690db085e40e26ead57327b6615a6e6c1ab2cc5371625b84b31c0d100620081a49b6358bc0d242d58eb21eea164c2c905aa1a2a6d7c68f2b1e27a26d6ce4905760afc7114da3a2f6615a4d2c099134936661fe84450865365693e93609b2722442194d8d9042208c4068bb727ce04da6c5c107296536168368378934b03c44d247a58d661e9245cc775117103b6076985a938317ac4e040ab847e02aa2f6c1570bd9360e075969a95431dd4b70458b8892162a549ca93154136060af92ae9afb1a4c937438f84660e3a515c22b145535ee11493dc9af3053cb394d7382ae3a126b7c4612601355611495b69a37091c0fe421f847a087a5eac69124150b1e35b82c68edf1a8c3b74bc18e764d6a5d6c1551a351a7692d869c95f30fc47d448438d4e210a4aac0e912a9214e079885295ab1cdc9d04ac98d6244e255dc75d212928a63448e449423364c13c8f8c8cf719ec34284ac932f50841724951a10e3d641a49078887718bc21d491d800652ca483cf7b1f0a18847a7400d9fa6383c072800c91971cfca2c47ef97821fbc2ec85d717591fbe5da85db17a911de8f491ef08ed1ede0ae81511ed11ebe8068fcf0daa3ffa0fdc1fb1cf90dc60e4837103891e6607880e31cc10ece76b8f110daa3c2217ecef31dce0cbc75b42b982ae3b9a08fd38b1b5e584208dc1ed0571006608f80190bd6046c368941d132d047e17e811e8623066c1d9411f823e1b4400c85eb02360c44369d52304a10c4629587af05421edc391859702d617fc07f8ebb283a0c2c18886ad00ea09143f7891d0226071208dc0190bd6047c0b5811b052d0ecea0e97128237046c17ec11f0bd60064a0e9523298a09441d9411b803217ac99b86d11592047c2f580192a460944368811b0f3206740e287b30bfd046e00c85eb2a46047c46586790f7a0fbc33e925f283a14ac99b8e970aee1b44508819d036a0bf408d8907090e119c272808311fe088c35386d312a243cc3868a7292a318444a88dad091a41ea508c0190bd6548c08f82510da228443d981c4923b12b434481eb19f5232e00c85eb266e047c29586d10a5a4b8423596268fdf03e43d980dd08f212b23d9c467312918763f791228767066c0e2417f82a23f9208fc3b302ce00642f58a112b8a047c0bf84a10f721eec0d894a707de0b2a308ca710b8e29e22e0c4f90b8115ce96c912922650ece0bf801907665c1408f80c723ea17ac30886d1266e15cca0e85771d2e53142ff84c30942241c36991031c863fb477a8f73220243d446580e322390ece08f819f07651846a0e94c51d310ece00c85eb283a5c4c08f42c383f21872147c7b3051d05fe00c85eb023e0b0c0bf86d114510b0e00c85eb023e05fc3688597123905fe07e85fe823f047c00c85eb2a463aa40d2411f803217aca0e86d1266e18442b9811f254a265a08fc0190bd6507430881a503021b4499b8573035a17fc26f80dd06fa3a5c261817f0306548c2bb8abb15aa08842dc82972f9e088c0a6811f115e10641ea83b3058600c256ac5eb003218443689337159315cc9524abb806a00cc6c24a29852e5b1c2ff491d89ca17fa3d7c5ff0b2e5f1a308c0190bd6184436880851b6217fa308c1ad0bd6006430887b90f6e069499b87bb0d0619e41f7891d0da2471c0c0817f07aa1ebcbfd461180324c2400c85eb034a118c99b86d10302060c0bf83d51422) (ReplayFast.packedGroup 6 0x14d2488c745122140868108a6ca0ab127c24c868aa0a3055408189130a2e4fa2826c1c5038e0fdc06e50498a9615248684f1f8d2e3c7a821d53121e9410638e83769fa310b47e8503581722e0a818c0e9286140be18e89ea9d373a6c58b50278d2229e45c28b59163e096c3209585120259aa78dcf1b162d40865338a63040629da80ec603245d406e1ee8a70a0330f74bfb870923d1405e2ea8a1687db061c1f650138e924e4a6d7c6b71b5d404635996309e173c2c587500d8d221a645275009a3d25cb453a4f0b9e162d1a795c0a32b313bbe21688b6940313dc2b549419dde5282436c7451e551ac62ec89408aff176482b91ec868b235434787350d62590450094912d2219049c0822b009215fc36b834510d93ef67de8ad8a0072d9cb9a8b5890db03cc436500187fa10ca7ffc67f0d061bd27fec47311c922f636488bc87bf29c41ef8ade9ff3237cabd4ff582ca33e27f9cb8f15ce13c458f4fa38e8a3e8a7f8c73711d93e8e358977a9777180c3208bba9e6b504458c4bb5976a292254dca9b1f4537162e98dc49d0f175c7434ead87923ab23d1c6c10f450c0e36083029d8b3b14aa54351862e0d4255fc151157d1a762fc869c9cef130c73b4f118de23c424b7c0ef12dd2c1e3a18b06893b028424e4ac38e9a3cd24a6c72f15850d6e1ad894c9d83126476045af8b8e47ac91c870108e21c2c8ec85ae9fdf60a4963476f8e661dba336c033232519ae335973286a30f7c1a8466b8cd619b27f4c22b267d22de2ea88b6933b117c4ce4fe5846e613a34ec4670d39393635291568f631ec47264fd18baa4bd2094c2330251364e6c987d49f9f03fc2338e2a9f9b093c9de4fcb8ea261ba7e4c5e904a13f1e4ca89710792273a7e2c51525193a3e14f8d1a85470a8c7474fc1852a51fa7ded81516ad3cb60ae8f2c9f770c3c29a4fb7ab32070a768ced12ba13ece34d96149e5b054c0b08f2c9e330a94a88849c9d3f012c0238f1889a7090c2694e939d4e3a7c7498fde86f71d841bd4fb18e8651c43b64faf845e5812583c749160d3e167c28b229f573d545514f6f8942552a7a5cb8f15660e145734d9b9e96366c7b7834b20a93b3e3d58ecf1b3d213e11582bd1456082441d884e9f5336b48439047058a38ba7d1cfa304393e9e33f92ac9f4b1bec37e86c52f013e8e4b482249f1b3e0c83590e9214204847364f8b88a611548704f4b9b360d241a38f4a9d4b18bcc20449d893a591217cc23705f10ae6752815d05713a967f081591d493e1e32c92a49a7750d42558d3b07853e163a1874f15c915c63948570960f1d145834f7f846208dc11590129ef705a44bb4f77a536135a73ac77f2e1535ce6b98e74854b0a44152868a9d133a245c44d758ada014c6ba4ed38e2e1c6c2b74ecb81ce12dc9dd4eb5969a2cf45b48b5f24122d9a73bceb508aa45123c1ca630f0629da5d6c0471759395e73b8f32923b011c4108825101a24743f0461d9cae187273bce070bb22c8a72bc4b3096e395a6e2cdc51ced39d6b218ed302aa39d247fcecb0c5e23fa751c27903e517b62f694b11d453a9e0af8ea69ecb1d847b24f7196222d5c2788ad89d473f7c0ac815d1d453dae5528ab50bb22aaa7b2c149275e477a5e9cbd314a93d7e12481fc9eaf2c741c28acc9eab2d1c1c28ad69ea7114c02c4e079c0e2d5a2a3c4f90a6914fe29f854692832504b9a447b833211ea7a8c07500e60e6ca1246ab8ea21aaa1f4c3e9127d3d3e12b87772cf13d36b7d8aae9e9307b4b19430387ba0c0c9ba45c182e211b42e04daf85e236ba798ce971e613ca67948b929e8f1ccc9c348f58ee61b0412a88f49e8760bc5bc4f4187ce48c2743c4ed1d0d3cfe5a29777168d3cf65538b65070a2b6a79dcb51098a2d0279ccf3914d12f4e51e83df14652ecebbb8f3b16f52eae5d985d90bae2eaa5d9cbb30bb62f4a79dd7732eee2dc21bfc37f0bb2175c5a7437fafba2d421bcc37f06f252f467c4f3996960f7c56b4f3796e614745598ae716fa2e145c784ed0c821dd430189bc8d7b180c35e8808887b00bc21e4f358ea21d545834f3395562b7c1c28b7a95f71d3457d4f31a4c61102795c6b51e553cbe5a897df16ed3cae32096b09e5329e41ef8ae69e4f1a5c8d54f2589ba1a7c2554f238d7610b445088e709825d9c8eb4f1f8d2a290a57dc74f15f53c765ae981116e13c6e56f8b5f04062dea5dac2f114dd25063ec89410f292bce5da820315e53c561ed8ad89bdb180c6f64f13810a13923d1c25b07ba1e8a788d39d1c153c360e595fb03913c2e59e820315ad3c2639787689e0b0594a284afb8e862bea781c74d0ea22e1a77bd1511dee4e5274dc3db15bd2a162f0932903f202fa1f9c3f3171d2a06aff91f694cb1e548ee939e8c471d0cb9644c9950a2a040c48a648963180c3b8868f0e5e19043a2981d23e224c449788e711e62354b4c86230dae5a443b4822b084e132425881610fbe23ec02c883f04b60974101820697770c6474d4af595ea2eea780d17f227918f636682170c7902fe35680be877f0c5c1df447d8d4a11f2277c60509de243a470c8e10dad148629085b69dff0facbc3989b2299276639b89d888f706441f59719303211ea23ec42108f93bde09993a888fb1cfcb0a447b88fa11ecc4d80309bd71cdc8b443e98d220fa2290c7770a41265e1f882ff1bd6))) (q (ReplayFast.packedGroup 6 0x17f4233856b15563df40c296690056487c6d8456b868a2ad42038aaf072e2acc1f48aa70b8a60c455244fd868a2ad41f48aa7072e2acc2f485e515525cbc55543458bd6101c557839715660fa430d8aa70ee225b455884fd24a650b45558aad09d61714bd28931125e23cc1a244fd87de0fd4196440789fa2ad43e2840689fb0fa4553839715662ac43a18aa5265e2aacba4966915522a04551440787d217acba5921507de0cb21f4c3e909ee2aa42038ab509fa2ab42e08aa3254a18fc8fc8aa489fb17045518397156615ac52f84fd0d1e3d322e0d7fd15560fa427b8aa9080e2ad42eb8397156649a4558456baffa2aac1f484f71552101c55a85d70e9a13ec3948aa528fa11ccaec8a8d1276480ca4e81712c1e2a542788ab089fb0fa427b8aa9080e2ad427e87210e365ff45558397156625c436089e7154615ac2e0479d8306513a2e0d225084212f41618cfa8b570f14b04456b8d824acc49f88f30986137455792e70dad0fa61cb8ab307d22ad42f585ab0f8a2ac4557868f002e17ec261840715525bb448f8a5f151a1704556856b2859170635b864111c25dfa2b5caa507d22ad42f585ab0f8a2abc00b85fb080e2aa42b5845b2dda297c3ac856f072e2acc3478ab10e5e5ff455583d707de06c454a9161078a4f340d49609243d101e2f585ab0f8a2abc00b85fb09860e5c559868f15621cbcbfe8aab0ee213b43a38aa50d6a11cc2ea96db11ca2a8c556942d07ae0fbc1fa83f7152a2a3452f831d04b64584a399291279a101c65e80c70afa2c2461645ab8bd65ff4555933723165f942ff8aad0aee2aa4261889f15490fa655897fd15561d0c1f495d915490fa61cb8ab30e5e1d0cbfe8aab127a24ec46a87d72e464ca455143a7927e24f447988d50dae1e9c3b4439787d2562410883d3155e28d43499095156a1dcc3598ab10f3a17ec261858903460e9c1e28a95155a095cbcc86030c822a34bf195f312062404554839722ba11b4bb9925f15550e9e3ce8ab107d256245578211212a2ad435983d3146a1a4c39e86a30b12068c1e28a952f322a34af9913d14be16ac1d387a30b822aaa3cecab107d256245578211212a2ad435983d3146a1a4c39e85d30bd21794bbb8aa9154a2aac49f847311ce5f7c55686a30b12068c1e28a950f465e6452f913d15190fa64578aa7156a1e74ba48d650bca59f40c2966915521f1c39085bd15462ac45578aa50d024c1c8fb85db07d22ab23ced6650e764d2455a8aaf0d662aac553878115621d0c42e85d30bd25ce45548aa5154615e49838a1d20e61aa43ce8aad0c7e10948488617065a4174b3745ab878a2abc51a869314be0c2c1d387a305e216aa42ecab515621d0c5538731155e4d2451a86930d662aac5528f6b08e61e54b9c893f127a2a8c47988d50f3a068cb6483c5152a0cb431f86410f462ab452f875f0d9a217284ac7c3231542461e88ab28f1f17243c7508d89c652ba844c5d516b542162e48b5e9f8303ec7e05083891655a283fc5170b0914ee29d85baa0f7041c04c8176a0ef041c1a78134a01b0afcc244f539c460d2c6fb4f3f8bce17f2213c4270c8a4ec2793c1030a36049a745d4930c01377e3b88f26908f1a5c10c884705013576027917c97770e347a94b4388424c5a507c6912cd51ff635d860308e61ddc34b82571d163d3ca3989290b4a283a3dac64f254e4174abb47af967e1ed4b3287ae8f6b176c59d47af968a1ed459f87af168e1d3479f893d11aa1cec35181a30b1218cc8c28b0f078a2a8c3208ddd168644f453447b58f5e5cc459e9589168a2a8c3d78b4707a6290c39e8b0f2d3e0f7453486a3227a1ed43208b428f6b2cfc59d913d23f22d0a3d7c79f168e2b5c27881a3161d1dbe9cb97511279185627b872a882b1d145dd44079a7a1ed46ae43b3a26e0c64b6b4207857a081c16cc7fd30ad086634b87868423163cac4873d26924a7c3e182d904222e243a1858903461a8c1e28aaf163638240f78733063229d410c97fd16f108665b784ed0bae37b489e8b8084230b64359929f0f8617d439e93490b2e16642c785770b12068c35183c504323e1431683b3080e13c41088add0c8247e47b84407952a2c545668f57062e1dbc49e91f7162108462788987151a2b84b4f83d725d63c3406c808d0422194c38a94a287672c74bcc8ae4843316241e286a303460b6494f85f50bf21cf49a495890b2e163c10c83b314a22ac45a38b71163a0c643a693d314ee101c301913d1705101e12b86930d66518c5bd925f2a4211b46ef43b38b1e165cac4929f0bf2162410c83c50d46068c16c85f50e7a4d2420a863f0c8e192432091e50c2a07b482e852b201a142c203837f2eee24fc422966f149a2c6434982570502582c17783b32a1e1eba806c73d0d461854291967c882b0b643a1873d269256242bb8415127e24f447988d50ed21ccc551900d2cd62a9220ac2d90b1e5ddcbfe837e85b34a7c3e185f90e7a4d24ac485970b1e2e4459182d90b12086420a42d985b22e3220ac73d253e1f0c5a59589171a2ad49a48a5517221ccc2c78b750e8e1a4c2bb8769124223ccb358b5a85b31a8c31f864123ca1854b388b8684331cf49a482d9254a4894210847d082a101c3408218a0e71d3495985d709da46ca467c6b5119d0d661ac8394a0df11cc743505783da2f0238cc7190e4a) (q (ReplayFast.packedGroup 6 0x163c0be814502920b5430f838112ce33e4a3a82e72b7a411c76d8aff17ce2c1c5e4834d0e621db428893c28c3f3ccc83c45c181463d641a7909d077217cc85190a10b46059c027861f029600ac0128f7d2b324b6c2e0461f869e42741dc85f32a4642841a7909d077217cc85185a302e2028c7ac8167052e54842e0453b88ce1584158853b2a4617061bf8b7e802342841a7909d077217cc85185a302e23f4c0518f591c5e072404c9453097220848498819106e158474b82b102f2187c1a1836f06c200448238ed104150ee67e9834f213a42840518f59213617fcc2a855f1046221c1dc81bd0fde55021dccfd32136615441087f501e217fc0518f59277623421cfc57727590d3e7e980a31eb215dc2fe88e103a22094435834f1db63f241a1860102c606cc0df81bd1f1e421c717885d0ff636d416280fd208e0d9483c95bf214a0e2e2349420869f15dc85080a31eb2145c7e985fd11c246d408294c685b713dc9ab427f904a0e2cc0141f7873a0f520f8c1571349028e8508fd3014607dc2f981f1213a423c2f4931d04fe424c76d854b20a107de3b2860083e300e40518fd302a2011c85085f3213a145422781f11c5e038caa381d12862490c76d8823104a152c113896d117e424c6da928d00a6116c07e819b235e3e3c83c838729dd07c605185f3213a3f4c0998d09036e03e47c7885d117636d429e854b0136531484981c1290e116c36683b903e2069c34682a505b655b20f8d0870566041c0a88133034242049b7839f10fe2c4c4a8834f025e33e482340a39fa6054402390a1214617f42ff85c103ee38bc07c80a3211e00e40f88edb02d6066c0ce80151b6a089c0748a27091a490c4118451088a2edc852909326f2372c31b41f182a261ec79340a392aa028c0e98d951db5028e0fb8e2f01460544850816b033600546da8227006603a451388270cea424c2a796051b1a07c485246758c565664329867483ef054485080e328a6208441187f5176e07dc6da80912ae654dca8b84810972423c849931d0b1e552a0fbc15128a6208440680e303363b6caa389130a1607dc2a78f6f21251d967e981512142426c2ff98551042208c4068bb710061d947c781b71c5e55d46da819b033e3b6c8408103024a5354a6b8335068641e480f816d23fd1d967e990a1213603c4a77876501e2550c29e815130aa208c44388210fea541c84987ef88ba4c7421c908f07f6121422684108ecb38bc1a185ff026607048438951069e05b4a9d90468b833e3c0838fd3214217cc85185a30b8236d4513809303cd17062f981331a1217040e381c5298a0b74170940c8b833f4c7c790a10be6428c3b280fd02a217040648029011e54c440e90928b8342847e98f8f08ce17cc851921f0b461d9407e81510266170448f81d112c653bc4109093103245e498e843f0a7605ec0b5859903ee4cdc5d481890fdd247e13a8f8f1fa6038c48f8e2f02d605b4a628edb034e41e40e382df053e411c4b9901e8b8317cc7c78fd30266071c2f990a30d4225a474b909312c6153c07185c1167e38bc0f897b08ecb14f4c358d8a84ff1184850827f1b6a12840cd8f8f263a424c224854b11762cfc28585c90b864ce4b1b85bf26122f5a13fd0a102be341c68280af01d221740e88f8f1042208c41281b7033a1fd44068bb7117e38bc8408091255655cca9b827f01621b0c12a84830c6e4c743079093214a11242a5858b29f61d94a1887310212042ca39485da142057c07481d1104625b484788031042203401993b701263b6c42e8f59020e550ca7d853d2d652176088816310ba25ec29e94310a1604c24bdc11102be074441087f5104a06fc84381bd001238bc9219509208e5a8483c95b118d6183c852496d889e1454a9249558a7a153c4d59092923f03c4071909b002a38ba3ced5cb0f39238607188d1837a38ba42ec44f0892423c84987a787fe159a3cec5590e5517060718e2f05c25312232c69b24ed07c6240824d049e41e4124901f0486411c232908f091a36d40f884fd905a61e20f8d40304ea07742e081f11db5119624084fd08c91706a0181a104ea420419793aa89fb093412790790492407c043808300ea20c44038659261213f42e08edb066653dc0928f8f035e3d622e0c0870a562344af891d1051913f60418e8a88cb093412790790492407c121904703ba089c043808303e607d413a833328063b6c6da84fd04f23adc23280af009a0ba404698770c6e3f4c8239079033a01240ae8f8f214217048df81311eb200b4080834b084650e424087e90b6917060748227015e00cc295909d248a424c2e0922d08a6122c4aa45c18c56195c908856b890255a227eceb7015e00cc7da901501d213f40248637203e0674508903d0ad6385c0269877204a057492c8f45237e14ac81d93a508a6112481c903707fe159c2fe456b89fa407c0748eb7202a0af44fc8dd50fea122c410903930a225ac812903b12ce14ac00f44fd849a480422c804f003e40dc7a2850b0a5640ec224854b206113367368e511cca1134a664419883238ec86b84b521a1106620c8e35096638da20cc4b70999101e82490ce87db25ec6fa42a185420f3c3ce4397a77246020c3c32b030e4bf2150c3cf1452469406382a1035210641f642c784aa0bc41634345872e0d1420387c909fa101c1f489710bfe) (ReplayFast.packedGroup 6 0x13402789549193268c51885d912d2281c2758951009a014c02785d907da11cc29e8a2d12ea1e543cc9543119125a64d18a310bb211cc026804f11a228644aad1f709da24ec90197d10b6d254650c8a0700e6014c0268077145a166c2bc8e66924f26cc48fc04d009e596a470c051009a188471084b520c92366029804d226239bc25a913e8643014c02691270972398a0f4c04d00a601cc038804f00ea01dc3e387c30bf608442cd912d26920c4c0f489d7134623644ba83ed0a7a550c0a8804d009e501c0e2974903a20f5c0c18821242e2654406893b296604ec4398321021613c47d6938914b523662ec9749136523462c78d5c9147014c02886c52ba9151e39e91750a8d187630e8e6a90ff06a4bd481ac90bb0c2c5cd8010908f03f4064481d88ae5b4240bc1ed108d16062c08788902b57d41a247ef9d121eae18580108f2f516c97f8f468d1b2aa456e838516e119d639c965e8c7b06142f185bd0b761a04390946e897f1ad423784c5097d007e9e683c50bca59f40c297e92e9214140d481a70e42141c2de80bb0182007c8df81312c5e274c23681c7038a41340b485fb07ae032ca6295590986270c31e8b23152e3dc445185db0cb517060c189c0899b1664ba144178ada3b4c27b97ed262d0e4e3b0986722c5051ea3b8b18817b1d8492a821b22a21b34a32826d086e2aec8368147272902b605e80ac865f11c4743427d822251d2110c717082d045e13e8e43044238fc0278df700e601d41978d77072606746f28e0f029e045c2e08820872737ec1978d77044238fc0278df700e601d4707932d06860e4a197c27d1c86088471f80531cba0144711804f1bee01cc038802100ea01dc00481a1033e3a3c6f28dfb1c2e383c7368035029e08a4197944b0902262c72896251cca38b4a1e432f85320e4c00883432bc109f613e8e0e8593559c093427d878a09f470b82c91aee1eac0d6803300ea00840fe8275009e37dc0a880531cba01447118009003e142c1978e510c1e14ac7398e69045e152c55c432f80a6397400f832f0a1600cc00483fd12a6221c3ee84cd28550b2613e8e1700ea00840fe80531cba0144711804f1bee031c14a8011045603bc1648de5003e1e5c19795651ca10b260278df700a639741648e51088a1a341aa42c980a639740278df7004601dc30784231ce6142cb2e427d809e37dc0a880531cba0144711807300ea00dc11482c91ca209f43cb8de5231219d413a88072c4a2664732479780a639740278df7003e066c285832f0a5637ec734854b117509f61648e5100a2388c1148037009e37dc0a880531cba00246bb87ab04fa46246f2801f0a160cbc29598751cd10b260288e230452013c6fb815100a639740048445059235dc3d5827d230213362468e6c859301447118229009e37dc1648de31cc90b2602784cd1bca066c6fd801f0a16014c72e844500a2388c11480371bee05441108e3f00e601c403a807700120b24a2582751d920d0c1a78815102620fc419924113f656e407782b31ce6004437891d48593013c0298e5d1bee05446298481136203bc1648010899b0144711804f1bee014c72e807300e201d403b918904ea512c240898b1cd90b260388075018e126c251830905925e7a197c445089239442958e68844325c41108051009e3d4c0108075065e385c0fe84cd053e390c3cb83311bca1fbc00f44cd80ea00841978e1703fa0884028804f1ea6388c1168df702a6014c72e80091aee00cc2668de51af20cc44098e430526004407592f12c0a1114739860f1ca11336707807500420cbc70b81fd003e0f4c1108051009e3d4c3d584cd1c861fbe7e38987274e26ba266c0511c46013c6fb819d24b237ea197c221009e37dc199832f1bca390c0d0819d1c1e1eacaa18dfa8443013c6fb80531cba153c738854b1cd217cc3f78e51009e37dc0298e5d0a9639a429e80511c4608b40048e650442142c2668e0f110e25223f7c04f1bee014c72e854f1ce2152c73485f3009e37dc0298e5d0a9639a429e80511c4608b40048e65088e0884285852b1bca383c0818e2d2bbd1d96116834b13dd1a3628d8e6c8ceb0cd4092463b80924bca31bc92701a9187e40b8d8a8bbf2edcc3c45c1901a61641c9455b8206579a29dc82128a514460af9452887b27e43fa88212bd50f7e1a5834e877305740e7434f82a24f02173c45f1d4a18bc21e42d582be115c921417d82be5fc20bcc5a302f1028e1ef8b7e80230044051909d02be3f4a051c01101463d647e9815d02ae41e476d811102fa00447e9815d20f2028c7ac81571db604444f8814d1a12052cb50836727ea1494aa882972b8a271431d82e7037a426caa08b5282fb163ca3a401181463d641a7909d02ce3f4c0088f8f0366428c0d78e2f01c6514c41088230fea200c0d88185210e05f4afd952305aa0d361bf8b7f0baa2dd216ac0d52a6e03441628db50016411c0cd819f06ca3b6c84094d720f105f60518f5900223e3c0d890871fa6060c1a7909d0366428c0d78e2f28a6208446b87f501c614f42ad8149212612e406a98070bbd00467e9834f213a0ee42f990a3002228e471790a10b4605c40518f590b8214f42c7817d029217745d388d915e6206c0bd4011a1420d3c84e83b90be6428c2d1846702e2028c7ac8167009e341c6828011037603e4843853b0b82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe4a028c74d264e1bfc1eb85d30399010e02980230f3e01cc0388051009a01d43e489cf138e26fc397868f0e861acc1cd897100860c4c14b8011264e36fc1eb82e28087008c35989950042007426192fd22ce0c8c1eb898700b60e1449f963f009a045c028804f1f3e3db482980990085014e0d189952b120f4c0d180531ea20f5c01180cd938e25c44a5969f137d014e0118987132a06244e340439d06567a010c04302e2008c00e8021139e014c06689a711a226bc17589b30b8e267c26e82c1137d0bae029891e819b014c01089cf008617144934053804600844e385d3139e007402989bf09ba268c4cf86bf24121a544d9912b031e007a029c021139e271c39780230e8600742fb85d30d661a3cbbb912b12760e9c7e3863f031e18744d94021803a00842fb9308804305c4011801d00a6013c01080cd0ada1f1c4d789bf123e26cc160ce8708e6268a066c01d004217f203bcf4b1e7a171479940438086174c0b88023003a130c0298185030617a44d189b3132a26bc35f85b308e616c446683db07ba22844c38961097645440664043830626540c28171280e0f5c4d98043004601340278117201645247c180e30bb205440e888210fea18dc175402180e20844010869c8087008c00e8053009e17e42b689af0e9a4d12011c9d700460074026804f0bee5af4038802300ee1f1400e804f0bee5ab402687b12e06010cb7f4297879a252a03bc023003a013402785f71d31008e4eb85c12e96008c03b428fa0b20d2c85b4077ad5a013402785eb25b60714021c171132a26ec4df8961130e58b4bc84023803a13742f5891f00e6170418f88af052e0fa44e78737136626bc4cf89a31f8e23b2010c07300ee17cc147401d8046007402189bf0042275c98489cf0582267cb3489b30642269c2e2983113450c86210934708f90b06029804d058226cc4d185e50ae50b0690489a282731cdc4b8401d93460074011832100a601342b985eb0272013408b805305820b14bcf818312c21b2477d86f50c7e26544eb83db135e261c8fc88a313750c8602680530bd215ca160d107096a441214ac2550d790076011801d0ba617fa147d12d0b3504e6026811700a6014483184b520cd007600e89d70087268c011804d00a6010a066c42d1375010e2f58572803b00740119308803b268c4e78023277e26ec4e3869b07ae485c49d87d7127a235449f88e70046013408b807100ea1cbc0218139003a0acc06683090c7e004415e96ce82731afc746863f01990076011892507020f5c213874b0d36013408b804f019a18fc8fc93b11e125b3c25a84290aee05846ac8f81003a0d2c14790390c1e446c09c888512a65c042084139901a20dca138138851f539c9f089fa819b01c4029805100ea1bf46768ed91d99010e1eb9217127a235449f8023009a045c039805300ea010c1cd80cd03d3436c25a90d2819b0f5c90b893d11aa24ec3b381e912e20f5c4c8898707ce2652021c0231dc2109c397874b0c06239c35f804d022e013c3b591f927623c24b678381124a058425a85771ab23e041a580cd003a010a066c051009e2594190837b12ad010e13a8023009a045c0288043009e0334160828f1446278c81c8397052a373a1c9c4f730cd0c86029804f0e4615c20f4cf4712e1008e01184c1137e1f1c4e74023898207a419083ed0ba6493c49e88d50bea01cc03a89c70c8215541cd802323f2268a011c77912e200760298051003a008c0279681135e261c4c4837b0e520e4a2aac641249e24f446a893f11ce014402789f312fe5f7c399968114324f1c4c6838106f61d84394986689830fb43c0879f2e8a268c19081e90ba60fb4927893b240624f445a893f11421ae43a58643241211cc32291f909da10b4a35949d0aaa41cc2608455020e055407384d71152229440887f5026a3124a6c464583d20c841f686432412174c927893b22b2269c4d792dd133d190e2f289b28c3b16bc8ac899f254a269a1f6c1e90bd6275a190c9a3137607a44e396ad0ba60fb44eb832100a60144b37863f22a21e5449f88f30c3a1cec9a489bf12c235f44a5461dad5a1f221f6c3212d5a1f244c381a309e22652190c05300a2193ca0241e983d25ab44dd85fb0c3a14f4026805303d2268c039807100ea1f1403b8f0f06422364470912508aa3964073805120c208bc1f6804300323fdc4a3815124851876026805303d2268c039807100ea1f1403b8f0f06422364470912508aa3964073805120c208bc1f68ff702a22474c2a432180e601c403a81e90f8a01dc787804d00a6268c1f680510c3a12e425b905f064208bc3b28dc501c60544a29891d0c8a190c5c4476580a614f42ea85490f32448230ec07300e201d40f487c500ee3c3c026805313460fb430e84b30eca14f42ea85491caa1e6600c891f143d1d96028804d00a607a44d1807300e201d43e280771e1e18742598e1b1cb608bc22a83ed1b8a03c40a8891d03a118760298051009a0c8470e86211ca50fb60298051009a013c48383ed097212cc6f943ed80a601340278f79096e37c20f4c1e9124e23244d1847300a60144026804f12a226bc6ae88d10aee18742e28a0b128a28142ec872f0e861e541f68975127a24ec3cc81512a862354901876d0ed216dc31f84f52b7a2afc4fe842711c21d948304951924e268c4eb85d508e6) (ReplayFast.packedGroup 6 0xd0c3038603013a337c116820b108223c41438d31106e20840b183211a4a32c447e986303b233c406f836d849a01ca190c3430c0e180c04e8cdf041620e444381931a561814094c44f023b104c28a8d2c813b064c6958c070c0a180c1b2836d06e6342c08e850b013a5704692844f08262234442888711ba224441182871a6204a4306872b09ee267469384330a8a34bc0de8cb10a22310a094c1931a560d94685811d0a1618141b68373180e0274ae08d25089e104c44688dd050e34c4443882302c623f46648233196259b41218cd10716349c694804b1291027608e83651a160dcc1b681931a560d0c631809d10d223ac0948d25050e34c4307838f19910a1e30187670476115c32641298326103408e409d98c6142c6858c07100620b40948cc903be1cfc395804f18c634ac69693b7193202740d6411d86ca342c0c98d2b068623f4301811d1a621d9c11d84570c9a23c443783908283181428c8412823b052408e83651a160dcc1b68343180e181c0a0872b0c1a46fc6648c63066607d44168869071d05061b9836d180e1c6c14381411a4e117c4cd4287850e34a4168c0f119610a1e06f813d071505060c98d2b0892012c08e83651a1623f430381411a4a183c66491bf006e318c3ee83331c0505060c98d2b0892012c47e8605007201bc44784130a3246fc631411d86ca342c6038945046608dc08e8cc919e2077c30782d11a4a0504143905c8283064c69588fd0c0a14f40a080cd1a52222c6964287850e0c84204419382ce13ec0c9861319be0d94685894504761564aa78d308c27064c27d8c07045a08a411786131a16332469887610ab20d744a74613845a08bc68595511a61064e1a186070c06064c66f820b106e20846588613188623f4a294613923a14e60d781a68327064c65845298ac2349c02588fd123e112cab14193923a0d9468584fb18c6059c1a1840303263494231861924e62084412889110d60e3c664891f128d064e0c9891d18c6142628d8d2c880703c40778d2919e208fe11f842883270d94685891d06e60db427d8c6302ce0d0c603944d066633240c9872b0c1a184c4e28d311a4a349c0258953110a221c4488949123e57146944193847a077c0b3871b023a1564aa7955308c6100c99c81930a1113ee48e8c630686301c2858cb109f614a429193f51a162514a268333199214e449389478c1e34c229cc8372f6513ee39f8d2509f6247429c4945980e08b411d823319be34c4664836d06e6253a27dccb10a16059c47e8605128a342c27d822700da08dc2098cf1110e10a441198551a5113ee2ac84fb1962142c48e8c63006a23f430289470826221c447880b2a26579c64c8007035e1f740718c42928f11342228d292ab2349a4a2ccb10a16247463183430c0e1814301836106ca348c66f8945041620e441d8803110e1fe4a8995e7082632640058067035e542462149458456389467849278686301c30386030a52148c9fa8d0b0476082c9f98cde924b4fac64c491f8c0a180c29e85611a4e112c219491d923a2494658491d923a342c603822d123e337a492c34311fa301c30386050c0646fc285852b1a4a247c66f820b107220dc44388210826019c0e7491f86da0dccc44491d980e241a47ecc071962055c0af815d02a2318c6958d0b190223f4483c35d06ce622247eccb102a232040ab8c6302220574685815f1a5601ac302860304a209f44be853d0a1614ac69394ff1a49238635986b516b5213612d884c83331a8c89e4075833201d221bc6cd0436454432282ed086e036c1bd47eb8fd6615238ad7cb0e29236628b93fa8df31a842cc85970bf20c1437c48d183063bfa467c2ff04c25d72466d39b164523263ba8473119d22be97e83231645228e3e894ce90e30f3cafe45478422151a428c7370e5e2ac2408c21714111ec62cb80428f5f030c021479b8b8a515a3ccc4ed0bae37b23bcc7172b011d961eb83be8d7b17645ab43798e2e1c741bc469d95b62c4c2788b648cb31ebc5a5403d8d8a138401e464582925a22321c2b3041118de1f392608c37186cc0e461d82ce10a22e0c41b006102f6a71847f0db5007600e80bc8b67007454242a1803a0a822d8c01d1f9d15ce00e8fba8ae3007469d456d803a3e1a2aac01d1e21140e00e865889b30074bd04263803a098a180c01d06010c1600e8304823f007408f44c1803a2142258c01d30ed02fe00e80be856f007415b4429803a2f7a213c01d10e1107e00e896687db0074ad743e9803a458a1edc01d1c990f4e00e9112872f007420f4393803a422a1bdc01d20d90c8600e89d2832700740c94313803a416a187c01d11f90bae00e8af885c7007426c42c1803a3df214bc01d1c95073600e8e46827300747154117803a387a066c01d1c15023600e8da880eb00746d04073803a4802038c01d0a05014e00e8cfa809f0074187404d803a46ba018c01d0061010e00e808c80473cb47538fde80431ad4258401d803a26bc2f48052803b007402985f70046268c2ed86bf0e9a010c010804d009e47dc49d9203134e17940e189b307ae4ae497689cf133e355c3cd84dd019a2652029c04f004201340e24051908e0692021c02300a6010c00e89a309ba267c4e792092ffa26ca021c0530042008c021839d139e26fc34786b3027225c47e393f700a2261c4d787610b1e)) (q (ReplayFast.packedGroup 6 0x474631851902825064a89411d8002349409f8d2b089e0274302860304a214f40c98d272002224c443811c832702741288cb1032603bc0788cf11a52116c2ac4193813a094429e80011a4a04fc695844f032632c209fc167013a12cc1288c63029604040008d25027e23f428482c88967000469286030a7a157c2b08d2f1a4e1114800888311b6010464c84b30bba168c69644b39a4e12cc69483218bf234ca020c0011a4a11143019001110632c447e81af2b16310a000c32119e2000469480f311fa01040d781b1036632c46218d231a5e0afc94095b280830c8467880011a5203cc47e8c99008234bc0de81bf1962310c6919281234510d629e931c8083000402081198ba617ea020c041193213ec21a4041800234a41908cf1013a18140d9811903623aa40d78d2f12fa348c29e8c431a4e0afcaa287ff008113ee01a8cb108c6059c1908cf1000234a407988fd09f6001404c80931886308cb6f82272486111c4ac8d2689f704146588035000234a404e88fd0c0e1814c2a88210f96012c09fc2b11a4d000665880011a5604fc21acc63057714ac8df413f827e349c025832119e203bc0008d2b02ce027447e803503a22084448883709f6142c2f98d2f0576052cafd845f005a32646b7809318450aee0b386050c0614f448f8433086a34c403684b90576310c66f8243002913ee47e81d11046200c410889102ce02743028603236a544c0808c99029606cc0d7853d1a5e310c25c8434827f000469585611355000623084fb027e000216ac6050c0611246c9413f806a00cc6318c2302c603f40214001800234c422b832119e208e427d8cb101de118441d8d2707fe556409f804301f2310c02282d4800332c41908cf1013a301c309800119be07946938619107608c4288483b809603bc04e88fd0c0a180c92087d5104e2244219853d04a249cc6314619806e14420f2c3ff0c5218240f2400184560002309c32119e232c4077809d11fa301c03684491a4e0ffc314860903ca337c06782ba83cb52e431781e52bc61a2a15dc6070c060aea27dc32119e232c407788fd0c0e180c0418087044e13ec698838b19be075c41088370577082415d82bd1a4606ec62144fb844e03bc47e84570002337c1208d0b08130a1c1c7c8952511000607788fd0c0e180c0008c430376348c15d8209019f20f40eb40018092181c30182bd041220dc41d87d50ff20004067432199620c842588d0b013a0e3c1288c6309f634ac30e8ea9044e091464c8409199113ee190809d071e094463188fd1a5a145c27d84810942308c074988289f70c8407f8d330de648421c8c23307224f7cad3438f864212c46858461071e13ec695438f81fe059c30e80cd1d76089c1228d3119be0e3c66444b1849612c227dc32108c21564631853d09f6184c22b8d31027e0332309c8fd0c1b41fc69644fb8aee0c84230855918c614f4461883311ba0a1c69884fb00da183227dcc6309f60194306c3910a21156629e80ff11fa058c26c80cd00863aec6858d31044e091466f8cc9071e34ac294c76708ae3fe4143440d850e2304ad54321881a0c8429e8cb11a5234ac22980f1013a13ec7e485fa89f734ac65888fd18c653cc696432189f6310c022809d04a2318c01a8cb11a521034695845301e20c8468588fd251223f4ad887e11a6208cc288c60f199113ee206987288bf181c302814b02021f2c5d2440d99620c846858d29013a23f4303860502ce118c2068d31049a0ba40398c4301f6011461180330122117c0a582510202318c451850b0b35117e302853d0abe15846978d271f7e1ffcaa2440d82ce03c404e88fd0c0e181411d8455081a33241228043285203ec6218c23008a00cca1b80910a521f2c080814a881b08ec04e80370a523aa41288c9918c61026c478390871f00dc301891f0a52621c44c4361a63a349a190c165013a4be2168c2510a7a064e8df850b2861027647e809d19be0e3c0b283611a460c846928193044e08bc1158d3119e201cc07b80fb1962310c61182c52555064e2048c63006a0c84692838f013a337c02481931a560d0c47e86070c06082c41f840d048e117c67884b11a52114c16887de8963118407f807888bf0e3c20682470686181c301809d19be082c41b88210812318c01a83211a4a01240c98d2b11fa5724694846100f232c407e9835184510361a186070c06027466f820b107220b41908d25071e05940c98d2b1992355413a840d08a6115c6948d31019a093c678962504f2308a05ac82d176e3dbcaa58c23090202d2206c3430c0e180c04e8cdf041620e44168cc91aaa0e3c204884111e220fc6318035064234940b2804911fa1f7c06f84b11a62192c17a96d519e110261908d25071e0d9c1ae8c072b8246fa190c38f06c2348c0b2809d19be064c69583430c0e1814301844f0812318c0888321045e08ac6988cf128ea142c209888d110a20fc448820d058a310c174845f1a4e10cc2a281bd1a5d10260c98d2b089e0e3c1b08d23013a337c1a188fd0c0e180c28c8141111a223c41f880b041a0b1462181af12490e3e04e8cdf032634ac1a186070c06342c116820b1072221c1c78c630812349422781408813342c04e8cdf045a0d0c3038603041620e4416838f18c60e4466481931a5621044788287128d0e46303833303e90e3e0c98d2b1a16) (q (ReplayFast.packedGroup 6 0x5edc90f402f894211842bb8123005e01542e9921f01fa000425087192b12027436386c505b619a4330860317ba2f6c8958bd8813b0a942324055800212840cf81230aee00bca9f87190bfa015436f8e7f0dce3c6202ac4a1245100be9ab84f9093900060008c81005e318c08180551a56047415a880f000232040178c631006015469588d91a5901863028603089610c202ec8212bd900be0178055864203ca017cd2b005e0174611402f80aa0474079802f1a4a00046408f6f0336349c6588c990892187c090405d80aa02bc030805d199200bc6928d0b128e047447e852880c351d408981a880bb00bc69280f308c20174118823319e2342c02fc0ff09b1017608e8001190223f402f8d3108ae14a4685805d104e289c658405d80ba00bc69280f308c20004640804711fa490497880df09b233c202fc05f1a1632c408e805d01e600bc69280011902011c47e8c0701d20b547208d2706860d2c0f28cde80bf015408e805d005e349407984610002320402388fd02d20fb40668cb101be33c416a81d11a4e02d44114055823a03cc0178d250002320447e8c070c06142c02f8c23196203a402a94311c82074469384570686208469881e5106e183c66f8cc91af63dec685405f8a1604740008c8103363264658954300ce22ea02ac44900aa048202ec0f3005e34940008c81006a00dc019805f00c201746318cc9184604a4695813b0a1602745d6413b805e3494079803518c600dc6648033184604a469580fd0942180c4da8461000232047b78a991d86183c693804d2a9234c42a58d0b0ece284a094c0fd08c205ac2958a99008503ce0178d250002320469480f31a56118c65880f1025200d40198c63184605ac295819b193204de09b9542825334a465880f1005e34940008c8111fa18140948d2f027e318c08181d1104222444068363027652ca09fcd2919620504611802f1a4a03cc6958463000232040b5852b1a5a04dca424129827e06dc09441419a5232c4094802f1a4a04fc0cd8c630002320408188fd30aa208440694b30282535209fc129188604fc63180011902040c6588c431a5200bc69288fd30aa2084448880d296614f41b0844705d104fe6588d2911fa066c6118d2d0fd655d2094cd290002320464c8107027e310c04c8128827f32c40008c81193234a4078802f1a4a04fc0498c232a8653bc0a0c53d06c234a465888fd068603c40178d2501e634ac23180011902011ca1e822702825b7c67894c502da0b4c1678d9a827f00046408107008e181c30287cd104632c40008c811a5203c4af641378a7a166a079c0f3196104a6073802f1a4a0004640804711fa181c30287cd0252203c25a8137027710d469341298c0e181497240f39a52114c07880f318c623f409488c5023a1832094c8fd1052074208ec02f1a4a000404e8c8081e734a40788453005e34940008c8101e603c4229802f1a4a000464088fd03a2208444881211a4e552c240931d0a7a550c6c6811d1931048630286030a9610ca079c50b2862027629e854b06c100be0178d2b0c0a0274094402f99620004640802f18c6040c04e86051a5a146cad28067082500be04e8605005e34c4228841106420482017c16b007200bc0798d29019a33c409d8d0b19620004640804711fa268209dc0f31a52181404e802f082205ac20f80fd1a5a123461140f38c0a027401780f30821048669480f3890a34b2017c06d00ce11342228d291a4e32c423588fd005e310c07c80cf027d00be0b580cd19e211ac0008c81005e0fb4a108d0b0242337a017c6070c0603f4611802f19be0af416c8208805f03f46118001190223f4317942f1d2e00bc29e94b91d4a0d0c1598da3027502764468885110e20fc3fa882319620274221806d00ce113c2268451088a34ac6948d311a4e03cc678927318c604fc07c80fd1886308cc2b82b3057a337c0c9d42f005e3a9209fc0011902181c301816b07da5084685981f19bd03ce04e84511a621134694844f1a56223c4058001190223f4066816b0326318a04eccb1110a20340008c8101e634ac1648c6302d6027407780f1080604fc6788d2919be32642d883df1a15027601c888f01e634ac0008c81008e23f40378227013a33c411b91c51a1502760008c81008e23f4447803900de089c0798d2b0592318c0b58cb1110a20344488887085234a404e8c4301ee50a48bc846b1a4e34c4abe9853046a34bc66f8cc9036e0b3ca308c9906860d3a04ec0f31a560b24631816b11121fb4442889100720ba4693809d01f625e461142e98c0a180c25a84308593223c4058001190223f40c9cf271a59050611b82391a16556c69840f39962223c4058001190203cc63181030a32579a09fc0e9023b066c61140f3807222144478cb101e63264658888710460004640819b144e308a079c80d0002320402388fd0c0e18146c581071b0214f42a581350f9634bc6938343011e02640498c43184603d406e81c11a4641dc66f82cf235a33c469880ef047201ba04ec88f111a0004640804711fa180c22e9179044e01bc07380f3188633c41748ebb027209146988cdf1a16621c66440418126041c3e54001813a047464c800118c609440c9853d0082349a000c11d193206bc62180011a4a04fc695844f196223f40a088871046514a08ec0011a4a04fc695844f1962) (ReplayFast.packedGroup 6 0x28408e8c5e8143068462c80fd0e7e2fe40938c33033e315c0508c6d0a460e5c47b94e518ba318415e843c814306845fc8127186603cc050412781fa128404d940301ba4844bfe86c91e31047607e84a10226118414c91bb2942487a089c683052249da079c1a1094203f414f860f18e2510c68d840d18c10286072804509422fe43038c5b006e08c405081f304ea4ff473c80292c6618a462c8c6902be4912050c4a101fa20b462d80370aee507c9108bf908c20b6c39f9633014231a422487dd029a140c90840a1a59e193c2ae405580ca068462c8055013f01ac636402f805e0684035c5f918e500be017850b00d6068462c406b80aa01960d08c6680ab057c3038d6f1ede00a49fe827505320a7c0d08c5f18b631a407780370462012c2249278805f068463640078002001c285802f08c212847608d6f1ede00a49fe827505320a7c148805500ca145c6058d61179e487a032c0350c0e356c67f8cd51a9e32ec0ad844901de08c4025927880ab00bc25080fd033e142c6b7802927fa3b040328105006a027c65d8c0d02ae0154152806b1899027e017850b1ade00a49fe863309423b0c0cf8ec1022501ae3d986c901b901966518517194217e4653402f805e067c64e402f9a8a145c6a1811d006a04146598055005e311202ac6070c0a011404c87cb0a7500be3038cb300aa09d414c829f19ea33340178231282d0156659809b181203f4a7c93c900ca20a4017805519e9019665993c91a8a500c24094f9013603f4440806519ea00bc41088190be6351c2d185cf02f61e040fb40659812015616b80dc805f03bc9394007800200bc29e800700ca01546a1811d00d6067c64e8105024e202c440809f188a500c24085cb0be6351a04fc105006a181c302815880cb14f401a86070c0a180c0ad806b033e327408281271002200c41b8823013e028467180491146023c04c8c452b3232cc159896b00ca0822050c0a11a82116c0ad8105024e201c46f8c090a7a00d407e86070c0a46b46a48457050e34441208079232a321431880471966228c079808f013233d4ab694df188903ce11c80ef06a90286082815b006a181c302804b0a9615144518c851a8e02640de8c44813f056c0cf8c9d020a049c40388df100220dc40683430142338c04f8d1107220a1c6668d4903be3d7a050c6070c06082c106822b045e0acc67a95931a91027e1a1836529aa3212035c6070c0609d414c829f19ea3334118839103e634444158831106e201c9fd8127190a04040b296a10296015e9fc8ce2800f0004017853d0942067c02b815b01e6001c7608d6f1d8600a42df93fd0c660a32003c577094211840918719000e026ca01921f2b325ff424e95f6800f056c07e819f08c2181c00393fd04ea0a6414f806b0722027c0058127100e20c40f98231192a026461f409f825200d43038605056a228c0808103020a323c61b8c75192a55e48068c9a800f15dc0918719004e023c050809f0e7e056c07e819f08c200d43038605027e04ec0a08e8f263a0ad400388a300960114623400782b600d40038105191e30dc65280e324e90ad601a86070c0a04a464b8105114504fe25080fd03da0ad490841298092011c0228c3518823fd461e4057800212840cf846100ae4ff4a018029004e023c21182c900d60e44094813f0942500c0cf85f91982329c44b8c50856b50ccabb405780020154250819f0c66015c7608ec3022716fc146405780020a7c14c827501fa067c02b8e7d0226334c29185f30b761272089c391022620c440382b52a263284aab8c96856b32e4aab8cae80af000407e84a105220a7c73e80572866484202bcc0b17fe555c1c88c04805f000401780571966067cc428c9c82b3011404c88a2823b055c659405788c212840cf811d0052009c047809b0846015c1648141072204a40ac813f806a181c3028c4b027e32e20acc09b094211840148423011e05041c881290e7e048c01a80fd0c0e181429182d3056a228c1cb94e502b10b4e25080fd0d364842094c73f094203f408281292aee4842164c4a10e7e067c01a86070c0a346c0ac82b51146040c0828c7517f6323c6508c3702ce038c29185f30b1e117c1b581c8856b012c0228c4b27fe311a0acc15702b232ba0a0c0350c0e18146488c3b1952041409fc04502ae228a09dc60f00d7324461d88971951015e250811d00521184211809b011e03f40cf80350c0e181413a8299053e39f402b8c9118760414022806b1145015e0898831100e20ac01a86070c0a0e440948105024e015c3e541299942325c2cc841e823b03f4250819f08c200d49fe827505320a7c035811d191e324464a8ca10722044c0778c97105a05b467c841f1926329476298530896327a035c2750c0e1814301814d00d201ac0ab8159195232bc0f9841f10563b144488433196904760828275024e201c40188311046044c66298631951044e303839103e6355411a823119b633bc6818ce719f901563038d45033e32ec651815700a900be000815b005e3514079c607033e328c65d8055820a544c403883100aa4ff413a8299053e33fc66a80b5846207ca02ac0350c0e1814047809b11460114626402f800200bc659819f193a0414a768067236900be000860308c212840cf802f1d8235bc7b78ec3167a00a42df93fd16be18cc2e38bcd178a)))) (q (q (ReplayFast.packedGroup 6 0x82c1048347057a34fc0dd8c4e81c3057402483810066056c0ac809319fa312c15e9848814332fc65c816102b10156303860319fa334c6258279109d008e017802300aa17e46b44055805e008c0b58429048a119c07f8ebb00aa028401980e1023a32d46578cb3195632a40ce8959191e31dc0498240823b0284011816b08520914113846701fe3aec02a860301d204746888d41199a338c1488c851af620dc4108a26852305743038603022225f41a180cf819e082a120c0490c0e18143018d7b020e5a3208ec19d0bf2047465385f9048226ac6a9424182ba14ac29e9869041a25646a9420d990e15acaa5411d9a26325c4d589590a7a61a463f40e1805e0284011816b085201540708d11195e14ac074819d0be6325c68e8963237e31fa070c0e101e717e466040e18896012c01982270c0a180c074815d00de226c219853d0bf2352c29585b88143008c035c5f91861008e02a806b01e6008c6108c2b184e30a40b0811c80470384011816301fe08343799503033a0a4412087671a2232bc64b8461011e3aec0508cdc852308ec11a8cc68483115c301864d112a2094120840d0a1646fa120ccaf01d225aa106c5fd1a961e9c6a9413f8ece3482070c02302c603fc6a18d1708c208ec75d8ce91972023c0ce8ca11ac2028607486f30141008e01980231a9a344c6438cb508ae3a9c02380e900f1008e019813f196631dc65c8caf00460ffc023828702b223a407080411872323caac862b1e560b3cbe541f781d202440e88823176e02cc24097c683c330141ff9559312e14f424f84992a860b5c7958c9682f734440bd8c8483bf3464645817b808e056209fc0e9011e074409f8821104a010444a8c89050e31fa0adcc971942056622b8078827f023c0e88825112a067464b8287194103ce0358055185e35246af8d1f1aa2058409f80f302c6323465f814183a22084020819d1949010602380330c0e181402040f39abe32fc079816108c203fc30386031d76010c6758245033a32940e89569296e20842408275106e0824159954b0e7e55dc18540a18c0e180c0e894b7104209d441b8643061501ae02a80ff00d630bc6a48d5f1a3e00cc230816101e6028409fc0e9197d03ce119822d19ae48ac67540a18892012c30386030fbe0b5404f883f0a7a32340b182511d760d0c1058cea80d7015407f86070c0a180c225806508c201ac0508c21185608ec14388e9112220dc21981210a7a30540b182511d760d0c1058c1c8143023c225804b01fe00cc07480a100f203cc117823519ba48ac66340f38096112c03c860705aa027c29e8c7f02c6094475d834329e23372050c0e90896012c07f8d171ac21bcca81955519a5023e0ae815f1a2d01ae0358c190066023c65c8161195d023e65c844b009632bc03cc23b295a0a1a035cc1901c232e422586050c0632bc61c828711d2224421981210a8a31dc0de8cbc80cb112c0258c271a22350c019823b02c20a1c478806f01d232ca02ac0ff0c0e067426c85b104964c44230845b1a860d0c6138d49193a35040198cb301d2057ca7794f1190a0d94671402f98ce304c230803300aa01e4aa5842318d200b40478c61005e31c40328c5f0b6212c46368c5918aa35cc074809f045e08d40794065806603ac62c82390096181c0358c6d02be027c16a8c550a7a0594b50814b18ba0d0ca78402f98ce023c630954b18d21184303860f18b63164074949518be00bc11881f3106622643f880650141023eaa58c69011e317c0358c6d027e5254638413f82c21124025803304760a1c478806f01d23162047d54b18d2012c01984610c0a180c0758237011e31b462c815d0276316c3078c71089601bc44d88f10866192c29e86d11e2504ee0ae8237024f03ac303827903e620b4a97408f846e03acaa58c69009600cc303844902c21f74037882d11e20a1c638860f005e07cc62d407980aa304c0478c5f00f2316204fc0470a960b5203cc48100f22edc411812718e204ec630824f013d04ee07583b8824f120403c8bb7104603ac09383b918c1049e240823900c2316c123809f944e31540b282e280f303ac760803308c22fe49bc85b51b0655cc059827518ae316c6198005001603e43078c71013e318412381e120ba01e462e8c551e5625bc1708c64813f0574a0481d9104220342258c6907fe55640d7853d29663152047c0551d82027c6098c5901d2127c240815f296a023a08ec4350a51023e5fc9573016630cc04782d72b310156210805481e7316c9158c5c8143093c20f807902da3154636809d88920482030c60704f207cc41787ed1b050156609846100aa317cbe386f318e50156019846101d60154638809d00c203cc0508c6881e708e4272844b0096180c368864b11e201bc0a681cd048e31840ae8c5880c3015404e8c71047203ac01980f9186602440508c6900c21fb43fc80b104ea4174a828c5c81434c742c782da80c3220c07c8c3318b20184a0a84b902be31bc2f98c6c813b31c411c80eb0c0e316c13c81f3105e1fb404e806581f2019204ec60718b607cc41787ed106a23c46388603013a31a4225864b0da2484204ec73f2aee625c032d85d186501560178c590c0e183c62d823109fa07ca017c2790c1e316a003c001000e00bc02a806501fa12840d08bf908c2028433c867d013a487a050c1a117f2) (q (ReplayFast.packedGroup 6 0xe04655860f195208cc02b808102d632e400a8cad0de202ac035882b00c901ae5fe8133112201046478067013a32d2033c3ff0c52079430495972682361200ac60f1952181c00a40578c1e32a430380cd195a005613c81f31056010406740039832018460e82430266000c615816b002a06742f981c48007018460e860f183608cc01b8bf502a601ac60f80ff0de202ac61283490006019c0718c1113fe0a6c02b9893105630a4448812080d72fd40a980ef013e000c614834303c9000e302860300d630a4224809f0a96000caae406b87fe18bcac6406182a6018441b882100d60284c318c188143018441f80a10166033a070cea31921033e0ce8c8e816700cc02386070c0a024c08387d28143018441b8821011f054cc31406b80d6018441b8821183e6144656407981d253bc0ce8c9480d7018441c882d045a181c066816b00d6109c13a829303e6334a035c061107220b4116815300cb109c02bc6f101fe181c13a8289052607cc60d8ca917fe00cc074809f199e0ffc2ae862920a900b63038c27006600b4688805719ea03340b18c85196603a40328ce3045a018441c882d084e09d414981f3199901960668163190a05ac6a1814d0de234449158ccd0466027c47f8d4080c308b40304057996600b46888057190a067464e80f330a101863038603303d015e0b18061005a3444c288821104620dc5db802d1a2208dc07584690c0e180c99d94c9199a09d4124905d0086338c07c8209057a3112016c469033a05a41f6824f193a033406f80f9196633d4622802d190a570c02b87f52346242c69c4057981220843f4896b267653246a18ccd04ea4c8cc44402d82a2008e0209296800b0004003802f004600146138cf501d600b46a18cb300ae067464e806500ba3212032cc09022246fc4f8852527ea01662c7825080af352467a8cb31a220164642805700c3067464e40578222057411c80eb0066181c30198511042208c4128837176e505499d94c91a82333413a897d20ba015a02cccf5196634440ae80eb033a033c64e402d9966352422b8c2702be00b4688819d02d23274a5f839b297a33e41238ce3199a012413c866c805b057c22b8577184e03ac0198381050e01e4032817b11d601240228d4102c62edc6718c4508b603e402181af047a327499d8ccc800b00040038023005e00146178c1f005a01646108c1901de038202ccc1f033a305c5fa8c1901de016460a91bf0a5e149c0304059aa8614f42a5931d185100b6003806b185500160008007004600bc050802d000a016468b85f91a4101668df852f0a4e14ac6058060800b058c002819d237e14bc2938059181e340c65f8ca527ea057cc318823176e4cec8ff8cd680b346fc293852f08ae01646018cad27ea03a41684059a37e149c297805902be2ff4030d3f50729016611c80eb08ae46fc293852f0a1600cc0308bfd27ea094429e80590096012465a8cab06b61592030c23901d6115c8df850b006650ecc318825117e505431d858519ca14f44d540058aee11840b18cef1a3e32bc22b8239011e001402180f9188252ec4138060800b32bc07582390aee023c22b803308c2180c041838f0c961b440308823104a2edc0be9415000a04a468980b30902625a030ccaf0aee023cc31402d805a00cc0ce814101d601846468c7718ea115c11c815f296e490c13a8279009231e482e8c7a80c303ac019804702aa0184647881d194901860aa804701d600cc30386050126010408388210f9a25ac0308cbe828332b464a8c7d01d225ac079c0411041018622b82390fb900b6079819d005a33bc63f8caf192e0544020882101d60742016c5f90a5605acb17802d2caa12041718227048e00440308cd881e733f46448cb901d605440ce8ca1019f01045d240a18002001c011802f019e05040798577006632b40758c77008e02820a0c00101e605040ef800100660e040b080e902b2091424080e902c200cc000819d052214f498e81d12ad220946528e9f2b610a460b08529191a61a465242459d82552c76185f726120ad414882bb04890a4659e8291057706742df42b58ece35a2148cb9f0b8a2e8a122c5770c060914aa482910b8610346b4429196be1724b288bea848b09145af85c917d109162e185c71799077e07480e101d205840198d03191a359c1208549144e35448aa8d8c828303a407981610a1610340a08c8c82b71d64911415983be358a093c15d024d03ce079819d02b614ac0ac415b81d23224650805d808201720acc19d01d217e41dc8ca7104205640208c8c82b305740748033104220940208eab041903ce1c08033033a323c8d88cbf195a32e463b8093008203ac295804702a61fa43ea80b308961204aa58cb4819f056c06780f31971033e0678163006611840b0819d191e32fc656828701d623ac0ac8bb7008a532461c827901f232a411e80428483012c224940882b7033c0ce82bb02b6057407481d9104620945db8895048a0a1c652933b296e090466b424599424ceca5b8cd3048309d482e415b82ba03a40198cfd1a0605640258529086a33da067c0cf19b633ac0758cab01c2047615d8ce881c3057420440cf870240fc0198049237e067429580cf195a03ac05040cf809200cc303860301d2057408e815901c206ec69e8347019d04760ae86070c06340c0ec8821106e) (ReplayFast.packedGroup 6 0xcc0d98fa1006e3bd47f68157006a059c025802f24fe074495e8821104a1fd4a6185f3220643e42358249088e541c02193a51c8603dc8404041806606cc7d080371dea04147f68157006a059c2f4802f03a246d441088270a161fd42f9955121f2440ca8389991f5e08e4721822720b24204a1482cf06ca56ea01bc1b31f42059c69b81bf037a43bc721951d01323fb485b815d1472612480684b5058a420487c823f20b100ce2f48fed005e43ec0af803302c606fc12881b3037a43bc1a18fa103a2390c41088250ff61fd443582bf058a541c840905921f20d9406690b72b7e440a019d0fb1fda057c0178ef503663e840e8882310064edc87f40079dea00d47f690fb02be00ccb8b9243216e08cc00340339fda00d40af9243216e3fb40af81d904fe54ca003c007205500be07181bd1c8500b622e8167006a00e477a90f10a56166a011c453000a159c87c4015813603d406e802328061a84c4b90f5002a004404d91a1205608c407a92110f6600bc8784023a80609841598015002203d4154802321e200b48818a030472625c3d990f5005f43ec7f680ef02be5452016c0150022500c13a846904925b7c7f6814d01de3f940e890b7104605b40b4816510063bd4b8b855b1ee5008e908860f14050056a0182750136411481594c5292a0acc17f82cf2206625c82c90f503ba56e49f09444800f42dc11d860f22050016224844f21ea0ffc8784003800e00040178005005a000c0118163019a00546778c03049e570c8df95c106ba25da00ac023006630846578163006e310407c80730492331c00a8054806f00dc075809101621fb441780570c0e02d201bc27900ad00ce234819d07da093c8df80df01f214ac019890b006e326c60b8c37194202440af900c806f01040348231045600dc0e788210fea468c3078c3a806f093c485803719c101068df85270a5e058ca1d89770c0e0d0c9fa8bf717ea081c600403782c60d944bb4033a37e149c2978bfd27ea3dea011c607004600cc01b819d191e3064020882b0c1e32a41188ea2806f32bc0b480cd195900ce01184690066011401b804900af183c663404982d203343078cc4808b307c02f8c20806f00dc02384690c0e1814022819d02d20fb40668c950126041c3e88813069e0d0cbe4404581d200dc0a8846919de1bc4066816b1a2e07dc62081e11a26027c2a5822930d2337464b82cf1e5500ce30380ef006600dc118804504f200540f9882f0fda012402ac19d192d0126234819d07da03e40334045808e11a43038605184206740b483ed182e03e40838c1101321f343fb880f2b3e0d3c60e83432a7500ce019860f183500ce077819d00ba183c648402398fe30540ce816918ea033463b8c7d00460056303823104f24fc499d4003805a000c00a8c7702c603346568607046e3064067860f195209e40f993ef30c100560ae8015182a058c0668c1f046e03bc02a8033183a183c75b8c1b01f200dc608804500921fd402b88250fc246fc0ce852b182e30ac8d189f9089230941598c2906de10ea02bc163019a307c0ae986280ab20dc024c82130c500ce11b86070c06082c1048347057a30940dd8c10802b057423486070c0600cc074801500aa01840b180cd00ae336c116804919ee0ffc0ce8c9503a255a44108823104a120441b882d117e183c211820b198a142c1a181f504a20e1429e858280af0574c318821104620dc5db882d00ca0674649933b00ad019611b86070c06082c1048347057a01ac0f9806480d709e4032c60f199606ec61d40498092181c301844905aa1f7c29e883f27f20942030c01518f608b40308c7d045a15dc019815d0c0e180cc3182411042321c41b83ff041608241a382bd190630d4aac81b50382105c1068c7480c3181c213827500c20a4c0f98c7880c3181c301882b106e0824159855480ab0054074815d0c0e183c02a806118f2019463e81d9104620b40f98275084d01963078c7900aa181c13c81f3105e1fb4a65819d18e90186074803302ba181c0b180cd1d6e03e4030819d00ca09e40f9882f0fda532c033d85d186d019661f8045248611240368cf680c3058c75b80f9019a183c6628c3b01222ffc074803302ba61448068825199628941b781e5199d0156119806b18f2058c0664015802a089c119860f00d631e430e8cd2802b015400a860f00ca14ac030406581d2181c6448cd302c6033475b8cfd01f209e462581f301224fb202ac0610a5632240b180cd033a3284049860f19fa015466981bb04f23fa469e4061833a01848df8c7480c301848df8c8880c305740b580cd237e31f4a5b82790047183c63c4015823a31ea001c02d00c2000c00a80e90046067464980f30771015e3078cc2804700b4001801500ae054c307806500d6008c07481d1104620b40ce860701c23252032c0ff0de202aa02bc60f000600540748057019a3adc03580f900ca019c6658c3b02fe0be2033c60704f207cc4168823011d0196679834900f1015e30780150006015c032806b00ce01b61ff942e80d708cc11b8cc480cf03a40198153013e33dc0938cce80cb05ac67e813b19a5015e0b5860f0006005402b8d3d06924cb40ce8ca080af03a402b882d1046054c0eb405782a6015c448804100ca04cc1c0806d046604845ff8c9100ce333a02bc153252d0056030800302a6))) (q (ReplayFast.packedGroup 6 0xc2047ca33147a29545228c4914990206344827104de1302019c0330c8a4544134826d064e40ca03cc39521d101ce3a187330d2619043cc96412d225f8c3b482f505e62eea038cd8906663692036d02920460cd4858406b9daa3b1c15e8de080d317149a740678b92171c5af4065857a27e49438a2a80c30c14bd8405f8e9a13b483e89290f16197c332930e80bb0f549e6800480af2c8c3598b0f2f322b5a02acb1b1c0a2e32026c77726fd012e5da8b6e809304cc203404786863922020c0c704c500e633f8112806f1ccc4fa403387e210da017c0711fdd00b60ae82fa8047430c88487672219005638b9040801f179c0ad400b8bb23a6a004cadf15b2176457440078e3e1c942b74005801e3fb400480071ee60014aa38ef48013002487d8005005900260038f73000a3bd4081814f1a6a00047f68009001646d40e8850b1042208c406880312265354092853d09d21ce418b8383291a42dc42a9551067208d4881400b9fda00240038f73000a3bd4081814f0016005487c85f3220243fc0e895a5104243c440689130a7a153c4d590f4802b3fb400480071ee6001477a8103029e111c22a90f5220646d40e8850b1042203448994d50a7a008a005cfed0012001c7b980051dea053c01a88e2800b0014285800b000e3dcc7f68151001243fc00a8dc9005e14ac2f990f12a6a43e2017d0ff1fda00242e980071ee6054487d8601098600bc0db8fa12a8655a429e854b091a43d498e90f0805f001c7b98fed02a234d40008e43289202440e8882110461fd45db80d12ae602c423786c3091e095433b925d097611242a59430802b3fb400480050a16001c7b9815121fe005487c86010a56163c8788485005e0fec1fe9042805f113420788872a5d00567f68009000e3dcc0179543002900be00585f321f603f40038f730a7a152c87a931d08b643c401c844f002a3fb400480050a16001c7b98151008e25ac92194ef104a089c45f804d0b1a0e1c85b4005800e3dcc7f68151008e00bc87d80051f420024aa194ef03a214f42a58823104a209c87a8bb7110e22fc87f8601263a116c878844f0a2a3f144f294db070e372411390b701fa0132002cfed001200bc87d800b000e3dcc0a88d35000243fc30081b71c8607444108823104a22443fa880d176e22fc0cd8dc92ae6512404895370902123424784830d8602c4878825508c2552c21187e521ea0fec002854b0b1653eca188e4108661cc408581090ea500be01990f108c63fb4004816b000e3dcc01781371f4100ce7f68009000e3dcc019853d2a863e84017c19b005d00ce00585f321f243fc242844d1fda00240038f7302a207444118887006e43d41fe8410805f002c2f990f921fe3fb40048dc90352001c7b9815103a2208c5db9575036e390a00ac19b1f41002e7f68009000e3dcc880815103a22084411880d176e005429e854f21ea00bca7781351f42002c0cd90ff0bfe3724a8b89ab21e100be2fe80150a7a44040038f730a9e43d40198fed02a200240e8882302d6011c0179243044e45e401b850b0a5643c487f85ff2a4a03f46e4403782d615a2019c03921e226ac2ff402f8686001c7b9802f0a5643c42289103235a556c147402f8046440c228845521e226ac87c40238686001c7b99551235a0a3a00ac0071ee63fb40a8800903a2208c5db8821101a17f40b5954329663e84080800b033643fc6e4951721e214ac0984007800e0052007c0091fd9001e017800f1fda001c1288ea91dea62147d0400782ce003c7f680330b360024003837306ce416485b822d02ba074c0208ef50a5643c4a8a892b21e9001e7f6800f0012008c0039101006e07440208ef50da64f54022c37f16b50106411880310421fd401780231fda46d4a89800b1f4203440d78e42806f3fb469b815d02ae42dc77a835d311100ce7f68d370886118c22e846708d643c487a90f9220600e402580f10066490c0ae8157216e241c77a402f800e00bc2ff4033847608bc019402f805e43ec0b3850b001e5712019d0b706ca4162004c0f1001243e2017c0070aee17f2016c02d1de9003e00780070bfd003e00385fd1fda00242c790ff02ce158487a853d001e3fb40ae8157216e09f477a400f80463fb4003910103a2208441387f511ae17742d18fa1036206bc8778e43001e035422582bf220603348404023800e4404011802f002a158487a84b90a72390a017cfed00463bd40ab8007220200bc0d881af21de390c07184b7097243e487a931d08b610fca2990f110421fd42fe8ea921fe569400581ad2a1203f482c82132a9900be01181a6805b145c87f4023a37e005400391010b1e1b4cbfe834c802b001c2fe40099a6e03bc07480e3210237247218015298a126c25182d6800f3fb469b803321ea001c0d981bf1f4243bc00481bd1c86008c0ab951d1de9008e3fd82c520b20d9415840099fda17a400381b31f4206fc877802f21f6057c0e888210fea06f472180990ff6468ca8482b321024164125836529125a82003c1bd006643d401690fb00463fb485b815d0bd200bc0048e43000e06fc12881b321de0d0c7d081d10ff6209415982c510d64164adf82e7220500b67f690b702ba00cc87a85e9005e06cc0168fa103a2208441287f5037a002472180991d2e06fc87795090be6416487c862f1c26440a019c041216e) (q (ReplayFast.packedGroup 6 0xf1407a8e090c662b343168b232d3e4bac39986930d663e1449f88f301f21a7405c96c9230a17a4c0840b98e761a8c31f86410c2e4b7c05c905d0e2903e600787c70b120f1407a8e09159a18cc3168b230632095c49d8873075205c47b8893f11e60e54399898513021acc3b98f850f02142c10897e91c8a0024055866b02e605d448786050c0e1f3c41288d303a6174465c8caf081a283a07acb23163a2b945c486b32f3203ce3198a5081c71d447e840e1801e1f2206ac25504b628fa065c63314a2095412b8a772c462c72031c04f072e04bc096804d8e7e00c4027841b0a62528c3d8404b80960042023c1a7035246fcb89401786321ccc487400f80c6033c3e287c3009a035400783f3002e389a020c1812191005e2f5868f0e5e2c4c56d83451e7a44dc289892f204223541fb9691285a2d82007c7c300c6005c57380cf163e0c743bb80d50e9214742f58b592ffa2df47a58345072a1ccc0078b731e6e13b42ea96d31a3a0f5cab883371379003e1a28733163e2b9c29e96ed09ee003c53c9527026605149829013170a602c43389232d021cfc31f8e28802f01043e280d5002e033c58d85eb0ee20d1402385ef16f20384330869501962d1427692a50c7e26f2070c3c9063a1cbca2d85130f2e24bc53a857710b25bbc19d8123283d010600b80d50e5e018c067868f01be0d141c2831700820f2489b8513125e216446a833b2d22048ca0f980914e61d94b694041868a0e141ca80df0d1e17ac3978771131e264c58886b50bde17ec58b84c300822c5427685d51a3a437c7f1948d137a15ec2be89010c9202f2020c5ef162e2c4435a8345070a1a3c39787592dda003c5338133028a4c1458c96d30d960f5c80983bf10ca241449782c70db66074b918a3f05de0f1402091c081bf163c00c40178f8a018c5718ad90d6a1a3c0678acd0bd603541a29137002e24c42fd88f309861b5c3208ae12da60f5c1fb881514c5032e34a868f01962dba06ac5eb019e1f0c0318ae50f8a03545a38b89171e1a3c58e80df14ee0f6440a40df96ae5bb4b778b710e4259f442896db16f503565ab87c3171e1dc40678b1d00c62b9418e804d16ca470c5bd80d507ae0f64a1696ed17062dc42ea84ed10a2189a06ac7c500c62b943e18b8f019e2c740268b6517121a3c06a8171002e20542fd82cb14ee137c096812f07ee5bb4be2814b2099035658e831d171e2e243478851263e0d12026c063019e3ef403180cf0f861f14026850b07e6389c3478a171e36178c00f861b1252460c06f974901a9037e5728b1d2562494c06bc3f7204103562858e2700323c741f9868f142e3c6c2bc91430b920352026c0cf00c61f0c28583f30f8a389c34787350ba63ef406b8f1b0b8a13ac2ea84732f4a3c74498892f12521d64b76889d11ce23cc45888c723064084b298171009a574c36583d71212038407180df1599038eae983d70d1e2052070c50b07e61cd45728b1d14a24ac41e296092d0e3c2a026c0e1163a2e0c301804c81c321b405c40d7a4a6033c03187c30a160fcc7de87c51c4e0f5c06b8b1d159a5c1478585c92e0213144978ac91632037e1df832c81af142c06780630f860fcc1fb902107ae1f14713868f2bea0cb206ad7051e15034658e85791625032e96e8b44816b069c0d281a1016a14ca031c5eb2e061abc34083f50f8a5b4c929806302e2032c5c48b790a3a2e045aa872f08e603545b7842d01a21754b6d92f709862d149128b6281ab05c43ad98090bd65c0cb7595f301c62d8cbcd8b448197018c3e180cf01950346239842d0baa4e8ca4e40cb830205c41fa92530eb66024b6985eb01a2035406581cb2dd604cc00c85fb0986035c34780e116f62d5c5b88a77163a096c45c40d781ae2e3a06acb330eb660242f5970307ea5b4c06a8b8f16b22df43a28473204e2d2407181cb2dd604cc06f40e384ee3caca0d40d58bd61d6cc0483f52da60354b75814901ba020ca5f887881ab1d6cc0483f50bd600642fd84c31e5603840e5813301a90346068834481c31a3c2f597030d5e190436b89051206476c3eb884b226e0d1206fcb7314f22d6496088b716f9034658c8b85301a1a3c756406387ea494c2f597030d5e1a0c3ad980924a21f0cb6980cf0392071cb3b80cb04ee04cc0d481a5078a048c1ea91bf00c60bbc15581ed01a2005c2fd84c3068a035439980df16320ecc5c240df8c82379c06bcb7d16b22dcc2ea8ffc81ab2e0c5bd8b5716e229dc3a88eee81a31f145c48b7917022d545b78a7509963bba031c7c507ea5b4c2f59251039209dc0d4875b3012071c0d291bf00c6504c6c391b92c65018e3e180cf0bd60fd40e4827703525c0c0e383d5027a1a0c92882ab00c617acb8186830f86033c1fa81c904ee06a43e2875b301259dc0e38143034a0f5492882ab2da603448df813d29d61a041bb8729064a035401880d701be17e4a6884610c1e07ec02140df8bf612ac00c893507322d1206ac029081656649aa40d18d06087ca6e82aa819f58840c183ef2da617ac0e481c7244e53140d291bf04a2163c50094e9241d012602490cf1ed215147b040cd88d611a42fd40b5893a0a92059ce250bf502c6088879d04a102ae12b85ad07510286550893f249d027e88582bf1cd902761e1819f0775026e53d8a6b0d7e479c3a18a768127039413d409184e2) (ReplayFast.packedGroup 6 0x2e0a05ec7730bb21af49c08b52815709d412b80370d261e4c3c883c500e61acc00180d100160d14055831928ce015c49f893d07ba23cc45a88d5019603d45378a7712be256c3a685d72eae4c2c50e8579002628bc225864910a602f48028cb681eb0f1412b80d100e60d1418c83a9001600dc00187910f2609d4055946700ae032c0ba817309d60f7449e893f0e721f1c1bf8ded01ea44f45b640f58e720c6446a88b504ea1e4c3c887730e9a13bc51781090c0e1d3439c831909d637b4479827504ae1a4c3c987910d66004c89e82f3170626e44da895d2eae4c2c50e8cab089602f2065c93d06321dcc5b5901b0cea44f45bb40ab868a015c050c37f176501ce001850b01a200dc00587c7001e2e4455a8ac516fe1dd427586a30e7616241e2863314aa068c590831904ae01cc5ba87470af210545c3913d06162e6c53d86b7002621dc459892111f20ea4b6e8cfd0b4617d468040738f8e002c0688003001e142c5bf8589006e18cc5c88ac5078a068c5908ab50632295412b84eb0eea015c43b887527022e1c0198b9b11c2004a02bc2570632519c1d483d72d4d004e34983c5108a23cc82b82808007068c06880370016003c009800316422c7458b8a95161e2c4c4c9898f0d661a4439e8633147e57cc58a92b3127e24f442288f311aa1a8c2c483c5014201cc58c913d14ce0bc402b40a18d664acc49e88d5127e23cc473832f0bae11c434887430e22043418d88f51012299c12c80a1227a2c62050c7330e8619047d196992c825a44bf18769085608ac1c6979480071a8c319800f001600dc068801301421cf410887c722b60f140558b91156a2d2c52a8b7f0e660c6434882572be62dd43a384ed019617ec00184c307ae0fc4b848b9b14f6240cb7a40cb88e21a4400789d513a21ddc2e985f70a4223845ad817302ea51cc26286050c0e075465b4003abe62dd42768b910e8e2d2c2388a5504ae0f143bb85fb0986032c07c81c928060694091800322a22d6c2ea80f480071a441858b9b14f61adca398c1f0006123467f40f989da0f140b890890a41032e2fd95f324c65562055c7c722b60f14319873d01a200dc005800f2be6196434880ab16f6032c5b8847128c61e8c30180f914ed02aeaf983450e8607bc0558b6b14e244f45bb864123f22d42055c3450e8607bc3998691063257cc23880ab020603e689e80f88213417410d961c820711c434886b30eee0c2c537895f12b628cc95984ed0bae0cbc12b893d02e605d4a3984ef0c0e1f3c41281d3197a32b42fb9299196d03e623886910d6626e44da8a4d16da095c95985d7065e45b449f817302ea1814303889d114223cc3e78b530ff2131425f985717a902ae39983190d661ddc3018799135a26a452482572fe65614490890100e502865af8b3d16d22d94553869108e21ccc18c8633148e095c1e387a314da1a8c39d80ab00662d345b085d9014102ae5ae913d0f322d82009c00b001e00dc31980d100262c8458e8b17152a2c4c51f86b30e861ccc10886932be62c54959893f127a23cc46a842125be5be4a688533044218fc82e8fcd259a5b22009c00b001e00dc31986a901a203e43bb800b001e18cc1a295f30632004c52a825701a2003c5bf8b7509da2e443a380370c662954349873311c22d6c23994730c06040c5c34013801657cc1a295e5078a1cf401b86330d5203440098b7b01962dc4528874d0bae1a4c0f78a77227a2d5c0508b8280270d1418c800b2be618cc06887330206004c5258a490f322932009c3452bca0f143a187330632002caf9848101a200dc3c0837f2eee24fc49e893b11ce21cc08180131e5e2daa009c25707521acc3bb80ab02e605d46f6890f0cd626e44da86050c0e1744440801282071cf4108800b0c661aa43af8421294612f429980fd825e0b8a07ccb5f16d22d945538a470e865a7c349825707ba29b45a695d90bb2028449e8b6111aa00cc78040d1ae92034400796690cb103462f280d081eb2e445ba8b8711ca2d6a068c4810a0a151c07a974901a103d6b2a842308c217ea068d67d030a1c6c39085bd01a219f43e38a0925be0334b1340d1a5765be205cc1c7039246fc095405782362f0201bc7c7001e2e345c4874300ae2de401b95d916a900de00587c7001e2e3401b8b1b17121d0c3198a4f155e0f1c18c93d314ea015c5bc83f10e66095c49e893b11aa21cc1d481712cee2dbc3cc8b8122fe066202bc7c7001e2e3401b8b1b17121d0c3198a4f155e0f1c18c93d314ea002c4e197492cfa59a4bfe81852c0e52f497d8dd6806f5cc4005c1a300ae003c35187c70b120f1407a8e0901f2002c49e88d510b22c8c0c48b15068a5a047a380370c7e3d240684057801e3dc459187c70b120f1407a80f903123824319862d0d263e14ba485e91c8a1764239805714ce0c2c47a82f11a01015e0078f7116465d2472285d90f8e16241e280f51c1218cc31680f9001624fc47988a1031202e402b8a0f061a18fc3208425028d02e600785e90f8e16241e280f51c1218cc316869301f2002c49e88d5127e23cc59181890d663e1496e8b130e6202e4b64400b96460624bbb805b1ee247dc0059749162903e654680fd01f224f207ec00f0f8e16241e280f51c122c8cbbb80fd2ffa002207ecb232eee03f478e91f71ee103f6ba4800881f3235400787c70b12))))) (q (q (q (ReplayFast.packedGroup 6 0x9ac7d987b50d3658a423d9719236e0bb2035c70d00d60cc471c904f057a41d211fc23f039d0c6e1e58a4e85fb1d7c31a415f82be074454e882685f759a4b3142f9818202ec03142f58bb21e52179c3cb1b650bc626e97d706120214061840085d31ebc1ed42e7898a11bc4988929113a2284479915d2b22125425f830d09fe485c92782bf30ae1ffc6cc42e1949a2ab41e681dc85b706142f285bd0d021a24b3e8507052e5ff4b3389c3042a0fc491a82ed28ea373216cc4212e7a1334061856c85af003c0c5c5e72fc900c6353818725c2106c018818b21910b56183927a85a72cc459c85d9164d0b46b80972316bd0b2e4c1847e859304bcb4142c7a73607d2161ca6f27362b7202fc5d700bd0316062804285771cfc21082c3017e14c215ac99112760f24337925722e10aae012819502950aa6558814f03220bbc90d8b470e6e0f3c8e992612de22b941eb8b232f1a0a762e3811716f50a2613a81918da20a2201bc6cd03220fac8f080db006d0a6e39f87b484ff193c13f4291828a0a4214ac3cb0ff90a4600789f70bd61eecba585fd0bfe0a442638f0c85233cacacc81c7004a572a147c4ed1de50a360078f3e851303843f74287af024634be6404b81c2012a029c05309590a062bb8fb084ff1b1434d873f2ebe58cca30964d257d09f6362964d254e18e498e822084f737fc101427788b218ac3298ec48437086c3d5427381c24eb2131cb99210a2e7a0aac155053909663bf818302420712127c6e10dd23aba03bc77126d5000e00180768497000cbdd401f8006007a123c0031e95091600190028483000c75a423f80064a0a11ec0031e5108ee00183f2846f000c32d423580064f32119c003129908c600187e2845f000c308422b80060a32114c0030595087e0018a828437000c968421780062cca109c00317dd08460018bae81c3000c070420d80062722105c00314a508260018b48840f000c4e6420380062b9a0fbc003151107d60018a7883e7000c5d141e580062efa0f0c003166d077e0018bea83bb000c5c241d980062fca0ebc003161507560018a8a839f000c58f41a380062d620cec00317c906660018b92832f000c5e1417f80062e2a0bec00307a905ee0018ab282eb000c5cb417380062af20b6c0031741058e0018bd082c3000c5b3415d865600c20adc305060209ca0acc003022e007a0a9c00316f9053e0018b8e828b003c96d4141865a0c641e484e90e7205043a3814702a605140a741538cce19cc779414f8ee21f6c1d48661032d051e18c8771127a24ec48787d710bd05160a28b2302820cb41e483190e8e080c0a2814702e2053c2748ef30cd2180c29e93d3225647dc2e982c10b7616f42648af50e4220420a7c65f0d2a1a5c3478a3d029e1e848fb85d3293e2baa0a7caef2d862a7a0a3c14502821d1c196831907921dc42748739028e1984331890f125e1e242e2811c828f05140a08747065a0c641e484e928b63bcc494867323060e8c08e972f164505160a082030af21d1c19684e90a7a003c0a385eb0289051e001832d0a7a1ce427481410e8e15e4101814707920c643b88661121e2434497891b0f1201dcb1a4147801e0c641e485e3028a198c1eb87bd0f761a049b44145a66e0c641e4945b1de624a433986031ac2460c1d1801907ae48545814141865a0c641e484e90e72050400781450bc64cdc0a38755029e3bcc3019034829f1a3c331915f1711051e2748b050c061d4477986950d1e2bb45658b88828b0f240a28b010b8a4e0c49488c72d8a2bda0a2c00f16f61d5418c83c90ee21ce42e284a527065abc2c085d30baa24bc1eb87bd0cea561a0a0c32d028a0504586972f160105161968739028a2c34b348aed2f2e2bda0a2c32d02834fdc591406d80da0bf209dc00f0c7904de0018d6a80bb000c02e413580063fca098c00316e504ae21092a50bc21b2437686ef2d76129c82e83f105c904a60c592fc811f023c524404b8616012a093c6990529045608a95190e5504965e58b748243059ca28407580ea5cda048d81901220f0a08ece9b16fd046e365800f246502d638c80b482271b14021865700c104364ef8b5082171dcc8ae93590fcd042680d8b1682071d8430a40f982d6571207acf6d1fce53bc7cf40f3a656438a06ad0e921b6122c6e340d1a1c643a428b8eec817b021430040ad8ef205b41bc40aba1d63e7c2d190e88117371c874848d2195020e045808309c9000e001930881430c2c7a1801080e71c2c46385b6806f5f2ca3b82172065004e06d80ac80173cd453340038b12004c07983d100e6004c3c98791078a000c068800b0c661cc43a18a35149628fc18c84eb03de28cc01b8ded149a00cc89e40378bb22912009c7930f2200dc039800301a2002c13a80a101560f4458b80bd300a004a05ed80507e213acbbb893b24062c4423985b702e259dc58a913d260e2c62055c3d11639004e03980372eee24fc05082750d660f4453380d505e2004a050c0ab10f6250c43a88d510ee23cc01b869300e61acc00180d100160d1439c80a116f61d0cbbb805b0ba6406cb64863f0c8250445bb40a1868a0c640018739015621ec4a1887704ae0f1401b80730d66034400587c709d6028405e80f50bb203e4bb78a6a81f309d4744801281eb5ddc065c30314ed02f643d894310ea00cc05e97771bda) (ReplayFast.packedGroup 6 0x175c51082d883fb5ff400141db8bde000a0a0c6953035000e0ed813b0006091c42881db019e07f43c4892923060cb40a08f570d1a5bb43c191f30521050679e8247065a05047ab41db83b60b6c79e8b231c0e2ac412397490d1a2bec27491f7018a24ec3eb9173163a0c4c52841db9f0a0b6c5918f3d048e21447039749043a1a3427491f70af2176c49e893b116a23543eb85510d561da4b80842503b618fc7d593250e425ae20acc3c502b10b6e5918f3d048e3ccc7c28e572679012e16d804a812f025c02542d985b2012a178c2f1009504e609c804a849f093c0254459a56a012a143c28700950a6e14d804a84ff09fc025427d84fa012a229d5950095114676b804a85ab0b54025421b8da2086a095c12b0095113e468804a889b22f402541138226012a0adc15b0095020e368808281431b44050406180c2012a225cfff009500f601e804a889321c402544478df2012a222c8cf0095110e368885c887b1194025443b8ede012a21bd76d009510d6846804a8113022402544338da24022218cee1009510b6792804a885750cc02544299f4e012a213cfa50095108e54d804a883755fc0254417932e012a20aceb90095104e281804a88233acc025440f9d7a012a206cde90095102e758804a8813393c0254407a4d6012a201cbcf00951006742804a87ff5ec402543018602012a182c30500950ff6b06804a87f71b44be343f78da2487a1f9c6d10f650fbe8fe804a87db49c402543eba6e2012a1f4c84300950f7ec1c804a87b75bf402543d9a626012a1eaca0300950ab6156804a87a7215c02543d1afae012a1e5d23700950f1eb83804a877f154c025431f863e012a1ddd6bb00950e261c4804a8773444402543b7ac9a012a1d9d7ef00950e8ebec804a87372b2c0254399abee012a1cbd497009507360e6804a87235284025438fa37a012a1c3d2a700950e0e936804a86f3193c02540e18da203821bbc65700950dce32a804a86d71bbc02543678dda012a1b2c6eb00950d8e373804a86c31b94025435d8dc6012a1adc6df00950d5636e804a869f1b24025434b8d8e012a1a4c6c500950d1e350804a867f1a7c025430b8da20c2a183c30700950bfe17f804a86371bcc02542e989ba012a171c4e300950af626d804a8577138402542858df6012a139c6f70095092637a804a84431bf4025421d8f065d2434682471c0e1b0c2f2813b2cce0614bfe8b23008e02e479e8afb0bb60f141eb87a912761f5c3c78faa83b72ab45708385170505fe346834503fa091c39b817f05423eacb3f96f1164505fe12383cd14a20e1413d40e3819e07f4071831f03b61a32071c1fd05220f5c12385c701c61c3c34a804b02fe27a4b7689311c0e286c3c140e3801e091c2e385eb1c0e033499b85771632038c34682d71eae0cb20fec247068a0f247ab41db848e381c42888ec82ff012c00cc01901990576067815d07ae026c49d87d703ea0d148b98a3306260a840a3415d83ea498451980fd0d2e2f8c067834514f629dc5388a6b0e6e1d0c35f97b8828f29ec5388a6b241229a208ac32902b9034e10e80d281ff176472f40c58e6e051a04bd613057900e63438038811303fc4a0404b80962d5202ac77122e65234494404b80aa2d8c02585eb01122e32025c0e12d4a03140bf804b022a45242e38b448097012c0708a4f2d4a025c08ac0c50baa2dba04bc0c70902403c6e980e90bbe02da044c0c502fe482402a8b4501122d8a025c0970096003c5c6404b812e012c53a92db1719025e06285d90d7e2e240bf869701fa44aa025c097022a2dbc08a81db018a1674025833f02fe1a5c239874d11ea03140bf870301124df20edcb8d00970acc13a80c5001e17ac99b804b231617fc2bb84c3113e2e0208ac05516c6163c13940fd879a0d12066c00f231503165bc97fd012f2d8c02ac097171a01540bf8b55018a2dbcba4982d16f22c6c2d38dfc818b2e340bf80c52e5e2de2062cb55171a05fc39a96690189015602a97492cd205fc39a8b8d16aa2dbc062d797168901565bc8b8d15c61d3c02a8b5509d605fc2e297352e4a1f641eb893324c2293c9b38aae80ab2b8c5c6874f16f205fc58d8055205d025e067800f2e96142c71340898112025c05fc5e103f202fc4654097811204542f092a5049210843dc85330b320edc17184bc81134a94044809708d60aea04bc5e1011207e4952824908421cfc05f853102d603141ed40898bc24a9412481fd02fe2e243978123022a18fc0f680fd0112165c234865107b6066c0d080af289e1804066809703b61a5c10c893112522114473915d050a095c59585d3001e0c6a0edc17f012e076c52040fd8bc24a9412484210cba03f4110816b05d103f62f092a5049203f425e433f97562f845de431b82fe0c6c5de8fcb17710c6e49c91f717e1076e0bf8a3b14ba295c52c873706320cfc42d8938812f0c6c04b4115822a1dfc27b92a50bc21cfc5a183d3076e076c9b9411589ee1cfc35285e1254a10845a1824908d614dc2c883b700861d7406184ad0cf611e423a83e902290cde007974a86671794199413989ba1804bec8138866b087c3d44333830a0722198c7430e9a2dc2197c73902c50cae7ba9104864f17ccacc81c8864b05f40d44321958e0692176c1a32e76054a15ecdc111a2060cb0783eb30321c8c38e83eb0d92)) (q (ReplayFast.packedGroup 6 0x17ec023833300db021406e4047acfa1c843be80510bf61c6c090830f052e06142de86810d1219f439496672ffa06ec1b781eb008e05f40d4808524ed011e023829f0641014602881672ffa5712028c2970bfa009cacc8333036216f434485bb0e52527ca908297001e009c028836f03d646fc0d281a7053e211a028c3f904a20b040138313031e5ca4028401980325bb408d8a7f0be201b4067800f066e0a342bb823b0d1e40d432087451e1224848e485fe80db2dec0a7806d00322d5c34780cf08e601ec39a879b0b8a13ac49789291162231c5f6800f051a05c402e85770a3e048c06381a480f70a342c78b6480db0064036814514fe0a2419b85eb001e053c06782d7051a2e642c98b5708e6020c740807a8107020c1fb83fb07e6374411180111cda1cb42ba407b8d1e085c8a08b8302c640845b28ae5163a16a412d8735063a4072036c11b003101ae3898a91252a07ca030c8510f1100ee18f83cb0eae003c0678291019a3a5c3918717071217ac0a283f506961dec2ff82bb00c202c449a816b039a089c0718395062201ac182836502fa08d411095b5216638c485490ab007636da035c06b00da363c6d58dbb1b7a0544b01951480db3db486980e902a25454865406b9fc63c847f08fdb1fb2365c2a7848d167d018614883cb0e421c5c3bd8359001e033c18f829100d606940c081b5036206b42f585ff019a0f2c3ab8717071205141fa813b06961dec0be80e300da09d403d82bb0a16166407f81cd00c20df412181d703a2208c5db80c930ba376caa38dee819335fcaa38d8e80db06b40be827500f616e4111806d26a259140d5837d03ae07444118bb7105a03246aa8da730ba3862064c22b204501b6149822b1f1901ae2f5800f019e0a442ff82e307961d5c0668389028a0fd409d834b0ef6531412780c904ea0d1c13181b1033e01ec089849d050e1ee4196806b1f8208ac036406b845601ac06b411383560a8c345811309a60d140f1841d1efe5ad2131c371034e4b2c15240c98d9e03240128370849f17fc17192c3071e10f2110c0e3072a08d4858404386ee0dcc0214113835608841ff811283f30f241a241f3961e0c6454741e5a8060c920efc2ff2fa502960539599014a100a0ebcd971c0201f42ba41ab835605f481641ab9d420a2c0d6418782fa35c20bac1a5035659220b9cf711e362c8c4968134808b0d3402241558346131410440a7814e566209fcfdd05ee514a07fc5970b320c12034d6f100d1023627b8591025e4d5a034c17310a201a40aa874301fe00c4189877304ca0f3c16a82a1030e025c31b9261030605b4071839528f20f5ca27808d0d82188c7d8871d062a1c8c49e857710b2235429892210ed6048c097827707b21b640ba8f9f027e43a48699053121e18842d28b7682eb00c431b9479062a038c0c1831305420f3c3bf834503520cf424e81ed049e11220b9c26522a601a40aa874301fe00c413283cf05aa0a84071820302f61ccc04b818302da08f410f9479289e0234b968fb10e3a1c8c49e85770a6214d4431812f06a209dc1ec81dc82db025c0ae4155829e0c4c03482a1168e2dec9048b5681ff0c4c15080ff029e055419192fd02e2058e5a38b652f362dea0aac069062603fc0a78851054202fc5b28b7b09d64984a3c83d7062a3e149e240ff854203fc1048031012e03fc03483130c6e51e418a823d02a6087c1ca80e30e8608cc8f3893b02c2170c68c961e81ff01a43a1823300620c4c1e780ff02aa0b44494915d03f2188c0ae415584660b4449788d51262227434a877f07320ab41f2846d015e038c3b5876d0c7e1134261849327a2125428a8b5e81ff0c4c1508b3d054201a40fc874328f20c544f58b4080d309945c891532ef900c60c180cf115e03fc42882a1006207e41e7863700d104a627696611d0d01a65a3829d2f1a2b92018c1f900d21d0c35983cf01fe2144347805b12761f5c08b82d101c200c431f83a680d303fc42883cf03f2016c49d87d72f4a045c03440ff84ca454c07f8313054204a40ef81f303ae05540b185d903c9058e31f874f0626077c35997390062058a0aac12903ae03fc3a782a103e61a449308dc107ae0aa423b412981fe0d1439980e304c6038c07f8743068a1ccc35980cf0626084c9308dc102ba0f5c070839528f25cb47d8813f062a24ec2bb890d275a17f409881bf0a863db207fc0cf033100c639f83cf288200c2034c2a100d21cbc399817280d309948a980e305422d040aa87430542098c31f8641025201a459e816d09d61a9c194939125fa0f5c0b880ff02e90ca638e872306464c82094c15504c618fc0c3873f06525feca2081290b810ca60aa82a115460c8c1508f5506520f3c131863f0061098e4db81f987ae49820aac0cf05422d2a05fc26303be07cc2e1816280a7031c35680bf0bc2108409681f900a503be7c1914720d6055473640eb81d603bc6cf411382fa06b201ec347007a044a110c3db04420ffc74a4447a97a140216dc21b2c260172123cacd16422c5c5888b130e9e4cba10ecb170b8a2c4a0fec0e1088d076e0858918809f15cc027812d0b8214c20c5cb7f162e4fdc56f40e382fe000c0ed8f328007000c0bf800f0316038c7d58019071105fe591824703fa3ccc0bf8fab2412381a0bfcb2303fa3ccc001824710a24b74346817f15f6) (q (ReplayFast.packedGroup 6 0x454c58b40a18a7a011c010806f0d1e0b9c5a8405b808e3cec01084c516b60084037868f0b92515c49488c7215e05c428785d3098a130c8ae892f11aa1cd428591690bf615dc0708b4f0b2616545ab87432922016c7848b5307ae1b543ae81c9038e00444e294a52851025623786b50d1e1dc4bf989e3012a213203fc171058d01be037879f014101be037809300fd01be0a7817b0e6606643a186b30ee6038410682070262036449f893d11e62354037876b02fe0b6c03481cf063215040ee80d70182054c0ac81a31bba283c0fa91970041030618c87330e861dcc2768129002e05c406040d78ba6175c015815280df04c403f81990346176c037407f829e06643a1807f2eee174c01581532bb2068a03fc93d11aa035c03f813081af05840a796e701ad01fe49d9203127a23540b0974902a613ac0a7873103321d0c07081a3048a11cc2ec822b0b6e05c435280e500fe18fc1cf876880ff5d240a984eb0332176449d920308e616dc0b8814f0e62038403f85e92295039643980e103ea086c034817b039e08fc2d5891680ff053c32081dd0c920664ba481530bb211cc49e88d5127e22843a186b301c20834103947728221b34be58425026a12ec13582b709860b2c1e182cd00fd035e0b0819901ca035c01080d91276480c477804702a503960b0814f230a24648ae80d9a3ee068a06bc161029e038432081dd0d4a035c034821b0d9a0adc43040d7829e06643a180e1039e04d416d9411018e07d411f843302f624ec18c937710e647341e295a081270384b52406f8142068c35a863f02f6142c10682070f3e1d340a787332eee1924323893f127a24ec44e88a111e6216446a92030e7e4a9401081550d2211bc18684bf09fe039406b876d0afa505403792410fda234c447880712a6124424985cd30ba024ca4e8279276e0d0206bc14f01c205ec106838d02fe3aac16d87ed04ea1a9cc2e8bd48183181c30297ab194d02c6303860519465d9465d40a18332013602380cd01be0282010c0211696033c06683370076037c78540218042013449d87d700d2082442880d6809b008405883e707ae013404b815d0c46484c57640b18042060c02680970f3e02c40748f390ba660b456080d8816303040588021009a025cb96815c816300843a7874d01622b5a060c2090042060c49d87d7018200848b380d78412035c10c8a4281d30824010818322ce035c026809702ba1b043cf8f3915463c7cc1687372bb62cfa026c209009a0f5c010926101ae03a459e8735303a24a44638047167a08ac5a09735167503a6010804d07ae498406b804704121a3c03680e112525a948ae8b3f2ee62d02026c021009a2cf439f8069008e2d0401081830412035c07487a52e4e49942ec8741023e2baa074c8510411030639b8aa2809b01342e982090e6a00840608b411e820f041e2926515ad030610487350042175c2ec85c5167e5e34c168aea816360b459f404d84121cd401090110f4a0f1408b8b40804302c40268b3f2be6011c0108b0f041208ac53483dd13b60d12026c0470e9a00845878209168229a42eb92a3127621cc48a834480831cfc0d38041035204bc09680c108265104026402181d2174c015802101b32cfc2eb8b40804302c41f880e90ba65f140a480332be659dc0e580d9004200bc0be86cf10fe111c7b2402f8ec20ecc10a820f1aea00bc8e28727073100860588b0f041203a40fc80330042176459d402181d2174c0158b0f041227844ee8b9f173a24440108b9481d303a40238b4081d32cec05883f101d200cc8a88b3f263a13b43a69151084a1afc104972f23ee41cc59e893d0aee22d4a688ef681d311cc35f80b107e22c3c104885103f237f459e95f3167e1d3427691f714421bfc49f80c5069e1a5c55b8f2304c228da058c0b115ad0326023822a81632c3c0c48b468143006401d4065846a060c1de80b1034e01941eb81c901073f240e14065846a0ef404180b100ca39840c181a702ba028411a815901c60e540c1834516463e1413d83170d82479c49e893b10c61f5cc1d835706a607fc102820102660b840e285e90bea17dc74980c910a2384407e972313d6290c52380c3025e010c13e40c991aa0c5c7c28213029e08340a981310e663d1cb4084ed121e115c68a935f195d028611a83bd010602c40c180e3072a05747cf8e3f1fce02640718235073a0d145918f8504f6074c18b86c123ce208449e881910c605dc083835280cb056410980e3072a08d40ae818303220c2c0708443043602847cf8d210e8638fc7f3801110a203f41a2827b00ca0afcbc683170b4a55c2058c2350162032206bcaa31cf60822064d4c51cc102c69b782348107033c11a407bad4a00ac00c407586625de2038c0711b8d01b6428878680a32c8453d95f51569012e0cc8b7516965e4c5c840478bca00aeba4804700560b04013804b2b32596a025c02b0582009c02385fb2ffa061403681c480570b04134802b0a0a011c3be97fd02760614b3e80750b7a071c0e2871b0e521c841f882df141207ac220804b28ea472c0bf80491e39012e0c281a5034e0a7c17d40478efa011c03a97fd2cce59f438d872100a201ec2fd804b024101eeb3e87210e365ff40a2877d1d8617e402582511e0a038c863869c8097038402540518bfe17f40b395c4808f0144bfe8297004e) (ReplayFast.packedGroup 6 0x7d49d381df02c6080c03781dc80a705ec09a80532be604c2029c1cf063204d4067814f0e6614f43cc81dd0ebe014a107c93d000622d40a7813102c210dc118930a841b1714060420994a2291c3a1932f1489081e592811f15e1081600182d884030b6452341fb8006065c357834f0076479a0f9cb4d16ae171477841eb9f9a06920f1c6bf0d722ec20efc00304fd075e16c80208357000c174833f04920efc063941a809f1cfc35392e103f6510417c804f0a5606b203bc34704c246a403b413b82aa171c09a410982762c5406c823703de29ba01dc109032d004e01d8012809700ec0254045807601120b9c03b02e5014601d8050828f00ec0a3418b8076062a0cec03b047d066601d82d2832f00ec5bf408f8076023a092c03b024904de01d8136823b00ec08e409b8076026a0c8c03b0699063e01d824a826b00ec09a4189807609020c2c03b1ee1060601d8ede82ff00ec5e9417780762b0a051c03b0145058e01d823c82bb00ec7814155807639120a2c03b25d504ee01d8a60826700ec549412980762c8a08fc03b09e1043e01d810e823700ec109411780762e1a08ac03b13a9044e01d89d081fb00ec3b140e980762cba072c03b07f1038601d8b9081bf00ec59040d980762dd206bc03b15f9033e01d8198819b00ec52a40c180762da2058c03b165102ae9b7806900c902861ef9152812b06cc0db8df681272b3c3ca8ad280f700ec5ad4079807629ea03bc34f03bd01ce00180968077000c01d405380061cfc029406f870a1d24102983a8063054c01883ab00d22c5a029c37907d64c7420d404d846a05f48594037834a14ac2548036807f4c7420a82bd095100de2438020806338440a9401989160082009c211032e06742ea8b7e801f4c74266400982ba299a001c047001e00640c180cf00060024037868f16fe1acc0188adf0e9e38445558737264e028c00988610e3a59d408a4031801e033c0018b7f0d660064037868f305a2dac1a28e110e9a1cdc00ec37f0dfd0066018800f808e0384007800316fe1acc00e806f0d1e2dec722803707920a9ca2d805d225629c4498826111ce23ccb668018806f000c555401996ee21b45a8400f803200dc007805c806f014c004401d8006011c58b4003806e000c01f8b21003a01bc01b8003162600fc5908b11001e1a3c80b8a17162a174c03d403f809a01bc3598037000600fc004868f00e62c543a686ff078a08d4b048b1102e241ba039c037000617a4026806f0012167407092dd043a4522026c037300a000e02680e100e6174c0c1982d00060e540554073809a60b4070804d00060e542f490ea809b033c2ce800900de1a3c022804d16b60a8452a8ab50e6e0f3450a8b6900e629ec5e38255102e1782039c0cf009a01bc2ce804516b600241508a55156a2dd4276847322e624a446385b702e22332026c04d068a01bc06788e1256624ec3eb972f00120a848b98369148a291c1e284731d0e05c4a27847c809b0024150806f019e167402288e1169e292455484730e6e45cc1e68073126228840b887090e9e377c161403f80de1cdc54a4037809a01bc0fc8079006e01dc037803f0d1e19c4535826111c21dc48e7981d15b224c4497892911e64574b66977316a62d3c301874b2be62d345ab834509d6005a03bc06f007e238434784730bb201dc0398079303a1e94510892907421c24464407990a201ba039c0730e0a1c048fd85b680e760745108073125101de0fc806e807f0e74125800900de2d6c01b80c709021a3c0708b23007e014c5b4403f88e616742e28a15202e00fc1a681710292383201bc39d01c2017200ec0df0199002602680088033011c00c4009808e0074120806f006e0024023802100ee292c2e384712dd2024c524407780de00dc023802101260d148b9892922ba028402285ae80b7038c03c40378042011c5bf801d16d2002402d803716e9016e0378a55156a0f3439b80768013011c010806f00d200245bf8b2103f22ad439b805b16ea01de4768b5a80b7002400e8b69006f57cc591400980d2011c037868f00122aac58b818b054e29c4130806f0d1e516c494915d125e235449888f311ce0a9c53887370d665b345bb86030e96493c77985d309ce01143b08b3516f5002603786b3004248244f38b4f00de011c00e80690042090490485af16222a94af993f70011007601b801d00b601bc01085c90e6a01dcc168637077a584c1e2815d1b5e29548b48a4880ef00dc010806f0d1e1724a2b8929118e0074857817108e2143c8ae8931008e0114b3b83d707e2026c03b920920322c4203bc06f0d1e014201bc02100de1a3c2e494571252231c00e90af02e224c444e805b27a2143c24b915d11e6142c02388e100121b5c36d8239006e091ca4c89d516b602c404a403780de1a3c02d80210b92515c49888f311c21b6c17786d70c7e0074287804700120114275892f0e6a0d1403b8b23241224dc5a9803714d50076037868f00421724a2b892922ba011c5bf801d01432dac02296e4803b01bc34780210b92515c498805b008e2dfc494915d014200745bb8ac916f50076479806f0d1e011c5bf97e30d661b6c11c82ef0c7e22740108b5108de125406091e9003a3a6c01b80a2803b0f5c359806f0d1e0074c1681088183011c5bf8b510d66008403787090e9e278c04a800904a6)))) (q (q (ReplayFast.packedGroup 6 0xcc2f481492be65f14b3b802f02e20bcc104402d8e861dcc39986bf05ea4cbc90485d9127a24ec0108e8d11aa21cc009802d14ca1bfc333866125ba2c4c18c80170b4a0ea2016c733079208d42d98b12802760b40714011800603843b98b71029e2d5cba487370d7e2dec23992090bb20084008806914a21a5c1e691730dfe24c438491ab089e29da008d74916f6053c58e93f703f22b946fe95f316c900360018013008e008408c853d0c7e00fc034800d0c0210c400880ff04560624031804b0d8248f408f93b3162d0046001853d0026011c0228119001a1804aab8577007e10c40348275004218fc1fe80110692508c0ae802d0e661da402d891b12321f5c8ae81fb09da5c8c037402d8006010c01690db21d2434c1178489024a08c41538b2c80871eb4a628ffb16ad003600681190026011c01f8069004214f4022805b0086555ca8f816502d2000ca4a8011008e0d542fe81b7037258e49bd8063013e3ea477e822b0326142c19590072a8e0afc04a404380065254008835505c609d402380430be606dc0dc81b326f6042c03182c90456027a006c013008e00fc03480210a7a0034022805b826a499c0aa400d8232004ca4a8011007e09d4023853d001a17f4aab80450087000c807802d21d500360018043292a004415d82e304ea011c02d951f284200340de81bf1b5a018e0a381f4801b000c2f9834305c63a4c08581c10019016e00185f30ba60d0ca4a801106aa09d402380210c7e053409e805b038200341c0835f02d203bc05a8067017e033c10f817b1d19003600180112c7203d4016800d0326401a02dc003027a0b8c1a381c3298a037405381a504ce1a2c0b487268087000ca4a82bb05c60d1c023853d082e09841f88087027a12bc1d9815f05d6508c10a85f31d3a018c115403f800614f408c805d0026011c01f877f05c60d841aa927700e2525400880eb0306046c31f81a503d6010c8df808501c6016c69090e301ea3db405f8543137902160018183012e0f9c0ca8fb68087000c15d82e302da025c29e812d025e50840219423010a0f9c0ca95991f51021629e80e3029603ca038c00305c6060c04b877f0be6069407c816b0a5a14ac09680431e6202042159153014e03f412c403f800601740c180970c02555c01f824d061202f407d8036807f000c023805d015600140c18021085200448a980e321b643a47f38f9f25ae035424294030342432c71f8eed263a07a408291b50b862d42009c003023214f431f803f00ba011c05b80710aee033c009874d012e087c3d0893d11aa053c399876880e3000c08c803f00ba0cfc17497c30a7a18fc05b857700e2025c0c1806516a208142dc808505e20374142807f069205dc0f940b780060f42038c737007e18fc0389173125e24a446a915d23ee1f0407040718a7a033452880450e9a520403a403f80060ba419f8481023214f413a93350862031c342868108120f44254803f086a56d409c836d126a35b4307814d00e202dc21787f3176e22b441184cf03a23fea08cc20300060d9c29e863f0042011c02987370d2a077c3a6967f02322c5c0fc804513da2d420efc04700a6008429e80e1032e0114934411980d21a5429e967f1c22077c0368577125204648ae807516a1080e001836b06ce14f431f804700a61cdc10782a1012e05b403282030e9a1b04022820b0dfe1a5c52242038542011c1018052841f011c029820f01c2065c0c7874709da08440be80cd00021a5c77980de8423000c1b583670421083e001804706d60d9c1078211818e0fa2107c0030e9a014c1b583670a7a18fc11a817d000201141058b11148a2d4434b828e841714f403a91f912761f5c0019173078e2932101c00301c203348b9892f11aa4614060c2d90181077e03481971c221d34036892f11aa3c245bd41dd82fa429a0edc5c7032d05ee119832f1561007e00f815282bf000c13680db080d050e0fc8b16823f0bb409840e99e2a2c4206bc0e9023e035a055c3c50155049e0018137012e058a085c41f07160dd203fc003067e5f0c8a9818307ce09bc0e18143072501ce00180f102bd01961e2806480a7000c0bd814f02a61ccc029816100e604c408580e300fe08ac1748003026a053c06780970bd205b42fd81630d820a02085c073026205ec0858319305a073a085c073026260b400180730262054c029816109d6033c0a7817b0e66046c0e7807f04560ba4085803303ba0eec6f69381046a082c2d188752695042e001833f039e0584067874302f607d40ce976b0d825d5412d971f078a08d449f81dd018e0abc42484a90c1e116203fc14f019e1ac40d140738006054c029816109d6033c0a7874302f61ccc2eb857900fe080c0378919230a18fc0858ded03ba1d7ca08843b00e60672085c14f00a605840bd8153019e13ac2eb857900fe080c18c8073039d01be06785d722ba042c0378319039d01fe3a18733062e076c7a34073819e175c29e814f0e86083c037c0cf0bae1e84360961303e9014e067817b02a6014c034820b00de13b42eb807303ba000c067814f0e8605ec399873f06f20a6c22987210ebe07b410180e3062e042c42a8919067a48747a340738006033c2eb814f0e6648ec3cc893f12760c5c901820305b20084238812700fe5272037c1a30262033c0a7874302f6576449e886300e6) (q (ReplayFast.packedGroup 6 0x60c07282b3089a08d40be804d1c6242d485684b701ce56cc012c45522c900660018007001a009400c84510392060c0a280268033000c01280290056001c01981c70bf600643bf83c3012e1c7439180b90b1e0482019c0250056060c00cc003000e038c1ca800d006653140a2840d217a42e400c8db88067000c00380e3072a00341a7844d07a605f411a8021027642c2012c0030056001c0718395001a00cc07b80252e3606bc0c1844d059e05f411a804d00a642c48538fd5216a42b46cd8f5b023a03c422a8e4102a2171cb5b40258006001c01980f7001a071c2fd8167004a03742268097060207942c98251045100962fd81c702ce009406d814b241e02e2019c1c901c60e540c181cb0bf60ac420c812901d2009a014c003000e003420594df0052060c0e44029a9be009c0a281cb04d217ec0e4800302ce02a4754859302b5009e0718395217e42e471984b70309001e00182e901c60e540068007004e3a5403480290bee0f540728145218500a6001800705d200341ca80271d2a0d1c0cd819f00523cac0da81af07aa0ecc13085f9235200ca014c003072a038c003800d004e067c1748e9500d200ac0cd803903620e0c0a290a70052014a01cc00300d2072c07283d500ee17e4019c16f0399009e001800705d200840718395004e17dc0238032804f000c015800705d200840718395004e00ce87481830275009e00182e9004200ac029831b000e060c014802702763672014c00305d2008434a8031031e04ec9038184804f000c01580530e6e001c0b882e9030601ac01086950bf2046c17180e3072a00343c3892f10b20cec19c812303da06b40c38445030205147eb90bf21763be45688d0f0a7e115caf7400780060ba401080e3001a011c0038027035206941e281230052014c2fb87370d2a1e1c190892f10b20d040f684528053000c01381a5000e0ba401080e3072a00a412881c50be63b3c0458f9f1fce3db48719543263a4caa014c5e92d4a0c82013c003000e00a417182e901c60e540068033008a17a49d696a5038a0ac48df85630836009c07283d5030d009e00182e305d2069c01c877f00d205b404b94f9108e0e44013822500fa38fc7cf90eb21a6207c25c8a38808b000c019802905d201140348847009206fc15581670bf9012601980450156001c0718395038a17cc00281a11c7e3e7c7f380d1112e3bb2022c003000e00a417182e901c60e5400680e505660f540be8235030e3e447ea8e3104a201063fd81511eb500ce0018007008e00a4174802105c6038c1ca805306b617dc2fc81c50082039401982b304a217b40c380b500ce3f847cc87fb1c71010600182e90efe01a420040338006001c2fb81c507720d8c1ad82e901c60e54019817d046a343473c4033800600a4072800705d2008402380530bf20d6c03b83c5034202d40338172800f000c023802907ae0ba400681c1037600cca949403298a0b741ea82df0bf20104c198007076e578c2014041800617e402982bb05d2038c1ca800d0082012421f8439070e101438f84108083000c17480210d2a1cdc5b880d7040e1afc90480310e0d00ce02081a5005206ec0e080e3072a00cc2fe8f9f1fce3db46e389350a7a61a2019c003034a048c0d483c5008e00a4174802101c600ca020c003034a048c0d483c50052011c174802101c60e54045803380a6011439b86950f0e03940f2892f088a21649c64029800600a40e3802b05d2008407181c90066014c1b187370d2a01140f28041078a1e1c497892910b2457402581a502460cec18b8319152204cc56785d90125012e00182e9004200a4015803300a61a5439b81c703920d8c02281e500820f143c38931113a130c05793d10315010600181a7008246fa022c0030efe025c0524033800607240e382e9001a17f40b3803307aa025c0f2402980060ba401082e30bee17cc0148fc9034e069401c81bd008e4eb4022818729f2211c3bf816d012e606404e839105564884043822b01a5011600181a5034e0e5400683d500d20a7c0a2813b1df100a600185f701c60e5400681c3005209d41ea8069028a53147c98db91eba57a47eb402980060e540e185f30bee4eb402385d305d20084006940303520f140be816d012e6064acc8029004a5564048872307b204a404786c10d32010c011912b024d010e00182e90042053c5ab8b7b1fe22dc2019c1c701720c9c2c78f068027188c598400d801a004c06c8129305a000c00680110e66004c06c9749032e033c01980212e4624a449789310d2a1dc40878113022a01ec31f80df0632010c1bc81168087235447386030d761d14b8793810c4a286c3b5825d04be13cc27a822d2dc500ce001800d002604a406c833f05d25f0c01980cd266a031c342847509520dec1f4860b06d60e6c2ab83d08067000c009807b001a0364ba4819708e6033c34b9173126224a41bc81170c063d3c6ef816d01bd004e006801100262d3c016804716d500b600181310e864cbc90481d716b9004e009974900a5004e0019749001a00443a187330c7e00b40188013162e055418c81ef2bae29c41eb80330bd20524be29677005e05c41798a4a80275d243a1873300d2004c525402d801a00443a187330c7e00b401f8069148a004e8b9892f11aa004c3b5403f80062c440c2831903f207bcaeb8a6b07ae) (ReplayFast.packedGroup 6 0x172012c0030022025c00f82ff046a05f47f581d3104e22ac00690fd21ee115407884d500060044159800707e2025c00f82ff046a05f487683431fd6074c410887d07c61afc1f0800d004a0084000804700a64d8c90489312f0a292a012c00309020ba487e8feb21ee074c07884551eed007e001800d00220d3c0178021012e001c1f89411008e046c0138035004a1cdc9b689311252239c00f8b1716ee2d440f183190c061d2c4f197850fce094c52584e705ca0f5422681ff0bf2475c998401f804a007c90480030022025c014401f8e6e007c5064025808e054c0d19071004900d6001800d00220d3c0178021008e1f64499936d00a500be00183d2804f000c008800707e2057c04b834f008e00340678197031e009c39b83d30fb200844998140804f000c0678737008e065c0088097000e0fc4006941101c2037c03d8117063241c43a2829501b203342f48149005d00960038131034657cc0a786b102c1007e0238007078a0ef46f58143003d0046023805300220194030892922ba009c012805f23ee2d42012c027008e014c008806500c224a48ae8007004a60b41988b6b2bb22d3a012c027004a011c029801100ca00ec4968028804f00440238053032e009403280611252460c463892f000e009c023819701c201940298737023605f406f803300020c648bb4025808e014c0088025019a1a5c028801100ca011c0298061004a065c49488c7000e009ec16803501b100960138009008e014c008806500c224a48ae80072e5a0cc4c16804700a600440328061125245740138009004a4e12013c04700a600440328061125245744ed809a8027011c52594670025004602380690022065c5388b1716f600c4bb54013808e004c004401180d2011c0298011004e063c0308929118e460c0198035a0e201ea019c3d7031e001c03c80df01b25a9cba94027800600441eb8069008e014c39b8007001a45a401685e90292009c1749335276a103a016c3310211009e02380530042001caf996772f6a0622008c069004e011c029873722d2001c008874300521764016857f056a57cc589402980221d0c39b803f169d009e023805300f2276c06f4025808e0024311819880330ba41b2835d1cf1001e00c8025004e00a400381831cc2531404181a6800f000c0148025004e2f8c03480190ba6001c0718395001a0f1401a80a302fe058c34b87370072008419f97c30066030c0cf81a1303201042e2816d01ba01240228e371dc6225c7ca40499c020afc1628fc32e223ee2022c00300420cfc03980451bb63b9416285f508463afa022c0f100e646d4aa385e90202041478b814b02ce3e5a020d0d521ce1e347cc8ee71fc20ae422a8929020a03c426888c7257246d201cc029004a009c5f1803502c61cdc034817f0d2e028c1e280190ba6001c0718395001a171c0a0850d249a4354873892908aa231c906871309ea2b540c690dd0bea43a201ac029004e01a40128019000e038c1ca800d217a42e401a8481091636e4a01819f034238cc7c98edd1fae03242858896806b000c85c90c108aa42f4010833f0066030c0cf81a11f263b747eb803502ae03c426b88a9100a18ec9db904b21765c442fa84268067000c19f81830ae100a60018097004f000c0128019000e038c1ca800d004e0d3c226823502fa429c85890ad026e011c7ea811d0b8e0084039909f072d009e01280e3072a0514013823503b9009e00180e3072a00940038145217200348608455217a09d47eb80f1004e120406384d71b72229c5db80ec804f0e540718145004a42f40108047027500960018007001a0094226806901c900961eb8019000e038c1ca800d004a03940328183037e17a40e08027000612043bf839d005217d41cb81ab074600141a4963d0b360eb407e940a80533a4c0148fdd1f2a3d8c71b8e1503a2041c04c92488053000c749950b1f16135c45288ad103220a4c2a8e011f1241ec7904027800605b402380190ba6001c0718395001a008401385f500a61cdc022924d0b8e276428790d51ece437473b88ba804f00840c1800701c60e547cf800521d203547b68e3f21b63f9c06481a1020e039c28591b51dd9009601280ab0469009600c81c100060e54071801903720acc012816d004d00967c88e31037e01047ea4019803200940da800300320f5c00380e3072a003401485fb006601240728027089a08d401c4049800600ac0298737023601a40b6809700ca00e40d080450092435c8728f9b1fc6370c3db9082809300340248f991b223e547c48f9d1e2e171c22a81512d6e5212024c7370b52168c86a8d191fc21e247b380f11252550ca4694ee808b065c52586c10d2e1c1c5bd40398056014c39b8f911faa3d6c85990b1000242b4078954329de168c2a68055149500a60128019034e0694a9480278006001c00680e5089a05f2012c02b000e038c1ca800d004e07142fd80530066009486b90e51f3638ec7f18ee90132055c44b810530aa17140f34025800600946fc8f951f123a447ce80e7096e055c22a929c804b000c01480391dc63bac07384b7004a3b2a01cc099020a00e486a813f0b46079a01cc10501323b2c0f887f71fc2206c0bc40299c6e38f471c8e011bb6542c22a8028806701648df40298006055cc4098550b923dda013c0030032001c0718395001a))) (q (ReplayFast.packedGroup 5 0x11c02980090b8e1a540cb9761056a299a009c0030002002c2fb8011269a014c00981970b8a0302009c00b0bee00049a6805300d2004c00ac011001a4a9410e40138006003c3a1800b000217dc9a68053001a11342e9806906320ad4181803b14d617a417a802d09da0312007c0030002003400585f7089a174c03480e1163a0c64065400b80020014005800e800b031c002400f819e004401085c7008e065a005c003000200341ea85d30022004c002800b0006000400683ef07aa174c0088007002a0d2401e82fd008e02fc046800e8027000c0008347001a0f542e980110176031c0098015069209cc14c8017008e02fa00bc00d009d00560108011000201a400a85c70032005c53b4019808e2cc200bcddd0e962e0a00ac00100d207840ea8dd903b1004e0018001018e00341ea85d30022002e00580210b8e1a54bb0912b008e29f2005c0030e86000400683d500d2067419a893d127621cc0e78011000201a40ce87430ee60c646ee96cb002e0e942d2804703ed00260ce85c700750016001800d05d2506c1cb40018002017402380030016001c3bf8001001a001400e8003003100160018001000a007c009800b0012592c925800706461dfc011802505c60d741b2839101125c4473a83ed06ea00540d2811102063cc4040801b008500960018007001a0072011c0030efe0ebc1d88391006e180200dc003085a001c8a980032c96492c006844b04e2537c1da82e302ea5c442959315004605b400d82c520d21d9c829401f800e1a248a940138006001c000800d0026007622591528027000c00882e90455002e00180070002003405040098002000c04b805c8003011c00180010022014c0be80090b8e0084003844f05d2454c03f94c5286900260018737000e065c5258697305a05b419886c10039000600383bd0006014c00880130b8e171401082010022014c000873702361a5c8b9892923060024070800b01be0c6417994670b4a00cc3a38ef28017000c00885c700421714006834f07a60bbc8b98931108a1a5c39b801f0006001c09580b08013000c8b9892922ba24bc00885c700420ba40008737000e003400482b3069e0f4c177802500161d2c927923b2bb2174c2cf890f062a02ccb428b24801345cc494918322ba24c40088737000e002418c891505e6015c2d1807514d5002634b801100121b0412a88fb13961684bb08b268027014c0cb8a4b22e624a48ae9183004e00ec0094027a2e624c40cb8001004e008458b82570219009e001800d069e0f4c1778b17004b45cc49888450d2e1cdc00fc31905e6095c0b896d9050500460018011012e007c17f80250636) (q (ReplayFast.packedGroup 3 0x14a000c003000e0034000800b005600241749335018e103c23a84a900a60c1c39b8005001e17ec3df887f060a0a4c2ca81670b0e0cc405683d72bf20004008800b000a00ac0298069043900160018001001a002417493350d02001400581fd0bf5003e008800b0056014c10681968013002c0158011004200240ed80ce80130084005802b002200040348007001a003c18c80130e6e171c34a8067054e01b4494800928221e140f18b510dfe57cc0c8400980122a1c3a1947a8027002c0158052801f002c0158053002200040348021001600ac2e38b168017000c008800100d200342e9800b0bee113400780130042) (ReplayFast.packedGroup 1 0x68a001c00083c5000608d41f2800480070044000815900a600c42e38021000601a400a400580ca0002001c0010792)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37650 : (runProg 6 (evenMask 217) (s37650,get4 s37650 0) p37650).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [5] [48, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [6] [48, 60] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [48, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [48, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [48, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [48, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [48, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [48, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [48, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [48, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [48, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [51] [48, 60] 0 1 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5973 := (m.poolC false [5, 17] [48] 0 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z6001 := (m.poolC false [5, 34] [48] 0 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6045 := (m.poolC false [6, 17] [48] 0 0 (by decide))
  have Z6049 := (m.poolC false [6, 18] [48] 0 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6073 := (m.poolC false [6, 34] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6093 := (m.poolC false [6, 51] [48] 0 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6113 := (m.poolC false [9, 17] [48] 0 0 (by decide))
  have Z6117 := (m.poolC false [9, 18] [48] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [48] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 51] [48] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6177 := (m.poolC false [10, 17] [48] 0 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [48] 0 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [48] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6225 := (m.poolC false [10, 51] [48] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [48] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [48] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [48] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 51] [48] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [48] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 30] [48] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 33] [48] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 34] [48] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 45] [48] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 51] [48] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [48] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [48] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [48] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6421 := (m.poolC false [18, 34] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 51] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [30, 33] [48] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [48] 0 0 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6613 := (m.poolC false [33, 45] [48] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [48] 0 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6625 := (m.poolC false [33, 63] [48] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6637 := (m.poolC false [34, 45] [48] 0 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [48] 0 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6693 := (m.poolC false [45, 51] [48] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [48] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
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
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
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
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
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
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h90 h96 h103 h110 h112 h114 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u80 := (R u112 (R u79 (R u78 Z788 78) 79) 112)
  have u48 := (R u112 Z2454 112)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s37650 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3412,(R Z7477 u80 80),(R u1 Z4 1)⟩,⟨Z922,(R Z4578 u124 124),Z922,Z922⟩,⟨(R u65 Z1692 65),Z5902,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u112 (R (R Z2506 u80 80) u110 110) 112),(R Z6935 u80 80),(R u112 (R (R Z2506 u80 80) u110 110) 112),(R u112 (R (R Z2506 u80 80) u110 110) 112)⟩⟩,⟨⟨(R u68 Z168 68),Z3613,(R Z7651 u64 64),(R u68 Z168 68)⟩,⟨Z1098,(R (R Z5265 u103 103) u124 124),Z1098,Z1098⟩,⟨Z1924,Z6193,Z1924,Z1924⟩,⟨(R u117 Z2744 117),Z7045,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z387,Z3826,(R Z7767 u64 64),Z387⟩,⟨Z1215,(R Z5485 u124 124),Z1215,Z1215⟩,⟨(R u121 Z2123 121),Z6481,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2914 57),Z7149,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R (R Z4317 u32 32) u96 96),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1394,(R (R Z5643 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2258,Z6740,Z2258,Z2258⟩,⟨Z3158,(R Z7282 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3469,Z7516,(R u65 Z26 65)⟩,⟨Z967,(R Z4638 u124 124),Z967,Z967⟩,⟨(R u114 Z1755 114),Z5985,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2623,Z6968,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z208 65),Z3684,(R (R Z7684 u64 64) u110 110),(R u65 Z208 65)⟩,⟨Z1120,(R Z5339 u90 90),Z1120,Z1120⟩,⟨Z1963,Z6273,Z1963,Z1963⟩,⟨(R u117 Z2783 117),(R Z7076 u80 80),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3862,Z7818,(R u65 Z431 65)⟩,⟨(R u57 Z1251 57),(R (R Z5520 u32 32) u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2161,(R Z6529 u64 64),Z2161,Z2161⟩,⟨(R u121 Z2937 121),(R Z7191 u80 80),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z695 78),(R (R (R Z4426 u32 32) u96 96) u103 103),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1461,Z5700,Z1461,Z1461⟩,⟨Z2297,Z6800,Z2297,Z2297⟩,⟨(R Z3232 u64 64),(R Z7361 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3506,Z7572,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1004 68),Z5111,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1817 u103 103),Z6057,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2671,(R Z6997 u110 110),Z2671,Z2671⟩⟩,⟨⟨(R u78 Z268 78),Z3729,Z7703,(R u78 Z268 78)⟩,⟨Z1141,(R (R Z5379 u90 90) u124 124),Z1141,Z1141⟩,⟨Z2003,(R (R Z6345 u64 64) u80 80),Z2003,Z2003⟩,⟨(R u53 Z2821 53),Z7099,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z529,Z3885,(R Z7841 u64 64),Z529⟩,⟨Z1314,(R (R Z5590 u32 32) u96 96),Z1314,Z1314⟩,⟨Z2191,Z6601,Z2191,Z2191⟩,⟨Z2999,(R Z7211 u110 110),Z2999,Z2999⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4457 u32 32) u96 96) u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1498,(R (R Z5751 u103 103) u124 124),Z1498,Z1498⟩,⟨Z2347,(R Z6835 u110 110),Z2347,Z2347⟩,⟨Z3292,(R (R Z7422 u64 64) u80 80),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3574,Z7615,(R u4 Z151 4)⟩,⟨(R u117 Z1053 117),(R Z5199 u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1857 68),Z6125,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2722 53),Z7024,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3784,Z7725,(R u4 Z335 4)⟩,⟨Z1175,(R (R Z5438 u32 32) u96 96),Z1175,Z1175⟩,⟨(R u112 Z2073 112),Z6413,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2894,Z7121,Z2894,Z2894⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4204 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1373,(R (R Z5612 u32 32) u96 96),Z1373,Z1373⟩,⟨Z2224,(R Z6685 u64 64),Z2224,Z2224⟩,⟨(R u121 Z3041 121),Z7241,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4483,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1574 u15 15) u32 32),Z5813,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u112 Z2428 112),(R Z6897 u110 110),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3353,(R (R Z7440 u80 80) u110 110),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3418,(R (R Z7484 u80 80) u110 110),(R u1 Z11 1)⟩,⟨Z940,Z4586,Z940,Z940⟩,⟨(R u65 Z1703 65),Z5922,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u114 Z2598 114),(R Z6940 u80 80),(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨(R u68 Z172 68),Z3635,Z7661,(R u68 Z172 68)⟩,⟨Z1104,Z5290,Z1104,Z1104⟩,⟨Z1938,Z6213,Z1938,Z1938⟩,⟨(R u117 Z2751 117),(R Z7053 u80 80),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z401 1),Z3830,(R Z7790 u64 64),(R u1 Z401 1)⟩,⟨(R Z1229 u96 96),Z5505,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2131,(R Z6492 u64 64),Z2131,Z2131⟩,⟨(R u57 Z2920 57),Z7160,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4330,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1404,(R (R (R Z5647 u32 32) u96 96) u124 124),Z1404,Z1404⟩,⟨Z2266,(R Z6747 u64 64),Z2266,Z2266⟩,⟨(R Z3181 u64 64),(R Z7296 u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3475,(R Z7527 u110 110),(R u65 Z30 65)⟩,⟨(R u4 Z973 4),Z4718,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1777,Z6001,Z1777,Z1777⟩,⟨Z2645,Z6976,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z218 65),Z3691,Z7689,(R u65 Z218 65)⟩,⟨Z1124,(R (R (R Z5343 u32 32) u90 90) u96 96),Z1124,Z1124⟩,⟨(R Z1972 u110 110),(R Z6293 u80 80),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2787 117),(R Z7080 u80 80),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z464,Z3873,(R Z7822 u64 64),Z464⟩,⟨(R u121 Z1279 121),Z5550,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2176,Z6545,Z2176,Z2176⟩,⟨(R u121 Z2944 121),(R Z7195 u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),(R (R Z4433 u32 32) u96 96),(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨Z1472,(R Z5716 u103 103),Z1472,Z1472⟩,⟨Z2308,Z6812,Z2308,Z2308⟩,⟨Z3237,(R Z7400 u80 80),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3540,Z7578,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z5118 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1827 4),Z6077,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2684,(R Z7008 u64 64),Z2684,Z2684⟩⟩,⟨⟨Z277,Z3735,(R Z7708 u110 110),Z277⟩,⟨Z1157,(R Z5389 u90 90),Z1157,Z1157⟩,⟨Z2040,Z6361,Z2040,Z2040⟩,⟨(R u117 Z2836 117),Z7104,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u79 Z538 79),(R (R Z4138 u32 32) u96 96),(R (R Z7850 u64 64) u110 110),(R u79 Z538 79)⟩,⟨Z1347,(R (R Z5596 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2196,Z6621,Z2196,Z2196⟩,⟨(R u57 Z3003 57),Z7216,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),(R (R Z4461 u32 32) u96 96),(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨Z1507,Z5763,Z1507,Z1507⟩,⟨Z2365,(R Z6847 u64 64),Z2365,Z2365⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7427 u80 80),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3582,(R Z7626 u64 64),(R u4 Z155 4)⟩,⟨(R u117 Z1062 117),(R (R Z5235 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1863 68),Z6141,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2726 53),(R Z7030 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3793,(R (R Z7729 u64 64) u110 110),(R u4 Z345 4)⟩,⟨Z1179,(R (R Z5442 u32 32) u96 96),Z1179,Z1179⟩,⟨(R u57 Z2086 57),Z6429,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2900,Z7125,Z2900,Z2900⟩⟩,⟨⟨(R u68 Z586 68),(R Z4254 u90 90),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1378,(R (R Z5616 u32 32) u96 96),Z1378,Z1378⟩,⟨Z2235,(R Z6709 u64 64),Z2235,Z2235⟩,⟨(R Z3073 u64 64),Z7245,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z854 65),Z4510,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1592,Z5830,Z1592,Z1592⟩,⟨(R u112 (R u79 Z2434 79) 112),Z6903,(R u112 (R u79 Z2434 79) 112),(R u112 (R u79 Z2434 79) 112)⟩,⟨Z3372,(R Z7447 u80 80),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3425,(R (R Z7488 u64 64) u80 80),(R u1 Z15 1)⟩,⟨Z950,Z4606,Z950,Z950⟩,⟨(R Z1735 u50 50),Z5953,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u114 Z2605 114),Z6947,(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨(R u1 Z176 1),Z3642,Z7667,(R u1 Z176 1)⟩,⟨Z1110,(R Z5319 u90 90),Z1110,Z1110⟩,⟨Z1945,Z6237,Z1945,Z1945⟩,⟨(R u53 Z2756 53),Z7057,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3839,Z7800,(R u65 Z415 65)⟩,⟨(R Z1233 u96 96),(R (R (R Z5510 u32 32) u96 96) u103 103),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2143,Z6501,Z2143,Z2143⟩,⟨(R u57 Z2927 57),Z7170,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4370 u32 32) u96 96),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R Z1419 u32 32),(R (R (R Z5651 u32 32) u96 96) u124 124),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2272,Z6768,Z2272,Z2272⟩,⟨Z3197,Z7343,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3493,Z7537,(R u65 Z34 65)⟩,⟨(R u4 Z982 4),Z4732,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1788,(R Z6025 u64 64),Z1788,Z1788⟩,⟨Z2658,Z6982,Z2658,Z2658⟩⟩,⟨⟨(R Z249 u14 14),Z3710,(R Z7693 u110 110),(R Z249 u14 14)⟩,⟨Z1128,(R (R (R (R Z5349 u32 32) u90 90) u96 96) u124 124),Z1128,Z1128⟩,⟨Z1978,(R Z6309 u80 80),Z1978,Z1978⟩,⟨(R u53 Z2807 53),Z7086,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z490 u90 90),Z3877,Z7830,(R Z490 u90 90)⟩,⟨Z1300,(R Z5563 u124 124),Z1300,Z1300⟩,⟨(R Z2183 u110 110),Z6561,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z2949 57),(R Z7199 u80 80),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4438 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1476,(R Z5727 u103 103),Z1476,Z1476⟩,⟨Z2318,Z6823,Z2318,Z2318⟩,⟨Z3245,(R Z7405 u80 80),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3548,Z7586,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1018,(R (R (R Z5124 u32 32) u96 96) u124 124),Z1018,Z1018⟩,⟨(R u4 Z1834 4),(R Z6097 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u114 Z2695 114),(R Z7015 u64 64),(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R Z303 u15 15),Z3741,Z7715,(R Z303 u15 15)⟩,⟨Z1162,Z5423,Z1162,Z1162⟩,⟨(R Z2052 u48 48),Z6377,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2859,Z7111,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z551 4),Z4154,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1363,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1363,Z1363⟩,⟨Z2210,Z6645,Z2210,Z2210⟩,⟨(R u57 Z3013 57),Z7227,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R (R Z4465 u32 32) u96 96),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u78 Z1536 78),(R Z5786 u124 124),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R Z2374 u14 14) u48 48),(R (R Z6880 u64 64) u110 110),(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,⟨Z3323,(R Z7432 u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3589,Z7634,(R u68 Z160 68)⟩,⟨(R u117 Z1069 117),(R (R Z5239 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1879 53),Z6161,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2731 53),(R Z7035 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3799,(R Z7747 u64 64),(R u4 Z352 4)⟩,⟨Z1186,(R Z5455 u103 103),Z1186,Z1186⟩,⟨(R u57 Z2099 57),Z6453,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2904,Z7131,Z2904,Z2904⟩⟩,⟨⟨Z599,(R (R (R Z4264 u32 32) u90 90) u96 96),Z599,Z599⟩,⟨Z1386,(R (R (R Z5622 u32 32) u96 96) u124 124),Z1386,Z1386⟩,⟨Z2239,Z6724,Z2239,Z2239⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7251,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z885,(R Z4538 u103 103),Z885,Z885⟩,⟨(R u79 Z1596 79),Z5865,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R u79 Z2446 79),Z6910,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3378,(R Z7462 u80 80),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3441,Z7502,(R u65 Z22 65)⟩,⟨Z958,Z4616,Z958,Z958⟩,⟨(R u114 Z1744 114),(R Z5969 u80 80),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u114 (R Z2609 u113 113) 114),Z6960,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩⟩,⟨⟨(R u1 Z186 1),Z3649,Z7676,(R u1 Z186 1)⟩,⟨Z1116,(R (R Z5329 u90 90) u103 103),Z1116,Z1116⟩,⟨Z1951,Z6253,Z1951,Z1951⟩,⟨(R u53 Z2763 53),(R Z7071 u80 80),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3858,Z7806,(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),(R (R Z5516 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2151,(R Z6517 u110 110),Z2151,Z2151⟩,⟨(R u121 Z2931 121),Z7181,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u79 Z641 79),Z4382,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R (R Z1444 u90 90) u124 124),(R Z5669 u124 124),(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩,⟨(R u112 Z2281 112),(R Z6785 u80 80),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3207 u110 110),(R Z7349 u110 110),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3500,(R Z7556 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z5077 u90 90) u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1813 u103 103),(R Z6041 u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2662 u113 113),(R Z6988 u110 110),(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R u78 Z256 78),Z3722,Z7699,(R u78 Z256 78)⟩,⟨Z1132,(R Z5359 u90 90),Z1132,Z1132⟩,⟨Z1995,(R Z6329 u80 80),Z1995,Z1995⟩,⟨(R u53 Z2817 53),Z7092,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z517,Z3881,(R Z7837 u110 110),Z517⟩,⟨Z1310,(R Z5585 u124 124),Z1310,Z1310⟩,⟨(R Z2187 u110 110),Z6569,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u57 Z2956 57),Z7204,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4451 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1487,(R Z5743 u103 103),Z1487,Z1487⟩,⟨(R Z2342 u110 110),Z6830,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3259,(R Z7412 u80 80),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3566,(R Z7596 u64 64),(R u4 Z146 4)⟩,⟨(R u53 Z1033 53),Z5161,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u68 Z1848 68),(R Z6109 u80 80),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u114 Z2704 114),Z7019,(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨(R u79 Z315 79),Z3752,Z7721,(R u79 Z315 79)⟩,⟨Z1166,(R (R (R Z5432 u32 32) u96 96) u103 103),Z1166,Z1166⟩,⟨(R u112 Z2067 112),(R Z6397 u64 64),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2881 u64 64),Z7116,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4198,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1368,(R (R (R Z5606 u32 32) u96 96) u103 103),Z1368,Z1368⟩,⟨Z2219,(R Z6672 u64 64),Z2219,Z2219⟩,⟨(R u121 Z3037 121),(R Z7237 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R Z4470 u103 103),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1564,(R Z5808 u124 124),Z1564,Z1564⟩,⟨Z2415,Z6889,Z2415,Z2415⟩,⟨Z3337,(R Z7436 u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3595,(R Z7642 u64 64),(R u68 Z164 68)⟩,⟨Z1088,(R (R Z5245 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u117 Z1907 117),Z6177,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2737 117),Z7040,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3805,(R Z7758 u64 64),(R u68 Z367 68)⟩,⟨(R Z1207 u32 32),Z5476,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2115 121),Z6469,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2908,(R Z7141 u110 110),Z2908,Z2908⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4278 u90 90),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1390,(R (R Z5628 u32 32) u96 96),Z1390,Z1390⟩,⟨Z2245,(R Z6733 u80 80),Z2245,Z2245⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7272,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u114 Z897 114),Z4558,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1601 u96 96),Z5882,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u112 Z2497 112),Z6921,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3385,(R Z7472 u80 80),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3413,(R (R Z7478 u64 64) u80 80),(R u1 Z5 1)⟩,⟨Z928,(R Z4579 u124 124),Z928,Z928⟩,⟨(R u65 Z1694 65),Z5906,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6936 u80 80),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z169 68),Z3620,Z7654,(R u68 Z169 68)⟩,⟨Z1100,(R Z5266 u103 103),Z1100,Z1100⟩,⟨Z1933,Z6197,Z1933,Z1933⟩,⟨(R u117 Z2745 117),Z7047,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3827,(R Z7768 u64 64),(R u1 Z389 1)⟩,⟨Z1218,Z5499,Z1218,Z1218⟩,⟨(R u121 Z2125 121),Z6485,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2916 57),Z7150,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R (R Z4318 u32 32) u96 96),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1396,(R (R (R Z5644 u32 32) u96 96) u124 124),Z1396,Z1396⟩,⟨(R Z2263 u48 48),Z6742,(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨Z3178,(R (R Z7289 u64 64) u110 110),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3470,(R Z7518 u110 110),(R u65 Z27 65)⟩,⟨Z968,Z4646,Z968,Z968⟩,⟨Z1760,Z5989,Z1760,Z1760⟩,⟨Z2634,(R Z6970 u64 64),Z2634,Z2634⟩⟩,⟨⟨(R u65 Z212 65),Z3686,(R Z7686 u64 64),(R u65 Z212 65)⟩,⟨Z1121,(R (R (R Z5340 u32 32) u90 90) u96 96),Z1121,Z1121⟩,⟨Z1966,(R Z6277 u110 110),Z1966,Z1966⟩,⟨(R u117 (R u114 Z2784 114) 117),(R Z7077 u80 80),(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨Z440,Z3864,(R Z7819 u110 110),Z440⟩,⟨(R u121 Z1274 121),Z5531,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2164,Z6533,Z2164,Z2164⟩,⟨(R u121 Z2938 121),(R Z7192 u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R (R (R Z4428 u32 32) u96 96) u103 103),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1469,(R Z5705 u124 124),Z1469,Z1469⟩,⟨Z2299,Z6804,Z2299,Z2299⟩,⟨(R Z3233 u64 64),(R (R Z7394 u64 64) u110 110),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3530,(R Z7574 u110 110),Z88⟩,⟨(R u68 Z1006 68),(R (R Z5115 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1818,Z6061,Z1818,Z1818⟩,⟨Z2672,(R Z7000 u64 64),Z2672,Z2672⟩⟩,⟨⟨(R u78 Z269 78),Z3730,(R Z7704 u64 64),(R u78 Z269 78)⟩,⟨Z1143,(R Z5380 u90 90),Z1143,Z1143⟩,⟨Z2030,Z6349,Z2030,Z2030⟩,⟨(R u53 Z2822 53),Z7100,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u79 Z531 79),Z3886,(R Z7843 u110 110),(R u79 Z531 79)⟩,⟨Z1341,(R (R Z5593 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2193,Z6609,Z2193,Z2193⟩,⟨(R u57 Z3000 57),Z7213,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),(R (R (R Z4458 u32 32) u96 96) u124 124),(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨Z1499,(R Z5752 u103 103),Z1499,Z1499⟩,⟨Z2353,Z6836,Z2353,Z2353⟩,⟨(R u112 Z3293 112),(R Z7423 u80 80),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3575,(R Z7617 u64 64),(R u4 Z152 4)⟩,⟨(R u117 Z1056 117),(R (R Z5209 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1859 68),Z6129,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2723 53),Z7025,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3786,(R Z7726 u64 64),(R u4 Z339 4)⟩,⟨Z1176,(R (R Z5439 u32 32) u96 96),Z1176,Z1176⟩,⟨(R u112 Z2076 112),Z6417,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2895,Z7122,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z574 68),Z4214,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1374,(R (R Z5613 u32 32) u96 96),Z1374,Z1374⟩,⟨Z2225,(R Z6693 u110 110),Z2225,Z2225⟩,⟨(R Z3050 u124 124),Z7242,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u65 Z845 65),Z4498,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z5815 u124 124),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R u112 Z2430 112),Z6899,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3355,(R Z7441 u80 80),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3420,(R (R (R Z7485 u64 64) u80 80) u110 110),(R u1 Z12 1)⟩,⟨Z941,Z4588,Z941,Z941⟩,⟨(R Z1706 u113 113),Z5934,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u114 Z2600 114),(R Z6943 u80 80),(R u114 Z2600 114),(R u114 Z2600 114)⟩⟩,⟨⟨(R u68 Z173 68),Z3637,(R Z7663 u110 110),(R u68 Z173 68)⟩,⟨Z1105,(R Z5310 u124 124),Z1105,Z1105⟩,⟨Z1939,(R Z6217 u110 110),Z1939,Z1939⟩,⟨(R u117 (R Z2752 u113 113) 117),Z7054,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u1 Z402 1),Z3833,(R (R Z7793 u64 64) u110 110),(R u1 Z402 1)⟩,⟨(R Z1230 u96 96),(R Z5506 u124 124),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2136,Z6493,Z2136,Z2136⟩,⟨(R u57 Z2921 57),Z7161,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4354,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1409,(R (R Z5648 u32 32) u96 96),Z1409,Z1409⟩,⟨(R Z2267 u48 48),(R Z6749 u80 80),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R Z3182 u64 64),(R Z7301 u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3488,(R Z7530 u64 64),(R u65 Z31 65)⟩,⟨(R u4 Z976 4),(R Z4722 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1779,Z6009,Z1779,Z1779⟩,⟨Z2646,(R Z6978 u110 110),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z219 65),Z3692,Z7690,(R u65 Z219 65)⟩,⟨Z1125,(R (R (R Z5344 u32 32) u90 90) u96 96),Z1125,Z1125⟩,⟨(R Z1974 u110 110),(R Z6297 u80 80),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2788 117),(R (R Z7081 u64 64) u80 80),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z466 u14 14),Z3874,Z7824,(R Z466 u14 14)⟩,⟨(R u121 Z1280 121),Z5555,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2177,Z6549,Z2177,Z2177⟩,⟨(R u121 (R Z2945 u113 113) 121),(R Z7196 u80 80),(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z4434 u32 32) u96 96),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1473,(R Z5721 u103 103),Z1473,Z1473⟩,⟨Z2310,Z6818,Z2310,Z2310⟩,⟨Z3242,(R Z7401 u80 80),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3545,Z7579,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z5119 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1828 4),Z6081,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2689 u50 50),Z7009,(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨Z281,Z3737,(R Z7711 u64 64),Z281⟩,⟨Z1158,(R Z5413 u90 90),Z1158,Z1158⟩,⟨Z2042,Z6365,Z2042,Z2042⟩,⟨(R u117 Z2843 117),Z7107,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z543,(R (R Z4140 u32 32) u96 96),(R Z7852 u64 64),Z543⟩,⟨Z1349,(R (R Z5597 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2198,(R Z6625 u64 64),Z2198,Z2198⟩,⟨(R u57 Z3010 57),Z7217,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),(R (R Z4462 u32 32) u96 96),(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨Z1509,Z5767,Z1509,Z1509⟩,⟨(R (R Z2370 u14 14) u48 48),Z6850,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨Z3317,(R Z7428 u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3583,(R (R Z7629 u64 64) u110 110),(R u4 Z156 4)⟩,⟨(R u117 Z1064 117),(R (R (R Z5236 u32 32) u96 96) u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1864 68),Z6145,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2727 53),(R Z7031 u110 110),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3794,(R Z7731 u64 64),(R u4 Z346 4)⟩,⟨Z1180,(R Z5443 u103 103),Z1180,Z1180⟩,⟨(R u57 Z2089 57),Z6441,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2901,Z7126,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z587 68),(R Z4258 u90 90),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1379,(R (R Z5617 u32 32) u96 96),Z1379,Z1379⟩,⟨Z2236,(R Z6712 u64 64),Z2236,Z2236⟩,⟨(R Z3074 u64 64),Z7246,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z859 u113 113),(R Z4514 u103 103),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u79 Z1593 79),(R Z5835 u124 124),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u112 (R u79 Z2437 79) 112),Z6904,(R u112 (R u79 Z2437 79) 112),(R u112 (R u79 Z2437 79) 112)⟩,⟨Z3373,(R (R Z7449 u80 80) u110 110),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3427,Z7490,(R u1 Z18 1)⟩,⟨Z952,(R Z4609 u124 124),Z952,Z952⟩,⟨(R Z1736 u50 50),Z5957,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u114 Z2606 114),Z6953,(R u114 Z2606 114),(R u114 Z2606 114)⟩⟩,⟨⟨(R u1 Z180 1),Z3644,(R Z7672 u64 64),(R u1 Z180 1)⟩,⟨Z1113,(R Z5326 u90 90),Z1113,Z1113⟩,⟨Z1947,Z6241,Z1947,Z1947⟩,⟨(R u53 Z2757 53),(R Z7068 u80 80),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3840,Z7801,(R u65 Z418 65)⟩,⟨(R Z1234 u96 96),(R (R Z5511 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2145,Z6505,Z2145,Z2145⟩,⟨(R u57 Z2928 57),Z7174,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z4371 u32 32) u96 96),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R (R Z1441 u90 90) u96 96),(R (R Z5652 u32 32) u96 96),(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨(R u112 Z2273 112),(R Z6778 u64 64),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3199,Z7344,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3495,Z7540,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z5060 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1789,Z6029,Z1789,Z1789⟩,⟨Z2659,Z6983,Z2659,Z2659⟩⟩,⟨⟨(R Z250 u14 14),Z3712,Z7694,(R Z250 u14 14)⟩,⟨Z1129,(R (R (R Z5350 u32 32) u90 90) u96 96),Z1129,Z1129⟩,⟨Z1982,(R Z6317 u80 80),Z1982,Z1982⟩,⟨(R u53 Z2808 53),Z7087,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z493,Z3878,(R Z7831 u64 64),Z493⟩,⟨Z1302,Z5564,Z1302,Z1302⟩,⟨(R Z2184 u110 110),(R Z6565 u64 64),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u57 Z2950 57),(R Z7200 u80 80),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4440 u32 32) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1479,(R Z5728 u103 103),Z1479,Z1479⟩,⟨Z2319,(R Z6825 u110 110),Z2319,Z2319⟩,⟨Z3246,(R Z7408 u80 80),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3550,(R Z7587 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1023,(R (R Z5125 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u4 Z1836 4),(R Z6100 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u114 Z2696 114),Z7016,(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨Z304,Z3745,(R Z7717 u64 64),Z304⟩,⟨Z1163,(R Z5428 u124 124),Z1163,Z1163⟩,⟨(R Z2054 u48 48),Z6381,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z2875,Z7112,Z2875,Z2875⟩⟩,⟨⟨(R u4 Z554 4),Z4174,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1364,(R (R (R Z5603 u32 32) u96 96) u103 103),Z1364,Z1364⟩,⟨Z2213,(R Z6649 u64 64),Z2213,Z2213⟩,⟨(R u57 Z3014 57),Z7230,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R Z4466 u32 32) u96 96),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R u78 Z1546 78),Z5792,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2401,(R Z6882 u64 64),Z2401,Z2401⟩,⟨Z3325,(R (R Z7433 u64 64) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3591,Z7637,(R u68 Z161 68)⟩,⟨Z1070,(R (R Z5242 u32 32) u96 96),Z1070,Z1070⟩,⟨(R u53 Z1885 53),(R Z6165 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2732 53),(R Z7036 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3800,(R Z7750 u110 110),(R u4 Z353 4)⟩,⟨Z1195,(R Z5456 u103 103),Z1195,Z1195⟩,⟨(R u57 Z2100 57),Z6457,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2905,(R Z7133 u110 110),Z2905,Z2905⟩⟩,⟨⟨Z618,(R Z4266 u90 90),Z618,Z618⟩,⟨Z1387,(R (R Z5623 u32 32) u96 96),Z1387,Z1387⟩,⟨Z2240,Z6725,Z2240,Z2240⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7256 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z887 u50 50),(R Z4548 u103 103),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1597,(R Z5866 u124 124),Z1597,Z1597⟩,⟨(R u112 Z2485 112),Z6911,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3380,(R Z7466 u80 80),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3443,Z7506,(R u65 Z23 65)⟩,⟨Z961,Z4618,Z961,Z961⟩,⟨(R u114 Z1746 114),Z5973,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u114 (R Z2610 u113 113) 114),Z6964,(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩⟩,⟨⟨(R u65 Z202 65),Z3651,(R Z7677 u64 64),(R u65 Z202 65)⟩,⟨Z1117,(R Z5331 u90 90),Z1117,Z1117⟩,⟨Z1954,Z6257,Z1954,Z1954⟩,⟨(R u117 (R u114 Z2780 114) 117),(R Z7072 u80 80),(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3859,(R Z7807 u64 64),(R u65 Z427 65)⟩,⟨(R u57 Z1244 57),(R (R Z5517 u32 32) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2154,(R Z6519 u110 110),Z2154,Z2154⟩,⟨(R u121 Z2933 121),(R Z7188 u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4406,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R (R Z1446 u90 90) u96 96) u124 124),Z5671,(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R (R Z1446 u90 90) u96 96) u124 124)⟩,⟨(R Z2292 u124 124),(R Z6787 u80 80),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R Z3208 u110 110),Z7350,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3501,(R Z7560 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z990 4),(R Z5084 u90 90),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1814 u103 103),Z6045,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2663 u113 113),Z6989,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R u78 Z262 78),Z3725,Z7700,(R u78 Z262 78)⟩,⟨Z1134,(R (R Z5360 u90 90) u124 124),Z1134,Z1134⟩,⟨Z1998,(R (R Z6333 u80 80) u110 110),Z1998,Z1998⟩,⟨(R u53 Z2818 53),Z7093,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z518 u15 15),Z3882,(R Z7838 u110 110),(R Z518 u15 15)⟩,⟨Z1311,(R (R (R Z5587 u32 32) u96 96) u103 103),Z1311,Z1311⟩,⟨(R Z2188 u110 110),Z6577,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u121 (R u114 Z2977 114) 121),Z7205,(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4452 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1495,(R (R Z5744 u103 103) u124 124),Z1495,Z1495⟩,⟨(R Z2344 u110 110),Z6831,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3260,(R Z7416 u80 80),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3568,(R Z7601 u110 110),(R u4 Z147 4)⟩,⟨(R u53 Z1038 53),(R Z5169 u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1851 68),Z6113,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u114 Z2705 114),Z7020,(R u114 Z2705 114),(R u114 Z2705 114)⟩⟩,⟨⟨(R u79 Z321 79),Z3753,(R Z7722 u64 64),(R u79 Z321 79)⟩,⟨Z1167,(R (R Z5433 u32 32) u96 96),Z1167,Z1167⟩,⟨Z2068,Z6401,Z2068,Z2068⟩,⟨(R Z2883 u64 64),(R Z7117 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4201 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1369,(R (R (R Z5607 u32 32) u96 96) u103 103),Z1369,Z1369⟩,⟨Z2220,(R Z6673 u110 110),Z2220,Z2220⟩,⟨(R u121 Z3038 121),Z7238,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z811,Z4478,Z811,Z811⟩,⟨Z1566,Z5809,Z1566,Z1566⟩,⟨Z2418,Z6890,Z2418,Z2418⟩,⟨Z3341,(R Z7437 u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3596,Z7644,(R u68 Z165 68)⟩,⟨Z1090,(R (R Z5246 u32 32) u96 96),Z1090,Z1090⟩,⟨(R u117 Z1914 117),Z6181,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2739 117),Z7041,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3806,(R Z7762 u64 64),(R u68 Z372 68)⟩,⟨(R Z1208 u32 32),(R Z5478 u124 124),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2117 121),Z6471,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2909,Z7143,Z2909,Z2909⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4298 u90 90),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1391,(R (R (R Z5629 u32 32) u96 96) u124 124),Z1391,Z1391⟩,⟨Z2250,Z6734,Z2250,Z2250⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7275,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u114 Z903 114),Z4570,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨Z1659,Z5890,Z1659,Z1659⟩,⟨(R u112 (R (R Z2502 u80 80) u110 110) 112),(R Z6931 u64 64),(R u112 (R (R Z2502 u80 80) u110 110) 112),(R u112 (R (R Z2502 u80 80) u110 110) 112)⟩,⟨Z3386,(R (R Z7473 u64 64) u80 80),Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3415,(R Z7480 u80 80),(R u1 Z8 1)⟩,⟨Z935,(R Z4580 u124 124),Z935,Z935⟩,⟨(R u65 Z1698 65),Z5910,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6938 u80 80),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z170 68),Z3632,(R Z7656 u110 110),(R u68 Z170 68)⟩,⟨Z1101,(R Z5267 u103 103),Z1101,Z1101⟩,⟨Z1935,Z6201,Z1935,Z1935⟩,⟨(R u117 Z2749 117),Z7048,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3828,(R Z7781 u64 64),(R u1 Z392 1)⟩,⟨Z1221,(R Z5500 u124 124),Z1221,Z1221⟩,⟨(R u121 Z2126 121),(R Z6489 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2917 57),Z7152,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R (R Z4319 u32 32) u96 96),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1398,(R (R Z5645 u32 32) u96 96),Z1398,Z1398⟩,⟨(R Z2264 u48 48),Z6743,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R Z3179 u64 64),Z7290,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3471,(R Z7521 u64 64),(R u65 Z28 65)⟩,⟨Z969,Z4706,Z969,Z969⟩,⟨Z1765,Z5993,Z1765,Z1765⟩,⟨Z2635,Z6971,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z213 65),Z3689,(R Z7687 u64 64),(R u65 Z213 65)⟩,⟨Z1122,(R (R (R (R Z5341 u32 32) u90 90) u96 96) u103 103),Z1122,Z1122⟩,⟨Z1969,Z6285,Z1969,Z1969⟩,⟨(R u117 (R u114 Z2785 114) 117),(R (R Z7078 u80 80) u110 110),(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3866,Z7820,(R Z461 u14 14)⟩,⟨(R u121 Z1276 121),(R Z5533 u103 103),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2166,Z6537,Z2166,Z2166⟩,⟨(R u121 Z2940 121),(R Z7193 u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),(R (R Z4430 u32 32) u96 96),(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨Z1470,(R Z5706 u124 124),Z1470,Z1470⟩,⟨Z2302,(R Z6805 u64 64),Z2302,Z2302⟩,⟨(R Z3234 u64 64),(R Z7398 u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3531,Z7576,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1008 68),(R (R (R Z5116 u32 32) u96 96) u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1822 4),Z6069,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2674,Z7003,Z2674,Z2674⟩⟩,⟨⟨Z270,Z3732,Z7706,Z270⟩,⟨Z1146,(R Z5381 u90 90),Z1146,Z1146⟩,⟨Z2033,Z6353,Z2033,Z2033⟩,⟨(R u117 Z2833 117),Z7101,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u79 Z532 79),Z3934,(R Z7844 u110 110),(R u79 Z532 79)⟩,⟨Z1343,(R (R Z5594 u32 32) u96 96),Z1343,Z1343⟩,⟨Z2194,(R Z6613 u110 110),Z2194,Z2194⟩,⟨(R u57 Z3001 57),(R Z7214 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),(R (R (R Z4459 u32 32) u96 96) u124 124),(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨Z1500,Z5759,Z1500,Z1500⟩,⟨Z2354,Z6837,Z2354,Z2354⟩,⟨(R u112 Z3298 112),(R Z7424 u80 80),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3577,Z7620,(R u4 Z153 4)⟩,⟨(R u117 Z1058 117),(R Z5211 u103 103),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1860 68),Z6133,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2724 53),(R Z7026 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3787,(R Z7727 u110 110),(R u4 Z340 4)⟩,⟨Z1177,(R (R (R Z5440 u32 32) u96 96) u124 124),Z1177,Z1177⟩,⟨(R Z2079 u103 103),Z6421,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2897,Z7123,Z2897,Z2897⟩⟩,⟨⟨(R u68 Z580 68),Z4220,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1375,(R (R (R Z5614 u32 32) u96 96) u124 124),Z1375,Z1375⟩,⟨Z2230,(R (R Z6697 u64 64) u110 110),Z2230,Z2230⟩,⟨Z3060,Z7243,Z3060,Z3060⟩⟩,⟨⟨(R u65 Z849 65),(R Z4502 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1590,Z5816,Z1590,Z1590⟩,⟨(R u112 (R u79 Z2431 79) 112),(R Z6900 u64 64),(R u112 (R u79 Z2431 79) 112),(R u112 (R u79 Z2431 79) 112)⟩,⟨Z3357,(R Z7442 u80 80),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3422,(R Z7486 u80 80),(R u1 Z13 1)⟩,⟨Z943,Z4590,Z943,Z943⟩,⟨Z1712,(R Z5938 u110 110),Z1712,Z1712⟩,⟨(R u114 Z2601 114),(R Z6944 u80 80),(R u114 Z2601 114),(R u114 Z2601 114)⟩⟩,⟨⟨(R u68 Z174 68),Z3639,Z7665,(R u68 Z174 68)⟩,⟨Z1107,(R (R (R Z5314 u32 32) u90 90) u96 96),Z1107,Z1107⟩,⟨Z1942,Z6225,Z1942,Z1942⟩,⟨Z2753,Z7055,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z404 1),Z3835,(R Z7796 u64 64),(R u1 Z404 1)⟩,⟨Z1231,(R Z5507 u124 124),Z1231,Z1231⟩,⟨Z2137,Z6496,Z2137,Z2137⟩,⟨(R u57 Z2922 57),(R Z7162 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4364,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1410,(R (R Z5649 u32 32) u96 96),Z1410,Z1410⟩,⟨(R Z2268 u48 48),Z6750,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3183,(R Z7319 u64 64),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3489,Z7533,(R u65 Z32 65)⟩,⟨(R u4 Z978 4),(R Z4724 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1782,Z6017,Z1782,Z1782⟩,⟨Z2648,Z6980,Z2648,Z2648⟩⟩,⟨⟨Z225,Z3696,Z7691,Z225⟩,⟨Z1126,(R (R (R Z5347 u32 32) u90 90) u96 96),Z1126,Z1126⟩,⟨(R Z1975 u110 110),(R Z6301 u80 80),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2789 117),Z7082,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z473 78),Z3875,(R Z7827 u110 110),(R u78 Z473 78)⟩,⟨(R Z1282 u90 90),(R Z5556 u124 124),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2178,(R Z6553 u110 110),Z2178,Z2178⟩,⟨Z2946,(R Z7197 u80 80),Z2946,Z2946⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),(R (R Z4435 u32 32) u96 96),(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨Z1474,(R (R Z5722 u103 103) u124 124),Z1474,Z1474⟩,⟨Z2313,Z6819,Z2313,Z2313⟩,⟨Z3243,(R Z7402 u80 80),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3546,Z7580,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z5122 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1831 4),(R Z6085 u110 110),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2690 u50 50),Z7010,(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨Z291,Z3738,Z7712,Z291⟩,⟨Z1160,(R (R Z5418 u32 32) u96 96),Z1160,Z1160⟩,⟨Z2046,Z6369,Z2046,Z2046⟩,⟨(R u117 Z2845 117),Z7108,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z546,Z4142,Z546,Z546⟩,⟨Z1352,(R (R (R Z5598 u32 32) u96 96) u103 103),Z1352,Z1352⟩,⟨Z2202,Z6633,Z2202,Z2202⟩,⟨(R u57 Z3011 57),Z7220,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4463 u32 32) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1518,Z5781,Z1518,Z1518⟩,⟨(R (R Z2371 u14 14) u48 48),(R Z6862 u64 64),(R (R Z2371 u14 14) u48 48),(R (R Z2371 u14 14) u48 48)⟩,⟨Z3319,(R (R Z7430 u80 80) u110 110),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3586,(R Z7632 u64 64),(R u4 Z157 4)⟩,⟨(R u117 Z1065 117),(R (R Z5237 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1871,Z6149,Z1871,Z1871⟩,⟨(R u53 Z2728 53),(R (R Z7033 u64 64) u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3795,(R Z7737 u110 110),(R u4 Z347 4)⟩,⟨Z1181,(R Z5451 u124 124),Z1181,Z1181⟩,⟨(R u57 Z2095 57),(R Z6448 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2902,(R Z7127 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4261 u32 32) u90 90) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1381,(R (R Z5620 u32 32) u96 96),Z1381,Z1381⟩,⟨Z2237,(R Z6716 u80 80),Z2237,Z2237⟩,⟨(R Z3075 u64 64),(R Z7247 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z864,(R Z4518 u103 103),Z864,Z864⟩,⟨Z1594,(R Z5836 u124 124),Z1594,Z1594⟩,⟨(R u79 Z2440 79),Z6905,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3375,(R (R Z7452 u64 64) u80 80),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3428,(R Z7500 u64 64),(R u65 Z20 65)⟩,⟨Z954,(R Z4610 u124 124),Z954,Z954⟩,⟨(R Z1738 u50 50),Z5961,(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R u114 (R Z2607 u113 113) 114),Z6957,(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩⟩,⟨⟨(R u1 Z181 1),Z3645,(R Z7674 u110 110),(R u1 Z181 1)⟩,⟨Z1114,(R (R (R Z5327 u32 32) u90 90) u96 96),Z1114,Z1114⟩,⟨Z1948,Z6245,Z1948,Z1948⟩,⟨(R u53 Z2761 53),(R Z7069 u80 80),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3841,(R Z7802 u64 64),(R u65 Z421 65)⟩,⟨Z1235,(R (R Z5512 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2147,Z6509,Z2147,Z2147⟩,⟨(R u57 Z2929 57),Z7176,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z4372 u32 32) u96 96),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),(R Z5655 u103 103),(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,⟨(R u112 Z2275 112),(R Z6781 u80 80),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3205 u110 110),Z7347,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3496,Z7546,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z986 4),(R (R (R Z5075 u32 32) u90 90) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1791,Z6033,Z1791,Z1791⟩,⟨(R Z2660 u113 113),Z6985,(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨Z251,Z3719,Z7695,Z251⟩,⟨Z1130,(R (R (R Z5351 u32 32) u90 90) u96 96),Z1130,Z1130⟩,⟨Z1984,(R Z6321 u80 80),Z1984,Z1984⟩,⟨(R u53 Z2809 53),Z7089,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z514 u15 15),Z3879,(R Z7832 u64 64),(R Z514 u15 15)⟩,⟨Z1305,Z5583,Z1305,Z1305⟩,⟨(R Z2185 u110 110),(R Z6567 u64 64),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u57 Z2952 57),(R (R Z7201 u64 64) u80 80),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4449 u32 32) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1481,(R (R Z5729 u103 103) u124 124),Z1481,Z1481⟩,⟨Z2320,(R Z6828 u64 64),Z2320,Z2320⟩,⟨Z3247,(R (R Z7410 u64 64) u80 80),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3563,Z7588,(R u4 Z144 4)⟩,⟨(R u53 Z1027 53),(R (R Z5126 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1837 4),Z6101,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2698,Z7017,Z2698,Z2698⟩⟩,⟨⟨(R Z306 u15 15),Z3749,(R Z7719 u110 110),(R Z306 u15 15)⟩,⟨Z1164,Z5430,Z1164,Z1164⟩,⟨(R Z2055 u48 48),(R Z6385 u110 110),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2878,(R Z7114 u110 110),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z555 4),Z4182,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1365,(R (R (R Z5604 u32 32) u96 96) u103 103),Z1365,Z1365⟩,⟨Z2215,(R Z6652 u64 64),Z2215,Z2215⟩,⟨(R u57 Z3015 57),Z7232,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R Z4467 u32 32) u96 96),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5793 u124 124),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2412,(R Z6886 u80 80),Z2412,Z2412⟩,⟨Z3327,(R Z7434 u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3593,(R Z7639 u110 110),(R u68 Z162 68)⟩,⟨Z1076,(R (R Z5243 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u117 Z1903 117),Z6169,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2735 53),(R Z7038 u80 80),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3801,(R Z7753 u64 64),(R u68 Z361 68)⟩,⟨Z1198,(R Z5459 u103 103),Z1198,Z1198⟩,⟨(R u57 Z2102 57),Z6461,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2906,(R Z7136 u64 64),Z2906,Z2906⟩⟩,⟨⟨Z619,(R Z4274 u90 90),Z619,Z619⟩,⟨Z1388,(R (R Z5624 u32 32) u96 96),Z1388,Z1388⟩,⟨Z2241,Z6728,Z2241,Z2241⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7264 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z888 u50 50),(R Z4550 u103 103),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u79 Z1598 79),Z5874,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u112 Z2486 112),Z6914,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3382,(R Z7468 u80 80),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3445,Z7510,(R u65 Z24 65)⟩,⟨Z964,Z4634,Z964,Z964⟩,⟨(R u114 Z1750 114),Z5977,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u114 (R Z2611 u113 113) 114),Z6965,(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩⟩,⟨⟨(R u65 Z206 65),Z3675,(R Z7681 u64 64),(R u65 Z206 65)⟩,⟨Z1118,(R Z5332 u90 90),Z1118,Z1118⟩,⟨Z1957,Z6261,Z1957,Z1957⟩,⟨(R u117 Z2781 117),(R Z7073 u80 80),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3860,(R (R Z7814 u64 64) u110 110),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),(R (R (R Z5518 u32 32) u96 96) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2157,Z6521,Z2157,Z2157⟩,⟨(R u121 Z2934 121),(R Z7189 u80 80),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4422 u32 32) u96 96),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1447,Z5682,Z1447,Z1447⟩,⟨Z2295,(R (R Z6789 u80 80) u110 110),Z2295,Z2295⟩,⟨(R Z3209 u110 110),Z7351,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3503,(R (R Z7563 u64 64) u110 110),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z5089 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1815,Z6049,Z1815,Z1815⟩,⟨(R Z2665 u113 113),Z6990,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R u78 Z263 78),Z3726,(R Z7701 u110 110),(R u78 Z263 78)⟩,⟨Z1135,(R Z5361 u90 90),Z1135,Z1135⟩,⟨Z2000,(R Z6337 u80 80),Z2000,Z2000⟩,⟨(R u53 Z2819 53),Z7095,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u79 Z525 79),Z3883,(R (R Z7839 u64 64) u110 110),(R u79 Z525 79)⟩,⟨Z1312,(R (R Z5588 u32 32) u96 96),Z1312,Z1312⟩,⟨Z2189,Z6581,Z2189,Z2189⟩,⟨(R u121 Z2978 121),Z7207,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4454 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1496,(R Z5749 u103 103),Z1496,Z1496⟩,⟨(R Z2345 u110 110),Z6832,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3261,(R Z7417 u80 80),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3570,(R Z7604 u64 64),(R u4 Z148 4)⟩,⟨(R u53 Z1041 53),Z5183,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1853 68),Z6117,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2717 u124 124),(R Z7021 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R Z330 u103 103),Z3756,(R Z7723 u110 110),(R Z330 u103 103)⟩,⟨Z1169,(R (R Z5434 u32 32) u96 96),Z1169,Z1169⟩,⟨(R u112 Z2070 112),Z6405,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2891,Z7119,Z2891,Z2891⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4202 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1370,(R (R Z5608 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2221,Z6677,Z2221,Z2221⟩,⟨(R u121 Z3039 121),Z7239,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4481,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1568,Z5810,Z1568,Z1568⟩,⟨(R (R Z2423 u15 15) u48 48),Z6893,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3351,(R Z7438 u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3606,(R Z7648 u110 110),(R u68 Z166 68)⟩,⟨Z1093,(R Z5260 u103 103),Z1093,Z1093⟩,⟨(R u117 Z1917 117),Z6185,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2740 117),Z7042,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3808,(R Z7764 u110 110),(R u68 Z373 68)⟩,⟨Z1211,Z5480,Z1211,Z1211⟩,⟨(R u121 Z2119 121),Z6473,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2910,(R Z7144 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z4303 u90 90) u124 124),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1392,(R (R Z5630 u32 32) u96 96),Z1392,Z1392⟩,⟨Z2252,Z6736,Z2252,Z2252⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7280,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z911 u90 90),Z4572,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u1 Z1663 1),(R Z5894 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u112 (R (R Z2503 u80 80) u110 110) 112),(R Z6932 u80 80),(R u112 (R (R Z2503 u80 80) u110 110) 112),(R u112 (R (R Z2503 u80 80) u110 110) 112)⟩,⟨Z3388,(R (R Z7475 u80 80) u110 110),Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3417,(R (R Z7482 u64 64) u80 80),(R u1 Z9 1)⟩,⟨Z938,Z4584,Z938,Z938⟩,⟨(R u65 Z1700 65),Z5914,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6939 u80 80),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z171 68),Z3633,(R Z7659 u64 64),(R u68 Z171 68)⟩,⟨Z1103,(R Z5289 u124 124),Z1103,Z1103⟩,⟨Z1937,Z6205,Z1937,Z1937⟩,⟨(R u117 Z2750 117),Z7051,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3829,(R Z7786 u64 64),(R u1 Z398 1)⟩,⟨Z1224,Z5502,Z1224,Z1224⟩,⟨(R u121 Z2128 121),(R Z6491 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2918 57),Z7156,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4320 u32 32) u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1403,(R (R Z5646 u32 32) u96 96),Z1403,Z1403⟩,⟨(R Z2265 u48 48),Z6746,(R Z2265 u48 48),(R Z2265 u48 48)⟩,⟨(R Z3180 u64 64),(R Z7295 u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3472,Z7525,(R u65 Z29 65)⟩,⟨Z970,Z4714,Z970,Z970⟩,⟨Z1771,Z5997,Z1771,Z1771⟩,⟨Z2639,Z6974,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z214 65),Z3690,Z7688,(R u65 Z214 65)⟩,⟨Z1123,(R (R (R Z5342 u32 32) u90 90) u96 96),Z1123,Z1123⟩,⟨(R Z1971 u110 110),(R Z6289 u64 64),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 (R u114 Z2786 114) 117),(R Z7079 u80 80),(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R Z462 u14 14),Z3868,Z7821,(R Z462 u14 14)⟩,⟨(R u121 Z1277 121),(R (R Z5539 u103 103) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2171,Z6541,Z2171,Z2171⟩,⟨(R u121 Z2941 121),(R Z7194 u80 80),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),(R (R Z4432 u32 32) u96 96),(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨Z1471,(R Z5709 u103 103),Z1471,Z1471⟩,⟨Z2304,Z6807,Z2304,Z2304⟩,⟨(R Z3235 u64 64),(R Z7399 u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3534,(R Z7577 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z5117 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1825 4),Z6073,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2683,(R Z7005 u110 110),Z2683,Z2683⟩⟩,⟨⟨(R u78 Z274 78),Z3733,Z7707,(R u78 Z274 78)⟩,⟨Z1151,(R Z5386 u90 90),Z1151,Z1151⟩,⟨Z2036,Z6357,Z2036,Z2036⟩,⟨(R u117 Z2834 117),(R Z7103 u110 110),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z535,Z3958,(R (R Z7845 u64 64) u110 110),Z535⟩,⟨Z1346,(R (R (R Z5595 u32 32) u96 96) u124 124),Z1346,Z1346⟩,⟨Z2195,Z6617,Z2195,Z2195⟩,⟨(R u57 Z3002 57),Z7215,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),(R (R (R Z4460 u32 32) u96 96) u124 124),(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨Z1505,Z5760,Z1505,Z1505⟩,⟨Z2356,(R Z6838 u64 64),Z2356,Z2356⟩,⟨(R u112 Z3304 112),(R Z7426 u80 80),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3579,(R Z7622 u64 64),(R u4 Z154 4)⟩,⟨(R u117 Z1059 117),(R (R Z5222 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1862 68),Z6137,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2725 53),Z7028,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3789,(R Z7728 u110 110),(R u4 Z341 4)⟩,⟨Z1178,(R (R Z5441 u32 32) u96 96),Z1178,Z1178⟩,⟨Z2083,Z6425,Z2083,Z2083⟩,⟨Z2899,(R Z7124 u110 110),Z2899,Z2899⟩⟩,⟨⟨(R u68 Z581 68),Z4238,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1377,(R (R Z5615 u32 32) u96 96),Z1377,Z1377⟩,⟨Z2233,Z6701,Z2233,Z2233⟩,⟨Z3072,(R Z7244 u110 110),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z851 65),Z4506,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u79 Z1591 79),(R Z5829 u124 124),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u112 Z2433 112),(R Z6902 u80 80),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3359,(R (R Z7443 u64 64) u80 80),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3424,(R (R Z7487 u64 64) u80 80),(R u1 Z14 1)⟩,⟨Z948,Z4602,Z948,Z948⟩,⟨Z1734,Z5946,Z1734,Z1734⟩,⟨(R u114 Z2602 114),(R (R Z6945 u64 64) u80 80),(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨Z175,Z3641,(R Z7666 u64 64),Z175⟩,⟨Z1108,(R Z5315 u90 90),Z1108,Z1108⟩,⟨Z1944,(R Z6233 u80 80),Z1944,Z1944⟩,⟨(R u53 Z2755 53),Z7056,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z405 1),Z3837,Z7797,(R u1 Z405 1)⟩,⟨(R Z1232 u96 96),(R (R Z5509 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2140,Z6497,Z2140,Z2140⟩,⟨(R u57 Z2926 57),(R Z7168 u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4369 u32 32) u96 96),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1415 u32 32),(R (R (R Z5650 u32 32) u96 96) u124 124),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u112 Z2269 112),Z6753,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3184 u64 64),(R Z7342 u64 64),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3491,(R Z7535 u110 110),(R u65 Z33 65)⟩,⟨(R u4 Z980 4),Z4730,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1787,Z6021,Z1787,Z1787⟩,⟨Z2649,(R Z6981 u64 64),Z2649,Z2649⟩⟩,⟨⟨Z228,Z3707,Z7692,Z228⟩,⟨Z1127,(R (R (R Z5348 u32 32) u90 90) u96 96),Z1127,Z1127⟩,⟨(R Z1976 u110 110),(R Z6305 u80 80),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2806,Z7083,Z2806,Z2806⟩⟩,⟨⟨(R u78 Z479 78),Z3876,(R (R Z7829 u64 64) u110 110),(R u78 Z479 78)⟩,⟨Z1299,Z5558,Z1299,Z1299⟩,⟨Z2182,Z6557,Z2182,Z2182⟩,⟨(R u57 Z2947 57),(R (R Z7198 u80 80) u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4436 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1475,(R Z5723 u103 103),Z1475,Z1475⟩,⟨Z2316,Z6821,Z2316,Z2316⟩,⟨Z3244,(R Z7404 u80 80),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3547,(R Z7584 u110 110),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z5123 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1833 4),Z6093,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u114 Z2693 114),Z7013,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R Z302 u15 15),Z3739,Z7713,(R Z302 u15 15)⟩,⟨Z1161,(R Z5420 u103 103),Z1161,Z1161⟩,⟨(R Z2051 u48 48),Z6373,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u117 Z2847 117),Z7110,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4150,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1358,(R (R (R Z5599 u32 32) u96 96) u103 103),Z1358,Z1358⟩,⟨Z2207,(R Z6637 u110 110),Z2207,Z2207⟩,⟨(R u57 Z3012 57),Z7224,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z4464 u32 32) u96 96),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u78 Z1534 78),Z5785,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R (R Z2372 u14 14) u48 48),(R Z6873 u64 64),(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,⟨Z3321,(R Z7431 u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3587,Z7633,(R u4 Z158 4)⟩,⟨(R u117 Z1067 117),(R (R Z5238 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1874 53),Z6157,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2729 53),Z7034,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3797,(R Z7740 u64 64),(R u4 Z351 4)⟩,⟨Z1182,Z5453,Z1182,Z1182⟩,⟨(R u57 Z2097 57),Z6449,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2903,Z7129,Z2903,Z2903⟩⟩,⟨⟨(R Z595 u80 80),(R (R (R Z4262 u32 32) u90 90) u96 96),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1384,(R (R Z5621 u32 32) u96 96),Z1384,Z1384⟩,⟨Z2238,Z6719,Z2238,Z2238⟩,⟨Z3076,Z7248,Z3076,Z3076⟩⟩,⟨⟨Z869,(R Z4522 u103 103),Z869,Z869⟩,⟨(R u79 Z1595 79),Z5837,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u79 Z2443 79),Z6906,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3376,(R Z7455 u80 80),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3430,Z7501,(R u65 Z21 65)⟩,⟨Z956,Z4614,Z956,Z956⟩,⟨Z1743,Z5965,Z1743,Z1743⟩,⟨(R u114 (R Z2608 u113 113) 114),(R Z6958 u64 64),(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩⟩,⟨⟨(R u1 Z182 1),Z3647,Z7675,(R u1 Z182 1)⟩,⟨Z1115,(R Z5328 u90 90),Z1115,Z1115⟩,⟨Z1950,Z6249,Z1950,Z1950⟩,⟨(R u53 Z2762 53),(R Z7070 u80 80),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3854,Z7805,(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),(R (R Z5513 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2149,Z6513,Z2149,Z2149⟩,⟨(R u121 Z2930 121),Z7177,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u79 Z640 79),Z4374,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),(R Z5661 u103 103),(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨(R u112 Z2279 112),(R Z6782 u80 80),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3206,Z7348,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3498,(R Z7551 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z987 4),(R Z5076 u90 90),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1805,Z6037,Z1805,Z1805⟩,⟨(R Z2661 u113 113),Z6986,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R Z254 u14 14),Z3721,(R Z7696 u64 64),(R Z254 u14 14)⟩,⟨Z1131,(R Z5358 u90 90),Z1131,Z1131⟩,⟨Z1986,(R Z6325 u80 80),Z1986,Z1986⟩,⟨(R u53 Z2810 53),(R Z7091 u110 110),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3880,Z7834,(R Z515 u15 15)⟩,⟨Z1308,(R Z5584 u124 124),Z1308,Z1308⟩,⟨Z2186,(R Z6568 u64 64),Z2186,Z2186⟩,⟨(R u57 Z2953 57),Z7203,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4450 u32 32) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1485,(R Z5730 u103 103),Z1485,Z1485⟩,⟨Z2321,Z6829,Z2321,Z2321⟩,⟨Z3258,(R Z7411 u80 80),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3564,(R Z7593 u110 110),(R u4 Z145 4)⟩,⟨(R u53 Z1032 53),(R Z5144 u103 103),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1838 4),Z6105,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2699,(R Z7018 u110 110),Z2699,Z2699⟩⟩,⟨⟨(R u79 Z309 79),Z3750,Z7720,(R u79 Z309 79)⟩,⟨Z1165,(R (R Z5431 u32 32) u96 96),Z1165,Z1165⟩,⟨(R Z2056 u48 48),Z6393,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R Z2880 u64 64),Z7115,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4196,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1367,(R (R (R (R Z5605 u32 32) u96 96) u103 103) u124 124),Z1367,Z1367⟩,⟨Z2216,(R Z6657 u110 110),Z2216,Z2216⟩,⟨(R u121 Z3036 121),Z7236,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),(R (R Z4468 u32 32) u96 96),(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨Z1553,Z5794,Z1553,Z1553⟩,⟨Z2413,Z6887,Z2413,Z2413⟩,⟨Z3331,(R Z7435 u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3594,Z7641,(R u68 Z163 68)⟩,⟨Z1087,(R (R (R Z5244 u32 32) u96 96) u124 124),Z1087,Z1087⟩,⟨(R u117 Z1905 117),(R Z6173 u80 80),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2736 53),Z7039,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3803,(R Z7755 u110 110),(R u68 Z366 68)⟩,⟨(R Z1203 u32 32),(R (R Z5461 u103 103) u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2112 121),Z6465,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2907,Z7139,Z2907,Z2907⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4275 u90 90),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1389,(R (R Z5627 u32 32) u96 96),Z1389,Z1389⟩,⟨Z2242,(R Z6730 u64 64),Z2242,Z2242⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7266,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z890 u50 50),Z4554,(R Z890 u50 50),(R Z890 u50 50)⟩,⟨(R u79 Z1599 79),Z5878,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u112 Z2488 112),(R Z6916 u64 64),(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3384,(R Z7471 u80 80),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3446,(R Z7511 u64 64),(R u65 Z25 65)⟩,⟨Z966,Z4636,Z966,Z966⟩,⟨(R u114 Z1752 114),Z5981,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2613,(R Z6967 u110 110),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z207 65),Z3683,(R Z7682 u110 110),(R u65 Z207 65)⟩,⟨Z1119,(R Z5336 u90 90),Z1119,Z1119⟩,⟨Z1962,Z6265,Z1962,Z1962⟩,⟨(R u117 Z2782 117),(R Z7075 u80 80),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3861,(R Z7817 u64 64),(R u65 Z430 65)⟩,⟨(R u57 Z1250 57),(R (R Z5519 u32 32) u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2159,Z6525,Z2159,Z2159⟩,⟨(R u121 Z2935 121),(R Z7190 u80 80),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4424 u32 32) u96 96),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1450,(R Z5684 u124 124),Z1450,Z1450⟩,⟨Z2296,(R (R Z6792 u64 64) u80 80),Z2296,Z2296⟩,⟨Z3211,(R Z7352 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3505,Z7567,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z5102 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1816 u103 103),Z6053,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2666,(R Z6991 u64 64),Z2666,Z2666⟩⟩,⟨⟨Z264,Z3727,Z7702,Z264⟩,⟨Z1137,(R (R Z5371 u90 90) u103 103),Z1137,Z1137⟩,⟨Z2001,(R Z6341 u80 80),Z2001,Z2001⟩,⟨(R u53 Z2820 53),Z7096,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u79 Z526 79),Z3884,Z7840,(R u79 Z526 79)⟩,⟨Z1313,(R (R Z5589 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2190,Z6593,Z2190,Z2190⟩,⟨(R u121 (R u114 Z2980 114) 121),Z7209,(R u121 (R u114 Z2980 114) 121),(R u121 (R u114 Z2980 114) 121)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4456 u32 32) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1497,(R (R Z5750 u103 103) u124 124),Z1497,Z1497⟩,⟨(R Z2346 u110 110),Z6833,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3263,(R Z7421 u80 80),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3572,Z7612,(R u4 Z150 4)⟩,⟨(R u53 Z1043 53),(R (R (R Z5195 u32 32) u90 90) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1854 68),Z6121,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2721 53),(R Z7023 u110 110),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z334,Z3763,Z7724,Z334⟩,⟨Z1172,(R (R Z5435 u32 32) u96 96),Z1172,Z1172⟩,⟨(R u112 Z2071 112),Z6409,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2893,Z7120,Z2893,Z2893⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4203 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1372,(R (R Z5609 u32 32) u96 96),Z1372,Z1372⟩,⟨Z2222,Z6681,Z2222,Z2222⟩,⟨(R u121 Z3040 121),Z7240,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4482,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1571,Z5812,Z1571,Z1571⟩,⟨(R (R Z2426 u15 15) u48 48),Z6895,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3352,(R Z7439 u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3611,Z7650,(R u68 Z167 68)⟩,⟨Z1096,(R Z5263 u103 103),Z1096,Z1096⟩,⟨(R Z1919 u103 103),Z6189,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2741 117),Z7043,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3823,(R (R Z7765 u64 64) u110 110),(R u68 Z379 68)⟩,⟨Z1212,Z5483,Z1212,Z1212⟩,⟨(R u121 Z2121 121),(R Z6477 u110 110),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2911,Z7146,Z2911,Z2911⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z4308 u90 90),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1393,(R (R Z5631 u32 32) u96 96),Z1393,Z1393⟩,⟨Z2256,Z6737,Z2256,Z2256⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7281,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z917,Z4574,Z917,Z917⟩,⟨(R u65 Z1689 65),Z5898,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u112 (R (R Z2504 u80 80) u110 110) 112),(R Z6934 u80 80),(R u112 (R (R Z2504 u80 80) u110 110) 112),(R u112 (R (R Z2504 u80 80) u110 110) 112)⟩,⟨Z3390,(R Z7476 u80 80),Z3390,Z3390⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37650 ok37650)
