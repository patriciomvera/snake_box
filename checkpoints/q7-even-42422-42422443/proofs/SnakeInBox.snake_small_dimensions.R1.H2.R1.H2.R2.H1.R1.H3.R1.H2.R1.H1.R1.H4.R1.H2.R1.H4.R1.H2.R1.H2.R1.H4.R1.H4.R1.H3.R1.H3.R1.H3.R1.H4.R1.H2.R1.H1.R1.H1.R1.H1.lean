import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s36137 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195173) (lf 1044959919260631078) (lf 90117)) (node (lf 127005338443943) (lf 95666571755566) (lf 7305793440084505690132) (lf 127005338443943)) (node (lf 51132727140421) (lf 1008926169741606940) (lf 51132727140421) (lf 51132727140421)) (node (lf 128108608413863) (lf 1144016568389681206) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7379454317793767374980) (lf 3457359) (lf 1130525566756962392) (lf 7379454317793767374980)) (node (lf 34637904994343) (lf 139646903238710) (lf 8191183115727181119514) (lf 34637904994343)) (node (lf 14832787653) (lf 139650460008506) (lf 14832787653) (lf 14832787653)) (node (lf 16980484325) (lf 1008926169741606990) (lf 16980484325) (lf 16980484325))) (node (node (lf 12013707411) (lf 3539325) (lf 76969975087116) (lf 12013707411)) (node (lf 1515577) (lf 1144031962157006934) (lf 936838887815757860) (lf 1515577)) (node (lf 52233044189211) (lf 1135001672419295276) (lf 52233044189211) (lf 52233044189211)) (node (lf 2040053) (lf 1022399588314824718) (lf 2040053) (lf 2040053))) (node (node (lf 51129237069845) (lf 1089590) (lf 828740400922951694) (lf 51129237069845)) (node (lf 13356277955) (lf 1035922479140667420) (lf 990895278289043516) (lf 13356277955)) (node (lf 6510338141) (lf 9371864819434403758126) (lf 6510338141) (lf 6510338141)) (node (lf 2089087) (lf 1022431474957811738) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597579) (lf 3408175) (lf 846777891659677752) (lf 1597579)) (node (lf 7046832169) (lf 1116988373152940037) (lf 738672806421889046) (lf 7046832169)) (node (lf 121509793800333) (lf 1144052852273938460) (lf 121509793800333) (lf 121509793800333)) (node (lf 15638257833) (lf 1144050653250650166) (lf 15638257833) (lf 15638257833))) (node (node (lf 24740957888523) (lf 3359067) (lf 666609713886167052) (lf 24740957888523)) (node (lf 11215841098488869093392) (lf 1035930177937129530) (lf 8191345245313766752282) (lf 11215841098488869093392)) (node (lf 1761367) (lf 119861129461846) (lf 1761367) (lf 1761367)) (node (lf 17114718439) (lf 9298167937122211463254) (lf 17114718439) (lf 17114718439))) (node (node (lf 1237015) (lf 1089564) (lf 972854491232059404) (lf 1237015)) (node (lf 1116994424494424216) (lf 1035951068658057312) (lf 8560118003799113007142) (lf 1116994424494424216)) (node (lf 9224362949183415074970) (lf 9371864818334892130348) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 7986798679) (lf 990869989991612430) (lf 7986798679) (lf 7986798679))) (node (node (lf 85837127663781805736230924) (lf 16644104312) (lf 8117504219226196017166) (lf 85837127663781805736230924)) (node (lf 47834058006599) (lf 1144009971319816220) (lf 999920069864292414) (lf 47834058006599)) (node (lf 6510288929) (lf 981883680853508148) (lf 6510288929) (lf 6510288929)) (node (lf 3195139) (lf 124805307678752) (lf 3195139) (lf 3195139)))) (node (node (node (lf 319495) (lf 3522871) (lf 1022435875286089788) (lf 319495)) (node (lf 90067113590792198824411146) (lf 981883683739484212) (lf 882787994900611094) (lf 90067113590792198824411146)) (node (lf 100949364644899552838074382) (lf 11677581358) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 909387) (lf 8412724206189379584058) (lf 909387) (lf 909387))) (node (node (lf 9961593089371192508422) (lf 3359079) (lf 6051225687487578062860) (lf 9961593089371192508422)) (node (lf 33538661720085) (lf 1117004865827602437) (lf 8117396142730743578656) (lf 33538661720085)) (node (lf 118211661586583) (lf 138553766936676) (lf 118211661586583) (lf 118211661586583)) (node (lf 974931) (lf 9298194964217533874272) (lf 974931) (lf 974931))) (node (node (lf 5972893717) (lf 112155286536197) (lf 666610814337318926) (lf 5972893717)) (node (lf 1548349) (lf 1144040758115811430) (lf 103358254252080) (lf 1548349)) (node (lf 14832853197) (lf 9298185928430976794668) (lf 14832853197) (lf 14832853197)) (node (lf 136905775456473) (lf 1022438071625023508) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12013838499) (lf 837764092583575557) (lf 6789122476433113088020) (lf 12013838499)) (node (lf 7047028807) (lf 123151745204252) (lf 7047028807) (lf 7047028807)) (node (lf 1013431976446263456) (lf 8486421107193269551156) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3260685) (lf 846766896543399972) (lf 3260685) (lf 3260685)))) (node (node (node (lf 79791760605869320014184452) (lf 3195205) (lf 1022439174357893188) (lf 79791760605869320014184452)) (node (lf 33538124849165) (lf 117656670355510) (lf 7969714100451206758426) (lf 33538124849165)) (node (lf 1728595) (lf 12482723894) (lf 1728595) (lf 1728595)) (node (lf 1859755) (lf 9150566957436944203852) (lf 1859755) (lf 1859755))) (node (node (lf 5436088337) (lf 3359091) (lf 8117288045344570212364) (lf 5436088337)) (node (lf 103915996881045) (lf 138546787237893) (lf 6936723459416915230756) (lf 103915996881045)) (node (lf 12691900403601495359512) (lf 9297942734051098345516) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2056419) (lf 1022407284762116108) (lf 2056419) (lf 2056419))) (node (node (lf 50029725442059) (lf 126452897726492) (lf 720654009865863182) (lf 50029725442059)) (node (lf 16980091061) (lf 14630469660) (lf 882806686598283320) (lf 16980091061)) (node (lf 69825364451407) (lf 1026916379263418414) (lf 69825364451407) (lf 69825364451407)) (node (lf 1007707) (lf 1022431474689376278) (lf 1007707) (lf 1007707))) (node (node (lf 99517413531813) (lf 1026915281966759980) (lf 990873288056373268) (lf 99517413531813)) (node (lf 15638143177) (lf 1135019264605519900) (lf 15638143177) (lf 15638143177)) (node (lf 130307766132933) (lf 9298167918430513791028) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227927) (lf 1022418281623388198) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 286731) (lf 3326245) (lf 138001326243888) (lf 286731)) (node (lf 1035920284480454790) (lf 918829990421299246) (lf 8117504222524730900500) (lf 1035920284480454790)) (node (lf 100344827939109294114947140) (lf 1144034160575987740) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9076870067985174806694) (lf 1144026463994478646) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812062219) (lf 3244369) (lf 5460875833932270125068) (lf 1812062219)) (node (lf 91277957943850287122169894) (lf 102263507501114) (lf 7969840201240773361690) (lf 91277957943850287122169894)) (node (lf 16443449541) (lf 123158993305676) (lf 16443449541) (lf 16443449541)) (node (lf 16980484269) (lf 1144034160575987790) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161207443) (lf 3441023) (lf 6936804511016068513804) (lf 14161207443)) (node (lf 66524279136281) (lf 1026940568519524357) (lf 7674728330355460833316) (lf 66524279136281)) (node (lf 104576584825608357357961242) (lf 7896044227642150830124) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980549813) (lf 1022408384407977998) (lf 16980549813) (lf 16980549813))) (node (node (lf 18143888187405) (lf 13690830853) (lf 8191183109130111352846) (lf 18143888187405)) (node (lf 1613893) (lf 810743593928343580) (lf 8191246184813662093372) (lf 1613893)) (node (lf 53332690018337) (lf 9298140893534214635566) (lf 53332690018337) (lf 53332690018337)) (node (lf 140204310388959) (lf 1022439171539320858) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 7158066364012550996100) (lf 3211569) (lf 1130512370469748792) (lf 7158066364012550996100)) (node (lf 15637749927) (lf 1135002772669693998) (lf 8560036930209727168534) (lf 15637749927)) (node (lf 8707800064226900869260) (lf 102266124582956) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15638241481) (lf 8265060181606887161914) (lf 15638241481) (lf 15638241481))) (node (node (lf 81000834017446539126980612) (lf 3490139) (lf 7674512144379207122956) (lf 81000834017446539126980612)) (node (lf 3691421747) (lf 1135009369739460666) (lf 738678303040503840) (lf 3691421747)) (node (lf 52232641470535) (lf 139652339056726) (lf 52232641470535) (lf 52232641470535)) (node (lf 15906709713) (lf 8412724223781565628506) (lf 15906709713) (lf 15906709713))) (node (node (lf 84023517546404981246148614) (lf 94567060045852) (lf 8117459182130410602508) (lf 84023517546404981246148614)) (node (lf 94905178124558541550665770) (lf 1035953267547095140) (lf 891803990382592038) (lf 94905178124558541550665770)) (node (lf 68725987057755) (lf 1135001672419491884) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712130791) (lf 1022399588717477908) (lf 16712130791) (lf 16712130791))) (node (node (lf 1297054836503805968) (lf 16912539772) (lf 8117243013746342936596) (lf 1297054836503805968)) (node (lf 98531217785703672605851654) (lf 963869282075574300) (lf 8191291225207982391364) (lf 98531217785703672605851654)) (node (lf 123710025212065) (lf 1144013269854765108) (lf 123710025212065) (lf 123710025212065)) (node (lf 3482023) (lf 1022431475360464928) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1368199) (lf 3277113) (lf 999902478013808700) (lf 1368199)) (node (lf 11611234443) (lf 1026919680013271092) (lf 999881586957074454) (lf 11611234443)) (node (lf 101553310987325458780586000) (lf 125356003328046) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 614443) (lf 9371972912422530613306) (lf 614443) (lf 614443))) (node (node (lf 783705509597364358) (lf 3178857) (lf 6936669403027247153164) (lf 783705509597364358)) (node (lf 93091568007182266614972436) (lf 1144026463994478597) (lf 882793492458749984) (lf 93091568007182266614972436)) (node (lf 9076798002144061571270) (lf 139653412798566) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 811059) (lf 9371981942711529554020) (lf 811059) (lf 811059))) (node (node (lf 10268893333) (lf 9060335644) (lf 6936651389728249266190) (lf 10268893333)) (node (lf 33539064438813) (lf 1135043454599921784) (lf 107756703432752) (lf 33539064438813)) (node (lf 16980386013) (lf 9372062976718496792620) (lf 16980386013) (lf 16980386013)) (node (lf 136905641238713) (lf 1022405086409916438) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1351717) (lf 918828890909671468) (lf 7969714097152671875092) (lf 1351717)) (node (lf 5973352521) (lf 963872580610506780) (lf 5973352521) (lf 5973352521)) (node (lf 811075) (lf 1008905279020580916) (lf 811075) (lf 811075)) (node (lf 3244303) (lf 137999715647524) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1384583) (lf 3342661) (lf 1022438074980466758) (lf 1384583)) (node (lf 103915460059301) (lf 123151745204229) (lf 747682204699901978) (lf 103915460059301)) (node (lf 1761491) (lf 15033172022) (lf 1761491) (lf 1761491)) (node (lf 9224444023323630321834) (lf 9298167931624653324364) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14026940559) (lf 3539315) (lf 6789140486433576091660) (lf 14026940559)) (node (lf 9002839869819446395028) (lf 139646903238734) (lf 90164114620452) (lf 9002839869819446395028)) (node (lf 16711885015) (lf 7527082324569524437036) (lf 16711885015) (lf 16711885015)) (node (lf 1859763) (lf 846753702403866636) (lf 1859763) (lf 1859763))) (node (node (lf 120409073868939) (lf 138547391594524) (lf 738668408375377934) (lf 120409073868939)) (node (lf 69823216705591) (lf 16643981340) (lf 990893079265787960) (lf 69823216705591)) (node (lf 140202833862875) (lf 1144009971319881774) (lf 140202833862875) (lf 140202833862875)) (node (lf 2056411) (lf 1130525562327777302) (lf 2056411) (lf 2056411))) (node (node (lf 6641602578041397330052) (lf 1116987274514333740) (lf 8117396136133673811988) (lf 6641602578041397330052)) (node (lf 6107537483) (lf 123151745400860) (lf 6107537483) (lf 6107537483)) (node (lf 9003074085041039229092) (lf 9298194940028278063156) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162395) (lf 1130506871703568422) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 138001997414448) (lf 1204357)) (node (lf 2751782949) (lf 981880385204600878) (lf 6125012669280108625942) (lf 2751782949)) (node (lf 100344827939107644646129676) (lf 1135030259721961500) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 66527500754985) (lf 1135026961187029046) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13624254603) (lf 3424599) (lf 639588116121894924) (lf 13624254603)) (node (lf 96218677297294) (lf 981886979388424197) (lf 999883785980330010) (lf 96218677297294)) (node (lf 14832672917) (lf 139651667968076) (lf 14832672917) (lf 14832672917)) (node (lf 7449927759) (lf 1135032458745249870) (lf 7449927759) (lf 7449927759))) (node (node (lf 1220629) (lf 3309953) (lf 8191183108030599725068) (lf 1220629)) (node (lf 11511308765289616048152) (lf 1135026961791287386) (lf 846767993437683750) (lf 11511308765289616048152)) (node (lf 122610379350227) (lf 9150422824656682041388) (lf 122610379350227) (lf 122610379350227)) (node (lf 2023543) (lf 846754801915494414) (lf 2023543) (lf 2023543))) (node (node (lf 51129505521677) (lf 14362402902) (lf 990869989521604622) (lf 51129505521677)) (node (lf 11953940561512800755716) (lf 95662746484764) (lf 891820483057057854) (lf 11953940561512800755716)) (node (lf 53332555800657) (lf 9298185929530488422446) (lf 53332555800657) (lf 53332555800657)) (node (lf 1148555360443678942) (lf 1022408385615937568) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 303109) (lf 3326257) (lf 1130525564609478712) (lf 303109)) (node (lf 1400875) (lf 98959670804485) (lf 7305739397988488773654) (lf 1400875)) (node (lf 52232238784583) (lf 125355869110316) (lf 52232238784583) (lf 52232238784583)) (node (lf 16712016073) (lf 8043744288718243676218) (lf 16712016073) (lf 16712016073))) (node (node (lf 112711552868493) (lf 3318163) (lf 5682272791614206427148) (lf 112711552868493)) (node (lf 12148170915) (lf 981896874993221637) (lf 8191093047033168429088) (lf 12148170915)) (node (lf 103367511432038939215151126) (lf 139652607492186) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 15973843152) (lf 8486529214475047567450) (lf 15973843152) (lf 15973843152))) (node (node (lf 117657878806662) (lf 98959536390151) (lf 8191327223218675843084) (lf 117657878806662)) (node (lf 94905178124557991190806554) (lf 1135032459349426276) (lf 999890383050096678) (lf 94905178124557991190806554)) (node (lf 68725718605853) (lf 9371909854331165917228) (lf 68725718605853) (lf 68725718605853)) (node (lf 16577781975) (lf 1022408384810631188) (lf 16577781975) (lf 16577781975))) (node (node (lf 1297089471455625232) (lf 17046757502) (lf 6789095454835348815892) (lf 1297089471455625232)) (node (lf 1035937878814244998) (lf 1035926877187244060) (lf 8117540284307098763344) (lf 1035937878814244998)) (node (lf 123709890961617) (lf 8043618184630142189620) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211529) (lf 1130524463487221792) (lf 3211529) (lf 3211529)))) (node (node (node (lf 204805) (lf 3440955) (lf 124808529051710) (lf 204805)) (node (lf 12550758563) (lf 1135006070465789957) (lf 8191291199919214952470) (lf 12550758563)) (node (lf 123709085556937) (lf 139649654702126) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056429) (lf 1008918473160114252) (lf 2056429) (lf 2056429))) (node (node (lf 1140973581) (lf 3359083) (lf 8191048000041778364428) (lf 1140973581)) (node (lf 101716973740197) (lf 117656804573262) (lf 999887084515213344) (lf 101716973740197)) (node (lf 9076798002144061472918) (lf 6641611587432091074604) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056437) (lf 9372081032898448162936) (lf 2056437) (lf 2056437))) (node (node (lf 10805780629) (lf 119852807454725) (lf 5903651735997144842254) (lf 10805780629)) (node (lf 68723570810925) (lf 1144052852877934716) (lf 120952453578800) (lf 68723570810925)) (node (lf 53332690034775) (lf 8264952088618760306734) (lf 53332690034775) (lf 53332690034775)) (node (lf 1121531563521933496) (lf 124804636475414) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 55528894341157) (lf 981879282806915077) (lf 738671705970737172) (lf 55528894341157)) (node (lf 14027399367) (lf 1135009369000722460) (lf 14027399367) (lf 14027399367)) (node (lf 1859779) (lf 8486466143189543338036) (lf 1859779) (lf 1859779)) (node (lf 3178773) (lf 1022435873675477028) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1384581) (lf 3342663) (lf 1044959921408114758) (lf 1384581)) (node (lf 130304812884109) (lf 125353386082358) (lf 846761396367917082) (lf 130304812884109)) (node (lf 14698602707) (lf 17046683702) (lf 14698602707) (lf 14698602707)) (node (lf 7315693613) (lf 9371981929517390020684) (lf 7315693613) (lf 7315693613))) (node (node (lf 936836693155233932) (lf 3187075) (lf 7674584201973245181964) (lf 936836693155233932)) (node (lf 34638441930791) (lf 1008923973201428566) (lf 828752495550857252) (lf 34638441930791)) (node (lf 15101272265) (lf 8264952087519248678956) (lf 15101272265) (lf 15101272265)) (node (lf 8389599349) (lf 1022431474018287628) (lf 8389599349) (lf 8389599349))) (node (node (lf 119859250946186) (lf 139646432673799) (lf 8191102044336818536462) (lf 119859250946186)) (node (lf 12685090977) (lf 810742494416699420) (lf 8117459206319666413624) (lf 12685090977)) (node (lf 123160269373654) (lf 8043618181331607306286) (lf 123160269373654) (lf 123160269373654)) (node (lf 8389501021) (lf 1022408385213284378) (lf 8389501021) (lf 8389501021))) (node (node (lf 8412526040113757855876) (lf 1135001673158066220) (lf 7969840197942238478356) (lf 8412526040113757855876)) (node (lf 13758980235) (lf 138546787237916) (lf 13758980235) (lf 13758980235)) (node (lf 1892455) (lf 9372080995515052818484) (lf 1892455) (lf 1892455)) (node (lf 3473693) (lf 1022425978204897318) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204359) (lf 3440941) (lf 120952923586608) (lf 1204359)) (node (lf 3288670245) (lf 1026916381478387758) (lf 6125039690877872898070) (lf 3288670245)) (node (lf 130306155323589) (lf 1144039658134208540) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638257893) (lf 1144037459110920246) (lf 15638257893) (lf 15638257893))) (node (node (lf 11476885643) (lf 3227993) (lf 5682263784414951669772) (lf 11476885643)) (node (lf 130853629116558) (lf 1026922976333217797) (lf 8117504225823265783834) (lf 130853629116558)) (node (lf 1098999269854691476) (lf 15301640270) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 7449731119) (lf 9298140915524447191126) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182836931263069331460) (lf 8925921287) (lf 7969840193544191967244) (lf 10182836931263069331460)) (node (lf 136901614280873) (lf 1026943867054456837) (lf 1044926379994775590) (lf 136901614280873)) (node (lf 122610245001371) (lf 8265060173910305767468) (lf 122610245001371) (lf 122610245001371)) (node (lf 8121147447) (lf 1022425976594284558) (lf 8121147447) (lf 8121147447))) (node (node (lf 51131384569877) (lf 15435874309) (lf 7674728318260832927758) (lf 51131384569877)) (node (lf 125907840344261) (lf 1026916379263352860) (lf 999907975236206654) (lf 125907840344261)) (node (lf 53332555735073) (lf 9372080992216517935150) (lf 53332555735073) (lf 53332555735073)) (node (lf 8389599329) (lf 1022418281220735008) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 1351813) (lf 3522869) (lf 891816086956720188) (lf 1351813)) (node (lf 3020251147) (lf 918833285130780677) (lf 846759197478977558) (lf 3020251147)) (node (lf 43435743043599) (lf 98967723868206) (lf 43435743043599) (lf 43435743043599)) (node (lf 1007725) (lf 9371909862027747311674) (lf 1007725) (lf 1007725))) (node (node (lf 918828891447050372) (lf 3424613) (lf 675616914080448524) (lf 918828891447050372)) (node (lf 837768498751226002) (lf 1008918475643289676) (lf 828750296124882976) (lf 837768498751226002)) (node (lf 135804653084887) (lf 138553498501216) (lf 135804653084887) (lf 135804653084887)) (node (lf 958563) (lf 9372081016405773746266) (lf 958563) (lf 958563))) (node (node (lf 3825410071) (lf 9060139036) (lf 5903624714399380570126) (lf 3825410071)) (node (lf 1126003273486450842) (lf 1144039658738401380) (lf 882806686598234160) (lf 1126003273486450842)) (node (lf 68725718491165) (lf 9371927868729675431980) (lf 68725718491165) (lf 68725718491165)) (node (lf 8121032761) (lf 1022424877485293588) (lf 8121032761) (lf 8121032761))) (node (node (lf 123156108083344) (lf 810742499852582956) (lf 8117261028144852451348) (lf 123156108083344)) (node (lf 1646665) (lf 112155286749212) (lf 1646665) (lf 1646665)) (node (lf 1013431976714764496) (lf 9371783757939645825076) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3326217) (lf 1022408385884373028) (lf 3326217) (lf 3326217)))) (node (node (node (lf 598033) (lf 3309887) (lf 1022425980218163268) (lf 598033)) (node (lf 26941055131661) (lf 1144013270325116980) (lf 6789122479731647971354) (lf 26941055131661)) (node (lf 14027432081) (lf 123157382692916) (lf 14027432081) (lf 14027432081)) (node (lf 2056431) (lf 9298122895628379537484) (lf 2056431) (lf 2056431))) (node (node (lf 2214731789) (lf 3506539) (lf 6936696424625011425292) (lf 2214731789)) (node (lf 103916265447589) (lf 123154362794062) (lf 8117504229121800667168) (lf 103916265447589)) (node (lf 66526426882073) (lf 7895990184446622285868) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056439) (lf 1022399588180606988) (lf 2056439) (lf 2056439))) (node (node (lf 14563942553) (lf 123154362794012) (lf 8117261024846317568014) (lf 14563942553)) (node (lf 12685107373) (lf 442396) (lf 999907975236206640) (lf 12685107373)) (node (lf 69825498701911) (lf 837765192095285294) (lf 69825498701911) (lf 69825498701911)) (node (lf 1121530463204868280) (lf 124804636590102) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 88255274414894044026257412) (lf 1008900883457245228) (lf 8117315071340380995604) (lf 88255274414894044026257412)) (node (lf 14564270277) (lf 1008918473160097820) (lf 14564270277) (lf 14564270277)) (node (lf 107598678076773038304280644) (lf 8486484157588052852788) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293461) (lf 1130525563267301412) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1646737) (lf 3490125) (lf 1044959922079203408) (lf 1646737)) (node (lf 8707709974640019669132) (lf 136348368306230) (lf 999883785980215322) (lf 8707709974640019669132)) (node (lf 14698569875) (lf 123157785346106) (lf 14698569875) (lf 14698569875)) (node (lf 1941733) (lf 1035945568885194830) (lf 1941733) (lf 1941733))) (node (node (lf 1812127763) (lf 3416479) (lf 747674508118507532) (lf 1812127763)) (node (lf 34638307581975) (lf 1135024762163740677) (lf 8117414159328276348964) (lf 34638307581975)) (node (lf 136904298930377) (lf 837764092583657516) (lf 136904298930377) (lf 136904298930377)) (node (lf 8389566517) (lf 1022439170599796748) (lf 8389566517) (lf 8389566517))) (node (node (lf 33537319477275) (lf 11678031918) (lf 891790796242944014) (lf 33537319477275)) (node (lf 1540256) (lf 94563234840604) (lf 8117540271112959230008) (lf 1540256)) (node (lf 139652943790294) (lf 9297996778346138517550) (lf 139652943790294) (lf 139652943790294)) (node (lf 1139548161054703836) (lf 1022420479841370138) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 56628540203047) (lf 1144008872412823596) (lf 936830091722735636) (lf 56628540203047)) (node (lf 1679437) (lf 1035945568885194780) (lf 1679437) (lf 1679437)) (node (lf 108203214782563297027211302) (lf 1008908577555300406) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244321) (lf 1130522264866586662) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 155653) (lf 3227941) (lf 124806918242352) (lf 155653)) (node (lf 127005338427555) (lf 837765192095219717) (lf 8560172037099036901396) (lf 127005338427555)) (node (lf 44535388872717) (lf 1026940568519524380) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407143297191) (lf 963882476215304246) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1138699) (lf 3490127) (lf 1044959922616074328) (lf 1138699)) (node (lf 26941189316623) (lf 139647037456438) (lf 846761396502233114) (lf 26941189316623)) (node (lf 14832836805) (lf 13690847308) (lf 14832836805) (lf 14832836805)) (node (lf 15906676941) (lf 1026940568519524430) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161191059) (lf 3359103) (lf 972854491231944716) (lf 14161191059)) (node (lf 31339772813353) (lf 1008926169741606917) (lf 990882084149510180) (lf 31339772813353)) (node (lf 51133398278171) (lf 1144008871808253996) (lf 51133398278171) (lf 51133398278171)) (node (lf 16712114357) (lf 1130485979371716622) (lf 16712114357) (lf 16712114357))) (node (node (lf 33537051025421) (lf 1105974) (lf 7305739393590442262542) (lf 33537051025421)) (node (lf 13624729795) (lf 1116987273641295900) (lf 999902477678002236) (lf 13624729795)) (node (lf 53332690051105) (lf 1135002771931119662) (lf 53332690051105) (lf 53332690051105)) (node (lf 8523735135) (lf 1022435873004388378) (lf 8523735135) (lf 8523735135)))) (node (node (node (lf 1335443) (lf 3440943) (lf 1022420481854636088) (lf 1335443)) (node (lf 7046897705) (lf 1116988374025961518) (lf 8191093041535610290198) (lf 7046897705)) (node (lf 130306960629901) (lf 95669054717996) (lf 130306960629901) (lf 130306960629901)) (node (lf 136904835915977) (lf 1144052852273938486) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 42334217805837) (lf 3391835) (lf 6789068428839538032652) (lf 42334217805837)) (node (lf 1369121227842846736) (lf 1116994971095728186) (lf 8560280126788628873242) (lf 1369121227842846736)) (node (lf 52232775721031) (lf 123159664394326) (lf 52232775721031) (lf 52232775721031)) (node (lf 16040911023) (lf 9371954913417183887446) (lf 16040911023) (lf 16040911023))) (node (node (lf 47832446984211) (lf 1105948) (lf 990868890009976844) (lf 47832446984211)) (node (lf 1531963) (lf 1135030259721961477) (lf 846767993571999782) (lf 1531963)) (node (lf 9224371956382669815962) (lf 963864884029276204) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 7986798647) (lf 1022438071222370318) (lf 7986798647) (lf 7986798647))) (node (node (lf 1318945) (lf 16912449541) (lf 8191345238716696985614) (lf 1318945)) (node (lf 56630151028807) (lf 98959670804508) (lf 1044957166320730174) (lf 56630151028807)) (node (lf 6510223393) (lf 1008905279020384308) (lf 6510223393) (lf 6510223393)) (node (lf 3260675) (lf 137999447212064) (lf 3260675) (lf 3260675)))) (node (node (node (lf 581639) (lf 3178809) (lf 1130522266342981692) (lf 581639)) (node (lf 11745468587) (lf 1008905279020367877) (lf 936831191234363414) (lf 11745468587)) (node (lf 1712209) (lf 117659421818926) (lf 1712209) (lf 1712209)) (node (lf 909355) (lf 9298167921729048674362) (lf 909355) (lf 909355))) (node (node (lf 81605370723237347941498886) (lf 3408231) (lf 6125012663782550487052) (lf 81605370723237347941498886)) (node (lf 93089501971846011145191444) (lf 1117004866700378188) (lf 8191183119025716002848) (lf 93089501971846011145191444)) (node (lf 122609976533143) (lf 139653278580836) (lf 122609976533143) (lf 122609976533143)) (node (lf 974899) (lf 9371981940512506298464) (lf 974899) (lf 974899))) (node (node (lf 3825475609) (lf 112159112134684) (lf 8117234003248553295886) (lf 3825475609)) (node (lf 33539064504365) (lf 1144040758250029158) (lf 936852081955274800) (lf 33539064504365)) (node (lf 16980353243) (lf 9298194935630231552044) (lf 16980353243) (lf 16980353243)) (node (lf 136905775456441) (lf 1022439171136667668) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11476983971) (lf 837764097616855084) (lf 6936696429023057936404) (lf 11476983971)) (node (lf 5436416069) (lf 136347495350300) (lf 5436416069) (lf 5436416069)) (node (lf 1013430876934635680) (lf 9298077846437966217268) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3326221) (lf 1022420480512458788) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1106053) (lf 3227973) (lf 1044959921273897028) (lf 1106053)) (node (lf 90673421238059478307651620) (lf 117656804573238) (lf 8117288053041151606810) (lf 90673421238059478307651620)) (node (lf 6107619411) (lf 13690830902) (lf 6107619411) (lf 6107619411)) (node (lf 2056395) (lf 9298140910026889052236) (lf 2056395) (lf 2056395))) (node (node (lf 5436219409) (lf 3391859) (lf 8191075021639542636556) (lf 5436219409)) (node (lf 6936804533563976614036) (lf 138547391594574) (lf 747687702258040868) (lf 6936804533563976614036)) (node (lf 103972048137830297584074776) (lf 9371729710346070769708) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2056403) (lf 1022408384273760268) (lf 2056403) (lf 2056403))) (node (node (lf 50031738724379) (lf 136347495137285) (lf 7674566188674247294990) (lf 50031738724379)) (node (lf 16980091053) (lf 15033171996) (lf 891813885987242040) (lf 16980091053)) (node (lf 69825364418639) (lf 1035923578652377134) (lf 69825364418639) (lf 69825364418639)) (node (lf 1007675) (lf 1022435872735952918) (lf 1007675) (lf 1007675))) (node (node (lf 125905692598437) (lf 1026915279751708679) (lf 999880487445331988) (lf 125905692598437)) (node (lf 8560262142083443769540) (lf 1144026463994478620) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 134705812644005) (lf 9371954894725486215220) (lf 134705812644005) (lf 134705812644005)) (node (lf 3277079) (lf 1130504672680280102) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 286739) (lf 3162407) (lf 15234220080) (lf 286739)) (node (lf 1035923583082487942) (lf 95666571952174) (lf 8191291198819703324692) (lf 1035923583082487942)) (node (lf 100344237589254090412032012) (lf 1026943867054456860) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1908841) (lf 139646433083446) (lf 1908841) (lf 1908841))) (node (node (lf 9597722763) (lf 3260753) (lf 5534662810227242549260) (lf 9597722763)) (node (lf 91277957943849737030778894) (lf 963872580610506757) (lf 8117414153830718210074) (lf 91277957943849737030778894)) (node (lf 14564237461) (lf 126457528238156) (lf 14564237461) (lf 14564237461)) (node (lf 15906480301) (lf 1026943867054456910) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013756563) (lf 3473791) (lf 828739301411323916) (lf 12013756563)) (node (lf 66524279119897) (lf 1026940570734198874) (lf 8191237164420267802660) (lf 66524279119897)) (node (lf 104576584825608357357895706) (lf 8043618180232095678508) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2007269) (lf 1130494775464869902) (lf 2007269) (lf 2007269))) (node (node (lf 33537319477269) (lf 638981) (lf 846754799432466446) (lf 33537319477269)) (node (lf 11953832472922519257092) (lf 95661135872028) (lf 8191327249606954909756) (lf 11953832472922519257092)) (node (lf 6510338129) (lf 8412724199592309817390) (lf 6510338129) (lf 6510338129)) (node (lf 140204511772910) (lf 1044959918455324698) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 1089541) (lf 3244337) (lf 1022431476971077688) (lf 1089541)) (node (lf 12416524453) (lf 1144009971319816197) (lf 990874387568001046) (lf 12416524453)) (node (lf 8707854109071898132620) (lf 117659287601196) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15638241449) (lf 8412634134196832010298) (lf 15638241449) (lf 15638241449))) (node (node (lf 81000834017453136398098436) (lf 3539291) (lf 7969660049559096819724) (lf 81000834017453136398098436)) (node (lf 3959857203) (lf 1144016568389681157) (lf 6789140497428692369440) (lf 3959857203)) (node (lf 47834326425623) (lf 123159932829786) (lf 47834326425623) (lf 47834326425623)) (node (lf 130857723298000) (lf 8486511200076538052698) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 83573018345606) (lf 95666571690012) (lf 8117504218126684389388) (lf 83573018345606)) (node (lf 94905178124558541550665754) (lf 1035953267681312868) (lf 936839987327385638) (lf 94905178124558541550665754)) (node (lf 53332555816989) (lf 1144008871808450604) (lf 53332555816989) (lf 53332555816989)) (node (lf 16712130775) (lf 1022401787740766228) (lf 16712130775) (lf 16712130775))) (node (node (lf 10625756950164750401552) (lf 17046683653) (lf 5903651739295679725588) (lf 10625756950164750401552)) (node (lf 98531217821732469624815622) (lf 981883680853491740) (lf 8191345268403510935620) (lf 98531217821732469624815622)) (node (lf 123710025179345) (lf 7527109350565335220276) (lf 123710025179345) (lf 123710025179345)) (node (lf 3514795) (lf 1022435873407041568) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1630343) (lf 3309881) (lf 1044938474623098940) (lf 1630343)) (node (lf 11745452195) (lf 1026919680147488820) (lf 8191237156723686408214) (lf 11745452195)) (node (lf 12396576851988690042896) (lf 126455514972206) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 109412288176133264657432618) (lf 9372062984415078187066) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 95667176464518) (lf 3211625) (lf 693631312589963276) (lf 95667176464518)) (node (lf 93091568025196665124454420) (lf 1144026464464650316) (lf 936836688792502304) (lf 93091568025196665124454420)) (node (lf 8191327264458147414166) (lf 138555109113976) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 679987) (lf 9372081021903331885156) (lf 679987) (lf 679987))) (node (node (lf 10805780631) (lf 117653515763717) (lf 7305586271203111387150) (lf 10805780631)) (node (lf 68723570860077) (lf 1144050653720461432) (lf 108856349278256) (lf 68723570860077)) (node (lf 16980353229) (lf 9372080991117006307372) (lf 16980353229) (lf 16980353229)) (node (lf 136905641107641) (lf 1022407285433204758) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 55528894275619) (lf 918828887084204039) (lf 8117288049742616723476) (lf 55528894275619)) (node (lf 7047094345) (lf 981886979388424220) (lf 7047094345) (lf 7047094345)) (node (lf 811043) (lf 1035926877187457076) (lf 811043) (lf 811043)) (node (lf 3260687) (lf 1022424878559035428) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1646727) (lf 3162439) (lf 1130524466037358662) (lf 1646727)) (node (lf 103915460059277) (lf 123154228576310) (lf 8117315074638915878938) (lf 103915460059277)) (node (lf 1794259) (lf 15301640246) (lf 1794259) (lf 1794259)) (node (lf 1941613) (lf 8486529206778466173004) (lf 1941613) (lf 1941613))) (node (node (lf 10805715085) (lf 3252619) (lf 6936714439023520940044) (lf 10805715085)) (node (lf 9002857884217955877012) (lf 981902372551442437) (lf 990882084149395492) (lf 9002857884217955877012)) (node (lf 136904298930391) (lf 810742496161595436) (lf 136904298930391) (lf 136904298930391)) (node (lf 1728691) (lf 1022420478901846028) (lf 1728691) (lf 1728691))) (node (node (lf 102264984453258) (lf 138547525812252) (lf 6936723447322287325198) (lf 102264984453258)) (node (lf 69823216705583) (lf 16912449564) (lf 999900278654746680) (lf 69823216705583)) (node (lf 140202833862871) (lf 7527109347266800336942) (lf 140202833862871) (lf 140202833862871)) (node (lf 2056379) (lf 1044959918186889238) (lf 2056379) (lf 2056379))) (node (node (lf 8412490009117514285188) (lf 1116987274648551468) (lf 8191183112428646236180) (lf 8412490009117514285188)) (node (lf 6107553867) (lf 125351037091868) (lf 6107553867) (lf 6107553867)) (node (lf 8707908163813707907236) (lf 9371981916323250487348) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3244315) (lf 124805710331942) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 124808529051696) (lf 1335429)) (node (lf 3288670247) (lf 1008901982968873006) (lf 693636810148102166) (lf 3288670247)) (node (lf 100344827939109294114897932) (lf 1144037459110920220) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13282128667113555558440) (lf 1144034160575987766) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10403045515) (lf 3473751) (lf 6936615359831718608908) (lf 10403045515)) (node (lf 130853629149350) (lf 981886982274367546) (lf 8117450182627737239578) (lf 130853629149350)) (node (lf 16443482261) (lf 14362001486) (lf 16443482261) (lf 16443482261)) (node (lf 7449927727) (lf 1135033558256894030) (lf 7449927727) (lf 7449927727))) (node (node (lf 83417800140907063963435012) (lf 3342721) (lf 8560117989505461846028) (lf 83417800140907063963435012)) (node (lf 12416622761) (lf 1144034160575987717) (lf 91263626248230) (lf 12416622761)) (node (lf 122610379350219) (lf 9297996777246626889772) (lf 122610379350219) (lf 122610379350219)) (node (lf 8523817079) (lf 124804099719182) (lf 8523817079) (lf 8523817079))) (node (node (lf 51131384602653) (lf 14630838362) (lf 999877188910563342) (lf 51131384602653)) (node (lf 13758931139) (lf 963865983540641820) (lf 936856480001851454) (lf 13758931139)) (node (lf 6510321753) (lf 9371972905825460846638) (lf 6510321753) (lf 6510321753)) (node (lf 8523849849) (lf 124805307564064) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 565253) (lf 3375413) (lf 103360737296444) (lf 565253)) (node (lf 3154485291) (lf 98964972421172) (lf 7969822184643240591382) (lf 3154485291)) (node (lf 44535523106831) (lf 136350985551916) (lf 44535523106831) (lf 44535523106831)) (node (lf 16712016041) (lf 8265105217603160948794) (lf 16712016041) (lf 16712016041))) (node (node (lf 774698310208405636) (lf 3514795) (lf 6051207673089068548108) (lf 774698310208405636)) (node (lf 12148170899) (lf 981896877879017548) (lf 747685502295261216) (lf 12148170899)) (node (lf 122610110882003) (lf 125359358771296) (lf 122610110882003) (lf 122610110882003)) (node (lf 15973810384) (lf 9298185953719744233562) (lf 15973810384) (lf 15973810384))) (node (node (lf 1253401) (lf 98965106622492) (lf 8560262104693537964044) (lf 1253401)) (node (lf 103916399648923) (lf 1135032459483644004) (lf 1044926379994890278) (lf 103916399648923)) (node (lf 68725987057741) (lf 8265123224305089069100) (lf 68725987057741) (lf 68725987057741)) (node (lf 1144050661371723990) (lf 124804502257684) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 10625756950164750401552) (lf 783720902088310828) (lf 6936669407425293664276) (lf 10625756950164750401552)) (node (lf 8486466154191170060422) (lf 1135006070465789980) (lf 8191345275000580702288) (lf 8486466154191170060422)) (node (lf 123709890961569) (lf 8264979113515059462196) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227913) (lf 1022439171941974048) (lf 3227913) (lf 3227913)))) (node (node (node (lf 335877) (lf 3473723) (lf 124809065988158) (lf 335877)) (node (lf 12550758539) (lf 1135006071070359604) (lf 8560289131788860375062) (lf 12550758539)) (node (lf 14027432137) (lf 12080037940) (lf 14027432137) (lf 14027432137)) (node (lf 1941707) (lf 1117004865827618892) (lf 1941707) (lf 1941707))) (node (node (lf 2214731791) (lf 3391851) (lf 6125039685380314759180) (lf 2214731791)) (node (lf 101716973740181) (lf 119852807864325) (lf 1044923081460006944) (lf 101716973740181)) (node (lf 9076798001593970114710) (lf 783720896786710572) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007267) (lf 138001326563388) (lf 2007267) (lf 2007267))) (node (node (lf 12416393365) (lf 119855693643804) (lf 6125012664882062114830) (lf 12416393365)) (node (lf 68723570810909) (lf 11543085084) (lf 122052099424304) (lf 68723570810909)) (node (lf 53332690034767) (lf 8486313017503677579310) (lf 53332690034767) (lf 53332690034767)) (node (lf 1121531563521802424) (lf 137998776008726) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 88253503491431971867082756) (lf 981879285692973100) (lf 738671706910261268) (lf 88253503491431971867082756)) (node (lf 14564270279) (lf 1144016568389681180) (lf 14564270279) (lf 14564270279)) (node (lf 1859747) (lf 9371909858729212428340) (lf 1859747) (lf 1859747)) (node (lf 3195157) (lf 1130522264732368932) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1646725) (lf 3375437) (lf 1022435876628267088) (lf 1646725)) (node (lf 1062952877763674276) (lf 126452763508790) (lf 84666556481562) (lf 1062952877763674276)) (node (lf 14430134467) (lf 112162668904506) (lf 14430134467) (lf 14430134467)) (node (lf 8389501005) (lf 981902372551442510) (lf 8389501005) (lf 8389501005))) (node (node (lf 1204243) (lf 3219847) (lf 8117306059743079727116) (lf 1204243)) (node (lf 34638441930775) (lf 1008923973335646294) (lf 8117396144929766834212) (lf 34638441930775)) (node (lf 16711950553) (lf 8486313016404165951532) (lf 16711950553) (lf 16711950553)) (node (lf 8121131109) (lf 1022435872064864268) (lf 8121131109) (lf 8121131109))) (node (node (lf 981886983751221386) (lf 11543814188) (lf 828740400520232974) (lf 981886983751221386)) (node (lf 12617973920) (lf 94561624227868) (lf 8191246182614638837816) (lf 12617973920)) (node (lf 1144037465621479638) (lf 8264979110216524578862) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 8389369917) (lf 124804904910874) (lf 8389369917) (lf 8389369917))) (node (node (lf 1368103) (lf 1144008871808172037) (lf 8117414150532183326740) (lf 1368103)) (node (lf 14698504387) (lf 139646433083420) (lf 14698504387) (lf 14698504387)) (node (lf 57731273252903) (lf 918836583665713206) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490077) (lf 1130512369261789222) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335431) (lf 3457325) (lf 124809334456368) (lf 1335431)) (node (lf 3825541157) (lf 1026916381612605486) (lf 720658407912374294) (lf 3825541157)) (node (lf 114912724033677) (lf 1135033558256893980) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835916005) (lf 1135032458745249846) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 13624369291) (lf 3277145) (lf 5903624713299868942348) (lf 13624369291)) (node (lf 1071952929991475342) (lf 1026922978548154426) (lf 8191291202118238208026) (lf 1071952929991475342)) (node (lf 1098997070428668052) (lf 16643981390) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1958119) (lf 9371927891819419615318) (lf 1958119) (lf 1958119))) (node (node (lf 12147925139) (lf 9060335621) (lf 8117414146134136815628) (lf 12147925139)) (node (lf 136901614280857) (lf 1026943869269082208) (lf 6936804525309719674918) (lf 136901614280857)) (node (lf 9224371956933029675210) (lf 8486421102795223040044) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8523800679) (lf 1130512367651176462) (lf 8523800679) (lf 8523800679))) (node (node (lf 51131384569869) (lf 15436144742) (lf 8191237152325639897102) (lf 51131384569869)) (node (lf 15369609413) (lf 1035923578652311580) (lf 972891874627551294) (lf 15369609413)) (node (lf 6510321697) (lf 837768490630168628) (lf 6510321697) (lf 6510321697)) (node (lf 211114689265760) (lf 846764697520144416) (lf 211114689265760) (lf 211114689265760)))) (node (node (node (lf 1613957) (lf 3408183) (lf 936852083230507068) (lf 1613957)) (node (lf 3959808043) (lf 918833288956182580) (lf 7305757412386998288406) (lf 3959808043)) (node (lf 52232104501263) (lf 11677384750) (lf 52232104501263) (lf 52232104501263)) (node (lf 893003) (lf 8265123232001670463546) (lf 893003) (lf 893003))) (node (node (lf 918828891648401540) (lf 3457381) (lf 8117243009348296425484) (lf 918828891648401540)) (node (lf 1482805) (lf 1026932871938015237) (lf 87965091364896) (lf 1482805)) (node (lf 122610110881943) (lf 139653010145376) (lf 122610110881943) (lf 122610110881943)) (node (lf 958547) (lf 8486529217773582450784) (lf 958547) (lf 958547))) (node (node (lf 5972893719) (lf 102258473926661) (lf 6051198666989325418510) (lf 5972893719)) (node (lf 1126003273486385306) (lf 1117019160351539302) (lf 891813885987192880) (lf 1126003273486385306)) (node (lf 12839492374438441746460) (lf 8486511174787770613804) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 8120901689) (lf 1022425976996937748) (lf 8120901689) (lf 8120901689))) (node (node (lf 2617548835) (lf 810742499986800684) (lf 8191048004439824875540) (lf 2617548835)) (node (lf 4899528773) (lf 5234933788) (lf 4899528773) (lf 4899528773)) (node (lf 8302034753247350751392) (lf 918833285265195060) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3178765) (lf 747687706351681572) (lf 3178765) (lf 3178765)))) (node (node (node (lf 335897) (lf 3350935) (lf 1022431477776384068) (lf 335897)) (node (lf 33538393350181) (lf 102263507337270) (lf 6936696432321592819738) (lf 33538393350181)) (node (lf 15101206729) (lf 136351522422836) (lf 15101206729) (lf 15101206729)) (node (lf 1958091) (lf 8265123241897275113548) (lf 1958091) (lf 1958091))) (node (node (lf 3288473613) (lf 3539307) (lf 720652910354235404) (lf 3288473613)) (node (lf 103916265447573) (lf 125353251864654) (lf 8117540257918819696672) (lf 103916265447573)) (node (lf 12691900407449987498056) (lf 8043564137036567134252) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2023651) (lf 1022401787203895308) (lf 2023651) (lf 2023651))) (node (node (lf 14564139161) (lf 125351036682245) (lf 8191048001141289992206) (lf 14564139161)) (node (lf 16980091067) (lf 13690830876) (lf 999913472794427440) (lf 16980091067)) (node (lf 69825498701903) (lf 918829986595913774) (lf 69825498701903) (lf 69825498701903)) (node (lf 2056315) (lf 1022424877619511318) (lf 2056315) (lf 2056315))) (node (node (lf 88255274414894044227608580) (lf 1008900880973791239) (lf 846758097833033748) (lf 88255274414894044227608580)) (node (lf 15638012101) (lf 1026932871938015260) (lf 15638012101) (lf 15638012101)) (node (lf 107598678076773038304280612) (lf 9298140896832749518900) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326229) (lf 1044959919126413348) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1384601) (lf 3359055) (lf 1022438076188426328) (lf 1384601)) (node (lf 1062952877763625100) (lf 138546787041285) (lf 6936804518712649908250) (lf 1062952877763625100)) (node (lf 14832836819) (lf 126456320278586) (lf 14832836819) (lf 14832836819)) (node (lf 2072813) (lf 1117010363385823310) (lf 2072813) (lf 2072813))) (node (node (lf 5570224147) (lf 3441021) (lf 8117315066942334484492) (lf 5570224147)) (node (lf 93696104730989123407855654) (lf 1135024762768031830) (lf 8191201135623248773156) (lf 93696104730989123407855654)) (node (lf 136904298930329) (lf 963864884029079596) (lf 136904298930329) (lf 136904298930329)) (node (lf 7852564533) (lf 1130525561656688652) (lf 7852564533) (lf 7852564533))) (node (node (lf 51129505521691) (lf 11678048302) (lf 936826793187737614) (lf 51129505521691)) (node (lf 1507488) (lf 963864884028997660) (lf 8191327247407931654200) (lf 1507488)) (node (lf 1843297) (lf 9371783754641110941742) (lf 1843297) (lf 1843297)) (node (lf 1139548161054703804) (lf 137999044558874) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 88858040197222780681601030) (lf 810743593928343557) (lf 990873288056487956) (lf 88858040197222780681601030)) (node (lf 51132458688581) (lf 1117010363385823260) (lf 51132458688581) (lf 51132458688581)) (node (lf 131407277777095) (lf 1026922976333217846) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277089) (lf 1022438072832983078) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 155655) (lf 3260709) (lf 103360737280048) (lf 155655)) (node (lf 783718705347707014) (lf 837765197128482862) (lf 8117459186528457113620) (lf 783718705347707014)) (node (lf 51132727140365) (lf 1117012562409111580) (lf 51132727140365) (lf 51132727140365)) (node (lf 9076870068535266394310) (lf 981896874993221686) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1006739467) (lf 3178833) (lf 1022439175968505948) (lf 1006739467)) (node (lf 34637904994319) (lf 918836583665713157) (lf 7231970438291049119770) (lf 34637904994319)) (node (lf 16443482329) (lf 117661435084876) (lf 16443482329) (lf 16443482329)) (node (lf 15906676909) (lf 1117012562409111630) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403111059) (lf 3383707) (lf 990868890009862156) (lf 10403111059)) (node (lf 31339772813337) (lf 1008926172224684122) (lf 999889283538468900) (lf 31339772813337)) (node (lf 52232909905995) (lf 7527109346167288709164) (lf 52232909905995) (lf 52232909905995)) (node (lf 16980549861) (lf 1022405085873045518) (lf 16980549861) (lf 16980549861))) (node (node (lf 51129237069837) (lf 12483338298) (lf 7674674275065304383502) (lf 51129237069837)) (node (lf 14161600707) (lf 1135001672419213340) (lf 8191237177614407335996) (lf 14161600707)) (node (lf 53332690018385) (lf 8412679163596036030510) (lf 53332690018385) (lf 53332690018385)) (node (lf 8523604031) (lf 1022438072027676698) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 1597587) (lf 3457327) (lf 124806918291512) (lf 1597587)) (node (lf 11342766245) (lf 1135002771930857477) (lf 6936723451720333836310) (lf 11342766245)) (node (lf 8707854109071898132676) (lf 98967589650476) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136904835915945) (lf 7896125300132025040954) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 80999653353768227677749252) (lf 3440987) (lf 6936642381429482881036) (lf 80999653353768227677749252)) (node (lf 1369121227708629008) (lf 1135009369000722437) (lf 8560289133987883630618) (lf 1369121227708629008)) (node (lf 52232775720983) (lf 136353804124246) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114718383) (lf 9298194958719975735382) (lf 17114718383) (lf 17114718383))) (node (node (lf 10256632912558071889926) (lf 94560953008133) (lf 1044912086343729164) (lf 10256632912558071889926)) (node (lf 34638576115739) (lf 1135030260326170720) (lf 8117414160427787976742) (lf 34638576115739)) (node (lf 1810525) (lf 1008900880974069804) (lf 1810525) (lf 1810525)) (node (lf 7986667575) (lf 1130525561790906382) (lf 7986667575) (lf 7986667575))) (node (node (lf 53328528777241) (lf 16912523388) (lf 6936651393026784149524) (lf 53328528777241)) (node (lf 56630687948871) (lf 837768490630152220) (lf 7674737355146901635140) (lf 56630687948871)) (node (lf 123710025212121) (lf 1035926877187260468) (lf 123710025212121) (lf 123710025212121)) (node (lf 3293443) (lf 1022424878290599968) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1171591) (lf 3211577) (lf 990895278759051324) (lf 1171591)) (node (lf 11611234467) (lf 1008905281503756340) (lf 972859988790198294) (lf 11611234467)) (node (lf 53331750412365) (lf 119858445107246) (lf 53331750412365) (lf 53331750412365)) (node (lf 811083) (lf 9371954898024021098554) (lf 811083) (lf 811083))) (node (node (lf 783705509597364358) (lf 3424615) (lf 693631311650439180) (lf 783705509597364358)) (node (lf 93091568025198314593337380) (lf 1135019264605519877) (lf 8117414157129253093408) (lf 93091568025198314593337380)) (node (lf 135804653068439) (lf 136354877866086) (lf 135804653068439) (lf 135804653068439)) (node (lf 1007667) (lf 9372081019704308629600) (lf 1007667) (lf 1007667))) (node (node (lf 5972959257) (lf 112159246352412) (lf 8191020979543525720078) (lf 5972959257)) (node (lf 33539064504349) (lf 1135043453861691397) (lf 990895278289027120) (lf 33539064504349)) (node (lf 139103053766861) (lf 9371981911925203976236) (lf 139103053766861) (lf 139103053766861)) (node (lf 136905775325369) (lf 1044959918052671508) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12013854883) (lf 837764092583575559) (lf 720657308400746516) (lf 12013854883)) (node (lf 5973286981) (lf 139646432886812) (lf 5973286981) (lf 5973286981)) (node (lf 827491) (lf 9371864822732938641460) (lf 827491) (lf 827491)) (node (lf 3162383) (lf 1130506871569350692) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1187975) (lf 3260741) (lf 1022431477910601798) (lf 1187975)) (node (lf 90673421238059478307651596) (lf 119852807667717) (lf 8191075029336124031002) (lf 90673421238059478307651596)) (node (lf 6107586627) (lf 639030) (lf 6107586627) (lf 6107586627)) (node (lf 2056363) (lf 9371927886321861476428) (lf 2056363) (lf 2056363))) (node (node (lf 9731956877) (lf 3424627) (lf 8560009903114404757516) (lf 9731956877)) (node (lf 9002857885867424759972) (lf 138547525812302) (lf 7305658340891777351716) (lf 9002857885867424759972)) (node (lf 12691900407449987383320) (lf 810742494550982700) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2056371) (lf 124803965386764) (lf 2056371) (lf 2056371))) (node (node (lf 10404368996933625331722) (lf 136348368306204) (lf 8117288046444081840142) (lf 10404368996933625331722)) (node (lf 1135011022429913260) (lf 15301640220) (lf 936849882932035640) (lf 1135011022429913260)) (node (lf 12913288357932669026382) (lf 1116988373153005614) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 2072827) (lf 1022438071759241238) (lf 2072827) (lf 2072827))) (node (node (lf 125906229469349) (lf 1035922481221517356) (lf 6936804515414115024916) (lf 125906229469349)) (node (lf 1663051) (lf 117653516173340) (lf 1663051) (lf 1663051)) (node (lf 128108474179749) (lf 9298185932829023305780) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293463) (lf 846767996055027750) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 16844832816) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 963865986695086126) (lf 8117540251321749930004) (lf 1035923583015338118)) (node (lf 100344827885064449117683724) (lf 1035951066443415580) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 66527500755045) (lf 1035945568885194806) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10403029131) (lf 3293521) (lf 5903597691702104670220) (lf 10403029131)) (node (lf 96218744414351) (lf 963872583764852794) (lf 8191201130125690634266) (lf 96218744414351)) (node (lf 16443449493) (lf 136353133035596) (lf 16443449493) (lf 16443449493)) (node (lf 1957999) (lf 1135030259721961550) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 3506559) (lf 7969822179145682452492) (lf 14161240211)) (node (lf 11511025036863824265240) (lf 1026940570868416602) (lf 8117540260117842952228) (lf 11511025036863824265240)) (node (lf 104576584816600607743361050) (lf 8264979109117012951084) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16443547829) (lf 124804099604494) (lf 16443547829) (lf 16443547829))) (node (node (lf 51129505521685) (lf 1105998) (lf 8117414147233648443406) (lf 51129505521685)) (node (lf 97926681079912863791333380) (lf 837765192095219740) (lf 8191345264005464424508) (lf 97926681079912863791333380)) (node (lf 53332689952801) (lf 9298167915131978907694) (lf 53332689952801) (lf 53332689952801)) (node (lf 140204511772894) (lf 1022407286104293408) (lf 140204511772894) (lf 140204511772894)))) (node (node (node (lf 106501) (lf 3260721) (lf 1022435875017654328) (lf 106501)) (node (lf 15637749925) (lf 1144009971790233646) (lf 999881586956959766) (lf 15637749925)) (node (lf 8707854107422429315212) (lf 119858310889516) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136904835899593) (lf 9371864826031473524794) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 112709673787531) (lf 3342685) (lf 8117234002149041668108) (lf 112709673787531)) (node (lf 3959873587) (lf 1144016568860000314) (lf 738678303980027936) (lf 3959873587)) (node (lf 52232641372183) (lf 136354072559706) (lf 52232641372183) (lf 52232641372183)) (node (lf 15973843176) (lf 9298167939321234718810) (lf 15973843176) (lf 15973843176))) (node (node (lf 963853893275631750) (lf 98959536390149) (lf 8191291194421656813580) (lf 963853893275631750)) (node (lf 94905178124558541550600218) (lf 1117018060839911524) (lf 972868784883220518) (lf 94905178124558541550600218)) (node (lf 68725718605901) (lf 8265105209906579554348) (lf 68725718605901) (lf 68725718605901)) (node (lf 17114783975) (lf 1022405086275698708) (lf 17114783975) (lf 17114783975))) (node (node (lf 1297089471455658008) (lf 17046741118) (lf 6125012668180596998164) (lf 1297089471455658008)) (node (lf 127008023060679) (lf 1008905279020367900) (lf 8117504250012521594950) (lf 127008023060679)) (node (lf 123710025179297) (lf 837768491972378676) (lf 123710025179297) (lf 123710025179297)) (node (lf 3383707) (lf 1130522264463933472) (lf 3383707) (lf 3383707)))) (node (node (node (lf 204807) (lf 3359035) (lf 124807723647038) (lf 204807)) (node (lf 12550791339) (lf 1035926879268028468) (lf 8117459187627968741398) (lf 12550791339)) (node (lf 12396644407632502259728) (lf 136351119769646) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1958125) (lf 9372080998813587701818) (lf 1958125) (lf 1958125))) (node (node (lf 95667109314694) (lf 3260777) (lf 7969687071156861091852) (lf 95667109314694)) (node (lf 93091568025198314593222676) (lf 117653516173317) (lf 972865486348337184) (lf 93091568025198314593222676)) (node (lf 9076798002144061571222) (lf 139654620758136) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 111830139851395718072385586) (lf 9372063008604333998182) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12416393367) (lf 117656670355484) (lf 8117243010447808053262) (lf 12416393367)) (node (lf 68723570860061) (lf 1144052852273938437) (lf 114354578505776) (lf 68723570860061)) (node (lf 1135030266232520908) (lf 810743594062610478) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 136904835801273) (lf 1022408384944848918) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 55528357437477) (lf 963864887183458348) (lf 8191075026037589147668) (lf 55528357437477)) (node (lf 7047159881) (lf 1008908577555300380) (lf 7047159881) (lf 7047159881)) (node (lf 1876195) (lf 1135006070466002996) (lf 1876195) (lf 1876195)) (node (lf 3293455) (lf 1022425978070679588) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1187973) (lf 3211591) (lf 1022439174492110918) (lf 1187973)) (node (lf 103915460010125) (lf 123154362794038) (lf 8191102050933888303130) (lf 103915460010125)) (node (lf 1728707) (lf 16643981366) (lf 1728707) (lf 1728707)) (node (lf 8389501029) (lf 9298185946023162839116) (lf 8389501029) (lf 8389501029))) (node (node (lf 14026940557) (lf 3424633) (lf 738667308863750156) (lf 14026940557)) (node (lf 9002857885867424645268) (lf 981902375437156438) (lf 999889283538354212) (lf 9002857885867424645268)) (node (lf 136903762043081) (lf 7896017206044386557996) (lf 136903762043081) (lf 136903762043081)) (node (lf 9224480056518695862450) (lf 1022424876948422668) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 119857170497674) (lf 139646432673797) (lf 747675607630135310) (lf 119857170497674)) (node (lf 69823216672815) (lf 17046683676) (lf 7674737348549831868472) (lf 69823216672815)) (node (lf 140202699612375) (lf 837765193437495342) (lf 140202699612375) (lf 140202699612375)) (node (lf 2072701) (lf 1022405086678351898) (lf 2072701) (lf 2072701))) (node (node (lf 8412526037914533249156) (lf 1135001672419213317) (lf 846758097967349780) (lf 8412526037914533249156)) (node (lf 13758980291) (lf 126450682937372) (lf 13758980291) (lf 13758980291)) (node (lf 9003056068993060733092) (lf 9298276004821570879540) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3375389) (lf 137999849865254) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597573) (lf 3309867) (lf 124809065988144) (lf 1597573)) (node (lf 3825541159) (lf 1008901983103090734) (lf 8117261029244364079126) (lf 3825541159)) (node (lf 114912724082829) (lf 1035953265466703900) (lf 114912724082829) (lf 114912724082829)) (node (lf 108807751456828358694338600) (lf 1026943867054456886) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11476787339) (lf 3178841) (lf 639588117061419020) (lf 11476787339)) (node (lf 1071952929991475342) (lf 1008908577555300357) (lf 8191237158922709663770) (lf 1071952929991475342)) (node (lf 1098999269854691524) (lf 14630469710) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8523735119) (lf 1144052852273938510) (lf 8523735119) (lf 8523735119))) (node (node (lf 10182728842672787832836) (lf 95666571689989) (lf 846753699920838668) (lf 10182728842672787832836)) (node (lf 12416622745) (lf 1144034161046044762) (lf 990883183661023270) (lf 12416622745)) (node (lf 122610379350171) (lf 9371783753541599313964) (lf 122610379350171) (lf 122610379350171)) (node (lf 8121147495) (lf 137998239252494) (lf 8121147495) (lf 8121147495))) (node (node (lf 33537050976269) (lf 15033491552) (lf 1044913185855356942) (lf 33537050976269)) (node (lf 15369543875) (lf 981880382318559260) (lf 999906875724562494) (lf 15369543875)) (node (lf 53332555800609) (lf 9298276001523035996206) (lf 53332555800609) (lf 53332555800609)) (node (lf 8523849825) (lf 137999447097376) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 1155205) (lf 3424565) (lf 882808887701962812) (lf 1155205)) (node (lf 3020251171) (lf 837768490630152197) (lf 8117396137233185439766) (lf 3020251171)) (node (lf 52232238784527) (lf 138550008840236) (lf 52232238784527) (lf 52232238784527)) (node (lf 9150634525732254580904) (lf 8412679170193105797178) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 918813498284261508) (lf 3375461) (lf 6124994649384040972300) (lf 918813498284261508)) (node (lf 12550824099) (lf 981896874993221639) (lf 747685503234785312) (lf 12550824099)) (node (lf 119311441748119) (lf 126458870415456) (lf 119311441748119) (lf 119311441748119)) (node (lf 15839592656) (lf 9371972930014716657754) (lf 15839592656) (lf 15839592656))) (node (node (lf 1677910037) (lf 3624108037) (lf 8191345237617185357836) (lf 1677910037)) (node (lf 103916399583387) (lf 1144039658134208517) (lf 8191246172719034187814) (lf 103916399583387)) (node (lf 53332555702301) (lf 8486484153190006341676) (lf 53332555702301) (lf 53332555702301)) (node (lf 2039929) (lf 1022418280415428628) (lf 2039929) (lf 2039929))) (node (node (lf 15100813465) (lf 783720902222528556) (lf 693635710636474388) (lf 15100813465)) (node (lf 1035945575462789254) (lf 1144013269854748700) (lf 8560280160873489334360) (lf 1035945575462789254)) (node (lf 123709890896033) (lf 8412553066105004310580) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260681) (lf 1130525562998865952) (lf 3260681) (lf 3260681)))) (node (node (node (lf 598021) (lf 3506491) (lf 138003205521470) (lf 598021)) (node (lf 6862972516324592599178) (lf 1135006071204577332) (lf 6125039693076896153626) (lf 6862972516324592599178)) (node (lf 15101206733) (lf 102266661453876) (lf 15101206733) (lf 15101206733)) (node (lf 1941675) (lf 1135019264605536332) (lf 1941675) (lf 1941675))) (node (node (lf 3288473615) (lf 3441003) (lf 720652909414711308) (lf 3288473615)) (node (lf 103915996995733) (lf 119855693643854) (lf 8117450185926272122912) (lf 103915996995733)) (node (lf 1777753) (lf 6862972516317008347180) (lf 1777753) (lf 1777753)) (node (lf 2007251) (lf 1022395190134030348) (lf 2007251) (lf 2007251))) (node (node (lf 14563877013) (lf 123151744991237) (lf 6936669404126758780942) (lf 14563877013)) (node (lf 68723570745373) (lf 11677319196) (lf 127550328651824) (lf 68723570745373)) (node (lf 69825498701915) (lf 9297969756748374245422) (lf 69825498701915) (lf 69825498701915)) (node (lf 9187586568371679461560) (lf 1022418280549646358) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 88255274378863047984037892) (lf 981879285827190828) (lf 747678906165018644) (lf 88255274378863047984037892)) (node (lf 15638012103) (lf 112155421147164) (lf 15638012103) (lf 15638012103)) (node (lf 1876069) (lf 8265123228703135580212) (lf 1876069) (lf 1876069)) (node (lf 3227925) (lf 1022438072698765348) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1253521) (lf 3440973) (lf 1022438075651555408) (lf 1253521)) (node (lf 1062944631225090188) (lf 126452897726518) (lf 972862187813339162) (lf 1062944631225090188)) (node (lf 14430134419) (lf 12482887738) (lf 14430134419) (lf 14430134419)) (node (lf 8389500973) (lf 1008923970718318670) (lf 8389500973) (lf 8389500973))) (node (node (lf 1543675923) (lf 3375485) (lf 8191093036038052151308) (lf 1543675923)) (node (lf 31339772698647) (lf 1026938371710943318) (lf 846766894060372004) (lf 31339772698647)) (node (lf 15101272217) (lf 9297969755648862617644) (lf 15101272217) (lf 15101272217)) (node (lf 8121131061) (lf 1022438071088152588) (lf 8121131061) (lf 8121131061))) (node (node (lf 18143888236565) (lf 11543830572) (lf 846754799298150414) (lf 18143888236565)) (node (lf 1540280) (lf 837764092583575580) (lf 8117504242315940200504) (lf 1540280)) (node (lf 139653010940122) (lf 8412553062806469427246) (lf 139653010940122) (lf 139653010940122)) (node (lf 114852565098911132447113276) (lf 1022418280818081818) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 30239724216359) (lf 1144008872278605868) (lf 882786895388983316) (lf 30239724216359)) (node (lf 14698504331) (lf 981902372551442460) (lf 14698504331) (lf 14698504331)) (node (lf 108203214782563847118798918) (lf 963872580610506806) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178785) (lf 1022431475763118118) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1204363) (lf 3506477) (lf 138003608223792) (lf 1204363)) (node (lf 7046766629) (lf 1035923580733145134) (lf 8117288050842128351254) (lf 7046766629)) (node (lf 121510062301325) (lf 1144040757645852700) (lf 121510062301325) (lf 121510062301325)) (node (lf 16712016103) (lf 1144039658134208566) (lf 16712016103) (lf 16712016103))) (node (node (lf 7453250302387237781643) (lf 3293529) (lf 6051198665889813790732) (lf 7453250302387237781643)) (node (lf 26941189365777) (lf 1026922978682372154) (lf 8117540254620284813338) (lf 26941189365777)) (node (lf 1098999269451923604) (lf 16912449614) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2089199) (lf 8412724221582542372950) (lf 2089199) (lf 2089199))) (node (node (lf 12147957909) (lf 117656804573189) (lf 8191201122429109239820) (lf 12147957909)) (node (lf 16711622825) (lf 1026943869403299936) (lf 828753595062485030) (lf 16711622825)) (node (lf 9224371956933029675162) (lf 9150503889449974857772) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523800663) (lf 1022435872199081998) (lf 8523800663) (lf 8523800663))) (node (node (lf 85837127663781805736280076) (lf 16643981317) (lf 8117459183229922230286) (lf 85837127663781805736280076)) (node (lf 8412634141899923931268) (lf 1116988373152940060) (lf 999913472794427454) (lf 8412634141899923931268)) (node (lf 6510288977) (lf 918833285130797108) (lf 6510288977) (lf 6510288977)) (node (lf 211114555015264) (lf 1022420480244023328) (lf 211114555015264) (lf 211114555015264)))) (node (node (node (lf 122887) (lf 3424567) (lf 1022431477239513148) (lf 122887)) (node (lf 3959775267) (lf 963869285229969460) (lf 7969840199041750106134) (lf 3959775267)) (node (lf 100949364644900102929465414) (lf 102266258800686) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 892971) (lf 8412697184591615311930) (lf 892971) (lf 892971))) (node (node (lf 1171471) (lf 3506533) (lf 8191029985643268849676) (lf 1171471)) (node (lf 33538930286613) (lf 1026932874152804428) (lf 936836688792387616) (lf 33538930286613)) (node (lf 119311441649815) (lf 126459138850916) (lf 119311441649815) (lf 119311441649815)) (node (lf 958515) (lf 9298185957018279116896) (lf 958515) (lf 958515))) (node (node (lf 2214797333) (lf 102263507337244) (lf 6124985643284297842702) (lf 2214797333)) (node (lf 9224218816401005428890) (lf 1135033558861054054) (lf 936849882931986480) (lf 9224218816401005428890)) (node (lf 15101305051) (lf 9298167914032467279916) (lf 15101305051) (lf 15101305051)) (node (lf 66527500640313) (lf 1022431474555158548) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11208532131) (lf 94566925910060) (lf 6125039689778361270292) (lf 11208532131)) (node (lf 5436416071) (lf 117653515976732) (lf 5436416071) (lf 5436416071)) (node (lf 1013431976714764448) (lf 8043699249423435006004) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3195149) (lf 124805575999524) (lf 3195149) (lf 3195149)))) (node (node (node (lf 598041) (lf 3547567) (lf 1022435875822960708) (lf 598041)) (node (lf 26941055082509) (lf 102263641554998) (lf 720660606935629850) (lf 26941055082509)) (node (lf 15101206673) (lf 138550545711156) (lf 15101206673) (lf 15101206673)) (node (lf 1958059) (lf 8412697194487219961932) (lf 1958059) (lf 1958059))) (node (node (lf 5435957261) (lf 3285391) (lf 7674566187574735667212) (lf 5435957261)) (node (lf 101716973625493) (lf 136347495546885) (lf 8191345248612301635616) (lf 101716973625493)) (node (lf 12691792317210438467608) (lf 8264925065921484406828) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2023635) (lf 1022405085738827788) (lf 2023635) (lf 2023635))) (node (node (lf 1269787) (lf 125353251864604) (lf 6125039686479826386958) (lf 1269787)) (node (lf 103916399665325) (lf 639004) (lf 999920069864292400) (lf 103916399665325)) (node (lf 52232909938767) (lf 963865983540707374) (lf 52232909938767) (lf 52232909938767)) (node (lf 1024123) (lf 1022425977131155478) (lf 1024123) (lf 1024123))) (node (node (lf 99517413499043) (lf 1008900883591462956) (lf 81368021598228) (lf 99517413499043)) (node (lf 14564335817) (lf 1035940071326973980) (lf 14564335817) (lf 14564335817)) (node (lf 107598382910851810972958756) (lf 9371927873127721943092) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3162391) (lf 124805710217254) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1646745) (lf 3408207) (lf 1130524467245318232) (lf 1646745)) (node (lf 1433647) (lf 138547391594550) (lf 828746997992718362) (lf 1433647)) (node (lf 14564352197) (lf 136351925076026) (lf 14564352197) (lf 14564352197)) (node (lf 1941709) (lf 1135024762163740750) (lf 1941709) (lf 1941709))) (node (node (lf 10134659219) (lf 3473789) (lf 8560036924712169029644) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 1135024762902249558) (lf 882795691482005540) (lf 93696104730989123407855638)) (node (lf 9150593986187843141784) (lf 981879282806997036) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16980582645) (lf 1044959917515800588) (lf 16980582645) (lf 16980582645))) (node (node (lf 15944730714125) (lf 12080685108) (lf 990869989521489934) (lf 15944730714125)) (node (lf 12617973920) (lf 981879282806915100) (lf 8191345261806441168952) (lf 12617973920)) (node (lf 53332690051161) (lf 8043699246124900122670) (lf 53332690051161) (lf 53332690051161)) (node (lf 1139548161054572732) (lf 1022424877887946778) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 88859811084653856798556166) (lf 810743599364210734) (lf 999880487445446676) (lf 88859811084653856798556166)) (node (lf 42336231399437) (lf 1135024762163740700) (lf 42336231399437) (lf 42336231399437)) (node (lf 135805324288199) (lf 1116994970222805046) (lf 135805324288199) (lf 135805324288199)) (node (lf 3326241) (lf 1022439172344627238) (lf 3326241) (lf 3326241)))))) (node (node (node (node (node (lf 155659) (lf 3309861) (lf 124807186710576) (lf 155659)) (node (lf 8486285992611741450374) (lf 837765197262700590) (lf 8191246162823429537812) (lf 8486285992611741450374)) (node (lf 51132458639373) (lf 1135026961187029020) (lf 51132458639373) (lf 51132458639373)) (node (lf 9076870068535266394278) (lf 1135019264605519926) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1812045835) (lf 3211601) (lf 1044959922884509788) (lf 1812045835)) (node (lf 34637770711055) (lf 918836587491065914) (lf 7674692296060883664922) (lf 34637770711055)) (node (lf 14832836757) (lf 119860458373196) (lf 14832836757) (lf 14832836757)) (node (lf 16980484301) (lf 1135026961187029070) (lf 16980484301) (lf 16980484301))) (node (node (lf 12013723795) (lf 3408255) (lf 999876089398820876) (lf 12013723795)) (node (lf 66524279136309) (lf 1008926172358901850) (lf 1044925280483262500) (lf 66524279136309)) (node (lf 104576584825608357357961290) (lf 837764093925867564) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2072821) (lf 1022407284896333838) (lf 2072821) (lf 2072821))) (node (node (lf 51131384569883) (lf 12483354682) (lf 8117396132835138928654) (lf 51131384569883)) (node (lf 8338874188302428700867) (lf 1144008871808172060) (lf 7969885255928744820796) (lf 8338874188302428700867)) (node (lf 6510338137) (lf 9371909855430677545006) (lf 6510338137) (lf 6510338137)) (node (lf 115457101795695841518534718) (lf 1130524463084568602) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1597603) (lf 3178801) (lf 1022424879901212728) (lf 1597603)) (node (lf 12416524455) (lf 1135002772535476270) (lf 8191102048734865047574) (lf 12416524455)) (node (lf 8117504253868195217548) (lf 11543167020) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16712016101) (lf 8043699252721969889338) (lf 16712016101) (lf 16712016101))) (node (node (lf 81000833945388945089052676) (lf 3473755) (lf 666609714825691148) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 1135009369605242938) (lf 6125057710773940551712) (lf 1466419)) (node (lf 48934106488855) (lf 138552827412566) (lf 48934106488855) (lf 48934106488855)) (node (lf 16040927441) (lf 9372081014206750490710) (lf 16040927441) (lf 16040927441))) (node (node (lf 10256777027746147745798) (lf 94566925828124) (lf 8191237151226128269324) (lf 10256777027746147745798)) (node (lf 34638576050203) (lf 1144037459580928096) (lf 882796790993633318) (lf 34638576050203)) (node (lf 53332555817037) (lf 1035922479140945964) (lf 53332555817037) (lf 53332555817037)) (node (lf 17114800375) (lf 1044959917650018318) (lf 17114800375) (lf 17114800375))) (node (node (lf 53328528777233) (lf 16912449543) (lf 675621312126959636) (lf 53328528777233)) (node (lf 98530627489893313900199942) (lf 918833285130780700) (lf 8191246189211708604484) (lf 98530627489893313900199942)) (node (lf 123710025212113) (lf 1135006070465806388) (lf 123710025212113) (lf 123710025212113)) (node (lf 3416479) (lf 1022425977802244128) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1237127) (lf 3227961) (lf 1022438074309378108) (lf 1237127)) (node (lf 12550774955) (lf 1026919677798285317) (lf 990874387568115734) (lf 12550774955)) (node (lf 53331750395977) (lf 123156980039726) (lf 53331750395977) (lf 53331750395977)) (node (lf 811051) (lf 9298185936127558189114) (lf 811051) (lf 811051))) (node (node (lf 79174434898054) (lf 3457383) (lf 6789095450437302304780) (lf 79174434898054)) (node (lf 93091568025198314593337364) (lf 1135019265209892940) (lf 8191201133424225517600) (lf 93091568025198314593337364)) (node (lf 135804116066455) (lf 138553901154406) (lf 135804116066455) (lf 135804116066455)) (node (lf 811091) (lf 9298194966416557129828) (lf 811091) (lf 811091))) (node (node (lf 5973155865) (lf 5234720773) (lf 6051207674188580175886) (lf 5973155865)) (node (lf 68723570860085) (lf 1135043454465704056) (lf 999902477677985840) (lf 68723570860085)) (node (lf 15101305037) (lf 9298276000423524368428) (lf 15101305037) (lf 15101305037)) (node (lf 136905641238745) (lf 1022401787874983958) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12013887651) (lf 837764097751072812) (lf 7674566191972782178324) (lf 12013887651)) (node (lf 7047028805) (lf 918836583665713180) (lf 7047028805) (lf 7047028805)) (node (lf 843875) (lf 963869282075787316) (lf 843875) (lf 843875)) (node (lf 3211535) (lf 124805576114212) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1253511) (lf 3293509) (lf 1022435875957178438) (lf 1253511)) (node (lf 90673421238057828838834188) (lf 119855693643830) (lf 8117306067439661121562) (lf 90673421238057828838834188)) (node (lf 6107586579) (lf 14630469686) (lf 6107586579) (lf 6107586579)) (node (lf 1663147) (lf 8412724216084984234060) (lf 1663147) (lf 1663147))) (node (node (lf 10805715087) (lf 3506547) (lf 6125057699778824273932) (lf 10805715087)) (node (lf 9002857885867424759956) (lf 139646433083397) (lf 8560036937906308562980) (lf 9002857885867424759956)) (node (lf 15101272279) (lf 6862999537914772619308) (lf 15101272279) (lf 15101272279)) (node (lf 1859795) (lf 1022418279878557708) (lf 1859795) (lf 1859795))) (node (node (lf 10404369013426299748362) (lf 138546786828293) (lf 6125057700878335901710) (lf 10404369013426299748362)) (node (lf 34638576148527) (lf 15435874332) (lf 972878680487870520) (lf 34638576148527)) (node (lf 123710025195735) (lf 1135002771930923054) (lf 123710025195735) (lf 123710025195735)) (node (lf 2089211) (lf 1022439171270885398) (lf 2089211) (lf 2089211))) (node (node (lf 125906229502117) (lf 1035922481355735084) (lf 828743699457835028) (lf 125906229502117)) (node (lf 5302231115) (lf 119852807864348) (lf 5302231115) (lf 5302231115)) (node (lf 9003074085041039229124) (lf 9371972909123995729972) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326231) (lf 1022420480646676518) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 124807723647024) (lf 1138821)) (node (lf 1384489) (lf 963865986829303854) (lf 8191345242015231868948) (lf 1384489)) (node (lf 100344827939109294114947084) (lf 1117015860944044060) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 57731273498697) (lf 1144031961552699446) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11476770955) (lf 3342673) (lf 6124958620587021942796) (lf 11476770955)) (node (lf 131403384938639) (lf 963872583899070522) (lf 990876586591371290) (lf 131403384938639)) (node (lf 16443482309) (lf 138552156323916) (lf 16443482309) (lf 16443482309)) (node (lf 8523735143) (lf 1144037459110920270) (lf 8523735143) (lf 8523735143))) (node (node (lf 7748434236364146507923) (lf 3539327) (lf 8117396131735627300876) (lf 7748434236364146507923)) (node (lf 11511308765289750265880) (lf 1117012563281772634) (lf 8191345250811324891172) (lf 11511308765289750265880)) (node (lf 104576584825607806998102042) (lf 8412553061706957799468) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2007221) (lf 1022418280012775438) (lf 2007221) (lf 2007221))) (node (node (lf 33537319477261) (lf 14362001413) (lf 972855590743687182) (lf 33537319477261)) (node (lf 11953940559313576148996) (lf 918829986595848220) (lf 8560289152679581302844) (lf 11953940559313576148996)) (node (lf 6510338081) (lf 9371954891426951331886) (lf 6510338081) (lf 6510338081)) (node (lf 140204511707358) (lf 1130493677161185312) (lf 140204511707358) (lf 140204511707358)))) (node (node (node (lf 172037) (lf 3309873) (lf 1022438074040942648) (lf 172037)) (node (lf 15637881001) (lf 1144009971924451374) (lf 6936804516513626652694) (lf 15637881001)) (node (lf 8707854109071898083468) (lf 123156845821996) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136904835899561) (lf 1026922976333381690) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 112711552835723) (lf 3277151) (lf 8191020978444014092300) (lf 112711552835723)) (node (lf 12550840499) (lf 963882479369502796) (lf 8117306070738196004896) (lf 12550840499)) (node (lf 103367511432038939215151174) (lf 138553095848026) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 130857723298000) (lf 9371954915616207143002) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 117657945956486) (lf 98964972404764) (lf 8117540246923703418892) (lf 117657945956486)) (node (lf 94905178115550791936065562) (lf 1135032458745249797) (lf 990883183661137958) (lf 94905178115550791936065562)) (node (lf 51133398229021) (lf 9298122878036193493036) (lf 51133398229021) (lf 51133398229021)) (node (lf 17114783959) (lf 1022407285298987028) (lf 17114783959) (lf 17114783959))) (node (node (lf 1297089471455658000) (lf 17046683655) (lf 693635709696950292) (lf 1297089471455658000)) (node (lf 963880284776317062) (lf 1026919677798285340) (lf 8191345269503022563398) (lf 963880284776317062)) (node (lf 123710025113761) (lf 7896044232040197341236) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178761) (lf 1022438072430329888) (lf 3178761) (lf 3178761)))) (node (node (node (lf 139269) (lf 3391803) (lf 138001997414462) (lf 139269)) (node (lf 11745452171) (lf 1116991672560844852) (lf 8191246163922941165590) (lf 11745452171)) (node (lf 12396644407632368042000) (lf 138550143057966) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1941731) (lf 981896874993238092) (lf 1941731) (lf 1941731))) (node (node (lf 1187857) (lf 3309929) (lf 8117261023746805940236) (lf 1187857)) (node (lf 103916265447603) (lf 117656670355534) (lf 990879885126254624) (lf 103916265447603)) (node (lf 9076770979996205891734) (lf 139654889193596) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023669) (lf 9372081023002843512934) (lf 2023669) (lf 2023669))) (node (node (lf 14563877015) (lf 117656804573212) (lf 8191029986742780477454) (lf 14563877015)) (node (lf 33538661785629) (lf 1144052852743716988) (lf 118753161887792) (lf 33538661785629)) (node (lf 1826911) (lf 6862999539014284247086) (lf 1826911) (lf 1826911)) (node (lf 1121531563521933528) (lf 1130494776001740822) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 55528894308389) (lf 963864887317676076) (lf 6125057704176870785044) (lf 55528894308389)) (node (lf 13490512069) (lf 1116994970222805020) (lf 13490512069) (lf 13490512069)) (node (lf 1892579) (lf 8265105214304626065460) (lf 1892579) (lf 1892579)) (node (lf 3326223) (lf 1022431475628900388) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1253509) (lf 3260743) (lf 1130525565549002822) (lf 1253509)) (node (lf 130304812884133) (lf 125353251864630) (lf 828746997589999642) (lf 130304812884133)) (node (lf 1728659) (lf 16912449590) (lf 1728659) (lf 1728659)) (node (lf 7315693645) (lf 9371972922318135263308) (lf 7315693645) (lf 7315693645))) (node (node (lf 14027071633) (lf 3449251) (lf 7231862344203410636812) (lf 14027071633)) (node (lf 31339772796951) (lf 981902375571374166) (lf 6936804524210208047140) (lf 31339772796951)) (node (lf 136903762043033) (lf 8043591158634331406380) (lf 136903762043033) (lf 136903762043033)) (node (lf 2007157) (lf 1022425976460066828) (lf 2007157) (lf 2007157))) (node (node (lf 119859250946194) (lf 139646903238684) (lf 8117315068041846112270) (lf 119859250946194)) (node (lf 1432213954964701238) (lf 783720896249823260) (lf 7969885253729721565240) (lf 1432213954964701238)) (node (lf 1144037465621479638) (lf 7896044228741662457902) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 8389566557) (lf 1022407285701640218) (lf 8389566557) (lf 8389566557))) (node (node (lf 8412526040113556504708) (lf 1135001673023848492) (lf 7674692292762348781588) (lf 8412526040113556504708)) (node (lf 14698520779) (lf 136347495546908) (lf 14698520779) (lf 14698520779)) (node (lf 9003074083391570215076) (lf 9372062981116543303732) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440925) (lf 1022424878693253158) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138823) (lf 3375405) (lf 138003205521456) (lf 1138823)) (node (lf 7046766631) (lf 1026916379263352837) (lf 8191048005539336503318) (lf 7046766631)) (node (lf 121510062301381) (lf 1135032458745249820) (lf 121510062301381) (lf 121510062301381)) (node (lf 13282196222757233557544) (lf 1135030259721961526) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 13624270987) (lf 3211609) (lf 8117206980551277395980) (lf 13624270987)) (node (lf 130853629149326) (lf 1008908580038639674) (lf 8117459189826991996954) (lf 130853629149326)) (node (lf 990910679371776148) (lf 15033172046) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 8523735087) (lf 8265123247394833252438) (lf 8523735087) (lf 8523735087))) (node (node (lf 10182836929063844724740) (lf 9060139013) (lf 7674692288364302270476) (lf 10182836929063844724740)) (node (lf 16711622837) (lf 1144034161180262490) (lf 999890383049981990) (lf 16711622837)) (node (lf 122610245066907) (lf 918828887218683948) (lf 122610245066907) (lf 122610245066907)) (node (lf 8121147479) (lf 1022424877082640398) (lf 8121147479) (lf 8121147479))) (node (node (lf 51129237020685) (lf 15301640197) (lf 7305793436785970806798) (lf 51129237020685)) (node (lf 13758963909) (lf 1008901980485435420) (lf 936857579513495614) (lf 13758963909)) (node (lf 6510321745) (lf 9372062977818008420398) (lf 6510321745) (lf 6510321745)) (node (lf 8523817057) (lf 828750299010629664) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 1220741) (lf 3473717) (lf 1022424880169648188) (lf 1220741)) (node (lf 3959791659) (lf 837768495663366196) (lf 8191183113528157863958) (lf 3959791659)) (node (lf 52232104534087) (lf 139649520484396) (lf 52232104534087) (lf 52232104534087)) (node (lf 893027) (lf 9298122885732774887482) (lf 893027) (lf 893027))) (node (node (lf 7527046280383705464964) (lf 3391845) (lf 6936651388628737638412) (lf 7527046280383705464964)) (node (lf 12550824083) (lf 1008918473160097797) (lf 8117315077937450762272) (lf 12550824083)) (node (lf 122610110881991) (lf 136354475212896) (lf 122610110881991) (lf 122610110881991)) (node (lf 974965) (lf 9371981937213971415130) (lf 974965) (lf 974965))) (node (node (lf 2214797335) (lf 8925921308) (lf 8560280119092047478796) (lf 2214797335)) (node (lf 1126003273486450858) (lf 1144039658604183652) (lf 101159230963760) (lf 1126003273486450858)) (node (lf 68725987057693) (lf 9298140892434703007788) (lf 68725987057693) (lf 68725987057693)) (node (lf 8121032793) (lf 846758100450377748) (lf 8121032793) (lf 8121032793))) (node (node (lf 15100813457) (lf 810742494416699397) (lf 7969687075554907602964) (lf 15100813457)) (node (lf 1035945575395639430) (lf 102258474139676) (lf 8560289170271767347292) (lf 1035945575395639430)) (node (lf 123709622460577) (lf 9297996781644673400884) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293449) (lf 1044959918857977888) (lf 3293449) (lf 3293449)))) (node (node (node (lf 204817) (lf 3522875) (lf 127558583386174) (lf 204817)) (node (lf 1417261) (lf 1144013269854748677) (lf 720660605996105754) (lf 1417261)) (node (lf 123709085556881) (lf 117659824472116) (lf 123709085556881) (lf 123709085556881)) (node (lf 1958115) (lf 8265105227498765598796) (lf 1958115) (lf 1958115))) (node (node (lf 5435957263) (lf 3457387) (lf 6789122472035066576908) (lf 5435957263)) (node (lf 99517816152213) (lf 123151745400837) (lf 7969930276531855818784) (lf 99517816152213)) (node (lf 66526963769431) (lf 7527055302971760164908) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007219) (lf 1022398488668962828) (lf 2007219) (lf 2007219))) (node (node (lf 12416458905) (lf 123154228576284) (lf 693632412101591054) (lf 12416458905)) (node (lf 12685107381) (lf 12080021532) (lf 936857579513495600) (lf 12685107381)) (node (lf 53332690001999) (lf 9371756733043346669614) (lf 53332690001999) (lf 53332690001999)) (node (lf 1121531562716496056) (lf 846759199962005526) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 88255274414891845003001860) (lf 1008900880973791237) (lf 7231871355800711905300) (lf 88255274414891845003001860)) (node (lf 14027399365) (lf 981896874993221660) (lf 14027399365) (lf 14027399365)) (node (lf 57731139018789) (lf 8412697181293080428596) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277077) (lf 1022439172210409508) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1384593) (lf 3457357) (lf 1022439175163199568) (lf 1384593)) (node (lf 1062952877763674252) (lf 136347495350277) (lf 990876586591256602) (lf 1062952877763674252)) (node (lf 14698569923) (lf 119859250413626) (lf 14698569923) (lf 14698569923)) (node (lf 7315497005) (lf 1026938369496236110) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812111379) (lf 3391869) (lf 6936723446222775697420) (lf 1812111379)) (node (lf 34638307680295) (lf 1117010364258517078) (lf 7674692301558441803812) (lf 34638307680295)) (node (lf 16711884953) (lf 9371756731943835041836) (lf 16711884953) (lf 16711884953)) (node (lf 8389566565) (lf 1130524462145044492) (lf 8389566565) (lf 8389566565))) (node (node (lf 18143888236557) (lf 11677319173) (lf 78069486714894) (lf 18143888236557)) (node (lf 12617973920) (lf 918828887084204060) (lf 8191291218610912624696) (lf 12617973920)) (node (lf 139653010940118) (lf 9150422825756193669166) (lf 139653010940118) (lf 139653010940118)) (node (lf 139104664395965) (lf 846761398985261082) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 56628540153895) (lf 1144008871808172039) (lf 891794094777942036) (lf 56628540153895)) (node (lf 981896882577490058) (lf 1008923970718318620) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 108203214782563847118798886) (lf 981886979388424246) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211553) (lf 1022435873809694758) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1335435) (lf 3522861) (lf 127558583386160) (lf 1335435)) (node (lf 3825606697) (lf 1035923580867362862) (lf 6936714444521079078934) (lf 3825606697)) (node (lf 130306155323533) (lf 1144050653250650140) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638257865) (lf 1144040757645852726) (lf 15638257865) (lf 15638257865))) (node (node (lf 1155085) (lf 3342681) (lf 6124985642184786214924) (lf 1155085)) (node (lf 11215841098488869093392) (lf 1035930177802911802) (lf 8191327230915257237530) (lf 11215841098488869093392)) (node (lf 1098999269854576788) (lf 17046683726) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 1958063) (lf 8486511197877514797142) (lf 1958063) (lf 1958063))) (node (node (lf 810731505810817156) (lf 139647037456389) (lf 882782497342472204) (lf 810731505810817156)) (node (lf 16711622809) (lf 1035951068523839584) (lf 7231952430489609371686) (lf 16711622809)) (node (lf 9224371956933029609626) (lf 9298077842039919706156) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8523800631) (lf 1130522263255973902) (lf 8523800631) (lf 8523800631))) (node (node (lf 85837127663780156267462668) (lf 16643981319) (lf 8191246159524894654478) (lf 85837127663780156267462668)) (node (lf 1630279) (lf 1135002771930857500) (lf 999917870841004094) (lf 1630279)) (node (lf 53332287299617) (lf 963869282075590708) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162371) (lf 1130506871300915232) (lf 3162371) (lf 3162371)))) (node (node (node (lf 188423) (lf 3473719) (lf 972880880249536572) (lf 188423)) (node (lf 3959775243) (lf 981883680853491717) (lf 8191201127926667378710) (lf 3959775243)) (node (lf 100949364644900102929465358) (lf 112161863598126) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 909411) (lf 9371927876426256826426) (lf 909411) (lf 909411))) (node (node (lf 9961448974183116652550) (lf 3539301) (lf 5903651734897633214476) (lf 9961448974183116652550)) (node (lf 31339638464533) (lf 1035940073407561804) (lf 990879885126139936) (lf 31339638464533)) (node (lf 135804250415255) (lf 136354743648356) (lf 135804250415255) (lf 135804250415255)) (node (lf 974947) (lf 9371972933313251541088) (lf 974947) (lf 974947))) (node (node (lf 3825410069) (lf 102263641554972) (lf 6936642382528994508814) (lf 3825410069)) (node (lf 1126002723126591642) (lf 1135033558995271782) (lf 990893079265738800) (lf 1126002723126591642)) (node (lf 123709890977997) (lf 9371954890327439704108) (lf 123709890977997) (lf 123709890977997)) (node (lf 113643491687329514818043960) (lf 1022435872601735188) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 11476967587) (lf 94567060127788) (lf 720657307461222420) (lf 11476967587)) (node (lf 5973286983) (lf 119852807667740) (lf 5973286983) (lf 5973286983)) (node (lf 1013431976714698912) (lf 8265060178308352278580) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3244301) (lf 1022418281489170468) (lf 3244301) (lf 3244301)))) (node (node (node (lf 598057) (lf 3178821) (lf 1022438074846249028) (lf 598057)) (node (lf 33538393350157) (lf 112159112134710) (lf 7674566195271317061658) (lf 33538393350157)) (node (lf 1008921229187940496) (lf 139650057355316) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1859787) (lf 8486484170782192386124) (lf 1859787) (lf 1859787))) (node (node (lf 3288604689) (lf 3482023) (lf 7969714092754625363980) (lf 3288604689)) (node (lf 134702591025317) (lf 136348368306254) (lf 6789149506826970382372) (lf 134702591025317)) (node (lf 12691900407449987498008) (lf 8486285994806401679404) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 2023603) (lf 1130491476795719692) (lf 2023603) (lf 2023603))) (node (node (lf 50029725442067) (lf 126452763508764) (lf 720654008926339086) (lf 50029725442067)) (node (lf 12685058221) (lf 14362001436) (lf 846777889176649784) (lf 12685058221)) (node (lf 69825364451415) (lf 1008901980485500974) (lf 69825364451415) (lf 69825364451415)) (node (lf 1040507) (lf 1130512368188047382) (lf 1040507) (lf 1040507))) (node (node (lf 125905692565667) (lf 1026915279751708677) (lf 972858889278455828) (lf 125905692565667)) (node (lf 15638077641) (lf 1117004865827602460) (lf 15638077641) (lf 15638077641)) (node (lf 107598678076771388835266596) (lf 8486511179185817124916) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211543) (lf 137999849750566) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1646761) (lf 3440975) (lf 1022439175700070488) (lf 1646761)) (node (lf 26941189349391) (lf 138547525812278) (lf 8117396139432208695322) (lf 26941189349391)) (node (lf 14564352149) (lf 138550948364346) (lf 14564352149) (lf 14564352149)) (node (lf 1941677) (lf 1144031961552699470) (lf 1941677) (lf 1941677))) (node (node (lf 10403094675) (lf 3506557) (lf 846753699786522636) (lf 10403094675)) (node (lf 93696104730988573316399126) (lf 1144031962022789206) (lf 891802890870964260) (lf 93696104730988573316399126)) (node (lf 1794139) (lf 1008900880973873196) (lf 1794139) (lf 1794139)) (node (lf 16712114405) (lf 1022398488803180558) (lf 16712114405) (lf 16712114405))) (node (node (lf 33537051025429) (lf 442373) (lf 999877188910448654) (lf 33537051025429)) (node (lf 4765294659) (lf 1008900880973791260) (lf 891816085010497596) (lf 4765294659)) (node (lf 53332690051153) (lf 9298077843139431333934) (lf 53332690051153) (lf 53332690051153)) (node (lf 9335178535360133824700) (lf 1022425977399590938) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88859811120682653817520134) (lf 95666437537838) (lf 1044916484390240276) (lf 88859811120682653817520134)) (node (lf 51132458688525) (lf 1144031961552699420) (lf 51132458688525) (lf 51132458688525)) (node (lf 135805324288167) (lf 1135009369000722486) (lf 135805324288167) (lf 135805324288167)) (node (lf 3178789) (lf 1130525563401519142) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p36137 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdea59cc7690ece535c5868795163a13ac2db85ab16723ed2a05c03f0fbe049a7fcc1a305360dea6c5c6590d612c365868b0b01012ce62af85611ced2c7658d8b1d01010a6ea6a8c1729b208bc318861d0e9a0c7c14d87690eb6199432c876b0d622ce43ca8d8b281653941498b0b15362ca458d8a6f14320da411d81f929cd362e33286590ed6019422e80e929d60a5c8068f150416362c1418fec96731d9c33286591672535c22e80e91d7e0a5c2d0820b1b263c7c82a82871ff10a6e18f94d90c6208bca6a8c170ece199432c876b06e23e8c358829b1c92535c70e80e906ce0a5c6c9429b9f461da43b587950f0a3ed4a75845508ba169c14d8fb1161614b455e54eb9c820da470a54e99e163f7c1428feca9cf1c6c3478455157a2b6c33983e91041539632c86650526020414d80451436538e8068fed05063c52a70d3d110750a6e3b3831f29ae1dac9fd829b153a0dac50d54df89ca1ed603087b51135536ea6d87b2a9bb0f240a2859f09ca113c44c94db91d62222a6cc6590d590a6e3328659284a0204022829a900723ac40154d7966e2ce404054d58cb23dee31386ac9c3703a40404c17a9a61da4759876b1c8e305c0b187671d96386c7bd54d38ed21dac0b748a989d213320b8c71d0abe118c28488a911662154486832d0c861e1a0b7c171003a05ba70dc3691c3553462b08e7ca99f1a7c14b449f865a532c2874497892e1b5424f4479a9761484334847908ee09241228028a99b0adc15a9472a8031d9ca0054cb90ae217445554c98ece1cb4350878aa8ab1da4a2a54538eca514aa50d4a10f1522464778890a77711ac9dd53eda7da228a9ffc76302c614bc9ff54c790ba215aa62c83f2987237c463545d8c96517442954c186ca0de2a2cc76306d25162a5fd3f111e952f623185510a0d21ee482887aa8c3171ca3054bb8cbe1b9c29054b9874a17d2a5bc5350cee028c9f554b582f606348da548787b60202451c8a311a6521aa59c60b0d5552c61f7846b0a8214823f4c8f10fd152be3fd94ad8f6a0182423c8eb108d52ae44e884b9162212a258c4630961525e2739496a953139c2de54a788aa529633e86b0a9471dac3c754a18dbe0cdaa4fc1570641527634f86b0a937235c32554758d3e0a4a47bc76b0dd60ad415b94750a451e9e3d388f686771dac126833aa9330934334549788d21332a4ac6d70dd61262450c9051141524e03c807d0371524608281308f1f1a743c7446f8cf61dea236c46d08de00a2a47c76b0f210cfe3b5833e89a31dac3c744cb89a21b74265548d8b8e17e2a45c229044a17a2a33c67b28cd52262e785d3040d521e28386c70c955216207945110e61b1c3d6c7ad11a2192aa41c7752903192c47a890511a151fe43c88b3103951f630c86aca8f71dac19d47ab8f5622a2a3cc8f9114551de1fa947587e600a2a39c3f107da00a2a38d3ed114551be012816ca8db518c484546b8ba2174c014546991fa21de46f8876a8cf1dac383835b0ef5519612682969043171c32588d30f4e20844618907051617e421d87868f53171c42788530f4e1ea441088c311ae0a2c2fc84390c95208e411946391de23129e3d3c70c9551861d285f89127231c46f8892a89b1e1ca268288a8bf192c453945d91be235aa2dc65d0cb20cda9f2d3e50f0d51661568328a8af08ec1568330a8ab1c1c2a18778a8a715243838778a8a3141c20788a1120a21caa27c8a1120a23d2412c8df1049513641288df1215512e073837aa89308143518208a88f012410286a328191ed646e87b4a88b0e041d842ed807208940de81ec85c70b8c36b82eca8871f4ca20c8f30fed50fe06c81a8a87b040c08086eca8770abc19b54398dbe1bac26454378b5e1ac2259c4b309721bb2a1ac03702a60202a0cc60107aa5062a19c5cf0c0619a2a18c1bd03d550be1168634a85b1c3c173542b9f4e0ef47d4542982b60f84a12542784260864953541980925062a12c049044e0202a11c0ff023d4ac69588515255d508610f830ca83f1464334541d81fe054c08f541b87de19a2a0cc209004e0ecaa0bc04b07aa0202a0ac10d08d605b2a09c5cf0ece1cb4376541181fe0b7408f540f816602d43458272816700d4059480191e62002a04c049281150361128049037a0822a05c049044e50261048013010121ae478886aa80f1d9c393940088a3114404054058eba500c285832b11421af43d688f50ee9500e3ae884d10aa1eb43d588f51152142428586bb0c761dd2a00c6a50f154f863b183e902c64f843d6884d11424ffe19786cb0a194f863f6887327c206729fec7650d021c143bd53fb863a0c7c04053f98c6e1dd447a87ad109a238419486470d9918de31b863d0d9a0ca447288ef10a14fde27985bca7eb206443a93f3a79e192420853f1920a21329f7c76908d6146a9f6c7a7120d4fae22293e987ce103a9f3c76b048e0d6419d53cf8cee4f3a9f2d3d306594f2e2e286fb0ce24f2a9f1c76b06b61dec32a8336a7c3168c20753df8eca1a2438383630ef54f7615782eaa7b717342f353d98ed20fbc29053d7862e0b9a9eac5cd073617ba9e9c90727a323e442753cf8146099a9e6c2ab06514f2e0e885dea793192c48393c791f2234a9e2c7670f1d4f0e156832ea783241448153bf8f5624329dec0a303394eee2a1851aa773155c1f383a50879) (ReplayFast.packedGroup 6 0x187452582ef0f7a2c5c32c80490cca011414a876b0db22a8450f8a7506ce538a36cc6e3008e1b6402584cf0cb201243328045052a1d9c3b58a0f14ba28bc5038a0106d2226252ec6590092199402282950dc6011c36c804b099e283c3b3876b29d207e45418a5d06d6226682a8899209d283e02487670ed62c045478a631cda283a58bc6d90da24fec3a94b0783563a9c3f04a0b912e1f4e47987d2913319640228665052a011c25383a51ea63c0c7a7828314151ef6525829b29b220ec17784430c3a18cc3058065019e03b4077845d01d2116439a86d90da21d4c18086f70cda17542e286e30cca1dac58b85250ee6126424a811107120e74a2285d9004e22e445d88ef11be21d441b87bd1f5a3e5476f8f9f0b260b6c0f68f8f04ea2c823dec1110ee60c043b587350b361ef47148317113236fa3dec7690a5a14e474087bd07ce10323dec7bd202e05145838fc503651ef608883010cca1dac3de814520860b6c0f682751fa62c8612e8cf11a1a226615582c68f7b00b40d987f70ff223cc47587bd11322c1c78f9043010a0b6c05281ed04ba3f4a583c7690ece137c27284a1077e2c1a58bc6f70cda17143ad86e30da22c5c83e84951f623bdc0a285a1071251142ec906b11720efc47784e511f622643ba88eb031e141258bc7690a992c1e2b78d7920dd29b667b83471a29285660b87b08a0b1fe40d942ef8c3a18cc3a682ef01da117407484e9019e01943b487670ade0ed46bc8efb206240748378f25010a087c021850504fa0a0c1058ffe8a0b0a8c05f882f11621f32177c74d0c3a18cc30586650cb20bbc27d85ab09d629c4a0b8047008a012414a8505142a3d4c7b48f031ebe0a0c21d8a0a942b01145368f1b142a3c92536c505009219643328045052a29b450a90311c22407250ac4ad142929b602486590cca011414a90111c2240a250ac7690ece2b44580856115dd14160248045008e3c2c7a78ff31ffe12b421d8ad085df1bdc33685c50ece1d6c332865909d213dc0408047008a01245838295142a29b458b86930e4607e42fb8f0b1fc63f7c7a788c3118a0a1413f82ef11f223bc46988e31212192c36684630a0a1e1c5804b1796861e545904a6d94da1e545414b078ed21d9c5838795162d384617a82831401285651787951429381e07a81269af31d9c6bc8dff9bfe15442a985551cfd37fe6ff8e8f0aba3a8a6ffc55f0ac239d26bcc7690ece35e47578de99d02158c74b4d798ed21d9c4278d439d36155c744484f8ab2156c739483ba9b218cc52586590d6220ec4274d01829e04aa599c2a3061e20ae423882a965751043de4a7189f6295622e8080909f1b643688753109e199432c900d06f605640778081008a012414b8f151fda0a0c514484f909e5394040815906f520ee32c86b1149620ec42786650cb2295414b80e927f529563b3876b14aa29c4726836d1af129c61b483671b3129563b3876b1bfe2ccc711484f8ece1dac5a88aa906d229fa41dd4d90e9a1964358861d0c66182c14d85d51496199418b831f1076213c9fd9425008a2cfc53f829514e228a2427c6590d62199407680ef08ba03a413a82ed201a0a4c82a8fed1f463c542d082831b1920ee2ea81f1109e0204077883a909f27c45958a54907717540f885c50ece1d6c37186d9010203b422e8459109e0ed4680883b0242350c5958df11d8e37a26a1cd431d8e352a680c7690ece34045958d371a9615846944d018ed21d9c6f88ddb0ac23732427c6e30db23ed4090883b0a9e132474a483b86021d9c3ad876b1a0219c44278b2b1be237a438d883a909f1dac6db8e4303a23f4c2d08f8e90831c6c3918e229077369c11b87670eb6381c17e883b108223e442e884f121e0ca41a18df10d1e1e1a703c7690ece1d6c7088e231c2e381c34787870a4e0fa49f64da785560ab46d34d019a26350c6808d4b0e3e0ab4347878705fa24247ecc8ef10793ed63b487670dc61b64a6884cf0ade3f6480e90811f6a3bec12e85a11a79534637186d90a9e133474a50098df63fe64778fe991ca1b327e4c8eb11311f1647887c49f8b2264753c8eb0ff13a563b487671ef63ae474a855d1d4d3dee7bd94d11d313dee2af85631d0d3b1e38d868f099e13342a7839f0f0e51b42fa4e6d86d629c2723d4c310a537961b38e2291271c8425788930be9343e4438c1791e61ef259cc36916670dac6b34b2b83a23f2254ec34b068e26e2538c1f91fd90a6e32c8f7b1496196414d86330d59292e36c86590da218c43558a1b87ba1d3a14dcb39182e0a6c33286590ed61ac4356861d0e9a2ccc50d8a4b01da09dc18b8a711a1e36d2538c3471ff1292e18b8a4b27f62a6c1a38a4894972a741a38a4a9437199432c8d4128123fa46f28045165629c414a81f91435379637186d127f650d401d849a9a8303bc1bc4b3388861da43b3875b0cca1dac7658eb31c8e2cc45998ec701020c5c34780ed08ba11646f282771d7a3a447368d4103e215541f585270cee08dc1a18fc5290a097480454d581de020259cc29b182e1b4436c87510c6618c432c86b129aa2ce40d1837ca9ab2cc4599808101de0df27fccde5069a2eba60bc29b182d343e1a88d0e982f0c7c36c86d10ea605641be429b8db21b4414d875309ee3fe414d94d5182e19643588b398da21b643a886310c661d4c59c94e581de)) (q (ReplayFast.packedGroup 6 0x2d022fcc5f90e060abc45145f980c601c400982051e9e00e401a8fdf00760bbc3ad89810bf2208c1a889fd14b229341b681f925c6098487c4823806e00e44d989f5137227941b681f925c60b048ea45f980c601c40098205006a00e401d85f9135a1c7c47489fd1492293434b823306da17140fc932725c643e42eb825d0bee208c14448e980c601c40098205006a00e44748a1916520db40fc92e321f2097498948e98e3e19d4031807100260814037801103a204ac474836d12f123a615486f900724b8c91082f5058a17143ae8037007620e442e890111d21dd4366852508c21c0424e45f98eba00dc01a8039136627d44dc89e113ca1a5c1b6871f0df219b40fc92e321f247542fc8775032e249a7f1c353124d292e2e288b51066176c162860b06021d4241ec775162e14947d645f98552171447e88fb11be23bc463883d0bf217dc17d839f0c16175c15f8a4a9e9f173c7a74fdf848e09d27e9ce8f23653eee2e288b50bb6182c3564fb5a5de487c17a92e09037237c40d4fad89e6125a7d1c035007611542174f9f82fa3db27cad257237e05f486a4f8f926e14dc5354f5f84764f327a9d25521a605f48de4f4f8c3a1ca43d44f258c3a3c7e34d86ac9e2b1c043a84f0388c6157c284488191be2202747cda721b205f492d4da782ea062486448e38cda171437c875d006a00ec55688e3145a08ec155832907ca213448288b511ea17643ba852507f610b456548e3955a28b411d82ab06521a4ca2e40c980760bbc59885c50192182c30e8b3d11c61b4c37486610cae228c52986fb1b4e3a9ca0389ef169e19c40e8871b0d1e176c45a8905118217dc0f982929b4f238c064861d167a018c009803900e2289c1038a7d1d1e07e47dc48a3806e00e445148e38192187459e860b00760bbc598806f00da00dc01c8da711c61a7c75389ef280e1ac45a78f151e06294c381831705d21b7c3a98f1b8b6e06e2781c68f0e361d7c33885c50df6176c45a88b91176241447788df109a230440c88370bee07cc1498231049a2a9c15583431e053c5659e9407169e1a3c38d875f00de01b401b803900e201cc0e88a530e060c5c17182e914fa50241a083570dbe0a4c5538753046251641b485b710ae2c9442e890f15c6156c3c348e38192187459e860b00760bbc59885c5006e018c009803900e20a6c51382070d263a3c53e872303f23eec2fb88c11186241447c88b511c63c54381831705d20abc553836725c53c5630e8b3d14fa1c8c305803b05de2cc42e28037006a0044009803914a61bec15485db0d9a19c423089ef04ea1c0424d82470e823c2e15c86ec9e070cbc13382cb02fa25a2747c0c90c3a3a3c59e4e118ec608ec1b383289b4f032430e8b3d0c1600ec1778b310b8a384434f8ea713de19c4a038b4f0e361a3c7818a530df607442ed88b51176241446f88c1106e17dc0f9837906f60a4c1a08301049a0b146d38aa69e070c5c1bd4efb858a3b7e45d88df106d3a9e01a80391d37090c13a4e1181921874031801300e2289c1038e9b0192187459e8037006a00e453e81f9239e439c70892a69d4722e447788189d37032430e8b3d144e3a3e349860b00760bbc59885c5006e00e474d8a530e060c5c17182e914fa0d041af8357054e1c8c0fc89ef154e17dc119876306ce3a3a74dc0c90c3a2cf4349860b00760bbc59885c5006a00e40e889ef04ea09ec118824706822a9c3b182ab14fa1c8c0fc83671d2b17dc747ce4706513a2632e86b09cff20944294e7391de11847f44e6da3ea0afc9b04e2983a23f0a064c0c90cae1ab2708c18912d1362e1089000942b28540304d0d80c228540554a4b806e00ec8eb92010be6480a462c905109a0ca243fc03500721ab432e827481931c04064487d807200ec96f93210bae4c7a3d4c69b0c0d032614d80c9169e1d6e39386d18d3a1e2a064cae30192156c2b18b2515f6198e39584eb0e9d032606484398d3e1ab2064c695144e032453e871f0cc5032601d82ef1662018c009807113de032459e87290d36081430340c98ce2003c031806d0192289c00980710be2081c3688a7d00e6005403185f107621c6c11986950ebe00d401c836d03f210e4a26825b04ba43da368c07100c6004c2f8820700e600541d8871b0ce2289c119800f00da032434a875f00720d0453e836d03f210e43d481d128b2294c1ab8aa688731c6c34a875f06da07e48b392e508722082177c5cd05dd198e01a803904f60d041af8a5304ea1d7c1188247154e0dac3c382ab120e4f4419445e7918a23bc43f42ef8dfe189c2f3429b85de00d401c803b29b21874305829b14961da43b3875b0cca198c32c876b1b16110c13a8e1108aa10b4292887d0ece2c5c336803700721b943688d0d11470c5c174487d8b8a2c445a78aa7167a27bc5928ae3046e1c6c34786710aaa0fac45188f910fa230c483843f0bee1e1c05e828703e60a545134e11806e00ec37186d1154201b422f4d7989d21322686c6f70b8a1d9c3ad8ad106a207443ba8a0f0bb52c8646f88ba962f27d43ca89d895a329643ca8a44954313cc24d4a758d1e17d23d9c8eb0f66018252ed4db00c1283e45c88ef11f5281e0a6808085df0bbc6c54a0189ee1d4a44cc8950fbb23c43ee44fb89f6020241dd4c3114d1ef647c88e30d991b6621984a715a10bbe14d883b29b2) (q (ReplayFast.packedGroup 6 0x17342f445ed8b9a17b2303c5cf0c0d18162e7860483d300e40f441f1807207c20f6c03903d907be01c81ee873b00ec1ce43378ed60cda19cc76b06710cf63b5833c8bd717342f545ef8b9a17ba3bfc7650efd1dee3b2877a8ef31d943bc4a9f808a2a7a472c75d11c9405e3b494b085df19e41774ea78cfe3a9a808c7692975403602494889fe719443268ff29fff1d9c7f9c7270f151e7e3cf800c9fdb0bcc9994fbb812e19a27d6c51502dd3ae61d985d1070a1bb274ac47308ea00a258fc6610cbe0274a354adb8d1e17da550c75f0d2a10fc3c38883a77e220a54fc0e914390e0e1c183b095131b4c36d874e943b025c0634a01808a012414a49e5993a158c65349038dfe23a6313874e91cb1d843af8eb8909b213402584ca91af174c33081ed04e923463808a00918f4edc98785d7275523163958701117713a43a9484d8e56132c2668385076120f6234849a8eb31c0455047578eae1b3c3ac44fba24647ec0c492ce89f313e427d482382ea062486745f98e0211ac3764503a1b647140cb92ce886f45048fc843323ed0f9690591450866481a064d151211a05f489c406380e601c401c803700da01bc0648063087218741f2843706823eb4254c31705c510de039807100da01bc03184390c3a0f9430594071d4e03243ae803b05de140c381831711460a9c36f86eb0ea612a433a84370cea501c2fc8237135a208ca2c898090471bdc3ae80370076213448288f5163d208601b803b143917e6039807100da01bc1f29407155a00dc01d8aa1201912a63ae803b05de27944e189e113ea26f42e3871b0d1e1bdc1b485f911fa23ec47a88df11de241446388e5120629d4366878709522c5c27589cc8a070a6c039807100da01bc03184390c3a0f94305940701921d7401d82ef104219d42818437953629bc5948b37046e0da439194590b8e1a3c429885711be217446388d7121e29d43258787086e2b6a281c06d00e201bc21c861d00e6502434f83e50c16501c14982310cce22ec468850314660da4a2c883d10ae208c42e89008a071bdc2e286750eba074415588c50bb63eec1b488b9120a29cc477884d11c21c6c47d832f0d9a1dd40ae850308c214942908a6691a31bdc2e286750eba2a0452c8b4105521c8c0e885db1f7622e448288ef109a238447d93c30d9a1dd40ae850308c214942908b1491771bdc2e286750d3e1d7451b8a9f155a296c0e8871b0d1e0aa42ed8fbb151222ec48288df11822344481883714ea17dc32582c5086e0bc43c3483d8cea1d7437b883d15a2231611b81d1055623147dd483da01a2ab2410c07300e201b40378063087218741f2860b280e3a9c064875d137227944e189f50df2171c155871b0d1e26f41b485f911fa23ec47a88df11de241446388e5120629d43668787073e12a4230854f162e2734275872b099117e601d82ef13c219b43ae877511d22c5a1f2c69f049a50241494063819200ec177803700c6004c01c8071053617e44108703062e228c17182a70dbe1bac102834106be1d447a7860b107a1d6c74a83e51fd227fc1b48a2c9fd30dac1b38a809d2b26f44d98367138520f63ae8037007620f433a83e5046e0ca44268853120a237c47a88c71fd23a5450c4fe99fd229bc59488d38b8e234a7f4c75d006e00ec74ac6f7163f1dd450ec5250939234e349872320210f9633a875d006a00ec54d8a0514b62a7c2e286f7046607e434987230bee2304461890511f222d447a88d307ca176241ec9e5137a26cc4e185c70d261c8c0fc823b1d29208614d80c90bf23eb43ad882113fa28dc52c823b15a2208c47a8905109a5164519482380760bbc52486f70cda1d747f4482185361d6c06485f91f5a1d7401d82ef0df2208433a882314322a6c59b836b1ebe1e544268fed1635208e064829b0bf23eb4410875b00c6004c03881d1107a081450e8a05145a0da44114a1d9ffe08cc7a781d10cea1be43ae803925c607e45a08a9f0f2a51647f98b1e907b0a6c06485f91f5a208441e89fe9047095c411483d85361d6c41e8a1c87cb1dd4325852507ca0fec2168a86943b074406482571f5a208e01c836525e920863ad85f90eba00ec177882114322a6c4f08b3710fe0dac34b8f250c163d7c59488530b8e1c6c46f88c70bee07e453748218df21d6c2fc875d006a018c009803900e217143368823055208147a78821136628145168a1d10fe09d41b4868f0c1608c432e83290d6221344298795120a237c50988b511ea235c22a85d90eea192c1fd8a08904317e44108fff86ce0db4556482180c601c400982051e9e19b437c85f90eba00d401c8820904727fc3ad85f9104620f652d836b1501208e33685c50df21d6c2fc875d006a00e401d8823107a1a5c43f82750c1608c43338fff1ebe2134429890511be22d447a88d70bb21dd432583fb0a4a10b452f4fff8bf2296a410c823107a21fc13a860b04621974358901708aa3ffc34b871f153e2a1c54481f907ce208280bc6970e3e17143ae900d1ebe214c3ca88df163e231c808c1f90bed40363ca8a969fff3d7c7f9c84d1fdb241447a8fe991d21dd27d6c03500720d0413d8a9d146e0d444e148e98a4a238e01b803b1f5920f637c875d00760bbc01b89b3138627847af866d109a241447a883c896b1b5425a8752904700ec1778b3713ea21fc792860b11c6) (ReplayFast.packedGroup 6 0x1a648b3553184a651eaa97c24d29ed54b6098906b020e0ce2a95c81511e952bea5781a8aa530c5c1ba53d78e064f5aa93c66704ed5496156832aaa47053c097552181d610a2a8fc2270415547603b807b0371546e326865511f1516e36786d728b61e2aa8cc499092e1c2c1ce551788d21262415c82b054909be1378668aa2b052c095551383ce544634285eeaa1f08dc196550d893a05641ec84fcaa17091c19b5509855e1bb2a83ca5d0895541604a80ccaa07091ca7b550184a2094c23654ff811e02caa7ec1dd04e553ee0ab8080a5bf0fbc96f54f98a5e142aa7bc35720a94eee30d93baa03b40743299454a9eb1cb43508790a9e71a0430d87790e9e120c9ed54f187de1a0c1cd940f0b561092a77c46b092953b60748296a9d70e041d754e98a8211aca0793bb07360f8427e81550939539e2348494a9cb0e7424a54e3838a53761148204a9b750f4169811ea9b31c9c3c654d186a61dd2a5ed45f279952ee1c5886900c152e634087050ef1526e39584ed00fe01f403c870129350e66341839927b552c62a1877c8d9b1eac36653ed8d024fb2a50c0930189526e3a7941707b611a424d84cf292303f4095548b8e5e1e32a44c3e724a952162a385b8a90704140a6812aa8bb00941d85457836e4feaa28c4e90e9d513e279874ea87713cca1d544d852e0a641258208895f12bc44888a4a893054c08f5447849a0cdaa22d4190a15510604980cca7771a0c9dd543b8e021d3aa18d43d023d508e3d8882f054550762a385c2a833513c3ba541184460854478540f88d615041cd8494a8131e843e353ff82524fe63ee87a2a7db1c149ed53e58126031a9f0c7270f214f3629383e911b94f0e2a093eea5cb149c97253bf8d4a4f129ddc39b27b523ce22288f2a77308ec1a68775297e0cb29dbc7070ef94c8607480caa63f220445346878d0e152c3bc52f588c614b4972c3e90a0d4b7e29f851aa54f14f428d52558eba08ec1a69482a43f1bf43a8520b87d6141a903c1050255480e3d8882f0549480626584c908ea04aa8fbc60b0bb1475e2b384710a35473e3368774a37b08ec1985167846623627efc38107653d7e3d585069e071e7c3d14a4b8df6292a763c75f1d8d381e3b094849b4f14bc9f04d0d805a343223cc76908f1127e3b1849e95b71d84a284a758eba4fe246bc5cd11ad224e2e3889294e3116c538491387d24ffa0b8c76302e118e601a940e8c6f18e431b491181c25372482c721297123e63b394a091e71a449dc48f18b8e2b6a25ac6dd096917e63b485f89047063441148ef8316369a476c7631ebd23ae01f8e0691cf171c53a427b8cfe09ea470c67f1fbd237e3af8f0291bb1d84a5e48db86ce515a466c15328210cb63b1832c8bb317142ec4113805e044a2fac5c70be9076601881d883ab00c40ea41d78062075a0e9c03103a50e36019838c871700cc1c5438f80660e3a054c02d0151029601680a4814f00b405340ab805a02aa094c03f0251049e01f8126824b00fc0924117805e045a05fc03d017d030e01e80c2818300f406041fd808207f20ffc04103fd07ee02081fa823300bc08c439180660e420edc03103b50456017811491831d8c9e143a980860ea21d5c04307550e9e02183a68bef171c2fb48b791f222da40ac905102922ce48288c0801b2374006486591ba2192408c8dd1021201646e88048f8323743e0488b91ba2332416c8dd10591f2e46e87ca90df2374445486391ba21ba42ec8eb10c5203e475880e8fc323ac3f047d591d61f5241cc85d1071207e42e881e90f322cc43c47f391661fca46cc8df293522e647788ec906b23bc41a48ad91de22e242dc85b115921a642d8868913f216c44f488f90b6223a458c85b122521c642d8870848322c412048cf9162233a42cc8b110b120be458882e902722c440948079162201a46ac8b112211e8647987a090c323cc430479f91e21e7a405c8f110151b3647386cc902b2384366464b91b6192a3dcc8d90c951ede46a864a8483205412040618f7201823d8c7b700c11ebe3d880608f471ebc030400d8f4600323d2c7a500191e863d0800ca2a30dac34b875f02c608ec9f2485790ae21748a2c90f0f0d0ca63b1832886631d8c198432b8ec60caa197c763065d1dd63ae87748f0f1d7c3c3450b8ec2142a287c7610a1d141e3b085068a131d84284450d8ec214322edc5c50bb517762e285dc8bbf17142ef438380960e0a50ec045143934060238d008eb71d9c3ad46d18ece1b42451c70311451ea62e787a89f4719f47d1429b8eca0a6a873c243299d1e3e3b3878e88df1d9423744d18d4a1342869c225288d42060249448a0fb1734a45506f80965112835c047292141563b5943aa09f0894a185043806e5072818c229283140a601b9422840b012410242078092081a104c04904110836024820c8767012c1d943b780960eda1d8c04b07610ebe02583ae876b012c1da478d8ece1e323c5c7670f151e463b387908417012410541eb807207aa28fc7690a3d14763b4851c8a471da4291451b8ed2146a290c7690a4140763b493ba8efb1d943be40b9806a02e205ac03501690e1e2e88386823f00dc08f40cd808a0332304c5cf0c1104b6023812c8263011c098412f808e04ba065c0450195031602280c4818f011406340b7806a02da05dc035017504ae023812a8bd3)))) (q (q (ReplayFast.packedGroup 6 0x4dc093566781be480ab32c043007e3d72b31c01d023d598636d86e70b9e17441d884ceacaf595c2cf859920f5595e83a859520e524ce4999656acbf0cbc324850cacbb17342e9822d03d9596e2d1905aacb301b403b80ed11ad595e7d4859d1f5559562e785d1096e0ecab29c283054124ce2d085a320e524be49789330101594620b964f87ae0e72b17c0372c5d593620d8494ac97241c9e8832aac93592477a81891e8159260c681911dad591eb238faf1dea06240bb8f412c2a3e12b23d6471dba05ec0c68edb2c2a3b5ab23c191030a065c7b696151e5958c6843817b2c6159161048292ac871eccb11563f82b658fc040564185da0a4ab1fc22b04e958f6076845e94371b6c36983df143558ee2b18c96ac7308ac0f656378df6175c1624de98f0237fc6f456359f323e3415f8f2cac6741b483f84a71ecd58c67c59087031a06447a28efd2c5f03fcb16c08d28d558ae45594c7065554e61f5850a9c771c34a9c4e338abe15547194e319c62156471d47b58f6a1372b14c64d0caa0a5ab13c863113556a60a795a890cb219444d56258982131c37656238ff206c2b10c2270411587e0de81e88d0f1c1c34350f7850e4c4285bd0f705f242dab0ec2b52c37094419b561982a2047aa6ec60929ba1812b0bc5ef045a4f6aa98c1692a6158560aa9028a68f447497d825d268d54860779520ac2719f422c80eb0855528607394a091ef1bac47b56118c621acab07d3fb010218cc3ab560d8cb6194c358560b845607c2b04c4e92a81581e24d84210931581639786d0aacf11a4ab35419a5ea14b4a0c544f86b611ba35ac701289d1ace35a864d0d65580e31386790d69580633e84550d5524162e38904abff1bf423755fb829604b2af6c14d025d23de29183f511ed53ce23884c88a0b1ecc28253e38e021a1a9eac70b27a94b7e2b392de973f305c4144b9d8cf6514a5ccc6190d361aaa5cacb21114d2e3611681f08efb0aa440a46b78dde1adc5cb8b8d17321bdc37d8b9f171215241b0877c971f0f6c1ce4b8d971a2e7c34086b728a62e5a5c6c6b7172e1bc45ce84f30df22e2431395ec8d6f2e345cf86f717321adc5d086f1173a1c9c37c8b890dde0c5c3138750971b1adc5d08b8d0c9a1a045cc86f31ffe2e725c6cb8d173a1bd45c74b8d971a2e3eaab8b88971b51545ca8b910dde1a1c5c786b717421c9c37d8b990d76154c97288a711022e345c984e912052e3635b8ba10e4e1bbc37d8b990d0e53cc5c788f317351ade35b879717391ade35b8b990df62e243ca8b9f0cf657fa35bc795173e57ec35b86bb0dde1a043bc9455172a155497287ab121a0bbc24189030dbe1ca45cd8b8b0d1e1e1c1b493e3171957fe3ca9557173d57f611b8328abf757ec3ca8b9eabf72e3c3778686abf308dc5b755f787360bbaafac1bd040957ce36f82e4abe3179424d55ef83ce1a1413955ed862e1d5aaf5c46909f918be3418425085a4f6c076862f0c5a0202a9cc6852a7157a631980630101042608381092bc9579e0778f1aabcb1d1c3a086ecabc7042408386ecabc321c43e755df8d460a4a217c64d0cb610a2213c42f0ca6109aaeec2b504a20cf2aedc80710cd57662f981fc8bc3053411383208833178420c839cabaf17ec1d855d583120452ae9c0f702ea0452ae8c74d07c218d4ae885eeab730f6c33e95b8aba31d34ae7c6790c6957362d886b0ab971c342f755ad87aa56b2ae4c043007e493a150c7b1105e0a82adbd5b70ffd571e03d84fcab8b01d427e55c3824a002c0fd48af811222bcac655c187aa0ed29e1c3ef278556fe36786dd093156f60ac84fcab770f043d9437386260dca3bfc7090efd107e20a841f0cd1122610d8031007e04e4a56447d88fa122437655b98bc20e72adbc80b03f956d6a7584e708bd56ce08586ecab6303d408a55af8bc607b2ad6c601076156ae0898007014956a625e812cab4f13a41da559d8e9a0c82ab7d56f022922beace80a88f971f2c45755a5811a02d2ad1c09902d9568617a81bb03fd567e04280c1014e567660b87c6ab37056c1bd47eb896e0ed430e84fc82cb03e40b281270fc21faaaccc08b01ca031aacbc08f01da02d2acac22b03d5564e296853117b1521e01d9486ab231c3c236849aab1f283c2ec52bd81aa034c95e558d81120302ac5c0e101ae457aac4c7e10249561e8338ff70be6420a30bc7b1119e185a7efc3cf1fbd56160dd81d2ab07028c0d0558181d602eaabfc14b025d55f607380caaaf7044cabcc7d30fbd090612087a4aaef1a5c3c35575906a0b1aab9c24d28021b7c19f5571867251ec36f865d0f1555be3e087d6aadb093419f556b87d21042687cd0f015155a6082812caacf1c3c37655658d12558e1b1877aaac3074437d85daaabf1b0c3c3555d868e23b2aadc3592a15546e383877aa8b70d6ca2d951b0ef5556638a8ff8aaaf1c241b0877aaaab090c14b555383a20b12a27c727289d55463d3877488830fac34c8440aa9f0ccc376554d89d65502aa5c7310dd955263228506aa6f1be433a9536aa8f182c469417182c605c2aa2c35706ed550e18b8376aa831cac38154d18df25342a9fc469099d54f63938702a83319cca0c47038e060c5c3a9553b829204aaa9cc1e70bd1531639181f911a6531417d553786a21dd2a9ac5c70e463fe2a99c2b50409526e039949aa2cf) (ReplayFast.packedGroup 6 0x235e32788d6aedb0ab4bc35747827e5db2a6ac04729a95afe09f96bead9f035cb6740a981b602a2b68c0d72da15b0609d96c0adc70fccba34415882a5b8ab4cc2112d313cfe0a28f3eac5b00d4b1655d5827a5752acfc0d12b3d579e0a895e6abb3085caec55938a52564ab90c35906f15c761169720adcb08b4bba441987be1062ad7c22d2b5d564608d9590adb708acb6d559d845e5672b69c3db2da55b1e114971cad4716dcb72558584225612b2cc64f2cb159ce32796a2abaf0f54aeb49058d2224125ccc67917314af606b92bcab17038cac554118e3650429ddc6ff2775503e385940e91e31c6c47848eb826a23aa473c71b11cd236e3b188da919b00dc466482781aa0a8cb398826abeb022cb635513844a57d2386c70d2a250e0e1e883828537194414d50d3837a434a837c3cf20dd413e01c904eaf0f08dc1b48328aec30accbb0578582c6142abc1c5610a155dfe123835911f1532ea65832e89bf107435844db89b6017426f55db81da02ea2f6c70b0bd90e461e385d7016a02cc1fc82570722576cbbf572187b65c82b13d62709b9349e34d8d26af0300fc09d87b2aeff085c2eb81bb03a95df637f85e8aef7093c1478fbaaef3405c2a38574aeef03a49f257758bca07b2bb9c0f70282060408a577184465dbe0a387b2aedb0afc08c576b81da1074ad257699d5e1e4c75657678c9a1974139482d905a1feabb2c09b013219a2b9bc70b2e6d5d8e1418b6eade703b4b7940ad815a00a2bb0c2b100515d7e01381eaaebb03a422f575b8cfa19a2a6ac14b29a9219615682ff29c20ca21c5c865071554263b5950888130f9c204552ba9a20aa4a9557598daa1b743a944b589961cac25a84c8aeaf17442e786e70db61324baac3d107615d4e6548c9f0aba32c2ba8c497092a1c3c81455c58f8a1f74060800702490a6603c95c485230a6432e8290ae9f325cba6c56b1925147e28f852108e215daba5c2af06ae4f5ab9fd73f08495d2607393e4ae8f0084012847702d61482ba2c34506555d0e0759741811a02cab9fc68b0166109ab9ec6dd0daa1d3ab4ec0f52d395cee09a95b0ae7352b444d84e2ae6f19e42f455b38c1a0c42086c10d2b655cd6202819727ab0214b9a46838d064f52b9ac0d1014d5c1e2189706ae67107c05a573180660f0ca56572f86fe0eec1c54b2b9656029ab96c3d301015b3e04496ceae571cdc272487190e20182b94c73d09c15a1e0769686ae4f03a406345fd8bfa0ec2b92c3e12e45564600e80190022008cac8572382b25b12af8d59d03da56bcaf857218bca18d2432c86509b956760ad959cae3f0eacb61838eae3b1804104571b87a20ebab8cc17d2e115c5e1ea83b2ae2b03ac21080b4ae2703ac05a57118e1e5adab87c4331a1d5c3607380c68f97106c22f456581ae10d42bf850101821f2c2b2570b8d4a5324b108292ae13021c0535707877a0e9ab82ccbb19721e4c65b4b07826e2c1c0935703845e0202b80c46b0a415bfe092830f2d5b212c3f2569d826a5ab4b4e56fd81a20302b7dc6270cf21ab2b7cc3d3075d5bde3fb81b2adeb022c07280b4ade7106c05a56f1845a505a4d8c46b0a3926b64d889ad010118e60468638ab77010cadd56ef8022006404056ed801e005c04042df85be0b4437656eb877a10c422455ab982e56aab74c407014d5b9eaf196b4adcb0f74077845eadc716bcb1e56e187ba12dc1d756df800e029aa1ec11f0e0250f2b6ec04306fe52eab6dc2d103d95b661178634adaf0b6ca2455d3827a574ab6ac10d08d605ca048c2db2085023e04780910cd1053e25d814ea9571394a558310ada717941ce56d1886a030229dc7730a75587e112961ead9f10cc0605697805e5a5ab66c02f02820f24b4b56cb8cfe1ac2b64c549276d053e0a79568ad8f039405956c5806a03ac0404d0f8786035c20180851a1e112ab61c86110d95b062538126ad7f03dc15f81128153097405456bd80ea01f433e845ead0b0854b4256bb87aa18041c14fc583563f1426e56b98b5206e2b5bc5e305d95ad60a784bb0259282e07b81810282045450584dcad67041468056b184360bcc18656af88d213a4380849aad5b55e408a564381be590ab55c45f0cfa10b2a21c18d0356510c08a54eb879e53aab54c089017d23be477909902f24292384c7090e0a07b2ab1c6890da6558ab48d691031e05e476d56a7894e3daab52c09328d558b6b40962cad47198413b56a18dce1b4c1c4849aad3f04d4b4ec0f502495a16178830cacdb59b483183c320f1362eb428d8b1fb55a6e00581d2ad330b04ac25697a95a5a563eb8114ad27039404580c4ad233de40bb8eeaad1f00e401a8278ad13198437485cd0ba61b4c13b82732c5e5a22b46c08701495a2e2a5839cad130b9c0f65687883a02d2b42c21d042e3ee2b36c3cb078e416a607d66d181d56ae3e995aaad072f743068bdaad03005c03280b4acff0b74b375001acfe407c1099000acff088410b8fdcacab0f4cb2a567dacfa3eac7d985851f5159f6b3e90730b1241dab3ec59f0b1a41fab3dcfa502ea3df2b3cc8d910a60cba7c4d08502f63e2279fc137027a3d8cb388f3eacef049c44c84dcaceb40a4033962eace30524b3856738f8a02fa595cb2b035559c607e811eaa0f10c4a83566f8b9a174cb1c566d8b9a173c606860d181559ae00e80b4acd3)) (q (ReplayFast.packedGroup 6 0x118c0b183e90656214442a88351fb21eac16382c505fa0bec28581bb04221e0c47587e50fbe201c3d081d5047e19bcbcf4ea98a4a0c1c363879706d21c641568763046e5db4429885110aa531cbb888350f56243c16281c91d52622472883e90cee3aac46c8c0b0d1e17a430c8c0c9d57058c11b876307d219dc7554ea9aeda214c6008ea91cb661a434698391d0119161568bad19e237543438163046e5db46df88550a5e0fa433b87ab0c8a59e2755d79f0c8b1e0c2854637855a1c641b4879706c22e74c48867b0d0e1c1c3bc85250c6e34cc5bf8d1902c65efa31bc71906820ab41b486370f2e1d8cbb6982710a221547fc95590f561914c4a947d1d565fa460658959d525fa46055891975a37543438163312236fabdfc3e92f7e1432c49c1632f556246bdf97ab8a5e5eaac47c67b28a95f160b197c4aee307443389770b11b19ec21c588b86d25494bb681631a6d622634a85610f0d621e34a85630f0d6216748947d1d25620e1918364b1032794c398786b0ff5b2c356862114a961ce34b9872b0fb61dc1be587b84860a52c3cc6530cb61ab2303c7310d46181ac3bc07700ea0c82c3ac67d293961ce34a8d82b0e3090cbde867f0d3e527421c8273140208b452a586f88aa1aca1d6c61f0e621a6c1d68604b0db33d41a28b84b0d71cc42665869b09a08dc051867710a621dc40d93cf03921ac42f784430712104ac33c23b30b5552e2e7954ab0cb058c46d5863a7e223b2c30c1631955617ea618fd93089617633f86acb0b70ca4a5fd4bf0ee951f634d947cb0b3196c14a5857848a5b92c2ac8350589517e349945eb0a70c54189808108b21ac2c28c1570371613e01d8035085955d6aba88faaa9711c4aa5584d86925db2c25c6cf0da161260fc88511fb20beac23c60b08715526011816a835f23ec47a8ff9114255220d6c1ad00ae06bac1dd83b1c85611638c81f911a61ce417d584391b6391c4695841852208a4a26583fab325ddc215547d8cf251f2c1ed40d052560ee3c98e44b0731d8c11b97b587ce5ed2c1bc22904151ee633887b8b06b0234b89583385560b2ac18c30106f560be0e89561305b3b7c165564bac961e1ac15d76502d560a6338982785560d0cafe81d12ee160969f888b4b047110c35958218d320f9c3d657df87d65f7ac0fc65d04ed10fe221843eb03b19fc13a447788ae11dc28d581b8cfe09dabe6c5c72f996066347948cb02f459c47e548187ce1a64a405815abb61ac2c09c67b0ef160460e482c4b01f00e401b82eab01b0524bcc580b83920b92c04c1f929191ef63b193d10f7958eeb1d8ca2a8e351c49055807997632ac2b08c96a9331a7ca4c578b8d3e5e2ac02c3d5099511ce26684cb08e60ec2c01c7670d4a526224fc163093d5f9e19a86688f7b5f9c3de557b81ea04d4abd5801a7f2049abffc195217d1df638c877caffb1a84302540b8f4204d4a0557fb807600e42f757f9837a09d2bfbc4550cfa14fcbfac3ef08555fce0ba9274aab3171caac57f1801a1f5abf7c83912013a560258e952c4a043abf6c08f01715fae221840ea5f3446c12e92f8ae73197c3765477879a5ce2158c2b128ed5fa60b1850cafcf191c3648328afcb05f487057e38e521812bf0c3e711b15226339869929115f7e34c88d8afbb15a462248118092012c30441fb83f620443f157db80fe081abecc67307d2103abebc1bd040d5f569f282969657021c06c8177165555eeabd8124afa7222442e838cafa3067c16588350fdd3c2e01280271e151c5638a85f4af9f171c34888d8a9e7159ca7957cd8d221eb2be5c73107055f26286864906595f1e0bb88eeacbf22849f8965eaf8b14343228ff8af87058c65857c1a7f259a23d2c8070f495efe3b188a511563fe4a63864706615ef601c803504f55eee010802502d516ee1ec85baa83719f4a0d47a98e621ea2132c0a30cee0992bdcc3e708215ede8f9911b03124b12bdac67711b15ece0ca819725895ec612382af06ba0cf2bd7ccc718de07e462757ada3c249dc0be9104a58349fc9608177221d5eae1f4850caf53023c05a57a7902a22d2a37c64d0cb610929bdc7290c0d140e010946e89f713ec281818d0322429a8f4d1e924fe05f4887536f81da5d02919d37b246612b49b757a58136023421557a38042031abd0c2b52f120cfa83ed07d040d585e2f7961703d15e7e1f4864b11b2531c4538912af3b1eac285579b811a02e2af9c6cf2be553f612294fcaf3303f409657978c161acabcac66d0dee176aa3bc6eb056651dc291447787ea00a222bc47707e6146a228c45708a15e4e33f824704e55776bc495dcacf31d8cb3c579187d21004285578f8cde17140e88233069e1eb440b93ceaf1b1834469578b848619fc33452df88e24b7abc4c01f004605b2a22c3e90a5a5112bc3c75f0d2e08ec1b588d910a6229c19886cb0a195dd6051834f21d5295622d8a54abfb0aac1a195fcaee31bec4298851164220d42ed8739058957c611795f0a957051ca5555e98c6257a2317c6ff0c5d3b1e2e38ec69c0f0fa470347eb8b561faa1c5c3c507155b761dd96dcad13193cb445443827a510a75cc04b1d712b6e1f48adaad630f34bb84b0781f22c1a719c1372d61159604485649c6338cc71848af81a222baa9dc0fd2a75574611795d0ab6b0f5cada54f18a8e53c2a74c70b29d1) (q (ReplayFast.packedGroup 6 0x565c3c9823d06d21c6442994c71642243c4d897bf0cfe1bbc0e481e7195e622472a8e910de619bc2ed860b0c1a1ab434d8e928c7b565c3c983690e320ab429e863f07de4b7c22a867d202e1094a4e815d07120e6cc40890b120e2c849e8833111b618f46c886b30de647da31fc46b0a7a08fc1a495970f2608f41b48719055a18fc48393d1186a19fc3de852102ba0cc411882772b4a06dc1bc463f8ed218fc2a785670f0e620434786951d2634a42e787bd2f1518fe235853d0a361ef4c368d292cf2621c697423fab2e1e4c5b5864508aa19f4a4e87932b2e08fcbb494c7121e20cc1b48719055a1d8c31f98730f0e153c2a396788c8b08f43c99597047e5da441983690e320ab43c9876310a62154a63863f16421eac48784e71d56149432297bf0cfe1bbc0e481e7195e058cc448e551d220fa42e286f30cde176cbc3860b0872360a322d4c7121e21543d588532d6e110c3c1854f0f0e323c34a86451d0d1e0e12b85c12b02323c0518645223a3ba4743878330713aae27384690e1e59e424c854f023a1e1c647869530e63a1cc3886452f7d08feacb879306d21c64156964b08d614f4acb8793047a0da438c823f1d56241c9e8952502ba14843de8c349d5711ac29e8769186a1ef48eb851b0a9e1e1cc40868f0d2a5e2c2e78e928f7b19fc333865b07ea556413b423f88d614f4acb879306d21c64bb694c7121e08fc32987bd0a3508febb694c7121e565c3c983690e321ef4bb682370e3214f42359771102e0c8cb7188332b2e1e4c11e83690a3659e432d8eab047e0c541898ae315ca29543584eab88d614f4387851b2cf20fd411f8e5515c62b949e79761301520ceacb879310662daa73ec67f0ddd20ce3c995970e32317418388330dea5da47558e7caed30da4a928163195d39f61b48851298e243c73e97be9d571bd4183959706d21c6415687632eda214441a8fd9058e0bf40888121298e243c755863f0f0e153cadb4833aed214f44195769ab2e1e4c1b48719055a592e22a867d293a405c9e1987302ba153cb2548338e3208f43c9959718ba1bd418382ad08d65da461a97710cfe1bbc4199810aee30da49e093f12a4a51640ae86430a3a153c3c357698e321e4cacb8c5d0dea0c1c1b482ad2eda3aac42894c7106a3f6448782c705fa1e1c08881210a9e56dc4f246ef84f65d9c3775597847a52c6383846ea243090c1394ec18e0e52c2377c2732b2e5b2a11ec797047918de1219474847b18dc3c986ef047a3a3275ec31506f508f61a087930c6e1bbc11e835f1a7a5db4a63890f10a608dc3c083690e321d8c34a98890f0e5da42a793c31cd25ed42e285c71d7a51f476046ef8dde08f2320d4c7121e21543d584630abe1e1c320850e8ddf1e4c31b83690e320ab4377912106825db41af988b170944863c994c7121e5dc442a87ab0ec618fc890854f0f0e190434a98731d0e058c285852f1caa5f2e22a9874a2431e4ca63890f06be5efc27397712cf214942a39120af7f34dcc448d28aee32fc4c448c06a2431e4cb5b84430b820dc4ac08c8f0146448439d910aad6f214c43b96b71d0e39541f480a30cee103ab5bd4c7121e214c43b98891cc64fa6051867727d159e627384690e1e16f424c8495036a046c09584cb25cb1334398906e8c7f531c48788510f263dec31f87870de64b92377c7930c6e0d04377976d06be30d2377c7930c6e0d7c3778c34a5cb1a3c34a98848ddf531c48788511fb21e4c31b83690e320ab437782fd0f7a048429e846b0a364b9427384cb099a5f2c2dc52e58c6e327431b8369047d1bbe31b879316d60c04a63890f0c6e0da438c86ef0f7b153c3c3869519391bbe29e83232dc611ac38793c30a3a146c04d86530cb6197c37784e70932046c0b546ef846e214c40d846b0ed21c3c31b834106d21e0439a823f15c62b9472a9761279e1bb435886ad03921ccc1748621023a295211fd4c7121e1c64c438ca6847b1e4c31b8cb90f2618dc1a083690e320ab497286ef2cf2242448388351fb24f44a929459046208fc11e823b2d6e0c1c37a82c705fa0bec3de802f01ea00fc0f9977102c61194bf8973aaee351d46c456b79bb6058c5d956798dde1e4c31b834106d21c644d883070dea39f44289525195e62240b18bf09cfb19fc1b482ad0ec620d47ec82c705fa0bec1628111024207cc0e4863f2b6e153c3c3868d2cf261ca31fcf7b0f0e18fc34a8ff91d0e118c73e55b788d2139c26584cd0d9e1cc46e6d06f093526c66e698891bb51bbe33f87930c6e0d041b48719064611ac29e96e32b6e5494a2c815d046218f4321823b1362148480b854f0cb60fd43c396cb0d5a242c22e85ab153e182c59080b504ea0724b6984950dde1c2cb5b85db052a3642adbc67f0f2618dc1a083690e320ab442894c7106a3f644878c5d060e1bd416282fb039207ccadb854f0ace1e1cc40868d2cf3090ca4e829504ea1154b7a55b78a7a11ac33f93c31362146c04d86670cb609d4aacd6cb08ba02d2972c63731053aae3c9868f0d2a3734749977128fa3a42754c55525c9276e0dd95b703ad1916297816307d23aac363850c8c6f1e5c1a0836306c218dc37786b90dea604c2a185490c8918de1a0879706c60d84c478b9d0c6e1b1c322830706d21c6415687630cf61a1c38387790a4a3aa46998b7f13b6275c68c846708ca) (ReplayFast.packedGroup 6 0x5392c91d00332463efab26c6570dce193c3699815083a5932c91c25d1dcd3ef610d821f1f79648632b864f0d61647e36d86d30ea5647620d839cb23741a42cc9064b233173c2e884bd0765645e30599158cae193c3564e2986a238a2765cecb03a2352a75bcec30a523adac89c35f03d561262929848b2230aac1a382c4a01b08a480658a98b9e1744c54590f8dce1b4cc86c3d90931575600395d4ad4b0414b52443f8d3e10fac85cb4b169e1e64593590987be63229d8d9090b4616849d85909a5b6167496c59078caa197435659058d3e519270dc3dd1c354abe95792bf04ba4382c81c969069e294ac80c35106aa24bac7fc96f06aa2d3aabad5750ee963f60749840b1f723cc2f38904b1f318c4319808088ef05bc0b5846b003e11da9d7d3b3234610cc9d758f78cf61ac2c7ac67b0d3a1ab2408c6a10e5a2042bf1c61d2fc510fe33f90e70d6202f421f56f180725bc2c79c0470096134aa04d409018163c64698c7ab1df02d405d867f011d63b620284352b3d07fe17a81feae5b012cb96584f8cce1954c2758eb98da0db462658e9995a15546665885855e6212599c21f1665639e1558ce0aa1f0d24a87483b90765182c72c10b02d90a2634982888c831c74320463bb1821eac298816307d218eac71c23706921d84c4986770d8e5e7ac70c8a10d8e482ac6fc67506aa1dd2c6ec233279d636ec3b837ab1b3190c3c358d791ea2284bd558d586ce365ac69c3d10765148e2358522b1a30aac37c985aa8c31c84a3057398ed25ce429158cf8e361e1ac66c7232915632eafe8a75a7a657e231dc675069608dc286850b0d761b2c3c2985a88271b1c35c86bf0d9229d2205c4130c76102ac64c5cf0b9a18d2bf5d7eb2939631e47e98c596425582c61c34b2ed963061a58675046e215447f853102c61dd435e832e8f7317143b182370f7139fe07781b8872b0e5438586792c2d0a261b38dc303f239fc14447a5855655741a386f90f4962fe1178320b17b08b40f54251856a094419f4fc783a23f1aa30c69128c15e0e1f59782b1770e54b0b58b98a7219cca6858b7811a00a2c5ac363276d46f636586c106d6215c8de58b38e1e00e401b82e89a8737fc6a158b1869a14dcc2d58af8d961422c56c34d0ee962ae1a58b86a9bb1a6ca6e58a987aa0ec2c4ec5c53139629e1f7853f0849137e32e867d09bd62961ab833cb147199c2124e378ab238dac50c79318dd627e13380db04c562763389166b13708ecaaf587f8d3619fcbde987eb1331a2c212532598fe54bc627518da68a46341419324b12f05bcad2824704ed625629185a90a4135de6b283691aed62462b08c9aa80b14c41a69404b11719fcbb386b0aabf1d7c34a83e711b2214c485955f06511fc643b87f0b10f0d7c1ba54898a725222c42c3570671620627998758e021d4ac36c4552c0561a615488350595619634e96fab0ab0f4c1d9584987121252b81c3df2e05609e2978adb8cee028c56d58198a625dc2953c46b254d23a6385872b09d223a204cc099052d22a623488a8ab871f8440795c2b023021405f580b825e04ac39595e2affb19ec37e8778afe3054481453f5814619dc9fa4833a786173441984b3281d5fa605c979b04a60cf2bf0c01d00ea047a366c761279a118c36657bf869e3bea87ec60d03f243f2bd9d53706a20744c2a88faaf431924207577188c61574905576982ba55b2a7cc53502c60fa4a7c850b0b1a0672a9cc1630a56154ca9c556b8a5e55aaba2c38902221272b6dcd2f00061ed2b5bc55d283159e607a9696acef0fa446c49db8422276aa4cc76b2931592e0c497b2a9d30944bd0541b8ed2506a419d4e90e1620caafcc71d310d552e3b4954aabdf1c6cc0c55618ce25582acbc67b2aad55660e096daaa571be4a9554f987d2149c2074efb8ce255840e88efaa9e319f43565471a77e15a4a38548b855a61246e154718d3a500421c949d0e5a61048fbc3df2eb944761ee845e9ff308ecafc4eb38e5a5ff2755c36718a1191e45288ab1ff2531c323832e9d2710ec649470d88aa1a0634e96ca84931a04bfd41e786be1c340f395ef2ece09ec12496f32d95186630c85ea9d2301d422f477f86c21dfa72cc60b311938461b38d569bb70c4ca1a4dc3855a38426c8c56b2915362611d8328848b09141024d8387020e726bfc67f087134de34a97b4973f2e7c14f4d2f827659da694c041007e0bfa11fc70f092a12641cb823e99c3058cba249b189321274278839c91b719ccbf04833a9e24f0a3dec7630d2e08ec46c47a5b0aa21423c1c3d709291bbe3d281d48c8b62242b094708c7f0bb4a3e940c8c7b331c5cc8cc0866308bc359423f823a020211ec7972b2e1e4c65c95970f262dac31e823f068a0d24acb8793047a0da438c87350662115433e8547293a61cc31f890727a21914b6586b30cb61a6cbb3971d0849191669b986519c118fe4d887870a9e59e47bd43318c7a08fc1a283492b2e1e4c11e83690e320ab431f86451216241ca3c87830cfe1bbc3de81630662236c32488331a3f158464e48338a1e142c23084630a4a14bc6e18e591afe1c3c2739871023a12623dec1c90cfe2c843b18e871bb6398c34a81e707ce3acc2e286f30cde176c46c860b047610e46c447839a5234dc68f83eb0ac2058ca7c464586d232bcc448c9c8c7f18f411f83450692))))) (q (q (q (ReplayFast.packedGroup 6 0x83433082c729ee31c418482f105e63d340238a2f1d9a3f9a517cc71058e0d9c64043098cae193c35685cf1c1e174c1068a6d1fc2198416394f718e2651c1728e290b9a62f41af8ec920450b962e78e0f0ba6083453683091fc228bc37498b30da60ba41638c7105f23d5407e946b01060b9433094f706be651c67199150c16387410890033246209cafa8f0e861329b41638c71322a182c70e80310da61ba4172835f05d21984a7b85cf0ba6383c106865f05e60bc410d8f4d01fa052409688c51ce21cec1848ff707c2122c24395a909ce12ecc648fef1ff63fc47fe8fdd00ee40947fa845f2d560fe4afa96dd01aa3c22812c0430776038c20095069ce363547254e298c9e555c1638c711ce238a41b3956314da17342e785d303de383c1068b012d123efc1788fb89fb7195c33090249ce31b4c327835b0ef538a6369864f0ef6558c63882c714da17342e785d31c92345471482f106c207bc6dc81d11c3a3ee4c23820c9c53558c32795571a2a17347248a6d0ba607bc7388db89c3b3efc7ed82f11f8e3ee2709c6db0da61d443a9815531f1383e32b86610c9e0a4c541cfc70d590b1e2e682c71c3a29b436d86d31c261d443058e291506558c1b0835b1a0636a4c128e0095070b1c7098a6d0db61b4c3a88a830cae193c3588e0f1c12116446895e89c1f1b6c3698a6d0ea218cc3a98a811506195c32786b114e2386430585cf1c3e231470798fb1c1538a636d86d314da1d443a98a830c9e1dec1be81590cae193c35880ef2bd1384e2e682c71c3a29b432b86610dd2193c3698e130ef6388c35686b1321208b413982e51a0638a46d44e13868217341638e1d1c421bcc32b86e70c9e174436999150d620f7cca598291c461e6470c84551c120e7470594e5092a14f470796b71c25652e32b864f0d620d042e682c71c3a1bcc32f86e73052388c3cc8e1908aa57342d58e091c16146c70996b709ce383ac14c5cd058e3874ab1836106b6340c6d498291c01415e01b85d30ba2024c07f8028858f0b1cca59056af875f0c5b650578cae198482b594bb08e0b1aca4c64f00c5611e3279846b2830ab4c9fc23730b5645e9f88a4a858f0b1c62858b1b1f26452c55c17b02ea55d2b44cd9303a2338a82bd057204b0a4c7e3c5cf0ba63d66114820898432f4c6f88db9069a2ed25e9cbd306a60d147264bd398420d1c5e94ecd8da6193c7668f591f8e0d341a4877b1a953f1e7e38ce306aa565c6cc4fc78da61ba432794471a2a1decc9f4f598dd23d645e9944717413d6676698ab0da6193c3bd8c209d9b173c3698a6d0dd20b94a0682e73166195c330864f0ba61744ab181e104ee5a2419e8ec9052a022c08d80289d9336646bd834d174139c60e88fbe858f0b1c13e8ec903f239c2764c5cf0ba66522163c2c70b9e174c13e820d32823faa75bd62f00ca5d02738c5cf0b9a3b2433086e90ba653dcaad8deb1a8a07bc7e342c7b22e0ab42e785d304fa08341638ecd0682362442994c311a639c47678eb71fd539c632795632aae39c275bc5cf0b9a3b2453686db0da61d4c11d82ad0cbe1b9c37b866d30b6149475b851b2022053c7ac82f520493ade53686db0b9e620475b4ecd94da0dd2738c5cd0b9e3b246a298251bd50b1e53683750b9e652c13e8ecd0b9a07e476486f3322e08ec15686570c9e0d046c4885310a2531c590883512020b1c6a298250ce237acaab8ecf183a637cc5885391d86529c73842c78682173c2e68ec90de61b9c369956306be3b3c6f5866d0eea0c1c16385d90a4a5d12ca5c5cf0ba609f4ca4c20d1fd5651e1b3994198f607e46bd4ecd9d9a38840fc8d96b27b168482e4a6d94da6452b35d66b1f4d62a61e083bf210559462e685d12ca159ae7c885f31f6d59661e383cd20b9414e2e785d32c4140f62e785d107612d0e1d89058945f2a0c5a181f9145d3c4ea2485472cd538463279452960338446dc4a6db27a18c43a685cf0ba608bc10498a91e2629b42e7804715062d0c517966103f22c047fb8f4d094e3fc2536d93d0b9a17443188a6d0cae529c1ce864f0d62117411786e7286a1d62536ca6d1e27173c2e9822f0412195c330829294db64f43a685cf0ba608bc104864f0da60c5c18f965d328e40f41ef8a6d2cb2652c829900b0b420a0c7d099491e2559662e68d93145a28bcb2c808101de6502ca5c31f0e9a193c369828705026514786994986e203bc022877b2bd129b62e685cf327a0c5cb2e874d0ba608bc10486610dd2193c36999431f720dc43bd833704e629b47f359478dd217342e78ec31d7e363c70c8de303f23fac7dc836703a23914aad8d3eb28b3e4c2d09014b2873fdc2d08f90a07b64f418b965d0e9a198437485cd0c9e1b4c49983710ef60cdc139903d14da3f3c2ce8fd0a07b41042ce903cb2833f442d08f8cacb3355c51781d12c1e5964671593d845e64f2c9fd93f1c9a0d545e9593f86960d24610593db2126482c9dc81f04cd6096ab098252bf93e7e7cf9939831205dc7955937845e6422c9ac64f0cae1aaa765ceed080a416a536ca6d1d9637c2536ca6d06a20d2c6dc59338b9a173cc97c22f325d64c6b03839cb25f0f6c31a592d9d4e27d2c95cedd1f2609747c6592985063e42c93c229040d64967b78f7304ba3b6a7cfcf9f1e59539632b86e70b9a193c2e886d3294e1ac4bab83df0b4e) (ReplayFast.packedGroup 6 0x1b9c36981b903a7056424d41138582002c002817d1efa06247d2811303a63fbc0cb905f032a40dc80790270db6195c330904d05260a041788d5f0f160b1c3c2879520c2359c1ad8fac83a754742e785d30411044e0058005032e417c0c480a59f4a195c32785b50d61002e1608e0f204d00160ed905b0582409c09f80051eb603d40528eed03a6044c764800a83a70b0481385cd0ba60aec15f82bd1f9640dc13681ee814b00147ad80f5007e076c82d82c1204e04fc01785cd0ba60374005811305760afc7e5965d03de403cb3682572405002e07a803f20b60b04813813f005e173c2e887d10fae1f74a5683b92cda0ef482c83b3094204a417a8fc71fdd00160ed905b0582409c09f802f008e0b9c3e087d71d92001478b803d0f5e20040528fcb057e5afc0898f7d01e6002c0e988471dda097480748478ba6174401a98b6814b076c82d8ec9005e0b9c1609027027e001478b803d0f5e305c3e087d7008e195c2e6864f0ba6174401c88470576044c079800701ee00a47be808d1dda029412b98bd0d5d211e160900f007a409c09f802f0b9a174c17681ef1fde095cb29400583b6416c76487c10fae0b9c02382c1204e04fc01785cd0ba6403c0028fcb00725a947be80f702260aec15e82ed2cba07bc81b8fef20c6095c13682171dda305c49540058f821f5c80781db20b63b2417380470582409c09f802f057e5afc0898f7d000a002cb5287af006a2004776825d03a51f060ed905b1d9200bc0ed905b05ce0b04813813f0f8252b23ecd6f51dd91f060208fef0582409c2e687c105da3f2c15f89308f83044437485cf0da6503417442e787720f241de8e7120b9076e1738f7d01ee0b04813813f03b60aec08987d91096044437486d305d2173ca068fef2d0a41320edc9391f960b9c7be80f70582409c09f884702261f5c3e0900f03b63bb412e892a83b7044437386d303b6576c20e849c83b724e47e582e71efa03dc1609027027e211c08987d910961f5c4028e0f0b9e095c0ed95851fde2ec47558fc720c53aae1609027027e56ca49cc2e71efa03dc1609027027e211c08987d91096383cb2e90630e720c42495c08701b60292423c2e71efa0b048138e0f027e00bc2e685cf0ba6174415f82bd1f9640dc0f6965d03de09b4807807f20c6095c77680db2d1a24ac3df42e78582409c17382bb057e3f2cb2e991485cf0b0408886e90da60b9c17489391f963bb4330864f201e09d4414c25d16e10b9e49c8eed1d560b048138e0f027e00bc2e685cf0ba60b9cb2e81ef05da418c12b8fef2b5601043d78bb10c1e2eba173c2c10dd2044436982e710523e94813865f1fc23d6c423957a9fc303bc0a58105037257ec1ab85b523ae05ba755c0db201d24e608886e70da624e2414c82901be403a414c2c1204e04fc41481a89c1f087c8074939aed61272423c5cd0b9e174ca068fef05ea3d6c082812b00f6644a414c2c1204e04fc01785cd0b9e1fdc3fc87d3108e20a47e5900f043e24e415d81130622001439a87390f66418c1dc942e92730b04813900f043e04fc01785cd0b9e174c2e8965d03da418c03f892bab762d0a414c7f70fa65d1a172c5cd0ba662f41af965c858320a460b9921201e3aac7d28e0f01be3b34160864f0da66454117990907be0b9418f877b06b61de4b7696ef02e6145453642e58cae19842e7822f32120f7c17293fb20a628044b089391fde07e44954fbf844256ea766c0ed01d23bb478b8fbf010a0292755d92101de4134c288a838db6195c2d78a829c1f0b04c908189031a3bb4bb5905e858320a460b8f7d05823bb40be900f01b63efcb4642c19efa03dc7f088290fa60b047d2967b027a044c15d966f1f96383c8118219201d383ec908e0f1e1a418c7558ecc9c1f03b401a905d2cb2383c1df9063029a416411794169fc301048298fee8583403c8128fe101ee20a43e9817f02260aec160966f1f9540960ab992101da00d44148801028204d482e8f5b07ba5094a6a8fef04563f2c1b8903704b65a62811d00f1f4a04f47be802f01be1ecc3e495991e2e5aa4142904c9ffb06040cb8f7d2b4a3bb27f0c371206d3efe2e685d304ae0974aca8fca9e1f16a45364829a0a620a2766c5cf0ba20ee47668e0f1e1a418c1e08b429e1b08bc3a699089c1f0ee436d86e90dc2173c369905d077e59847074ecd8b9a173c766905a905320a48264ecd879259b482e874d2db120a67f78ecd10513c2636d86570f1520a67f78829201e084c784905b01c60a8a784cfef201e084c32b8661052620a49908f1701aa0a8a536d061209a1b6c32b8a6c9d9b0a048074ec981c6403a75cc4a10b9e174425284ad20ba615482c42178082085c3d74eab877259641e08e71b2324162714c4873279387604285cf0ba25b44b7e905b08765d5482c4e0f9d724162541d06114db1e443c282c6945f034c06f8f0c8613195c3278a8285cb17342e78073329218d2163c5cd058e31c45178cc305ca29b462f8c811d560c2470e8e0f186d38761638c71145e320475583090cae198432782752b325552707c1d1308e3872517c5d305ca173437482c70cc20cdc1ac81ef067e31c453686db0da6317c6618c3703a23efc70e82f3060e182c7a58ccd2d661d52184c6570cc2173cc1e42e58ba6195c2e6864f05ca0c241af98bd0d590c2670785cf0ba6)) (q (ReplayFast.packedGroup 6 0x3df40ed80a520be002c2bd803701fa3874a3590610106022c7768ecb030a037405387c3111e5bac82c83d332310b060ed800b0db6195c2d582c091331e4c656477f8fea06b21f1c4a7160d076e15e80a5801602940ed800b0af6001479c8a6d0b4e169482d905d079203841f1877f204e054c44c8f5b01fa1374250812c91330f8c005857b09ca137439b8e5720c51dfe82e905b0792002c2bd873b09c90f8e005857b1d310b068308791058e1e1482641db800a0b0479c41658db61b9c089c0470096133a005c0051e72002c7d2815103b606e4a4980ef01ce40f482d8f1720b210cc5ae400b800a3ce4005953b1eb5002e089905d028a002c731877f0a2a3df40ed84ff11320f8c81e9059094e2fdc0b2859f0106021c82d96871dd9226627f84a11ce205940448f1687c7301c50d83b9022641740058e630efe14547be85cf0ba2416c2cf8899076e0f8a089c1130efd39c627f84a102ca56640438eec8eff417c3bf8fa50b36076c5b1477f800a3ce473186e70cbe14846b38f1720be076c005864f0da6054424a81b92caa579c075952120b2416c765843317a9076e73180051e72197c37381db0efe417c2908e711c27001479c8193032240dc7768eb706be59d23bfcc071cc6002c0028f390db61b4c28a8f7d0efe121c7098fa502f240dcb6b87529c27121c36d87032c311dfe0058e630a2a3df40ed8c07000a3ce401b8019003a5a1c776817703063e9481b80ef06e2384a0edc0051e72076c7d281510efe394607581b88eff002c731877f0a2a3df40028f3903b63e946038eed030640dc2438371323d1dfe0028f3903b63e940a8905b1cc6002c32f86e70c9e1b4c82f8521084a125407f8d67205258b4b2a8f170efe3b2c82c84331ca214dc72a41db9cc6001479c865f0dce193c0ed905f0a4210940c880ff1d2f58b477641dba0b6398c00580051e7214547be8179206e596c0ed8c07000a3ce436d86d309aa0f243a98a8905b62264b388f5a9133051407c8e5709ba2264b344e578b9e174425084a72e2e4162603ce971f4a395c6038cb69d3f0a144134e579cc63a8482c8e9f008a001479c905720223df474b8fa51e120b1cacc8eed02ee150c72b4ea18cae193c81e83d507a21aaa74fcf171e120b1c3cb8f09001615dc1cf8e971f4a398c0028f390db6197c3738e9f099e2d8c4ca848720be14840c8962f1dd93a7e2508e971f4a034c00584bb20ba05141df8e9d89ba3a667e496229d2f001479c81510cae173432785cf0372524ca8e80ef0c6a1aba603c59b180e417a731cf091cc5395e3cb8793182138a6ac98e571c513a062e685cf2d052f662cc819117b139c67d28e6982a239fa731c5750015395e295852f1cd138a6ac98c110a4e2f8270ec0fd2d69383e0a881b89b9f1074aed4c07800a38a479c4939980e14cc5eb45818a6a14dc731400b8cbe1b9c830800b20be146c49c8f7d0a02373c77681850b0230026e7d0610016417c49c8f7d0a02197c373851b000a3ce401b86db0c9e173c2e985d11b9e011404595f52dea00a4ab1842501fa3d6c75c8e0f2eaa134a707ce9717ea14dc74c4dcf9e2e002c83080051e721b9c3698dcf2ce2125470784350876416c82c83dd3231383e830800b20be24e47be85010cbe1b9c28d864f1d022f9c29b877f1d0d373e49c8f7d20c2002c82f85010cbe1b9c28d86db0b9e17447ad8eb9195632842bf84cd09a6416c1ee83b09273197c373800b0a3641840028f390db6195c07f89391dda58bc046804731e605cc7ad948f1d7237fc5774939800a3ce46b3809f1272197c327800b085a3c5c82f906120b63b2c2bf84351ca124e60028f391ace3c5c068800b20be418449c80ef1f4a403c2c181911c3a1f1c3e28c170fea3b340d58143204d24e649c83dd0cbe193c005809f085a117a541c583032204dc0d5493980160af637386d30929002e0028f39090e002c830858720b9002e830800b0226417454180051e721b6c37386e90da60af4b9c8d6712723c5a6b3c04520ad2a0e25084a30f82416249cd0610b9e1744bab8e75076e10ec82c42bd82264184005975720ba14940028f390db61b4c3e0905909462fdc15e8ea10a9a107449c8d2d150659fc813873b0ea632da541c5cd1d3a19b437b85cf1d3e1984327827906821dd447e8b210bb2182c3068a89196d24e62e68e9d0cda1bdc2e78e9f000a3ce436d86d306aa637c81b88fd1642177c2ec81d10c1618346e78cb705b61d5215ecbf72ac6152caed82bd1dd91f062e785d131a50af669680a31cad044e00284871e71002e005905b20c2001479c858503b5002e0028f39057a3e9436d86e702263df4243905d00161f042668ca28f83416c83080051e7200dc02396a51e2e10d464b4113800a3ce482d9061006e0574243905d0f82044c44a87c50fba2a0c7ad804701fa24e4a35808b01065b4478b4a8381f23ae4093493982a200dc02380fd163e039c0dc47c1800a3ce4330864f0276051c7ad90272ce259fc16d8fcb206e0b9c7768279030609845bf42e781d6614215ec0051e720af4160c14503b50af682d80e1000a3ce40d887f91f92044c0edc48720b9044e82d83c909ba002e83085cf0ba2128425183b720b1001600282c106f500160ed81131dda03ac00580050cbe193c8268f0f1506417c2128ffc83b7044c77680eb0222) (q (ReplayFast.packedGroup 6 0x165c5474aef84520a52547ca8f0a4a1b9c32f815d0a422bbc5f88e1117d12bbe2968be6951f0ef406b8e7094c7193c369877917e10526002865f0dce05245318f6d15de076c7d480d71c9e3ebc29081811e5a122c7d5859107922a3c1fc8e551f4e10cc738c449110a1f14b674e558b9e41ba547c1db1f5217342e8839d00f20f3c05d8fa72ac62a3a727c1db0906124436c993495df3db476e8f9f030a12447d74a638292384c002884714c60f6c1eb9934951f10cc7274a639cee197c2e6864f0ba20e7421580ef1e36193c32f85cd0ba20e7421580ef1cee173c83786e7007a02f401d86d30932298c034820f163e03cc07e8a8f1f063b6c7bf8f47077e00b4068813b094e1ed42bd81b8951f2a3c0c28ed91dde3bcc25383bf0b2634ba547c03d20d23bd483d8f65005a03441df813b27f25b02531c6e70da61264327865f0b9a17441ce842b01de39dc2e7906f0a4200eca6a8e71010259847438a6320d241ec7b284a71caa2bbc0b18a8e94c701240c381851dd63b647778ef31dc60b6c2538ee705ea298a743c6e70cbe148401e8f831db63dfc7c28f47077e00b4068819b0276129c7bc8aef05b60b842958f751ede086c3da4e7780761b9c2e685d100fa01ec033807502b239dc1ce4e858db6195c73cc78b0add39de11f8e709ceb03ac32b864f0db20544a1b81b89ce31b9c369839709320544b77811e9cab198437498a49c9f39c472a85311c9d39c629785391d0d384e70980049cc71b4c37384989c2764840edc5cd0ba20f5cc8e41498292076c7098005011a5bcc07580b51caf195ca524e13800a197c37385cd0c9e17443698e13321e0e7424c842b1ca716dc5a1484f909e37a270ed077086641b2709c005108f5944c9045bbac6615fe2bf84a3094a3d722bfd067095a3d8a2b2c14b2ad114063ba88fd164252cc2ec41db8a02052400286db0dce173c7d98f2d180e3ea483780d7086a3e9c0ed84831f5659f426484a30b8239d20edc5cf20de3e9c7968c071f523ecc32f86e70a363ebc0cb857f1dba076c0828f49095a16ec2e7906f28563cb437386d30932139c2798564820b011c08241db8db61b9c0ed8ad909a604160828846980f17342e883d72ca20e747d7841b180d14060a480050dce17342e886d30a020f5cb28839d0932106c5eb8f2d1f5e301e0cb8edc97af16ac5a1c0ef0eff05640dc4501829200142e7850120de1dfa536c6610dd20cda3bfc77f0fb3052c903477f8db61b9c2e685d10da61dfc1ce87d9099e126428a85a90ae11f6632f864f090616b40ac8e5108551dfe37386d300f201f41ec96b9093114060a4803d000a17342e88f2d1f52035c28083d9090659540a7839d1f5e50ac7d38f4907f210cc09a80f51f261dfc444859708911dfe01785cd0ba61f543d98117041e086415d81ed1f1915962e78e790b9a39dc07a81350ba20e741fc8e7b0aca18343eb87e31f6e045c0949933060e3e622b2cfa9089721bc22545019f523eac0a48565000a1b6c37385cd0b9e1b4c8378fa7086614044238105099e3d242538e771cf21b647db966b0c1a39ec82987548db31b9c2e685d10da60f6cc9845019f52173c002906f1f4e10cc0a48f2d0b9a174476e8195032e3ebc160968b073a151c49999351d163a34305866d0dee563c3ba4149800a00ec36d85cd0c9e1744369848b01fe12440a485011f563ebc7d4856528d658bcbd28edd073a066c20283db079e3e747db8fa7012210cc7cc87550e7a394a2b2cfa91f56011c02581651e921b647d3450181fe124432f85cd0c9e17440a8902905820e7421597a51d6e540c0b542c187b664d20a4c491091617342e785d107ae0e7420d906f07f2115401e85cd0ba639a47d58edd1f5e3e9c04280d103360efc7ce80911f32051c160807b029204740f68f491f1a647c25384893192226cb948fb6858339a40488f99028e0efc016902905c23e3410d87b30f7e02a47c941db8a9e1b6c32b8de9014b1e44163400b886a10ec83240058db6195c32f86e70c9e001479c800b014a417c0ed82c11e2e14047be80ff0aca418428d877f1f4a16dc273945320b610943c884352c5a0b1c7658f7b1c9e14c45ea477f8db6195c2b281db00161dfc3c882c70a023df4052905f1c26197c373851b20c20b0478b84e70f82416421d8be70abe2f923bfc5011efa029482f8e1305823c5c2b29061000a3ce407f865f0c9e416c21298ed1d2d15960028f390a023df407f81db014a417c005865f0c9e16b42d58fa5084a384cb1687d88a030b0478b81db014a417c005857b0a0216b42d596551f4a416c82c817b0efe5b3a280c0a505823c5c0ed905f001615ec2e785d120c214047d2817b0aca0f74536843b168529b6069958d0eff1f143bf4565814a14042df800a8a03029482f90610a021b9c32f815d0a420b0478b81db0016193c36985b720b61de427984350aca3a143c98e868fb33bb41608f1703b6029482f800b0b56595482d8ecb20b210ccacf42c183b6029482f800b0af6001479c804520ae3df41608a6d1eb61f6483085ad1f4a04dc5eb8eed1d962caa5ebc2c10c9e029432f84252de91f665eb80a50c9e197c1608425008a001479c90571efa417c0c287d897af029482f8045000a3ce482b8f7d0a02193c32f82c1084a1b9c29096f51d962f5a536c2c120b601140028f3920ae) (ReplayFast.packedGroup 6 0x41c24a3c145026e3d8a499c44b2cca3c9c78e8f231e0e3b547808f19079a05142ca821d01b2216e25387b48fc3010c0208ff08f872a3c834453b828a050c816444b806200b47704309a1065a9c83842a381f234ba005c00b000a0a8c7829921322a076c76e802d0b9a17441eb839d07f259447d780e9008a1b9c2e786d31f26036c184844b1f5612642c98d671eda0614b4687bf0f86216c29d8f9d20de3e9c02187cd1f1a08644998f990fab08bca1a47cd85c25972225c1db07ae0c2476e8f9301b617342e8839d07f2122c7868f2d1f32301c09f80ab0f7e1f5408c82bb2cba58d2184c5cd0ba6095cc5e992a85830d64a2341498b3a32da061c455196d002e002814901860c24002844b05821f34248848b0b9e41bc0058e1d0c9e197c2e685d1073a10ac32b8bea8f9b173c837800b1c3a1b9c36987cd093216a42e685d129260e742a08f090ae91f362e685d107b2395c1ce444b800a112c37396510da6126407787cc8c23021441345658ab6601a280c55b1bd1112e00281db0b9e41bc05e803b02a2112c02380fd0aca2c7a225c0050b9a17441eb839d07f2076c2e7906f08961efc9ea8eef0876139477c444b800a122c2e7906f0b9a17441eb839d03b6594401d84e508aa16ec32f86e70a361b6c2678bf517ee154c8368ef9089641fa272c5af1cd1112e068802d1f920544077803d017a195c330864f077e112cbc089331eaa59fca128f4b1e9a06ec272822f052a3d4413a808104ba0a0c4da44e59e9a203c7b589472bb1112e0a880ef041e0204024900100b6083c1df85cd0b9e18d439a84e109ca164c54743098b9e41bc36d86e70b9a17447d3843308763ea47d983d72ca2076c1ce8edd07f200b406893d50f7e1f547e4830909163eac1df953b1e92133c253978102762fe410784e10c221cd4c648fb686131b6c32b865f0dce1b4c79684992e7616ac7a484bb029e148473c40c3800a030c1518e551f4d0a8e00285cd0ba264841eb965101de0c241ce40c38292001432b864f0896140415186ab018617342e883d7073a0fe4acf47cd8b6e2e422b2c56501de1b6c3738bd48187076c0779651073e00f436d86e71dfa0f0477280d50442030c3e6814b0aca1f8476b8bd589161324577c5af03711f860a580ef0dce1b4c0888f1b09311f360ed8ed90f9a3b5c09a96788f9b076c76c83d709163bccb3084a717c9030e06a83d703b600ec76d80c31db256343e487d50fc22f52061cedb0112088406a83c101de00f405e804729aa052c58f80f301fa3b5cb4b813f1dce50941158ee31dc20a0c0dd80c32bb2108640987cc85470a8c06880d50842076c77244218b9a17441ed839d017a3bc42108e7712925b141148bf115dd2f56b9d80f91dae5b0470842a38ba217341ed839d017a2f54151808515de5944077830988aa2e42151c0bd17aa17342e883db073a0fe406187cd0f8e20bc60b80a715de076c77282a30612084c7714e1189163bca5c8ce7703712bbe2e685d107b60e7432b86611de210844a48e7717222bbcb624bf19fea0a0c8094bd5928e09f48068fdd050a3faa4a3c283050e402a499c3bf2edd14062e685d11f520f5cb2881db073a3b741fc802d010a034405387bf0f761f14061827d0a0240344994501807a3edc1e085011f56122c79689471f3204fc11187b2928f414c499cf91050e3e82280c3c1007a1b9c36984d52d6212647cc967f1f1a0874bc0953b1e91112e0a48443089614040028faf090617342e8993507b60e742a3893317d11406225844302920014280894717aa39dc07586570c9e06e42d68beb9cea1aaa5eac6db0cae197c373851b210a2f9c5ea8beb17ca139c5f4855501492fae32f86e70a362f9c84286db0cae38425ead085073e1b6c373907b0992128c5f249478906124436c844332691406002814908960e7c32b84430db614044a3848317aa16a428a878b0ae92f5636d86e7099215942dd8be4928f173432b865f0c9e17444a345018cbe02f42218005129200ec3278b1f17aa14042158a628a0300141cf8657017a110c4a4803b163e2f5436d86e70da61ba42808b7901e6035c01e848317d63bcc5f89739099241fc5f38be51c23157c0524bf18b9a174c2d4951d03d6405412e8fd097d700142418beb0b5216745f44beb96f217345f5839f0db61b9c2e984c917ca128c7a196cd041e07340f58fd697ab0e7c36d86e7091603f42678be509222a3e83d84a71ec9200e1a587748a0317345f5956317e21bdc33686570c9e59cc1a0850088970ef40a48005151e200c2254a638dce17342e886d3321a0e72401c5250cbe195c22180050b9a193c2e88803128f10ac1ce83db0d55200e00285250cbe110c1de80d7007a1b9c0758e110a422f9c5ea88030a4a14a453148039cee25241cb96c5041e0fe44a385cf17da17345f586e70da62fa422488890f66200c7958499027e13cc7ba8bef326618347c548038916200c7c14bd597aa02ec296956317e1200e075803b07f20e5c22496c51112083c40187b32f02051c7a38f752ce259fca1282bb05b63dbc7b98f711ef2096cac24e1181d6395cad2444b81ae17342e88f6d1c2204147a489492c5e3cb472783d9073a0fe4b9d844b0fad393e2928e629c23149406b84430cbe173432785d108563b741ce8085080a029c1ec87c31f56223c2c88448951f)))) (q (q (ReplayFast.packedGroup 6 0x3e1482381451ace0244791902f007a02a484383cd0e7a088ca6f40a98016081c0c886e70da6001418483d7093205dc7c28d671e4602140c79047012240bc06c85cd0ba20e741fc8fc70f9a406c7fd8fbd1faa0a0c12e8b9f0151030e10386e70da6001418483d7093217342e8839d015a002c2e78ef31dea05140bd81931db63bac6b380911daa3b9c01e80d301861f342258fbd042e1cd4a6f83bf20de3bba10bc4550e7632da061cee71de61b6c3698efd0eaa1cf406142078dce1b4c002830907ae12642e685d1073a02b4005820706323f1c22c853b1dea165410b8505319250d4c8f4505800a002c77a85951dc60104772821317d60514116844b0a0a0efc72a8eee8a77002c056830906322fac7e38207005a182c0058145000a0f5c2e685d1073a193c2e786d308aa1de483787e10b422f046058be91822303439186910cda1bdc2ec88b5116617dc48285f503ee0efc3da43198b9a1744002830907ae0e7422c800b040e05142e685d1000a0c241eb839d07f21b9c3698499015a1b6c2e785d317d60c641049053041e1d5454789110a7659847ef8b1f2cca1ecc6b388d08a771b4c18c85cf0ba6082403d86e72922126218cc2070dce1b4c002830907ae12642e685d1073a02b400586db0b9e24cc77e8ee50a762a3c1e68045017a41bc3aa8bf1286a0c64b384933a002002c0568beb040e05142e685d1000a0c241eb839d07f21b9c36984990076173c2e9802d2a7659847ef8b1f0fc21ebc6868c1704ae029c9ea8083010e24cca35811b01fe07bcc9249338b9a174c034804503d624ca488d01f1222406a3d9c02d0b9a34343d9825704ba1efc82797091edd2a3e77e8ef51223165422a8c0e91a300b42e687b31a1a1efc12b825d27aa413c783453b8cc2195c14a8ef51daa3b8c141859508aa2e5a10bc45512b1081e2e685d1000a0c241eb839d07f21b9c3698499015a002c77980d911a21eec3e28207202a085c78e80d91f8e3fdc1419810842f0c2400283d7040e1b9c36984990b9a17441ce83f9015a3bcc005907b008a03a46b38f83042e04cc29d823f845e521a10bc00b0b362caa103c6e70da6001418483d7093217342e8839d07f202b4779800b01b2234460b8885005a420c1038b1f2b0e3fdc11f821691a3029c9ea80871e3a359c7c1423f9de6198432785cf1e7e14ec16d967f04f241047e882611701081e18480ad1de6221458f908320ce010c00580d9005a17342e8800507ae0e741fc86e70da6126401d8049040e3c740748d671f0640540438221014e2f543df967111a208fa103c0d9005a173c2e993d50f7e1eec3e288d1040e09f4c0848d1841e089c29d95ba911b195c33085cf0ba6089c10394ed28490c26056800b0346197c327842b111a0c2483d8ef3080a170c5ec43098016223407080050b9a174432780ad0cbe10ac1ce83cf07b60ee403e8a632cae051418484dd11363f243fc88d112222a3c0c8817b03263bbc76d8eeb008640a41708bf6951f3bd4834802d02ee063c0218f85208e52b40488223205d244607081b291a3002c07080050b9a1744327865f08560e741ed806b007658c40d943098016223400285cd0ba2193c056865f08560e741e783db077201fc03e8a6309422344c06830891a3193c32f842b0db61b4c4688223043a24445478755205e06442028e8117bd2a3e2e785d32cfe08246c549119dc259fc77348d189422444b2b85cd0ba62344016844b2cfe07b477382bb0e7a52aa488d7992cc923460a280e12cae52b444d972a911b00142e685d10c9e02b432f842b073a0f3c1ed83b914c6002cb2b90731de241e48328145005a036402188d1111a1ed2468c223043a40acb3f8fce911b1284253980d1ec102b6005800503b602b4444c0e101be404a416c82d1f0a05d47a0482d82f6063479546d9905a05ec0bc9046815b02b436c8004905b3e140c98f788db3076cc9a40ad800a1b6c1ed86d9015a01ec0a988d131910f8e37d982e815b00142e7906f001620b40a285cd0ba200141ed839d07f21b640ed9657015a419483483c907c601a41078229045a58bc7f88fcd1efe0104018817b0a0902b641685cd0ba200141ed839d07f21b6400581db2cae068c36d86e7015a22241f18f81020a58bc2678f61094e170c5794889877e010c0a28069041e08b4b178f6f00621ed425084a7301a3d1a056c82d077e010c00581450b9a174400283db073a0fe436c81db2cae02b40bd817920ea411c3e68fd500620f8c10787b50942603454743e3b1921cd448840ad82ba0efc021800b028a17342e8800507b60e741fc81db0076174c444888d31921cd41f1804701fa02b4a43488d841e08b44468fce91130efc021800b028a17342e8800507b60e741fc85cf089e244444487351f9218d4b8e84dd041e128425387b3301a00c47a5482d910a20b4833488d80621412442ce55000920b600286d90016068c0ed965707b617342e8839d105a58bc7c1907307f20ef42278885111a1f1441796cf1e3a0394afa948704ae083c1529014905b41cc022804b1e3a419c21985c315b10f8e4888f8120ca0f8c7b0429f905a0a7a5fbc44b1dfa3bcc77a8ee1028a165410e87b497e33b547798ef51db23bbc6b38595094e0a8c76d4beb81be03647724bd5928e14143d78c17014e2e4677985951de92c7ec549067079a) (ReplayFast.packedGroup 6 0x57247b48f67040e03a4139828d051e19a4b5d86ae84e700f48a7820701d201dc02092272b92082c30186010d5d085e12e9222840f010491395c91ed200f48a78207018a008400f8095012e50ccbed83b0840f00f48a78041244e57247b48f67051a0a3c33496bb0d5907ee1e5942283b701dc03d96630165074e8409555040906ee06b9730836711fc24686ec829f053c9d48433274d053e21d8435274904162db992080af00141c486e70da60414c9080570b6a06ca02bc105019e1dfc02b99212c9a0414067877f012264840828057019e00141c486e70da6107405a801d2d46126c0a78151035b0d7c08f414f86ea64840828057000a0e2437386610c9e1b4c0a781ad083a0dc413996a32cfe126a0d6c14f035a04120d9c5b7092906b600283890dce198432786d306e209ccb3f849c829f04140ab992100ae033c00283890dce1b4c05995db002e007420e849d092a047c1ee8dda82330cdc0b740a5814a0012082c00b00ae3e4c06a95991e0902961c486d30209015e02b80a50232036c0058f93019e383c08b4119814a033c3bf805701b6002c7c940a580ae036c00580a5023216dc7c9411981ba002c36d86571f5216b483b8791058e1e1482840a580ae029406d800b1f2600141c486e70da616d424a40a580ae036c06e9012812300141c482bc80af002c76e80571dde02440528ef101ae046476a40a58b6e029208cc0571dde024408c857b00b2173c2e8814f07a6139c1d9414f800a0e2477c8ed90dce1b4c779814f1db6359c24d414f894a0a8a08cc00b1dba00141c486e70da659542d48494814b1f041e896608123015c777800b1dba173c2e894930761015e76c80050db61b9c1cf837f014a3b5c07a80570a9e12b42698119029e06b476a843b012106b606793e4829f12b42a7800506fe1b6c37386e90da65ce40488ca30aa6328208cc00b1dba00141c486e70da6045c2d9849c822f5a840024057814a00141bf8ed900163b7402b8ef9022e3bc40a781190af616a42d68ef51de610040d3c4a70715053e00283890dce1b4c0e9411980163b7406781b8822f3be40058edd019e16bc3bf839f0db61b9c2678f090aed029676c800b1dba029425684a71df23bcc2d681170942002c76e80cf0cbe1b9c6b381190a423a12052c0a51de2038c772411982a25ae2052c0a5022f3b5406a8ee4814b002c76e800506fe0e7c76c80cf0db6195c37386e90da6359c76d80f90122045c77c84d32e7204642da85010149046600283890cbe1b9c32786d3085a5a8c24a411782a22bba048c05700b20242082c6e70939030e2e785d12ea90246048812681570dfc1d340a783f60492048c7e310c60e9a005cbeb2b3228ba002c005001602445f581db034d024606180050122120c005848b0156384c77a9649014e04f4a1f40c3840e0462053c119001602ac09e802f000a0244241848b0b9a174c3fb87fb0fa6029cb2480c3031a076c08290751eca163401f80f5210a045cb2a82bb32360ef4a56820f03da3f5410c901a814f001404880ab00161f4cae981190906122c53183f9014e5cec0a781db035a04147b085991ec906b608c80050122120c0058f810b323e120a7c119000a0244241800b1dea3b6c76c8583029e3be208cc00b015604f401780050122120c2458a6307f264840ed8beb2c92046444281ad0fee1fe40538ee51f7e3bba0d6c00b000a024424584833242076cb248beb015604f40d9411980160014048848b090664840ed964917d602ac09e81bb035a5bdc00580050122122c241964917d602ac09e8a6307f21f4c05381191dce0aec15f965d1dc106b600580050122122c241992103b659245f580ab027a298c1fc81ac8377002c00280910916120cc9081db2c922fac055813d14c60fe478681ad9dfa5bdc053cc170fa6575405341a79112002a056c0df036502ae00285cf20de002c00280910916193c2418a630cbe3cec055842b015a030c0828f29026e0fe479980df1e7a0ef47a08599089e223c3fe81b0815b001404884830916298c1fc800b1e66037c79d80ab1e7a0ef47a08599089e223c3fe81ac8157002c002809109163ccc06f848314c60fe42e685d303b6592476b80ad1e8a3c3479a8143034e06cc3fb8c170156095c12e98bd1e5d02b600280910916076c76b800b0906592479980df14c60fe41ec803b015a3cd40ad888d03763cc40748eff27aa0a0c3dd87c5302102b6002809109163ccc11081db1dae00b400584832c92037c53183f9028656ec3df93d5015a3bfcbbb8f2a83770014048848b1e66076c76b800b090659241ec803b0cc2193c2e7815b284a3cc42f981bb1dfe011470d963f04563cbc12e8b8083770014048848b07b2056c01d94251e6217cc76b800b090659247998a6307f2195c33085cf017a4f5414182950f7e287c40780812bb208ac0dd8f2e840f166c00541a7800a0244241848b0016166c7a041a5877a52b2061c0050122120c245882d001502460028847012102b60bb9708815303dcb4b409180161b9c36980ad0932081c0618b91032205dc0c78f85208e024405482070016030c0d281a70dce1b4c00284990b9e00b40c8817720f6421c8178f85079a1cf41118d671e4600f403094ad113e21242708311057641bcb3887c28187081c37386d30932002c061802d01b206440bb818f20f6)) (q (ReplayFast.packedGroup 6 0x211e01b8035108e3a3c8e18037006a5f1a3dcc35515390c6600a8701007600dcb5785050ebe01bc036807100e624dc4a6831912ae238c279875915fe18ec2a3852508c21bac36e896912a6250c451874f07d2157c497850705521be430e88a52a6a257a18cc03b002a00dcb57894d0e0214143ca855912d21a1c444852708de0c6456c894312a60d6c493895f279a0fa449e868f0f561ee2568cad114a52c165828ac6963f29f43ca8a6a960b2bec5788b251622171437d86cc95b743b417990b2895300dc01c84a88a4f005457f88890d0e092401d80372d5e01bc036807100e62bd455e8b0d1636160c23185270d3e19ec4ae86b108862b6a54ec3412f7a2a744e14aff8a92238a578c03b05de2cc22c1c01500760bbc2c1477d802a00ec177877c95db1ca430e874e95bf19eca4e4ad98c3a6232517ca2f15e215545764a2f8ab2157c58249cb8c76299a3beca492a5e2a6a2c1cea713c1096639d873927690056517801515fe2b3c3858259166207443878ad912d2028c0378035007201c4190858321d1005656f89cb14c618ec51782590a0a00543af8aff16222bec2318b1f14a61bd45478b310b8a558445a877d14f92c7e282952f154e08f453e4aff802a1e4c2824adf8c16272c531863b145e096400a8ad90a0a1e4c5888afb0abe118c3598443304e25a2531c037007611a4273849a945f096428280151d4e1e4c4f7463b806e00ec235853d09391486235853d0a4109665ce89ca802b272c5ce8ad9139614145a38ea7151e27a4577801515ee0e2c31d853d161d005659686f70ebe2bcc587846b15be1a542b1853d165a1bdc2e2867307f200dc00a80390076125c4d8870f149e07445178a630eea4bac47e825911b52bce2af941895df0d544b2463b95b22d1c2968505151e2cb437b8ea713d2272c01b8035007200ec23484e709361b5c3878965149e18ec05198df03a22a8c47e88f521de093443b88a121da0cfcbec878502ba5e4256cc9cb15b22ba62168ac295b3272c56c842d8a8e3e8a1d9c781076610b256cc5050f262e745634acf8e1e1c1c5294aafac6e4f2a50fd3cf01465e824e5ca1f13961414488870711122abc65b8ac3161e2594337846f2aca0d041ad89e91546028c11b8da6955f141401a8011001e00e43cb8ab9160a255c753846f2b2e27641ad8a4501462a5c0b981d102c6430250fc5051222092458d87971659272e28289138d0e244648887930f2e2c92488ccb70f2a2d1a416c06f006e00ec03989128a0b20b434f8a8f166e1414387870714b22d3c55789111596272c2968b14922314941638a1f1f462c542948b268a0b20b4488850515962b3c56a854732152b560378037007601cc24b849d1f4657aa567c06f006e00ec0398b9d0a96244e24b95eb09391416416992d12222d2c037807112262d3c540959714b20c841838504922720b45478b3713962c542968aaf14b264b4338891116961bcca978aad0696200c11b88f511424fc4489896e955f20b44888b4b151e2cdc379992d15020aa418397b2951f00e401d870b0bdf19e42f74a1f8a82613ca0d49cb905a22245a7846b325a00dc01d89cb0a7a12743878a5903a2287c4b74a63807200ec2038405261616ac9844a2f806a00e401d90f321de43d420085ab21e1287e01a80390a72028c879488988d600dc01d87071111272e4168b2712221e645a54911905a00dc01d8701122211ac3ac849d164e14942a18541169e25bc5658673325a0bbc05198ff166e1bdc3ba88fd10ee4fac5744911905a2c5454089cb159620b401c8683166e171401d80372d5e2bfc3928911164e1544231876127c62d3c29486f70cda25bca958a59114654bc1538aad035e62b24e5c82d162a00ec01b96af15fe244459393cd0f5623fc45283f915021c9423187610e0200e44b789cb14b2287c24e854d09530d842544a1f905a2c543b0803b006e5abc57f846315021c944888b27279a22943d588ff12de272c52c89e38dd6228a4e5c2a931722d3c1248b37126717148044911905a00ec01b96af15fe118c47187590a4a151c2a486eb12de2b2c5a78673122220b4c4997ab2ed22ab2488c7ab11fe53444518a5891a3097c976482da80e20b4a00880f80de00dc01d80730d9e203a444c543093922168e490df02fa4982423c037006a3f4a416c037007650049df86cf0dba1f0e3e185a50935203e36e872f09fa126a3fec67328891f8601b803b0e1e62cc3e6c6eb09391f0e01b803b0f831b3c36e849c8f771b5c24d47b38a12142c23183e9155d1e46b1585088eab472cbf292628e0b42948e1817723651abe54d8249154d180e336867513c1160e53e8a53060e2d1a29dc675327d141601a803904922cdc4b781d109c3028c87444d3ac525272246cae30ac22c42225cab90aaa2aca216caed0ac62b521d9c3b30abe157457443b395fe158456743a7814625ba1c5c0370076139c24b42498e0a092218cc36304861a24b4743098092011415ec66730b10a3602480450521081e103867d040e572433c828d0632494402092270612081c33c904f24460af485e84031396097491643198082489c18482070cf2413c91182bd217a57241e886a91b0648b4929924b04ba175c4f143098cfe081a15ec03d229e5bd433e8206853f0a7c0d8428da49609ce1e78d82840f00f48a78041244e) (q (ReplayFast.packedGroup 6 0x2c521c5c1f928c1053e0a79199233610c48cb43198ec25e7a0b9c31902e62a3c598838b1222018c33f89ef091a2a9c3d98a53002a289c2378ac70d2e1d7c4b487792f1d123618c817307162c9401d803712225abc57d85590e3a018c33f89ef002a289c34b836b0f0e241c9e886af14f90e2e0b98319002a289c01b8035007200ec24f8afb2d5e0e2c3dc8b470a7a27bc38989691622123413d88e106824544553449f863205cc571846f158e2a3c598866f093e005451380350072158c32589ef04f623843be834131362a9a325c31902e62b8c2378ac7093e005451386970ebe08ccbda890b0c9657e23dcc173063211bc5638779151e2cc400a8a270d2e1d7c5318acf2f1e25a23bcc3e715c51abec268968893f17142e38b310c322cf2237c3190cfa018c216891088970dac11d849e8633112c23788e30f5a249c18c89e90f2e2e744ec431982e61eb418c866f0b8a1a5c3af95ff06820d6c4e1823b2f3e22244e9446f91c608cc12481730e0e222422586770f7225745858b9d08de028c58d834106b6369c357444b8d0e222438388e30d2e2acc4a1867b2b2e2e7423787791476112c1a0835b0a4a2a1c1b582ab02c646f43c847b98ce21714444870711c608cc34b875f00de01b403880730f72254cacb846f07d224bc1a0835b11b224f4429894c8f7319c42e288890e0e238c11986970ebe1ee44ab83e911b2229cc719597289e28da4abd59714811ee6343888904661a5c3af81d12f1e0d3c9e783e9102e1ee49f8894d86d623b2471c249002a00dc01d8a192b2e17144fe86fb173a284c3cb8a232bfe0d6c50282ab12be2224b578687142228343668a0891574774880818925751eb61b197bc8efb05cc325c36d14f9149e15f910a88c31c3c9ee43ff8dfa55920b9c77d07fe2a3c38787930eda05cc4888b2d0a4e298c31d86f715de2bdc5798b0e82e72a3c3ca86730eda1e04037806d00e201cc031867f08c22c5c58f8b1d0f660c5c37b8a970fc214940b94461807600dc4f1875887ff1e543c9877d002a00dc01d8957151e11841ff89fd1366288c50983510e025abc31d894c88c31e4c339876d0cfe018c52788ab0a7225921ffc7950f2601bc0368037007601c403983ff1372293c52287012d5e18ec51e990115e629021ffc7950f2619cc3af803700760ffc4f089e913b21714b5788e30eb22734292892708c21c74a9589bc87ff1a5c3ca87930ebe01bc0368037007601c4039823306a20fec5968b1b0e025abc31d8af515e62c321fdc3510ce617140e883ff27960feca9b88fd103625cc46c43fb87f6101cc9d864a87ff0d4433988b5117e22b43d6881f11f6099c1ff953692e70ff413349578dee1be44ab495f802a00dc01d87130e3a288cb578a0c929b28345798a1092271a6cbf1477d929a1db43c9877d00c6244a4a6c94d0eda1e4c3ca891300c6228c18b867d0dbe620455c494d929a01c400a8013040a1db401c803b12be3d3c17780630cfa282451d8abd157e0db40e881f925c5257e3c98913958610b4489494d8eda25343c98ae91221255e5478a48929b1db4031867d14bd22ae00a8a23006a00e413d88e104ea0d04551823106d6634230cc6790c3120561b5955c8bd700e401d86790bd6186430588d316751ece01b80390e1e0d5c9ee4619807200ec30c477d8cfa19fc4e4458386be0d5c4e14527806a00e44f4850586be09ea254c2a912650ece38783170ea10c664f7824913c105ce1b4834b3281005603780110076005401b96af025a14143c0803500720c640b98ea707662c5c3b687950cea0d5458f82ef00c62c6c33e86f71572028c29c877511ea4fc4c618a972a5e2b4415481d115b65eca1d9c173063200ec00a80372d5e14141d985270b061a1c44484a9147628bc5208a3d08c6609c2218ade8b07149c1d9817306320054282875f163e294c031952f15e219f455385c5158e613411b88531a6e2b8a293c52711122692293c3b302e600ec00a80372d5e14142938b1f00c61c7c154867d1609149e282803b002a00dcb578173145e0c6401a80390d0e149c2e286fb03a2160c5308a5f14d6299c38e97750d9a0d6c1558a5a8b0705cc282803b002a00dcb578a2f0a4e074434383190e021df4230849d0a4a1ecc45685828f67141442888a5309a1ee43d9846302ba2a341ad833a8f7300d401c8ab315260d6cbba477d8552141438f81730076005401b96af145e149c37d85c50ebe205445a85839cb255821d9c1731d4e00ec00a80372d5e14144f789d9137a27341248687111212a438f89e11392274c4dc85c50df60aa4366417386320054380803b006e5abc28288e309e61d6457f863b0a8e149423086eb0dba228c3a7860b02e629f457d8a5316222b1c15483e90abe141c45388ab1642531c1d989ef2f7a0d64553836919c10ece00a88a314a655845784173802a13cc380803b006e1d6436e874f0c161bac451846111c614942a3863b06325abc282817306460934a23833f068205741d985830f7228f451d877d1482211e37b94188f7319d401d94d111fa23d459088a12ac214241778b0a8b073a9c282875f137a160c4dc871f0b8a19b4a9541738632005401d80370eb21bac4518ea70e0218ec57f8011001e05cc3dc8365002a00ec01b87010c76238c18c96af0a0a00d401c97bd108e16a41d9934712e5) (ReplayFast.packedGroup 6 0x98cc4f826732220b2c19783c7043e05f409f80a8839b0aa4183849e82e704ec09c937880e732ec634836918f101c638782b305d501b609d812680c70934149403b8d1209ec13b81bf03d900e633c86272ef900de0078047140d00d60be96be80572f7c2988e60802b187c35540138066100c1e194ba801f05cc3bc8037001e2ab41568a80801f003c01b82a70e1e603c038801500260814031806d0baa1de401a803900e6532431a802b055a2814551858318f618340fc90fd25ce097498c402b801e1c3c124893700563e3c29889ca805701b4031800f14f200dc15398b30e1e603ca648a730c1a00544ff86930ef2296c11d835f137a24dc48c80730baa01c431a830106e20d0436182490dee19b42e2803500561dd492a88fd11f62c8440d88b90d3a5814a7885d92f2a1cfc5308a5f078a0ff40e6879909b20994b2190e4806f260401b848d049201b437b866d02e6005401d8a2d1fd208ecc2d834d12dd00ee01b848d049201b437b866d002a00ec1a5823730b60d9c4bc403b806e1234124806d0dee19b40078015006a00e401d877511ea4fc46e18505136500ee246824906820d34493800f0e1e603c36f803500721e2c326865d04f100de12487730a4a018c007870f105a149412480371f46297c29c8936806f1234171830100c605cc00a80371696288ca648367319a2cea01bc525006e14940318249001e1c3c00a8ad50c7628242968a10806f123438c824900da1bdc2e2875d001e1c3c01b803b1b861864428448d8ef22612171c00f00c6092403686f70cda1de40b98015006e00e41718341091a2ab45028a5b1546180c3ba88fd29865e34a648c7a8c071df4007448d801e00e401b82e306be0d04124806d0dee19b42468603001e62cc36f801502e61eb43688a2c8f5b003cc5986df0da23fa2301c77d30b5018e0b9801500c61d6c516406f91a6391c6e140638072003c01b831705c60d0445186eb054e018c11d824900da1bdc336870f0eb63fa4410985a80c701c400a8013001e0814124806d0dee19b43bc870f02e600dc01c8aad140a296c39383170ea20b8c49e860b06823d3c0318c7b0cfa234c54388c30a725542036c779001e00e401d806d0f5a2a6a036c00f006a00e428287b30492003c01c803b0c06572c4f0834b14de370c156836710a62144a618fd900da018c596406d94de05cc038806f00da01cca6b984529922ca2301c6030cf22782301c2490696180c3dc87b304760924007870f0cf22cb4537867d0de21e641568367157a616c58d863b0a5a2c2a3dcc1731fe619e459b47b3801e005401c803b14321eb633c95ca8efb14943f046038492003c01c803b0cd6572c30147798f66003a2f5d15f050e4aca124c00f0f66092400a8a27154e29f42f58dc310a6530c0b98b4f151e2cc43bc872d0e4e2cf4bc68b468ef309240b986d1169d17ae1248aa7006a00e41a0827b13de0d244b440638492018a270c6f9068e619a216c43b26ad0fee3338428874f4604141931c802357f40e89916801f003c12480630cfe19f4326803b05de00440b9801500de01b4009807100e608147a78fff145a2d3c4fa94d715960fec5a0400f8022003c0378071074e0d641908037007610b4a5186d10d9e1b743e1880e885b2a3c0b9806f00da00d401c807100e62d2c54089f512de535c216830703a2138456543a7874e004400783410ef21df400a8a2315462cb46e18e470bd51df60b9801500de01b40388073060e1c645478a1915360d9ca458b292992535a3bcca8f14dd0e9e0078249074e1de2216c24902e610b23bcc17300de01b4038807313590e9e1b285d500e201cc33f887f299218d2008c07100de05cc52c83a70642293c5198015002608144fe80110ef25324b028a4d025a07e43be8a490cf25fea3bec07100e61754306863524523fb443e46199ce612721d3c1730c31003e0b9800f074e18663ad8a58874f0924031864d006a00e413d8173074e18647ff8b4e8c3305cc1a88618874f0924031867d00760bbc01a803904f600540098071040a3d3c1d38a7d13fe26f45378a5f14e60fee3ae82330d260fea1d3c24900c6193401a803904f605cc1d386199ffe27d21d3c0710492018c326803b05de05cc037806d00e60e9c7ff94d6874f01c400a8013040a3d3c0b9803903a24b843ad8a2d03f22d02007c035007209ec124801500de00440098071001e293c4f48b4706a208141908a79151e2cb40e8812b1f69003e4be8619001e203c368400f80e201bc19083a7006a00e413d8011001e18ec0b6877d0f5a0c1c4c047ad806e00d488491e524f605f4490477d84921df4c8189ee8efb0d447f14619806a00e413d81730c3227d2216c42d32150e9e3bc984b02e601bc036807100e60e9c54794d6874f00d401c827b02e627d41248b4f06a20744875990b085a0e9c5654619849205cc5a78351002a28b4037806d002600e40388073040a2a04190830725de4c6c0e881f929ae18645a047798d9e05cc3688a588d5f06240ba90c48c970aac237428984760a2224fc6fb2aa5092624f875b0491127e1248b9d101e1b44124448d802a08ec11b89b288df1c5c366424982e6565c52c87ad13ea1a1c565896f049205cc59b81d10ce200545168233173a2c9c01a803901460d3cbba826706b6205c40e8889155a22843f9887929f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e54afb8b18881757dc59a42c3933210341a082c306be26240168031006600bc2058b2312ce2a944f682370cee099c40e87f310f22472205c02d006219cc208840b152a08dc133881d10f227f456b440b8ce600b401887950816099c11b82331556501c501440b8f2a00b4019802f1032207445687f310f2246c20585a32b06256c35ed86512d910464eb87950eb627ca161c999081a0d04016803308221af43f88aa514a20aac161840b088a2b82161c031005e21d4439883510f60b0c18088c515f223cc57047f18ce623744ab87750fe21e5437c986514ad2376016803311fa2c8443b88dd08161fc42219602924b1be450446bd9646290c54a86bd12a9247e34286ff27b617a4a06826d21f644dc83785f322511fc64ad87f11531237648d866f140e29423f8cb2f148e1af637c98b92fde2822208cab7158a28e454286f914121e5441b8ac91642619448d8aba881b0ffc1b0835b27c65ff437e8765068200cc002802d006200bc2a1840d15222a1449d8a3513822a541f493f50cee20d4ab5887311422374545872b08d223143768301054e0b0a206c02d006600bc208840d147e28e44db81630cee067c3f8956a882300b4018803312a2250449283e90cee08dc133947f08211036155802d006200bc35e840d13a11af60168031006600bc35e87ef27ea067c0b18ab08d7b08dc1558031005e20d416582c30d7a0c045818ab1118a4f3c575881710f623cc569491d8342168c205491b806200cc33689ee922f02340b54915a8d21dd2473d8651625177e33689ff12ad10360b186bd2fa10b265ce89a3133a0b242ef840c8d6b0aa4a62440d9332171c20686b50c4e265a206c75d005a00cc59a891f0c4e19e44be843930da27cc5738a2b159219d411983e7304221ccc11840c8bbf262c1648997133a189c2ef48b38df22bca2efc99d1332177c33c843912ee25fc371c36d12a5177e4c7839789d61cac48142c9872e0b243378b9d168a27d445e887915ba27f429c896285930e5c33783f90baa26642ef86f713ea22f445f887910721b8c45984f30e020b2429e94ef04e6239c56689fd0a72252a473c72b29e50b26018802f15d62994aa688c5147e0c0416448b38cde27d445e8879116a22cc4cc802d0066262c1f38905081a182cc1146e3805a00cc1f4852d0821177e3378b9d006200cc53d85df0df6294418b954d09e61d5c57c860b0bba22d4459890515c1177e279866f006600c42ef88bf10721b8c45a88b30eae182c4698a25280e2d3446288e715f20e9457046e3806200bc1808317059229421cbcb9d141a268c50789890cda27d445a88b3133200cc002854709e60e5c22a85c3036e06d44d287b3123a245448b838b12350e5e38084f300fa0e5c24a84970dc61b74381943c85930aa41644451863e0c744c084510b85283ebe58988941b2b044cc8b9d168a19b44fa88b511665f2c5108a7711a6182cc374a09806200bc1a39832940f00c401986fb0bbd2816365832e8d7b1af435d802d005e058c0cf965f0fd927fe50789f493fb00b401997b892fb00e431381e30d6625f44de831f0ead27d6018803313df1bdc2ef49e982720bcc4a696ad2841278e07f816a9257036c1098a1512552786105820d00fe009c1d8488d9c521604756400f801e22324ecc00f3161274e0078e1a939b003cc7c49cb801e5cb223bc00f08ed272600798529387003c74a4451801e1142158c00f056126f60078a549373003ca6a49b3801e5d824d2c00f2c1d261600795008c5f003c31748f7801e23da4c0c00f28ad235e00788d689f3003c27c497d801e29c24bcc00f299911e6007847892e7003ca39446d801e11b24b7c00f284925a6007942892cb003ca0b4029801e00a2040c00f0101216e09d885a92bf1b7c3a9495383f2254a12fc25f04b643c24aecd7706da0dac6fe409b81360fda4abc6f7239d254ea30946d2bf1253609c81249287058ca0241a580860692355c6ab2a25180e0ac860289c30aac270493d81b22a0a49bc34731a124be2bd8d4290671c2c41949278df65efa1f1c67107c506ee01e81ba900719d440145818a5616022b2c7810ac924860a581b892331a5c8de491186ce6332055c3bb0155238e068981091c31c3ca8442eb8e1e0baa3d9c4690f65081e01f820691b71c3cad748b982a605543ab48a386b25e4a444c75d2a5506be3b081ae90ff1d7446d487d8ebe34da416c6fb1df520863b097de8fd70f7c3f5480f80665b720d2c0e103491f861aa835117691f0e23484e905651ee636786d5099d1ece025804709d21cac26747ad8c9a1954149477da49e10cc928477987b60e6c31a473fa79a4c7c47946ab8d3e503430e8d7f2df6413a174c70f05d11a2625d9522898b0534095812f098a578a31dc6211e3d022e04597128c3f003c9fd4619953e032c063845f012a1a7cbad45538aca601c2a98cb08c1b003cb814603a92613f2015c02b0a7214b4602430d827e0afc18645f586fe0eec1c745e7805a03443d14583ade65a1c24b4505811a14540b644d988d21cac6bc443d8bea179c21e448d801e1b743a79759045e53ea171c56319410ace38084988363050c2c781b084cb0a14141932e84c745f48b7828123210926395870128a107b6aaa829121a65d9a054c343046e0aac0e886fb0ce223f447d88f51642206c41a93f12796) (ReplayFast.packedGroup 6 0x21e66a7882d1ae91cfe67c94c519a919263f483270c1657fc1ad8c7b05ee0d04acb83ff0e4e1cac5ce988f0d0e21e432443278cf6527434f86310fd21d94c20804501d2187c1bd8933064e5d72258c8912ffa19ec34f95cd2bfe0d6c30587e918f60bdcacb83ff311e13a439f8e310d7a242c59094c3096224146848e352ac236ba448d5ff06b613a4c478b9d0c161fa463d82f72b2e0ffc39f88799c621af44858b21298612c44828df511a635ba39fd5ff06b61d043f48c7b0682565c1ff8b9d311e1a1c36886498b8e380468a8db91c8a38fc7168723127512c66838dad2ac238ba193c6310d3e5274c2084591fb6186217bc3270d0e623c5ce95ff0682565c33d87e9126a0bdc11b836b06d2319c3248249087235746ad8d4d1abe12c45c5464986d20dac11b86270c92358c6b08d5b1716171c3478671063112c6155840c85ef623caff835b18ee24d4aff835b0fd231ec34785c70ebe1a1c5ce97fd0a4a565c33d82f71bf2366c5db8df307d219dc25482490e7e37d411994bc895319dc051860b0c4e37ecab0978f117a356443c97ea85ef24d4aff835b0fd231ec38d85c70ebe1a1c5ce97fd0a4a0d04acb867b06da1cfc30586270962118c17b8e2b1b561becab082a92f4d0bde231855f0e361d7c1f482f70a0e36cc72084a9114912c6313860b0eb619246b7887b1aea2314154830110590bde2aa867706da1a3c38d85c708c64f3445388a529860b2444888f1046207cc17c82f709621b342ce982728ea1ada39fd5ff06b61fa463d8687173a19ec12484391ae635bc6b5873f1ad924d6343988f173a1d6caff835b0682565c33d87e9126a38b47228c7b1b72380471f83e90cee171c39182a90ec224ec12484391c7235ec9e6823328bd24ee30586271c9220b437d83010d9a231471c4935b11e1d6c65882370d0e2e743ad95ff06b60d04acb867b0fd224d47048bc51c3e19dc2e383190d22382a49ac2370eb60ab41b38935049210e46c38d8f174210346c0493586ce08dc3ad860b0c4e192443d8ba11b02364c0e895611d464f3a324c6310d3e5274bae9840864f1d6c1ff8c372bfe0d6c1ff8c2907fe0da461342418cf61a7cc46949d0c625d7414b41cb8aaa241ca3c890b29864f0461885c52b2e24d4bfe86fd2bfe1fa4292834102ce0d6c3438327014e27146828c7b19ce3aa41f493cd0d1e1b2c23284670a163424164816104921cac3058a4b19f2072c4698240814f4f44a3c8163014e14243248a04864f1554483947912123f644858b7117022dd45bb868f05560fa49e682c90a162dec19382fd16e524d62aa890728f22e0c3438d1d07d2029ca338d1087eb1154a0e43f387e60fd40144933836e06d449989cd0b6e1aca499c1b7036a26944e6845b0d6524b622e845b0c3e0dea492c3e9014d207e3768495071200121f1d46707fe391469f823705560d0c33881d12ac20f8c45a88bf27e2207c197826702fa304a1b9c37303d5247e3499808923b081411382290ea1246e43284ad29192436116822f05d1239e1e2838e91bb13a42738cb690f72c041b4836d1a9d091612182449083023cb9941fb805a036ca5640bf81c6113a053c52b2f09002611081fa800f084cae187c9017e001c00480a6903b0dacabb481787d214bc28347f188c624ca17ec71f0e5613a4462846904920c0430582fd02423b1a3f7c3d12eb917fe0b185fe8fdb058ca8745ff921a21542ff46c387fe243435e88552bfe565c1a0835b0fd231ec36185ff86561b2c2ff47e98cf63c923c8c6cb06551b0e63d8163176257f45c046bd8d1e633a2ffc791065a1b0cc6c45df844a5f5a2eec7650d3619ec33440b7811e02da208c5ff281910369e681632995102e33c86b087db19dc40d887701464fca164c7612ced0b0e1f68386833f11b41c3416793320b242068341006200bc161835906ae059c591896714a227b40cf8a7b0552102c5978a070df660b2205c9ed005a00c401798650c4e19e45a68841087229ec3478a2504660db41338817103a4f043f987870b1e06820cfc6710cee2cbcafb8ac482cf177c0b3867513ae277cc32879513e5059e1918031006600bc205841102ce290c4eb8955156e1be49fa986914d1059e018802f0bba1be40b3877511f620d449a82a90595059e37c800300020144029802d006200cc01794d111fa23ec47f8877106a1fcc16582cd033e0aa418788430fd2059cab5879530ca2b222eed8650f2a295a208d5f7081700b4018802f13be256c52395370df223f447d88ff103620d43f982670596067c11982a702ba55b450b42c393321034161840b06be268c208893b146a1774a6888fd1642246cafb8a988bbb2664016866d0fde2a62208c999081a0b0c205835f134610444aa892d124a20dc590891b12b61e5435e441193321034161840b06be268c1a0841102ba058c2ee8925106e2c8448d87ed133200b458c87efac060bbc3138417123d1fb63ca901711ce2c222eed017147d1046016802f033e1fbc3f6883527e224945218411118228c2208c23b13f61e54a038a56881710341a083650e1e0c5c2058aa513da08dc33e875b169a10443a88ae114f61cac57c84390dc62892208c02d006200cc3058627165e19c42ee8ea304cd102e208840b046e08cc54a8a03280e1e54555440b8cea00b40188267103222b448d875b0816)) (q (ReplayFast.packedGroup 6 0x8742a585f30c1e073c2b285d72692447c0c488288acb44949aa825d0ac9183e96985d7259117ce8ff85d723e9073e0e881cf008204f42b285d72692447cb3381890c1e2e022b2d12526aa46540c497628a97010498392ad23a64ba497e9169078e088409e82832845142628485a10b464e6a284d2cd0b3a4b2a280d32d0b424ad2204c5550ac234921f6c5650aaa3252181cd3519b6244467e42ff846e57f4a2c8da0858b213c4978eae853b57fc33d95972ffa17cc31393ed064e0fb415682ff05ee0a743f487350a4a059c21c875b311e0c0c3f694c7121e21543d58851106a058c01c81c906821bf45ce88e909061ab46ff874f0eae1a34284871106021aec2318787058a374a1f6c2ff064e0bdc14e87e92b2e1cd4aff97fd0a4a059c2f9867b0c4e10e43ad988f06061fb41a093ed071200e40e4885307da058c9f18e0911d2190470143038c4e4fb41c4803903925ff429295ff06820c0c6d095fd10a60fb42a58e04860708dc31393ed071200e40e497fd0a4a57fc1a08735055a0ca442994c307da0c0c6de84172c050c0e18186871af90c0e3438e65156a192472f42ffb11e0c9c17b95ff0682565c1ff8303081233bc67e82ff11d91026193830304760a742f986270eb60bdcbfe85252bfe0d041ff8163065a215417f87ab1a06237c1248cfa860717ccc47829d0cf6189c21c832705ee565c1ff8cd119a6336cc7382ff864e17cc313875b0cf610e417b83ff298e243c17f86430476338c38f85010f0d0bfe42994c3104a17cc313875b0cf610e419382f70e6a57fc3f497fd0a4a059c1a0959707fe102467b8d4513ee338c391869303f2244414488d305165234181830505fd1026a63890f0cf617cc313843905ee1fa41ff840919be1af4280cb9d311e33742aa8cda88130bdc4288fd9064e0ab438f8d29298e243c42985f30e6a57fc3f497fd0a4a059c1a083ff103a10244f386b7063a0c7cb0196fb137a623c47485011a4d1ade31393ed2ffa120c3ab44098d2e1c7ca61882503f2244414488d310ca0a2caf7822302720bfe06a83c124050a762f986270eb619ec21c832705ee57fc1a087e907fe3fe414e8b7316de2e1c5c0871f1b861a5c0fc891110a6531c4328301104a530c487921f051657bc35e872b087612b4691429d87fe19ec2f98627087257fc1938ff905ee0d04acb829d065257f41568ba2853b17cc313875b0cf610e419382f70e6a57fc3f497fd0a4a059c1a0959710a62144a618fd90d8610245d18b89176224c4156871f03f2244414488d32bde0bfca08829d078204e430b44098e6a1fa4acb95ff06825ff42928167064e17cc33d862708721d6c42994c30d86531c4878851106a00e40e482f705561adc20488e9177a632c5dd46b78d6e2e745cd82c5172e1af41808559243e1cac5c9440985ee21447ec87350fd2565caff83412ffa14940b383270be619ec31384390eb6214ca6186c30e3e0aac694887727da19241c485252c06110c20b8bdd17da19dc204464983f2244414488d32bde5044182829d0c911b0e5e28c1d12e22e845da87230d2607e44888289053a234ca468303060a19261e086168be717cc324875b183119263ad83ff18620c9c17b988f0c921fb442a87f30f56214c43b85f32bfe0d04bfe867b0d86514c75f46c38d86152c73746c3814619dca7c46498be61d6c75a45f387fe30c419382f72ffa1fa42f986490d86152cc478e5c8d871fa417b832707fe30c42f986492b2e623c7588dd70b8e1a3cafe885330723a0a324c7ed10aa1eac3248b9d0d0e3aec7358555124919263f694c7121e57fc1a097fd0b8e1a3c35e85550632152c5ce8e66863308dc33b83188be708dcacb8c15175e171c347988f0d0e57f46018bdb10a619dc16444a9a23a1aca10ed2e3256a4ccc99391d522da08742eb83c7027a00f430b432789520c9c313875b07fe565c01c961f27da57fc1ad87e918f60bdc5ce988f049238c47ef856f27464cc42f9939889530c9c313875b0cf610e4aff835b0fd231ec2e383ff1af634545ce988f0d0e092434982331c8a38fc7168e390cee0b2445393cc864f57fc1ad87e918f6171cacb83270eb612a43248e011c9236e45ce988f0d0e092439186fb1c8a38fc71686cd1c71192619384a92bfe0d6c3f48c7b0d1e1c6c3af867b08720bdcbfe85250682565c1ff8b9d311e1a1c1248e310d7a242c4848907103651e43248db1179635c46858e3d1c4e0744c6e46498c9238ac6d587f11c4919261f4850708c6342471a8daf17925e3c6b744a98eb60bdcbfe85252bfe0d6cacb86cb173a623c34382490e7e12a41f484b11c623d7c36144a99be60aa46d54327abfe0d6c3f48c7b05ee5ff429295970cf60ffc30583270d9612a434f949d280e12c45ce8687311e192435e890b120e2c84a3c86c50e7e141c1f48e2b2ac236aa39fcdb1055237da362cb751a0a205c68546498a9e38c426c87ef308112c670082a91b7112a619395ff06b6565c1ff84a919ce0aa467c44a9864e1b1430595ff06b61fa463d85c72b2e12a41548d4f1b6a1a4c4698233311e1a1c33888c3278e36c41f48daa895357fc1ad87e918f65ff429295970cf6366c5db8d59311e1a1c3498df71be60fa425443278c1657fc1ad87e918f60bdc1a0959707fe1bf425883270c921d4c180873f10f253146cd882d1bf5) (q (ReplayFast.packedGroup 6 0x1b3499f821925e51b3610d821f25d51b1610d82f31c66210c42287dd10025a6c09246c396d2028c61946bb8ab6063c47746b7860e07e4084468582fe060c84d455b9d1e1c12003c283000d155e2ab855a87270e4c0144649927e0d2c4b544af88c612bcbb8464382ae03bc30645cd848617343428668808b01144e946418dae1bac24a4099812602622f2c5e52ebe5b4a060c03f2b8a030400087a28c1f039cbd183ae83c7106c07683d702a25bccaed9681010200840f1964e8bff03b41eb87ca8be705147e2444987865f4c22445d781d201140ad860c8a1f060428741c78dda071c33445d5a6064da415f91fa8b1746d492e8189219515be96791fb02ea4a3a193c01f064d15960e282088ab749942d1929a8aaf162c2c7925e85ff0fa417f4543af86320210bc2172459149e0bd8175241d142e15582ad1b5112262a194550ca65c0221bd7590935103638f871b0e3a383218cc2ab063110260be817723890ffe5b1986118f10fb62f28b8c87c742bc88882bf21e90ca61949135215e0604868432986524a840cb91ba865305f40c2920e838f071c12a8327803a0ae218cc2a91bf10c0e024822901010bfe0b183452f3a17fa0e0c1c103dd0046155834300210a762bd83ec84c3182c124425f84be0a7212dd34705fe096c130910685ff234487a42fb8abe15845f242f7893e3b7c9e542c98bae30c2162c72b11510a7697b825d222d09061a48318846324bc2ac85551941085639598050e9d07c632a864d1401073e629836d187106ee0dd8e451c320d9c6c741bb837635cc1b68df883770dac1b48d5e82e30da4628416786d60d9c63841098e3e0bea05ec1632f05029e1ff87e92bfe565c1a082f7064e0a749f18109173a029c3ad80bd039e346c68c8d2102ce1af42ad8d1682cf1fa405393e307fe57fc1a082f7064e0a740849597173a02f40e782ab120e4f44476832919ae08c412040bd8eb60d046748dc11b3a36fc6e2976d27a61af42ad8dba814f0c9c053823702e22e74084829d05ee5ff4aff83412b2e1fa437e875b03761d4c39581f1017a2ec46ef8da51ba20ab4206988f1bb102f61a095970d1e02f435e81671b4615646cf41678d1e08dc33785c50682565cbb688530592059c1a0976d10a61a3c2e29839017a1af4acb85591b8d07c611b95971b52378c5da8dd3055a1034c478ddc83771d6c0538171053a2e742e283272bfe565c3f481bb03e20d046d18de32eda1a3c42998391b9106ee11b8763068236946f5976d1b9606ec42941f1abfe0dc43ad80a702e2042414e832705ee0d04acb8c5f0d1e02f435e81cb8b1e161c96640bd846e19bc2e295971216241c16493d1311e0bfa053c171173a0c9c17b95ff0682565c3f483ff19e633946788723014e0c04488875b19d6334467b83e7088a156c34f988d308202f455040a787fe05c4acb810919ca1fa46798723173a33c4aff8b71064e0bdcbfe852506821bf43a987270e5633dc676868f0ab21e1c48380a7311e33ba0b8d5ff06820bdc193829d0212073c3378b9d0baa1fa41ff873502e22dfc5c08b730e46623c5be875b16f22e1c0e5988882e357fc1a082f7064e0a7408481cf0df60aac5ce85c52ffa149433d87e907fe623c16281710492231431883010c3e1d6c0f8821506061a7cc7e949c842b0fa4c73816310aa1eac2859539081234aa0f8c2ab1a6634ec67f8d3f31ce538417e4171b11e57fc1a082f7064e0a7408481cf173a1754acb83ff0e6a1db40b8831d06e207c43ad856f043a4b449a99305273e086406f82a50b4220c4458879c82e30424c4786fd0eae1d4c30587270e2257fc1a082f7064e0a7408481cf0df62e742e297fd0a4a0ffc10a817118560aac3668c2c858b27744f389d5137e1ecc39186cd139d05c669981711a590856aff834105ee0c9c14e8109039e1bec1558b9d0b8a0ffc69c83e30d9a34c20e7c2ab304a57f4305885310a21d5c590883506022aba0ddc6710b8a0f9c43e97cf313a37aca038d5282cf150c6ea4109858a19ec9f187650aae5a8c358865702ce042427495fa82cf1d9437e83ff0fd257fc33d95972ffa0d6c17b8327053a4f8c16285570b660564ac096a30372033c0738437293a1d6c2ea8b8d0c6218cc30581cf0906121c39a820b042a569c0b385270942152c982936b23fa4e540dd939c842b623c0b741678906121c39a852502ce569c10a44378d62195ca4e875b0e8217545c686330c16073c24184870e6a14940b385772dce3eb425084b7041608562938215091210dc8e9448981ee03d49094215842a10dc244934927264d8499393912482086409f8041077a17ca244c489043606ec09f932b272e490c02083bb0be510de21b90a723ba09746754489a66e442c12e856483770f0c10d813f06222124b9881bb0912010c8a54215a5c64bc48e992fd260248840208215027e0f0c2f9c2f527fd149ec12852725fa4c0487692ff2e1e45a2293ce6d0be6149c85345f38aca0afc21b91f91a1e45022b2d36326ca49f48c08433080622ba2abc3ff0fd257fc33d95972ffa0bdc14e93e3039e0dea2a5c4a9193e32ec2ab8ca8895358ec2ad855919250b161ff87e92bfe19ecacb97fd05ee0a749f181cf0d665a8c1bd421d9bfe0b120e7c5d50906121c39a852502ce0c74ace837103e210e4359951f2bb616c425480cf01d2) (ReplayFast.packedGroup 6 0x28be1aa8ce6945b0d2c1a88ba494572ce463f4a27942a332a511ca232761289603e8e908c2f088430b4a238b2e166c2c992d693db27b47214a218f2e2da250cc0e92239285e64f94b7186d285663f823d18dd284e6cc8de51c9928467d881771ded061e4ff8487030d067e057819e91bf237c8b249f38f2e27ca507d0fb23b2062495b4a0da3f64a3c0be912294133afc720823d1c29281ec1d879313d928167228de31c323b0c4f78d8e93db27b476249f38f3227ca4ffc9ff239a438c0be92649407280c4aec95d05020a14847495d92ba4252501c7e902fa28065008281050a454a500d157050649a23f4c7e923aa0a0c8a049ff93fe46ec0bb90ae93ff06240ba90d092730afc12e8ce8821f043c1288939067d101e002840708023bc2165d3cb2e8a0b2a30cc0e90c3127f61398b9920dd27ee34f98410d59181634d86210c0927de06f80d9220d27d61f083dd0d6527ce7268df11b32388c76789ef860e24424f6c23d1c2d10be33e842e93d31e544d6442f885e1ac24f1c3e91285278633984e08c230a1430849dfa7a620724eec01f2a9100463388010815323f405498c487ef1a5433b82372bfa557ca6386bf22890c9e19383f68dcb0dfc1dd83aa8bcf21ac1d541278fea1fdc3ee8c172dbe049a2a9c0f92cd111c623893d88367142c0d9429d8aa6601c14e8c9e8a171b5c37244b18a1612c2049c09313c50c3601e85e685c71584171421b84360c324ebc2112b4120ce3b488328667042c19949d582a239422f2c22d0bc917762e785dc93a704ecb6d49c38046270a4e8c6f93155272633e89c8887b1a4421e401381ba004a004c0e30011273e37c9574938b1f744754999933205ba477c08f11dd2706c3b974092c7010c4b149b7a40a4a5c0be9128936718044f049998ed6553a4b9d08d032e44e24aec28321f123be4b980b28dcb1b9437488ee927f24fc9d9913508064eaa414c8292552086c95c456392ba158c72583671c41158e4ae8d9685f7266417d8be70ac62fd24cccbff181215745f949978ac2157c73d493f927e449c200912c927f101420393a8832704f408a4187927e061c0bd819121a1061e932818521c505e64cb817924ca064c950417982f2061c96e4997a58e4a340bd938c8a4f265c293926503024732293c527031a46ea4cbd2a1241e05d496e498f9f123eca49fd135254205dc96e4823a7ce53fc19f43f387e65c0235dc6bb104624fc85f8197235524fe0c28181213524d649a893f238d24d649a8189031a44aa454c9b306ca0944454498ba286425c0be9158833306040cc4989a7ce53fca3d4931a8de4f1223bc93108ed10ee21d93ac86571dbc3b9832b0bb1260672183451bc11fbe1b2837c865722d49f8832a81a71fbc069443b887646824adc95b02ee05d4851497f8f121bb24bec2b500510cce046833302d522bea6488ae92ef0fbc2b849738d1609ac33446af8d5e3e524b6d9291e09208e41186bb02f6064484c47ef81be1fba0ccc19703324322424c17d030205fc88d45d39092174a122c2452a2609d24a5c96d0a7225b42978cae9253063c4a592c48b031604494488dab3613f23aac0b504e2023a35dc6bb0ea90996312808084c70994131888d26a1115e904912b02fa4a621fdc4570a05001e09c800687e319541fd409d87e202724a8c2af2fd1063e0c78951223605dc945419b830e066c85f418f82f2064c0c7496d991e14c464348bd917a25b40c8818d214125c645880c692c700fc92646af92c61abc0bb90a0885b10b48bd48df91be450a4b6d105031247821c9c64f0cbe10920cfc9730726067a49cc253005124a671489391801223614393148c93192449445818b02223429c85311cb5259e4d9942c800f0bd4003491b8e4607e448d46bb904646e40bb90ac8d0b056c190455b8d76156c34297ff2355258e35791ae92b7431c0c491b092ab01fcae349539f3e3b74c9c8ed702ea3b6a4a8c19102f64322477c1b305aa23ba0c7c18f219d252e870818324c525065d68c11068e2f3249fd0dd032e4b6249dcfaf1f3a061c7b6426584ca098a49ad0a90322482245ed2bf117a46fa13cc64f0cc209e2498c01702d524beb9f80b4924b194ca9348f18c9a607a0c5c18b11e2249484d819b2395062e497818f0316064c856492faf6e06340c890a4924b0664b2590e091e34364b2591c287a71d9c086982a84df0f4c1da426984d209ba477c1552861237e0c4818d212d234604b80cc917b065c86a43a7874e4cda458c01f012a5912457c6a5289922a615b8028914b48bc9af82f926351bee37d85d930c622d20cfc19f005115961138564912300bc018802d21391f3636b87cc90fb1954c5148798ba23c2a42dc43b26d9212606f88488ba7174c42448298432087c95545d381c620a20e0c1c103de174c376484f87860e3a0b8c1711ad1034e069915f01a24352424d2bd2b1645ea069c0d901a64242422c6f72d6d210e1f084fc906310343c3461b87b60e04139861b076120b61278fbb052920a606a91628fe3012c1e78080835304f40d447ef81aa036c8464385a9d60ebc1c2849c8fdb00fc42d47e985020a1489e47cb898604c23cec0f913d11d96b1484388e7f13f4250871191d655e4b9d46518cb2194435847058ece1da42b940ab88665b3caf080aa85af1c3c16b86ec8dfb010401e915c8d9b)))) (q (q (ReplayFast.packedGroup 6 0x1f263e48a59069e2462581d49d16052c5622f86b296274c0c9a8825d22452c46359807f08bd18ee31d8204961f19547444b0d9cfa191c52c92f926892c26584933c81574d2c9a6927322ee02ac9a44b09a67649bc8b980ab267128165028b091b2928163cb87991b31028650280a104ba3a7c8a34a05a11629548584941996e25045024b0ba3ba4cdc15f92e896131e546cb4b05960a0afc8b49221000e4b8a582d1a72282001c8ea4b0396061ac2122c67f04892c0e359869b306d2bfe359867f085e5c7413a424595fe091431dc63b0419281e65b8a05940e2812562c469158905fe0bf8183032a46c20bfd0a302fe431a580c8a505e60bc49124aff83865fe257dc46909392be688a819723d92bde56981bb0ba92bd690781952269184610f861095e706440c6908883a7089c0e9484181da2102578d671058928f651e927e958f439ca7f94ce853f037c14f4449958e47aa164c4350891096e9c792fb270a096c1644acd85022b32577d32326820a0c8c54147828e04fc8f84ae3827e2b8a575c153317d00060178031000247448e98e9f22752ba63b597e68423509c959821125512b9e142942295c704e48d24a2f945e3d4a135c26b04e219a2570c6cf0daa133256fc0d7086a563255cd11b15724a2a51ed21522b249dc003926a93a747a44e981850302428a4e9d0c7032e46c23f0c2430fc209d2494c03f13a5066e9a8919126d2491c003932e831f24a40c7819b14792b7692e81812389030601e80c0887710ec218843523392b6e39e947695b32b648558177236d2b660c48175219928be517909f02ee46b2517c18902ea430a3f0d55521a60a42323c6470fc228ba12fc25f26852b5e21a843122f113be110947689db13bc27680808c4700fc01e914884cb188c1324ad5a51244640be91f095a732dc6f18da3047a36ca568d6911f392b3e0348067064122a61b288a9021d2b36142916a95974a1c8f7817d222d2b26aac833c958f4b0c0c49110958b59c424384cc95870f243da44e38792138a560d6af20de136255fc46b09312af69c584a7247d2aee87b9174957305f48f94583a3b643fc0be9270811f023c2c1426783a219c41334ab782fa48322c9c5930b36437c0cb91c88aa3483496d8189225d06be2318551035d2a6e1a48237014619dc6d3491992321e543cb8dec945f0d3451749199be21e646f7444b9232112a323c7e10c8e36da3f0c34f068a0d4c68946ffaf2e5582316ca9b0fc20d4c67b43998dfe18b41cc4ab5894612b491e4ab3a3d644440cb937c94df29bc8f14ab181725f8405d4aaf955e2ac40c8817b21892ac693b817722092abe92b92bf030a4352556d2c1155a06440bd90c6955b49640c290d69557635cc5c4aa782ba4f9a360c5c7302d1afe11983eb0ec21afc36086c72792622235fc3eb0ec2482c32288a70d7e459a552c67522cd11061d284408857115433e842a954742dc88a4aa183f24ca254ec70115d92a6e6f8834f1a952a663788def0df23b42364c3e904820d24125450d82c60fa4297978704971ae428642038496080a0d8c7f50361191e1a2834919e90806100862526f518fe34f83650cfe090c31b95552dea18fc13a4441a8c20a1c220450d8d8e1afc36486470a192a5e13a8364952b18ec0404413869a14e42094a93a7e2549241dc5312ee207e441d4a91a7124e1c252923a8f2323d445088fb0eba118c29897c48e2f1e44be4455d8a6212be23187170aba0e9490584af114e530c39b8904951f0d5ca9448898e4a2222542c67f048e4f9c1ac8a8504ed2a361b681d125c52a2e37c87fc950f189c01c8a5b0ead2a16c1a837895070e9421e4a818e0e604a323c7630c8d207e36d881e94fb1a7cb7d48b78dee22dc3d385d930921dd253dc3c7071d256e235849a8a4f256c29348ef8f2623ba209c413291122364fa888c94f35f3c42949df8d3e5b2a476c36b13be23b24c7c2012bbd24761a083788c5f0e6c317458b9f663d0c0c48ef88813162c20490db02ea429a293d1c121ae05f492c417982f2149c4c781b2838b071448e4a778fd206244ae49858dd62612539d19326d64d4c9249331000f03540034a71850a0a1c98b4a6fa20e065c9ae4a6b8e2645423a8c6d50dba1d42534d28323da05f488a48ef86d636323aad10923ca05f493d442388461d5405d4423884623ba533d60d2e01299619f8364835b00740d64a638e821aca530d0112e02236e3b486530cb60fbcbd441bf837e236a4c2c985067d297e017802d2149207e36986e90dce207a52dc22b03d117362e682432c81296652c8d4b0f32352252cc7970f2a351a52bc62b0c52020251dc5a1147529560448e9e94a7010c01e919e94a3125c1eb9518949f0f6c1814a4dae4e0084b8d4a4b8e921d0c3764a3b8b0e49924a6c2f31299260665c853119551f263e4898114752926123981a948f228cb6986b2948b1a6cb8e86b2948702342c14a41895232ea4c0c7c906a60d546784941928226044a0834d06a636ca51fcd8f0f26363251ed0d9030a496a51dcbad06a22dfa3e4cd3d18220d3c6f04377a0860dda060d5c501821e8c3e480032b11107e07695db29fe107a51ccbd117660d0c5c24a378e3a1c7c5de4a3597a636e41a68df0856711ac1594a3381da56920b8c1711879073e0e7887b90f636a2518c7030dbe4f5a101c2030529) (ReplayFast.packedGroup 6 0x77e28a84fb06b65ddcc8288bd1426052614280d391be2bcc4b940ab8cfe1a74bd480ed2d95023e2438a61031d000605580d312ee034c05582e70002410c3aa90172892007405a80ed00f22ac4136808f09261244a8896cb0d661a6cb6c408f81a602ac173800120861d5480b9449003a02d40768a668003034c0558755011e61dc0009017017500061bc80ab0eaa00042b680d330ee1a7436886db04d500061bc80d304e20d8c13680ab0722023c3aa81df0a2605243598b03293a5674acc8577094209140298000872301f403f83208633313c62887931899097e4fe84c5099d0916509825f048a084418c927302ea477218cca0102ea1fa212fc25f053217ac2d089f2853328043f48281050a05d48ae425f8a02097c9a785a12575097e50087e9050605d48b041dfa022236c28f41d3899e15da0dfc389000a11f414c408f81a61d5405581bf0ada1da434e987712aa5694ba0867d29e21a04c9b808e837f0de4069808d13ba1d5428a8519015606fc13683632b3261dc0e990e72b4a077c359892f2d9608bc34d877883bf61dcacc85ff092e567450981bb04c6077c9aa931326920e4497441df8fd2063458e41bfae824dbc1b28079161e1acca5c81de81a71d54055987701a6410c0a98aeb202e097a069c0ab01a661dcc2887550ada25540df86bb0ab6144418c86d10d9e105680b849b04d30f5c22f41bf8a2a06fa069c0ab01a65474a4f41df8bba5b62069c0d30eaa077c24494c083bf034c055875503be405c0a9987715d6097e588832083bf034c3aa87690d76254c2ad85132f160d8c0dd840881a702ac3aa90430a3214544ee80d306e2614407380ef2c264edc58784d33036296c3e481df048a097c5864245996e60ec4778cba83bf2be49c040d38eaa145405583790ed214640ef8a06807b034c44888bd0b26154446f85a1007a0a1495891cb255e4b5410c8141078a0a820efd04309f662d431b81ba815702ac34e87550ada0deca4995bd2a3a09143b481df0a260dd4a6486d11e120c643678e7f2d7a28943568545082e18d41b282690bdd077e0ef81512e0239fcb0643a7819a5f8406543198d3a1a04c7b836484ef1accae786b0848b1d54055856d06f65fc428a94932b7a06feadf86d082ff0eec1e2906681570dec3828755063202ac0bf837483330d4c1a68c5482ff05fc0758769124256643bf960d32422b1c28f84230c9a1a6c581819906c61514ac0419986ca09b40cc8a1303760e9c39d81cf196d06660dd9367269e2504582891882ff524c20a81498a3e051e20e963c81571d54c47831906f61c14055817f037e191c1228acb028e039c3bf8ad50e7605220a3c6470b062b2c071817f043e297c0cc8277007a051c56a83c915ce29a213bc6470332061455c85831596038c0bf821f14be524cade84bb09062b8c3118a6915ce29541e19284833344fc849817d22a906160cc90a5030a46ca122c31906f61d5473f90171449077ea4996e308d6405ca8c41bf815623c4b65837b015623c433f892506321c143aa8e7f00ce056423c851104f6606c478867f30ba09dc0df849a81570c641bd94932a3a1c143aa876906820d9433f88d7122e144c2888637140a09a434d85772afa128412286b30c6a5c740ef85e320fa126c25b80ab14062372122ce7f02b209144f64a058cfe09d45878e7f202e19fc13a8a25161d27b60dd8a3f1635245e2bb851f08e25834419ca251cfd0c663aa837b06321c1448b810b01d61dfcc1a9743292654744198a430baa5b2a4aec67d2fe9097e52c859704bd0c661ba8319140e1d523dcc6b10bab1acc34d863486331d541bd87050632145433f94932a3a5b2c58786b30d3609d4b8e85770c6a178c57d431986ea0dec5eb80ef292654744dc87550a321454bdd87050aee117cb55838906321a6c1d887b92a2d0c661b1951d0ed2235cbc594a10cfe0574134982b30ba042c3058245106617540dd8319161624622eac1bb0632246450285d5065725740cb87e8863306ec65b8af7141227b4569983b063219b41954b0987b6125a503d88f06c9236eb0680ed11b518de33f869f0c6e14ac74d447d897211f24f9d7f323bd1c1658b857706f6054408f8101004639fc3aa84892926547438286b32c1a5c0424884932a9618d433c949d0d62585c4788341140e27cc0e7cccb0f2a3332055cb090156158c0e78307314231c2558d01715612b3607f89169303260463e495592aa1a1255dc6c3191928fe51f8c4d198a31b463e8a03051128fe39d8abb140628fa55dd1df24ea05f48814a3f98760c1c61c49d5985230dc613823d186509de13d985704ed26060b18cac92ef0b9c1bc47558aea58142b8470593aa0dea135c2710e0a09ac4bb97a88a571734b0f417f82fe1d52266cc91191a31cc11e8c62891b26042958537195d085639584cb15c21334025821509191bf65668aba8ba71eb4a4c42118ba61bf48e292cb259a08440a08ac29427281451f8cb68377284c0dd4b1da56a0a0c8b04a138ac61e5c3cc8a1280774ff401d4b1ba3ce442c0be927c96031accaeb86b089df1cdc27748a59602229491c82f5264512d625a89650ead2b6636b84691b9a50e23f0d6290fc1221656c888492db25b47c94b19a48a463c9b3932d000e4d3a46eca051b1a363c3c988dc962f5fc41bd4affa94e115434d8b0f15fd)) (q (ReplayFast.packedGroup 6 0x5fc00240a59f3a0514820408f928e11c202bc425082a015c0ac8e7f3241015e20a80a500ae023caa1849c811f015c0528415090e046cb1787b3011e015caa1411b8db224ea047c415014a6484212848701da015c36d86570dc259d4047814680af1054052815509d205e424e811b025a029420a8179093a0b6c0a185cf0ba213a4c2a966500ae0014243835d07760b8415d8735062220a43668fbd03223b9a1aecfa71dde06448344311800a00cc3d8884b0622400cc91920282f3105405281792c2a3adc1ae8acc82f3029420a842509d2121c36d86570dc240440a3c14702f24f8410e4147814a10542748425090e40442b840a5814a051c259858b0cae4f841638415084a13a425444b3828e254c20a842509d214547424147882a1094c9083dd028d12762439646882b127436d86d30ea6045c20a83172085105636d86d30ea6045cb3f86610dd2193c259841505b6029c19f8a9689671b8440f811702a61b6c369874f3242107620e80ed2d02183224ec49d01de648224ec4250db61b4cc288752884b13ccc9084250db61b4c3a78753143608bc0a9845d2dde1c0c08f440b88161702238cfab02763d22212c00507121b9c3ac440b8816169cc90441f8432084c7dc4415ad222b4476e81831ed9102e37084f3103d062e387818b107a0b44ae840a199360284632436181da1074c77435b82de568c82a42e586f200f601e864f00020d6c17281510cae39fc35842e58cae1ba4327837105d20b94356426d8cae193ca49951d04d9050e0a18f9902723d220a1c13702863d521adc03d04d7195c32786ad06f664dc358403d807a58142594251ac5227ea01ec03d0aee5324a49951d04a209ac0a883339cfe0b5634e827684d700042b8951d0c06524ca64870f0d3a1b4413b86dd01de1052128c03d0aee180c00083570e1e3eb40b797bb0a2e094416a815101fe09ac143975084a305bc235950d157d06fe5138cce807b000426b803c83771a74205403d89661d9c1ad803d08e212cc1ad803d017601dc03c95db0d3a532413b40a198ea08f464f403d80020d8401e8767039d00f60008357007a3eb40df836106b61c3c25994c90da2581434e86dd06f60b64262888d014206ecb8580270eaa144c3348287093506ee34e825109360334064c021050d02863578409299e547c050403d89f61aec000835713ba06fc1b0835b06f60b64167803d2eee24d4064970b2881032603985a314b2165c957403d917a000435d816f09f65eec387854f299e034c0dd82852c0a0324623888d007a0a1e33c867d2b72593c359425580021c3c24e41bf8002135c1ad82550cba199432a97ed09be0d6c332865d0caa0954bf681bf08e2195432e8665050e5fb20dfc35b04aa53fc32e86650caa5fb420f866700020d5c3878fad066605bc21281bf157d095600084d704a90a660bb90fa84ab00041ab835b06c212cc12a8fad0d5e102433286550e1e2c3cc8394c906f60f7c16c84c52db2572c20b854d2eba51c41e980a18a0228bc14c821305f2028461143d38caa070c31d42558cce1974332865500021c3c35d976513ba0f4c0b782550e5a51c4c1f89fa89af0b6c1bd44b78cce5c02259c00106c2073a24cc46d0931124e8978ab725390d6e1af800081931d9c135816f021a1e24064426b8ece05bcc15851712fd062e259883c81931da4a0f400184d60004536826b06b6032433086e900020cfcba1818a86b70d64000426b84d6124c1ad80008927124c135c26b0192000425b898889770d3c62e44b781d661f2249c001039e0d64064876b084611c634e867d083e1ac2211d58131b602ea178c6df0a150a1e2ba84710aed09ae00080c904d65d0c1438505056e556a143c001019209acba183591ca20564bf894952a1509ae06480012e42062e4e0837a81930324374818b0002198419f425384a60bcc17890b5242205dc90c425389260bd487c92b502ee49a2128c8d10cd10326135869d03160004a2d86d10d9e1b7c36e872f0e5a55c4aad8251067e195412980c929265474abf827708461ab473f863500ce12ea064c00104d6062c36886df067e195434e80c906f62bac35640c980021dac135818b2ae61b4436f833f0caa094c066872d04a20834aad95710e5e1b74367945b0d3a28bc20484d7098a1a24293888505e21cec25b8cb7050e1684064450198da31a43cc8c6e89af0dec3568391159e5b6425dd8bb115112de6b28d5d09ae357a138cb0f067909ae135827104d6062c2ad818f096e062c1c8987715d65de458a44b784d60df2249d21b217205dc909447d88fa1c6438f8ccc88fb31b43898c7088f31e54637442382a2047c73f82b706ef2c3c19f41d3849a54120c5c18b00021dac0e986db0a2a1b442ba41d383a65fc4052426db1921ab20e9d647103d062e136818b03a609c219ac35306aa3092138d51d293e0dd20c5c1d306ee062a0e9c1d304db14543aa41d383a6524cbf8826b0da21cbc36786dd2b7a1262135c00106b6073a0efc1df0a6a14dc64741cfae0a073c3cb8799199d0916359822f0d3a53241c8827683a7074c821837a83bf322429c8cb883a71d5428a8001066a074ca0d895d0d3a077a0e9c51503a61b442b6888d2b7d074e28a800108d6077c1bd86b3048a2afc24b95bf0e160f6c13996d90d3618242f081d2848b0dec359822f0d09) (q (ReplayFast.packedGroup 6 0x84619a84bb1869080e1018211050e153c292853d13be0de4222834104be10946578c8f18ba31fc51582fe850f062c13cc29b083d097e6488ccf196228d462f85431515084610893e7040708440c5820304f2153c29e849104be02e40108287073a0de41a08425144d0e7666784710739097e2ad834104be0e766488ccf1962333437885430ff9097e5138793191a09ac2034203896608442a7818b0a4a14f42488481091e08042bc825f073a239424d847d0406102405d807900ee09dc34683190f0e241c3d384a9195e323c64e8c350cee1afa254c793191a62e462d449b9922333c61b8c9f1532314466483e70ce61b04c6f441f8a7a120424784a884f3124413c94c08423062c10885150a06291c7d64211af36145428197891f5a062c248815d0a9e15ec143849b098615e4250839d2882107c10683190d6617941018891115629dc1084203840663aa20fc41f199d130e1ab84610bca1aca24dd78904f22a1c24d439d875a2e64398839d04e6009ca6e44b38316123c240853d0ed612a61c585788937140c5c786b287275b2c52288a284bf00143b5869f07261cc412f837a84030d5c100855a850f0a1ca4e438b800a1cac4628249098a186c2674279862e1d5c381831714621b7c1af82458bca0ba20c5c27916d609e40c585c10ad2153c6c8852516be2d845ad92f507d2229c3d588ff29862d746c88b5f0eba1a045ac8b532a6e2d5ca9e824516aa0e2cc4e8b6717322d9201bc6f12d6e12bc01b427984f2323c13c818b0b8215a46c885250eb6329c6578c9d2ee20fa445394c30b8215a46578761193a36446538681048a31bc61a8c4f0716627431e44078ce632b44f18c7c84f309e4259840703150916a00824506f5101e2e085691b2253246468c85190e320c2ae8c8a86b7001434e876731de01e403b82d484f312cc0c585c10ad2153c6c885250d020d6c1bd81bb299211c413c840709525004122c6cf0dba091424d8378880f1a6426f840689370b6c24d447186aa11c2203c67309861bc43ba88fd080e23d226fc23b046630a2261c43719590d6e2e085690d3a1e2c1ad86cf0dba126c3598aeb06f512ce3ad818a895331146218845189109e62b4854f2e9a32644238c94831714f42e0818b04f212765b5841d868e2db21cac79317bd0d1e3c98b6884f31c0414d857908d21cacb5788c506220922120ca2d16ea0d1c5b8418b872a107429285c10ace2474234854f04f2090433f96cb293a196434d86b3031610946578ccb189e29ac63f44258f2632346568c4d18fa19cc286418b88d2228c1ac837d03161272120c4a9193a30d46478caf0d2a12cc627949d0d6619e43058cc10b8a090463f9325084a31740ae9561172a5e0a259c6770d2a32bc35f836d18dd12a63c98c33191a32b464d86750d2a12a4a4e8679197e171437b82410ffa31f40ae842489531a546568c4d31d61afa13cc8e5193e333c6668cb119221bc41f586730eea1ff447e88f502ba150c45082790d8e10946289167186e5ec445183590d6612741be4425aa5e0934212449dabba2bacaf8418b800a0b740c54471869a30a2101c793040511161af8378886f32fc646884719491096359898506f60cfc57587ba883f32c4648862d15321ff220ec29b072a1caca1d98810e0211a418896ae82ff05fc6674339a892040419c441590621af434b8c4a8817228c1ac824715920df2203c3e70ce61d7443f97cd0b8a32f21cac5c10a7a15e21c9c24d0d660a4ca748f5886e7058c38b435d869a1ff21add59106ae0d6cc424311800a054ca6d8a4a83ef07dc2fb42c7996232445558c5e84f332c440b8c9084eb2f3c1b48bc284db317c666830718e109ae63e836918d9080e637836d189d0806bd8895083df1b5c4af417f993a329c6278c6f0dc6331a08bc2a9022d05e609b86c482cb24cc49641478d46080a0a1c359149104b63518200823722c4a26411786da1ada082c37303dd02961df87ec81230d4c4e8400f804e0e52005c701086d0016c8a800500160414007408f8bce1e8a02bc3c314ba1004227400b80160242002c0050cae193c358990900f639fc007403798f62e041a58c1a8017003c005800504d9003e002826a80170014c9085b504d50016047800b000a16dc01b4005814a00141c48393001e023c032801700ae197c279892f12b225244a28445080e41d2061c34b0a750296005808f0b6600da047c00f02ca012c023800b00ae1b844a785bb006e16a440f4037801e015c36d865712b2029c3c5803712d5003e047800f06e9023e005992101de023c1ee861e811f002c0ab992101de183454440378f2a0b1a007c00f3242002c0ac80ef13b1003e36d86d30ea60dc4005c37b00161d34c8a400bb23e045c0a9800b062e40a2005c037022e054cc908a1b001e650c020967f0da6651420f8057025a050c052800b0c9e1dec13c86610dd20cf400280330c920c5c4ec967101d2030c047811b295e25b4a114143825a59fc330864f04ea029c16d86610dd22992052c005006641047bc80a51dd63f0c8038fe7078a0974020892a806f00dc02b8b628017002c7c980db1db904be261812e806f1b6c369875308160c7c22180570db6173c369874f1436182c117845d08aa26f4061803712c205944a78949128a1c842bf83a507ce10f2096ca8902a61b8420e881e8237) (ReplayFast.packedGroup 6 0x14be143851f8f02073a143c6870cf651546178c8916c632ac29782870d2a325a28cc755277d0d3e1a7835518b2565c65c417b82f62c1a240c7010901144e13d88f1124a1732288c3df060514362348a508a17065cab797348a0306e429f816d02de042ca8544f5845e2592218c43123124ddc2199372886313d48c18431230913d621a885a8403080491944d98efa453a1cbc69f080d0c460db81b50101044e275872b0622198c36a81130eae1acc22d845d0c3d0e2e176987a86230e5c39584eb09be0a6c380988108d20c44139838b09b10c4623487010e5613ac188883c89bf1d6cc37845509ea1cac3a084df0b82170c29f857889bf24cc26f80eb30de1d6c27a86dd0e561d0436f8455002e006405996cb0cb61404c4a955b02d514062bc948489eb1404279846909e914062a3845509e616e43ad857907de148422a875b09e616e42bc851709eb137cc37829b0e026204188960689bf1d6c22a854709e616e44ae84df0f6615e226fc4f312660fd201bc0370b85049607c82f9024909063238240873b0e7468044cf868e16f2262c75d15490cee2d485a503ed026619d944701326392261c521007a148a240c51509021c9c395857289771da41fb4487b20a527454f844488df0d34a01823731820cbc3d598ae88c3541425d80cc88431cac38084690471101e4de86b0838f071c193d4c916cd071e0e385f12b2e19eca2d80a70d0e546c5ce842106822f345e08cb7175a27bc5aa41c78b8e17c4acb867b28b6029c2bd988f0d0e546c210834116aa071c2308327080e2ef44f78ba8880f171c2038ba3177e2ee437a864a880f24446e1830710aa2eac2038ba688c32f3c5db8ba517962f1c5e482a90dea11ba0e3d88f28b61cbc23481c6884319ecc46949d23ee0942203c7ab27990c9e0538b68838f1a743b387070d0e5594acb867b047221e419381c685ff182c54142c7850a087c413426d89361aca12fc42111c509061208a388403129c252937281230d1c2738090820b16941a34091868e169417f94a30a7a16c4261852509ea151c243847b0d66041404898852b3a0df41a0825e8123528c6388b6d192232a465882010ce6118cace82c718be09b4154888901223e5a082d78906f656741ab8461080e1ccc5cc987f02091216a978437ab3a0dea17fc53d068e16c42d284c30eda14942a384850906121c27886b3086e131417f878d29ea1a040dd86df05c65b6448687ee85ff05c46668b6d19223204378834d0ce65f0c17f44c593be4efc6668c7116da32a46408cb113aa11f437882ad0f22200a21bc6b306f20dec1a0959d05b217bc3c98cad132e10da12fc79304bd0b8e4fa82d482e305c40b38c80858b5d4c17182c4898713cc1a342e3aea60b8c2af8c9287ef277c20f8a9f21cd0d0e1a183f68977025c13c40ab8d3a02acc0a43478a9207da19aca91156a2af20fbc0370b4e1e3c0fb83350a7a32ba19ac53d066a07dc12542c585c63252125c899196107de0fb8b6b03ee00dc5b68165068d07de2a382c503ee092c01b8165144d12ce0b18c7e89534a7c39d9280800b00142e9449d800a2102055c0050155071e00281c68937001452542d7800a0b5a0d9c00503651206002899888e3001441640b7800a02da233c0050c311126002980a888b0014a4c443f800a270a21ec00530051096002941a883f0014bc54409800a5dea203c00511c10fa6002943c821b001408642df800a0b7a1edc0052c490e8e0029566873b0014af14361800a579219ec0050bf109e600286688473001437641f7800a1dac12580370b4e110c16281651996327438985610d2a0e74233846308ca09e46538c5d18de0c1c0fb87310d36525c562836113fe520c22441f7993a323c22e84ff0b4e331c0fb8359048e050c33f989706fa3c4c56c833c83ef0fa44d189a7088614946e78c350cee028c20790e32262381c43a81450e6e08e411a9463087a1e844fb81f707461eba1cec561191e609c5428c34858b333c125c54704950536002876b0e022314162814d30150bfe3ba93b911ea2a4c6b4424b8a4a0bfc19a824b0f2613fc63e8c9b191a0d3405e856107d61a5421288a7050e220421f8c3286b71e4c63e424b866a0bfc27f8037088614942a18c811922333464f834d0ce60fa43788775049623f4a44887718a2103c0518c3706f20d7c31f433582ca00da17fc037088614940b282ff066a0d6c1bbc79319190d6e33983e90f2612a447e8877081e027c0a186c2866b09e401b42ff88861494648867307d209e462f98b911fa21dc207809f0146050c61b4279aa8a09de18983151379080e04f8142806f151c01b418b860e1ad204dc37f075500de10182770316080c04d82ff04f22daca75848f090214f42928681066a2d7c5b48b6116b600dc5ae42ff84f2062c24784810a7a080c04d852529d60bfc5af8b5d16c22da42578b6684f31d6c101c09b093a062c13c85c08137080c04d82778ad6170204dc09b0b8101d603a80c68137026c10182770315026e0c582030a7a1a7436886df06ee0de404d86b284ef1d6c7d694eb091e120424883350d3a1a041ad855b06ca1b4436f86b307b6243413b43358e5a1a84a0986091d665004a7142ff8d3a1cb4a0986050c125004a99409b800a140c04d95b915d1080e10185c0850f058c364425f991a316c65688b31949))))) (q (q (q (ReplayFast.packedGroup 6 0xaec0fdc1d71f8101d603a811e82d3087c0fd409d87e2027200bc169002d149e394861d1e29147e27384ce8a33065cb9d451389e600da27cc5b5068d13b6121981c88db115426f85d5294d0036006969481330d6404c4463b18e54da20ec55500dd101e126898e850f0a1c80e43a58d3a529a1cdd671292d0c9e2b794b515b9005600a869b08da01dc20340158d36116c00a42ff82ca1aca159cb0f097e641a0f6d52f03da56642894081856602045b542b382162db45ce806f014e2882040c10b16da0064040810b16da1e4c5b4836701224fda040c10b16da00642a7876d02162db408283270e02044c26f836709e62d7c5ad803715da28dc221845d08b62d9c5ae857901020f9c15982ff11710c9e20e810b96ba1e3c0e38b6b0eb62da43cc806f1b2215a434e8b5f16c2042cb008b5b0a5a12bc193410b838e2dac3ad8b690f3201bc6c88b5f0f1e15a45b0846316ba153c30586d10d9e1b743968b670d220e942578905112614943b987710a5a230c26a849516b622dc1cd8b64802f005c0854105802e0412267c017099d00de00b80368623005c1884397802e0e5a19dc0170675024600b809084ef005c13b4407802e101a1a3c017068d07de00b81f6897f005c3214499802e1262132c01704c911be00b84ec88db005c54a4451802e18ba21ec01714ad067e00b819e821f005c08743f3802e0fca1b9c01712cd059600b816486cf005c499423f802e08fa184c01708a10ac600b9722851b005c3064253802e1f5211ec017139907c600b82b082db005c4de416b802e5b12059c0172e49020600b89a480d7005c47b4069802e13e2033c01712f1019600b846c8097005ca1a4029802e00a2024c0170101011e00b861e807722849f883728037058c23740198f2a01ba00bc01700ce0194034806b135a006400d804b130601bc3c989a11226044c4cd8991131a1b8c146897a8033006c00b806700ca01a403589e8802f1d6c00b878f1246019c03281b905c9005e3c7854f0d3a204400d89230096006400b85690ad605b401d899b132226344c38993074a14c40b1929708de169cb65897480771e3c2b4856b1022006c0f889231306266c4c8898d12f620ec4c9401b8036519c4d4401b8036029c4d4401b80360a345148aa914fe08f45728367097e2d4200dc01b2b2e0a344918047136a0c244e389bf13d626ec4088345060e24444f3401bab2e005c00d80692aca62d41b1870931165a1c01d40479306565c032801704ae02cc0348067064200640b5811f0cf6011ca2981b8808f248c024804704a6149a184c9f913e226fc0538308847b29fc554823d16910c264e3823d13d507c618481f1087912fe1468a29009601244089605167e2bf453f83a515410fde1fb93588977126cc5f4441ab7e545c24b84c90e1609ca21dc723123d042e085897d02d5105621d93ae87ff330c65f879319810fde8bf843326b506be3928529035d04162d48104873b132c570846925ca539a1a7ca9b18650d26000878e86670e7425f9522850f00f4760406f80e632ec5b1806f066631e41438c47280e00f49df43338d3a3ffca518357000101be0398cbb18d22d8c0378c2f069e1a744ca82af188e0a1c63c8fff294623e4ab896052a5a000417283d329265d0c45289c91546028c64442afa80e1b441ba93bf00020b943968313062a524c199428798d22d8c0378c2f069e370ca638901050e182c0398cbb16c601bc617834f0d3a63d435694f1197219e40ef895719650a1e0398cbb18d22d8c0378c2f069e370c42994c311a6532465a406f80e632ec34e977f0da201cc65d86cf2aca32e43968cb50d3a19fc356860b18d22d8c63c834d050e12ec0378c46850f01cc65d8c790e5a32d434e867f0d5a182c634851907fe610c623407380e60a1c157867f0f023c941a4857509d255045788ac0869319fc7928cb505360abc6558b63014e12343c08ca3043a325c231871b2ee21914453888129860fdc2208c46855f19fc1578ca3192e3c946348cb509761b8c62342af855e0c5cc4342af98b20abc3b488a3084223a4aac88c4855f029c65c8b6306a619fc63c8f25196a12ec38d8c47102a23b4a63854f120262e49e18c88850f01cc9ef851e80e71e0414381cf00e6519c63c4287814e0abc1438a7d19650a1e5b182870a6a0abc34f8c2f197219d41aa807318f2255c47e8b2110ee206ca978c592ac2074430594f10d6632242218a1e855f32e45b182870a6a311c34b8c2f050e01cc63c8781029a328c38e834911ea4f04634836d055e1e1a1a4cb6306aa255ca9b8cb318b2189c17783172e96122c3ab42af829a2902143c54f185e2d8c1a78287196600e453e81c918d2311c38f823306da1a5c3c3890b10364f3cafb8c88850f2d8c617834f014e01cc63c876b0f0214ec47e8b21050e316415784210aed0a1eab0860b049215da039cc2f16c60d24143852f082a01cc659853b11ea4fc4c268c688a7732e43c08b6312ae14940ef848d0e02405c14d85770e5613a43e188c5021a5504a244073882a153c2978b63185e0d2411b83230f0200e40e48c6900e65db442994c71036243c9e786bd19124eec65a44158a5e30bc1438cb916c60d2411b83230f0231a4039976d10a6531ca618901121e14d44ab8cb328fa29f44748cb5188e328c20a868f123514d60ef93c30919) (ReplayFast.packedGroup 6 0x1f7401a8f57007e01342a984a1094e40e481981251fca40c4802904b01be0884030401390ce204c0098041806a3d5c2e383c507860f1c1dd903f2076412c81c815901de144425f96f11fca40844eb8fc0802721a43ed885f006600d47ab803f0b9617240098f3701ea5cec3cf80411eee010c77480852e923c42021c01310d21f6c01a8f571e6e5cec2e4803310be00fc2e580f50f3e218444b804d2b323c4402181572042401410f80d500c1010e0208f77306a0fe4acc8f11071217242e28e510af6010c81f85ad0b6e412481d80d70591010e728857b006a3d5c02684d509ba129482485a9092d010679b817d011214ba009c85f006600d47ab803f0b96172400980f301fe1e7c1ed8f76802700cc0a88867100e21a408f8041207e01447bb80711dd200cc01a8f57007e01342e495e7008640ec2788311041e004a038c2bb0b9617140759743306a095c0ec8fc103c207744e5819e80a3217c01a8f57007e172c2e480f90a6901060198041208a0544430888710d2047c0289049008615ec2d7903b080202fc802405190c2225c01a8f57009a12942c384dc808321a401a8f572c32010425290490b52010e01a8f57007e013470780cf200a018410f821920420b747e0404190c2225c02684dd0af639a42ce903a806b013476985cb0b92171401a90350082014482480431e6e03f4c0684a100e240e4ad484c7098240fc1e2838f10ce2184403889709ba161481d83d12c3226e415d82d7041e07ea038c0431e6e60342508035206a171c2e286e510da21842fa404380820144824814b006a40d402685c72afe1284021886d112e1b9481c84bd207e0f1426e857b0b0a39fc81d404380821f647bb80f7006a40d401985cb0b9217144308223207e12f481c804307761e841c68089010e0fe4788808b1dd10146020814b006a40d42e3812f2afe1a2481c84a1207e0efc04d96c3028101067cd953b1e6e010481f96b31eee05d40404041808254ec79b8035206a01341e2814110c221a444b87db09ba574c250906b1eed0106a9d8f37006a40d42e3804120760624028903f078a16240a0904910be21a443587db2ba6064c7bb80f320d61f2c250809b207101463448130806b0afc81d808f006a3e6c020c59f0b1a40fc3449048806b023c2bd80411eee54ec79b90051da6052cabf9515004a008c00e810700a2412c03881a520420dcc40296e50fae3f0401a8e511dd10146abf84a10296023ca9d8f37005e401415f903b01c617242e385c504420f2c0288613207e23242c2886b20920eac0979038811f54ec15f903b200a171c2e2808f029655fca8a8107015a222c40281a5209608841e58612834b007401180251e6e3b4c038902106e6087c16996e51f8102b60479515020e007401180252afe052c0208f772a763cdc76987d7015a412c038902106e65b947e096bf006a06047749715208901c623a849b097601c416f87312e3902b644d808f2afe1284a9d8f37005e401415f903b01c601341108051207e1cdc271408f80823ddca9d8f37200a01347cd8175011e1fec056408f857e40ec2e48863011e548c34484a1097a4124b839038811f218ca9d8f3700823ddc7cd8175005e0afc81d9005009a17242e3903f0792069481c808f0756408425095ec834b0afc81d903f07920104a9d8383207e3cdc7bb8a0b208a05161a3806e808354ec79b802f200a0afc81d80e3009a1f64a4196b320d63e6c810903f0942167c10f83c907e2227444d8807119e0694a5682d3028a40e40208fc120963f940de96c687071284a7542bf857e40fc1c18f9b0b6e0f5ca8e89b88263163c824408f843e037c02183bf011e52b425087d7026203cc0c942bf857e10fa047c5c90b8e0efc047443f9f360e0ea9d8f37031202020d4c1890351070e1c095d708325b1c30081c3070609e215fc3d7200a01342e585c9029626e43ec80ef041e3ddcabf95152a76007407981071e6e00bc15f9021047e25bc8258fe5079a01040638f1101aa022478142bf9e6e00742e385c5087e412c11685111f823f9415f89db04fa0a0c0628f10887f3cdc00e84a11eee3b4c2e485c7079a051446488cb10d61f4c1d5977320724114247843e87e3013426e4189831205d40c68ee91eee5dac822433389163cda169c5cb0b8a0afc0eb42238b92171447341458b8e171439e8223079a18520a0c5c90b8a0e3a09ec5b30efd014625e90390086013402883c110e1017606f900480b7087c80240518b92171c25084bd20720f041d5404d809a3e6c09b8f57027a3cdc07e8145207e01742e485c70b8a6034ad484a1091640e4b8f9034809b017402d85c90b8a01343ec8f57026a04e479b902107e22024434853e809b0134810813f02723cdca9d8f56809b3ddc028804d0b9617241698f37028203dc81f83330a8e232429ac79f07b70224043852e866704d47ab8141207e3b4c387833285a7017476985c90b8e151443685351eae6034b3884a10e1e0b4c1d583db207114d6028804d00ba016c2e585c90b8a04ec07c903f0aa214d43ff88090f3e21a404480871e223ba4b7a83f9071a14ea2a8c5451196151e02e805b0b8e1714ace86132095151602e805b0b92171440088610a6a59c47ab853f82760e3c81f853b891640d229ac5cb0b8a0aec16e81fa8a5f3c44acc8ee887e3172c2e297f1119a)) (q (ReplayFast.packedGroup 6 0x10c7cd80411e22004c81a8a19082e41142cd806e808701047888013206a000c1eb8ed30b6e119a020c5c90b9600d47ab80271e6e03d4006803f005e3ba404287a10fbe1f1c3cf80312072013402088eb2d3e238c1d0827d061a083c0fa8fe5040a007c0284041806a3d5c0138f3701ea003401f802f1dd20214068808a806300bc77480351eae009c79b80f5001a004c81a803f0b9617241c096f9094200c47888085281500c60208013206a0e040178ee900065b8482496f90942120c82280e92b6a0fe40184041805e3ba406d90048063009c79b8197006a3d5c02688eb024e1f7c49e8c171f365c6402e402f802640d400183d7083658f40178013206a000c076841b006a3d5c2d59049095a56d481c402f804e3cdc00180351eae00bc2db8f9b03121c42017c003002617fc81a4027802640d4245903f00b6000c0099035006a3d5c0268ed30b96171c2e28491208a00bc77480311f36165406c8191004e17cc0d5903900be0f343fa87f70ff2049c1c0904b0386202c4008fc907f25b4c7f284db1f82275c39a81d720420aec5754031802640d42489045005e3ba40188f7700b6000c1eb80351eae01342e585c70b8a03bc0a897f109ca012415d9049041e15f40208fc103ae1ffc404880b113e13741e6904b097e293c81089d71fc90106107805b001a00d47ab803f009a08b4115904b2042401406d8ada8063016c00680351eae00fc2e585c901f2021c3d087df00d900be00990350922411402d800d00060f5c01a8f57007e172c2e485c5083628cc7bb80f9005e3e6c0a881e302d65bccac08fc1041e020c12b86ee805f16540bd80590545009e1df9627004d00360018013206a00d47ab802f006200b40298055009e3cdc7e08ee903c63e6c245903f092241142ca80431251000e0208f37000600348224003800640fc00984832069003601a8f5701ea00347cd903b01c21664a214041800640fc009853a801b000c81f8013206a0ccc0099035000640fc241904500823ddc01a8f57007e01342e5818101f200bc2e4800d01123c44041970c8083000c81f815900c23ba402084e71ca10186001903f002640d42419045006a3d5c2458f3701ea05641ec903b007e01342e585c701ba065c28581151e221f4407394a11016012413e820f03fa5a5c7f283cb149e412a020c003207e004c81a848b1e6e00bc1ec903b006a3d5c01f804d056256641078f1101ae53ac81c83bd10e20192001c0411f3640ec009903500e23cdc24880411f3640ec0388f3702a20f240099035006a3d5c02685c5208a1644047800300c2137425084a7024640e47ef8b9918d501862c883c9002640d401a8f57112a226c435886f004e40e41e7806102d61fc477480cf080a113a030c89f006a3d5c01f804d041e01840719004811f40ec8228591079200d47ab805b1a5d01c60099035006a3d5c02180708117172c2e4940880e300d47ab80f5005e0f240099035007e172c2e488eb0fbe1f9c3d0889f01060fc42c890452e2a3ba404280871e220176ba48f7680b7004c81a803500863d5a020d03b0b3e03841e48013206a00d47ab80410087128425394eb207101060268e9c804f17242e384a70755004e2e485c50026009c473903e804f004c2e485c5071e010c81d83dd00b63e6c0ac80ef0092083c0138f37078e0eec020904b2072203425f96f1100240841698fc080b7010c81d80351eae009c79b80f5002617242e2805b0af616c4822944300b20e3a02dc0271e6e010c81d818907ba00cc01a8f57007e01342e2805b2042056c39f90050e6a1d3406f904b078e185a02dc0271e6e010c81d8189002600d47ab85c90b8a0e3c2fa969d0e220f1c81c82f50942412c8188fe48087004c2e485c5109d009e00985c90b8a009c53d904a804f004c2e485c5071e0f840aa85cb0b8a017c02c83c3077640ec81c9005004e3e6c02080ef101a0124b7888011f82075c0ea82bb04ae09740ed8ee8804f05541f080271e22175c074902100b61fac40581b12091009e0aa900507c200d47ab802704a60c0c81080071fc9009e2e585c701da3ba40138fe50506097c0fe4027ab5a009cb63401390ce217c43088130f8a1fdc0098f9b00860ee402f8059078a0f0c1e383bb207e40ec8259039200a06a479b805b01d203b47888ee911c609f414189b31fc9016e01a8f570b96171c0aa8253060640840ff8fe48087004c7cd805d00b63cdc0198869008640fc01a8f57007e01340309005043e084c110821920423f948258fc10e9a25a416e987680cb17242e3807080b700cc4348043207e217c01a8f57007e01342e585c901ea1e7c041806500b501c621983a880cb004c7cd88690fb600d47ab804d01c240ec0c495b080b70184028d0051da6087c1098221043240847f2904b1f8256740de971108220b4403282388087004c7cd88690fb600d47ab84d500863cdc07a81930312063481d90450b3e0512021c0351eae00cc43480131f3600fc026804302a6408402e805b00c1010e019885f10d2004c7cd80431eee218444b838900a23ba4038808d09aa1904ba880652c365b52038c08d01fe3e6c01a8f57009a5a1c81d859f09ba1294282904880a300cc42f886900263e6c0218f7710ba1efc0289045002613541a38f9b0b4201ba028c0d909aa0e2429281912dd25d4404194148087) (q (ReplayFast.packedGroup 6 0x8b435940ed892e13c43e681590b6e06dc024890d0d65038624b8707173a2bec053860281bf0d9c06e845d08b6011a06ec3470b85036e123955b29ee4f9c814949481b31e4c62d40d78f2e2e7403740d187de114427b940e819b0f44b0840c5836a06dc21e86b281873334c488cac817f22b441a95610e72127a020ca23008102b62d78000812b01e403b80ef0f71006618b8375062e006435980738eae0dec0b28b4280330d5c1a0875b003218740568c7080330d5c18b837b06ce029c039801918fd01ce1a083572c120c5c1bd8367014e0dac00c8073017e187420686970c16030c46980951d4a370c2ac885681871a5c461946327a224246e18e37106102fe0538478815b182c05688c311a63322056d3d11b863202055c4fb029222f2052d33126a60a0c8c9409b8eb615da04bc57727850256305861d31e1023e6298c55184a317415680c28117317c3ca8c5c810f1b5c0e2408582420802041c767015501f626f8afe803714c400d40758b6213e2038c27b04b501b633688b680d311bc25a4065998e1e54664406184ca1d5a02ecd551aa2316c3ca875b1aad016e63e80a718fd016662a836918bd01463239581009f061455c403f8ac605c43c98a26806b04b413280690ead00c6acc8008803f139c1ce4009803e00c401a8009007e0254a3a957c807f5c3401a400981ce0544707953b242a433c016927701b6013c004929d005e1aca004c02d2a76485407381511c1e49dc06d804f253215ec01f813b00120c0c52783d525264a5c201837f034d002694c927725460144004404f8af600fc2d785b70a224a8494e92a3027612942774035803e00c40c7803505b649fc17092670576498ca9d9215219e49dc12e8179251d00d600f90cf24c60364018802d006a008400e8097012a512408f927f00fa055494e8059009e54ec90a8137007e0e9c02d92990b3e2b0c05284a1075e4a5a02dc03f1f0e119c2bd80a5252e5c6c1d884a10c0e17ec3da8279078a1064949404f8062007c01a801d289249fc02c811f02aa4a7403e8097219e498c7c3953b242a04dc55783a704fa0a3c295926704ba0a7c2bd859f009d00d6018803500e9016610f9276806b007c9319727253200d494e859f0083170c0374035803e00d4b939299004a433c931818f1f0e00c40d984b909164a4c1e184032df24a5cb978861110e168c05f9276806b00c4079801f219e498c06c953b242a04dc01f802d254200d40aa848b2526163c03784e70b7e29340229297041e0eec25697c0806b4a84931929d0b1216f4037401f8062007c8918177259e05440208035023d010600f8031224605dc967818327020b84026805906be2c4c61481631859007e018801f008259c402d8061155a51240a980231422017417c8065044e5884190872907d1019614c92b680bb007c018818f0082018455694490202040c00e811100ca017419f824d01990176a24810102a60c84630822b02c601746334065868201940538c5318c231bc0b1832518ce273c80b867318c501963b5833f0936641a030c01f3061017625b84c309120cfc32983651d360e9a02dd0bb02ee4872021c72b11750106018801f09ae063a017c3e10605007e01880e71c1e0104026805900b6007c0218542803f039c707801f019616b49df401f81ce383c2bd81512992364406580c7277e008400e85af076e047c15d8963049e007c35294c92e16046c017933f26ea48d49bc9371041e00b406d8173094e2b0a02dc059009a039c70781510086150c3b38a1d0196031c9df94010d4a501c12785ad0d9e1b7413c84951302096452787ac80b3039c7078a1d0a41010e021836704d5014e2598cae809b039c0a89885023e007415b956d0189010e39a8793173a289a020d53b00631aec0738031009a0dc4bd689d3141a014c020804280ab1e141b74053843e013435d80f902720bcc3ce894d05761f94417884b11aa2164187873b09261dfc2bd85b70b5a115c19480e30f0a0a943cd836f04ae1db4c41404d957221240c190ac808746a40be90ba8063010c8dc90cf032a2ae401886bb01ce0dc4bd689d3141a013402992a307c22c22029c6bb219e46e4018819515725eb41b889d3027e036c39c8b3300a309f4abe404d827e087c06d8049009a499c10d825d10550136112822d24d64a8c14087391665010e8dc90cf00621aec099814b02ae48544e9803f01ea010c09487e3009a05a4bd6404d809a1aec0ac849300fa3e1c1e4804f88ce4a62026c1b50d75010e35d81590926052c90a807d0942129c30789b68063044404f819515721aec0be8a0d00624854179837113a500c6088809f00621aec020c14b025600d600e970c8063027c088898b0222027c0ca8ab9013e1aec1b897ad13a61844506402fa176441486791230f3a443a013c5b51cfd004eb9b964e801b11a42204003806200bc81f805b006a3d5c0138f3701ea00340018013206a00fc2e585c900da1f7c3d0804101065bcc7744041805e00d47ab80271e6e000c3e9851909f24112018c0351eae009c79b80f5005e40fc02d806d0fbe17242e580351eae009c79b80f5001a00fc3d087d3002640d400183d70bfe3ba428c8085208a3c4420b975c805f01040138f370006010c7cd8189005e3ba406c8031207200d47ab804d0af616ac0d590490fea12b44e240418006) (ReplayFast.packedGroup 6 0x10c01c869d0f32370c42994c7298624044ab8cbf0cf251f43569547198901961a6808080871d6c01cc79506461db40978c2106461e5409784b102ce1d743b68d8910a6214441294c3007203340458c71135632c437c852901f61384032866b1e4900e60b3827d010e033401c837906ea547cabe8aee80731da40b3827d0af600e433e8073084a53c4358846107a618c4319870108b2011c1bd80430efe26e42bb80a50b0e2c62039c70100e61a9c04b83710e9a142204bc57b0086025a039c6b308b2114c0238072807304bc0b387950af604c401c82ef2c0607241eb845f01de0dec18087a518bd04c61918795025e12c40b38d89298e240409889571bce278473741318f2a14cc29b8be2810f09f40668f4f0e52021c19e40cd8af61db40e740a786ea0c7418f89130c3a0de435980cd014d04be3b6857b0032073a07dcfd905561a4c11d81f90e462444144953511a610ec432828b1a52087c18280fb01aa12ac1e0980081a31504068412982520702096c1d1115a20d41654051a6420144b934129ac162e343a84125995e347c667411b87ee2b5c21640f9845e0b8a076d4410061035e21b86b2815f159c96f84e70a7a0032053c0ef0091029605780a4810b02149199237094648c204ac15b0e9a210a027c0f9129900b62e282330f6e22b437f400f81da035c0408b9d00de003c053857b2b2e0004094811b07f2519c38382872aca150c0b795812bb6155a007c0a70af6565c000812928ce0a1c2a1816f001e28ec14e8187253d003ea339597014e15ec143816f0252150c08d8a8129621ddc1b180010cf60fe40768371012a51f400781251602527414e957d2522434493c92812536456c529887b005a028c1858447009d04962bd951d292605bc2a18e531cfe26e425481510462049426540958af65474a49809508be1ee208dc11b0253071c0539597173a0d2208dc687192103b634380a701da2e7408d8cb681db2e74053828728ce029c5ce8cb70e0e55943b680ec824f0ff4133411bb11e029cacb8c5b0af6519c0e386870e0e2fbc5e78c1f02362f7cab28b8304ea0d0a028c69f00a10496837883c82430a44090876482470bac1b882e882431444269411f837a08942ef947d03d5046ec748cb6821b13ac2674103953e03a422280ca82030dd41bc82b320a903f618a8313009102f682a83751a820c541469906815f29c48b8828122fd02b611e86b280b702b4540805b0a9202b662d805b0f0213fc061847d19960d4c37c8531193602b405e88f53172255c6468cbf08aa5f2c03e80c52c1a313405880af012223b4497839318f902f645080bd2f062a9c63e40ad99360fac34a8781199614c42bd899d133e1d84619801b31be19d463e88fd11ea2284bc198190a0e05740af8161194a1b1c23284e722ce236418c8235320a5f2c3cf959900122aec44a810509b644c202dcc5b0f0201bc20e8001039e13fc3b6946702de260402d8345251a0d8c34380ec811b14f42738567001b007ca9d800c8027055c009407181be1d5a033c33108d9013e06a821f009d017602e873b0e6e444a02ed10d0e7244ca028c24f08e2102414b404f850a0a82009c371009e004cba180eb306a3944046850100a2017411f986e80bb1a2cc53989910fa05bc033833680a3013c0098e5108aa60d2009c04f2fe2017473f802708aa12fc0b68165015a0fec115801300a1017602794d306e21acc02e807101fa1d243a1810d02021d6c1b397f10aea5874a98851509310406a69816f13ba145c15c84ba81fb1acc02e804f2fe200040db8105047e0142038c74d0b5a000202ec0710d6608bc30582b3299e046c02794d306e20c0419087d92b3a1cd405383672c06187431887490e8608441058473021a570419a8101066e0a9c02e86fd01f9017602e8cd9124e3612080c16f13ba0ae419e40fd89960cd48c5937f1d264e0a038d749009f013c173837100e21accc37816d2b0208ac73e4071809e0b9c1b398be809f0dc408f807102360acca3d8241009e009c3598acb045e56741908ad506ce16740374071823e0dc407e807102360902038c10128920094b38837104565474117831d0d6661e4c378e53004e02b495380130f1e0e7416285ed00e10406a24810302020c841b3829b1cfe09b208fc371014e0c84b64951c82370dc4478985d097e5b2a08cc2052102519208aca49048e0454a3d80eb0c7260d4b0e950306ea58e41cc8046822b091ca3d8a4901d6091c31c837502ae08aca818320816708b40594107a54e252a07ed043067103de33e842881e751bca5240ed991a016c1a78cac81c30414172405180a2038407685750f821f34235833d04a903b607080510f821f3424b80ed0ada0cf430140ed8ece038402887c10f9a03b41d1857081db00043e1857081c31f043c6849702b2014473f94932a3a0ac421380e12c1a4fbc14e8581065224fc537913515ea483c9c6816f2f120dc41ab8359156607a449c930e80a3125c0ac80e10f821f342d684f309ce16dc02886b32c1a2c3c3c693ef036e00bca3a957d2afe51d41b882c501da0d6419f80f32e86109a079d581127e29bc61f832b04c503b601f8a7280a303b424b84f10b6e139c2d680e10f821f34b068b0f27de04642db82710b5a05643c681b7009216b42db82c506520144b6594a72b010146a3780512ece)))) (q (q (ReplayFast.packedGroup 6 0x124396812118963104626855d2fba528a027c0010e5a1b7c352824d2ada13442b4804f27ca0a4c03b94e90411013e352946480031e3c393804b00020202024c0490e5e1b7caad8c2a809b074ca20833e80931cb436f804d0d4a0934ab68049277e15a4bc4964500ee5f52024c04900dd0136024806f0e5e01341d28c84809b012403780490e5e528c025854f2e9e15a462b813118863284296808a80931c9c025857b29460004024872f0f322fea024c57b0e4e1cbc02594a300020402019c69f0cfe090c4ef849d09d9001e003807902a200cc0db84fc8067012414d803303661d341ba40498066001c1d980ef02a219441f44033800e03bc53140079c1e13cc70785b3091616dc0198427000e11fc2d6960d0a36012417d893f17c60e5407f40499c1e16b43c740339c1e122c2d985b70d6603cc0599581016a39f2003c0070efe0dd4009803189e203f2003c17108fe05443bf8e53301a04f42bd85ad00d214740188007009a122c27884f30092083c0278041058a4a0494d9279242e4a54103813901c600cc02b404fa77e55f2003d80d00621dfc2d6847f027a01a428e8e53000e04dc24589310589001e018813d0efe16b40348e5305e205c40279281253649e490b915b01c64a4409c82f3050a001c599926d0e7200bc952404f88fe147409b848b09e6109ca378823278a0102018c13d0efe16b403481710062013c9be91a326ba4a8402a93a0809f04f43bf85ad00d200c47298171009e066c01786b2809f04f43bf85ad00d200c40b8804f229a485491a922b00ab0224163404f827a1dfc2d68069006211fc28e857b1ca605c4027915924fe28f494c927701aa0bcc09c802f086a087c06083cb2545013e0279375230e4cfc071843515be02243e78e9f111e017c226404f85e6013c3f2885900aa058c633417185b6004a05ad58101d605440d680b482d3004c040416788ba116c07e8167004202020b3c08100ea004ca54416198e204743c98c6c82b70f840ad8048824b0f542fe400f801e04920afc00f0a25055e00789e482ab003c18c4107801e041a0a6c00f042100fe007803e811f003c047414b801e0ffa0a4c00f02fd051600781ce8283003c0ef413f801e123209dc00f0c7d04de007894a8267003cc394131801e329a097c00f193904860078c4e823b003c637410d801e332a080c00f17f903fe0078be081f7003c66740db801e31fa06bc00f198d033600783648143003c62e4099801e323a04bc00f1869021e0078cc080f7003c2a64035801e00d42a6406981fe5fc41ab8476805f0564017405398661e4c61b403798be0d4461b40279b22003c013816f0042014c02092a100ea147c2d980c507fe0184125866d07d600dc6668c8109520d341b8928c80c3003c0df4053804213ac395810d2a9a06d40db801324020854034875707aa04ac312945c8083003c2a180530f26260201ac00f00c1009e6c88041006a009a030c4e703ed009e010802709d60434aa681b5036e004c0304027801e1cc4010947d075a1a6ca5383ff012e06d418886210c0a1ea435982732a26009c46340358e620084a9786a3080e0e6c04c80352f9664141d68423062227fc267977701ad00d6010810d036a06dc00980348083021ca74824d28ea64147ac82092c421acc03d837b004e0102043cd91010e025c007957d004202940a68318812f008428f4087a9d2083202dc00f2f5d00862b58567004200ac089800f0676153c18c824b010e326c1f5805a810f14c407682630de21e4c64f809702de150c0439277050a456204bc3eb0a6253a404b8c3731be022c47e8c5f098a0d5c1aa8002812f19fc31d408b87d654dc47e88f531c21312043c5310a8632041a6823b28060cb202dcccd00b6012c4c08c7d069a112a025c357020100b6990957d0b8500ae007833b005a159c2b5802102261a7c0158041036a06dc0904041ae9200c2016c00f004215ac19d85670a9e044cbe5802d014213341f38673049600dc666854319021bc41ae40378f2609ac4a18c7c805714c4015402db20a121ca97959906f61eb4c3b8391044e4f9402586ba8043003c19d8567005a139c01b83f50082021c010402b8a72529c01587931cc901ce1bb8c90806f003c2b58ccf00e6289c3988cc718de1b7c2738ccb193a159c016800f006e32bc1fa894b0116313c12699052eee0cfa045c71306da6224322890b12121b2cc2f4021892e143401085032de61aea043c00f09ce00dc1bd845d08b6139c13b944902a6094c4b7953b004a1ea4baa953e80e7003c19d84eb0e561c043e194e7118a50eca9d949b2a7e0c2430d402d801e15ac667811319961c4c2d786b30c1606d42b38caf193a16b419d802d186a19fc4ef808b002a0c64c448cc71216530c039402d801e044c665856b0b5e2c3c2b38c9d199e16b419d854f012e003c06283ff0ce2095c66586f30d6632bc1f58ccf0d2a239462e8b8d010e0744016873b189e4c34be5894a812f003ca7b8a14810f003c66786b30c1603141ff81b507d60aec0098087106e229c485988906ea0d040458c35171a127c0e886cb059a143c979408b801e277c06d8a2a810f003c59094c32ac230d433f89df002a0c64663807391a631ba032c31b09ee04740328757048a002a032c2cf03dd010e0e592d10b424e7a01cc0430f3231b4040853700ca) (ReplayFast.packedGroup 6 0x784c0d816d161d00be33f835f29fa06d4c388015324e06dc06581e70102012c011860b0e1a529c22a801d0296055432d9767069a19b437b81c92e3a1bf42ed98a7313222d41258525007500ae0408083003a052c0aa8073069a1bdc37e84128047008c025802a8047008c015c025003f002c030400f813219bc02883e70b8a009407d801f02ae023400740238142008c33f802501f6002c086860b0ed6091c243814302c205541b6818b01ae1a6c24e96ca80470094005810d0c16025c01581210046052c01780a12ac222fc41c80130682073408e402f80560484012800b2a5e0182015c02501f609f434b801080130024025843680130f840048061007e0de41bd80912b3a0d7c16c82db01020c9c27d979b0d06019a004c4f32f961acc017848500c213340048539010100761ad8c80801313cc01786b3090a018404885bf293a19e40a586f713ea00f403b86352f96277c4ea860b02c2118c021800901e2051c040979b017200ac00e83f30af1002607280088087016404740098e1e020401580090af25eec0498517136100be359949d036e00bc3d6403d81ba27d4359837b01fa567201ac097001600940a297cb01320204051869f08b6117403a95db006a0184c82806306f65ddc4b781530d7500d6012800b021a394c030952f090e05a4354805c8047002c0128679090e0182009c37502d20de2008c0970242002c012811d00c2012c0508011004a002c0a280fb06da08cc086875f060e0aa400980d70b8e062c08b860b107e61bc02897b50131004e0128145021a03ec3af869b28fa529c0a580990b8a19c417b80bf1032049c3db4011829a0202005c00b09e600440058a8f0142004c3a6837506b2025c3a38741023a1dac01280fb06f61dfca258627320a187404381290242016cc1b8a8c8027004c098802501f6008c0378559023a0aa401e8121006a002c38f86970f0e24247ec86b309ee010c180831d021201140f985770149010e5a1837a807b002c27980110ed6002cc8289f508ce1aca01ac00b0022047401280fb06da048417f869f320a1acca788a18802713a40054011801613a4011806f00220484009830101b60474156802501f60da438f81310ab220744848fd9021207cc7a7805a8023004c18b80a100161d143a5874d01b604740088d7f012d004601280fb06d2004453e80868027036c01280fb023a0da40058375068213a409880130242008c0378559006a025cbb694c7121e1af429380d6806b0dec3bf8159292654740b5944b0fc1008e279800a802704c401280fb0476013c028400b801623140058013153a009407d811d06d20db406d81210ed60934a3a85650841002e0098a9d004a03ec005811d06d20db406d8121049a008ca23856528e9008e009802501f6002c08e836d02420da406d824d062e02841548301153a0d041ac80970e0229f4a3a80872c420bdc01194e907125b5c4ad400b80260dd401a80a103de5d643ab8131004a03ec01e806f0ab22a7408e836906da036c090824d05820cfc04b906b30ea0decbf897432b7e002c2408fdf07da02141f182f3042d00f606f836706f500d6009802501f60d5c08e836901b5004e01a803d2e7a1d5c18b808100261c0402180dd068e1e0a021c03d0eae0c5c01280810026011c03785770085011e124803d8c6200d608e802501f62a7406b80350eae182c4628131008e00f435e4047804a055c07d4035804a03ec54e80d7062e028415480350e92011c02689091fb20bf2026c31f004a03ec54e80d70d1e1c6c3c3854f0536112442640478c16009407d8a9d01ae1a3c098803d02ae20c201ec90b298624140284035849204c40238a9d01ae009407d80710d6601bc22c85590132014435e888311e5009e3c7803d0101009634e804c803f1ef4485881c801b139c0408021099e007c35980750019007e6c88081026e009c007811301861e4c039802109ce11a40da81b7003e182c367870f0992317c1cf89653172188447e8cc929861a4438a401f89ce06d40db843d003e04aca9d8025171e20f200fcd910226139c234801f00ea041401a8057292e56dc265986b018a06d40db800f01860e7c0a586b30f26182c4b284f5045a049466480250d221c54b0c88c32be60d04036401f89ce545c04080212a76007a02bc5250a7a009c0404051825e015c64f87950f2601bc64d836700a1015e02b804900dd015e09787990eb6326a02ad7cb027501460b2815e809f0da453a9458807b00f4157404da78a1e2c3978727009215c4a64804d0a82042c07088332a3a524c16a404da78a1e2c367872f0e4e01242b894c9009a180ca77804f06ea00f4085404f8566109402780ef04d1013e35981bb325d01363c580490e4e4f1417280808093013401694010dba1b3c9df810529921d9c24a804f04a2012407480c701920142027c02d0d4a532403c807f12e222ba026c9f5005a4efc2d58049805a1a947ff94c90d620b5435982290f5900b6026878f0ad204146c894c90d3a1d6c1bd951f009200b499080f90d650136a64878f0b5e1accc1b957d0ad2041434e875b1b2201260248055010101266218c4b024231146208c4d095e14c4085400180021b42014c6eb056e0b0c01440018f1e000408580490dbe013c026872d0f1215a408294e9041a0156a53813704c5012602787270002)) (q (ReplayFast.packedGroup 6 0xcc54f838a800b01bc006800b196214a40038c5f18e20aa437c8c372a6e23f459081af1952051439584e91206317c66182612ac1000e0a2806f001a002c6588529135e001c62f8013186e00dca9b8003002a314453e8cc3000a02a46404005890e194c0078004802b003403785292a6e23f433a823310420142009c00b000e004c64081152e41004e005806f001a00e414d867f18a2527453e9121083e2a7c17682bc800f002c0008145062e0064628952f1902001c1ba800b196200341af9609010230dc10e801a800f00340058001028a00646288a7d19861bdc638952f19020ab418b806f2a520d041af8081186e14dcc6f823711ea4fc41bd832f000e149c0ae875704a2004c80b86a92896019405640138102527421c83df00260944a678f250cce130a009c76908cd00063ad800100de00343cc8c7d0072009c626400d801a002400540118ed60d640f6400fac3a0dd4053962080171e0403781450f2a002a003c007001213a4007400781020024301809b0012180c009876b0e0205640dc80e7292639fc003801100a2005423593c30282008424185270d6658341da8361070e005a00ac0510012180c00994d90a961c04a918011000e1cd40ac81b901ce524c73f813f004211ec241807b002a149c137401587f201440ac8009037203ac07380cf2a3a39fc00882c3002a10c426c83e5003e053c10f801d01ea5e2440796ff02320bd499a4021870a105200fc0090652120c03d809d021e0ad40144017802e01aa009c0090c0653640098159001239fc0b793c30c060024008806f00a2002c3ca86b30a4e32a46488cc90c1663ea00ec139026a47aa00ac11b00a1004e00481591cfe004cb06852280270024301875b0012001c0ac8e7f037203ac10e8329090610bc03d4011802206dc018816880232d0c359874d012a003eb028144801b009407d400980120bfc004800f0cf210e4028804900260044a3e8149015e0032009c0130096012401586f9002a1e4c00e834106b200b4619401d80121acc00e800f0026012c024802b002a1e4c004867908720554028947d06fa33140b381610dc6329200ec0130096012401586f901020d4c011805306b2045200ac04901f600446488673001201441f38ccd0de2004c3598443010214e4a68835311fa008c43b8c370406103a009c0110012003c02880490cf210e40aa801528fa004c07d8ccd1922332437885c7003d004e004800f0092007400986b308b619e438782770bd2020403a81e50622133c1be80210af20b8455f401d8012003c33c84390d664c8422e9879002201240aa85b70b6216ac009870f1c7609dc2f4808101760df4170811f020e283c45e828301a5004e007947d0092002433c843902aa005411d876300220144009807300561e4c40a83e70ce629e4662401380920182008c00930dd003e004986f0092003c00482ff002a052c3598081003a004405e814d002500461a08010803b0d6400e40138092003c00482ff002a1acc0a58011017a004a00ec14314660454205401180121acc02483590102007407d80350266004200ec6f7007a014a00ac01d01b5003e00486b302ca012400480151afe003c028814b00e605542e286f7003f5224040400f8016043407d808702421c4c0074015802a0124191801e805b0204011c049001200f435940158092002400a82ff00a50056024800905fe052c02486f706960024359803d010100260248009005e00540668012801300bc0168023003a00540298237069600ec0a5862b0c520c440288081007e055400486750eba110c22a803d00e61ae43b7982110e64fa201fc02d0076052c33c862b0c520c4475e839680770204011803b0dee00bc016801d002a014c1a58009007b19d4221845500e6014429c891527d100ee01186f70b8a00bc016801d036a06dc040803d08aa1a9c2da851100e6014401d94890cce2a7c14a8154807b02040d180230dee00bc016801d002a014c1a586750c16583401d8525020a1dd447e88ff16421fccbca85d903920e2401e8111007e06740ae804103e2048a01fc09f014610bc039403dab060684039809f01ed00ee01186f7005e00b400a8081003a014c11b834b0cea058401d97010496010429894bf118100ee04081a3003a014c11b834b02ba05bcba188c12fee215403987f30a724ef2017c02d002a008c3058001005e2c3cb068009018a02040a5803b29ee00aa01dc05308c6149429c853100e6092c2159743202d00be000802d004611543548073090e055401786a90206117422d81b50b6a0204181853904c500be000802d0d52121c0aa86a708aa00543b5845d016e040c011809100960dec0408aeb0155005600a802d86ce0dec3a680de8013002406e4015805a00541ac8012805b0054011860b005e06d40db8081087a066401d802d0e1a529c22a801d02aa00ac0a5865b007e19b411d86fb126e0e242929898805b0054017803b036e06d421e808100a2008c016801d02aa00ac039814b0d321be4339853907ce171492a403b836a5f2c09d9870805f00541bc8055010200540288023005a00740aa809100561be41bd802f00e614e4209948901da40641428f20805f08bc03e84550162056c2e1402b81b2317a00ac35f06f2012c33f835f29fa014401181b5036e079cc3880150196649c0178e7d0056) (q (ReplayFast.packedGroup 2 0xd640a186ab18a20144b4981f9231a45ac988827f0a823244339948131710016040800d001630dc01b814500de317c15486f90a6e637c47e88fb10ee001450b8c90800b003437c846b01a21504380812d1985000e003800b000600141ac8c81001f002c037800d028a00e414d867f18a2527434f8a7d083e) (ReplayFast.packedGroup 1 0x48001001601bc0068145000e31c400180050cfe3c9466485c718be1d74040800f06a614dc64088a30022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36137 : (runProg 6 (evenMask 217) (s36137,get4 s36137 0) p36137).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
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
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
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
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h64 h78 h79 h88 h91 h95 h96 h103 h106 h120
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36137 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3489,Z6442,(R u1 Z4 1)⟩,⟨Z950,(R Z4196 u91 91),Z7145,Z950⟩,⟨Z1935,(R Z4876 u78 78),Z1935,Z1935⟩,⟨Z2649,(R Z5430 u91 91),Z2649,Z2649⟩⟩,⟨⟨(R u68 Z174 68),Z3684,Z6680,(R u68 Z174 68)⟩,⟨Z1134,(R Z4366 u91 91),Z7350,Z1134⟩,⟨(R u106 Z2167 106),(R (R Z4978 u15 15) u79 79),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u117 Z2784 117),(R Z5725 u103 103),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3879,(R (R Z6820 u88 88) u95 95),(R u65 Z421 65)⟩,⟨Z1394,Z4620,(R Z7533 u95 95),Z1394⟩,⟨Z2299,(R Z5100 u91 91),Z2299,Z2299⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6034,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z659,(R (R (R Z4062 u15 15) u79 79) u91 91),(R Z6983 u95 95),Z659⟩,⟨(R u65 Z1689 65),(R Z4763 u78 78),(R Z7737 u95 95),(R u65 Z1689 65)⟩,⟨(R u64 Z2457 64),Z5257,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3211,Z6270,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3538,Z6493,(R u65 Z30 65)⟩,⟨(R u4 Z989 4),Z4241,(R Z7206 u95 95),(R u4 Z989 4)⟩,⟨Z1968,(R Z4903 u78 78),Z1968,Z1968⟩,⟨(R u120 Z2699 120),(R Z5507 u91 91),(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z236,Z3733,(R Z6736 u88 88),Z236⟩,⟨(R Z1205 u56 56),Z4404,Z7392,(R Z1205 u56 56)⟩,⟨Z2189,(R (R Z5021 u15 15) u79 79),Z2189,Z2189⟩,⟨(R u117 Z2843 117),Z5800,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z493,(R (R (R Z3974 u15 15) u78 78) u79 79),(R Z6851 u95 95),Z493⟩,⟨(R Z1444 u91 91),Z4656,Z7586,(R Z1444 u91 91)⟩,⟨Z2346,Z5137,Z2346,Z2346⟩,⟨(R u57 Z3013 57),Z6085,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z678,(R (R Z4112 u15 15) u79 79),Z7023,Z678⟩,⟨Z1770,(R Z4783 u78 78),(R Z7791 u95 95),Z1770⟩,⟨(R u64 Z2473 64),(R Z5319 u91 91),(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3319,(R Z6314 u95 95),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3579,Z6550,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1044,Z4282,(R Z7257 u95 95),Z1044⟩,⟨Z2003,(R (R (R Z4926 u15 15) u79 79) u103 103),Z2003,Z2003⟩,⟨(R u53 Z2728 53),Z5566,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3784,Z6765,(R Z303 u15 15)⟩,⟨Z1305,Z4501,Z7440,Z1305⟩,⟨Z2230,(R (R Z5045 u15 15) u79 79),Z2230,Z2230⟩,⟨(R u57 Z2921 57),Z5845,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4001 u78 78),(R Z6892 u95 95),(R u4 Z561 4)⟩,⟨Z1500,Z4706,(R (R Z7643 u88 88) u95 95),Z1500⟩,⟨(R u106 Z2379 106),Z5181,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3086,Z6154,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z845 65),Z4133,Z7071,(R u65 Z845 65)⟩,⟨(R u4 Z1828 4),(R (R Z4806 u78 78) u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2505 u128 128),Z5358,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3376,Z6361,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3633,Z6618,(R u4 Z158 4)⟩,⟨Z1093,(R Z4334 u91 91),Z7302,Z1093⟩,⟨Z2083,(R (R (R Z4952 u15 15) u79 79) u91 91),Z2083,Z2083⟩,⟨(R u117 Z2748 117),Z5684,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3833,Z6789,(R u4 Z352 4)⟩,⟨Z1331,(R Z4545 u103 103),Z7491,Z1331⟩,⟨(R Z2266 u42 42),Z5071,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z2939 121),Z5974,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z608,(R Z4032 u78 78),(R Z6937 u95 95),Z608⟩,⟨(R u96 Z1539 96),(R (R (R Z4743 u15 15) u78 78) u79 79),(R Z7697 u95 95),(R u96 Z1539 96)⟩,⟨Z2415,(R Z5216 u91 91),Z2415,Z2415⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6210,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z901,Z4166,(R Z7114 u88 88),Z901⟩,⟨(R u68 Z1864 68),(R Z4847 u78 78),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2598,Z5401,Z2598,Z2598⟩,⟨Z3425,Z6406,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3496,(R Z6456 u88 88),(R u1 Z13 1)⟩,⟨(R Z967 u91 91),Z4206,Z7159,(R Z967 u91 91)⟩,⟨Z1945,(R Z4882 u78 78),Z1945,Z1945⟩,⟨Z2665,(R Z5453 u91 91),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z186 1),Z3691,Z6713,(R u1 Z186 1)⟩,⟨Z1151,(R Z4378 u103 103),Z7357,Z1151⟩,⟨(R u106 Z2176 106),(R (R Z4995 u15 15) u79 79),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u117 Z2788 117),(R Z5731 u103 103),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3883,Z6829,(R u65 Z428 65)⟩,⟨Z1404,Z4625,Z7540,Z1404⟩,⟨Z2318,Z5106,Z2318,Z2318⟩,⟨(R u121 Z2979 121),Z6050,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z663,(R (R Z4073 u15 15) u79 79),Z6989,Z663⟩,⟨Z1712,(R Z4768 u78 78),Z7751,Z1712⟩,⟨Z2461,Z5290,Z2461,Z2461⟩,⟨Z3254,Z6282,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3546,Z6508,(R u65 Z34 65)⟩,⟨(R u68 Z1006 68),Z4248,Z7225,(R u68 Z1006 68)⟩,⟨Z1973,(R (R Z4907 u15 15) u79 79),Z1973,Z1973⟩,⟨(R u120 Z2704 120),Z5525,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z251,Z3739,Z6742,Z251⟩,⟨(R u57 Z1239 57),Z4416,(R Z7399 u88 88),(R u57 Z1239 57)⟩,⟨Z2200,(R (R Z5028 u15 15) u79 79),Z2200,Z2200⟩,⟨(R u120 Z2897 120),Z5817,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z517,(R Z3980 u78 78),Z6865,Z517⟩,⟨Z1469,Z4674,(R Z7598 u95 95),Z1469⟩,⟨Z2351,(R Z5146 u103 103),Z2351,Z2351⟩,⟨(R u121 Z3027 121),Z6102,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z4116 u15 15) u79 79),Z7049,(R (R Z779 u15 15) u32 32)⟩,⟨Z1788,(R Z4790 u78 78),Z7805,Z1788⟩,⟨Z2484,(R Z5326 u91 91),Z2484,Z2484⟩,⟨Z3335,Z6326,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3585,Z6557,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1059 117),Z4290,(R Z7262 u95 95),(R u117 Z1059 117)⟩,⟨Z2052,(R (R Z4931 u15 15) u79 79),Z2052,Z2052⟩,⟨(R u53 Z2735 53),Z5576,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z330 u103 103),Z3793,Z6769,(R Z330 u103 103)⟩,⟨Z1312,Z4509,(R Z7453 u95 95),Z1312⟩,⟨Z2236,(R (R Z5050 u15 15) u79 79),Z2236,Z2236⟩,⟨(R u57 Z2927 57),Z5856,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4008 u78 78) u103 103),Z6907,(R u68 Z574 68)⟩,⟨Z1508,Z4724,(R (R Z7652 u88 88) u95 95),Z1508⟩,⟨(R u106 Z2386 106),Z5191,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3093,Z6174,Z3093,Z3093⟩⟩,⟨⟨Z864,Z4142,Z7077,Z864⟩,⟨(R u4 Z1836 4),(R Z4817 u78 78),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5366 u103 103),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3385,(R Z6368 u95 95),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3641,Z6638,(R u68 Z162 68)⟩,⟨Z1107,(R Z4341 u91 91),(R Z7323 u95 95),Z1107⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R (R Z4959 u15 15) u79 79) u91 91),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u117 Z2752 117),Z5691,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3841,Z6795,(R u68 Z367 68)⟩,⟨Z1338,(R Z4550 u103 103),(R (R Z7503 u88 88) u95 95),Z1338⟩,⟨(R u106 Z2271 106),Z5076,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z2943 121),Z5989,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z645,(R Z4042 u78 78),(R Z6950 u95 95),Z645⟩,⟨Z1566,(R (R (R Z4748 u15 15) u78 78) u79 79),(R Z7701 u95 95),Z1566⟩,⟨Z2430,(R Z5221 u91 91),Z2430,Z2430⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6224,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z911,Z4178,Z7124,Z911⟩,⟨(R u53 Z1879 53),(R (R Z4852 u78 78) u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2608,Z5410,Z2608,Z2608⟩,⟨Z3441,Z6412,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,(R Z6468 u88 88),(R u65 Z21 65)⟩,⟨(R u4 Z973 4),Z4222,Z7175,(R u4 Z973 4)⟩,⟨Z1949,(R Z4887 u78 78),Z1949,Z1949⟩,⟨Z2675,(R Z5486 u91 91),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z208 65),Z3719,(R Z6719 u88 88),(R u65 Z208 65)⟩,⟨(R (R Z1176 u88 88) u95 95),Z4389,(R Z7367 u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u106 Z2180 106),(R (R Z5001 u15 15) u79 79),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u53 Z2818 53),(R Z5741 u103 103),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z440,Z3891,Z6836,Z440⟩,⟨(R Z1420 u32 32),Z4642,(R Z7568 u88 88),(R Z1420 u32 32)⟩,⟨Z2322,Z5112,Z2322,Z2322⟩,⟨Z2999,Z6061,Z2999,Z2999⟩⟩,⟨⟨Z667,(R (R Z4088 u15 15) u79 79),(R Z7005 u95 95),Z667⟩,⟨(R Z1738 u42 42),(R (R Z4773 u78 78) u103 103),(R Z7769 u95 95),(R Z1738 u42 42)⟩,⟨Z2465,Z5301,Z2465,Z2465⟩,⟨(R Z3263 u95 95),Z6298,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3551,Z6524,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1023,(R Z4253 u91 91),Z7241,Z1023⟩,⟨Z1982,(R (R Z4915 u15 15) u79 79),Z1982,Z1982⟩,⟨(R u120 Z2709 120),Z5551,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨Z270,Z3756,Z6748,Z270⟩,⟨(R u121 Z1270 121),Z4481,Z7408,(R u121 Z1270 121)⟩,⟨Z2212,(R (R Z5035 u15 15) u79 79),Z2212,Z2212⟩,⟨(R (R u120 (R Z2909 u88 88) 120) u128 128),Z5823,(R (R u120 (R Z2909 u88 88) 120) u128 128),(R (R u120 (R Z2909 u88 88) 120) u128 128)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z3987 u78 78),Z6875,(R (R Z545 u79 79) u91 91)⟩,⟨Z1473,Z4686,(R Z7602 u95 95),Z1473⟩,⟨Z2358,Z5164,Z2358,Z2358⟩,⟨(R u121 Z3039 121),Z6118,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4120 u15 15) u79 79),Z7057,(R (R Z783 u15 15) u32 32)⟩,⟨(R Z1814 u103 103),(R Z4794 u78 78),Z7833,(R Z1814 u103 103)⟩,⟨Z2491,Z5332,Z2491,Z2491⟩,⟨Z3352,Z6336,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3593,(R Z6578 u95 95),(R u4 Z149 4)⟩,⟨(R u117 Z1067 117),Z4305,Z7280,(R u117 Z1067 117)⟩,⟨Z2067,(R (R Z4936 u15 15) u79 79),Z2067,Z2067⟩,⟨(R u117 Z2739 117),(R Z5656 u103 103),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3801,Z6776,(R u4 Z335 4)⟩,⟨Z1316,(R Z4520 u103 103),(R Z7458 u95 95),Z1316⟩,⟨Z2240,Z5057,Z2240,Z2240⟩,⟨(R u121 Z2931 121),Z5872,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4017 u78 78),Z6917,(R u68 Z583 68)⟩,⟨Z1518,Z4732,(R (R Z7656 u88 88) u95 95),Z1518⟩,⟨Z2402,Z5201,Z2402,Z2402⟩,⟨(R Z3100 u128 128),(R Z6186 u88 88),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z882,Z4157,(R Z7083 u88 88),Z882⟩,⟨(R u68 Z1851 68),(R Z4824 u78 78),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5385,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3412,Z6382,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3651,Z6646,(R u68 Z166 68)⟩,⟨Z1122,(R Z4348 u91 91),(R Z7333 u88 88),Z1122⟩,⟨(R u121 Z2121 121),(R (R (R Z4965 u15 15) u79 79) u91 91),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2760 53),Z5701,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z384 u88 88),Z3866,Z6800,(R Z384 u88 88)⟩,⟨Z1346,Z4594,(R Z7513 u95 95),Z1346⟩,⟨(R u106 Z2279 106),Z5081,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u57 Z2947 57),Z6006,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4047 u78 78),Z6968,(R (R Z649 u78 78) u79 79)⟩,⟨(R u96 Z1644 96),(R Z4752 u78 78),Z7714,(R u96 Z1644 96)⟩,⟨(R (R Z2449 u79 79) u103 103),Z5227,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨(R u64 Z3172 64),Z6242,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨Z916,Z4184,Z7132,Z916⟩,⟨(R u117 Z1907 117),(R (R Z4857 u78 78) u103 103),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2613,Z5417,Z2613,Z2613⟩,⟨Z3455,Z6422,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3530,(R Z6477 u88 88),(R u65 Z25 65)⟩,⟨(R u4 Z982 4),Z4230,Z7189,(R u4 Z982 4)⟩,⟨Z1962,(R Z4893 u78 78),Z1962,Z1962⟩,⟨(R u120 Z2693 120),(R Z5493 u91 91),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u65 Z218 65),Z3727,Z6732,(R u65 Z218 65)⟩,⟨(R (R Z1180 u88 88) u95 95),Z4397,Z7384,(R (R Z1180 u88 88) u95 95)⟩,⟨(R u106 Z2185 106),(R (R (R Z5006 u15 15) u79 79) u103 103),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u53 Z2822 53),Z5794,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z466 u42 42),(R Z3915 u91 91),Z6843,(R Z466 u42 42)⟩,⟨Z1435,Z4649,(R Z7576 u88 88),Z1435⟩,⟨Z2336,Z5131,Z2336,Z2336⟩,⟨(R u57 Z3003 57),Z6074,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z671,(R (R Z4101 u15 15) u79 79),Z7010,Z671⟩,⟨Z1750,(R Z4778 u78 78),(R Z7779 u95 95),Z1750⟩,⟨Z2469,Z5312,Z2469,Z2469⟩,⟨(R u64 Z3276 64),Z6306,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3570,Z6541,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1033 53),Z4265,(R Z7248 u95 95),(R u53 Z1033 53)⟩,⟨Z1990,(R (R Z4921 u15 15) u79 79),Z1990,Z1990⟩,⟨(R u53 Z2723 53),Z5558,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3778,(R Z6755 u95 95),(R Z279 u78 78)⟩,⟨(R Z1282 u91 91),Z4486,(R Z7423 u88 88),(R Z1282 u91 91)⟩,⟨Z2221,(R (R Z5040 u15 15) u79 79),Z2221,Z2221⟩,⟨(R u57 Z2916 57),Z5837,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z3992 u78 78) u91 91),Z6886,(R u4 Z554 4)⟩,⟨(R Z1496 u95 95),Z4692,(R Z7635 u88 88),(R Z1496 u95 95)⟩,⟨Z2368,Z5171,Z2368,Z2368⟩,⟨(R u64 Z3070 64),Z6138,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4126,Z7064,(R (R Z806 u78 78) u79 79)⟩,⟨Z1818,(R (R Z4801 u78 78) u91 91),Z1818,Z1818⟩,⟨(R Z2501 u128 128),Z5339,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3359,Z6350,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3611,Z6602,(R u4 Z154 4)⟩,⟨Z1079,Z4310,Z7296,Z1079⟩,⟨(R u120 Z2072 120),(R (R Z4945 u15 15) u79 79),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u117 Z2743 117),Z5678,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3808,Z6783,(R u4 Z345 4)⟩,⟨Z1325,(R Z4528 u103 103),Z7475,Z1325⟩,⟨Z2252,Z5064,Z2252,Z2252⟩,⟨(R u121 Z2935 121),Z5962,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4024 u78 78),Z6928,(R u68 Z590 68)⟩,⟨(R u96 Z1528 96),(R (R (R (R Z4736 u15 15) u78 78) u79 79) u91 91),(R Z7670 u88 88),(R u96 Z1528 96)⟩,⟨Z2407,(R Z5208 u91 91),Z2407,Z2407⟩,⟨(R Z3104 u128 128),(R Z6198 u95 95),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z889,Z4162,Z7103,Z889⟩,⟨(R u68 Z1859 68),(R Z4842 u78 78),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2581,Z5392,Z2581,Z2581⟩,⟨Z3418,Z6392,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3677,Z6666,(R u68 Z170 68)⟩,⟨Z1127,(R Z4358 u91 91),(R Z7340 u88 88),Z1127⟩,⟨(R u121 Z2128 121),(R (R Z4972 u15 15) u79 79),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z5720 u103 103),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u1 Z398 1),Z3875,(R Z6809 u95 95),(R u1 Z398 1)⟩,⟨Z1358,Z4613,Z7527,Z1358⟩,⟨Z2285,(R Z5088 u91 91),Z2285,Z2285⟩,⟨(R u57 Z2953 57),Z6018,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z655,(R (R Z4054 u15 15) u79 79),(R Z6975 u88 88),Z655⟩,⟨(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R Z4757 u78 78) u103 103),Z7723,(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128)⟩,⟨(R (R Z2453 u79 79) u103 103),Z5233,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R Z3205 u128 128),Z6254,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z935,Z4188,(R Z7139 u95 95),Z935⟩,⟨Z1924,(R Z4871 u78 78),Z1924,Z1924⟩,⟨Z2639,(R Z5424 u91 91),Z2639,Z2639⟩,⟨Z3471,Z6432,Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3491,(R Z6450 u88 88),(R u1 Z5 1)⟩,⟨Z956,Z4197,Z7150,Z956⟩,⟨Z1937,(R Z4877 u78 78),Z1937,Z1937⟩,⟨Z2658,(R Z5445 u91 91),Z2658,Z2658⟩⟩,⟨⟨Z175,Z3686,Z6682,Z175⟩,⟨Z1135,(R Z4368 u91 91),(R Z7353 u95 95),Z1135⟩,⟨(R u106 Z2173 106),(R (R (R Z4991 u15 15) u79 79) u103 103),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u117 Z2785 117),(R Z5726 u103 103),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3880,(R Z6824 u88 88),(R u65 Z422 65)⟩,⟨Z1396,Z4621,(R Z7535 u95 95),Z1396⟩,⟨Z2302,(R Z5101 u91 91),Z2302,Z2302⟩,⟨(R u121 Z2976 121),Z6036,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z660,(R (R (R Z4064 u15 15) u79 79) u91 91),Z6985,Z660⟩,⟨(R u65 Z1698 65),(R Z4765 u78 78),(R Z7738 u95 95),(R u65 Z1698 65)⟩,⟨Z2458,(R Z5266 u103 103),Z2458,Z2458⟩,⟨(R u64 Z3219 64),Z6274,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3539,Z6494,(R u65 Z31 65)⟩,⟨(R u4 Z990 4),Z4242,Z7212,(R u4 Z990 4)⟩,⟨Z1970,(R (R Z4904 u15 15) u79 79),Z1970,Z1970⟩,⟨Z2700,(R Z5508 u91 91),Z2700,Z2700⟩⟩,⟨⟨Z248,Z3735,Z6737,Z248⟩,⟨(R (R Z1207 u32 32) u56 56),Z4410,Z7393,(R (R Z1207 u32 32) u56 56)⟩,⟨Z2194,(R (R Z5022 u15 15) u79 79),Z2194,Z2194⟩,⟨(R u117 Z2845 117),Z5801,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z509,(R (R (R Z3976 u15 15) u78 78) u79 79),(R Z6852 u95 95),Z509⟩,⟨Z1447,Z4665,(R Z7588 u95 95),Z1447⟩,⟨Z2347,(R Z5139 u103 103),Z2347,Z2347⟩,⟨(R u57 Z3014 57),Z6086,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z758,(R (R Z4113 u15 15) u79 79),Z7031,Z758⟩,⟨Z1771,(R (R Z4784 u78 78) u91 91),(R Z7794 u95 95),Z1771⟩,⟨(R u64 Z2474 64),(R Z5320 u91 91),(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3323,(R Z6316 u95 95),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3581,Z6552,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1053 117),Z4285,(R Z7259 u95 95),(R u117 Z1053 117)⟩,⟨Z2030,(R (R Z4928 u15 15) u79 79),Z2030,Z2030⟩,⟨(R u53 Z2729 53),Z5570,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z304,Z3786,Z6766,Z304⟩,⟨Z1309,Z4502,Z7441,Z1309⟩,⟨Z2233,(R (R Z5046 u15 15) u79 79),Z2233,Z2233⟩,⟨(R u57 Z2922 57),Z5846,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4002 u78 78),Z6897,(R u4 Z563 4)⟩,⟨Z1505,Z4708,(R Z7646 u88 88),Z1505⟩,⟨(R u106 Z2380 106),Z5185,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3087,Z6158,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z849 65),Z4134,Z7072,(R u65 Z849 65)⟩,⟨(R u4 Z1831 4),(R (R Z4810 u78 78) u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2506 u128 128),Z5361,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3380,Z6362,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3635,Z6622,(R u68 Z159 68)⟩,⟨Z1098,(R Z4336 u91 91),Z7303,Z1098⟩,⟨(R u57 Z2095 57),(R (R (R Z4954 u15 15) u79 79) u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2749 117),Z5685,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3835,Z6790,(R u4 Z353 4)⟩,⟨Z1335,(R Z4546 u103 103),(R Z7492 u95 95),Z1335⟩,⟨Z2267,Z5072,Z2267,Z2267⟩,⟨(R u121 Z2940 121),Z5978,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z609,(R Z4037 u78 78),Z6940,Z609⟩,⟨(R u96 Z1541 96),(R (R (R Z4744 u15 15) u78 78) u79 79),(R Z7698 u95 95),(R u96 Z1541 96)⟩,⟨Z2418,(R Z5217 u91 91),Z2418,Z2418⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6214,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z903,Z4167,(R Z7115 u88 88),Z903⟩,⟨Z1865,(R Z4848 u78 78),Z1865,Z1865⟩,⟨Z2601,Z5402,Z2601,Z2601⟩,⟨Z3427,Z6408,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3498,(R (R Z6458 u88 88) u95 95),(R u1 Z15 1)⟩,⟨(R Z968 u91 91),(R Z4212 u103 103),Z7160,(R Z968 u91 91)⟩,⟨Z1946,(R Z4883 u78 78),Z1946,Z1946⟩,⟨Z2666,(R (R Z5463 u91 91) u103 103),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z202 65),Z3692,Z6714,(R u65 Z202 65)⟩,⟨Z1155,Z4385,Z7358,Z1155⟩,⟨(R u106 Z2177 106),(R (R Z4997 u15 15) u79 79),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u117 Z2789 117),(R Z5732 u103 103),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3884,(R Z6830 u95 95),(R u65 Z430 65)⟩,⟨Z1410,Z4626,Z7543,Z1410⟩,⟨Z2319,Z5107,Z2319,Z2319⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6052,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z664,(R (R (R Z4077 u15 15) u79 79) u103 103),(R Z6992 u95 95),Z664⟩,⟨(R Z1734 u42 42),(R (R Z4769 u78 78) u91 91),Z7760,(R Z1734 u42 42)⟩,⟨(R u64 Z2462 64),Z5292,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨(R (R Z3259 u95 95) u128 128),Z6286,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3547,Z6510,Z35⟩,⟨(R u68 Z1010 68),Z4249,(R Z7234 u88 88),(R u68 Z1010 68)⟩,⟨Z1974,(R (R Z4912 u15 15) u79 79),Z1974,Z1974⟩,⟨(R u120 Z2705 120),Z5526,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨Z254,Z3741,Z6743,Z254⟩,⟨(R u57 Z1242 57),Z4417,Z7400,(R u57 Z1242 57)⟩,⟨Z2204,(R (R Z5029 u15 15) u79 79),Z2204,Z2204⟩,⟨(R (R u120 Z2906 120) u128 128),Z5818,(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z3984 u78 78),Z6870,(R (R Z540 u79 79) u91 91)⟩,⟨Z1470,Z4676,(R Z7599 u95 95),Z1470⟩,⟨Z2352,(R Z5147 u103 103),Z2352,Z2352⟩,⟨(R u121 Z3028 121),Z6106,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z4117 u15 15) u79 79),Z7053,(R Z780 u15 15)⟩,⟨Z1789,(R Z4791 u78 78),Z7812,Z1789⟩,⟨Z2485,Z5328,Z2485,Z2485⟩,⟨Z3337,Z6330,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3586,Z6561,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1062 117),Z4292,Z7269,(R u117 Z1062 117)⟩,⟨(R Z2053 u56 56),(R (R Z4932 u15 15) u79 79),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u53 Z2736 53),Z5585,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3794,(R Z6770 u95 95),(R (R Z332 u79 79) u103 103)⟩,⟨Z1313,Z4510,(R Z7455 u95 95),Z1313⟩,⟨Z2237,(R (R Z5054 u15 15) u79 79),Z2237,Z2237⟩,⟨(R u57 Z2928 57),Z5862,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4013 u78 78),Z6910,(R u68 Z577 68)⟩,⟨Z1509,Z4726,(R (R Z7653 u88 88) u95 95),Z1509⟩,⟨(R u106 Z2391 106),Z5192,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3094,Z6178,Z3094,Z3094⟩⟩,⟨⟨Z873,Z4143,Z7078,Z873⟩,⟨(R u4 Z1837 4),(R Z4818 u78 78),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5368 u103 103),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3386,Z6370,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3642,Z6640,(R u68 Z163 68)⟩,⟨Z1110,(R Z4342 u91 91),Z7328,Z1110⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R (R Z4960 u15 15) u79 79) u91 91),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2753,Z5693,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z371 68),Z3854,Z6796,(R u68 Z371 68)⟩,⟨Z1339,Z4589,(R Z7508 u88 88),Z1339⟩,⟨Z2274,(R Z5077 u103 103),Z2274,Z2274⟩,⟨(R u121 Z2944 121),Z5990,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4044 u78 78),Z6961,(R (R Z646 u78 78) u79 79)⟩,⟨Z1568,(R (R (R Z4749 u15 15) u78 78) u79 79),(R Z7702 u95 95),Z1568⟩,⟨Z2433,Z5223,Z2433,Z2433⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6226,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z913,Z4180,Z7125,Z913⟩,⟨(R u53 Z1885 53),(R (R Z4853 u78 78) u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2609,Z5411,Z2609,Z2609⟩,⟨Z3445,(R Z6414 u95 95),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,(R Z6470 u88 88),(R u65 Z22 65)⟩,⟨(R u4 Z976 4),Z4226,(R Z7179 u95 95),(R u4 Z976 4)⟩,⟨Z1950,(R Z4888 u78 78),Z1950,Z1950⟩,⟨(R Z2689 u56 56),(R Z5487 u91 91),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u65 Z212 65),Z3721,Z6721,(R u65 Z212 65)⟩,⟨(R (R Z1177 u88 88) u95 95),Z4390,Z7373,(R (R Z1177 u88 88) u95 95)⟩,⟨(R u106 Z2181 106),(R (R (R Z5003 u15 15) u79 79) u103 103),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u53 Z2819 53),(R Z5745 u103 103),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z461,Z3892,Z6837,Z461⟩,⟨(R u96 Z1431 96),Z4645,(R (R Z7569 u88 88) u95 95),(R u96 Z1431 96)⟩,⟨Z2323,Z5113,Z2323,Z2323⟩,⟨(R u57 Z3000 57),(R Z6066 u95 95),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z668,(R (R Z4092 u15 15) u79 79),(R Z7006 u95 95),Z668⟩,⟨(R u106 Z1743 106),(R Z4775 u78 78),(R Z7770 u95 95),(R u106 Z1743 106)⟩,⟨(R u64 Z2466 64),Z5302,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨(R u64 Z3265 64),(R Z6302 u88 88),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3563,(R Z6533 u95 95),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1027 53),(R Z4254 u91 91),Z7243,(R u53 Z1027 53)⟩,⟨Z1984,(R (R Z4918 u15 15) u79 79),Z1984,Z1984⟩,⟨(R u120 Z2710 120),Z5552,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R Z275 u78 78),Z3763,Z6750,(R Z275 u78 78)⟩,⟨(R u121 Z1271 121),Z4482,(R Z7411 u88 88),(R u121 Z1271 121)⟩,⟨Z2216,(R (R Z5036 u15 15) u79 79),Z2216,Z2216⟩,⟨(R (R u120 (R Z2910 u88 88) 120) u128 128),Z5826,(R (R u120 (R Z2910 u88 88) 120) u128 128),(R (R u120 (R Z2910 u88 88) 120) u128 128)⟩⟩,⟨⟨Z546,(R Z3988 u78 78),Z6876,Z546⟩,⟨Z1479,Z4688,(R Z7603 u95 95),Z1479⟩,⟨Z2362,Z5165,Z2362,Z2362⟩,⟨(R Z3050 u91 91),(R Z6122 u88 88),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R Z784 u32 32),Z4122,Z7058,(R Z784 u32 32)⟩,⟨Z1815,(R Z4797 u78 78),Z7837,Z1815⟩,⟨Z2493,Z5333,Z2493,Z2493⟩,⟨Z3353,Z6338,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3594,(R Z6582 u95 95),(R u4 Z150 4)⟩,⟨(R u117 Z1069 117),Z4306,Z7290,(R u117 Z1069 117)⟩,⟨(R u120 Z2068 120),(R (R (R Z4937 u15 15) u79 79) u91 91),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u117 Z2740 117),(R Z5660 u103 103),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3803,Z6780,(R u4 Z339 4)⟩,⟨Z1317,(R Z4521 u103 103),(R Z7459 u95 95),Z1317⟩,⟨Z2241,(R Z5058 u91 91),Z2241,Z2241⟩,⟨(R u121 Z2932 121),Z5914,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4018 u78 78),Z6919,(R u68 Z586 68)⟩,⟨Z1519,(R (R (R Z4733 u15 15) u78 78) u79 79),(R (R Z7657 u88 88) u95 95),Z1519⟩,⟨Z2403,Z5203,Z2403,Z2403⟩,⟨(R Z3101 u128 128),(R Z6188 u88 88),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z885,Z4158,(R Z7086 u95 95),Z885⟩,⟨(R u68 Z1853 68),(R Z4825 u78 78),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5389,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3413,Z6384,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3671,Z6654,(R u68 Z167 68)⟩,⟨(R Z1124 u88 88),(R Z4350 u91 91),(R (R Z7334 u88 88) u95 95),(R Z1124 u88 88)⟩,⟨(R u121 Z2123 121),(R (R Z4967 u15 15) u79 79),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2761 53),(R Z5717 u103 103),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z387,Z3868,Z6802,Z387⟩,⟨Z1347,Z4596,Z7518,Z1347⟩,⟨(R u106 Z2280 106),Z5083,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u57 Z2948 57),Z6010,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4050 u15 15) u79 79),(R Z6971 u88 88),(R Z650 u78 78)⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),(R (R Z4753 u78 78) u91 91),Z7715,(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨(R Z2450 u79 79),Z5228,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R u64 Z3174 64),(R Z6246 u88 88),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z917,Z4185,Z7133,Z917⟩,⟨(R u117 Z1914 117),(R (R Z4858 u78 78) u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2623,(R Z5419 u91 91),Z2623,Z2623⟩,⟨Z3456,Z6424,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3531,(R Z6478 u88 88),(R u65 Z26 65)⟩,⟨(R u4 Z984 4),Z4232,(R Z7193 u95 95),(R u4 Z984 4)⟩,⟨Z1963,(R Z4896 u78 78),Z1963,Z1963⟩,⟨Z2694,(R Z5497 u91 91),Z2694,Z2694⟩⟩,⟨⟨(R u65 Z219 65),Z3729,Z6733,(R u65 Z219 65)⟩,⟨(R Z1181 u95 95),Z4398,Z7385,(R Z1181 u95 95)⟩,⟨(R u106 Z2186 106),(R (R (R Z5009 u15 15) u79 79) u103 103),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z5795,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u106 Z476 106),(R Z3930 u103 103),Z6844,(R u106 Z476 106)⟩,⟨Z1436,Z4650,Z7578,Z1436⟩,⟨Z2342,Z5133,Z2342,Z2342⟩,⟨(R u57 Z3010 57),Z6076,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z672,(R (R Z4104 u15 15) u79 79),Z7013,Z672⟩,⟨(R u106 Z1755 106),(R Z4779 u78 78),(R Z7782 u95 95),(R u106 Z1755 106)⟩,⟨(R u64 Z2470 64),(R Z5313 u91 91),(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨(R u64 (R (R Z3288 u32 32) u56 56) 64),Z6309,(R u64 (R (R Z3288 u32 32) u56 56) 64),(R u64 (R (R Z3288 u32 32) u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3574,Z6545,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1038 53),Z4266,Z7250,(R u53 Z1038 53)⟩,⟨Z1995,(R (R (R Z4922 u15 15) u79 79) u91 91),Z1995,Z1995⟩,⟨(R u53 Z2724 53),Z5559,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z280 u78 78),Z3780,Z6760,(R Z280 u78 78)⟩,⟨Z1288,Z4489,(R (R Z7425 u88 88) u95 95),Z1288⟩,⟨Z2222,(R (R Z5041 u15 15) u79 79),Z2222,Z2222⟩,⟨(R u57 Z2917 57),Z5838,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z3993 u78 78),Z6887,(R u4 Z555 4)⟩,⟨(R Z1497 u95 95),Z4698,(R Z7636 u88 88),(R Z1497 u95 95)⟩,⟨(R Z2374 u42 42),Z5173,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u64 Z3071 64),Z6142,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4128,Z7065,(R u1 Z814 1)⟩,⟨(R u4 Z1822 4),(R (R (R Z4802 u78 78) u91 91) u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2502,(R Z5352 u103 103),Z2502,Z2502⟩,⟨Z3372,Z6351,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3613,Z6606,(R u4 Z155 4)⟩,⟨Z1087,(R Z4314 u91 91),Z7297,Z1087⟩,⟨(R u120 Z2073 120),(R (R Z4949 u15 15) u79 79),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u117 Z2744 117),Z5680,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3809,(R Z6784 u95 95),(R u4 Z346 4)⟩,⟨Z1326,(R Z4530 u103 103),Z7479,Z1326⟩,⟨(R Z2263 u42 42),Z5065,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u121 Z2936 121),Z5966,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4025 u78 78),Z6929,(R u68 Z592 68)⟩,⟨(R u96 Z1530 96),(R (R (R Z4739 u15 15) u78 78) u79 79),(R Z7675 u88 88),(R u96 Z1530 96)⟩,⟨Z2409,(R Z5210 u91 91),Z2409,Z2409⟩,⟨Z3105,Z6202,Z3105,Z3105⟩⟩,⟨⟨Z890,Z4163,(R Z7108 u88 88),Z890⟩,⟨(R u68 Z1860 68),(R Z4843 u78 78),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2582,Z5395,Z2582,Z2582⟩,⟨Z3420,Z6394,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3680,Z6674,(R u68 Z171 68)⟩,⟨(R Z1128 u88 88),(R Z4361 u91 91),Z7343,(R Z1128 u88 88)⟩,⟨(R u106 Z2163 106),(R (R Z4974 u15 15) u79 79),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z5722 u103 103),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u1 Z402 1),Z3876,Z6814,(R u1 Z402 1)⟩,⟨Z1363,Z4614,Z7528,Z1363⟩,⟨Z2287,(R Z5093 u91 91),Z2287,Z2287⟩,⟨(R u57 Z2955 57),Z6020,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z656,(R (R Z4056 u15 15) u79 79),(R Z6976 u88 88),Z656⟩,⟨(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R Z4759 u78 78),Z7724,(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128)⟩,⟨Z2454,Z5234,Z2454,Z2454⟩,⟨(R Z3206 u128 128),(R Z6260 u95 95),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z938,Z4189,(R Z7141 u95 95),Z938⟩,⟨Z1929,(R Z4873 u78 78),Z1929,Z1929⟩,⟨Z2645,(R Z5425 u91 91),Z2645,Z2645⟩,⟨Z3472,Z6434,Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3493,(R Z6453 u88 88),(R u1 Z9 1)⟩,⟨(R Z964 u91 91),Z4198,Z7154,(R Z964 u91 91)⟩,⟨Z1939,(R Z4880 u78 78),Z1939,Z1939⟩,⟨Z2660,(R Z5446 u91 91),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z176 1),Z3689,Z6690,(R u1 Z176 1)⟩,⟨Z1137,Z4373,Z7354,Z1137⟩,⟨(R u106 Z2174 106),(R (R Z4993 u15 15) u79 79),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u117 Z2786 117),(R Z5729 u103 103),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3881,(R Z6825 u88 88),(R u65 Z424 65)⟩,⟨Z1397,Z4622,(R Z7536 u95 95),Z1397⟩,⟨Z2306,Z5103,Z2306,Z2306⟩,⟨(R u121 Z2977 121),Z6042,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z661,(R (R Z4066 u15 15) u79 79),Z6986,Z661⟩,⟨(R u65 Z1700 65),(R Z4766 u78 78),Z7745,(R u65 Z1700 65)⟩,⟨Z2459,Z5279,Z2459,Z2459⟩,⟨(R u64 Z3221 64),Z6278,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3540,(R Z6498 u95 95),(R u65 Z32 65)⟩,⟨(R u68 Z999 68),Z4245,Z7217,(R u68 Z999 68)⟩,⟨Z1971,(R (R Z4905 u15 15) u79 79),Z1971,Z1971⟩,⟨Z2701,Z5523,Z2701,Z2701⟩⟩,⟨⟨Z249,Z3737,Z6738,Z249⟩,⟨(R (R Z1208 u32 32) u56 56),Z4413,Z7395,(R (R Z1208 u32 32) u56 56)⟩,⟨Z2196,(R (R Z5026 u15 15) u79 79),Z2196,Z2196⟩,⟨(R u117 Z2847 117),Z5809,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z514 u15 15),(R Z3977 u78 78),(R Z6854 u95 95),(R Z514 u15 15)⟩,⟨Z1459,Z4666,Z7593,Z1459⟩,⟨Z2348,(R Z5141 u103 103),Z2348,Z2348⟩,⟨(R u57 Z3015 57),Z6092,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z771,(R (R Z4114 u15 15) u79 79),Z7043,Z771⟩,⟨Z1782,(R Z4785 u78 78),Z7797,Z1782⟩,⟨Z2481,(R Z5322 u91 91),Z2481,Z2481⟩,⟨Z3325,Z6318,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3582,Z6553,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1056 117),Z4286,(R Z7260 u95 95),(R u117 Z1056 117)⟩,⟨Z2032,(R (R Z4929 u15 15) u79 79),Z2032,Z2032⟩,⟨(R u53 Z2731 53),Z5571,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3787,(R Z6767 u88 88),(R Z328 u79 79)⟩,⟨Z1310,Z4505,Z7449,Z1310⟩,⟨Z2234,(R (R Z5048 u15 15) u79 79),Z2234,Z2234⟩,⟨(R u57 Z2925 57),Z5852,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4004 u78 78),Z6898,(R u4 Z564 4)⟩,⟨Z1506,Z4721,(R Z7648 u88 88),Z1506⟩,⟨Z2382,Z5186,Z2382,Z2382⟩,⟨Z3088,Z6162,Z3088,Z3088⟩⟩,⟨⟨(R u65 Z851 65),Z4135,(R Z7073 u95 95),(R u65 Z851 65)⟩,⟨(R u4 Z1833 4),(R (R Z4812 u78 78) u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5362,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3382,Z6364,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3637,Z6630,(R u68 Z160 68)⟩,⟨Z1100,(R Z4337 u91 91),Z7304,Z1100⟩,⟨(R u57 Z2100 57),(R (R (R (R Z4955 u15 15) u79 79) u91 91) u103 103),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2750 117),Z5686,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3837,Z6791,(R u68 Z361 68)⟩,⟨Z1336,(R Z4548 u103 103),Z7494,Z1336⟩,⟨(R Z2268 u42 42),(R Z5073 u91 91),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z2941 121),(R Z5982 u88 88),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z621 u15 15),(R Z4038 u78 78),Z6942,(R Z621 u15 15)⟩,⟨(R Z1551 u78 78),(R (R (R Z4745 u15 15) u78 78) u79 79),(R Z7699 u95 95),(R Z1551 u78 78)⟩,⟨(R Z2425 u15 15),(R Z5219 u91 91),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6218,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z905,Z4170,Z7118,Z905⟩,⟨Z1871,(R (R Z4850 u78 78) u103 103),Z1871,Z1871⟩,⟨Z2602,Z5406,Z2602,Z2602⟩,⟨Z3428,Z6409,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,(R (R Z6460 u88 88) u95 95),(R u1 Z18 1)⟩,⟨(R Z969 u91 91),Z4218,Z7163,(R Z969 u91 91)⟩,⟨Z1947,(R Z4884 u78 78),Z1947,Z1947⟩,⟨Z2668,(R Z5476 u91 91),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z206 65),Z3694,Z6716,(R u65 Z206 65)⟩,⟨Z1167,Z4386,Z7359,Z1167⟩,⟨(R u106 Z2178 106),(R (R Z4999 u15 15) u79 79),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2806,(R Z5736 u103 103),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z431 65),Z3885,Z6834,(R u65 Z431 65)⟩,⟨(R Z1415 u32 32),Z4628,Z7557,(R Z1415 u32 32)⟩,⟨Z2320,Z5108,Z2320,Z2320⟩,⟨(R u121 Z2981 121),(R Z6054 u88 88),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z665,(R (R (R Z4080 u15 15) u79 79) u103 103),Z6997,Z665⟩,⟨Z1735,(R Z4770 u78 78),Z7763,Z1735⟩,⟨Z2463,Z5296,Z2463,Z2463⟩,⟨(R (R Z3260 u95 95) u128 128),Z6294,(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3548,Z6514,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),Z4250,(R Z7235 u88 88),(R u68 Z1012 68)⟩,⟨Z1975,(R (R Z4913 u15 15) u79 79),Z1975,Z1975⟩,⟨Z2706,Z5531,Z2706,Z2706⟩⟩,⟨⟨Z258,Z3749,Z6744,Z258⟩,⟨(R u57 Z1248 57),Z4418,(R Z7402 u95 95),(R u57 Z1248 57)⟩,⟨Z2207,(R (R Z5033 u15 15) u79 79),Z2207,Z2207⟩,⟨(R (R u120 (R Z2907 u88 88) 120) u128 128),Z5821,(R (R u120 (R Z2907 u88 88) 120) u128 128),(R (R u120 (R Z2907 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z543 u91 91),(R Z3985 u78 78),Z6871,(R Z543 u91 91)⟩,⟨Z1471,Z4682,(R Z7600 u95 95),Z1471⟩,⟨Z2356,Z5158,Z2356,Z2356⟩,⟨(R u121 Z3036 121),Z6110,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R Z4118 u15 15) u79 79),Z7055,(R (R Z781 u15 15) u32 32)⟩,⟨Z1799,(R Z4792 u78 78),Z7819,Z1799⟩,⟨Z2487,(R Z5329 u103 103),Z2487,Z2487⟩,⟨Z3341,Z6332,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3589,(R Z6570 u95 95),(R u4 Z145 4)⟩,⟨(R u117 Z1064 117),Z4294,Z7274,(R u117 Z1064 117)⟩,⟨(R Z2055 u56 56),(R (R Z4934 u15 15) u79 79),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u117 Z2737 117),Z5586,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3797,Z6774,(R (R Z333 u79 79) u103 103)⟩,⟨Z1314,(R Z4517 u103 103),(R Z7456 u95 95),Z1314⟩,⟨Z2238,(R (R Z5055 u15 15) u79 79),Z2238,Z2238⟩,⟨(R u57 Z2929 57),Z5867,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4014 u78 78),Z6913,(R u68 Z580 68)⟩,⟨Z1510,Z4729,(R (R Z7654 u88 88) u95 95),Z1510⟩,⟨(R Z2398 u78 78),(R Z5193 u91 91),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3098,Z6182,Z3098,Z3098⟩⟩,⟨⟨Z877,Z4154,Z7079,Z877⟩,⟨(R u4 Z1838 4),(R Z4819 u78 78),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5371 u103 103),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3388,Z6374,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3644,Z6642,(R u68 Z164 68)⟩,⟨Z1119,(R Z4344 u91 91),Z7329,Z1119⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R (R Z4963 u15 15) u79 79) u91 91),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u53 Z2758 53),Z5696,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3860,(R Z6797 u95 95),(R u68 Z373 68)⟩,⟨Z1340,Z4590,(R Z7509 u88 88),Z1340⟩,⟨Z2276,Z5079,Z2276,Z2276⟩,⟨(R u121 Z2945 121),Z5998,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4045 u78 78),(R Z6962 u95 95),(R (R Z647 u78 78) u79 79)⟩,⟨Z1571,(R (R (R Z4750 u15 15) u78 78) u79 79),Z7712,Z1571⟩,⟨Z2439,(R Z5224 u103 103),Z2439,Z2439⟩,⟨Z3158,Z6234,Z3158,Z3158⟩⟩,⟨⟨Z914,Z4181,(R Z7128 u95 95),Z914⟩,⟨(R u117 Z1903 117),(R (R Z4854 u78 78) u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2610,Z5415,Z2610,Z2610⟩,⟨Z3451,(R Z6416 u95 95),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3524,(R Z6474 u88 88),(R u65 Z23 65)⟩,⟨(R u4 Z978 4),Z4228,Z7184,(R u4 Z978 4)⟩,⟨Z1954,(R Z4889 u78 78),Z1954,Z1954⟩,⟨Z2690,(R Z5488 u91 91),Z2690,Z2690⟩⟩,⟨⟨(R u65 Z213 65),Z3725,(R Z6722 u95 95),(R u65 Z213 65)⟩,⟨(R Z1178 u88 88),Z4393,Z7374,(R Z1178 u88 88)⟩,⟨(R u106 Z2183 106),(R (R (R Z5004 u15 15) u79 79) u103 103),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u53 Z2820 53),(R Z5752 u103 103),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z462 u42 42),Z3906,(R Z6839 u95 95),(R Z462 u42 42)⟩,⟨(R u96 Z1432 96),Z4646,(R Z7574 u88 88),(R u96 Z1432 96)⟩,⟨Z2325,Z5114,Z2325,Z2325⟩,⟨(R u57 Z3001 57),(R Z6068 u95 95),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z669,(R (R Z4096 u15 15) u79 79),(R Z7007 u95 95),Z669⟩,⟨(R u106 Z1746 106),(R Z4776 u78 78),(R Z7773 u95 95),(R u106 Z1746 106)⟩,⟨Z2467,Z5310,Z2467,Z2467⟩,⟨(R u64 Z3267 64),(R Z6304 u88 88),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3566,Z6537,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1030 53),Z4257,Z7244,(R u53 Z1030 53)⟩,⟨Z1986,(R (R Z4919 u15 15) u79 79),Z1986,Z1986⟩,⟨Z2716,Z5553,Z2716,Z2716⟩⟩,⟨⟨(R Z276 u78 78),Z3775,Z6751,(R Z276 u78 78)⟩,⟨(R u121 Z1279 121),Z4483,(R Z7414 u95 95),(R u121 Z1279 121)⟩,⟨Z2219,(R (R Z5037 u15 15) u79 79),Z2219,Z2219⟩,⟨(R (R u120 (R Z2911 u88 88) 120) u128 128),Z5827,(R (R u120 (R Z2911 u88 88) 120) u128 128),(R (R u120 (R Z2911 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z3989 u78 78) u91 91),Z6878,(R u4 Z548 4)⟩,⟨Z1481,Z4689,Z7615,Z1481⟩,⟨Z2363,Z5167,Z2363,Z2363⟩,⟨Z3052,Z6126,Z3052,Z3052⟩⟩,⟨⟨(R u96 Z803 96),Z4124,(R Z7059 u95 95),(R u96 Z803 96)⟩,⟨(R Z1816 u103 103),(R Z4798 u78 78),Z7844,(R Z1816 u103 103)⟩,⟨Z2495,Z5334,Z2495,Z2495⟩,⟨Z3355,Z6340,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3595,(R Z6584 u95 95),(R u4 Z151 4)⟩,⟨Z1070,Z4308,Z7294,Z1070⟩,⟨(R u120 Z2070 120),(R (R Z4938 u15 15) u79 79),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u117 Z2741 117),(R Z5661 u103 103),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3805,(R Z6781 u88 88),(R u4 Z340 4)⟩,⟨Z1320,(R Z4522 u103 103),Z7464,Z1320⟩,⟨Z2242,Z5059,Z2242,Z2242⟩,⟨(R u121 Z2933 121),Z5954,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4021 u78 78),Z6922,(R u68 Z587 68)⟩,⟨Z1520,(R (R (R Z4734 u15 15) u78 78) u79 79),(R (R Z7658 u88 88) u95 95),Z1520⟩,⟨Z2404,Z5206,Z2404,Z2404⟩,⟨Z3102,Z6190,Z3102,Z3102⟩⟩,⟨⟨Z887,Z4160,(R Z7098 u95 95),Z887⟩,⟨(R u68 Z1854 68),(R (R Z4838 u78 78) u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2560,Z5390,Z2560,Z2560⟩,⟨Z3415,Z6386,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3674,Z6658,(R u68 Z168 68)⟩,⟨(R Z1125 u88 88),(R Z4352 u91 91),(R Z7338 u88 88),(R Z1125 u88 88)⟩,⟨(R u121 Z2125 121),(R (R (R Z4968 u15 15) u79 79) u103 103),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2762 53),(R Z5718 u103 103),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3873,Z6803,(R u1 Z389 1)⟩,⟨Z1349,Z4598,(R Z7522 u95 95),Z1349⟩,⟨(R u106 Z2281 106),Z5086,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u57 Z2950 57),Z6014,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z653,(R (R Z4052 u15 15) u79 79),(R Z6972 u88 88),Z653⟩,⟨(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R Z4754 u78 78),Z7719,(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128)⟩,⟨(R (R Z2451 u79 79) u103 103),Z5229,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3183,Z6250,Z3183,Z3183⟩⟩,⟨⟨Z922,Z4186,(R Z7137 u95 95),Z922⟩,⟨(R u117 Z1917 117),(R Z4868 u78 78),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2634,(R Z5422 u91 91),Z2634,Z2634⟩,⟨Z3469,Z6426,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3533,(R Z6484 u88 88),(R u65 Z28 65)⟩,⟨(R u4 Z986 4),Z4234,Z7198,(R u4 Z986 4)⟩,⟨Z1965,(R Z4897 u78 78),Z1965,Z1965⟩,⟨(R u120 Z2697 120),(R Z5498 u91 91),(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨Z225,Z3730,Z6734,Z225⟩,⟨Z1185,Z4400,Z7388,Z1185⟩,⟨(R u106 Z2187 106),(R (R (R Z5010 u15 15) u79 79) u103 103),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z5796,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u106 Z482 106),Z3938,Z6845,(R u106 Z482 106)⟩,⟨(R u96 Z1438 96),Z4652,(R Z7579 u95 95),(R u96 Z1438 96)⟩,⟨Z2344,Z5135,Z2344,Z2344⟩,⟨(R u57 Z3011 57),Z6082,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z676,(R (R Z4109 u15 15) u79 79),Z7018,Z676⟩,⟨Z1761,(R Z4781 u78 78),(R Z7784 u95 95),Z1761⟩,⟨(R u64 Z2471 64),(R Z5315 u91 91),(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨(R u64 (R (R Z3290 u32 32) u56 56) 64),Z6310,(R u64 (R (R Z3290 u32 32) u56 56) 64),(R u64 (R (R Z3290 u32 32) u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3575,Z6546,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1041 53),Z4278,Z7252,(R u53 Z1041 53)⟩,⟨Z1998,(R (R Z4923 u15 15) u79 79),Z1998,Z1998⟩,⟨(R u53 Z2725 53),Z5560,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z281,Z3782,Z6761,Z281⟩,⟨Z1300,Z4490,(R Z7428 u88 88),Z1300⟩,⟨Z2224,(R (R Z5042 u15 15) u79 79),Z2224,Z2224⟩,⟨(R u57 Z2918 57),Z5841,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z3994 u78 78),Z6888,(R u4 Z557 4)⟩,⟨Z1498,Z4702,(R Z7637 u88 88),Z1498⟩,⟨(R u106 Z2375 106),Z5176,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3072,Z6146,Z3072,Z3072⟩⟩,⟨⟨(R u65 Z840 65),(R Z4130 u91 91),Z7069,(R u65 Z840 65)⟩,⟨(R u4 Z1825 4),(R (R Z4804 u78 78) u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2503 u128 128),Z5355,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3373,(R Z6354 u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3620,Z6610,(R u4 Z156 4)⟩,⟨Z1088,(R Z4316 u91 91),(R Z7298 u95 95),Z1088⟩,⟨(R u120 Z2076 120),(R (R Z4950 u15 15) u79 79),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u117 Z2745 117),Z5681,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3823,Z6787,(R u4 Z347 4)⟩,⟨Z1328,(R Z4541 u103 103),Z7483,Z1328⟩,⟨(R Z2264 u42 42),Z5066,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z2937 121),Z5970,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z599,(R Z4026 u78 78),Z6933,Z599⟩,⟨Z1531,(R (R (R (R Z4740 u15 15) u78 78) u79 79) u103 103),(R Z7682 u88 88),Z1531⟩,⟨Z2412,(R Z5213 u91 91),Z2412,Z2412⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6206,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z895,Z4164,(R (R Z7109 u88 88) u95 95),Z895⟩,⟨(R u68 Z1862 68),(R Z4844 u78 78),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2583,Z5396,Z2583,Z2583⟩,⟨Z3422,(R Z6402 u88 88),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3682,Z6676,(R u68 Z172 68)⟩,⟨Z1129,(R Z4362 u91 91),(R Z7344 u95 95),Z1129⟩,⟨(R u106 Z2164 106),(R (R Z4976 u15 15) u79 79),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z5723 u103 103),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u65 Z415 65),Z3877,Z6816,(R u65 Z415 65)⟩,⟨Z1364,Z4616,(R Z7531 u95 95),Z1364⟩,⟨Z2293,(R Z5094 u91 91),Z2293,Z2293⟩,⟨(R u121 Z2973 121),Z6022,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z657,(R (R Z4058 u15 15) u79 79),(R Z6978 u88 88),Z657⟩,⟨(R (R u96 (R Z1658 u88 88) 96) u128 128),(R Z4760 u78 78),Z7727,(R (R u96 (R Z1658 u88 88) 96) u128 128)⟩,⟨Z2455,Z5250,Z2455,Z2455⟩,⟨(R Z3207 u128 128),Z6262,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z940,Z4190,(R Z7142 u95 95),Z940⟩,⟨Z1931,(R Z4874 u78 78),Z1931,Z1931⟩,⟨Z2647,(R Z5428 u91 91),Z2647,Z2647⟩,⟨Z3475,Z6438,Z3475,Z3475⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3495,(R Z6454 u88 88),(R u1 Z12 1)⟩,⟨Z966,Z4200,Z7155,Z966⟩,⟨Z1942,(R Z4881 u78 78),Z1942,Z1942⟩,⟨Z2661,(R Z5452 u91 91),Z2661,Z2661⟩⟩,⟨⟨(R u1 Z180 1),Z3690,Z6694,(R u1 Z180 1)⟩,⟨Z1146,Z4374,Z7356,Z1146⟩,⟨(R u106 Z2175 106),(R (R Z4994 u15 15) u79 79),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u117 Z2787 117),(R Z5730 u103 103),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3882,(R Z6826 u88 88),(R u65 Z427 65)⟩,⟨Z1398,Z4624,(R Z7537 u95 95),Z1398⟩,⟨Z2316,(R Z5104 u103 103),Z2316,Z2316⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6046,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z662,(R (R Z4068 u15 15) u79 79),Z6988,Z662⟩,⟨Z1706,(R Z4767 u78 78),Z7749,Z1706⟩,⟨(R u64 Z2460 64),Z5284,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3237,Z6280,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3545,Z6502,(R u65 Z33 65)⟩,⟨(R u68 Z1004 68),Z4246,Z7224,(R u68 Z1004 68)⟩,⟨Z1972,(R (R (R Z4906 u15 15) u79 79) u91 91),Z1972,Z1972⟩,⟨(R u120 Z2703 120),Z5524,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨Z250,Z3738,(R Z6739 u95 95),Z250⟩,⟨Z1235,Z4414,Z7398,Z1235⟩,⟨Z2198,(R (R Z5027 u15 15) u79 79),Z2198,Z2198⟩,⟨(R u120 Z2891 120),Z5816,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R Z515 u15 15),(R Z3978 u78 78),Z6860,(R Z515 u15 15)⟩,⟨Z1461,Z4670,(R Z7597 u95 95),Z1461⟩,⟨Z2350,(R Z5143 u103 103),Z2350,Z2350⟩,⟨(R u121 Z3026 121),Z6094,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z773,(R (R Z4115 u15 15) u79 79),(R Z7044 u95 95),Z773⟩,⟨Z1787,(R Z4787 u78 78),Z7800,Z1787⟩,⟨Z2482,(R Z5325 u91 91),Z2482,Z2482⟩,⟨Z3331,Z6322,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3583,Z6554,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1058 117),Z4289,(R Z7261 u95 95),(R u117 Z1058 117)⟩,⟨Z2041,(R (R Z4930 u15 15) u79 79),Z2041,Z2041⟩,⟨(R u53 Z2732 53),Z5575,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3789,Z6768,(R (R Z329 u79 79) u103 103)⟩,⟨Z1311,Z4506,Z7450,Z1311⟩,⟨Z2235,(R (R Z5049 u15 15) u79 79),Z2235,Z2235⟩,⟨(R u57 Z2926 57),Z5855,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4005 u78 78) u103 103),Z6903,(R u4 Z566 4)⟩,⟨Z1507,Z4722,(R Z7649 u88 88),Z1507⟩,⟨(R u106 Z2385 106),Z5190,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3092,Z6170,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z854 65),Z4136,Z7076,(R u65 Z854 65)⟩,⟨(R u4 Z1834 4),(R Z4814 u78 78),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5364 u103 103),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3384,(R Z6366 u95 95),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3639,Z6634,(R u68 Z161 68)⟩,⟨Z1101,(R Z4338 u91 91),Z7316,Z1101⟩,⟨(R u57 Z2102 57),(R (R (R Z4958 u15 15) u79 79) u91 91),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2751 117),Z5687,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3840,Z6793,(R u68 Z365 68)⟩,⟨Z1337,(R Z4549 u103 103),Z7499,Z1337⟩,⟨(R u106 Z2269 106),Z5074,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 Z2942 121),Z5986,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z625 u15 15),(R Z4041 u78 78),Z6946,(R Z625 u15 15)⟩,⟨Z1564,(R (R (R Z4746 u15 15) u78 78) u79 79),(R Z7700 u95 95),Z1564⟩,⟨Z2428,(R Z5220 u91 91),Z2428,Z2428⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6222,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z908,Z4172,(R Z7119 u95 95),Z908⟩,⟨(R u53 Z1874 53),(R (R Z4851 u78 78) u103 103),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2607,Z5407,Z2607,Z2607⟩,⟨Z3430,Z6410,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,(R Z6462 u88 88),(R u65 Z20 65)⟩,⟨Z970,Z4220,Z7167,Z970⟩,⟨Z1948,(R Z4886 u78 78),Z1948,Z1948⟩,⟨Z2669,(R Z5480 u91 91),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z207 65),Z3696,Z6718,(R u65 Z207 65)⟩,⟨Z1174,Z4388,(R Z7366 u95 95),Z1174⟩,⟨(R u106 Z2179 106),(R (R Z5000 u15 15) u79 79),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u53 Z2817 53),(R Z5737 u103 103),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z436,Z3886,Z6835,Z436⟩,⟨(R Z1419 u32 32),Z4638,Z7561,(R Z1419 u32 32)⟩,⟨Z2321,Z5109,Z2321,Z2321⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6058,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z666,(R (R Z4085 u15 15) u79 79),(R Z7004 u95 95),Z666⟩,⟨(R Z1736 u42 42),(R Z4772 u78 78),Z7766,(R Z1736 u42 42)⟩,⟨(R u64 Z2464 64),Z5297,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨(R (R Z3261 u95 95) u128 128),Z6296,(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3550,Z6518,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1016 68),Z4252,Z7238,(R u68 Z1016 68)⟩,⟨Z1976,(R (R Z4914 u15 15) u79 79),Z1976,Z1976⟩,⟨Z2707,(R Z5536 u103 103),Z2707,Z2707⟩⟩,⟨⟨Z264,Z3754,Z6745,Z264⟩,⟨(R u121 Z1268 121),Z4478,Z7407,(R u121 Z1268 121)⟩,⟨Z2210,(R (R Z5034 u15 15) u79 79),Z2210,Z2210⟩,⟨(R u120 (R Z2908 u88 88) 120),Z5822,(R u120 (R Z2908 u88 88) 120),(R u120 (R Z2908 u88 88) 120)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z3986 u78 78),Z6874,(R (R Z544 u79 79) u91 91)⟩,⟨Z1472,Z4685,(R Z7601 u95 95),Z1472⟩,⟨Z2357,Z5163,Z2357,Z2357⟩,⟨(R u121 Z3037 121),Z6114,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R (R Z4119 u15 15) u79 79),(R Z7056 u88 88),(R (R Z782 u15 15) u32 32)⟩,⟨(R Z1813 u103 103),(R Z4793 u78 78),Z7827,(R Z1813 u103 103)⟩,⟨Z2489,Z5331,Z2489,Z2489⟩,⟨Z3351,Z6334,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3591,(R Z6576 u95 95),(R u4 Z148 4)⟩,⟨(R u117 Z1065 117),Z4302,Z7275,(R u117 Z1065 117)⟩,⟨(R Z2056 u56 56),(R (R Z4935 u15 15) u79 79),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u117 Z2738 117),(R Z5655 u103 103),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z334,Z3799,Z6775,Z334⟩,⟨Z1315,(R Z4518 u103 103),(R Z7457 u95 95),Z1315⟩,⟨Z2239,(R (R Z5056 u15 15) u79 79),Z2239,Z2239⟩,⟨(R u121 Z2930 121),Z5868,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4016 u78 78),Z6914,(R u68 Z581 68)⟩,⟨Z1517,Z4730,(R (R Z7655 u88 88) u95 95),Z1517⟩,⟨Z2401,Z5194,Z2401,Z2401⟩,⟨(R Z3099 u128 128),Z6184,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z879,Z4156,Z7082,Z879⟩,⟨(R u68 Z1848 68),(R Z4823 u78 78),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5383,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3390,Z6378,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3647,Z6644,(R u68 Z165 68)⟩,⟨Z1120,(R Z4346 u91 91),(R Z7332 u88 88),Z1120⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R (R Z4964 u15 15) u79 79) u91 91),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u53 Z2759 53),Z5697,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3861,Z6798,(R u68 Z378 68)⟩,⟨Z1344,Z4592,Z7512,Z1344⟩,⟨Z2278,Z5080,Z2278,Z2278⟩,⟨Z2946,Z6002,Z2946,Z2946⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4046 u78 78),Z6967,(R (R Z648 u78 78) u79 79)⟩,⟨(R (R Z1576 u15 15) u32 32),(R Z4751 u78 78),Z7713,(R (R Z1576 u15 15) u32 32)⟩,⟨(R Z2448 u103 103),Z5226,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨(R u64 Z3170 64),Z6238,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z915,Z4182,Z7131,Z915⟩,⟨(R u117 Z1905 117),(R (R Z4856 u78 78) u103 103),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2611,Z5416,Z2611,Z2611⟩,⟨Z3454,Z6418,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3527,(R Z6476 u88 88),(R u65 Z24 65)⟩,⟨(R u4 Z980 4),Z4229,Z7185,(R u4 Z980 4)⟩,⟨Z1961,(R Z4892 u78 78),Z1961,Z1961⟩,⟨(R Z2692 u56 56),(R Z5492 u91 91),(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u65 Z214 65),Z3726,Z6727,(R u65 Z214 65)⟩,⟨(R (R Z1179 u88 88) u95 95),Z4394,Z7379,(R (R Z1179 u88 88) u95 95)⟩,⟨(R u106 Z2184 106),(R (R (R Z5005 u15 15) u79 79) u103 103),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u53 Z2821 53),Z5789,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z464 u42 42),(R Z3914 u91 91),Z6842,(R Z464 u42 42)⟩,⟨(R u96 Z1433 96),Z4648,(R Z7575 u88 88),(R u96 Z1433 96)⟩,⟨Z2334,(R Z5127 u103 103),Z2334,Z2334⟩,⟨(R u57 Z3002 57),Z6070,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z670,(R (R Z4097 u15 15) u79 79),Z7009,Z670⟩,⟨(R u106 Z1749 106),(R Z4777 u78 78),(R Z7776 u95 95),(R u106 Z1749 106)⟩,⟨(R u64 Z2468 64),Z5311,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨(R u64 Z3270 64),Z6305,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3568,Z6538,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1032 53),Z4258,Z7245,(R u53 Z1032 53)⟩,⟨Z1988,(R (R Z4920 u15 15) u79 79),Z1988,Z1988⟩,⟨(R u53 Z2722 53),Z5557,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z277,Z3776,Z6754,Z277⟩,⟨(R u121 Z1280 121),Z4485,Z7419,(R u121 Z1280 121)⟩,⟨Z2220,(R (R Z5039 u15 15) u79 79),Z2220,Z2220⟩,⟨(R u57 Z2914 57),Z5831,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z3990 u78 78) u91 91),Z6879,(R u4 Z551 4)⟩,⟨(R Z1495 u95 95),Z4690,(R (R Z7634 u88 88) u95 95),(R Z1495 u95 95)⟩,⟨Z2364,Z5170,Z2364,Z2364⟩,⟨(R u64 Z3069 64),Z6129,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u96 Z804 96),Z4125,Z7063,(R u96 Z804 96)⟩,⟨(R Z1817 u103 103),(R (R Z4799 u78 78) u91 91),Z7849,(R Z1817 u103 103)⟩,⟨Z2498,Z5338,Z2498,Z2498⟩,⟨Z3357,Z6342,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3596,(R Z6594 u95 95),(R u4 Z152 4)⟩,⟨Z1076,Z4309,(R Z7295 u88 88),Z1076⟩,⟨Z2071,(R (R Z4943 u15 15) u79 79),Z2071,Z2071⟩,⟨(R u117 Z2742 117),Z5673,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3806,Z6782,(R u4 Z341 4)⟩,⟨Z1322,(R Z4525 u103 103),Z7474,Z1322⟩,⟨Z2248,Z5061,Z2248,Z2248⟩,⟨(R u121 Z2934 121),Z5958,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4022 u78 78),(R Z6923 u95 95),(R u68 Z589 68)⟩,⟨(R u96 Z1527 96),(R (R (R Z4735 u15 15) u78 78) u79 79),(R Z7667 u88 88),(R u96 Z1527 96)⟩,⟨Z2406,Z5207,Z2406,Z2406⟩,⟨(R Z3103 u128 128),Z6193,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z888,Z4161,Z7099,Z888⟩,⟨(R u68 Z1857 68),(R Z4841 u78 78),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2576,Z5391,Z2576,Z2576⟩,⟨Z3417,Z6390,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3675,Z6662,(R u68 Z169 68)⟩,⟨(R Z1126 u88 88),(R Z4357 u91 91),(R Z7339 u88 88),(R Z1126 u88 88)⟩,⟨(R u121 Z2126 121),(R (R Z4971 u15 15) u79 79),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2763 53),(R Z5719 u103 103),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3874,Z6808,(R u1 Z392 1)⟩,⟨Z1352,Z4610,Z7525,Z1352⟩,⟨(R u106 Z2284 106),Z5087,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u57 Z2951 57),Z6016,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z654,(R (R Z4053 u15 15) u79 79),(R (R Z6973 u88 88) u95 95),Z654⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z4756 u78 78),Z7720,(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R (R Z2452 u79 79) u103 103),Z5232,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3203,Z6253,Z3203,Z3203⟩⟩,⟨⟨Z926,Z4187,(R Z7138 u95 95),Z926⟩,⟨(R Z1919 u103 103),(R Z4869 u78 78),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2635,(R Z5423 u91 91),Z2635,Z2635⟩,⟨Z3470,Z6430,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3534,(R Z6486 u88 88),(R u65 Z29 65)⟩,⟨(R u4 Z987 4),Z4236,Z7205,(R u4 Z987 4)⟩,⟨Z1966,(R Z4902 u78 78),Z1966,Z1966⟩,⟨(R u120 Z2698 120),(R Z5502 u91 91),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z228,Z3732,Z6735,Z228⟩,⟨(R Z1203 u32 32),Z4402,Z7389,(R Z1203 u32 32)⟩,⟨(R u106 Z2188 106),(R (R (R Z5011 u15 15) u79 79) u103 103),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z5797,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R Z487 u78 78),Z3970,(R Z6848 u95 95),(R Z487 u78 78)⟩,⟨(R u96 Z1439 96),Z4654,Z7580,(R u96 Z1439 96)⟩,⟨Z2345,Z5136,Z2345,Z2345⟩,⟨(R u57 Z3012 57),Z6084,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z677,(R (R Z4111 u15 15) u79 79),Z7019,Z677⟩,⟨Z1765,(R Z4782 u78 78),(R Z7788 u95 95),Z1765⟩,⟨Z2472,(R Z5318 u91 91),Z2472,Z2472⟩,⟨Z3317,Z6312,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3577,Z6549,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1043 53),Z4281,Z7254,(R u53 Z1043 53)⟩,⟨Z2001,(R (R Z4925 u15 15) u79 79),Z2001,Z2001⟩,⟨(R u53 Z2726 53),Z5565,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3783,Z6764,(R Z302 u15 15)⟩,⟨Z1302,Z4494,(R Z7430 u88 88),Z1302⟩,⟨Z2225,(R (R Z5044 u15 15) u79 79),Z2225,Z2225⟩,⟨(R u57 Z2920 57),Z5842,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z3996 u78 78),Z6891,(R u4 Z560 4)⟩,⟨(R Z1499 u95 95),Z4704,(R Z7639 u88 88),(R Z1499 u95 95)⟩,⟨Z2376,Z5177,Z2376,Z2376⟩,⟨Z3076,Z6150,Z3076,Z3076⟩⟩,⟨⟨(R u65 Z843 65),(R Z4132 u91 91),(R Z7070 u88 88),(R u65 Z843 65)⟩,⟨(R u4 Z1827 4),(R (R Z4805 u78 78) u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2504 u128 128),Z5356,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3375,Z6358,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3632,Z6614,(R u4 Z157 4)⟩,⟨Z1090,(R Z4322 u91 91),Z7301,Z1090⟩,⟨(R Z2078 u103 103),(R (R Z4951 u15 15) u79 79),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u117 Z2747 117),Z5682,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3830,Z6788,(R u4 Z351 4)⟩,⟨Z1329,(R Z4542 u103 103),Z7490,Z1329⟩,⟨(R Z2265 u42 42),Z5068,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u121 Z2938 121),Z5972,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z606,(R Z4030 u78 78),(R Z6934 u88 88),Z606⟩,⟨(R u96 Z1537 96),(R (R (R Z4742 u15 15) u78 78) u79 79),(R Z7688 u95 95),(R u96 Z1537 96)⟩,⟨Z2413,(R Z5215 u91 91),Z2413,Z2413⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6208,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z897,Z4165,(R Z7113 u88 88),Z897⟩,⟨(R u68 Z1863 68),(R Z4846 u78 78),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2585,Z5398,Z2585,Z2585⟩,⟨Z3424,(R Z6404 u88 88),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3683,Z6678,(R u68 Z173 68)⟩,⟨Z1132,(R Z4364 u91 91),Z7349,Z1132⟩,⟨(R u106 Z2166 106),(R (R Z4977 u15 15) u79 79),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z5724 u103 103),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u65 Z418 65),Z3878,(R Z6819 u88 88),(R u65 Z418 65)⟩,⟨Z1367,Z4618,(R Z7532 u95 95),Z1367⟩,⟨Z2295,(R Z5095 u91 91),Z2295,Z2295⟩,⟨(R u121 Z2974 121),Z6030,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z658,(R (R (R Z4061 u15 15) u79 79) u91 91),(R Z6979 u88 88),Z658⟩,⟨(R u1 Z1663 1),(R Z4761 u78 78),(R Z7734 u95 95),(R u1 Z1663 1)⟩,⟨Z2456,Z5256,Z2456,Z2456⟩,⟨Z3209,Z6266,Z3209,Z3209⟩⟩,⟨⟨Z941,(R Z4194 u91 91),(R Z7143 u95 95),Z941⟩,⟨Z1933,(R Z4875 u78 78),Z1933,Z1933⟩,⟨Z2648,(R Z5429 u91 91),Z2648,Z2648⟩,⟨Z3488,Z6440,Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36137 ok36137)
