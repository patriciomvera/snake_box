import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s29283 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 11543814264) (lf 990896377935134782) (lf 155653)) (node (lf 12013838499) (lf 12080578614) (lf 12013838499) (lf 12013838499)) (node (lf 13893198019) (lf 1022407286104293408) (lf 13893198019) (lf 13893198019)) (node (lf 17114734831) (lf 8117288049742616723476) (lf 17114734831) (lf 17114734831))) (node (node (lf 11476770955) (lf 139647037456468) (lf 11476770955) (lf 11476770955)) (node (lf 97318390243469) (lf 138553766740022) (lf 97318390243469) (lf 97318390243469)) (node (lf 132505178579145) (lf 5903597691702104670220) (lf 132505178579145) (lf 132505178579145)) (node (lf 7986798647) (lf 1153012774138593302) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161207443) (lf 1080966175754420254) (lf 14161207443) (lf 14161207443)) (node (lf 828761849185206420) (lf 1135032464113958988) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 2072797) (lf 7674674273965792755724) (lf 2072797) (lf 2072797)) (node (lf 3260709) (lf 1153012774809681952) (lf 3260709) (lf 3260709))) (node (node (lf 6241345557) (lf 927853684967718988) (lf 6241345557) (lf 6241345557)) (node (lf 13356277955) (lf 1135039062928654438) (lf 13356277955) (lf 13356277955)) (node (lf 9076870067985174806694) (lf 8560009904213916385294) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539303) (lf 140748629196838) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1335443) (lf 12483338294) (lf 1153049061109858372) (lf 1335443)) (node (lf 8412526037914533249156) (lf 1080977172347093070) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 112713566560397) (lf 1022413883576811558) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507191877809) (lf 8560117993903508357140) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 918828891648401540) (lf 138553901244518) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 91277957943849737030778894) (lf 113262180597838) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 48933972254741) (lf 7231790286609372577804) (lf 48933972254741) (lf 48933972254741)) (node (lf 140754468831452) (lf 1153025968278323222) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 84023517438318590189256710) (lf 1144001175227105310) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8120639543) (lf 963883578008715342) (lf 8120639543) (lf 8120639543)) (node (lf 17248755921) (lf 1153030365653811212) (lf 17248755921) (lf 17248755921)) (node (lf 3440961) (lf 1153022670414479392) (lf 3440961) (lf 3440961))) (node (node (lf 18144022454287) (lf 1080990365949755494) (lf 18144022454287) (lf 18144022454287)) (node (lf 1026930679425286276) (lf 1022413881831981068) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789404841) (lf 8117396132835138928654) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375481) (lf 8560172052492199690288) (lf 3375481) (lf 3375481)))) (node (node (node (lf 581639) (lf 131953878499335) (lf 8560280156475442823248) (lf 581639)) (node (lf 1384489) (lf 125356406145124) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 1022421581366280248) (lf 1695823) (lf 1695823)) (node (lf 9445818463007429755056) (lf 8560262109091584475156) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1187857) (lf 94568603631646) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715651726) (lf 1035945574522470486) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311441649815) (lf 5903651734897633214476) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204243271870) (lf 7010483408616565243930) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 2214797333) (lf 95669054783534) (lf 2214797333) (lf 2214797333)) (node (lf 1564735) (lf 1080989262411497556) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 7010429358823966933006) (lf 1876069) (lf 1876069)) (node (lf 3490125) (lf 936836689732173856) (lf 3490125) (lf 3490125))) (node (node (lf 52228882882575) (lf 1144009971319881774) (lf 52228882882575) (lf 52228882882575)) (node (lf 8486430125394151096454) (lf 1022413881966198798) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958091) (lf 1153040261392826382) (lf 1958091) (lf 1958091)) (node (lf 131950321729543) (lf 855785090578890808) (lf 131950321729543) (lf 131950321729543)))) (node (node (node (lf 1187973) (lf 963883579015348302) (lf 1187973) (lf 1187973)) (node (lf 15637749925) (lf 927853678659469366) (lf 15637749925) (lf 15637749925)) (node (lf 1071971074416656582) (lf 1044959921408114758) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8121131109) (lf 1153006177068728342) (lf 8121131109) (lf 8121131109))) (node (node (lf 11879456909) (lf 1080962877219536926) (lf 11879456909) (lf 11879456909)) (node (lf 1080961229026328744) (lf 139650460008568) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12691900403601495359512) (lf 8560009903114404757516) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3244301) (lf 1153022670011826202) (lf 3244301) (lf 3244301))) (node (node (lf 7969822190145161576596) (lf 12483657782) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 139650796044462) (lf 1135032464785047638) (lf 139650796044462) (lf 139650796044462)) (node (lf 8707908163813707907236) (lf 1153003977508569102) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3277145) (lf 8117360117232259432486) (lf 3277145) (lf 3277145))) (node (node (lf 855771900802187414) (lf 8855464071760653877294) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 14027399367) (lf 1022435872601735188) (lf 14027399367) (lf 14027399367)) (node (lf 15906676909) (lf 8559964871516177481748) (lf 15906676909) (lf 15906676909)) (node (lf 1144001175697211422) (lf 972878680890736696) (lf 1144001175697211422) (lf 1144001175697211422))))) (node (node (node (node (lf 548875) (lf 102266258702343) (lf 1153030369411907652) (lf 548875)) (node (lf 1351717) (lf 113262181384270) (lf 1351717) (lf 1351717)) (node (lf 1663115) (lf 1022421579755667488) (lf 1663115) (lf 1663115)) (node (lf 16040911055) (lf 6789149498030877360148) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624270987) (lf 1080981567239487574) (lf 13624270987) (lf 13624270987)) (node (lf 792728653582860428) (lf 138554572144694) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16174948497) (lf 7231763265011608305676) (lf 16174948497) (lf 16174948497)) (node (lf 16577781975) (lf 792716004097916950) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220629) (lf 918821193455861790) (lf 1220629) (lf 1220629)) (node (lf 1098977826827436180) (lf 1080976068808933452) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52232641437727) (lf 8560117989505461846028) (lf 52232641437727) (lf 52232641437727)) (node (lf 3309863) (lf 7674638256163890004000) (lf 3309863) (lf 3309863))) (node (node (lf 2214764557) (lf 138552156717132) (lf 2214764557) (lf 2214764557)) (node (lf 14161600707) (lf 1144052859253276774) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642343) (lf 7010510423617259749390) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506539) (lf 7969822198936891752496) (lf 3506539) (lf 3506539)))) (node (node (node (lf 106501) (lf 131948911968263) (lf 972886377472131142) (lf 106501)) (node (lf 56628540203047) (lf 125356405981268) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912724033677) (lf 1022431475763118118) (lf 114912724033677) (lf 114912724033677)) (node (lf 141303419347153) (lf 855765299369590804) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 81604190059559036492267526) (lf 138554572333168) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015240155303) (lf 1080977172749746254) (lf 105015240155303) (lf 105015240155303)) (node (lf 102762974726246480931749908) (lf 666609716973174796) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 14093884496544902529086) (lf 8117504223624242528278) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 118208171548823) (lf 1135024764445442078) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416614568) (lf 1135033563759820878) (lf 12416614568) (lf 12416614568)) (node (lf 140752254075088) (lf 8117540246923703418892) (lf 140752254075088) (lf 140752254075088)) (node (lf 3227973) (lf 855771896439357472) (lf 3227973) (lf 3227973))) (node (node (lf 34636831121431) (lf 1144046258291196016) (lf 34636831121431) (lf 34636831121431)) (node (lf 56630687948871) (lf 1022425976460066828) (lf 56630687948871) (lf 56630687948871)) (node (lf 8855486620552901755048) (lf 8117423154432903200782) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3473785) (lf 8117504237917893689392) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1630343) (lf 16912957447) (lf 990910671586295896) (lf 1630343)) (node (lf 7046766631) (lf 138553901613158) (lf 7046766631) (lf 7046766631)) (node (lf 52232104501263) (lf 1022424880303865918) (lf 52232104501263) (lf 52232104501263)) (node (lf 2023669) (lf 1153042460818767892) (lf 2023669) (lf 2023669))) (node (node (lf 5435957263) (lf 1026915283644481566) (lf 5435957263) (lf 5435957263)) (node (lf 7583703087) (lf 1035953271103864932) (lf 7583703087) (lf 7583703087)) (node (lf 1108004270019068102) (lf 8117261023746805940236) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 17249050865) (lf 720660609083113498) (lf 17249050865) (lf 17249050865))) (node (node (lf 5972959257) (lf 95669055029294) (lf 5972959257) (lf 5972959257)) (node (lf 4228243487) (lf 1080990361923141716) (lf 4228243487) (lf 4228243487)) (node (lf 107598678076771388835266596) (lf 666610816484802574) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457359) (lf 1153040262600785952) (lf 3457359) (lf 3457359))) (node (node (lf 86441664369572614550798350) (lf 1144016571611463726) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1646665) (lf 1022425976594284558) (lf 1646665) (lf 1646665)) (node (lf 1663147) (lf 1044913185855619086) (lf 1663147) (lf 1663147)) (node (lf 98966650806302) (lf 7969876246530466807864) (lf 98966650806302) (lf 98966650806302)))) (node (node (node (lf 1253521) (lf 113257751363589) (lf 1253521) (lf 1253521)) (node (lf 1400875) (lf 1144026463994478646) (lf 1400875) (lf 1400875)) (node (lf 1071971074416623758) (lf 1044959922079203408) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16980549813) (lf 7231844335302459260950) (lf 16980549813) (lf 16980549813))) (node (node (lf 14027202705) (lf 102265185026078) (lf 14027202705) (lf 14027202705)) (node (lf 3691405347) (lf 963882476215369804) (lf 3691405347) (lf 3691405347)) (node (lf 119311374549144) (lf 7969741114352389636108) (lf 119311374549144) (lf 119311374549144)) (node (lf 3195157) (lf 936833391197290522) (lf 3195157) (lf 3195157))) (node (node (lf 102815008776331) (lf 131952938975286) (lf 102815008776331) (lf 102815008776331)) (node (lf 516153) (lf 1135039061854912598) (lf 516153) (lf 516153)) (node (lf 57731273252903) (lf 8117261024846317568014) (lf 57731273252903) (lf 57731273252903)) (node (lf 3318163) (lf 7010591501604692099110) (lf 3318163) (lf 3318163))) (node (node (lf 1318945) (lf 1035923579860729902) (lf 1318945) (lf 1318945)) (node (lf 14564270277) (lf 1022408384944848918) (lf 14564270277) (lf 14564270277)) (node (lf 9298240007367613317292) (lf 6789095454835348815892) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 112161729847372) (lf 140749837156408) (lf 112161729847372) (lf 112161729847372))))) (node (node (node (node (lf 1204357) (lf 1144009971924451374) (lf 1153035866970128452) (lf 1204357)) (node (lf 99517413499043) (lf 131953879056496) (lf 99517413499043) (lf 99517413499043)) (node (lf 51132727140365) (lf 1022435873407041568) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040714415) (lf 8117360107336654782484) (lf 16040714415) (lf 16040714415))) (node (node (lf 1155085) (lf 138552827502678) (lf 1155085) (lf 1155085)) (node (lf 1062944631225090188) (lf 139654889193526) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1761491) (lf 8117206980551277395980) (lf 1761491) (lf 1761491)) (node (lf 13872496543863466164280) (lf 7674674279463350894614) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 810731505810817156) (lf 927828392710619166) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638441930775) (lf 963883575726997582) (lf 34638441930775) (lf 34638441930775)) (node (lf 1576329145188270110) (lf 855760901323079692) (lf 1576329145188270110) (lf 1576329145188270110)) (node (lf 3309873) (lf 8560081971703559094304) (lf 3309873) (lf 3309873))) (node (node (lf 6241394701) (lf 16912842836) (lf 6241394701) (lf 6241394701)) (node (lf 55531042086981) (lf 139654889193592) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642341) (lf 7674638246268285353998) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408241) (lf 1153022671488221232) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1155205) (lf 139647037456438) (lf 1153042464174211142) (lf 1155205)) (node (lf 96218610196643) (lf 139650057355348) (lf 96218610196643) (lf 96218610196643)) (node (lf 130305886822541) (lf 1022418282294476848) (lf 130305886822541) (lf 130305886822541)) (node (lf 141303419314353) (lf 1153029266679037972) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 113811198713999) (lf 16912416773) (lf 113811198713999) (lf 113811198713999)) (node (lf 131403519221903) (lf 117660227125332) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232775720983) (lf 7010438364923710062604) (lf 52232775720983) (lf 52232775720983)) (node (lf 141304358953199) (lf 972859989193064470) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 963853893275631750) (lf 1035914783767707678) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101716906541208) (lf 1144052857642664014) (lf 101716906541208) (lf 101716906541208)) (node (lf 140751985574048) (lf 1153042460281896972) (lf 140751985574048) (lf 140751985574048)) (node (lf 3211591) (lf 8117450185926272122912) (lf 3211591) (lf 3211591))) (node (node (lf 52231030448159) (lf 102266662404142) (lf 52231030448159) (lf 52231030448159)) (node (lf 118210990497987) (lf 124803965763596) (lf 118210990497987) (lf 118210990497987)) (node (lf 909421) (lf 882783598598979598) (lf 909421) (lf 909421)) (node (lf 3416479) (lf 8117540266714912718896) (lf 3416479) (lf 3416479)))) (node (node (node (lf 335889) (lf 963882479503720524) (lf 1153049062452035672) (lf 335889)) (node (lf 7046832169) (lf 16912908408) (lf 7046832169) (lf 7046832169)) (node (lf 100949364644900102929465358) (lf 1022435875822960708) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2023651) (lf 6493947550754970746902) (lf 2023651) (lf 2023651))) (node (node (lf 3288604689) (lf 810743601041883166) (lf 3288604689) (lf 3288604689)) (node (lf 97318524526761) (lf 1080990366889279590) (lf 97318524526761) (lf 97318524526761)) (node (lf 1108004270018969750) (lf 6493974566855176880140) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3383707) (lf 1153012774407028762) (lf 3383707) (lf 3383707))) (node (node (lf 12416393367) (lf 12081004598) (lf 12416393367) (lf 12416393367)) (node (lf 69823216672815) (lf 131949449314388) (lf 69823216672815) (lf 69823216672815)) (node (lf 134705812644005) (lf 6493929531958414721038) (lf 134705812644005) (lf 134705812644005)) (node (lf 3342673) (lf 1044923081460269088) (lf 3342673) (lf 3342673))) (node (node (lf 88521357582479) (lf 8855364992568851546158) (lf 88521357582479) (lf 88521357582479)) (node (lf 7047028807) (lf 1044959917650018318) (lf 7047028807) (lf 7047028807)) (node (lf 7584194637) (lf 5903633724897170210836) (lf 7584194637) (lf 7584194637)) (node (lf 86870344761374) (lf 7674737348549831868472) (lf 86870344761374) (lf 86870344761374)))) (node (node (node (lf 1646745) (lf 117656670355540) (lf 1646745) (lf 1646745)) (node (lf 11611234443) (lf 1144027563506122806) (lf 11611234443) (lf 11611234443)) (node (lf 12396576851988690042896) (lf 1044959922616074328) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523817079) (lf 8117288050842128351254) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812111379) (lf 963857187447685150) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 138552155996236) (lf 12550824099) (lf 12550824099)) (node (lf 14765670602) (lf 7231916387398939181068) (lf 14765670602) (lf 14765670602)) (node (lf 3211543) (lf 990876586725834778) (lf 3211543) (lf 3211543))) (node (node (lf 12550627467) (lf 112162669690956) (lf 12550627467) (lf 12550627467)) (node (lf 4228325409) (lf 1135033565236215908) (lf 4228325409) (lf 4228325409)) (node (lf 135805324288199) (lf 6125039686479826386958) (lf 135805324288199) (lf 135805324288199)) (node (lf 3391845) (lf 8560118003799113007142) (lf 3391845) (lf 3391845))) (node (node (lf 10805829777) (lf 138550143025198) (lf 10805829777) (lf 10805829777)) (node (lf 15638143177) (lf 1022431474689376278) (lf 15638143177) (lf 15638143177)) (node (lf 7584210991) (lf 693635712783958036) (lf 7584210991) (lf 7584210991)) (node (lf 117659288002646) (lf 1153029269497610302) (lf 117659288002646) (lf 117659288002646))))) (node (node (node (node (lf 1597575) (lf 12080685176) (lf 990899676470018116) (lf 1597575)) (node (lf 125906229469349) (lf 112162266316876) (lf 125906229469349) (lf 125906229469349)) (node (lf 100344827939109294114947084) (lf 140752723378208) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13577312605488510992432) (lf 7231952420594004721684) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 112711552868493) (lf 1080989262411497479) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941189316623) (lf 1035940076964331596) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728659) (lf 5903624713299868942348) (lf 1728659) (lf 1728659)) (node (lf 1040507) (lf 1153022669743390742) (lf 1040507) (lf 1040507))) (node (node (lf 98966248267908) (lf 1035914782559600670) (lf 98966248267908) (lf 98966248267908)) (node (lf 93696104730989123407855638) (lf 1144027563506171982) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832836769) (lf 882782499087351820) (lf 14832836769) (lf 14832836769)) (node (lf 3178809) (lf 7969822190140798730272) (lf 3178809) (lf 3178809))) (node (node (lf 761877) (lf 117659287879766) (lf 761877) (lf 761877)) (node (lf 125907840311491) (lf 1022401787203895308) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642313) (lf 1153018271159943182) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506545) (lf 8560145030894435418160) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1105927) (lf 117660227510358) (lf 972891875030270032) (lf 1105927)) (node (lf 8486285992611741450374) (lf 138552827871318) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8707800064226900869260) (lf 1022435874480783408) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9445818464107210014896) (lf 936830092662407188) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 7600770206283894702214) (lf 139654889250942) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 131403384938639) (lf 12483231828) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511432038939215151126) (lf 8117243009348296425484) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140754603131118) (lf 140747555454998) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 1677910037) (lf 1135039058096816158) (lf 1677910037) (lf 1677910037)) (node (lf 104466155454618) (lf 117655797940308) (lf 104466155454618) (lf 104466155454618)) (node (lf 1876195) (lf 5682263785514463297550) (lf 1876195) (lf 1876195)) (node (lf 3375437) (lf 891800693458386976) (lf 3375437) (lf 3375437))) (node (node (lf 34636696870927) (lf 95663149203502) (lf 34636696870927) (lf 34636696870927)) (node (lf 127007486173379) (lf 1022399588314824718) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941731) (lf 8117504219226196017166) (lf 1941731) (lf 1941731)) (node (lf 3441023) (lf 140749300285488) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1187975) (lf 138552156414028) (lf 140753058463838) (lf 1187975)) (node (lf 12416524455) (lf 117660227125302) (lf 12416524455) (lf 12416524455)) (node (lf 131405666967751) (lf 140752723673156) (lf 131405666967751) (lf 131405666967751)) (node (lf 1859763) (lf 7969687076654419230742) (lf 1859763) (lf 1859763))) (node (node (lf 10805715087) (lf 9371729702649489375262) (lf 10805715087) (lf 10805715087)) (node (lf 132503030849681) (lf 131953878564976) (lf 132503030849681) (lf 132503030849681)) (node (lf 66526426882121) (lf 7674566187574735667212) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260681) (lf 1153018271965249562) (lf 3260681) (lf 3260681))) (node (node (lf 14563877013) (lf 131953476337776) (lf 14563877013) (lf 14563877013)) (node (lf 140200551866543) (lf 139646433427540) (lf 140200551866543) (lf 140200551866543)) (node (lf 130307497435301) (lf 7969669057857863204878) (lf 130307497435301) (lf 130307497435301)) (node (lf 3424599) (lf 8560081973902582349860) (lf 3424599) (lf 3424599))) (node (node (lf 105014032031895) (lf 138550142730286) (lf 105014032031895) (lf 105014032031895)) (node (lf 5973352521) (lf 1022413882368851988) (lf 5973352521) (lf 5973352521)) (node (lf 16175177933) (lf 7674521155976508391444) (lf 16175177933) (lf 16175177933)) (node (lf 1080950779503951879) (lf 8117504242315940200504) (lf 1080950779503951879) (lf 1080950779503951879)))) (node (node (node (lf 1006739467) (lf 8926462036) (lf 1006739467) (lf 1006739467)) (node (lf 12550758563) (lf 1035945568885194806) (lf 12550758563) (lf 12550758563)) (node (lf 132505178595533) (lf 127558583386206) (lf 132505178595533) (lf 132505178595533)) (node (lf 8523800679) (lf 738672808569372694) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013707411) (lf 927843788423544862) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 1135024767532449868) (lf 101716973625493) (lf 101716973625493)) (node (lf 14094516378) (lf 8560081960708442816524) (lf 14094516378) (lf 14094516378)) (node (lf 3326231) (lf 1153049058291286042) (lf 3326231) (lf 3326231))) (node (node (lf 270363) (lf 131953878990960) (lf 270363) (lf 270363)) (node (lf 401441) (lf 9372026978707803340900) (lf 401441) (lf 401441)) (node (lf 135805189808295) (lf 7674566188674247294990) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359079) (lf 855775194974240806) (lf 3359079) (lf 3359079))) (node (node (lf 2885984291) (lf 12080283702) (lf 2885984291) (lf 2885984291)) (node (lf 13893214411) (lf 1022405086678351898) (lf 13893214411) (lf 13893214411)) (node (lf 8523735119) (lf 6789122476433113088020) (lf 8523735119) (lf 8523735119)) (node (lf 131952939147376) (lf 1153035866567475262) (lf 131952939147376) (lf 131952939147376)))))) (node (node (node (node (node (lf 155655) (lf 16912842885) (lf 1153042463637340222) (lf 155655)) (node (lf 11476983971) (lf 16912908342) (lf 11476983971) (lf 11476983971)) (node (lf 1695947) (lf 1022408385615937568) (lf 1695947) (lf 1695947)) (node (lf 16175194319) (lf 720657310548230164) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624254603) (lf 1026938369496236039) (lf 13624254603) (lf 13624254603)) (node (lf 130304007577765) (lf 126451891093558) (lf 130304007577765) (lf 130304007577765)) (node (lf 16174948557) (lf 6124958620587021942796) (lf 16174948557) (lf 16174948557)) (node (lf 7986667575) (lf 6789194535126662774806) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013756563) (lf 138550948642846) (lf 12013756563) (lf 12013756563)) (node (lf 1098979476296319140) (lf 8855473095452583051340) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16980353229) (lf 7969822179145682452492) (lf 16980353229) (lf 16980353229)) (node (lf 3309861) (lf 6789194540624220913696) (lf 3309861) (lf 3309861))) (node (node (lf 221197) (lf 963882481986748492) (lf 221197) (lf 221197)) (node (lf 13624713411) (lf 9372026979807314968678) (lf 13624713411) (lf 13624713411)) (node (lf 1908841) (lf 1153009475066789902) (lf 1908841) (lf 1908841)) (node (lf 3260777) (lf 1153049059096592422) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1597587) (lf 12482691079) (lf 8117504250012521594950) (lf 1597587)) (node (lf 8412526040113757855876) (lf 113261778239566) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 121509793849485) (lf 1022418281623388198) (lf 121509793849485) (lf 121509793849485)) (node (lf 141303419347177) (lf 1153022669609173012) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 25840603766799) (lf 1144040758115811430) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318524510375) (lf 963883582437900366) (lf 97318524510375) (lf 97318524510375)) (node (lf 51132995510293) (lf 7674512144379207122956) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104597410012) (lf 882787996645490710) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 84023517546404981246148614) (lf 8412679154799943008286) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 66524279136297) (lf 1135024767666667598) (lf 66524279136297) (lf 66524279136297)) (node (lf 14564335777) (lf 8117504218126684389388) (lf 14564335777) (lf 14564335777)) (node (lf 3522881) (lf 7231979448788838760480) (lf 3522881) (lf 3522881))) (node (node (lf 34636831121435) (lf 138553901547622) (lf 34636831121435) (lf 34636831121435)) (node (lf 1026932878448541828) (lf 1022418279878557708) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132506789388457) (lf 828740403070435342) (lf 132506789388457) (lf 132506789388457)) (node (lf 3408249) (lf 1153029268558086192) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1171591) (lf 12483338360) (lf 1153042464845299792) (lf 1171591)) (node (lf 2751782949) (lf 1144039661758300260) (lf 2751782949) (lf 2751782949)) (node (lf 52232238784583) (lf 1022424879901212728) (lf 52232238784583) (lf 52232238784583)) (node (lf 958515) (lf 1153040261795479572) (lf 958515) (lf 958515))) (node (node (lf 1140973581) (lf 918828892587393054) (lf 1140973581) (lf 1140973581)) (node (lf 8781505959783715618958) (lf 1080981570796257366) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 135804250415255) (lf 6493947545257412608012) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304359002353) (lf 7674566195271317061658) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 3825410069) (lf 102266259734574) (lf 3825410069) (lf 3825410069)) (node (lf 4228309039) (lf 125352379449428) (lf 4228309039) (lf 4228309039)) (node (lf 57731139018789) (lf 7674512145478718750734) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359055) (lf 8560226086891635212320) (lf 3359055) (lf 3359055))) (node (node (lf 52231030431767) (lf 927843789497286702) (lf 52231030431767) (lf 52231030431767)) (node (lf 8486466154191170060422) (lf 1022418280012775438) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958059) (lf 990869989656068110) (lf 1958059) (lf 1958059)) (node (lf 8926461959) (lf 8560145035292481929272) (lf 8926461959) (lf 8926461959)))) (node (node (node (lf 1253509) (lf 1080977169192976462) (lf 1253509) (lf 1253509)) (node (lf 12416589993) (lf 112155823800374) (lf 12416589993) (lf 12416589993)) (node (lf 936862535504150670) (lf 140752723689542) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8121131093) (lf 6493974572352735019030) (lf 8121131093) (lf 8121131093))) (node (node (lf 14026940557) (lf 98966650683422) (lf 14026940557) (lf 14026940557)) (node (lf 1080961229026328720) (lf 139654889685118) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12691900403601361141784) (lf 1153009474932572172) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3162383) (lf 8117423161029972967450) (lf 3162383) (lf 3162383))) (node (node (lf 1269787) (lf 112161729380406) (lf 1269787) (lf 1269787)) (node (lf 139650796044446) (lf 8855473100950141190230) (lf 139650796044446) (lf 139650796044446)) (node (lf 9003056068993060733092) (lf 5903651735997144842254) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3342681) (lf 792724800190939174) (lf 3342681) (lf 3342681))) (node (node (lf 855771900802187406) (lf 1026916380605972526) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 14564270279) (lf 1044959918052671508) (lf 14564270279) (lf 14564270279)) (node (lf 16980484301) (lf 1153003977911222292) (lf 16980484301) (lf 16980484301)) (node (lf 1144001175831429150) (lf 990893079400251448) (lf 1144001175831429150) (lf 1144001175831429150))))) (node (node (node (node (lf 548883) (lf 1080959575597105159) (lf 7969930296323065118788) (lf 548883)) (node (lf 1315073083908046852) (lf 117660227895382) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1679437) (lf 1022424878290599968) (lf 1679437) (lf 1679437)) (node (lf 16040911023) (lf 7010510426915794632724) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476885643) (lf 1080981565829988359) (lf 11476885643) (lf 11476885643)) (node (lf 1062946280693907620) (lf 1144046255204073526) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8855378520966094717072) (lf 7305550241306580729868) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 139654554501334) (lf 1153018271696814102) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 5704458261) (lf 1135019266887221278) (lf 5704458261) (lf 5704458261)) (node (lf 1098979476296204436) (lf 1135039061183823948) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 69825364418591) (lf 1153022669072302092) (lf 69825364418591) (lf 69825364418591)) (node (lf 3440943) (lf 7969786161343779700768) (lf 3440943) (lf 3440943))) (node (node (lf 270357) (lf 1144026467081896012) (lf 270357) (lf 270357)) (node (lf 14161633475) (lf 138554572210288) (lf 14161633475) (lf 14161633475)) (node (lf 62129454243913) (lf 8117315068041846112270) (lf 62129454243913) (lf 62129454243913)) (node (lf 3539307) (lf 8117396151526836600880) (lf 3539307) (lf 3539307)))) (node (node (node (lf 172037) (lf 8053506055) (lf 8560262136579375169606) (lf 172037)) (node (lf 88858040197222780681601030) (lf 131953475846228) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121510062301325) (lf 1022435873809694758) (lf 121510062301325) (lf 121510062301325)) (node (lf 141303419347121) (lf 8560145015501272629268) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 81605370651179753903570950) (lf 1144046255673950320) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 97318524477583) (lf 113262180892750) (lf 97318524477583) (lf 97318524477583)) (node (lf 102762974726248130400518164) (lf 8559955859918876213260) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 14093884496544902398014) (lf 936831192174034966) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 118208171532435) (lf 8486529181489698734110) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416614552) (lf 1080977168320561230) (lf 12416614552) (lf 12416614552)) (node (lf 120960776274080) (lf 8560262104693537964044) (lf 120960776274080) (lf 120960776274080)) (node (lf 3260741) (lf 8560145022098342395936) (lf 3260741) (lf 3260741))) (node (node (lf 52229017165847) (lf 16912842872) (lf 52229017165847) (lf 52229017165847)) (node (lf 98530627489893313900199942) (lf 1022431474018287628) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1049465172316979368) (lf 855762000834707470) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3539321) (lf 936845485825196080) (lf 3539321) (lf 3539321)))) (node (node (node (lf 204807) (lf 16912957575) (lf 8560280160873489334360) (lf 204807)) (node (lf 3825541157) (lf 131953475911792) (lf 3825541157) (lf 3825541157)) (node (lf 100949364644900102929465414) (lf 1022431477373730878) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007267) (lf 140747421237268) (lf 2007267) (lf 2007267))) (node (node (lf 2214731789) (lf 1080958479173025822) (lf 2214731789) (lf 2214731789)) (node (lf 7583703081) (lf 125356808798308) (lf 7583703081) (lf 7583703081)) (node (lf 972895731106496662) (lf 693631314737446924) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 141304291885296) (lf 8560009910810986151962) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 5973155865) (lf 963865989312331822) (lf 5973155865) (lf 5973155865)) (node (lf 8523341871) (lf 126451891093588) (lf 8523341871) (lf 8523341871)) (node (lf 130307766132933) (lf 1153002877996924942) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178833) (lf 990879885260718112) (lf 3178833) (lf 3178833))) (node (node (lf 88521357615255) (lf 1135019267960963118) (lf 88521357615255) (lf 88521357615255)) (node (lf 4899528773) (lf 1022431474152505358) (lf 4899528773) (lf 4899528773)) (node (lf 1071986468854513834) (lf 140747018584078) (lf 1071986468854513834) (lf 1071986468854513834)) (node (lf 102265185673246) (lf 8117450199120411656248) (lf 102265185673246) (lf 102265185673246)))) (node (node (node (lf 1384593) (lf 138552290615374) (lf 1384593) (lf 1384593)) (node (lf 11745468587) (lf 963883575726948406) (lf 11745468587) (lf 11745468587)) (node (lf 1071970524325265550) (lf 140752723771472) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16443547829) (lf 7305631311597431685142) (lf 16443547829) (lf 16443547829))) (node (node (lf 7674638256168252850316) (lf 918821190502891550) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12550840499) (lf 1026932871938080844) (lf 12550840499) (lf 12550840499)) (node (lf 14832787611) (lf 747674510265991180) (lf 14832787611) (lf 14832787611)) (node (lf 3277077) (lf 1153035864151556122) (lf 3277077) (lf 3277077))) (node (node (lf 10671579275) (lf 11543707702) (lf 10671579275) (lf 10671579275)) (node (lf 516145) (lf 138552827379798) (lf 516145) (lf 516145)) (node (lf 108203214782563847118798918) (lf 693632414249074702) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3342687) (lf 7674674288259443916838) (lf 3342687) (lf 3342687))) (node (node (lf 270367) (lf 9371981913024715604014) (lf 270367) (lf 270367)) (node (lf 15638012101) (lf 1022421579084578838) (lf 15638012101) (lf 15638012101)) (node (lf 7584211047) (lf 7674539170375017906196) (lf 7584211047) (lf 7584211047)) (node (lf 112161729380359) (lf 1153049060304551992) (lf 112161729380359) (lf 112161729380359))))) (node (node (node (node (lf 1138823) (lf 12483723397) (lf 972885277960503364) (lf 1138823)) (node (lf 125905692565667) (lf 12483723384) (lf 125905692565667) (lf 125905692565667)) (node (lf 51132458639373) (lf 1022438072430329888) (lf 51132458639373) (lf 51132458639373)) (node (lf 1974385) (lf 8560081965106489327636) (lf 1974385) (lf 1974385))) (node (node (lf 5167521805) (lf 1144031962157006934) (lf 5167521805) (lf 5167521805)) (node (lf 1062946280693858444) (lf 927853685907243084) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430134467) (lf 639588119208902668) (lf 14430134467) (lf 14430134467)) (node (lf 13872496543863466033208) (lf 7969822184643240591382) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 83572884127876) (lf 1135020366398865438) (lf 83572884127876) (lf 83572884127876)) (node (lf 31339772698647) (lf 1080977167783460942) (lf 31339772698647) (lf 31339772698647)) (node (lf 1576329145188204574) (lf 8560145011103226118156) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3424567) (lf 1153018272367902752) (lf 3424567) (lf 3424567))) (node (node (lf 761889) (lf 139649520484436) (lf 761889) (lf 761889)) (node (lf 97926090784102505085681668) (lf 1022395190134030348) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454227529) (lf 8117360104038119899150) (lf 62129454227529) (lf 62129454227529)) (node (lf 3441009) (lf 7969849220534656024624) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1220741) (lf 113262180548615) (lf 140750776680518) (lf 1220741)) (node (lf 127005338443943) (lf 1026938374865059926) (lf 127005338443943) (lf 127005338443943)) (node (lf 130306960629901) (lf 1022421580829409328) (lf 130306960629901) (lf 130306960629901)) (node (lf 132506789224625) (lf 891794096388620308) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 113810124955787) (lf 16912523384) (lf 113810124955787) (lf 113810124955787)) (node (lf 96218744414351) (lf 125356808634452) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106488855) (lf 7305586270103599759372) (lf 48934106488855) (lf 48934106488855)) (node (lf 141304358953151) (lf 990874387702579222) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 963857191877664902) (lf 1135033560538595358) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 105015911276699) (lf 1026938369496236116) (lf 105015911276699) (lf 105015911276699)) (node (lf 1153042465383121056) (lf 140746884366348) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 3260743) (lf 882793494203629600) (lf 3260743) (lf 3260743))) (node (node (lf 17044242358287) (lf 138550546120750) (lf 17044242358287) (lf 17044242358287)) (node (lf 118211393167559) (lf 1044959917515800588) (lf 118211393167559) (lf 118211393167559)) (node (lf 614443) (lf 1153029266276384782) (lf 614443) (lf 614443)) (node (lf 3359103) (lf 1153040263674527792) (lf 3359103) (lf 3359103)))) (node (node (node (lf 598033) (lf 1080976068271767559) (lf 1044956066809102428) (lf 598033)) (node (lf 7046897705) (lf 139650057355384) (lf 7046897705) (lf 7046897705)) (node (lf 100949364644899552838074382) (lf 1022438074846249028) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2023635) (lf 6789095455934860443670) (lf 2023635) (lf 2023635))) (node (node (lf 5436088337) (lf 837765198806106142) (lf 5436088337) (lf 5436088337)) (node (lf 97318524526737) (lf 126456320426086) (lf 97318524526737) (lf 97318524526737)) (node (lf 1108003719927611542) (lf 6789122472035066576908) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3178761) (lf 6789194537325686030362) (lf 3178761) (lf 3178761))) (node (node (lf 14563877015) (lf 12483723436) (lf 14563877015) (lf 14563877015)) (node (lf 69823216672799) (lf 138554572144724) (lf 69823216672799) (lf 69823216672799)) (node (lf 128108474179749) (lf 6789077437138304417806) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391829) (lf 140748226543648) (lf 3391829) (lf 3391829))) (node (node (lf 105014166282391) (lf 927837188803641390) (lf 105014166282391) (lf 105014166282391)) (node (lf 5436416069) (lf 140752723230734) (lf 5436416069) (lf 5436416069)) (node (lf 7315693645) (lf 6124994653782087483412) (lf 7315693645) (lf 7315693645)) (node (lf 86870478979102) (lf 7969885253729721565240) (lf 86870478979102) (lf 86870478979102)))) (node (node (node (lf 1646761) (lf 117656804573268) (lf 1646761) (lf 1646761)) (node (lf 11745452195) (lf 8053751862) (lf 11745452195) (lf 11745452195)) (node (lf 12396716465226540187664) (lf 140752723837016) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8121147495) (lf 720658410059857942) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127763) (lf 1026907583170396190) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 1144026463994544204) (lf 12550824083) (lf 12550824083)) (node (lf 14765670554) (lf 7674638245168773726220) (lf 14765670554) (lf 14765670554)) (node (lf 3227927) (lf 1153042461221421082) (lf 3227927) (lf 3227927))) (node (node (lf 837756402512576650) (lf 12483657812) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4228259873) (lf 9371981942711529554020) (lf 4228259873) (lf 4228259873)) (node (lf 135805324288167) (lf 6493974567954688507918) (lf 135805324288167) (lf 135805324288167)) (node (lf 3424613) (lf 1153022670817132582) (lf 3424613) (lf 3424613))) (node (node (lf 88521290481808) (lf 1144009971320422446) (lf 88521290481808) (lf 88521290481808)) (node (lf 8560262142083443769540) (lf 1022435872735952918) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8523735143) (lf 8559982885914686996500) (lf 8523735143) (lf 8523735143)) (node (lf 125355869110279) (lf 891817186132803646) (lf 125355869110279) (lf 125355869110279))))) (node (node (node (node (lf 1204363) (lf 12080578567) (lf 8560280149878373056580) (lf 1204363)) (node (lf 125906229502117) (lf 963882482523619404) (lf 125906229502117) (lf 125906229502117)) (node (lf 100344827939107644646129676) (lf 1022424878559035428) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13577312605488510795824) (lf 7969822183543728963604) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 774698310208405636) (lf 125352379449349) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34637904994319) (lf 112162669264972) (lf 34637904994319) (lf 34637904994319)) (node (lf 48933972369477) (lf 6493920523659648335884) (lf 48933972369477) (lf 48933972369477)) (node (lf 1153060609204256988) (lf 7674701301061115166742) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1237015) (lf 1080950779504394270) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 8412679181188222074958) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 17248788689) (lf 8560172032700990390284) (lf 17248788689) (lf 17248788689)) (node (lf 3277113) (lf 8117396142730743578656) (lf 3277113) (lf 3277113))) (node (node (lf 761869) (lf 138552827805782) (lf 761869) (lf 761869)) (node (lf 125907840344261) (lf 1022405085738827788) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642281) (lf 7010591488410552565774) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391859) (lf 1153025970023153712) (lf 3391859) (lf 3391859)))) (node (node (node (lf 122887) (lf 125356808904804) (lf 8560262142076933308496) (lf 122887)) (node (lf 1035920284480454790) (lf 1144031965176905814) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8707854109071898132620) (lf 1022438073504071728) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8892402629997261095088) (lf 8560226080294565445652) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7600842263877932630150) (lf 139654889193479) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7010555477762724118670) (lf 16912957524) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 103367511432038389123694614) (lf 675616916227932172) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153061708850118846) (lf 1153049058022850582) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 2214797335) (lf 9372026940224896368670) (lf 2214797335) (lf 2214797335)) (node (lf 104466155389082) (lf 138552827101268) (lf 104466155389082) (lf 104466155389082)) (node (lf 1892579) (lf 5903624714399380570126) (lf 1892579) (lf 1892579)) (node (lf 3391821) (lf 1153030366995988512) (lf 3391821) (lf 3391821))) (node (node (lf 52228882915343) (lf 963865983540707374) (lf 52228882915343) (lf 52228882915343)) (node (lf 127008023044291) (lf 1022405085873045518) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941707) (lf 1153035863346249742) (lf 1941707) (lf 1941707)) (node (lf 3473791) (lf 1153049059767681072) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1253511) (lf 1144026464598868044) (lf 1253511) (lf 1253511)) (node (lf 15637749927) (lf 131953878499382) (lf 15637749927) (lf 15637749927)) (node (lf 114912858267791) (lf 1022431477910601798) (lf 114912858267791) (lf 114912858267791)) (node (lf 1728691) (lf 8117261029244364079126) (lf 1728691) (lf 1728691))) (node (node (lf 11879456911) (lf 98966650142750) (lf 11879456911) (lf 11879456911)) (node (lf 132503030833321) (lf 138554572750960) (lf 132503030833321) (lf 132503030833321)) (node (lf 66526426865737) (lf 7969714092754625363980) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293449) (lf 7010591495007622332442) (lf 3293449) (lf 3293449))) (node (node (lf 12416458905) (lf 12081004664) (lf 12416458905) (lf 12416458905)) (node (lf 140200551866527) (lf 139654889193556) (lf 140200551866527) (lf 140200551866527)) (node (lf 134705543946405) (lf 8117243010447808053262) (lf 134705543946405) (lf 134705543946405)) (node (lf 3473751) (lf 1153018272636338212) (lf 3473751) (lf 3473751))) (node (node (lf 105014032031887) (lf 8855401021365870575662) (lf 105014032031887) (lf 105014032031887)) (node (lf 7047094345) (lf 1022418280415428628) (lf 7047094345) (lf 7047094345)) (node (lf 16175177901) (lf 7969669061156398088212) (lf 16175177901) (lf 16175177901)) (node (lf 1080950781048127518) (lf 936849883871707192) (lf 1080950781048127518) (lf 1080950781048127518)))) (node (node (node (lf 1812062219) (lf 8053751815) (lf 1812062219) (lf 1812062219)) (node (lf 12550758539) (lf 117655797940278) (lf 12550758539) (lf 12550758539)) (node (lf 14027448521) (lf 140753059471464) (lf 14027448521) (lf 14027448521)) (node (lf 8523800663) (lf 7674593214670058078230) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161191059) (lf 102265185271838) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025317) (lf 8486529206778466173004) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810525) (lf 1153018271025725452) (lf 1810525) (lf 1810525)) (node (lf 3490079) (lf 6789149504627947126816) (lf 3490079) (lf 3490079))) (node (node (lf 6241394715) (lf 12483657848) (lf 6241394715) (lf 6241394715)) (node (lf 3825606689) (lf 138553766903908) (lf 3825606689) (lf 3825606689)) (node (lf 9076870068535266394310) (lf 7969714093854136991758) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408231) (lf 1153025969352065062) (lf 3408231) (lf 3408231))) (node (node (lf 3422871587) (lf 117659824472118) (lf 3422871587) (lf 3422871587)) (node (lf 13758980291) (lf 1022424877887946778) (lf 13758980291) (lf 13758980291)) (node (lf 8523735087) (lf 7010483405318030360596) (lf 8523735087) (lf 8523735087)) (node (lf 131952938975239) (lf 8117540274411494113342) (lf 131952938975239) (lf 131952938975239)))))) (node (node (node (node (node (lf 548871) (lf 16912842887) (lf 140750239809598) (lf 548871)) (node (lf 12013854883) (lf 139650057355318) (lf 12013854883) (lf 12013854883)) (node (lf 13893197963) (lf 1022413883174158368) (lf 13893197963) (lf 13893197963)) (node (lf 16175194287) (lf 8560009907512451268628) (lf 16175194287) (lf 16175194287))) (node (node (lf 10403045515) (lf 1026938371845161046) (lf 10403045515) (lf 10403045515)) (node (lf 130304007577741) (lf 138553900974134) (lf 130304007577741) (lf 130304007577741)) (node (lf 132505178579089) (lf 6493893502061884063756) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114783975) (lf 7010555464011580047382) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161240211) (lf 1144016570537721886) (lf 14161240211) (lf 14161240211)) (node (lf 1098979476296319124) (lf 1035940072535146572) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16980353229) (lf 8117396131735627300876) (lf 16980353229) (lf 16980353229)) (node (lf 3162407) (lf 7010555469509138186272) (lf 3162407) (lf 3162407))) (node (node (lf 6241345549) (lf 1080976072298594380) (lf 6241345549) (lf 6241345549)) (node (lf 14161584323) (lf 138553901121638) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243941) (lf 8117306060842591354894) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359083) (lf 7010591507102250238000) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597603) (lf 8926167094) (lf 1153035867104346182) (lf 1597603)) (node (lf 1368103) (lf 138552291000398) (lf 1368103) (lf 1368103)) (node (lf 121510062301381) (lf 1022421580158320678) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057856721) (lf 7674701299961603538964) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 43433863553039) (lf 1144040758250029158) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015240155307) (lf 1026933977221201998) (lf 105015240155307) (lf 105015240155307)) (node (lf 102762974726248130400632900) (lf 7969660049559096819724) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2089087) (lf 8117459187627968741398) (lf 2089087) (lf 2089087))) (node (node (lf 84023517546408279848181766) (lf 8855401012569777553438) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11511308765289750265880) (lf 8486529207877977800782) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 17248755873) (lf 8560226075896518934540) (lf 17248755873) (lf 17248755873)) (node (lf 3547567) (lf 7674701306558673305632) (lf 3547567) (lf 3547567))) (node (node (lf 52229017165851) (lf 131952939040880) (lf 52229017165851) (lf 52229017165851)) (node (lf 1026932878649892996) (lf 1022421578413490188) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1080992019110461640) (lf 1153022669206519822) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3424633) (lf 891809489551409200) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1237127) (lf 16912957445) (lf 140751447769168) (lf 1237127)) (node (lf 3288670247) (lf 1080990366486626406) (lf 3288670247) (lf 3288670247)) (node (lf 44535523106831) (lf 1022431476971077688) (lf 44535523106831) (lf 44535523106831)) (node (lf 679987) (lf 990873288190951444) (lf 679987) (lf 679987))) (node (node (lf 2214731791) (lf 94568603877406) (lf 2214731791) (lf 2214731791)) (node (lf 8781505959233624260750) (lf 117660227403862) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 118211661586583) (lf 6789095450437302304780) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249067261) (lf 7969714100451206758426) (lf 17249067261) (lf 17249067261))) (node (node (lf 5972893717) (lf 918829993038544942) (lf 5972893717) (lf 5972893717)) (node (lf 4228309023) (lf 138553766740052) (lf 4228309023) (lf 4228309023)) (node (lf 107598678076773038304280644) (lf 7969660050658608447502) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408207) (lf 1153035864554209312) (lf 3408207) (lf 3408207))) (node (node (lf 52231030431759) (lf 1035930180554375214) (lf 52231030431759) (lf 52231030431759)) (node (lf 8486466157489772093574) (lf 1022421578547707918) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859787) (lf 8560280120191559106574) (lf 1859787) (lf 1859787)) (node (lf 139646903238663) (lf 1153025970560024632) (lf 139646903238663) (lf 139646903238663)))) (node (node (node (lf 1384581) (lf 1080977167783411719) (lf 1384581) (lf 1384581)) (node (lf 15637815465) (lf 963882476215304246) (lf 15637815465) (lf 15637815465)) (node (lf 8781587041621250719886) (lf 1022435876628267088) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7852564565) (lf 6789122477532624715798) (lf 7852564565) (lf 7852564565))) (node (node (lf 11879587985) (lf 138550545989662) (lf 11879587985) (lf 11879587985)) (node (lf 1080961229026295952) (lf 927853681478058060) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14564384969) (lf 7231862344203410636812) (lf 14564384969) (lf 14564384969)) (node (lf 3244303) (lf 855768597904474138) (lf 3244303) (lf 3244303))) (node (node (lf 102815008776339) (lf 113261241024566) (lf 102815008776339) (lf 102815008776339)) (node (lf 1144019321196232862) (lf 1135033564296691798) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 9003074083391570215076) (lf 6493947546356924235790) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244383) (lf 8560081975002093977638) (lf 3244383) (lf 3244383))) (node (node (lf 855771900802154638) (lf 1135032462100693038) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 15638012103) (lf 140752723279892) (lf 15638012103) (lf 15638012103)) (node (lf 16980484269) (lf 5903651739295679725588) (lf 16980484269) (lf 16980484269)) (node (lf 12081004677) (lf 8560280143281303289912) (lf 12081004677) (lf 12081004677))))) (node (node (node (node (lf 548899) (lf 138550143148078) (lf 8117504248913009967172) (lf 548899)) (node (lf 10773348921001831055364) (lf 125356809289828) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 51132727140421) (lf 1022425977802244128) (lf 51132727140421) (lf 51132727140421)) (node (lf 17114718415) (lf 6789194534027151147028) (lf 17114718415) (lf 17114718415))) (node (node (lf 13624369291) (lf 1080981567373705302) (lf 13624369291) (lf 13624369291)) (node (lf 8707655931444491223180) (lf 16912416822) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728595) (lf 7674485122781442850828) (lf 1728595) (lf 1728595)) (node (lf 66527500640313) (lf 7010591492808599076886) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10182981044251920580612) (lf 7896134291938117009438) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 31339772796951) (lf 138552156291148) (lf 31339772796951) (lf 31339772796951)) (node (lf 69825364353055) (lf 7674701295563557027852) (lf 69825364353055) (lf 69825364353055)) (node (lf 3457327) (lf 8117360113933724549152) (lf 3457327) (lf 3457327))) (node (node (lf 6241394709) (lf 963883581498376270) (lf 6241394709) (lf 6241394709)) (node (lf 8338874188302428700867) (lf 1144046255204139120) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500755017) (lf 1153012773601722382) (lf 66527500755017) (lf 66527500755017)) (node (lf 3285391) (lf 828759094768107568) (lf 3285391) (lf 3285391)))) (node (node (node (lf 303109) (lf 16911876101) (lf 1153040265150922822) (lf 303109)) (node (lf 88859811084653856798556166) (lf 12080578644) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130306155323533) (lf 1044959919260631078) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057660081) (lf 1153025968144105492) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 81605370723237347941498886) (lf 1144046255204073479) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105015240155279) (lf 138552291049550) (lf 105015240155279) (lf 105015240155279)) (node (lf 1761367) (lf 1153002877862707212) (lf 1761367) (lf 1761367)) (node (lf 14093884496544365527102) (lf 1153035863883120662) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 711652314142883974) (lf 1026907584512950302) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 101716906541208) (lf 1135039061318041678) (lf 101716906541208) (lf 101716906541208)) (node (lf 140752254075040) (lf 990868890144440332) (lf 140752254075040) (lf 140752254075040)) (node (lf 3293509) (lf 1153025968949411872) (lf 3293509) (lf 3293509))) (node (node (lf 34636831121423) (lf 139649520484472) (lf 34636831121423) (lf 34636831121423)) (node (lf 98531217821732469624815622) (lf 1022435872064864268) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1080992019110232232) (lf 1153025967741452302) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3187075) (lf 8560226095687728234544) (lf 3187075) (lf 3187075)))) (node (node (node (lf 598023) (lf 139650460065918) (lf 1153042465382170712) (lf 598023)) (node (lf 7046766629) (lf 138554572701808) (lf 7046766629) (lf 7046766629)) (node (lf 100948774286038799349235726) (lf 1022425980218163268) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2007251) (lf 1153049057888632852) (lf 2007251) (lf 2007251))) (node (node (lf 3288473613) (lf 94568604172318) (lf 3288473613) (lf 3288473613)) (node (lf 7583703057) (lf 138553767444580) (lf 7583703057) (lf 7583703057)) (node (lf 1108004270019068054) (lf 8559982881516640485388) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3514795) (lf 1153009475872096282) (lf 3514795) (lf 3514795))) (node (node (lf 10268893333) (lf 138550143451182) (lf 10268893333) (lf 10268893333)) (node (lf 8523341855) (lf 138553900974164) (lf 8523341855) (lf 8523341855)) (node (lf 130307766132901) (lf 5682272792713718054926) (lf 130307766132901) (lf 130307766132901)) (node (lf 3244369) (lf 8560280130087163756576) (lf 3244369) (lf 3244369))) (node (node (lf 88521357615247) (lf 927837186387722286) (lf 88521357615247) (lf 88521357615247)) (node (lf 5436416071) (lf 1022435872199081998) (lf 5436416071) (lf 5436416071)) (node (lf 1941613) (lf 1153049057485979662) (lf 1941613) (lf 1941613)) (node (lf 918821194462494750) (lf 882806688343162936) (lf 918821194462494750) (lf 918821194462494750)))) (node (node (node (lf 1646737) (lf 138552290631758) (lf 1646737) (lf 1646737)) (node (lf 11611234467) (lf 113257751363638) (lf 11611234467) (lf 11611234467)) (node (lf 1712209) (lf 1022438076188426328) (lf 1712209) (lf 1712209)) (node (lf 138554908639412) (lf 7674566193072293806102) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1204243) (lf 927828389891850270) (lf 1204243) (lf 1204243)) (node (lf 12148170915) (lf 1080976068271833164) (lf 12148170915) (lf 12148170915)) (node (lf 14832722075) (lf 6789194529629104635916) (lf 14832722075) (lf 14832722075)) (node (lf 3326229) (lf 972862188216320026) (lf 3326229) (lf 3326229))) (node (node (lf 12550660251) (lf 16912842806) (lf 12550660251) (lf 12550660251)) (node (lf 516129) (lf 1144052858179534934) (lf 516129) (lf 516129)) (node (lf 108203214782563847118798886) (lf 8559982882616152113166) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3514795) (lf 8117396146029278461990) (lf 3514795) (lf 3514795))) (node (node (lf 2214846481) (lf 1135039059170557998) (lf 2214846481) (lf 2214846481)) (node (lf 14564335817) (lf 1022424877619511318) (lf 14564335817) (lf 14564335817)) (node (lf 8523751535) (lf 7969687075554907602964) (lf 8523751535) (lf 8523751535)) (node (lf 112161729863756) (lf 7969876249829001691198) (lf 112161729863756) (lf 112161729863756))))) (node (node (node (node (lf 1204359) (lf 12080685140) (lf 8560262135479863541828) (lf 1204359)) (node (lf 125906229436579) (lf 16912957620) (lf 125906229436579) (lf 125906229436579)) (node (lf 100344827939109294114947140) (lf 124805307940896) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129454063665) (lf 1153018271562596372) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9887797105876965343236) (lf 1035953267547095140) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1433647) (lf 112162668970060) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 5534689831825006821388) (lf 14430134419) (lf 14430134419)) (node (lf 113643491687329514818043960) (lf 8117396137233185439766) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 810731505810817156) (lf 9371873817837565493278) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638307581975) (lf 113257751412814) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832836817) (lf 1153025967607234572) (lf 14832836817) (lf 14832836817)) (node (lf 3473719) (lf 7010591498306157215776) (lf 3473719) (lf 3473719))) (node (node (lf 172045) (lf 1026938374328189014) (lf 172045) (lf 172045)) (node (lf 97926681079912863791333380) (lf 1022398488668962828) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500738633) (lf 792711606051405838) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457393) (lf 8117423173124600873008) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1351813) (lf 12483338324) (lf 1153049061244076102) (lf 1351813)) (node (lf 127005338427555) (lf 1080981570393604182) (lf 127005338427555) (lf 127005338427555)) (node (lf 8707854109071898132676) (lf 1022424879364341808) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 141303419117745) (lf 1153030366190682132) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 113811198828687) (lf 16912539768) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015105904783) (lf 126456320278612) (lf 105015105904783) (lf 105015105904783)) (node (lf 52232641372183) (lf 7674521151578461880332) (lf 52232641372183) (lf 52232641372183)) (node (lf 141304358887615) (lf 1153042460952985622) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 963857191810515078) (lf 9371981904228622581790) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105015911211163) (lf 1035945568885194836) (lf 105015911211163) (lf 105015911211163)) (node (lf 827491) (lf 1153049057351761932) (lf 827491) (lf 827491)) (node (lf 3293511) (lf 8560172043696106668064) (lf 3293511) (lf 3293511))) (node (node (lf 34636696870935) (lf 102266258767918) (lf 34636696870935) (lf 34636696870935)) (node (lf 127008023060679) (lf 140752723214348) (lf 127008023060679) (lf 127008023060679)) (node (lf 109412288176133264657432618) (lf 8117459183229922230286) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3383707) (lf 8560280138883256778800) (lf 3383707) (lf 3383707)))) (node (node (node (lf 598041) (lf 112158239719429) (lf 140752253075548) (lf 598041)) (node (lf 11342766245) (lf 139654889635966) (lf 11342766245) (lf 11342766245)) (node (lf 114912858300615) (lf 124807723860036) (lf 114912858300615) (lf 114912858300615)) (node (lf 2023603) (lf 7010456384819777716246) (lf 2023603) (lf 2023603))) (node (node (lf 5436219409) (lf 7895990176750040891422) (lf 5436219409) (lf 5436219409)) (node (lf 132503030849709) (lf 138553901662310) (lf 132503030849709) (lf 132503030849709)) (node (lf 1777753) (lf 7010483400919983849484) (lf 1777753) (lf 1777753)) (node (lf 3211529) (lf 8117360110635189665818) (lf 3211529) (lf 3211529))) (node (node (lf 10805780629) (lf 112162267037772) (lf 10805780629) (lf 10805780629)) (node (lf 69823216607263) (lf 1144046255204073556) (lf 69823216607263) (lf 69823216607263)) (node (lf 134706081079493) (lf 7010438366023221690382) (lf 134706081079493) (lf 134706081079493)) (node (lf 3424597) (lf 1153049058693939232) (lf 3424597) (lf 3424597))) (node (node (lf 105014166282383) (lf 1135020367472607278) (lf 105014166282383) (lf 105014166282383)) (node (lf 5973286981) (lf 1022401787740766228) (lf 5973286981) (lf 5973286981)) (node (lf 16175177957) (lf 6789077440436839301140) (lf 16175177957) (lf 16175177957)) (node (lf 963857187447488517) (lf 8117459206319666413624) (lf 963857187447488517) (lf 963857187447488517)))) (node (node (node (lf 7379454317793767374980) (lf 125351037140999) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550791339) (lf 16912121910) (lf 12550791339) (lf 12550791339)) (node (lf 12396716465226405969936) (lf 124809334472796) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8121147479) (lf 8560009908611962896406) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659219) (lf 138549068742686) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740197) (lf 8486466156383682871372) (lf 101716973740197) (lf 101716973740197)) (node (lf 14765605018) (lf 7969786150348663422988) (lf 14765605018) (lf 14765605018)) (node (lf 3277079) (lf 1044919782925385754) (lf 3277079) (lf 3277079))) (node (node (lf 2214813717) (lf 125356809224292) (lf 2214813717) (lf 2214813717)) (node (lf 466993) (lf 1080989262948466788) (lf 466993) (lf 466993)) (node (lf 128108608413863) (lf 6789122473134578204686) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457381) (lf 7674701309857208188966) (lf 3457381) (lf 3457381))) (node (node (lf 1335331) (lf 1144052855495180334) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 1022438071759241238) (lf 1663051) (lf 1663051)) (node (lf 7449927759) (lf 1153006176934510612) (lf 7449927759) (lf 7449927759)) (node (lf 125355869397092) (lf 8117504245614475083838) (lf 125355869397092) (lf 125355869397092))))) (node (node (node (node (lf 1335435) (lf 12080701560) (lf 1153042464039993412) (lf 1335435)) (node (lf 6641602578041397330052) (lf 112162266611788) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 114912724082885) (lf 1022431475628900388) (lf 114912724082885) (lf 114912724082885)) (node (lf 141303419363537) (lf 8117396136133673811988) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 918813498284261508) (lf 125352379449351) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34637770711055) (lf 138552156831820) (lf 34637770711055) (lf 34637770711055)) (node (lf 51133264076869) (lf 6789068428839538032652) (lf 51133264076869) (lf 51133264076869)) (node (lf 140754468897004) (lf 8117423158830949711894) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 47832447049751) (lf 86869472346142) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730988573316399126) (lf 8486466157483194499150) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14832771233) (lf 1153029266142167052) (lf 14832771233) (lf 14832771233)) (node (lf 3309881) (lf 828750298675085344) (lf 3309881) (lf 3309881))) (node (node (lf 1302559) (lf 138553767329892) (lf 1302559) (lf 1302559)) (node (lf 918844288368394372) (lf 1022407284762116108) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108807751488355205353373736) (lf 7305739393590442262542) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3424627) (lf 7674728336952530599984) (lf 3424627) (lf 3424627)))) (node (node (node (lf 188423) (lf 126456320532582) (lf 1153040265822011472) (lf 188423)) (node (lf 1035923583082487942) (lf 1035953270701211748) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8707854107422429315212) (lf 1044959919931719728) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9445818464107209818288) (lf 1153035863748902932) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 7600842271574581174406) (lf 139654889267326) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8781505959783715651750) (lf 139650460008532) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311441748167) (lf 8559964867118130970636) (lf 119311441748167) (lf 119311441748167)) (node (lf 140754603131070) (lf 6493974574551758274586) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 3825410071) (lf 138549069283358) (lf 3825410071) (lf 3825410071)) (node (lf 102816283967642) (lf 1144031961552699476) (lf 102816283967642) (lf 102816283967642)) (node (lf 1859779) (lf 6124985643284297842702) (lf 1859779) (lf 1859779)) (node (lf 3440973) (lf 7969930276531855818784) (lf 3440973) (lf 3440973))) (node (node (lf 52231030431771) (lf 1080959575597170734) (lf 52231030431771) (lf 52231030431771)) (node (lf 127008023109831) (lf 1022407284896333838) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941675) (lf 8117540248023215046670) (lf 1941675) (lf 1941675)) (node (lf 3506559) (lf 7674701319752812838968) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1384583) (lf 113258623828046) (lf 1384583) (lf 1384583)) (node (lf 11879653541) (lf 16912957494) (lf 11879653541) (lf 11879653541)) (node (lf 113813078204559) (lf 1022435875957178438) (lf 113813078204559) (lf 113813078204559)) (node (lf 1108019663920054450) (lf 693636812295585814) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14026940559) (lf 102266662273054) (lf 14026940559) (lf 14026940559)) (node (lf 132503030833297) (lf 1144046259230720112) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426865689) (lf 8117288045344570212364) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326217) (lf 8117396139432208695322) (lf 3326217) (lf 3326217))) (node (node (lf 14563942553) (lf 16912908460) (lf 14563942553) (lf 14563942553)) (node (lf 140200551768223) (lf 8486529212276024311894) (lf 140200551768223) (lf 140200551768223)) (node (lf 9003074085041039229124) (lf 675618015739559950) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178841) (lf 990882084283973668) (lf 3178841) (lf 3178841))) (node (node (lf 105014031999119) (lf 1135024765519183918) (lf 105014031999119) (lf 105014031999119)) (node (lf 7047159881) (lf 1022424877485293588) (lf 7047159881) (lf 7047159881)) (node (lf 16980484325) (lf 8117243013746342936596) (lf 16980484325) (lf 16980484325)) (node (lf 86870479274014) (lf 1153035866164822072) (lf 86870479274014) (lf 86870479274014)))) (node (node (node (lf 9597722763) (lf 9060679764) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292621) (lf 138552827101238) (lf 97318390292621) (lf 97318390292621)) (node (lf 16174948559) (lf 5460875833932270125068) (lf 16174948559) (lf 16174948559)) (node (lf 8523800631) (lf 8117315072439892623382) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403111059) (lf 963872585442574366) (lf 10403111059) (lf 10403111059)) (node (lf 134702591025301) (lf 8855464088253328293964) (lf 134702591025301) (lf 134702591025301)) (node (lf 6241820749) (lf 7010591487311040937996) (lf 6241820749) (lf 6241820749)) (node (lf 3178789) (lf 747685505382268960) (lf 3178789) (lf 3178789))) (node (node (lf 1812111373) (lf 16912957612) (lf 1812111373) (lf 1812111373)) (node (lf 1441185969377509408) (lf 1144039658134372452) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 9076870068535266394278) (lf 8117288046444081840142) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424615) (lf 891803991993270310) (lf 3424615) (lf 3424615))) (node (node (lf 11208532131) (lf 125356405981238) (lf 11208532131) (lf 11208532131)) (node (lf 1679563) (lf 1022431474957811738) (lf 1679563) (lf 1679563)) (node (lf 7449731119) (lf 7674566191972782178324) (lf 7449731119) (lf 7449731119)) (node (lf 131952939163760) (lf 972881979425620030) (lf 131952939163760) (lf 131952939163760)))))) (node (node (node (node (node (lf 155659) (lf 139649520541822) (lf 1153049060707205182) (lf 155659)) (node (lf 8338730055520019054755) (lf 112162669756492) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663171) (lf 1022418281220735008) (lf 1663171) (lf 1663171)) (node (lf 17114718439) (lf 1153009475469443092) (lf 17114718439) (lf 17114718439))) (node (node (lf 11476787339) (lf 1035945571099918422) (lf 11476787339) (lf 11476787339)) (node (lf 130303739076749) (lf 1144040757645852726) (lf 130303739076749) (lf 130303739076749)) (node (lf 16174948553) (lf 7010402336126691033100) (lf 16174948553) (lf 16174948553)) (node (lf 17114783959) (lf 8117360108436166410262) (lf 17114783959) (lf 17114783959))) (node (node (lf 7748434236364146507923) (lf 7896125284738862252062) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 1135033563625603148) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 69825364418639) (lf 828739303558807564) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211559) (lf 7231916398394055458848) (lf 3211559) (lf 3211559))) (node (node (lf 761883) (lf 112161729740876) (lf 761883) (lf 761883)) (node (lf 13624729795) (lf 1144040757646000230) (lf 13624729795) (lf 13624729795)) (node (lf 66527500755045) (lf 1153011674090078222) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457387) (lf 7674674293757002055728) (lf 3457387) (lf 3457387)))) (node (node (node (lf 7158066364012550996100) (lf 131950321729590) (lf 8117540278809540624454) (lf 7158066364012550996100)) (node (lf 30239724216359) (lf 1144027567130394702) (lf 30239724216359) (lf 30239724216359)) (node (lf 130306155323589) (lf 1022424878693253158) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057856689) (lf 8117423157731438084116) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 43433863667727) (lf 138554572316784) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318524510351) (lf 1035941176475959374) (lf 97318524510351) (lf 97318524510351)) (node (lf 102762974726248130400632852) (lf 8117234002149041668108) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 14093884496544902529118) (lf 891795195900248086) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 118207768879251) (lf 963857189729648670) (lf 118207768879251) (lf 118207768879251)) (node (lf 101716906541208) (lf 1135032464248176718) (lf 101716906541208) (lf 101716906541208)) (node (lf 17248690337) (lf 1153035863212032012) (lf 17248690337) (lf 17248690337)) (node (lf 3195205) (lf 8117423164328507850784) (lf 3195205) (lf 3195205))) (node (node (lf 18144022421519) (lf 138554572636272) (lf 18144022421519) (lf 18144022421519)) (node (lf 1630279) (lf 1022424876948422668) (lf 1630279) (lf 1630279)) (node (lf 1080992019110461608) (lf 7674701296663068655630) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3449251) (lf 1153030368069730352) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1368199) (lf 16912957573) (lf 1153049061915164752) (lf 1368199)) (node (lf 3825541159) (lf 126455917772902) (lf 3825541159) (lf 3825541159)) (node (lf 52232238784527) (lf 1044959920468590648) (lf 52232238784527) (lf 52232238784527)) (node (lf 111830139851395718072385586) (lf 8560280123490093989908) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3288473615) (lf 963864888861179934) (lf 3288473615) (lf 3288473615)) (node (lf 1450033) (lf 138552827920470) (lf 1450033) (lf 1450033)) (node (lf 135804116066455) (lf 7969687071156861091852) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249067249) (lf 8117288053041151606810) (lf 17249067249) (lf 17249067249))) (node (node (lf 3825475609) (lf 927837192293302318) (lf 3825475609) (lf 3825475609)) (node (lf 8523341879) (lf 1144039658134208596) (lf 8523341879) (lf 8523341879)) (node (lf 107598678076773038304280612) (lf 8117234003248553295886) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3440975) (lf 972865486751203360) (lf 3440975) (lf 3440975))) (node (node (lf 86441664369572614550798358) (lf 138550948773934) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8486466157489704943750) (lf 1022424877082640398) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859755) (lf 1153042460416114702) (lf 1859755) (lf 1859755)) (node (lf 98966649946117) (lf 7674728341350577111096) (lf 98966649946117) (lf 98966649946117)))) (node (node (node (lf 1646725) (lf 1080977169327194190) (lf 1646725) (lf 1646725)) (node (lf 15637881001) (lf 138552155930678) (lf 15637881001) (lf 15637881001)) (node (lf 1071971074416656526) (lf 124808529166416) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16980549861) (lf 7010483406417541988374) (lf 16980549861) (lf 16980549861))) (node (node (lf 14027071633) (lf 1144013272002838558) (lf 14027071633) (lf 14027071633)) (node (lf 1080961228892078224) (lf 1135020369485873228) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14564384921) (lf 7010510422517748121612) (lf 14564384921) (lf 14564384921)) (node (lf 3260687) (lf 1153025968546758682) (lf 3260687) (lf 3260687))) (node (node (lf 10671579283) (lf 125355869110326) (lf 10671579283) (lf 10671579283)) (node (lf 139650795946142) (lf 1080981566367072342) (lf 139650795946142) (lf 139650795946142)) (node (lf 1892455) (lf 7010456380421731205134) (lf 1892455) (lf 1892455)) (node (lf 3277151) (lf 1153018272770555942) (lf 3277151) (lf 3277151))) (node (node (lf 855771350710796430) (lf 8855473078959908634670) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 14027399365) (lf 1022405086409916438) (lf 14027399365) (lf 14027399365)) (node (lf 15906480301) (lf 6493947549655459119124) (lf 15906480301) (lf 15906480301)) (node (lf 11543814198) (lf 1153042463234687032) (lf 11543814198) (lf 11543814198))))) (node (node (node (node (lf 1138821) (lf 1144009971790233646) (lf 8560226106682844512324) (lf 1138821)) (node (lf 99517145063587) (lf 126456320917606) (lf 99517145063587) (lf 99517145063587)) (node (lf 44535388872717) (lf 1022431475360464928) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718383) (lf 7010555462912068419604) (lf 17114718383) (lf 17114718383))) (node (node (lf 7453250302387237781643) (lf 117656804851798) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062946280693907596) (lf 139646433427510) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5839167571) (lf 7969633027961332547596) (lf 5839167571) (lf 5839167571)) (node (lf 13872496543863466164312) (lf 7305739397988488773654) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 99516071190675) (lf 8855364983772758523934) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638441930791) (lf 1144052857508446284) (lf 34638441930791) (lf 34638441930791)) (node (lf 1576312102153994270) (lf 8117423153333391573004) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3522863) (lf 792721501656055840) (lf 3522863) (lf 3522863))) (node (node (lf 270349) (lf 138552290934862) (lf 270349) (lf 270349)) (node (lf 1613893) (lf 1144052859924365424) (lf 1613893) (lf 1613893)) (node (lf 66527500754985) (lf 7305703364793423233038) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375473) (lf 8560118009296671146032) (lf 3375473) (lf 3375473)))) (node (node (node (lf 565253) (lf 16911876103) (lf 990900775981645894) (lf 565253)) (node (lf 88859811120685952419553286) (lf 16912908372) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 121509793800333) (lf 140752723427366) (lf 121509793800333) (lf 121509793800333)) (node (lf 141303419314385) (lf 8560172037099036901396) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 96217938927759) (lf 1144046255808168048) (lf 96217938927759) (lf 96217938927759)) (node (lf 131404458762415) (lf 1144027567533047886) (lf 131404458762415) (lf 131404458762415)) (node (lf 52232775721031) (lf 5903633720499123699724) (lf 52232775721031) (lf 52232775721031)) (node (lf 115457101795695841518534718) (lf 8117540252421261557782) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 7895918115861830975622) (lf 1135032461026951198) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416516248) (lf 138552290508878) (lf 12416516248) (lf 12416516248)) (node (lf 140752254009504) (lf 8560280119092047478796) (lf 140752254009504) (lf 140752254009504)) (node (lf 3162439) (lf 7674728328156437577760) (lf 3162439) (lf 3162439))) (node (node (lf 52229017165839) (lf 139654889570430) (lf 52229017165839) (lf 52229017165839)) (node (lf 98531217821735768226848774) (lf 1022438071088152588) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1080992018976014504) (lf 8117450176030667472910) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3219847) (lf 1153035865627951152) (lf 3219847) (lf 3219847)))) (node (node (node (lf 204817) (lf 139650460008455) (lf 140751984640088) (lf 204817)) (node (lf 3825606697) (lf 1144046258828066928) (lf 3825606697) (lf 3825606697)) (node (lf 100949364581849158054887438) (lf 1022431477776384068) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2007219) (lf 5903651740395191353366) (lf 2007219) (lf 2007219))) (node (node (lf 5435957261) (lf 138550009118750) (lf 5435957261) (lf 5435957261)) (node (lf 11216124826914795094032) (lf 1144039662160953444) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9076770979996205891734) (lf 1153006176397639692) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3547567) (lf 747682206847385626) (lf 3547567) (lf 3547567))) (node (node (lf 10805780631) (lf 1144009974407479342) (lf 10805780631) (lf 10805780631)) (node (lf 34638307647519) (lf 1144040757645852756) (lf 34638307647519) (lf 34638307647519)) (node (lf 134705812644037) (lf 5903633721598635327502) (lf 134705812644037) (lf 134705812644037)) (node (lf 3260753) (lf 1153042461624074272) (lf 3260753) (lf 3260753))) (node (node (lf 105014166282395) (lf 7896134300734210031662) (lf 105014166282395) (lf 105014166282395)) (node (lf 5973286983) (lf 124804099981326) (lf 5973286983) (lf 5973286983)) (node (lf 7584194661) (lf 5682272796012252938260) (lf 7584194661) (lf 7584194661)) (node (lf 927828393717252126) (lf 1153029269094957112) (lf 927828393717252126) (lf 927828393717252126)))) (node (node (node (lf 1384601) (lf 1144027564110495822) (lf 1384601) (lf 1384601)) (node (lf 12550774955) (lf 138552290164790) (lf 12550774955) (lf 12550774955)) (node (lf 62127843434573) (lf 124809066037336) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023543) (lf 7969714098252183502870) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 86867056181278) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 112158239785036) (lf 12148170899) (lf 12148170899)) (node (lf 14161633435) (lf 7010555458514021908492) (lf 14161633435) (lf 14161633435)) (node (lf 3162391) (lf 1153040262198132762) (lf 3162391) (lf 3162391))) (node (node (lf 12550627475) (lf 139649520484406) (lf 12550627475) (lf 12550627475)) (node (lf 4228325425) (lf 1035953266674679908) (lf 4228325425) (lf 4228325425)) (node (lf 108203214782563297027211302) (lf 1153006176531857422) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3375461) (lf 828753597209968678) (lf 3375461) (lf 3375461))) (node (node (lf 10805829785) (lf 9372026949020989390894) (lf 10805829785) (lf 10805829785)) (node (lf 15638077641) (lf 1022425977131155478) (lf 15638077641) (lf 15638077641)) (node (lf 7584211023) (lf 8117261028144852451348) (lf 7584211023) (lf 7584211023)) (node (lf 113261241491534) (lf 882809986878046270) (lf 113261241491534) (lf 113261241491534))))) (node (node (node (node (lf 1335431) (lf 125356406251620) (lf 1153040265016705092) (lf 1335431)) (node (lf 99517413531813) (lf 139650460450942) (lf 99517413531813) (lf 99517413531813)) (node (lf 100344827885064449117683724) (lf 1044959918857977888) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13577312605488510992464) (lf 7010591491709087449108) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 112711552835723) (lf 1035953267681312868) (lf 112711552835723) (lf 112711552835723)) (node (lf 34637904994343) (lf 963882482926272588) (lf 34637904994343) (lf 34637904994343)) (node (lf 1728707) (lf 5682263784414951669772) (lf 1728707) (lf 1728707)) (node (lf 13872496542763149099064) (lf 828744801116946454) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 98966046916740) (lf 963857187447930910) (lf 98966046916740) (lf 98966046916740)) (node (lf 93696104730989123407855654) (lf 138552290213966) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 17248788697) (lf 7969876222341210996748) (lf 17248788697) (lf 17248788697)) (node (lf 3522871) (lf 7674674284960909033504) (lf 3522871) (lf 3522871))) (node (node (lf 6241296397) (lf 1080981569856733270) (lf 6241296397) (lf 6241296397)) (node (lf 97926681115941660810297348) (lf 1022399588180606988) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500738601) (lf 8560081961807954444302) (lf 66527500738601) (lf 66527500738601)) (node (lf 3482023) (lf 855780692532379696) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1613957) (lf 12483354708) (lf 8117540284307098763344) (lf 1613957)) (node (lf 783718705347707014) (lf 117659824750678) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8117504253868195217548) (lf 1022431476434206768) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9445818464107210014928) (lf 8117504222524730900500) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 6420178585566483398790) (lf 139654889193477) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015105872015) (lf 131953878499412) (lf 105015105872015) (lf 105015105872015)) (node (lf 103367511432038939215151174) (lf 7969669056758351577100) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310388927) (lf 1044917583902130198) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1253401) (lf 1080950780041494558) (lf 1253401) (lf 1253401)) (node (lf 104466155454634) (lf 1080981565829988436) (lf 104466155454634) (lf 104466155454634)) (node (lf 843875) (lf 5534689832924518449166) (lf 843875) (lf 843875)) (node (lf 3342663) (lf 1153029267484344352) (lf 3342663) (lf 3342663))) (node (node (lf 52228882915351) (lf 927837185984872494) (lf 52228882915351) (lf 52228882915351)) (node (lf 118211393151171) (lf 1022398488803180558) (lf 118211393151171) (lf 118211393151171)) (node (lf 1958125) (lf 1153030365788028942) (lf 1958125) (lf 1958125)) (node (lf 3408255) (lf 1153042462697816112) (lf 3408255) (lf 3408255)))) (node (node (node (lf 79791760605869320014184452) (lf 138552156397644) (lf 1153049062720471132) (lf 79791760605869320014184452)) (node (lf 11879653543) (lf 112162668904502) (lf 11879653543) (lf 11879653543)) (node (lf 114912858300559) (lf 1044959921273897028) (lf 114912858300559) (lf 114912858300559)) (node (lf 1859795) (lf 7674539171474529533974) (lf 1859795) (lf 1859795))) (node (node (lf 9731956877) (lf 1135002774212558878) (lf 9731956877) (lf 9731956877)) (node (lf 132503030849705) (lf 1144040761672581222) (lf 132503030849705) (lf 132503030849705)) (node (lf 66526426882133) (lf 7231844329804901122060) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227913) (lf 792718203121172506) (lf 3227913) (lf 3227913))) (node (node (lf 12416393365) (lf 125356406571108) (lf 12416393365) (lf 12416393365)) (node (lf 105015911243935) (lf 16912416852) (lf 105015911243935) (lf 105015911243935)) (node (lf 134706081079461) (lf 7305586271203111387150) (lf 134706081079461) (lf 134706081079461)) (node (lf 3490133) (lf 8117360116132747804708) (lf 3490133) (lf 3490133))) (node (node (lf 87421577519247) (lf 1080959575597416494) (lf 87421577519247) (lf 87421577519247)) (node (lf 7047028805) (lf 1022405086275698708) (lf 7047028805) (lf 7047028805)) (node (lf 16980517101) (lf 7010438369321756573716) (lf 16980517101) (lf 16980517101)) (node (lf 963857190736281630) (lf 891813887597920312) (lf 963857190736281630) (lf 963857190736281630)))) (node (node (node (lf 1138699) (lf 8053751813) (lf 1138699) (lf 1138699)) (node (lf 11745452171) (lf 139646433132598) (lf 11745452171) (lf 11745452171)) (node (lf 14027448525) (lf 140752723869788) (lf 14027448525) (lf 14027448525)) (node (lf 8121147447) (lf 1153009475603660822) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 1144001175226859550) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740181) (lf 8855401037858544992332) (lf 101716973740181) (lf 101716973740181)) (node (lf 120960373571738) (lf 8117360102938608271372) (lf 120960373571738) (lf 120960373571738)) (node (lf 3293463) (lf 140747823890458) (lf 3293463) (lf 3293463))) (node (node (lf 2214813709) (lf 126456320852070) (lf 2214813709) (lf 2214813709)) (node (lf 466977) (lf 1135039062794436708) (lf 466977) (lf 466977)) (node (lf 131407143297191) (lf 7010483402019495477262) (lf 131407143297191) (lf 131407143297191)) (node (lf 3506533) (lf 8117423167627042734118) (lf 3506533) (lf 3506533))) (node (node (lf 2617548835) (lf 113261777895478) (lf 2617548835) (lf 2617548835)) (node (lf 5302231115) (lf 124804636852246) (lf 5302231115) (lf 5302231115)) (node (lf 7449927727) (lf 6493974571253223391252) (lf 7449927727) (lf 7449927727)) (node (lf 131952938975237) (lf 936853182406590526) (lf 131952938975237) (lf 131952938975237))))) (node (node (node (node (lf 1597579) (lf 16912908421) (lf 140750642462788) (lf 1597579)) (node (lf 8412490009117514285188) (lf 113261777944654) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912724082829) (lf 140752723410980) (lf 114912724082829) (lf 114912724082829)) (node (lf 141303419363505) (lf 828743701605318676) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 918828891447050372) (lf 1080990361923141639) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 91277957943850287122137102) (lf 1144026468021420108) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 51133264076821) (lf 7010429357724455305228) (lf 51133264076821) (lf 51133264076821)) (node (lf 140754468896988) (lf 855766398881218582) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 84022336846697872777953286) (lf 138549068988446) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1515577) (lf 8855401038958056620110) (lf 1515577) (lf 1515577)) (node (lf 17248788641) (lf 891789698342109196) (lf 17248788641) (lf 17248788641)) (node (lf 3350935) (lf 8560118000500578123808) (lf 3350935) (lf 3350935))) (node (node (lf 18144022454295) (lf 1144039661221429348) (lf 18144022454295) (lf 18144022454295)) (node (lf 8412634141899923931268) (lf 1022408384273760268) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789404901) (lf 7674674275065304383502) (lf 132506789404901) (lf 132506789404901)) (node (lf 3252619) (lf 8117450194722365145136) (lf 3252619) (lf 3252619)))) (node (node (node (lf 319495) (lf 126456320548966) (lf 990906273539784784) (lf 319495)) (node (lf 1035923583015338118) (lf 1080989266974998628) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898083468) (lf 140752723509296) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9445818464106941382832) (lf 8117540251321749930004) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 7600842271574514024582) (lf 783720903766032414) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8781442908838841073806) (lf 1026938375267713110) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804250415303) (lf 1153003977374351372) (lf 135804250415303) (lf 135804250415303)) (node (lf 140754603065534) (lf 6789122479731647971354) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 5972893719) (lf 1144052854421438494) (lf 5972893719) (lf 5972893719)) (node (lf 855786745484361882) (lf 1035953265466703956) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1859747) (lf 6789068429939049660430) (lf 1859747) (lf 1859747)) (node (lf 3457357) (lf 8117504229121800667168) (lf 3457357) (lf 3457357))) (node (node (lf 34636696838159) (lf 138550142484526) (lf 34636696838159) (lf 34636696838159)) (node (lf 7896134315035445444742) (lf 1022408384407977998) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958115) (lf 972855591146553358) (lf 1958115) (lf 1958115)) (node (lf 113258623778823) (lf 8117423177522647384120) (lf 113258623778823) (lf 113258623778823)))) (node (node (node (lf 1646727) (lf 963883575726948357) (lf 1646727) (lf 1646727)) (node (lf 12416524453) (lf 139650460008502) (lf 12416524453) (lf 12416524453)) (node (lf 131405532684431) (lf 124807858077766) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007157) (lf 8559982887014198624278) (lf 2007157) (lf 2007157))) (node (node (lf 10805715085) (lf 1035926880945750046) (lf 10805715085) (lf 10805715085)) (node (lf 797232803100295312) (lf 16912957560) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12691760790363645214744) (lf 720652912501719052) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3195149) (lf 828747000140202010) (lf 3195149) (lf 3195149))) (node (node (lf 14564139161) (lf 139650057732222) (lf 14564139161) (lf 14564139161)) (node (lf 105015844126878) (lf 8855464093750886432854) (lf 105015844126878) (lf 105015844126878)) (node (lf 9003074085041039229092) (lf 8559964868217642598414) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227993) (lf 6789194543922755797030) (lf 3227993) (lf 3227993))) (node (node (lf 720663361889681550) (lf 8486529190285791756334) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 13490512069) (lf 1022431474555158548) (lf 13490512069) (lf 13490512069)) (node (lf 15906676941) (lf 675621314274443284) (lf 15906676941) (lf 15906676941)) (node (lf 138549069406238) (lf 8117540271112959230008) (lf 138549069406238) (lf 138549069406238)))) (node (node (node (lf 10403029131) (lf 139646903238740) (lf 10403029131) (lf 10403029131)) (node (lf 95119232770189) (lf 1035953265466703926) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448465) (lf 5534662810227242549260) (lf 14027448465) (lf 14027448465)) (node (lf 7986798679) (lf 747680007824130070) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013723795) (lf 1035930179480633374) (lf 12013723795) (lf 12013723795)) (node (lf 134702322458773) (lf 1026932873280389196) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810637) (lf 7231952416195958210572) (lf 1810637) (lf 1810637)) (node (lf 3195173) (lf 8560036935707285307424) (lf 3195173) (lf 3195173))) (node (node (lf 221205) (lf 139650460385406) (lf 221205) (lf 221205)) (node (lf 4765294659) (lf 1144052859119059044) (lf 4765294659) (lf 4765294659)) (node (lf 8781695141208057757862) (lf 720654012013346830) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457383) (lf 1153030367398641702) (lf 3457383) (lf 3457383))) (node (node (lf 11476967587) (lf 131953475846198) (lf 11476967587) (lf 11476967587)) (node (lf 13758980235) (lf 124804905287706) (lf 13758980235) (lf 13758980235)) (node (lf 16175194343) (lf 7969714097152671875092) (lf 16175194343) (lf 16175194343)) (node (lf 11543707653) (lf 1153040264614051902) (lf 11543707653) (lf 11543707653)))))))
set_option maxRecDepth 524288 in
private def p29283 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x463e7038ce302fa3b328c6c60308fa18f2715c5ff0c711d263cb87489a2738ac68981891e5512f625e865ca31700c401a82d504d60a32385c5c30c790a7e2fb868104521c2c14f51898c0611f431b477d8bfe15f23a3c77d0f4e1d1a3bac7970ee945be2f9856a8daf1e7c36b805688e711cc8b78056a2e7015c8b9820aa30f13040f2479b8eba1bbe3d686ee8c8f1ec43cd86468dd31ebc374518581de04828c1c153025946061e1846aa2ff122403a47138f4e1c4a3cec7a70f3a191a3afc79f0ebd1b8e3d686e2a2fb0d1c52e50e58cfe12dc872856a8dbf1ebc36f517b82ba45e60728074a2ef039c03a5175871e12928b9c6ff0da91b6602b86d90ec145be8b786d6a2e31d7c8b7c79f0e9945b60af8074a2d70b548b4c6050581459e2488389077d4596306840322c71b048b0c65309e1455e27a84f30b82455a88cc60f22311aee34286070d750c76341831c8eb31e9c3ac515f81d201d28aec7150eff1e5c3bf515b8b7613c28acc4f922af194c3605155a206172a3a1c7b50e85439e29b90e6a2a719e42f986a6a2a3036c05c431d823a0c728a7c3a90ad545360b6833a88cb11e4232511187f210d2832c3eb00e9417e82f833d20ca0bc4888514b8db2015a82fc5c904f209ec82f471d8ed21c728a4c3590d7d451e2ba85aaa28b17b435347878f0e16d28a1c6010d714506280869f220f193427842e385c629444ad8501220d44be34386b8a21b0cfc83ec65b05e20bcc50ed10d09f11ece24b802685c70b8c528895b0a021b4613785e5225e0cda171d141066a294428086c50d92294c52586990bda0b8c3d986d10e721dbc4ad85e50d4628b4326866709e229041fa83fd0b9e287427e907ca2834504528506389ea13cc2e49062a283140427a84f30b7644fe32686a2a27b11bc30d513b84ea0b8289cc2750b9544de13a83590c1e1b0432a833ea26b02d4233513384ea0d6430783371403195436042e385c62802843c1710812421c89846ad8d321ab2898c27b02e20cf2897c64f0d4544ae30086bea253180c85d51238cfa1aaa890c0fd026943860b6833c94032804356481986b61b02171c81904de256a170c2e300d60b8240cd12314a644ac51b91211032100c1788a230a1243844715121a2524482896c1eb1ccd44a6896912314a6194c894512da25628dc8918a530b821834511850911c605b41ad9087067d44ae248912b0b824482895d12314a61a1c894c6b90d8a2942870c35b21c1134611882c48997134432984ca8d5317ec34c867d06a21aa2892c6030b95448e891833d0cb60bc48928a370a0e41b45115127880a1004013512590320caa891d127146e448c511850d2249449e285912582da238a891c40309224486278850114a1447e34c86790be61aa22b7c5370add447629d8609077a1a242c0481d87f243ea40cc4070812172440e8819221e009c88dc2f3067944661ac86baa22f096c12a855ea22b14ec29f82388f0b1b443c285b4a227176c860828b05aa08e2888c2f3221b1024886510f811a05bc886c407004d0fee1ff83fb004d442e32e838b811a0e2c0828026a213179414551078bca1a82882c5850ad943a687487b8a20714f429f8026a20319ec28386a68e7f1e5c39f50ff8a0a178c35050fd82ca05a4013478fa0ce1e3a87dc5e7217543e62f690f78d321aa287ac5390cce17742af50f39e5a38b40c48d14a1e3081411f50ef816a09d41ab82c0a1db09d416050eb8a72178485d470f82da0caa367c6cf0e1d28061a38a008e1715b438590e98f4e1df2873c3a90add43963bf87970eb5438e07082e4a1c305b419f46a78d321a9a386c7970e19437e38687970f75437605f80bd003601a409750db808e08dc305909a8db31e3436c50d987020f02185c03504aa07f411043018602193c18550d7808e095c1548236a1ab124427950d381f603e432e50d185d60cda867c6550cb61322866d0cd1e06094c78850cd849e094478f50cb8066055c03a50c98aea0f9485950c78a7615dc2e550c583fa087a861c049070e0fe41df50c184ae095414550bfa17e3cd41e98f42a17f0f6c1eb8f2ea17b0f7c1f08434a17709bc2e550af84d642ba859c0472165044607b8110a1730d7c3078362a16f09ac2f390b587fa172a859c23b004a0f0a858c15b03e542be30582bea15b01241f28074a1573d5430a8f44a15304140188112a14f14ec342865ca14b03dc17c8110a147026c04e85e70515428606f81f2a13f18c419780710b5942761f7862f0b59026e018809a8dff1ebc37f509b84aa011c0fe823aa133011c12b823c8e5f1eb4397509784de0a44145833d00fe038404e50958bba199c34e50938d3219f41a986aea1230fbc03a478981ea045a366c7410b6a1b343c4508f8c2211aa846c16702d6009a845c49120d213e4844c4070781421e32d84f8a10b09e413d905da0ba13e2841c3b7004d42061758308a0ff078415681dea0fb14d41c886650836152404882090521157629c855ca0f70ce419d864f20f316f435150778de61e7c37250758c9a13da391c6cf0e4541ce08e81c6a0e31244837c40309e141b620184f8a0d71b8c3d6874aa0d3100c195c49109f10ca6195806f0651419e3da87b2a0cb13dc831c65b0679418624884f0a0bf13dc82ec4970932009a82dc387078d169e034806f05cd16962d280730b4d) (ReplayFast.packedGroup 6 0x47ae33591eaa37746ec19e52718d7a493e35f8655249d49be29d926d8d121972913c609244d49ae335855ca4d301f401350938bf2424a933c11d0973135c25c526589ae1292931c14d02594986175833ca4bf086c2af525da1d246528aec6890af91a063408229232a0c5e8ae8316a4b70bac19c52598ed21a4a92bc6d70dc949562e4828ea4a7054c099525184b208f2927c5c3066d45560b8816f066a4552885c6b50d66442c85d51ad951214044ff86692359493628085e3227e472a925c15b065d4926259902ea48f0bac18252458d0e1b02921c65d05e2443a920ceb1034e36fa91fc14f0259482e247920aa47b086c91dc5e10ac948e630885caa35b46b4351523784de0cda91ac2eb0cb948ce13a8366a463021c05f522f84de4342916c081013548ae264851508c148863389220a453084414551cb87fa472a913c3bd08c148961c2839ca4471a1430386b8a4430d34355521f8eea151290ec583074e15ea90dc0a71b5948662c1921789aa1a3a90ac381077d477e28291dea427181c34283e307e215ea908c25b046d483e17b8114876701c483483b309ca45bc265520d83e614c2905c4d7096d48262ee86670d35481e3d6868f1e931db43d04f3b9e923cec2598e76a40b177c1cd855ca40709d41625201863e0c0a8f0c5dd23c147fe04280b6a3fb097c19751fb81fa47e60a8812ca3ef19842c386908e131b6c384822aa3eb0b041618273047547ce13a8336a3e3021405f51ef8a0241c28f6c587229f174c8a751eb84360c0a872d0e520b147a612982470f3d479e1c8901ca3cb048c8f1c6ef0da54786333855ca3bf178c34d51dd810a45428edc085017147662dd869aa3af03f40b951d588ee0fe423051d38c1e44ba8e8c60f0d7d1d5e25287570eed473e0f58f48a39b100c28084f0a393037405e51b98c1a44ba8d6c5e512d1469628a84f0a30b170435c518184ca16a28b7c0fd0259125626584c9092a04b28a7c3910a89448e13285aca227036c05e44638b82118a872cfe90d1a413a86ec3810785429630686b8a147135c3474473808211ca84fc0432391422e00991808f6b14dc87247b1808e444a3d7c03121450a7e29b829e8f5b19fc8a747a784c6427a3d2c04921151e7e29b91b88f2f1a648d64795831a46923c6c03d23091e2e29b916e8f0f011486e44d184e613423c1c69922451de60ab90a48a8b14d42a2456b8a6e15aa106c02d0419082e016820a872b00bc1ca4393805e0e4a1cbc02f072d02560148094824700f40914121807a0482092c03d0249047e01e811e821b00ac08640a9807602a2056c03b015902ae01d80aa845b00fc116422b807e08aa117c03f045d0eb602083ac875701041d543af80820eba355c6990d5515b629b856c8e771ec439d47538f621d4a3b8c7b10ee11db63da87788e571e3439547018f1a1c023a7c78d0f051b9e3c686e68e671e343a747298f1a1cca392c79f0e511bce3cf86f28e2f1c9438b47578eda1d5a3a0c76d0e811bee3b686fa8ee71e5c3c3476b8f2e1e523b4c7a70f491d563d387548ec71e9c3b9471f8e3e1daa3a8c71f0ec51cde38f87508e4f1c7c39b47118ed21c42384c7690e111c0e3b487028e0b1ebc39346dd8f5a1c122dac78b0b69015e36e80568db71b6c02b46d58daa015a369c6d300ad44162f5853722091abe34c86ae8a8f14d42a345498a6a1522844c049211111560248454a36f010c8db5183808a460a8a8c04322a11df629d877ca34711e48d151998bb246628b3c04922cd45ae135916aa293183c8a450f1808e43c286dc25521b5445e29c9116a1b3012486c510984de4422877c61121dd44860229120a20317e488050c584aa4312864c25b219104460198110a13b099c84e4237808e08da11cc047047108ee023823a847f011c11f43c380920f0a1e3c049078d0f0602483c0877f01241df43c580920f1282dc04920b508f6023823c843f00d410f409f8062027a04ec0310139081e29f8206871b14f41c641178066045a089c033022502ee02180ba817f010c05f45818a7616023c4c0330f1104be022812e826301140984135808a04d2099c045026502f602180bc816f010c05b40b9808602e2050c031014104560198114825b01140964119806604622afc5390abd158e29c85628aff14ec2bf457d8a7615f22bdc53b0af5087601a821c844700d41114221806a08821cfc037073d0e7601b839c874700dc1d143a1806e0e821d2c0370749158629c85608acb14e42b244578086115a8c5c5db231544560239114a39713fc278447381aa0f3423951c9816e021c8e3c0890b95471675d9051096241628e1cfbb1f661a347c851c1934e0b244a651bf93e20b245c551bd878614f41c4865ca377171c13d82790cba124e2498495004d46e62f9856c88af037422b91b688ab115484451b7811202e28dac043008e0afa8d9d1b30a0e143449451b3922646c62858b22a35f012426551ad8bee19e435750539b5a0a647bd4f5da0a63d742a19018a3573b640bb8cfaa353388c0ba8ee0a303007c2029180a34f343c71381891e4d46960ba81891991468e30191a187f2119a8cfd19f031a0644654519f9c8a0624696519d99aa37ec0cb8f26a3373b1c73881b31af9466630184790c79465e833876ea32b14dc2fb8681045215b28c9c60308fa11a28c8c2291ed1)) (q (ReplayFast.packedGroup 6 0xc025804d021a1bb43a884de85ff0e5c0208db7084a13046e08101007e36343c482ff05fa19ac6c38da50f8636cc43a8dcd04b6451a43ac68d0a8622723e1c38107410e5e0208db7084a13046e084ad007e363403983b507ca0f841ef909b047637346d98d870042150c1cb84a11a964c6c2984397800a012c02684df072e1cae3958760884b00fc6c680411b6e43246e687c31b821094038807307be04c46d980f51a96128443d868d065e3692212c7c31b8201046db803f1b1a43246e688750262053c0a681511a963694346887b0942127c6d98dc707020e74212853090eb040401180f51a96206c33583a11b66128443d88750d1a150c6d282fb1b0d206e01f8d8d262e3694346881a8f8701046db8153098b0f8c2744101807e36340208db717a604040a984c107c604c4011932d0af20f0a1c4c40308cd04060808d83029e370401f8d8d008236dc0228bd3098a15d42bc8dcd265a04c409683b503a636b41c4924b1b4a0dbc3468d990f8645e2262c03f1b1a01046db8bd31106008c01080ff0476131403983c29107053c01f8d8d008236dc5e98131025a13140e982051b5a08ec1c4c25704b236641b78da4820301046db8bd32732131444180411b6e2f4c9cc803f1b1a15e432e8389265a13140f4810102623694038837b21ae0efc2988d99046a11f494744c5898a131c32e5399807e36349cc820521ae4afc6d250d786f60dc46cc90d71b594e6612b82591b320dec6d2410182a24c5c09882ef02021972441cdc1007e36340208db721ba36cc84d90c91b0e158c6e6854310ea220c26b889ca72f096411d539581ea0534098539383fa08729c8c0e101354e3e1788279066d48462c092110af54e362b282610ab94e2e096870f02614e262f38290a673198499c538781c203a421c538581b247fa310c62d0c42172a0f3c0450086079a9bec16d20fa4df23d9c5c904f21ecc2785383a10a0cf29c0c16d26ff0ff427f84f4a6fb05b419f90858b9242129bdc3470f060c8492c87b8a69319f487b47ad8d8e4d22320c5d724f918fe32085b70c7d14de29b87aca6f33c24792836f1e2d481e2f785370b12481a9bbceb91fd24dd60a88132a6e713e49b8c5c906794dbe034812ca6db1354266536b84224cfa9b4c3bd0d1213229b3c5e1051d4d962c8868ea6c7178c28186a2a6c31ee43b4868ea6bf0ff4195535d82da41b29adc40308c11b0e361869ca6b30d1c87b535784ba0b7a9aad3370d1d4d4e3478f490ad54d46348934f8ed21e4a9a6c59f0bfe18da9a5c1ef09ce14c29a4c601225d4d1e34684a4a68b4abc87b534388361d043bb534184ce0cba998c5ed0ce2164499890f6a22311dc888507386a641ca900c7bb0f721dd43b485470d2208249005335a66a1eea99fc2eb21020c0c0ab8112a67b195419e533b8436178414547918ee21e423d0c7a10f714ce62c88544a66f1dc43d1521fa43e1ea2943c775250d4cd63b58618a66705b41b3525f8bc2497a998c78f0c2d049e010801b024e4aea997d0d326354a661e183bf21864a62996c10101fe1972995c07d01ae026c04e92d9016e4ca61fc861124f14c9e30582bca64b00840e8923ea64703640e681f2a64303bc086443f887e16ec21b531f8866108c2e5531d85e209e419e531b82aa044a98cc56904594c5e0a8825906594c5637786dd023e08ac0ce8295016d4c4e01480cf0da51c9e2ea85aa8df319ac2b244698e4e1be2231c46308d14c46020803d1d4d1c4630386c0859f1b6c38882cea61f0d2c1a18a5ea51f01bc94751a18c1a4682986c60f06ba1afa985c5b70b8210ea93cc5e724f14c2630a9058a60f057c197530589221322981c0fd23054c0607a8112a5ff01cc17252fd8b76172414552fb8bca4be633486a2883f107c21685caa5ef051407784b302454bd61fe843aa5e7007c04e52f19e52070473352ef82061972100c20104414bb612a8236a5d7154c2d752e981ee044a973c5750b594b9628780ab25c71b9c3b352e180fe027296fc3c125bb1a2426652db8bc2172c13f855e815b01e405652d980fa035c05c52d784ba088296ac25f043d1b960d3813b259603cc37286f30241419601b9064a5a70d8405a8362a5a312943a987a2a58b4b1419747a18ed21a422d8c6610ce21a443d487a10eea419c2a285b121ed4b3e33b867514f94b3606380c51e114b2e03d80aaa593034c0648d72a58f180c23352c582ae0c22615cc5d185615a463852c380e201cc19752b580d64ad2960c49109994afe0a8832ea57b294c3318a308e3f1c7c37c52bb8926133295cc679223e43a43c552b78caa196c26652b580d20cba959c071065d43761ef90dca56319e488f91f7255f1da43dc52ad83ee082a955c281043d4aa615680db05bd4a9e1759233867a48cc19c52a582b20462951c26f06754a86327833ca53f037c050529d829e04ca94dc0d901791ba637486f0a53318242e552978cd20bac34e85bd06794a5608e8e66a4cf123c93352938ba61522948c34523594a3e03482e4a51b19c4355528b81fa04ba944c5c3067d4a1e1048546a50b182434483bd0af54a0e1f885aea5030d4c3c1527f86aa1aaa356c3550bf61ab293ec6690d3949ee135828ea4f309ac2e552778c1e0d6436045498722152293ac21b061149ce19086928d9f449c2e545b5814e0fdc15086cf0b69) (ReplayFast.packedGroup 6 0x424a3cfc6790f3d1e3609c878c8f1719e43c5477980661de2a53c0d7294d502e03e940aa977055497453f781b64fda026c03b00991f0e1ef87c2a77f035c9df47118d0a1c4291ec66b247948561ef921488ab0f8422a50db83fa436a86cc3df21b1431601a90c4a973184405a82c4a96f069c0d58da2a90b0bbca4254b586421a4293dc2d524f552ce1fe9060a2db098c8b654b184ba0a0417354af898604c2a2ec39d28ba0e82a56c3d901aa1b4aa55c0e3014152a61f684e88aa70fac2a954a780fa4b64a52c611016d528e30891fea4d70084098421d843a49ac10f54a18c060b928e3c0db01764fdc8e3427784ee0ae48e3549f8aea0f02a4ec5bb08cd526e131928f065d52662238470a92f176c31d5495895e1382271c14b0d1a138aa49c0e12071524606d91fea91f030c03c8447282e41ae8358470a91b038c21592e0a91716dc2e1828aa913037405d509184ca4242a43c08d0116172aa42c2ed004d4bb60fe92eca907180c1fc85d90b95520682e947f82de009a8bbc14f22ed51f61e9849d081a1cae3958392a8f70a9ca3cc0db213d51de1fb8414a8eb14f429d86570ca21324a39c3e1078151c630786b90ca2172aa25c15503e50b0ea0980f328950aee16185c305751b662ee86d8a8db43443349078a8cb519421a52818a164a0221bc4370876177c3e141c9a8da0722a37c0d923b54a06940907328db1bec3de546b8c921954182546982aa044c97480fb09ed519e06f903980fe026a814c67f09ae481a6dfcdbf2072111481454658bce026c21f54638bfe15ea3dac3a90b0e1ed2a16c3d306fe110ca165461a296517e3b084e0a1bb118c86e92e321861824233471d873a4b8c1c18460823f0c9438e811ea8330efca0c83c2a5df0414977545d8bbe157aa2dc27f0b955166006820ca8af01bc03581f2a8ab107c04e545387c601d2a0ac07b282951462058470a89f06740f953d981c64f62149c3ef0bc218942d74289851216f4149544d88d20eb2a25d077023d154e2a985aaa8930734995472b8e56137aa23c3e50785511606f9443885e0272a20c0df013950fe06f809aa5c70e041ef839c8a27032422380ab25c6144aa1ec687280d50ee13380748e3b1c7437b543983964a2aa1bc079018602aaa1ac5d50c7150ce1f183bea86303f4098542f80fa035c04e542d896a0eaaa15d2d906ae4efa3f1c26121591f863f187e100e950a630686bea84f01fc3d7542581ee4feaa11c011002a01d2a10c00f002601d217dd0d302250bd617d82f50cb9507e1e6844308e1507613385aaa83706ac59a54198c1215f2040c0810106172aa0bc447035e02aa9c9c2552725505622280aaa82706cc965541183a24caaa07c1db23fd025603c840f01294e762ed939ca81b054c945540b81ae026aa04c03101be01d2a03c60d0d8150161c283a28563117422f85ca854f0a9c15885caa80712cc09052e780de01c4973540187ca15d484452eb87d64baa9ffc02504414ff600f80baa7f7056408953f9848607dc10653f7810e0a9c05d42fd85fa0cc2848c0e921214fd61558239003a02ea9f9c07b01514fc60c58179192d4fbe0c7817917311dee145829101c202723b8c7710ef54fb61bb836d18814fae0429102a7d3195c83646e5818a1b9259fc5c7167d2d2e0628bca967f0a4496b828e960b2f5c0a28c109607162459f4a3f8a7628fc5a58391161229062c28b04947f16442c38b0307222d2251ec5390a7628f45208589147d4f569ea8c5707a631a29f3c6310b492f860a4814117c14f9606b807d016d2e8e0c78ba2a7c700d40188290a7bf171c32c85390a7e192c147828b10364f7a618c37706f230c296bc5390a7e4b5a9f0c11306094f7e1828220a603053498053a986ba1b02523d3a9148d4f76603837518094f6e29d853904ce4acc2d54b1189422c429ecc42b01394b169628328a7af00bc0168c1aa7ab0f6c1eb8c4ea2e707dc8b94bd5831605e45ea53d382ae4ba29e8d2af223d4f3e06580d317552ce62508b3396662ce29e6c02b005e2f729e5c0db055a0b929dcc18b27714f26009805901394f1e3288657099216fc2e2846117ae303c6068c11273e2c4460a53c585f243229e1c263065d4f069d28112a77f01f405d50c1a18208ea9dec5e50c964eee28086a2a773063c5ca53b78dea048263ac06b00d20cc25ffcc7502f62ffa998c5cf26612c4622184af16214ed60a793b383a607ca9d8c15502312d2e29c853b16a22d0e5a1858516954ebe09f84b1275b04843cd84dea75703dc08b53a98b0a292a9d3c3cd0da9432629c853f21914e9600d809ca747150c6054b3582760482599c5390a762cd42c38b32a743194432b84cc98e731642508c72a73f302c2508c10a73b0b7431e539b8a7214f41d05399813a01fc27c531785b6099c31c525f86262f9a40dc033103545e60ab8118a28f14e429d8b4716aa16145a750d78dba1b4a6c3c16b1b0d432612f82209b0f059c8814c6f82c613e25e9cc5f18de12cc5fb489d85aa18e2441c16310eb171432b84f8903703dc03f91028ddb171432b84f08db3199c35144258bda19c487b43978cd6497a026c03d009a358217fc6d909bd04362f0855c8203054c26084c4809b04040208db7084a13046e08397009a36cc3e1866b0a9e206c6e6404d85fe352c0208db7084a13046e084a1095a))) (q (q (ReplayFast.packedGroup 6 0x25b44ae86630cee0c841be87210ed21a4ca7284d7133a266c33594deaa8b42c4035924a903344cc19d86c505c23e4c40c9544853f162414f554583d6233a40cc3771f0a059419490d10b862064324933f05f2062c707433b8d8a0cec89b91c086771b1419d835906b64dfc843809f20c6147caa253bba10a4eeaaa2c2e1119e07aca7c55439da606947c6433b86760ce42e18a00aa8312c4494553f971654f65bb8587170154ee2c88b84aa5f0c8453e5159867e170c2e491588d2f194c27c45458a8a1a5c36553bba0fa0cf295ecedd1e3605dc6825109a51e3f8234bc6970a024bec52746978d2e294e28092fa9487062c0c78caa944f01a494792e1051d28167c58f89093e383234bd52f277614049d5880706524af49de85e504de1b643518a430c9e173c19b8a530b221a5c16382af21760234884877b07f2289c2f786190f261da4a728a04a21316442e7864d0412151c3b18775239a1e4c3d4861929ca17bc538469784de1794351864f066e0d5c36c93bd22120a3c104830b265642bc2d28fe50a8e38843ba849f0f521a5a9ddc26f0bca0cf432793baaa73020404e552f8a0254baa9bc18b031e3272a9ac6e3295954ce7c283791e2954be13785e50d46193c19b952f06cd54c63bd807f052154be13785e50d46193c870552d8b9e164499c952b8f2218622a2c5450d9554a61fc9134aa330e0c2e5550d81c202824d6c5b70b8210d24d4c38307451516a86850112be19a49b186a30b9a267c4d489ad131619942c883910a8a1dd43d49518aa470fa4a6c83a0a0f30bac3349079067954664cf89a9135a53944b755138be21862a86d5110d95542610a8026aa0f0e0c1ce550186ae53baa7ccebd03063342676c18f19d93e4e782851f29763e4a96ac0570e6e11c2908c55f0ac60f7c1c085df0739469e036919d80e207ca7c9cf951c1e3c1424f85251f25456e8d3919d031a064464f507b8cea135c349494f929e26a251dce1d1dba05f46824807aa32294a100c2010d8a5404a83826f2a510806a848341100e09bc19b864f040253e42f293ba84030d04137833b066e48bc0b495230c9e17949b1877b040201ac12e809d051d201ea8489af0682201c8f9864f0cb614048ad86a293df01241dd802693d701cc274480785c20d0496a95130652546440389ef2a2616944f5858906d63e3a403d50d02da0d0496a951306525434403938f067641ec19c81e7242209ec28b851f05e6009c1dd8a3aaa530d040b6833f2a4f195432d86c10b8213e2a92d0c5057a0b1412e94fcaa4722f445c834115220d149be893eaa430af415d861123b5546e0a9812ea99f169c7f0c0e503e528ee1708a3b09ae546c1b783711e153f4ea6784f09d273f8474984b51fa52dce2c48b72aa3f023403f843aaa3b3f7c70e84a11f95546e7c483731e315426a889508aa330c845025517a5c615741f2938c93d72a1c1a189eaa4234e3c19d83390b861954908551581d20b9a4f7c9ef06862a2aa89c9f306862a3a4a7c2c9129d544628086d8aa1f194c2e084f0a2a30af48a882c4a19f433c8c184d2aa1b54341a483451381543646c834311ed542e1ce938da71a16b42ae550986825404a84914d84de4532a84d5012a0f25741a0950585d605b419c55018d9644cca808343068a235aa81c6730bd616242b68f490d21540647a8349137d4d3e9a794b4a9ff0b14a7ec0db05cd40a63319028a21b421488654fb8efe15baa7cc93f068a2a428d1c5d90c060fe48d1846128161f0c21c51358c2244d29a4c347269153de13a8357067d4f8603f809ea50f164433085cf266a109416387bb250e0a2a840c2eb21014b56334938f05d648bc19c9081a7c203dc84092d506094f86175933f043e01bc12f93e0a9eb182c344857d0b02099ca79c3e50b5d53c62ed863c8e1b1c3438a522984da48a2a77c27521a153b61649334a70705b49c154eba3e202fc043833ca9d303d40975375a6ea04cc0a68304a9cf0ff42ec9154a9cb1644a5a54e387fa13d250ec65b05de2872a70c40322a9537e175913102de12448819234a9bb13cc27a849929b7102401354d9892e101c27854b58cee52d287dc3fd21f5535e01a80650066018c1978300a9ab4b1418154d38422081aa68c5d907fa472ca67c6570b95533699a867106ea531aa65c5db299309bc14554c78b221e8421254c584ce16ba99ac5ed0b9e10942c89334a32b161c8ca54c384d6176c2e551298bb6100c89441c98bf6143405381c90d5d530624891caa283140435085bb22814d469a88618a97f0074136877aa2ff121c8bf4b038b222c0a2dac5fd0b691cae1ea872a823f04f408f47b384f61eca9efc5b927bd4dee338937aa40f19fc90352db8a724b6a8dec0492379526603492e8a92b0f64a4c4513879e5252161c1b3058501ee03d8512a0e7142c839412780c6049a931c0f524c5499e3419266a69317b49a444e387ba138a8bbc04522ed50560649414a82f0324a0b5403827e500a04ac0c901290bf60ab82fca7eb036c9fa53178bb64c5a98cc249263147de33991f6a9630384a5854af82a652ba2a9c2610aa5527e1f2949ea857035ca1552eb84c24baaa5ec68724ed4ab612192aca673173c99c4b3f8b722cfa29bc5f50a6d4d362ea934c815b030c05652ab84ba4aaa966c0c925994b2606a92c8a3d319e48f450938a1a) (ReplayFast.packedGroup 6 0x8b2aa3d5470a3e146c7a05547a07e149c7a5554186de0dec793552d95920e5c507552b8b1219cc348551d84260e82a8cc3611f2953ce03493a4a9bf100c27a54d388de51daa58c40322693c3633285d12a56453a253c3711e190d7610985608217042c1ae84a7296152de1338396a9632b8c3648adca147198c851507b8cc641ea932c48f24c9510e30884030b954e7e1c89338a66f006c0895333839e07ca93cc61108c1481e1fe843d086a038c81c937ea14719d48514d019a02103467f509780e201bc2d74fe5a6fe536484647ab88de185a3c8c5ef0b22173c1c8846f26721e4430b44a7894e0d74085897e8f4705d476e477b8b4e4f0a07dc0fb09e51d4e52986ca8e47086c8df801f0ef51be62be94f30b01129e085835d0c261b2c28092fb142d0d7608586c512fa1b1408586f906ba2852246c2ed240d0df630386850af90d7636386c515be2b6c1be860f04d60d7499b86c10e2219443438ad524f22b1c1fc902915590df636289c714ba0d0c3638fe515be0c8456d866326661eac391837d0f461d4c2f8818b0326425c33194c123962b1c24684d7094d4cce33b83210d2253942c1839715993f5630692748df3042c37c86c514293f4e1f4839c8df3042c99986f902163f527c4c3fd1fa538667c48e192a394cee7a88d81038239d2903c26d29a53f5636386c515be2b6c7ea860f04d64cdc903939e9fab1b1448186c7251e3f840f58fd4a4eb0fe4aa352078cc6530493a8ac70c0e183426b8ad5240e2ab27eacfd515be0d7c52e93c306423c5237cc10b2666042c37c933b273f1b14135860f0d8e4dfc99bd3370a72178491e9519237d4cee37c86c70d8a042c99992eb0c1e49d48df933795be2b6c52e8a9d10322b3285ac273046a081a40cc6630722539499b93388df3042c999810b10321be4362810b138d1be63628adf0d8a1b1c56d85f105921b149bf90968abf1be485a855ea12f198c54e90970ba20e5c2c186190f2629743b494b4a6671b144be481982162062975c01f004605ca40cc6c70d8a240c4e38fe506be206293ac5e709fe0ff48e58fd3020a09c40b944b98cea12e284bd097153946fe91e8397216b0fac1ce509796da2b327f2cadb0592271a7eac9030692271a7e4c66b24e92db61c8952c84033f642078d048217042c36386c914aa080413a82eb067a042c36386c916da08027d8c5d921692db630288bd117253bc4d794e70bb62db27c9c1af1e29080608586c70d92080452a4f698d121df2783cc7521613b4e037806905bd2db6917826f117a22e4544d5310422443c8aa42018402042c91786c70d9226ba40cc34903d63e4a2a2c4d716d9080608586c90d8e08044d7433b9e1e3af40db8e628403042c36393331d05042e10085450d8a0cec40c8f690d661ad41ac835b02163b4a513cd3b038237423d7ce6f038235ea239c41108e9042e54491bf06423a0c7c282c704de07ac08592b527a642c48ff84731c0634ec0e091fb1ba111ce23985170f5e01fc9709443273e4c7a3d7c289051e16e427582f488e70654239801b01fa04145ec87af05ea06646094473a3f22f6403f87af050e4b847e984ef2395042e741810b260252ec7d892e8821709bc163933b1d060bac18083050c96289c292851f0a4e042c70e819b1e0e3272085c02b02163e240cc87c325d63f8c7ec8fe51faa094430a844308e5289e6fc8199032a3c6c669932b263e0a1c7088a2722dd3ec6aa58e109f13547424f84a31f912a2654482c9137d3da68998f689f0b24e416488d69ed31b1419d922f10323b4e52682c91365206689988189afb35f473881c11e9538466768e109c33386424e8e1a9c233c7473281c11ae933b6a5b8e97035e354a502cebf1e3a06dc73248199ed21ad419d881906663b4ca6b8a0529364a3c9748301060a085c10882830c960b9485d8059221d32be6e88e03038234ea5ecccdf190207046574a0586660d6c35a86c5140a0c7c7c2837719da2f6498094bb25d2552caa44bd99bee2f6428f8e110336326c783c0df21f64b82676c10906020c1410d864b04de06540cc8f890a2e147c7858ced19a212840368099074a3c1a7c4cf0d19ee149406f828725c23ec485d84a108423e7a7c2c93d064223d2502c35b0d6a09bc3628a05256a42c49e98f851bee33b66028195033233446768f0c9f0b062c5ec8193031e384464d8ceda63e4b82502cced1e06149428f94bb140933b60c58e0d26024ba4a6f806902b224f47c48ced09ae4b84a6089289da73da440c833306b61ad419d826f0d8a0ca439093ab1f0a4a3c7f08ed31bf2301c0ca8199103e334c78d828529624c7c84b4f85a7561b1439083291da63e1240ccf6906b61acc19d86c51d060ca43908819251e04647f095412a9b37e40bc8de8aa833a0c9478fe10e420ca4769926182fe3afa769c1eb11c93a0e137926090331b1419487211da63e34aa693b10232045c95293011032016c0938f892a823a0aaa6ce0d02ea3e1678185250a3e28127b4c33b245e1b147c283290e421c4484c8f691366280c1148a489f0b0ca43908f84aa9701a4a07513d8bde44f2aa4cf0f1cc607046b955438642540e11495029033550c781472194a20c84501433b8d8a0cec89991c086770cec36288190d660d6c390554788ee119aa6fcf8d03563a0a390c8cf03d6201440189a71356)) (q (ReplayFast.packedGroup 6 0x2b449aa8ac90bba199ca8b84fd15aa441c56b855f1582135c33a848f094a59043dc89c522022a9c8f3c4032c35283e56a850129b2102c9048ac9074613f48f3483f8ce21a9a2afc55f107b140456a455f892213c42dd94c12b762b2441e883f0abe283aaddcab5141e2b54add927d12ed590e2eb869aab77590c3648ad115a61e44add5645a49a2a62addd5bb1531590e5538491239a2b528f0c2732885129633187550ed212949b2868f071e478456456418cc619c4a76958515921ee43aa8769094a585c34753598cfa4d62b1fc391204158f68838ad48547095c10182a3046d52862338401288d45ce3a484528487090c8b9547981b651e4a5080bcac773ecc70a84a11f45487e8fb8587243d58e60aa8110ac6f0bcc19f563586e63f12b19ccd3032e37e2b18d61314a958be04f93e104f60cf2b16c069022958ae1b390d0ac530ee4345523984ea48e2ae1c60504d60b54ae155f18c0a09ac16a95f1051d570eae182beac471764b1155b58a7256d21cac3d707294b1e23e92c6a9db0d2ca7654958192525203dc1bb00f5049e02d8126aaf31754abc52938cca4a4a90ec6792439453e332914ea20f1b1488352018cc24802b13c5830b0e15ec5c4562580d616ba8cfc58716f1461649789330ee2235a8b0d19f1e96380c0cb8cdea20f14048b0869b220e19248c251618b6e16ec8b086b88abf19aca6c84f30abe085484655738d0a55cab11c4830c7958861f484e8a1731ae485c86bcac3f0474750561980e25862ab6c203047d4da62ee956c9c63127471852278922100c83893690a2a489ab0ed3e1013e1024195561b816a423a366c3f70d995866034848aac2f0e3c8f0c58323c158564998589127144f62e8913cac27042c8a0561185aa0afab07c2d5292d58362eb86c90d41576628084912bb21a8ab05c381073d582659d811d123d22762ed86051139581e2f68616aaf317fcabc46cf8c061b3a9d6c13f27591a7e334869eac0b13542965603842252fa9b2c66126c958061b081e2abff0114094917eabfb1014233527d8bca49f2594d0f7223e17e459455fb84d6181416a82bcabf3181415f55f788de2c5a8ecc4f309ea19348ec55e58bf65792afac26b057d57ce2dd85c10c7157c6a1782beabdf1a24305857cabdb4bac1e055eb8a5a52a429755e993360fec46755e788120272af2c5f913a9578e2e8913d0c32160c2c4839716e24a1459355e18c32185ca56868e8aff17fc2bf559989f641c427e8ae687f70d4cacc43998bbe0fec1cc8026a6cf09bc9b355df8e06137436d43bb89221a2493683bb09910e661cc8434ab2b565489755dd84de0b7aa84c66b2a11576e32986b8a4db14ec93655d98c921332883d1070d35575e2ff86890b3e15ea3b8d1950ee247b2a41c33d0cb2520aac1c6632b05573e00a95ce8d2f100c34b90a4abab03fc09a55ad8bfe56b29aac66307224d52accd2670a161d64acc55d38bfe12daae8c9ef0b01573e02d8114ab9b098c86555cb85d60c2407b933eab930edc1c655c7812210621ddc2ed143a0eec846526d892249b2ae2c02102e5499e2859266a9f74cb409a475ba9f61d6aae1d42f051956b62ea95acab83426c15e53558b224d5499c55bf822e0bcc19c55bda1a216f493e55bb87fa140c83055b982c643528f6c66323d956de12d823c8ad716242b551458ce245128d1c479234556d629d85a518f556ce03f9440ab630d5487b479da90e05ca24dc5910a6a19c434c86630f761ee43ba876909361e72ad7d2450b824182ad6c59f0c711e162fe83f70f0956ae2e1828eab5317542ae55a78bb60a32ad2d3bf03c5536ea6c94db09e1568e2fc850d0d4d56862c3879ea4334a1490c9368ab3f176c147521d8be615ba25bc67509ae123c3ac8769096e487485153f584ae4fd2acec0d90171566e97184caab331ee43c154059352501427c5597a0c2170489741098ba60422acac5c10655564e04f93e1010613daac8c16d21a91c7e38f850eab1f1a1c32e45118e3e1442ac6d57d217244baa84d56d2a114dc60b693710e1d558e24884cd03b21526ab1832a895700d4019830882130c7c1c886630ec61d542a4914f04121a341808109095553a60a694e8ab0b0d2cac2558b884a465c9cf504d9c924134250901cab1305b4a7b558789ae4deaac2c5fb21ed560e2c89339093a1a3a89cc6052271530e30294c2ab03095c16f557f8c1e44e2abec6870d794bfe03692feaaf73d3c72481891a6145661ad816d22b155e62cf863aaaef135c93952d18cc64b4493951e3a3c60482abac195198147ce1ac91f2aae7181c2bd55138592544aa3bc3e907491b363669476aae31a1c9d4556f859217c430d556d806e00d42b25509aa12157aab5c68709911d5e33183910eae4e7a9d4c60f275149ce33b92729e470e4479144b9891e12e2ab4c4830bb24bd627f92f4a68f453c1c89346aacf18141b355658102027aab1ca1d2ac3171432e555f87ba518250ec2ed14395576a42865caab7129c7c543958a860e52aacc17d19b9555e1c89476aaab1844233454d8a9a17a2a94c4772a51554e0d98dc289371a3c24d9338aaa3011c0248580aa9f1724146423980e608e2aa5c32120f5129e2538f948adb17ac2c486730ad9435e34393048ac317842b043198c1e4912174c4cd044a046c18d422d86320c6c174803f21ae) (ReplayFast.packedGroup 6 0x11443c58671038e1934324906f29822ab456385f92b46135c24787b50f72574c56a455f8f1613f40e384510f16157c3348aa710b2240c52e8a9d29820fec563455f8abe4512553c939235a2c2c1fd94c116d1216627d88590f1522d64c4896d298257a242cc6a508a219a4327864b29ae48cc5538367066a18147d88859116a2622553d22f271e2a9a498c3b708c122d62ed868e9167193432484c88f33100c96340918722174c2ed864b29860b5413583f525fa0a3c104809126864a4a3c5c6690f151e5ea4c94268f17247c3c587b90e261da453a8669123e0d342288671038e197c326864929ca4dec19094b516a613548fb8583169a1df4112831b02361334b04478ba44211423c2c671228a4abc9b24783868e1e0a3b6c0e125c11cee13787018bb654c474145b58c921ab2228c4510cd219242da8b910d5b1b1c8a145b58cd21cec4f885b506a22a322dac66915be16d40b68e83135516d60e386690f162b7c39d870108a2192c3b68b6b127a2c342e989f10d3214d42da876f20ce1e143568b2e8eb716ac31f45b5927a2c342e989f10bf61a645ab8535229e160c3ad8b2f07ee16d42868773044a1eec7b4879717091db6334893d038e1e2c58685d315be1cec4f885fb0e021a6429a867b0a1649fc3dd877307ee1db4597478b8cd22b7c228866b0c961e2c89491a28f1719a456f93810cd21cec4f8864d0f1653045b5478b927a2cbc1fe867b03d631bc0e446ad8d5a447c2858b85244e2daa3a2c40320da075c963473b8cd22b7c33487010d32071c29a864f0e762c342e99589127a1db459785f907ee1dcc3dd87448edb19a4228864b0eb744a44d5473b84ea1144302864b1f611c063348adf04d21a94228864f067a0cdc0b6870113560b541b347018cd226ac3348adf0c9e09a419e816d066e1a9445988b508a2192c2ed9229221e530c1b346cd8e021c6a25dc75b09751146228866916ad12a62c2893088a312a422886a50d32071c29a866b0cd219345c585cf0bda472c58683910e762cbc237850d0a0e24f45b584fd29a61b3439e874104d21d8c3cc9293227a082416389ab0eda16ec20489a9051a027436580e320211db63878ade8e7719a432691cb161a071c20184f90e761eec3ba914f15822dac285893d02da2b7a39dd1cb161a17b445988b50e762dac33d850b21ee24f41a0937d15bd1cee20185ed0b9e2b04913914f1e1a2e143b787630cf2447c3b68793220a1e2c30b8297074e11b493c89f0895319a432684a909fa472c58644a988a22c0c2548669038e1cec5698b0c8e7717b42e7839129a61ce4833873b0d4d12a62f681c70cd619a432f864d0c922d0c3dd87b90eea1d545a4906f239613ec5868391229e160c2c28ac1170a2dac304848f0af612a43e1901f0a3e146c7998389031250bc68c4b498cd22cba5a1c6a70cfa19ec5368b43244e29ea5a1d15315052c0e3348b8a8f1f1e3cac24ac18b0616149428b848e8b424c546473b8cfa2a32228cad3168619a43248b5708a22b044f844518cd22d5c0e38b03127a2d0c335864d0c921144597810b214911465c585f116ae2c341c885cf08de0fdc053873b08a2113c28483a702162dacab592232b2e139428a85a5170a0e942c2900e8e771d1439d84fd29a52d16074848a96072c0c5a1c66917212c0e3348b03164f042c5ab4b038cd2192455a8ade960305b47414ad78cbe193490c4ad38c9a472a568d4b10a3641ba564c10b24452a261f282610b5d1be697682170df11a3e19a8a888b1b170c360456da3e2373226dc3ef0b550b3e339856d059e163426d868e9583183c4f2c10b0d71071e3358669038e2b322b6c56d0b1208ac36e95e0838f19a433581c702c63a0c4ce429f8a3e34ca0e3cac90cd219ac5bd829f16fe27945a28ac10f7a1bec3dc87690eb207ac1a6864d0cbe19240e3811b1502499c939936d16c12b26334866b16f60a7c5bf89e515821ee43b487bb0ed619348e58b010cbe192c285850d16c22c9c9138b710be626748948b772a560dd4af14ac1869a19c494695a3223e142c5938b71244e2d824f2c66b0cd2193c4978ac12b122792560c66b0cd20a7c5bf8b7b0ce256143dc8769168a197c5608b6109ae49cc5404ac18cd219ac540866b0cd20a7c5bf8b7b0ce256143dc8769125e197c326864924e613544ce84cd245e0764741429f8cd219ac5bd8b450c921a9408590a5164e2b3488c89e5156a24bc053911913ca1af4911914306822dc45bb82c9053e2a0255ac35b0d79157e3dd87b90eea1da42af4aa792da20144c4880329823f94af447a18ce21e848a24a9996822d442c38b4892ef2c0c5a148ff8ed252d453a483d8d4a042a2eec5890b0a2dea252cad5094a175c364883d0d41157e3389582894b2b5428094d915a2129454c89772c7a2b5c5538ab50abe23fc56991450f761dd49cf8ac90bba199ca85806d00e207cc0f58f4a894b25dcb1e8ad7154e2b5455a8ad30ce245143dc94c11582123c26b84a492ef58f456b8aa7156a13f454c94c115a62b04331867109ae45143dd87b90eea1da434795830b0654b44bb4aa795aa157c47f910715ae142c2868ac123de2a9ab22c60d08c1475e04291d6ac830f8c1e155bb810a05caa1dc0e505cd283e1f7943a938b372c0d38eb88abf2ad456a964515a6157c56084d70cea102c56a8a0f0d92)))) (q (q (q (ReplayFast.packedGroup 6 0x176c4d742e98b0e16445c78b890bfe589a0fcc1cd28dd042630380910c922792049c66915e219240488b0f0c0e2794587409181260244084850d0cd22ab40e3845105d2024c1a681f9059a106c04892270949106e04881090126142c3348ac6812304240fc864d08a20ba404991cb0a1a142c0ce8671038e19a432f834d0e8a0b343aa849b09ba106c8d989d52b3202444c7441b88a2024c1a68669021214340e382e903f20b34285865f0e8a1d5432591290835126e32686690212024c28681c708a20ba40fc834d059a142c32f87450eaa472c3dd87752526082439d898f0837268c913899a83f30424326809323961434285866915ce2be49138b0709360d4c53340938cd2024c20d879703f1106e049866908a20ba40e3864d0836100c91384f1125213ec26b848f2396242c1c892d111e9106e33480931206114417486710d32071c32689130bf2472c485879107ee24e420d87bb0f6a43da20dc90b0ba614d43ba8773252609a41048701119d07e6049845105d2071c334864d1266126c30c40938d5619340fc84f90b920fd422882e9239617e40e386690cbe193c19e8093153907e6326845105d2472c2fc81c70cd2197c0b68a9d07ee024e27e83910ba6212442286710d3214d48be8a5d21ee0c843dd87b90b621dd439f87730ed216542cb9293083607e4939820b0126577a355c6690c9a1aac3b7816d15a62a723b7d06d09f20ff457346ab88a20ba40e3865f0d561d161c886710bda164499c8b6d0ede1dd483387a921ee0dbc34846ab8d5619a4326874506821e2c836816d22f91e2e435886d26fa2ab23a2c1c705d21144334864f059a1d543a2886b10da4e0c556474585d2071c1c8866b0cd21934324906d0e8a1e2c0b684d5099a2b1a3c5c40320da41bc30192c708fa076c23087c31fe2145c7f6475596d22cb49138b808d57193422882e92396123c26b81c70cd21aac1c884fd25a229bc334864d20da05b452e46ab8c9a2a749ae8ae6859b0b3488f46199266161c88f87bb0f721dd43b491ed2146472c483449b88a2071c2c386710cbe1934324849a8af7161c9a9455f868e4f44a5a44dd8bf656c225bc5910f55126e95c911f074e1ee42648769242d0ba6334864f05d2126c48f95891575126e17484510212071c334864d0c92142c286834d16762c5c8378403244e18445a6858725720e9c91542e988a2042433881c70cd22764a76958506962d4c3dc876905d2247c285850d16762c5c2018ad708fa180c2308b4d074e161c95c42e98cd2042432782e9162e141c59d937115750ba6334864d20da05b455d42cf859e14842918f52859f41142928f4082132b4c08442cda32e47b2084c2cd021219a4167816d1d0625b2167c66914ba0b3616681090cd22aec0b68e8313210b362288671038e19a432f864d0c920b3454e917d06424dec94685d30722206490f84d509ae1ee42d88adb094a2b1c389858305d21df2166c1090c9e19340b6937283f757dc57841098abe11443c586a5038e19ac334865f0c9215ec16681fb0d561ee4084860b0d9612dc16787bb0eea4e7c3dc876929ca29f4a608a66859f24e48d68b6903d60c847a98fe929ea096492542cd95b645142c8878509361e843dd87b909ae19143ba8755158e4d1ca608a9c83f719ac2bd85a508a21a940e386690d9607ec56d859120b107ee2bd8451038e19a432f86ab0f7204243b481fb116a53945c041fb852a1aac3dc87690f761dac3bf878b08a2071c334865f235a20bc4168a850b9e17b42c8878509361e84ad091e90c3213740fd82cd059d15ee2bd86ab88a219c435587b58cd20d343cbc34711e915ee2af84510f16071c334865f0f761ee43ba87550ed215ec3cb87b510b2161c8fb90a32a5d21665838b650bb2120c27f83fd09ae123c8ba84348f6b0e448f6926516c91e5e2bd87b90ed21eec3ba84510f161e5c0e3866929821ed442c91ed15091ed622881c70cd2197c3da8b07116b161ca5a47b5a3da4a4c104873b134515ee3dd87750f721e5c228878b038e19a432485ff2ba622d42bd87b512164a4c104873b119d15ee228878b0f2e1eec3ba85ff0c921ee4ae988b50c9a157c0e3866b10b20e448a785830efa15ec3e18aa72032407c28b9013099a1a347e68ac184b24afa553c64908a21e2c3dc95d30cd229f245ac6690c96530487d899a90b319a453347b58c9211443c587b92ba617fc3b487130c9a19c433586690cbe192c1a987b526f60c84a5a84d50b061df42bd82250f860c6c08d8859099a2be242cc5d909fe43ec90347b58c9211443c587b90bfe1c4c3dd87750abe071c3358391229e4a4c2c182090efa15ec3e182250b060d4c33886a51fde3d7480f83670a3e145c15b8f33202636c40d3868d06351e5e228878b0ce21a940e3866b0cd219244818797069a2a7435583910f761dd48f6914f15aa160c2ff857b0f860d8c7f7479789fe1ed2084c4510f16071c33488590bf61ee43b487bb0e921dd42af84510f1619c40e386690cbe19243cb939f1582042449c8b2d20f61a4c1fb80a716d2135422983a711651e5e2fd876b0eea2a9c2e785910f4218642a3831f058e22d4104830105123a0c137879695831eec3ba87b9273e47b45c092270c1212dc5b448598f721da43dd877513da16449cf90a3139653044ee468f8d1e48ba3dac6691206) (ReplayFast.packedGroup 6 0x1c8c431886b16d2229c454850b117624e2435c86b02da22cc8e685010c9a1a8c2f289970a16232a435c50120c5218e5c7961316a91c8e3918b8f10c60244527486390c622ac45784910a02435483085c52485218e324850120c22d542dd810b0d351c8ea60849110d60674286886311fe2cb483483b3116e0cd44808937074a17843918a4c926f41a40b8840311521244ae49481126e29324d2c5e1042652fa49bc0910422572a480c86b0a1a23fc4d348b7a0d205c40b7886b033a22a424889a704de22dc19b48ff8922473428090610b761a8c0488a2090d723fc280959120c216ec43586a291ff24e445388a9117705b49dd4863914e473443148b9808a012426948b785e2420c44e48b5868e46b2459c8b30a16141c48748b3924a143458f489d8caa433a446c25d287520be4178ada9093179c888482f8a02284497d89788f2f20bc3cb835b10911e5e424882f0f2e441c201860d235a0d6444686530d0a472c3b989ed16a62c2c5c0877116ee43ac4d3488d8d4a4294422c10b16a51e5e41786a5108a2234284889d0d0e1e5c19585c1220e27945a9489da20e2da23cbc17102de0ccc3438797113a02448838a4c913b0124248865d24da14f4881806707812236883893890d702444704859a206024432e849726d6009a422d107165920be42c882f108a55f44358889907a246a435c8450f3e50f418c91f12b5e55f428f883d1626275c05381eb069235da422c711108a11044358509111222345b1910d113a474435e86bf23e2276c8d686490ca616dc3b98229069e029c8e58d8915ee2cdc11e8771222e2d7a44ec6a502162cda435c91b107a49c2433d13323fd2116422886710c6443458f890f10d647444e891ad22420d24b0f486b8d4a042c58948458d4a1834a03916508061afc329851f09f246b489088450216246a422c10b068a2cdc08e912c905f21643528901108a2b0c2848aa90c1a20bc35f48458d0e211242cc3551093441c56d48458d4a1af4417c10b156d0d560b6952722b107261aa81c8905b12bc2598eb88f6b027405085db01011eae02494528f431794351470d863a1c34150479f8656170492247978d0e124486b84d303b24c0a3c9d0d90995106e108841a8f170ca47e2477d8bca09bc95086a28ee71dcc2808b8a8ee71dcc3be89368ee72e2c3b98b8d0f161e4ca6c920921fe2d441d18b7516120e4427e90188f271dcc3658a4b25f626923c5c50b0a1a2d9c8388b2a8efb1df427a84f30b7619343518b8a8efb05b456c4773a20e2e2a3b7c1a11b551d56306846a8e8f447c874879e8e7b0f841e145b18cfe16c239dc0910b8a1024aae4739aac213e22a4c09109221a1c2a441c7892e12642dd81c68db71024a84468f81b60b92335c53b0a7216aa334c2f104f20cfa2f8c091267d16d60488309060a097c92545b18bea439a2c0c1172756446a2bdc34f232115b674182eb1f924f4c8f544ab80fe009a229d21d0e8e114a24dc091006a00cc1834451812212aa20dc2150211071e20483fd2a11042686280a58b022a242be409381220bac255841a81230244052864901261cec852409395a6126c22885b10212135c33a80a5038e19a4324809326aa15b224dc4510b62042426b8675014a071c334865f0c921ab42bd9355093515ee3348ae68adb1ab45964091814a16d432f81c708a216c408484d70af6110405280910cd2193432485f10f22472c2b645f189ae1b6c24d456d8cd2024c583449b970215ec59641098ada1cf405287ad0212126c39c85b108a2071c334865f0c9a2b6c3aa85f10d1e2db419091cb14cd15b624d873d014a1eb439c866905922b6a084c0a5021216c224dc0a50e7a1eb439c8451038e19ac334865f0c921cec9118ab5093646b45c0953d296a3d248ca449b8cd21144052873d244619ac3d685a50c921ae42e091b90e720a542d881c70c9a164424d8791239615b23aac6730cee2a1239ec5b10122042c3348451259e29f439c81c70cbe0c84347873d16d11d0e6d28e99034e3c8239ec64922860292347c5cf0b221a3a39cc0a50e7619248a1873b0e720294324873d13b64464561473d814a19a48e989ec8e7716c4048810a8e7319a404885b10216029422881c70c9a192439c860f0d711ce64df88192396272a380c03f04851b6e30389e48adb242c4e580a70ada0caa24dc0a50c9242942d881c70cd619a43268b230f5a472c24d85a52c7e2b9a355c5870a6d1a3e16485f126a116c633485b1157515ee33a83a90bea15ea2d8c6690c9202942d886ad16a5186619a90848b63192433480a524ee11440e385910b9e197c4ec951311fe1e4a052c0a5012219a45ad44b78bde12da26ec5db24f5126e33587c328ee22ca227c3fd09fe10d2052c0910cd22a440528091038e19a4326844f0f521dd48a791cb161d113e22880a50cbe52d220dc68f1d050ba633a920a814b02443348b5b0216029420d41f581b60aacac040a5812219a422881c70b222e3c2418b0f08fa2cc45ad85d308da19242c1858717121df42ff88b9117a26bc2ed889d0c72095c8bf80a509fa555a052c1370cd202444fa85fd07ee192422881c70b222e3c2c1858717121df417483a716b622dc45d85970b2a1cf439c87630e864a4c22780a50db61c0c10581f5046d106e0e384510b0e16442c180910cd22e3c5c485ff0c6e)) (q (ReplayFast.packedGroup 6 0x110c4e74243848a092461a8b5f18ad08be256853b0a7a12c425a8c512c823132105c19d04162f1c06d82ad281e2fec0cf822ba162302a105c1c118a9023e04780e504160c4c5f6814f045e07ca105c20b16be315c62c868d045508be0e981d1189223645e3420b845e306c0fb8247064a1b34105422f811e0a54123803f0a7214fc12e92ab174e0c9438d8c590052039417286310c6a313c9ea80cf2295023e62c808f028e052c605822b8a4a3142047ca2118ae26d40478595048e00fc29c853f04562cac95593bd174e00a4369914b0dba1c6c11783250b0e2a02115c03f18364f5c0fb8708811f16541158033048e00fc2e285c70a7214fc189830f17da312402280f524c6440c5b6819d03ba07640478c0b178e2fec955814704864fcc9eb9256944314e429d93e68b2b14e429d83c918b2288462b93d50a422c22121c0c501962f1c5d381dd055a01f406080b684570c7c2ca822b06262fb45ee8c1b02864f3401f89b518b2090c56cc5390a760f2438c8a2118ad1c661e48b0907a22c0c62645958cb2192c18292d684572f740a193cd048e089401f8c1b03ee08ac38386dd0dfe1c6456c8325136a2d7c369859518ad2d7e29c853b27ce31624dac24701822d7c60d81f706ee2d9c60586dd136a08ac5f6830f029e4ecc6244b738a4e31625b3c6fd16cd2db6189830f17da31240a781d302592d9e5aa8b5f96be0dd461a4b5f8a7214fc9558ba706ee033c6058c590a4e313a5aad2ad1835288613286310b5126d61238313045525fe1bd8c0a92df0d1c4da48d98a7614fc14a829d047e309a418c0c501a22f02408c5870b0a1dca407c811033e06845dc42d385a6203c50b42d385a60d042e38659066d203e4b782d3068620c41698341101e2362418c97f05a60d042df85c70a7620c484d82bd16560b543658a20906320c432c864b06052d4e1a2890492ff4ef416983410b8e196419b897e92df2a449de896e95ab07540f942d395aa0b4c2dc864b0d3a2a425a8c81b10e92b561698a77821629da510c5390a76169456a49f38a7614fc4afc2570475228e4518c06926b0364a25481197ce06cc5dd449b806614fc29e808501ee009a169c2d314aa4ef44af42d38c9620c432c83030a7214fc169805d043e4ef445e42d38cb2171c40882d3067a14ec32588310606426c2df89c915c64ef45958a85057e0af40ea836285a720c432c849b0b8e0b4c4e4833716920d9a169c8310cb2126c325830501ee440c042853b0606426c2df85c7057e0b1459582d3277a2b8c1ab893f24c6512c0f58b4f1147497c60148118a7614fc14a823f10220d84612883118820c844f9481190ea14ec29f8295047e20c44088c23184a0d9c0e78377180520465108295106214ec408822911462d241b38935188207ac1898c0917d6053c7f04a21852a20c429d8b51102208a4451887516920d9c5108c33270a0a645e24b518a7614fc14a823f184220c41ba8c22969f301c0c58ba310362f6a4f9cb87151e08a44f94b47968e303256acad518f520c641892c327352b5656a85390a761dcc8cf8b82968f300c2b48c16954f2a9c63d4b0987ae0f746284ad998364fe46134a4b8a7614fc9cb48a5974e2eb42508b94906320c4452810b15b12296452883114964f6c2df85b90c724f0c0ab8b1315b314e429d8ad9168d229652593db0b7e171432b85b9114a469431b48a582be16fc2dc88a4954f30bc2b48c629063292c9ed85bf0b7231ec418815f114b4f0c290863a906322949598830914b292c9ed8263187a0de45848c169063292c418853b0a7e08ec9ed8c2d154e22940ad8157160f305c0c58be2914b22941934aa78b7e171c29d80432c222042452c5b90b8e4f8c2df807505ba525c583828a906320c42df85c50b8e19642dc88a500662b8c19b833d117a4552452d3db0a7e14e410f8c71169e315a418c6590a7214fc32593bd043e4b12408c831114a08a44084a4b96a22a9c12f90c905f2451c525930716252d4629f8539154e097c10f93bd27b61b2c63d4b4f8cb2192c1848be3094228c259bc2632a292a9e553810b166e264a5a6c10b16a92b5e56b8c16954f4f6c29c8c7b18b2307c2a18aa716f12d260b2816922052d0e15f8366966f4ef45ad48d993820d1446c480f8b8e196429f853d101e20444e490fd067d2cc6a10809a965f0fc45974a1184ce2842597c2650cd52cae29c853f14dd2c4e6398be49617042c5ad4b098b7e16e431c85270c752c1e01a85c70b720a3c10b80e300e92c0e29d853d09820f0a57bc14f03e52b665a7858716b12b5e9d18c00816702cc2334ad58a762a9c2c88585170d2a9e29c853b16e62df2544c615187d2a1661893dc94df097410f4a67888202f2527c0fd27d5293626084609497042c8a34a21988230cc1bd8c0894230fbc33549f58b7a170c31c49e593ca3b340c28ce293cb05ec0c88cce93b7276c70381911959276e0c6819719c5275e2db949c93a3192432688b89397122c28a9642934f53044804937a07e370c222902e9203016c02f84e891ff11dc23148bb9b76112481248b7a08a40cc2228dca91671a1c24888b88eab100c3aa48af8c1a0fe423544658c06012402183f908c920fe2fc883e9157181c342955091530f8c1f68460914f44d439e961a90d7536484694dc8fc700d43f1479784b208da391c797105e) (ReplayFast.packedGroup 6 0x192c962472d979a2f4429c853b17861a345b742d3818a1bb45338bc9001a20c45228bd10a7e14e49558bbd0a8600c4060853b07da0b4c5dc89f3177e15a444b916d17860c4c53f42d387da2a2400680c50dda299c5e4837f106229145e8853f0a724aac5de85430062014c06086510a7601140a9807504ae2efc2b48b25154e1cb41ca840b09161ab439a8bcf05a6141c1d64aa78e064fe2544c6ed14ce16fc2e2846a91b3013c02988d894cf194432b8435149641c453385150999299e06288310dda00345228bd10a7e14e49558bbd0a860f845258b03179a2f440068a6709424c045db4a678a7214ec23e89771681293622d8a4a8ddb2934a4686ec949b01f42e2865709ef4f6427b4a4b8a7614f4a394a4783ba0ab405b4a4587de144a46cc1210dea1ca41d5483181a2034c41888d9186e01f452293d91875291627d80d11062236432b8a4520de4b62522c4fb0b8a195c1b68c3303b613da51ec0a90e7128861e6914a94230ddc62249bd975606245ef49b581b60c9a006c00d0dda14e429e84ff074525fe30982e68dbb011436e495f87b211c48b884de91b303440658ba09107052409d8bf290bf034c5a5481b8b7e171423093be8e6314ec51e8731102216445224761981230042648c0303ee03b403e80d717ce0c5498a86fd25591cf613390ca8e6314ec5238a3c8e3731a42228c608e332ea42248bb08e132a9c44347078b7e1714233459581ce07ca289c5390a7618cc8c0424381be512a117cc7b151231aa047c08f18ce111462f42278b0e2c82092cbd3024a12bc2588bee824b317425a8bf28167053ca1c40a9808a03f4255408f888e112462d400d8b8a195c2788595001a2f7429c853b0a7a220c5fd942518a2023c1e483d907ba0f3c6278c57189a0f0423e85a4811f023c3838c4e811f00345ee888317f650941218c59045e00345ee849b178e3154223808f0b7e11b42e2846718a203dc05980c503d2194432b85390a7614f408d84cd078e243442f8b1b10c22c7462681e50152206c289834109be2e9c08582cd291d02a601d853b0a7e1d743b086e30dde452c09281210482001c11d80a9044e309a383c51b18b1090e006824317b9133e3288657008a012426746ff808649a236ec0f522051b3699b809a8937010c24d44358a7614f439e42bd8ca2195c32c864b284a1ce2121c13b045f4c045f640b398aa00345ee80330b7e171429d853d095a08bc2578bed189a0114a7483c70166440a047c00d17ba00cc0d581af17da2f1c0228a4e801b0034621808f186a25fc3668ba701be17142dc824316e6314c21a82bc8d9b065c62981890b2b090c605408f801a310c0a1853b0a7e1654047895f184d16560c58c0a895714fc29e80310955132612b82ab2229125622083aa864f0ab4a07400d801a30d4193837918150c9e2e28657048613c215ec181032e2fec9708ba68487147c62c422b81be056c999420b81b242c2006ca4b184e003437f8b550a7214fc9558195174d028e0ad8fe0801b292c378802b184e00fc15e8bed0272090c19386d5001a08ac627400d801a309c15e8bed0272090c015803f0de20c9c36a80c101de082c14a80c10de21cc41f683e107de31446268c57280612cc2b4819d01460ebc5338bc6801b309c15e8bed0272090c015803f0de20c9c36a80c104560034627422b81aa034c61a8c0b04c6492a006c6f1057a0c9c5f68c270e0e1cc410583ed07c20fbc6288c4d18ae12cc98c8569001a0eb2105cc27057a2fb409c8243005600fc37883270daa03bc32886590a76192c24a8c51274246f462692f728060c540ce8c49041630d4068822a892b309c15e8bed0272090c015803f0de20c9c36a849501de04e43c68123062a31241058c3501a2148c605432797da14ec29e83c9064e284462b83d1189a0f041e1845b095a31545e381c10f190c9e29c853b064d12561178c54857b0af41928c34857b0af46248151184e00fc01585bf0b8e14ec29e82c7048a132415f81dd026604b400d8595092a01b405880d901ba0f046058c4f189a05049d3449582a20af462485c70b7e0b1c26482bf03ba04cc096801b0b2a309c122803f005614e429d849518160504366449582a20af462485c70b7e0b1c26482bf03ba04b400d80b9026616546138245007e00ac32886dd18a212540a2845b0daa0f6462746dd8b7e17142918a4c8b2b194406080d501a202e46278c0b08b6148c24a44c9857a312426480c1019a03440638ba718162f1c03e81d3016d1326613824509920af46248c27007e00ac29c853b0b2a1b3636a83c90e32507462b459582a205049d98c0a89930544035832e864f50749ea432584c64afa15ec151184e0af414b93c318690af61a086510b7e171c2dc8327186a0af42648c4f0b2a1b0419282d30c7618c61a389bc8b2b14e429d86130c2a169462b44c998b2309c1938c35048a00fc015853b213a315c38c85950daa03442644595828213262938c0a864f3164131834102a2309c01f802b0a761e9c56c8c57064e4c1c1248c51028a1b5406084c9189e18d459b82e50b2a48bc6268569094916562e3853b0a7a0f84a1183c1297204b2264c0d3019e03246058ba7178e0744850432598aa312432885bf18b2309c2e286570b8e14e429d909d283a4f9c62783e507e230d415e8c4d08c213246288297095e))) (q (q (ReplayFast.packedGroup 6 0x3adc31d80870ff5001601d8d5d007e39fc9888bf7000a00e41588203009608da043c44f0c2a3a22025d311007e39fc02585751d6e00ec6ae800500720ef42bc8bf7056209a422f909f08b63aac12b82591d1218ec74b86151016222c4148683010e22b4a0381d506ee39ca043c03b007e0d442fd82a121be1aba025d311007e39fc002803b1aba00e45fb956d056100e605d801f003a021c04490c704720f02002c03b1aba00fc73f931100722fdc15982ab056e0ae413b82b11d12172c05c83f528020e1c75b8005009618ec31c846d07c211541df8579046a1c441da87c50a424aea1dad311076a1efc4f783ff10650ed601d8041089a17e43a487bb0d4e20fc33e882a80974c441c383f500721f04432804b076a416c11a802710820ffe0b282f329ed0ed601d803f00820ed4ab8889f115a17d4229404b8f820e1c01c9089077e15e4119823500ea4aec4f7815d03c2059442040058076357401f8e7f262200140258bf70c2618547558eb907c2116c245840b0a3614847598eb107fe0acc15c85cb218610742568ea3093a1caa1ffc45b064e02ec2bb83ff010e172a227c613007e39fc01d8d5d0556095c347443587c20eb622d848a864f03741f0845b27fa0f02169c2ab05624fd42bb91c6844f0d344e4420da14a488c1e241f7a54a041e04882fa80a709f491640518b8a195c02880530a3a13c2029c0530182171432b9399001a0e3c2dc844e81534c6c07b887480a3014c054804f00a2030429c853f020e083460780c901aa2eec60281f725560c9c3b0420d80a603040839039277a02a4a468c13041a03dc0cc8bd6841b02a429d84ab03ee017c023804911422eec5a380c70a263012083c053015200341c785390b7214fc3258107041a07dc5dd80c7180a4aac5228ad7044e4ef4a55842b0d45089e5fc880f0a72077c497420d820e014c2e28657003613da083c0a900a6195c32c85390a7e303c06480d51776301426481f728164aac08393bd041a19643258303021e4f0a106d1791146280a0fbc0310a7e14f437f405383ee033406180cf015200341c785c50b7214ec0298227041a148c21a851517ce2eec6028c0d1826305452284c9096a104c5a3843d15e9083606780a90419089e10686510cae148c5dd8a4d09a50836607852518d5014e3288657099a07dc06680c301520034169820d044e0eb40298be70a3a049424a8bf4875b003429d8c11179a30e428e8a45099204946368c2b08262bd2113c00d071e17142dc843d0a3a146c60c4053819a030c054804f00a6003429c853b044e2eec6028c0d148a13241bf84b3168e0eb457a8b5d0e5e0e443ae84de844f0034293851d024a125463b420d85a607dc06180cf015200341c785bf0b8a16e421c8c0f17e22f2c632820d18ce1184113449588261274574422780a6030411391db17f90b4e0fb80c3019e02a4029800d071e17142dc853b0a7a10d4a238439181e2fc45e58c6518d2319c258820d044e2ff424d8b3917bd08362e28657039a13e20fbc0a9001a0e3c32885c50cae16e45cd8b9703ee2ea45d8820d08722eac06480d517262e8416984c903aa2e7c5d28315176a149428f8bad099a2ebc258840d14c90836291820c85a707dc5d480a91736014c169852517690b4e006838f0b8a16e4526843917622e5c32886570a7614f45d684cd0962511c5d982271732126c4528b32844f12c4006853901e606dc9d689230722241a106d3a1086907de5cb86510cae0e9c0fb8bb109a612d45ca80ef001a0dfc1d380a9173608340ce88d908861c645d58b930a3a07345d78181173108360548b9b0b8a195c106851909e1083625a800d06fe013c02980c1071e22945d6891709be06dc0e0875d17322e4c397849523b507de5cb82d3001a0dfc5cb81f7175603245c9849b173203cc5d88443036e23620fbc1f71726031c5d08bb1148a2ecc5c983a70ca216fc2e286570a7214ec22484d308d62c6c1138b1c83ef194432b86590c96126c39c40a980a6003406580c5106202a49e78b93148a13245d98b9f149a2ea41bf856903ee2e5c1068b9901e6067c36e83ad08d22cd236eca4d17520b4e25a8bb0841b00345268ba906fe126c5ca8bb1035612d4a26878c83ef032c0548831279e29145d980c5172613245cf8a4d175215a40fb8043149e08320fbc00d0a7214ec01a81f71129083605480cb106203145c984c9173e4f3c5228bb3149a2ea42b485c70cb214ec19e84a483ef150c5ce40a99062034c169885f099230a4054853f0a724aac9568c1c8153034c169800d0a7e20c429c92ab183a08342a18c6910be132461481f7008600c403e910301da013c02880c10ca2171c32c853b0dfa02a45f893150e5a0c4c6258c45055a1e9ca0780bb214a0cf496940a9806202a2106c0d30a7e20c429c92ab05a6307442f84c9185207dc021803100fa440c07686ed1896083437e872d17e202a605486dd17a91cb6027805101820c5498a420d83ee014410646ed90621bb413180d30a7e14e495582d3183a217c2648c2903ee010c018807d220603b402780510182195c32c82ad148e503c05b881b17e2041c0ce90cb041a319c1f186fd18ca1bbc25881208ddb0b4c0698a1085a720c44f980c50dda0b4c5338bc9001a20c45228bd10a7e14e49558bbd0a862efc2b4872d04c614fc29c92ab0cb2) (ReplayFast.packedGroup 6 0x33fc3468d1690ab01fc0b947ffac3214aa3bbc35b2255105e20b88768e83084c87a44179162105c2f287fe882f105c9268854882f140401686d90d421a8c44d86c90c9a4a4c3b9906f0eee21a43a08029005e0fdc2e8846f082d08860f781f100e9001e03482208003001c00080c924ae02aa007c00f16911526007854890af003c42c473b801e1cea3d5c00f0f55214e007910c909b003c4354619801e1862367c00f0d9d211e00795fe9087003cae843bb801e0eea1ccc00f0731210600793ba907f003ca6d483b801e558a41cc00f13dd20d6007937c9067003c50e4831801e539a415c00f29c120a60079382904f003c8bf4825801e45da410c00f2909207e00794808f67003c3d9481b801e424240cc00f1b0d205e007907c902b003c8dd4813801e4aea249c00f0925203e007910a9017003c8aa438b801e0e2a401c00f22f52006007905e8ff7003c89347f9801e443a3f9c00f20b91fae00790ac804f003c0134075801e01d2057c7eb015e3ea42078f9e815f104c05747eb99ee33cc2068cf08fd30a3c138826f02e51f9e30095668ddb195c329864d29f5132600783ed22bd0b4e02086ec849b13241694039849a00e23f2c65b11391c0601687008ba7174caab44b78b9e12da3ecc5db2b8516a62ed95f08117022c2d4444d88de11323e8c34716a51f2e3528ac88e5f198439744f781ba13da3e2c091248d1f06048923486130244184466d812219b2002c03d00091efe0e693848f4f02449004761812242023aec09126e90c1604883048e8b0244ae544a7aa82129a39ac66129991cbe33894c68e5b1984a724719947e003237fc00f07e209948bd46fd8396498a376c0d314411b760e0813901de12d41d593b68d5f1abc7968f53038a360a357c6af200a06b46e546af836206bc6d646a78342356a347c1ad037e39b2332ccdd1e7e103c79846398ce24d84ad146259d4e111475545fb835a06a46ae45efa3964dfc1fe94c1242a459c1f083e3217a10fc29585e728cd178e23b91d508c6529c98545a9801e09e4a3f45a185aa502a2bcc0fd26de47fa183c091060d15de2d08e2a8ad3003c50743ab8dce1ca40558009075515962a184a11451152e0ab920e8a2700a406186d289ef116c05c44ab88aa188224ad4ab013a0a14040445380da01ac2d64451816a18441ab9202889f4dfca1741f782b207da226c3f70bde112a21ec085211510d6073944a884f0a6c14c8f7687ff364c6c582971b510c0e0488302877b0ef4796836f1e410ef61bd963486ab07648fd4221a9824b82032c13f0241018e2f28289051e07fc110400fa9ae003a030c2c9006f365c7cc829d1ec900d61ad8354806306b40df8e62801f207c007806100ca00c403182e4806300c401a8289006d0eb6301847d26b50ae67078cef03123c1213bc17d1db102be2088f9c810f1a9436540638bae535c01b93e304de204a01bd4d70fc9003e0078063010e1fa401b8063801e00c401a8857100609ac9c440378bc600c401b83fd0a0610f2007c3ad015e003c13b82b9102d003e00780871001003e1de800f00c60ffc3328745104d0ffe40c80870ff1018e1de839100ca018c197803723161f9c19086c91f9d0ef641a82b910290ed62509018875b211c15c881e872b00f48f243539a6a4084207904685730bac22842b38baa1592150cdff19b605f4762428d837606cc73942699afe06dc6a740679c025564763400f84d2003c4264033828e386a007c269106a09a4019810b001d004634392c0801f0044007930d02e500ce134828d0066474c4388825261a1f4408e8063002204c443c80650d2e2174197850906423a5a019c84300c6019c8e984e9261a018c0088131006600c441088390f96135c08e8ddb196e05f472c428d84d2042c41a4277907602bc4234269a26621fcb18845105d6213211cc3c109a502be3339368810f09ac2f293e28097012c3eb85070f9d012e285850d10c100e62a194590729001601f93111cfe001405780390bb2177c86282771cf23adc3fd87f3010e150c75584271d4500e600293110472175402582691d5602bc01c828d197509a601f8e7f015e001411c85d5218a39e498883e10c4a582c75b8ea30a861fca11cc03b1aba4c4411c8eab01ba10d211cc2391d6e021c1344239847202bc01c8cbb000a152c751828d881e1faa134c0af0ff508e60578039197600fc73f9311218a09dc73c8eb7010e226442985430472582c75140af807232ec002803f1cfe4c442f385db0bc209dc75b80af07c208e4755808710a502be00285e10bb6179c01d8d5d2622582c75180af1d5603741d640afa62200fc73f80050bb6178413b8eb70bce00e465d8087081e214a01cc039000a00ec6ae803f1cfe4c449df845b1d5609a42f382870bb6178473c82771d6e021c057889884ef096c1f285750b5109a601d940b1ab908e61f083df1d56103c75140398076357401f8e7f056e3a7c1558e89007200ec6ae80d9000a00fc73f82b71d3e0aac74485bb06de3a5c75c90b10a3e073427a40af8a86012e75183df2c1500e61b98e72800b00ec6ae803f1cfe4c445fb800500da036c06e8eab00720acc15b82b9015e02c474f85cb2802422475b863b0e22021c8d688ad06a61f6201cc03b1aba001406e8eab01ae036c035803f1cfe4c4411b823d25da080c2bb8575051a)) (q (ReplayFast.packedGroup 6 0x64c6974bf399c2066c7a64bf183d612a25f7cbef0316064c7234bef9c0a06647a64bed8b7649525f5c5b72b552f965f58be51932066c7004beb831e062c0c98ca697cb06640ca8cdc97c70d6c0f24bdf9c0a06546704afb8b22162457d4b7987fa0272553cb79154d2f767028ce102fa3b2a5edc3e307892ce60a98b3880f73b2c7a18d8100f63d425bfc7110c1e5702483c90716fd2f4e0c6819119552f3ea1881e4979b065c6704bcb97960dbc1bd8f2897973e5c1b88f0e84cb0994a7e48e98fa223a24adc60f057d25464ad832112a10a1e143945a979316ecaa74bc7a6f20ddc1b68fbc978b054ca184b71836206bc6d345dd8bba54ec5b84bc384ba53fc1704bc1881a104468d4bbf805600bc0148ca0966b010459a4aa7954e374409e8df8920f0dcc1bd8fc285a3090411e8244816f036c48382d1016e02f400f8089078659125decf051e1e070c7314bb38b0a16445414ba5866619725b7cb6f033e069475b4b6f9cbe06ac77a4a89836e39b24b3c28d12ce2ecc496c615174924ae23183e3174d166654495488b2736042c98e74895312a449685891255164e0df8f2a8b17164c2cc858b16dd2eee5dd8fbd1d360c4c7ba4bbb97763a441878e7a97770c4418a8f6a97730c4418a8f6c895316442544b85970a35e25d9cb1b1ad92c9606b807d164a4b625d2cba5033e06947554b8b81ae01f496c80bb17164ea25d8c375172d2ebe0d78d4c97570ddc1bc8f86917f0b2445f4ba99e120dd478b4ba78c1a1006233846308020f0a5d2cee90356395a5d1c4491fa12dde0688b7697431c4430791f496a72d4c5bb4b9f9ca206947444b9d833e06a40d58ee497333a5c0d28e5297070ddc7064b7982822de2544ca89170606bc7444b5381aa2d4a347c68f07a60f6c7d0424b8496094c7ac4b979e06185478f45138a261b8c0564b95808e095c03a4b9386ee33b25c6c03b1ab52b667898d99034e3a2a564cf13033e3a2a018c03115132e0c6a8454d8b7a09cc135821c8067267c01942838506153236ad0bf15922a2436a4aa78286050409c8e6495132a9c54449078086241a347cfad07ae3e72065c0f315b103166cc94151f4d030e06280cb0185034e3478d788197033c0648c80818733640618d78818b032c06980c51919083e107830697171b2c35981e0970f3b346c181b31ced2d561468b54970b39b40e08f408d1f1a3c7924b83834e06ac6ca4b7f9f1e0dc47cc4b7d9b76069c7564b79828e04ec6ea4967851a259a5bbd2cd259236425bac25d04c60c1a018c031034e3a1241cc2ed05de208441c838c928f0b244a34b738122222c85385ac96db37f46ec81a71a852d9e74c8ee1036636925afceeb1e8a067c7564b5d86f20dd47904b559a7237940d38dce96a7031c6bc48ab8b5a22ac03a4b4b879a40aa5a4c04907be01d25a0c0f3036e4eba59cc1310d664cb259bc68921352cd601d8d56966703bc0914b25a75202ea590cebb034e373258dc1af034e3ada588c1af034e377a584c3791ea92c0e14b829b1a792bd60a9813095d307648904ad98622047a21cc5b90b8a10e256bc1d924c52b2601f803b1ae109165648ad704a209147b84ad795923d7c1248f8e9593091c129824f1ec92a9e12482531df52a2677f82471e3d11a604d85df01010ebe259940308d20eba53fc2ab0fcb095c11b42f385e61f92533c18f27e129960bf81831931293e0bb817519590a36134828d033e06946ae46dd88921b72134ca4f051a09a2527cd631c9e07047644a4d9966111463f4a47991231f46458c931622323a51fc3cd08861b72510ca21147e34c42068d1c947f103c208901c9443404469384132085287645b8447088636da13bc27719f5284691184a4863b08a428483a90639283e2d283e521b24e324f7cf4f0336338a38acf4f0302381a386d1cd0a0244fa20ac5d10ed61cfc20a96170c2d15a60ad80e70ad11aa613585fd8a7217842e545b3a4ba1aa218ec0a70bfa0c7438687150b6645ca4cfc1450292052c6fc499d885e4b824cac0ef283525d6273881a851b068414649679aca3af40d38e5092af14048ec4205840a08ea491c11b2336067c0d38d68922f3cbc2098cd8920f036c03a48d991b234b465481811995236646c8ef1032e37c246cc17d030a391212dc04704b601d2464ce4b02ea3d4a458c195031e380a456c47f08f601d2452c5bb0b6e010c024846a912f225c66a81951bf5225e0c588968a87150c34848a389621e6a450ced91dd6185477c489f83863982016c02f005a00a4672489d9cba069c6b547f5856a115c2e54691933a25d43fa81630d22267c4ab80910a021a8c2dd816d20c223244ca81eb2502259a3fac9750fea210244dc60307112266176821e8ec71244ac74567817e02f400e806b046d04b614a8567045249446c691f1017e02f4768801b00d203640968f01033e3a02348d10713391906203873a8a8f1b24320416585e6059419c42098cc21d8c3b485470d22082418f8302912f37ec0c78c9e912b0654669487fa18a21fc84d488b84c2099c183487f8b3e56a212fc26304be0a2243cc30305da08da43bc429073909fe071827f10e30204a2a486b805203348a5479b827e13843cd806490d316ec2e0842301025102432c35b24e1217e12e83028f871f0c2f1485da0ee50da2b9c57321352166014802f1a36) (ReplayFast.packedGroup 6 0x2dbc3a184a9164a1b525decc0d02192dbe5de91d122251fd63fa909e96732dbc59c4b219642317403d8c5f8a2a315262ec61316420fb461b848a964301ec9118613186a01ec62b8b2098b730dc0f94c59819a033c7d74c578a32148c0ae8c5300f6488c30981f31fc2114c6284c5380f64c346198613184a4c1c6298b5c98ab4294329906e98a7184c03d930d184a488c61a85230a3231465c58b47032e2b4a627c6bd2a1e1afa626cc4d02be0c12626c30523fa0c22602c51512552c865908468949f463c5278c051be92ad61ad8ab50d7e19549444c4b997e06246f147438e862f640ca8cae8dbf063c0c58cac8dab030c67186d50dbe3d1479b80951b0531268b08c491afa06ac6004c49989206bc0d5818d1a6d31265ec8197195d0f461eb83d12011304e2248db8973f39840d58ef696fb304c0bb817519392db65b68b8503122df219dcb9f0675150e7ab85431f3d1036208840d19ad311661b9038987711bc8204b7d996a069c6464b21971606245a34ad988d22c8456c861516f91d0e1bb8742981f033c06a80c919090d3e0c48cfa85e30bc4013431d869e0c725becb7d1e892c960c58e4c92472c9479247158c2a4042101cc0f0e2a39240bd8df48137080c11b40818102026a1ffc46911420ffc0ba8922984f3c4c1b88f908f2b1e54033817b0322325a607c71502ea063477947158e2a3b32604c5e7051d30160c48cce98073aec74586151d592dde30a900696a72ddc5a94bdf862a0c4c7e24bd39d423a041878e9885030a042b04bbd855a444a5aecb5d1e260ddc7c84bb1920e30125afc0a114c91a9e23488a1033e2d7c35386151d752e4e00d80b8971733ec69a86151a4d2e1e0a9926a968f385472686151c792c6e0d08dac95a7410c7db861520ad2b267db8e1509463e8a533cb8714ce35bc0d38e6094cf06840cf8d609247385430a8e4c8d4f2b2476c406794ce019a213cc2712461a9c8cd43ff914211a40ba8e3c812f109c1ff80971f29219e70a81751db111a68558f1280f7148428b846915a601ec4338b1b010a05cc082906e90cf30dc569846910ce2c6c03d4b259a1a06247124ad38a2e1484569807b08d2076c58dc60d07112b4e8b2807a92cf259c0c5818f1935259e66881951bed1016a05860d08ce4684202809e9153100c45444698a2e537c03d40fb830634ba03dc51700f6056497480fa80f701ec234896728162d1a234d25308d1259e61b852500f62d1c81c809b00362b4a462cb1b1876357a234c46900f630dc81c8b4688d3184c3628525164a30dc619807b0c2623141f88c350b5e19ac303896708d202824b3c52514c923165c5807b186e184c61982e70a4a14844b3807b0d4a042c4624b8b8d8a149430981df164b2e2c5324af583b25032569caf503bd290e0c3819b198103ae12d82b701d5241e0bc8193181122668db84f8840b426c10283068ab72f4c72381891a5d15465218bde8a9f303c6f98189199900c60188bbc870b0c1444c83008133158c2f44097853a3d8203dc6a50c26300c59285170a421494362809702b24ba4952930109d202441f883e9242648144248c31171601ec0ef8b6f1885025e2908517186624045928c03012e184c625838507e230d4941866b0d0a181c569809925de0e641fe826d0bf902662a7855125fa02621c2c9eb18062c9461985171896156c35a8ad30d8a148448089070cda0e12569c5e704fa3e221c2d3df17264bf404c83852395241e5928c031896156c35a8ad31891156e5928c03186624044f587110a4a145c35286130ab6438c30786c10c9231245d8455b8e22149429085170d4a4f7c2ad86490d62312461889068ab7025c36085c129160264622855b04264bbc1cc4c4ba6fe2c92624c10d08424b6a622d5230131302e0bf8ec6978f20841824b9387fa0a1a592cc030a422f1c0ac84c5164a50bc2314b399cea3d440db8eca964b2f1c0ac84e907e2300c97486c50a2e184c605866d22ae1acc59289eb0d66056497486c50a4a30cc3528b3929d22e4c6214c0b872e4a925e3cc030a422f1c61b8c0a978f184c6198c3718062f1c1f88c35250619ac3038c44978f30dc6018bc72ae64bcca194bc79892149428b86a5176330c45f74907978e241c5d88f10989331246018c370a72178435a95389893145c61b8c0325c2455a605d42f0c1a302a622c5e12a71303662085fc9673077c9d48b3921c62a12603d38f004d300e5a3815925d2056428b80fb81f6044a5a3c5250a2e2f9253cc53b182a301c6068be718062d1c25a831314f1310e085891e966b00f459a4c4187d2541a61dc1ab1b9130ce0398c3298730bb41834c3780da01a42744c3587e216b4619c06f09d130c608589769857194c27949eb82be27ac9834c279246396a496cb6f125a2e7a612d2ff251e13a21c2c3e9070a5172610c0250475259e4b3826896f302045bc4c1b86e63efa60bc26d0fe52e7e5cf81ab033e3b5a533c7951bde05dc653471b8e362f42532ca6714ca55d46f24c13998a06246f44b93972609a2607c17502ee32aa5c1c3791705302eafe809c9813063c6644c0599ba060c7634c01997206246ee4bfd99b2065c79f4bfb9ce23c9c0da8ec6884f109c1ff4bab9946064471b4ba997562ea204cc09701325192148c5b90b8e0a425fbc27d050a172a5fac5b90b8e0a3a5f9cbf3031e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa5c14d8c8295a72b4c64342999606382c14c8d40980b30146f88177195130160c481751995129e2538c051e351d6e1f8875a981b3accaa98ef0981718a42e54c05894e306caad4bfb97f630140d4819f1dc5301672d81a31d392ffe75581a91fed2ff6301846a87e30fc41f6863e97e308c415f49f7864227da5f7c663145d2ef62e2881906550b66021804908c50b5e16b82d900e90b7616d82dd00e92ebe1ad957c91a70d2c469457d803a5712157cc4b1ced0a9e8db82a6847315f411c42a5854a0abc2e54bab85560b925cfcd7d16ee3acc0d38dc2972f06ec6bb4a89a0a60a5c14d8d8c913b070c0e28d608bdf3a842f7900484ef09dc70a4839907222740da81b91ac122766b781bf1cc120e66d68ea103663b9a1a7c83924d9020e9af8082851b0d3c70a4269851a09a444e81ab175d27160be88a09177585449e48af9c6a06246904083a5c20274041832a8dab461c231445988b21b522f7c1c1038636b222cc4591389050645788bb0c2a2a22019c14100650a360b1828c8507189c141454b89fe17ba07cc0f90a952cce09c9320916704e4599487787ce21da2bcc1d70af115264598548901f0ccc40746f984361be24e5d1df139520ee048883a90871a2442143bb81220eea5bbc1ab035e356a5aacb771ff12c9603a88211115089e1a48226964309841034affa44a4b8c269473b809212fc39d4afb842a0c1a42ecd311c92371c75a885d0f190ef61de8c271f352bd626181e48e2b408438a8fa295b30c441878e7c95a70a64673424b848a4e4c1254a67a9be46dc27a4a41a08a4c247dc4a1d921613f448f49eb9e960664701466586ea3c722e7cbcb1f1a3f041b98f1c85032bec140440d881a19922a1c5cf2656150a424d42f1092502a4f2cd230c2a34ba48bcd010822104c7e348bb9ea23c3c30a8f40881b103448b48af9d7a3b2c30a8ec291532e5c78b45438a8622a40bd8191199522a6764818519bd1e56a5781de8e870b244a546a78d4e1d0c70081791bdd1d0e0c981871bc91a9e0cc818b1815173e5ff8c148a8734b477881771e9510b61998362810310b4040406780ce1e542a18cc1032e37922a1c1850302326224ac49517fa37f224acbab0312063469144338b9e1a4205bcd47192205f46b4407b816e056403d860d115213a2211c4231d9a39dc0db8f52884f03748ff4423973e067c0d28eb887ff27947a78d3102ee3bca140ca4115fd01ee03d80b702b2108ca1294a9272a184c911828107fe2dbc5338c3718662f6c17388af24fa0462211c07b0502184c1ff80b702b2316a1ffd30d18490a0605b815925d24dfc61b80b702b24f0405b81592952184c03d9223186a2e2c1408469284a05dc4504281816e056403d8613244630d4a54822f0a3252ec61581f684fb4e342d242039826408a068c5431f6902de03d922301a2080c05b942924a6077460240b780f603441408613184a034403d80b7084609f457a8613040614541ff44238a32080a140d30d24a509f68e89253178a5692101c0d102a652a4068820324a601ec0e9852e8407080c03d80d102a61afcb1089ac840703440a994a900f614bc06880b701be054c9d2813081a302dc03d861301a2080c13e843308462b64612427d816e0344309807b01c2028404e828504fa020ca388c24840722ec03d849515a6184c03d9223092a30d410180b701a222ec4f58b6f143a10a421388c501c2488c81c828117e21b52213c42716aa06341344495816e034407088bb00f61a9c852860d0ca21252353c07b0d4d080e45d807b04062b4c05b80d101c201ec10190a50ca2183445d8495892a14ba101c0b701a222ec4f5807b2446184c3a18c35040614bc21480e120720a042548bee95b347441529470840722ec03d82028e8701ec06888bb0d4f184c3a1852e88b306bc0d58d6081a322ec4f580b708b2034428a807b2446184c56c92d9294e035c9f290a528520ad4328931f25c230d43534ad980f6488c3098c3515b12b4e23b852e88b327ac05b807b2446034422c90a50ca24cac6024459816e034428a89eb25b201ec9118bdb08b214144574459816e2ef422c48af916e244a22cc61301a2145445d807b07ff488c61a83fe81a322ec05b807b24462c8450e83ed01a22f6c22c845b21163f5404e40d180f602dc45d8b2113d6488c50e83ed01a242943068651265622bc845809c81a328741f6807b016e22ec59089eb2446184c96c848b186a10a41e880d0943b22ec03d852e90cf219c78948bb816e037c0ae89eb03e522de50e88bb116d27ae03d8613261a27ac612807b15a62d72068c0d11c910f460cc81931c0d034682b8f4f1f6e371c75a905520620f4406886dc95a7146403d80b701be0574592930d2446184c6198c350a4613a417283e9135a1afc0e78ad2818f031c36e4bcd819203546cc4b25816e50bc59280b703be2ef661b92e0964b146405b80df1202027400e884c9643038c2974ad3968e2b4c0c088a0816f02dc27f8c5700f624aa4edc37b1fd5156e2ad8f4d179a3812495c9db2af52316462933a8dab39dc7a981c11b0502de62992530c2601ec9118c5316421b54a148c5f12560ab417092ff251e02da36acb210c261b543a1c3ed16891b56309807b244630d45908c33186e0b9c612860f23a20a948a48c53217219245de9477177e315c9838aa70552) (ReplayFast.packedGroup 6 0x435234ac5a30d29280e190877293f709bc2f28beb17da172a4fbc32113f1229e4fd8321146d20de4fb8a2280a70384029931e906b2ad408648299c463b840be8d0a903b2074a034695914e20a450184188ceb0d5c41a45378cea14dc7a48694903b194c8364465821a20dc1ad86c52851003e232860304de2074007948294b3309c253818d1705064670f8d07032e3f8a0bdd2bd14b206440bd8cc494b3296475f47a395261e8c0c6817b1bd11e8e3d18e1c95273afc78d81811bf129ee70b818d1e29296e52d8e1d1e3606246824a5bac6606340c88c9c94b306146694631a9f205e40c78cc286970d2c3184a07a7562f92501c50102da47624a6c03508a11a062c4832106861a0241bc4510b4700d40864451821a20dc52c810d106e229c5808451135e25342d18a072b0911461ab80b521de11442d382572876078a453c837021a29542d188a714720ca452c87211fd2079c391834121f21ee45288a03145e1da45f7957694b311f416c88168b4719ec2d14a178e463fa2453c6cb193e229a4c7c10b167920de0868035131e20dc0864a0b8316392a41bc16d14163a0c41b89ae9417295451c8a250a0e0ca43908fe894130b543029622931f20a40868b0b106f0bac580958903ce57941a0898f106e281e3dc8769133626444b6954b135520a60868829114f05b49c0908720c6210404f851f2b9e2992414c26f02da4e0483188410b02147c9e48a64902f05b440b8828906f440487b867d14f91d060858af2896f042c58c410d821a441c20cc4192282043220cc41b021a10543a084b70d921404837865b0ca6106225bc10d082a1b2425b8979249a25c428086c905c225cc4a184fd06960b24a8c474192a612de2f2870c8837042c55e4419a9b2100c30891e7114e0124426841b216910560869107021a105420c8add0a022b440488a168833105408684191586140456880911415106620c84b70e821b2487f85070d921404568809120aa13f450347418a0e1dcc33184d726f6296a25bca7b156d1066554850115a202445044415821a10545708abd155e140408590ff24122a7c3c88ace882b0434926810d0bda2a4c20c8ab1152e2b1427e83f70f222afc20a87bb14b1106628391010f761ee439f876b0a021da454a85d108de581c2c1846f07ee174420c84fd106e2ae442684b715661d044b94419883241540c79546952b2a5454d8b4d20f52a4e5508aa315262aac24784d709fa14043ab86d915492d361908a5695a3175c364869a94f71404b06441588de10522d1c6710cfa29ea18bc6c91699043618b810d0ade297456f89c71576198c3e584a52a86168c56d4a1187ca31b2086c31715c6284405a917d021a1e6456d410d94ba2aeca948a9d0ba24d243dd876b23ce52c4971846d142a581c048858312fa0434566958b15bd28465638ae3138e2aec33d95850f721da456f86632aee29724b7c5b314b91ea61398c348f034c0452747179a62065472446439a2a400c0cb8e2c8beb1774a9f45a38d8e44ac3cc81db0d2d15be9d4930d0ca62b4218dc34b12dd0c5e5088bc90d8e1ab4986912b2446194c3378341158e2ab44e38adf14ba12942fa83a904520c842b783170f021dfc32187170f52285418d897d0b462b348e58cab1539168e91e8397242a160c2d18695047a12c47be4cab8ee22aea650c6632b0d0ba61d482e894232f245638adb155a1a9456f8abb021640a45084383a37e48f400f802507061fca5e4cbc9158d29669a48a5897932b8c556850715be2aec33184d726f62972341c2d522d657eca61942f21362f22340c6810c86540a2d8c4b1095e3a9218bc68304520d0c18b85b09837100c60d8271182d327e0b693e922512f3e064906b2595079e0b681e710692df65be8bce993309d4aee4c91992205e40bf8e04992337cc0c58eca991b181416a94f098e746ac789423384664c9a464c8c91ded121663984849033195c3288818979f37e4669817d1d7d22c64588cdf031632a20f1cbcf03c5206632c88190e71144e01d851298db16ec2e0863696ab2d547cd49c5968e27145c54b798b7617045bc41b5836a31b47944c8b896212bc7354c8998e23b040e18e4e8c4f0f94973825a887300341c7843884cb189c1324c8587ce541a641c5bb0b8218ea0dacc6d03691a862eb86a088c31184a51846298ff0f741ec904098ef04fc0a28dd698e70de41bb8f8c8edf31cc0d1876e98e73b940d68d6a98db31b45ce8e5d03623952638c1b7037a399a637cecd1b0606e47964c6d8346067c74f4c178806305c60d4c67a00a06a475c4c63962235220d3cdab1d3e069c7944c6190660c1262fc0ef275931761d283a300e64ffa251c4a31c8502060718081295506d676481b51ce527be4f7818f032634c24f5c9eb031639121e8c3d11e9e062c72446a98c221aa262dc0e325c1315e036962498a7340c65b831319d1312e33692ee986b08d415f409b84b2026a5f8c27317e130ae2de82be90034a044b1466582da2002242c6651e1d1206242848100e9309e613836b06d23c0a613d53306ea3c12612cd7f037e39ca605c61d1815306e2ed9124869f0244248834e982b16ec2e0863c85db392c69981891ea5083e176820e980330047384c139dee34cc0be8e4a980b0c2caeb909a9607389c771817d1a1d2b4e6028e0319be05f4764429795a6)) (q (ReplayFast.packedGroup 6 0xc2419447b1950a2fa45e9422f8b7e196429c85b90a7e08bc955949306121ec431b87318e622c1a3d8c051160a2f842e385390a7614fc2d287b117ad08be006838f0b7e14e42dc853b0c7a16941178a47162614e429d8a98948f14ec29c85bf0b7218f42d28b09187926f66348c79282e2f42047c6570ca21334006838f0a7614f438383c7278e049429e853b0e0e0f1c4de8a47011e2eda5f4c4ff256a4b82124cbe904a609246114be9988e091c6164be7987e0de460c4bd7983e1c04617488391062f5a5f0c00d07a60f546324b0597c22c125efc26106052eb65d68c1097bb171429f853d02e2207a5dbc1eb1219291e006838f148e06245db4bd7982204fc5f34bd5807e00f45f44bad831e2eb25e9cbd517f205fc5eb4b9ba7de2e6c0c18bf89793003c0f94bbd81fa21525dcc01500b6044a361c5d70d852ec669d8195190119ae02f805d0cd508de9768c39046d2d363008726969715c42d249b98caa0c1a374c6e91665074e5e9831103a5068e63781ad034635ba2c9c3451371034e06986150b252b6645f88ca95a305f46f148e391b60c844714aa39cce32c40bb8e548d9f58a41c646a1a7722e6c0ca8bd6857334240c48f1e812b3cd46c08f43012a3382138c2b90c2a344a00ec01d0026006c13886ce895312a43504a9f9ef62f7c7504327864e2a8c7034a95a0ea1a6a393c63f0e4e18f2516ca2d0c2a27da14cc297032e0a62544d57915a105e654f81790316379a1edc3db07b22d2a508c01d004258b404e46a19a6a3d540bb8ef88d2b1a343b946938ce24d1434946278c4e39d21d8ccf91c26062478843159c52062479441e1952a40f2007c329001d049e2eb86a10d3a1464326400f824e003c8a041d3862a3dca0b2c27522d1049e09380451699049e093816503a61a5450a8a890a320784137913a82cb2b6434a81270a32132c0248a11039e2ec41d88a1502ca05a46034bb18d2a049c28c84cb0092074c0f782dd12b9284634a81270a32132c28e800f065628443d2444f9e3a062c70f412783a6113c34a800f024e530456ec76d0dbd113e34a800f024e077c2278a64956f3f9c71181971a15074e55b8bb10396074c56e4bb1942a2ec454447178e2e066c0cc8cac9513564434a41879512061c0cc8df49763285455b86950a32132c0248816902709bc91641e183c2073c0b4938f066e195440941e1899601240f04b83a81650bc5049199277d2d3640b8a1495c346a47904add942a4a8c4ae4ab7801e2d72558d48d0dbd049e9d58126934b1cc4ada4327831605fc76641278f1241fc3c48119134a4a94093934b064e132a36fc6df19c606547034aa382f237d254ac61520a12a26724817f1de50a8655b82a093af2d1c3c68c028a9f153c5ee43278d120c9a14eca891f363d9c14e8d988b43168411b470b8b7a1c2a2d4c60313ae18f22d0c577047d0ac61e783d52011003e42486c915461a5486a851f001d078699e8ab0801f0ac45328a95109216a400780450c56187c029864b1031014e0708052801f41fc0f0800f03bd0ac634a8a95109216a43c4907f03c2077c95284cb0c56187c1b081270ca2471c158826f1da60462007c5a1281650bc00783608b4316849df405380a654e22d4c8490d9216a2503ca070dad16a62d48ad98d2a564450a4ad18cda49b2567cbb915b23a5255fce45032a34b2438c0e310e12ac6266864d0cb62052554cedd030634122d4c5010b522a8e0b68a14912b54dc44a475f8ce219f43af47a58922132c3d284cc8b531a542d4884915461e2428f8a6495470cac24885170a36132c2668aa919051e9634487a495072a0c55f8cd2950705e40c78cc48b532ac49e48849152a1a54567881715060cac5de9069080e4bf44348aa30b52527c6024acf90921a54195840927b2320a562cdd51c120c5470b4ac3aa9a062c9304a939526387a55fc1831d7d2ac6a60869495531a241f287a495074d7cb0e4a59a5be132a521c5c516f126963c493ab03bd212634a8a95109243549d589a520c216ec86a8be50a4a072caec86ca934b1a5442490d5275641842e285c10b9216ecac894c109222a54ad9942f2792564c5bc884d00d601a407083312a62269418595f506c22962424ca950a021b2a409c4cb0092204a21fc43f135a212493a464d8c9219342664a3b888e4b2a1dace45076a4122516d0371c6e128480649f79c8e412c250901a920f27dc5164859947621640c281811939216666281971bd11d7e33c8a828daf2ec44838a42897b12fc25e42038406110c2238db487bb1a34aaf43d795620f7481d83d72015105e42c84168c4f32f40c48de08aeb189c2ba8452828f3c0c6b98f0b028e00eca3044df8ebe1b5c26f803b15512ade55b8ca502ee37b255bc18902ea331a54fca9f1d792ac61ec8ab0933f3cf43468f42828f3c2c3468f10806700cc4cf8146817708fc11e801d00d602ea0a3c1471e312ace22384431b1d051e0a181471bfd2aa66478aa91af52ac61e983db20290f761ea83dd201d13861ec847122e21382554c1891a892a8e9df9600912b22546fc4a9f82fe37da4fdd3bd13f52a5e54b8179031637aa54bcec302fe37f20edc60d287a41c4834840303b6146c23349df8b1216444ef4a958d8a1a940858a2e95273c740c48d06946f0f6417f41278232045c952812689c30f642704a238a3e) (ReplayFast.packedGroup 6 0x190427c87c102f24f82069c49109d60eba061d42f03724b8403492b5235a45bc5018e1081330ca48d68a030e46113a030c8890d95014e04f8531010e014c2678849021a0eec006810d0922024436580110d0e55c42a4958f03b2075c36090f10b6e157461885511862043436595710eda01844e3409588d622c2029c00d010e027c29886cb00a612b424880110d0e435c04c80910a9219043e0932d22de4bac5de817323f201c409b8903010a12ec35a835f08ce0f041be82a901862efc1eb8095021607ac86688a9028e18544cf8f3d10f6557a04ac3b101862efc1eb810b03d60b2c26f86e10129026604f85310d96014c008808701321c443cf831922de01a494792e104e2158415c40998a622854143884080a7027c29886cb010e026450a809100a61c4417a91211206034c229841d186248f42ae85630b6e16f41c6441d883a344a229c6cb0e220244138841d186215742b185610b7a2dfa20ec627038606a47a840d38eda034a1c6d09b17850bd6365871108a610742a285891921014e006809f0a62021c04c8a1501221b2c35a86b306be014c890857d25d64bbc0138855010a240c4628b6d0c2a1664154837d05ea30c204cc00d013e14c436580870b26024417585a10e22214c1c6922f09d613b43e086b10b7202643bd8b7505c20c1c2a682051785026600686cb04e21584abf827516fe02622dcc6cb0e2210742a285890aa1168600682eb01221b2c359865d09d621022c9c09f0a621b2c0438841050e0e343658711057244cc44b856182160d242c942b98652238c20e85450b120ae471045458216246220ec10b12390e36388817109da13aca1792e100da2e9c1e2838d271e207a143c00d09da13ac36586b50d660ccc32e866d21d62572069d42f177a23142cc80d30c2a2dc45ff4179801a215414392ef0ac219b2029cc91152e29940298615083a05e2043c0870a610cee201955482832ce413493cb067624b40a0427184e2248a029c00d14ca2a5c64880530c2a05e229fc10b03d629dc59e8345252914ee45f896685f714348d8409f813e126c29d809105f648f4006853b0a7a13ac974807100de16b434287c112f914f6420897c85f700342d290970d0a0bea29dd3010232045c9d5800f22f201a4010801b093202743f9906d236e09a44718a82849706d41258c89173a395229cc1b519122e740d88aa2813f027c29885390a62212404883bb0d961a1c86b81db1076283c2db92448a730434267c0350d9512ee388879f287a57b224dc6cb0a6111ae0d881c51761114e532942f037110fe555846f153510e6484846f12210c06338867b124d0a0e0d88c8883730a0c0dc81bd036207146b141b985061dbc76481b91afd0a0e1418301172e3b02180c1a5035e359a141c76f1e5102865c8854516b5027e29886cb013e10e405084eb05061c442d282f5a47a25f2141c00d0142024436586b50d664bbc42a879d05ea0c0444a828306ea259a17ac00d01224b0c17a94c5247625f2050ca6518c24ad496180a1247a531221cc531142a027e365809f05d621043e284eb25862dca04fc6cb0d4a2104843832909da027c21c8894813f027c970826f08a6315c30385fc8873042c4834315862a344220ec2852a190fb62cc83751c210ebea1783af04d10f760858920875f04cca79813483470d040d143878fca168218bc477087d02a629080a8857b57543ae42918d8a0c5a125c1a518e1023e248808e80a3093c02842498c161ea2117c41d1909034614480d081d70bac42b4003855203aa000c0030001049633f84ba81530fb44e5408f870e1cea028c31f0495011e1e783ae801b171432b84f100a21464028800d0a3e133c3358049008e011429d808e80a300343358049008e011432886570a7622e402885150a36023e092870880a316fc00680430b8a012423586570ca222e433580450a7214ec0288517024a223c442888710c2161c38d4051801a195c32888b900b6017c2748530801b00340288a450a361454074808f0a3a16fc32886b90152121cae685b9231251d4525864b0b8a195c980881909f22f744f98a7906c64fb2054c5b90c961a7429c853b0bea31ea047c00d0a3a1a84006864b0ca2195c32c948d0e710146006851b0a3a2f9a006c00d0b7e14e42dc853b00a2145c0548439011e2cbc31b8c7b18d62ed438c840f0e0102a602882bd00a2145c2dc85bf0cb214e429f80a925562cbc1848637134902a6028808f8a2e14645f340518a02014203bc1d124c5014602880a900ee01442e286570c9613e440c8bdd12fa19645fa8b3f01ca42c4182407780a221d427f95b280a30144980822f0d410146298808f045e014403b865905222cac1248b2b0cb2192c13192c485234f4c542424986064eaa03bc5c70cb20cf44be40518cae1944266888300a22f84006802f0b8e14e42dc853b0a7e14f45fa829127ce4f148608bd504921b4c3718b9b01ee126c013870700ee0f1c0928a79137a2eb41ee8b4e811f14c411785c50cae192c40c84f917ba25f432885bf17ea023c4da94910d8213743654731a7860c0a380c28115f908be5a886510cae19643258a3d160a2f84006802f0b8e196429c85b90a7614fc0288bd3045e1ec49f392ab0eda524c184840b148e43045ea824900ae1cdc398861308ea30a43808c1c948f196429c853f2556))) (q (q (ReplayFast.packedGroup 6 0x146c23684fb08fa100c2d3890b123e24a449c893d0602123c26b85ed0ba21d5c467892f0d523e1446b878f0c35169e2d381b90a162be45b4834d0ba2109499887bb16c2266c3b586a92ade27722d3cb6b03d6142c7a940a1803a02845ad8b910cc613fc587846d15c62a44b18809105d649b45c485a702f226ba2d3cb91171e17442f58589269e185a050c93f003a146c05091ce8b4747fc22c45a1a5d6007a2cecae50a1a24222c9c4d70a0e413a2b5d30108b1158e9e986de8ac3152422c454fa602153a006d619001a52342aad2e90dbd00360488491106613e493685bb0b92170422a800d0f02132a2a8c55126021b7a2a8c4cb08b611622a7ca4f09f2038caf3454d89f2115c134454981ba476a006c00d10e112f600684bc8a8b00343414541801a478229fc00d17ed020600680808a7b0034605453b801a1e72152c00d054914e600687f48a630034ab244df801a1d8a13fc00d04fd133e00688688957003425544bb801a512224dc00d247107de00681f6890b00343da446b801a51ea229c00d28f1113e0069138883f0034a43441d801a42da20dc00d2651101e006944287db0034a6143eb801a44a21d8c00d21f50ebe00691c6874b00343e043a3801a50421cbc00d25dd0e360068620870700349964365801a4caa18cc00d265d0c56006929885eb003498f42f3801a107a166c00d101d0b2e006909e8573003486942b3801a42ea153c00d0b950a86006865c84e326149a48962837307ac7a9401d89fe00720b0ca032359041e04882150565014e2f685f3170100ce7cd83791e59007600e803325c6435c2d1801d02c2007c1ce806d1082014c0dc8b5e80a72104029810712f9058600e816112fa06e60838a1482c30074019853109da13ac0dc92e30d8e591413882a125c6435c2769645226647c4153876d11ca47c4890832902c205bc16542a78652225404a88e285434b8cb22827105d648bc9f0913329d622c404a82e10a761c8a0dcc6b50372202c2aa866c84e30034980827100a64ba43e0817100d21acc35880b9245e169c87688cf23821662112c1c31cc906e600686b3174905068e089668067007429892e30066003c22883bb09224c14265866f025606e458582250d9645f459487b90ed22b7c2528a5d22fa0c840a0897c844b05b43879405003e16ec36d41b9a96241b42bc8462806700cc29881b90d95050656f91f7159a0e5c10d85830e8e034c11287d9138d04be302960e820f041c97591bf0745041e1c194048133238c5704033801a00740ce849b0c2614c40a094050a82007c1ce806d00e201cc1e483eb0a7a46fc04c8331006650bc04e8b7904d2006c27c8491025d00ce2a78ad3054200cc5be82530d1a041c2ce850b0e9e517a00fc01f004a101c3f94141801a126c00e92e3075a14c40ce84ed054e0504975839d00da4b848ed897d29860d9404a4141801a007424d853109da4b8c1d6819d02de05042ed826f2986172c8f8861f057226740368069074a15b463a82cba7160fb215cc00d0a62126c00e814104de13b42ed85cb0c3e06740b787e88283003427692e3075a14c40ce82b90c0a09d489c862b0baa0e8c1d2802500da01cc8ed8141057e0bcc544823a85734f8429882a725c60eb40ce91f106ce0252153d2e3075a0674980827101324ba42658071074a15b40a04117a56a2e4c8fc4095812a225a029c1170232008c0294287880649e2138d2eb25d2014e038839c803b014c00e86c70a6104963228124803b007400784510a620eec40b841b12fa48f454e917d1576129456f82cd15990076029801d0a6209c40dcc1b9119d09c658581eb069a09c44be8a1515762a7491e8acd06c63c8a138c34d03d6210484384ed001a09c4143895d06521c842ed826f0b961f9c78a428781220d3c0bc899112da26244d186630abe0b342c195a90d2109c64d58a5102f3176c0bc4147a6b223d200ec053028e00740dcc5db120623940bcd22f0fce024a00ec147003a014c0bc81b904e207ac17d8af9167628e4799923d07222d82138c6710bb6142c0f58f4709ae2aec58b8a2f1082024c0b18605039227620dccb6b0a1607ac7998b0d16ae29441c8923d16f505e65858530828f233c00e85310283266c0f58b0b05f626ac4c884d71e8d007600680530806180c3cc83ad0282176c894801d28f6305c0b98179292d0506467800d00a6050460d853c828300341d687990c06100c29881470282176c894947b0f3a18ec0bcd2eb288e167c2b88c4a828325f4a17840302de25742f881410a16266a0a0c00d116205043bc92390c5612120a3c00d0c06100c0a385db2252530c3ce836501fa14fa0a3c10b132505068ff806925d222c2083c10b16b1034e4b78ae2818719cc061409f98c632ba043d113001a036c153405380a6021c422853081334c0408c8117275601a400d849920da02e4134405380a64c042988099099e027c08640c38bd615aa04cc0530a624c0404c809f80221b2a04cc09f00a614c40438c4326021b2c593809927a6042c59d8a7503d60c8408e8e6480c301843d781af0356356204cc00d260209a499585390d6605040378107023101869208f4680a7014c2988061099e2b6a030c053013e0264298806101a6030c8d68723068a0c52069c0610d961ad435980d315b600343e0872309d62b4a069c00d01a6) (ReplayFast.packedGroup 6 0xd94a0593bf03aa09ac11990d921125192027c1b701e6143c3b287670de61ccc373812100aa013ca0984711b32102ca174123836e03cc1e68443096a143c3b287670de61ccc1d581211b32013ca28942e81573edc00481811db100260058faf027236645e680ab1f6e00240918e15032e33ecad98fb9147e152c7d341238156002ca12852880130024a5d8e14801302ac7db800b0272366409180091f46065c67d95b3084210c42338fb911fe170c0e083df07020c54256856a8273002c3df81f9050e12ec0fc845d00123e8c1ef800b015610dc971412380123e8c00594bb1c2a02ac7db849f1f660fa409181cd09761efc0fc86110e3a0fe421b85e2824752ec70a8fb900163ebc6cc8bcd147e3e9c0048fa3297638540558fb7093e3ecc1f4800b0702048c25690dd2865048ea5d8e151f7236640e0800b1f5e111c38f878c815752ec70a80091f46002c7d785191f723ecc25883d9015636645e681c10dba1e347d386f525c61ccc205949481573ee4a5d8e151f5e03640e684bb0f7e07e467d861108823164055840b233a1c72055c3d9096203bc09c802b007a11c496a84e10e9a1bcc091832321623e42004c38f29760024b1d851915910026a5d8e150272002c7d783cf07aa002425d8cfb18b2065c7db85191f7217ac7d9400980163ebc1ea83cf07a636645e684710e9a1d2c39286e30726002405581c11f710f5622081f91b32111c7dc43cf8816103c214400b81ce148c28e8fb91f663edc09f84b1079e3e8c24e83d50c2e2d0470a8ed90c3e4eb4005872b0816104c214d5b319f50f3e28e8fb7079e38540c08ed90852065c67d43cf879e0e0428e8fb729763b640c2887719f510a621495b2879f3ee42918fb30a3a3edc7d383cf0c2e3854a5d851d045e13d230fc19d2895185e25881810c2e3b640e081971b3212ec67d461b8be63c4a30bc49f18bd17ce0c98fb68be317c474581ab1f7117c60ce8fb9034a3b6407e91f903d22d72146d26306ca0a322f5c4b112bd174e2e98da31fb611147eb45d38ba636742218d9e8ba7111c5d143bb87763a4a2e5c6251ab9171e244939c8b8b0d9c3f382be839319e40e445bfa2ce13ca20cc835083116e66c683131ac1169e1c191828b4746e403d8593801a14b223fc25708fd16162c48585159515ae374878c8ac70f748a0893e8aab01148d742c785d64dc2138c27113160b1c01a8970858f25c4138898b058e0b24a5e8944858f25c446189630aaa04741a282c9128a09c44c5860f058e0d64876913722423a8446189630aaa04741a2912103d6399c28f8561a2ca07e22a6c4910c820caa138c98912c6184c13887b90ed21fb44c3872d0d221b6484a851f0a99157e2af897088331064228455f8fda0b244a286751186157c4c091010f7a1bec35281eb12c641cc4aa8163254d157e164894513121404a6f816312e21fb433a88c303d620022aacaf91306155497d8a1a8aab140457c4551801a14aa2a7c1cf1d0502269188089017d153628b800c87c34c3c1f0447fa5da21e223dc347118110660079079083110f60cd819317b11006200881113ce16444f4440193c6277c4f043e1863627220d0c1a11c0634ec0dd8de483430f846a481a11be10f860d781a51a710eae064844507550eee25984b11fad0e4647f94a523a90c06646897c85f70964a9042ed8b46108a159c3f116990abea1286de8507401479681ab1d41092e3018400836b06d4141824a841b0244a6a41e38bb60aca0dcced314de1cc20b5c7fb1262009a0b4cffd1fde1284714414795be271c52e86810949022604482a682830cbc3e2413385922522006c5010019030e84a8761252d014e5588326803b0f84106400d803a146c0068053018604340078687107655f2061c51b261a0d6c5d78ab5285244ac0b4948917c6078c0a8928f0779014e00e851b001a488c02984ff01865654420814709121ab4895865306be13e42e484570282498c099813516be01bc01082d50476256a0a3c51b09fe5864aca90b90266194c0a0c54d1205030e27f8053003a146c0069223291a13b40a085a128e6030c895814706bd030e86b948d2c324ba48b78561018623f20a0c1410c0244ac405862d0ac62d720a0d6190aa9034e59682c913a90286147814080a7007428d800d244611ec23e860d08ee11fc8dc94290d2e100ca468ae9087a014c05083590b4205cc56383c301ee030e1768f3b055e12d445740a1a81e116449c88f511ae1a044994053927a2d5c5868a8d16d604740f58e6f1ce6322c97183c3135639a497590eb07222dea006c4ff0142003c228801d0a36014c061800d0912121c069801f065620cc3d28409260204a44238b2516ea57ca069d48d09da05b40b5917d01a6051e1f6897c81a752241b081e5260243ca006c00d001d030e0078ae302da3a0c4d740538142003c228801d08fa12441dd935d15c6014c3af80d323ce45f41d390f70f761dfc56f8adb01861292069c9c715be2b6c252858901a5028600e846d09f602840dc84ff05f60c04485891f122617e448181470f761cfc2e9892f11ca15b446743018372007428d80a109fe0bec2488301291a15242b586de8603153c2a642fb8a3611f48349227291a154448f893d117624cc331855f11e906e6050801d0a3613fc18081b9123e24a449e8593122506e617d81b88603)) (q (ReplayFast.packedGroup 6 0x1f7a1c7c06100ce016402f816d021a1554a6084910a2a41bc245433180c2016c02c933280c3016c02c8049008a0184291851d0a4e132c20c81f280c3016c00a811314ca1a9c21593c88033067402c804900260cc41ca82d900c20e441c783a30a3a012402284cb10a2006402f8bb9073a21cc27e83b48747004c02c8049033a0e541c8809d00c20e8a1c7c061072a0b640248331033a01640098391013a2ee41c788b080c30e5402480430eaa004c02c8049033a0e541c8809d05b2010c02283310996006402f806110a22ee41ce887309fa0edc624850111210ede28e8527209901860248013033a0e5402c839105b20cc4022850b10b6220427e80610a3a16c481384b51d5d01861988049008601140308c8b095e12c40d78d56872b016c02c801500260f3c04e83b7079a0e521e9ccbb0366324a1dbc049008a0cc426583b7220e224402480450662132c1db91070a1221b21e7c19d00b6016427f83d303e62ee402480450662132c0218b9f00c2027c0c6849f079d0f4e02480450662132c0ce806700b60164021805d00be012c1db88ab03e60cbc2968061118a3844085868d10f90f3e4398f39096639ca198c9a706610ede0ce83b686630cc41e6c05b00b2513a198c05b002a044c00980450086016404e833118910ede025886f0a12224a1d5c1f706090e8e00a805b072b044c45843318a2e116208ac1ab1aed02561ad841480cf0254033884a812b019c02d80590092010c04a81f3232621b408a835b054b1b1c895411580b2016c0f980490086011422884cb0a46149445b409580ce010c04a87df0f3221b408a80670a1a142445e87ad1121045603381eb008635fc053880d054a201204ac16d00ce010c022809503be1f7a04ac043008a09a2033c015012a004c08a817300b2016c0f985d706621b241ca8bb91486019a198c01300b2140c04e8015012a04540b9805b03e62ee453241418c020a9a04ac095022b151c0074095812a016c02e8bb90281025602d805900ba017c198809527922cc428186d0812b0cc402d8015022a01640f98043012a1f22198c05d00b60cc400a811500b207cc02180450fce0e8c13488e315850e8e2eb805900260cd4a6882a7013a13b450343958a022a521c9c5210aa90e3e2938049008a413c4169032854b09ac16a8605236904f61528366815314b402c813d0d362294054413d80b6017c1c740479f0604f4023438f93a213a21c1c6630d250e06024804305730ae47d242f182162202171d06902e205bc20186030baa0a9c24d808b04f20edc0b5842717f90b4e08182f102e5080e1018936833f28145cc81ab033e3b7a15ccd95088a3eaa146c59f06f90a2e2c284a483b718340ed846484ef024441082a083b7076c8974147806a15bc0a387cb157509b6024801f078d096e27a84f30b82576a123c26d09ba181496c85db05aa57d40fe828a84670b8c50941a188061e64301846b231906167908ee1034a3fa20bec34d14bd04ee7968b1b1dcd04e6170800882630c849bb412384d2498c0d040d79d92062c0c78df11996498c1b28268818b48fc94e8687070502ae2d384c324a501f61ba8008809f0f649894047848e0c4c1ca400ba9be16fa004c0091e26002c2f94039808a04c4010884c8013002c0048e8b0072011c0e590d4808f011c7d980091d16013c9818ed8809f00e400595b88073002401c8e8a808f0024745804f1c2a4e54023800b00123a2c0278e150dfa435202ac3ef04b5013e0058fb703023b640238009005e3a2a023d60500170024745800b1f66146428a93011e263ee47d78e150be2013c43380551b32111c02384c11f4e0f341d587670a1d01560eb828c809f12b40058fb30a32002474593011c2a011e78980091d16054c0ba94311db100e69ca80091d1602cc0238ed880170024745804509aa003428e8faf07b23ee400583a31b32111c01c8ed903762f3c205944100364c6c023c17f1c2900e6ad994c10165002e0048e8b008a1354006800b04ee00be07e81cb247d002e00493011d1500260048f130c36002c7d78515001a004c9ec818f19f5002e017800b0012186c5dc800c805f00bc6cc800b00123c4ca1281591f723b6422386e5095a12d42628fa6805f002c004861b008600e4a058365001a4a94a128e83021a002430d8039001650bc2178fa3005e010c00692a501224fec15c80ed02b2035c789813b0be212b427284bf0242508c7d386f504820b4a01cc0430016002430d8c73284a0032005ce150012062c789400980163ebc0048ed901e6013c28c8fb91f6606dc25883d9275a019437a86e700723854b1d817d19f65114217807d25c6031201cc04f0a323ecc7dc84b100123b6407981b700ca1bd4373800b1f5e05545dc803919f6316402380d914763662023c3d9027e00f425880650dde4c4c12086f50e661e6c02a840f1f462d248328fa71f76110c2c7804680ab0904a0f84751f4e166c3f58fba8073013c28c8fb300123b640798fb90962002c7d783d9036e055408c809106324c6c00d80650dea1ca439986f10e0a1bdc381879b01be5104a2286cd08163e8c91e9495285a36647d38b8316963eec8e1803905f23d6a027c00b0a5202ac70a81551f6e002476c800b1f5e3ee40c28cfb01be048c7d383e30f56015402784ad0989015606f8faf0882111c6cc807d285e) (ReplayFast.packedGroup 6 0xbf6363962285630ac480b83cb20590be605e86030595072651281c914910bde0db8492838f196c0e3411b8e86265a05bc11b0775008e01180b685df009c221409588ca025213fc34d11a5094e00788e48483075c8eb41d58a2a1202096c19d0259049e3648126810309fc04041d38b7236920bdc1d3153d04861c28232823f2b1408f8e0b0626375a08fc311061e374a07dcacf0aa903e61c3805d0a5103ce7e28fff0d1a401a065cd11190e07046584077870a044c0108a6f05dd008e01194e3285d008e36b80770a72008c0658ed503aa3b8c0aa93c306d23b72065c02300ee07541b58ee280ef14e449a86d6805b0aac88940238dae008c29c80d902aa2b52011c5390dae03640aa8bc9005a008c12982ab08fd00b629c86d701b2008c12c80f921620bf400782f92589008e2af853902f6024436b80d902aa496c03b8551007a03cc06582f705f242c42938525033a04342a984ad099604fc09093410dea1bbc63f931b24224b149e192c300460e8412080d1005a52b44358d22819714e40bd86d700ee496c06c855f01f61494065811e84a7060c1b7411f82aa132c08681f281f706742a640cb8aa62aa429c86d702aa03642b487e301f6094c34685070aa203cc065811f0aab15547bb45698a721b5c0bd82ef2635013e377804e8aab2b3c74e83131f7d05ee29c85550f120ca45fd800f11c605ea2aac5550a71157e0c18d308aab055406c8bc88aa7060c6944551830632e22a6c0d929be46dca3445398a7215340c18ca68a9b05fc29ccdef032a3322287c0d914cd141e06c81d115ed141663a81f286df33dc687836f1a090bbe17783028a0703f40eb91f889c3055400b44dd832e38a46eb81c11a810b9e5ba82e689930aaca4844c19f8207046cd43a9875206ec0db8d548753359c0e08e54863b0e941b14125863a047428483a9024912feb0c8594892703cc451448b89320062049c3b10125120628e800c88eb0b5413595a688e3502ca1f81de88d73b4c7f043f987f2126a104c2eb0411118e2c1943488bb26c44e38a531285110e0b880668817102c22e90ff0216110a22ec45d14a6003c28288dd04660d3439a86d9141911769b1809104664d8c327923701220d04333826f081617949438443084a1ee43b489fd2a965304519444d93d6066404f44018c260b242004443a49a10de21b87b90ed2298c578844315de1cb4a888aea886f110c226843715e511368838af0888b037429c444394322bb42a38af0886f4d2453141c7a262125c0e38066876b1c2c1da89f488631814a7782eb012209d42ed81e305aa1374a64922900860124a1582a1166e0afa217d22f0f1510ae14a836688530ca4a5b93068843124486a84f90a2a305220cc5c30b7a03741654415aa36503424c906c87d3146c28f851707a10c5e3e1831687c700540bc42e385920022009c01305c50b4e00982d284ef004c13b43df8026164a1eac0130b450f460098550879f004c2a6416b802605aa1e6c0130b4105e60098178801b004c006401f8026007a1dbc01318c10ed600985688747004c40b4221802608821ccc0130cc90d3e009834e872b004c24042d780260b5a16ec01305b90e4e0098bc68723004c4ba438f802622b2045c01301150e2e00984c8870f004c37f438180261cf2075c01301d50cc60098640838f004c0e342f18026214a172c0131099024e009809285bf004c30c42d980260e62166c01310810a3600995088373004c41f40c3802620ca054c01310550286009882680eb004c41040678026207a030c0132811017e00987b280bb004c40d405b8026205202cc0130925012e00982cc8093004c1c540458026200a021c0130ff5009e00987f88033004c0134017802601d200ac6c7002a1804b11401580260bac8f986010bb2005498e8e83067a0e1c76981b90b924f0c146830304ba0b7c24093870aa618da00ac0132256180441840138142004c362801300c2005400c806700b6016400b87db00f64832009c045003201843eb800f0122010c024801508c6019c05080590026017420a950126c60b9404e89fb0fe1011605080430092005423180610032019c02c801300ba01143e7800f01221054a80936305ca02744fd87ee808b00540248043008a22da00bc00f014249f40218049002a118c030801701861052022c04b05e2011400780910142010c024801508c6018403380590026017420a93632a02027417289fb0ff9011688087bb0e92010c0248045002a141c2e5800f01220284231806100ce0164009805d082a02a46df93632a0212cc04e82e5089a27ec2af83808097010c024801508c6018400c805b00b2017402f87e10096005400c804900861f740548dbf09ae1f4a054c061120102860308019014211443ef40a180321f7c03080430092005423180350829018602480450996006403080a10f9e005402480430fa6530445b87cd0a2e13f410140a1802a0b62030c04517720124007805b00ba0cbc248946b09a5005600a83310726018405485150aa9018600a85230aa900561ca838f0662028400c8015002601841c88172872b14041984391a8da1f221c7c3310142003c08695bd0a3651b2198c019071e1f7a029c05307a10286030801500260e3c0b9833500ce0cc402c805d00be0e4404e848b114a101c5dc870d05ca02821c8c019249a)))) (q (q (q (ReplayFast.packedGroup 6 0x8e01181550a3e05fc656402383de05540ae80ef02320184691815502c6008c65380f10056053c65c815b1a0a030409b8d2d01920f6401e844709620bdc161832323c5018608c816302aa01a40c0806114ce31f2030c1550302328c1ec814f00c2058c06088d9088e018c5a041198232149c698411982aa06042938cac81df34a40c08ca4818303040aa80ef036e058c46c40ef8182053c0aa80608183053c060851f197d03060db829e815b53f4132862b0baa03cc0904065a5524f2c15685db08a5018e27e8bce80c332e40c08c94800300048a08051801e0e7a005c3a9038607140de8d4c80030464005800f03e6039c8d3945700c200040cd819919450006005819b00a2003c7f0822b234e515c03081f3018203640058063088e00ec28f852500ca326c6528c9d049e052c0008c9703764b2c3e39534800332940a58c9b049e111c01d800f29b2000425680ad177e0bd436c83a0815b0f6496a84fd146d00061ec844700764a2c64a81c1096200043ea91e280cb066400540638336066463e40518016003c8d3945700c204640cd81991951002e007851f03e603648d3945700c208ac0058fe300a258e43c48c0d11c5014628f8abe8017003c28f8525066e07cc07380d90182469ca2b806104563f84028800b2c720194017806280cb003c7f0822b234e515c03081f30182036407383370a4a147c028800b2c72019401784ad01a203bc4718e1d1fb234147c5878d0dea1b9c6d08447053602b2077ce951d0e32e46ad8ea91d5e0a3c127829b05f50196007928b00c60194068c1c50386356a032c0d11c3a3f646d08d051fbe3a54223943701de12c483b806481a3003c4714063870e389c74e8ffb1f7e36a47fa8c771f2a00ac07781c109620f6412791e28017002ca6f800f05e213d408c84b70b92170458182c104fd0146007851f066e07cc07380d9234e515c030822b1fc20144005811910b220dc28f94de8017002c1014051801e147c29280e701b2515c8d3963929b201441fc82890d961b640318c570742088c0688249129e143456c424984920dba028c0511c3a06546824051801e53640288289ac1a0bd2028c28f0d961b640318c57044601441f383a105120f5c215851287f311041e0820287cf33dc6948d2f13ca1a5219bc00f066e1b141cfd1a728ae01847f082f486fb35a40e08e5a86eb1c8442c433786ea146419b963904b50dd60078fe103e6039c8d3945700c20df408c837486fb003c7f081f301ce469ca2b9223169a16b4115844286eb488c5a685ad02690cde00791a703e6039c7f0945724462d342d680610a32314411591ad14062ada17dc3d9088e144a17ac95d00fa2852158c29d02f626fa147c14b028638fa144cdbd1a8e36bc6c285651b89097e2db8c2a8457003c2824213a00207046d44135968e06545c540df80d60bea063c2cd014b031c12f81cf00fa029428f94d90a4e469c06f826f284e56cc1b3841d135a547409a40c784be01f405295b30d6a0ec2023d1c51d76011c7f540a580fa097c0e791a7014a037c13795b303e6057406386070bce17040a09133284e08aca2b8135042616b41cf40a584de01f4ad9825f039e037c0f9815d018e509c86d80a4818f0bcc17a8528814b01f406f95b304be08ac0e793b52976179c1b383f9141212ec85781f302ba469ca2b826f284e0024ad990ff0f8a12ec06f91cb026a152c24b82130b5a0e842fa9035014a0ac475d9059018e393212fc07d254656cc91b865b2395074e46f88d111ce16cc46d413594860df48e540a59b6637040e98d4b094227e203ec28f04de0294acf89fb0d9601f2052c13504de029432a833d066e0a3cacf89fb04be073c3658f2106f2002212fc13504be1f14137828f2b3e27ec5f68beb26ce498c36580091d322d747f4944b086a036462b84671fba36947f5844703821854487425f85120a3c137959f13f61b2c004813506ea097a144c28f04de567c4fd86cb026a029432a833d2c722d72052c135051e0a24137959f13f62fac9b383e709020c2c05285a50d9611fa240c28917da3a0c108848087cf09bcacf8bed17d64d9c14483e7014a0c2c0fe8e8309030df41d243e7a6ce09bcacf89fb0be90df6843806709d6536212fcd0b032a388a09ac25f249609bcacf828f04be27ec3658134851f09bcacf8beb26ce0f9c1ad80d30d0e1acc342828f06fa097c925437da2660df223fc00906ea3faa1bec37d0b4a0e7e1cf84438ee61c8c872439f8b4a00241ba84011fd50df68d3829382ba13a2147c0d317d60f9c3598b5d04be04d698383de81a72fac35c83e704de0fa45f68443067a0d6c06980fd20c204d2069cbeb0d7227ec1f3826f2b3e0fa41ad828926ce2fb46048443067a536489992ed051e149c3df91a728ae119c2d7839f24960df41e080d30bea066c684837519f1034e1018ae701a602ba147cbeb0d7227ec1f3826f2b3e0fa41448443067a0d6c899828f08fe07dc1e88427087a094c10b86f9052622ec5f9443d887a2e7a23fc6b907d22f92232cc3707a1027e6578b111a6e06ac04f444386660b321f3ca01246d01dead4807682474e3c2be40d7833a035c0bf812286d30da482643cb944210da1ddc4c11d190e1e01e8b8c86df0bbc1b14369893e38c2188cfd3073a0f9c294430f801a14ca06ac1d509e1033606a80cd1a4d) (ReplayFast.packedGroup 6 0xc7c168809701f60bac1838299057200dc5598bba806f1b1c8d6808b0e220fa4a2b94d9234e03a491794cf01ba2e8411e85ad006e2ecc018821505dd03ee07d8965166a0c7c08f8bbb0056050c60783db25aa015c2088751052e33d427e84e3006d03ee4db832113a5025e1fc809701f626da06ec2eb018a0c7c3df94bb01ba0c1a074c0c5107a241a062c08b05e200d4074814b0122031404585250a4e0fa4a7787bf0e2253648d3945702760f04925823d0996174c08c80b7139d052e01a80e90116052c91f929d005e03fc343858d067d052e0748329006a022c292852707d21b1417885610e2253648d3813b0782132c05b85d3164504ee388943d174d04661e084cb016e174c58e8a6b0af62432082c60f21d903a609d808b023204141f480e9033a38440a0d5af224103a607486c504a504ee08283e90f46022c07495be8233022c178913301160fa401a916523e102de05b8e931d2e12bc747410f984e0db4a99410581d20ca207ad5af22ca47742a485cf0a5601ec39140e981160fa486885c30b92458a06ec08b245e1b1c13a860f2a4a085410c87110c1e2dfc11d8bc281a706dc0dd8d5a81370bac2da408b8d661ad436383e90d8a034c06e80e9020a094c19983590762022c1d5809b07a24bfc94780f5168904161f4835b01a6037436286b50d66233c074c33506b60d6407440f582420e3a074c10f000e2e7c21e80f501d204142264007a242498c8b7800717c903d60c980f4821f4f942138be5020b07dc1e840f581ea0f440748be524c610f207ad30303ee066451340e985e6316a06ec0d306b60d641f480dd07a203a4a6f90d509e64724376826881d30d6c071c6a50d8a310a06ec0d30d660fa40fb86a681a71b1c1ac835b2212034c36280dd018e519c17a40dd87d213cc06993b106b60fa4362865b28ae492c000806906ea204c19e40d386b6515c92586b301220c643e240a9821610da04dc2eb1d060eac063807d18b60f42045c35906524ad4a4d8e8325c2034a02ec00f22c24eac2a1405b84ae2eaa02cc2350031014e007810d0a8e2532021c07b07bd00c64fe8a8114a61a4200bc05305d60054021863f07e200c40ac801700d64c1c0218b5c802f005c1c08bde80630bac00a80430c7e222c018404380860bac090809100a65094741833d00b2326461b87ad00b6130c0ef923280b30bac09080db2552326486840438086014e00a830e80870bac09082eb00634c1c182401580b2026c02e805905d6046402989f507de005407383b50b6a00c418140158232014c02c89f507de09e4137801500860bac0488b5d256a0e041338309043e56b434581c7054101de22b80dd089e0be202cc3a305d6121c00a923308fa152428d84830c5218d430e809101265364045839d0e8a434443f8b4280630984270401580b200543598076802b02a400a803502f20bac8f9804321a2014c20c82bd01221b0c467803106f20dac9788d76815300d402ec2eb00b901de03b809b81ea0f7a03bc2eb10ca017621a85b480b30bac04882a1092e450c166808b0c5213bc0a0404385d6024426f805905d603a419e804300ba0e34a65959f042e038c1ca92e080bb041402c856d05d603a419e90d1008603d42e0808d00ba1f1418180f7042e10c41b381d901520844976884309b5017698b832e80b3010c1758105058e016402e8303041a4f0c13395f280bb0414163805901ea0bac074833d008645bc04d90d106ce1f9c1758091045e21fc15f805d02424f0c03b405981d20e34175833d21a2010c07a87e706ce45bc153809b04be052c02c820c820b0bac074833d21a203d430e862f0a7a0414a8081d901521d12082c0e90c5218d430e82eb21a2010c22280a102962d0a074c2c70b92010c07a859501030034830405385d603a40908c988087010c040815702b6014a040c08104ea0bac13780430f8a0c0c0aa810481030bac19e816d2c560bac19e804300de03d43029501041a0164040813b029a043a09dc0810c0a0c140a8810f81360afc25584ca8137021427b84ca8103181488e95ef0a9218cc15f405985d60cf48688091055207f484d95ad0d12087c1cb8430808701a407a82eb0122187431a862f0c5202040ab81510612010c04d833d0a7a107c054950101720afc0fe909b00b249ba054d2ed22ba060204dc15100de09bc13c8275013608748ae87928087020417581570612054423c86290c3a03d483480a902de4e3c02140818c5218bc30e80f505d602443e28303029a043c040848302764a1402181ff0a7a060622a84ca808718a4317861d00de010c0f1959b043904ee314862f0c6a1874037807d09964b8c10e887f004a4574a3940f585d631340ac80a105d6056409d80f50a4227d41338bde81eb0bac28a833d0a4603d400a8c5b0a4227ba07ac0f52c560bac0a58159027603d4302827523e60afc919847d0a91052e12c8255060504ee090838a81eb03d4a824105820a2d7207ac2eb189a11f4291950103ee03d408c412184c6217a07ac27b066a52243ca80f503bd046617590e0820b03a49ab410382b60ca492593c305d6515c12c94f706ae4c8c15d40f1834604ea077c3a5079a09da060d4c1080613fc2ef937f239644442f184770876536403f810507360c5416c90dd04e64f92031c9030f8a094a030c3050f8a0e1408185d50a75)) (q (ReplayFast.packedGroup 6 0x184c256804d011e02bc061c5fd111a4842047c3d7177e002438a8b47180603340f0813f094210dc17f825106a501b6a5d81e90b6e44bc2de85bb02c6184c2c183e50b5a15d48918b4b111609842fe820712a605b40b7817102d607e412f81d314aa07244d940478042014430994c10922011cad9806d011e4b7432684cd099601cc28081d529764b8ca8b8b4b015f02a430985f506a502a621b828120a239342509020811f023c03680212982011cad98051095a1464a12852320e207e48218dc720aa3ad422381c110b9023e03680212982011cad9805109f6536418880730a460f2ca60805109f641c40368073008e148c273802103f2418427e800120e2023c34f88b715cd01cea6c907109224b7426594730a5101b601094c1008e56cc0288613092200dc1f485250a4e418483892dd0c9a132c97190892a2e283ca5d807100e6184c03680a9018602bc4f28a2d12ee4104207901a818750ec3658a53000102a621b828113ed01b60368437050202a40cb8e41093a38ba054cd2b093a346a036c4fd12ee2f0471d81971a49011e0108051298212b4023803707d2418483894d90b82023404394250a42310403680c3015213f458c846f01c22af2061c3e9006e030c3a0846f155e05b407a891481871254754903f1e7e38dca17899516ee1442036c04707d241c402894d9010e4184a608c410a420084a1284d5011a030c06e806d01c603a407a80ed11f103d65cf8365081a45840d58c0081db11bc24a903f285e1434101808f11b903a633890710c26059c007809100ea0a3493685a501d24d5455284a508de162482040e98c26169455089771875038e1f484fd15762a842378495285e4f840718a53001e23ea036c08d0b820fa401b816d00da03b427e80e881db03b430988ed11de1e4447986d90d9501b62f6806d01d30fa4070846f03f64be450f40e1892a4f8404e809301c231d45d440e3813e06345c240dd8186011c1f4907100a2536404385210042509483085c107ea530407180dd02da03a458a891d08de143481f82cf031a38e2074c16d09fa03a421c80ed973e0d945f240e9892a4f84049823281c741c45398a6d09fa11bc24a942f0466023c10140dd957213f41f483470cfa174487c87bb0e7e10fcae384948187011c1f4907100a253640438021284a53040618a9b02da24242ce9161285e1132061d4c100a2011c1f49071086e5364043906118820084a1284d50cc6030c53080dd02da009c475850d0c7245843c2858327c20d7401840dda982295a061d4c100a2011c1f49071086e198c2f694d9010e135404cc34706421a4a043c49125ba132ca3983d0808f0084a6083df284a011c0ea8c5b125501b61a383210705011e01083df09ca0144a60852f0a0213b4023942f0eda4f8403f809d08b22d4ca12825300d6184c25692b5010e2a9ca3b806d069e275c5a38c0308d2081437a802b007a09148a5858b13b61a3a043d23d043610a44dc8afe80db51dc1a785a4808f008415783de8043014430994c1092241b486a801f09f20fa40ea85bb0b821024010800d09ca139c620804701320c9c95281f70122023c344938d018601b404382690951030e1b2853104d2024c45b88f88133184c0618a4f06ca14c404e826900d6315c8df832d0131030e95281f701221a2413e4047892213e4a6090d50c2600840068c4109ca17042dd81d507d241b402881df285e011c036800f0122030c936827c80db22845c5817708d1011e0ef907f075d008624884f9081216ec30990d503aa0fa4280906d00a2530428c944125ba193426587a521b2283c038807301ba0cbc20b87a500e601c4197806d092213e42dd86130c9a4b742658a0f2a2e4adc2049441003e003c010801926362714102848d05cd00860398071065e0f2424892dd004203b411d85dd1a6a011c067904681bb51040ea83e91fc222840c18b8a80a3184ca60849101c6498c06e83e903aa031427c840901d248fc0a794411fc203fc4e280510122222c93691a70b590146071861301ba1404074814f00a103a6071861301ba0fa40629263064d038e07190d520c200bc04685bb2b22536409586132982124400783310d1252bc1e88c5b26020a342d2828b0ab5038e28083e903aa038c0b684ed005e075c0ec8081230e1b5445b8aac81c7007c095832b081200642dd93010c2607541f494c1001e0f3c1468689295e131c4d485a5001a0fcca208221138a098c10740dda98241c486a802f26061ffc8b740c5805e4c0c1ef409782360022045ca53001d00de36286a5021600dc55d405f863e0ddc6134037806a022c17880c50d8a1c8404583e922ca022c9178097006e031418f86c707d256bc06e805f05c203a42e780e305c2166408d8509128d03a63918bca80bf00dc06e808b07d25364177816f00be56bc91780c50d8e183c162810504625454295807b02c103761f4808b018a0c7c36380f4812f022c1f4814101160bc201bc08b006e00bc1784037806a022c17894bb07d2022c062831f0a4e1c4436286c70a4a0bc4a6c91a701d248bca6780dd0276515c5d0823d012e16b416883c128ce03ec01b89bf166a0c7c08f8bbb0056050c0cb8c0f07b6314c526914b093e1bac599403781160314293852507d21b1c1788711234e515c2d694d901d248bca67946701ba04ec5d083c1047a) (ReplayFast.packedGroup 6 0x122483085c10b9216eca6c9071092201cc27380a1004e004c32a857728e6134a019c00303aa004400194c121aa031462d80730a4650945f240278b82172400995f300aa2c82009c391172a097411c8655040d0046001851b0a42149c83894d9010e004400390d480230044a6080030a36435462d85210a4e41c4a6c808703b24c048ad401180061484293851b20e2536404390d503b2075c0949591092203f40dc80810b82172401b83e1001e134416080a10ea65452001d4c10922000c008803707d2418486a959105ca059c009802709ca139c2928c41284a003c19881070d1252bc019942f17c900ce2e081e506c20b5c5f885ab1905009e00880130d92000c1f490d52b220f4402381ef256e4ba42da8a148027000c00883e92b2200dc365800f14a600844bc401180060084008852f0a02004c34386ad175e2b6a009c0110a5e1404001801307460c0400980032696004429783d109ca14041d183e106c200cc16e897c8027004429785010006008456d816d0e1e1c8c2dd85c108123d4c77b8177001e23246998093260211c2008d1410006009c0e7934b26465304ad9816d002600440ce8021095a2b6c571805106020c6a028d0051ff236b468a80cf088e01e497240278026008424890d509f2014428c92c309960f9463684428027000c0f8934b004212440e584f901064c040138c1527860edc00740038026000c02383d12606145c86a4047805e288a001c01324c60084a608491018a13e42dd85c10812000c0a794411fc218f4013c7231825000e2488013018a13e4204895707a2130c8c180ef01fe000c19c8a148007124400980c509f210241e884c301de0ca48368021000602348d640138922004c01391cd20da41bc20183e923720d8c1b3842d05be05bc0b8861106760a1c24d816b056e081c02383d1097a155c336404780261244013906d20de0fa48dc8367067626d430883b3244e01b4a2b8726804f004c013806300da469c023406d804246b4008836306ce040c046401180221464acb40638042009c8d6801309220f44031806d0d0e56341d28329011b280c50b406d86c61c8c7a982cd284a282a031c4d500421dcc8d68677068200dc28b86cb20c20a4439185bb251a1a8c3dc8a030cbe4962013c01329821eb41b1836700c60f44001851720c243540139425085a091cb178be480071eb41b383d109ca139c16b836305be1f9ca60852f191a18f431f84210a024f842ea8003085a05c433685c5017249b4035872680c7004c3d6836306ce1f9c08191a728ae011c646812700a252ec030895c80a3435428c87a4808f124428f852529b22962009c047011e004c031890512420f74178963128ae52ec04882eb249649b40284063808e0084aa28063235a1dcc1a383210e463f02031c047002601b403190610b8216eca6c8491234e515c52c808d0a4a18f2046c04514b1018e2808519234e515c3d2924b2976018a036c08d0026023c010849120de226c19d806d069624ea046c013011e011c010849101b20274913906d20de100ca5d87bf0a3e01b4a2b90b100a20d1c8d683ed1181014647b89212c6208140bd4013811e011c01094c10922014404680d9013a489c836906f08060ecc23095b30a3e515c971834d068a2a3c52f8a6915162a1c00985ab0062161c1a9409d81b207e444c408d80a2023c0238021011a11041a6808f004212441a2834914be2a2c4e082f102e205943028275234e515c022915114b24b74610408d869a0232047c0372af902361a28a7111362a2a028c0472982014428f8519234e515cabe84cb256e1e9492592e3297601b40fc83bb0b6a201c41b89070a1a05a2036c021008e147c28c91a728ae124496e924b011a1e94a5d806c811b1dcc2d680f280db226c0d086030bb602b43934051808e1244830907121aa53642e485c103f252ecaa29457234e2964292804500a21a7c1608237056101462738000808f00841e884e7008e4c1c9e18267256a01b4046805120c241c464191b70e46069a046c021011a145c8308c832521023631f929080db0f44983826709ce4f0c18f802100da023428b957d0c7e22d449d408d84ce008483090d52b5e14bc2e48c8301be0d2c1ee406d87a21354010806d20c241c4ad7852f1906243c1ee8773123617e41c1406d87a2008428b863f0e464012023c3d12982011c28b806d011a3cb41bb8fc4811b0ef4abe88e905e2509456e406d87a2011c28b805100bb01746338f5280bb070c0d88e7680a3145c141404d9d1a3c540d58fc0808f56bc29783d1008e1b2ca60906121aa023427384e5284a013402e80511615017602e88e3094e296c16e939080bb2e7c1b2805d22b6070c6004051943a1c841a68a7a809b43541e8942520c20234a6c8392808f435401086c9235a1c8ca128a031fc6387c0c68f1c8043184c02385bb20c2013428c94c1004201b4047942500a1023e9f0807f013a178462b406d8042011c2dd804d284a418428c83e903aa5304036876d08d2062c5a3406d8042011c2dd804d284a418428c805187d21b7a026c0470b6e16ec83083e903aa14042de802100a2530424884ad25ba193426684cb256e003497195b3297601b402680a9180600f404740a98f7e0734a5d95b325c6184c4da82ab0186028c0bd80a900622ecc1a9404da97656cc26592e30c9a))) (q (q (ReplayFast.packedGroup 6 0x1ab205ec2131d39017602e82828157046405540b98006047a05bc01f214902ae1e883df002a009a053c037296601ec29440a5981a034c1be409d803e009c852409387d2116200cc0d7000e0062022c35f0089024616480f2811b0244055408b806e0f5203cc0270d7d01ae01b91d1008b00dcabe808b054a01e4076806b006e55f40a480450a3202743574079806e55f403c808b8d7a029c0864079811601e48848092811700dcabe804280f300dcabe807b008a01ae01b8c4e808b00dc0a4819d008a1aecabe81d5001a1af404580a725d60f1c884857d116e08fc14e89c2808b023494d800c806747ecb1b91f8803f00cc05386b7008a120c2448485006e007c1ef851517ca05641ff8017022100ce01b80a7003e0f7c022851506b61a1c03d835900661a14329906f01710116053835b0d0e00dc00f83df24a601ec0198045235a03b408e81eb0e4639ca022c685006e029c1ac835b0d0e007c35b804500f210141ef8017065204ac9528894808b029c1ad80370d0e007c1ef925306b21a145ed804500d60ca40958e110ba6041a035c037003e005a022cb6f017a01ac159401f814e0d6c1ac86b7006e00cc34286870caa4a7400f9457234e029492580450f7e0374393824b01ca0f14a2588b7016e16d441b40dd814e029401b801f06b6120c28e843518b61c5a052c01f014e0d6c1ac86b7006e1a1432a80a50a3a096a052d457234e1c9c235826f0679011629180450e4d007e0538359003e0d6c01b9109014a03da00fc0a706b61a1c94e8359006e00cc34286530c92472c27c801f04b6515c8d39109002216eca858519249600248e28401088502e68d680ed01c2038c09280dc814f00dc927408b81e24a7441c4089a8ce1c5a019c03722921a1c0858687006e00cc1ad812d0d6e1a1405c808b0bb602240f1905b014e00dc34286870206044c11480ea820736347bf8f8108920422053d5b7213257ca045c12d0d0e1a1401b803306b6051c08181130642052c4928b1f16c6029c114808a82971a0407541478d0e042a096c68702161a1c08186870d0a00dc01986b706b602e403c811301d61a0407440798bb6171c1658078811704b47b980bb1b4900ce01b86870caa052404581470066052c4a588c7243626320a5c0370d0e48bc19488a71f89022e01b86870eee45340454149806e50a20a3c14706920d144dd414791aa0d0c4784033806647c419f408b804e022a092c2290bee04920a1c0370d7104e609c8eaf0b623aca09cc139209212d481341398b62492208cc54f245d045673081c11add03de08c813880ff070408a403384ea48c200cc0d729b210f4226807f01ee00cc00c84f10b7617041fe85312c062842018c031236505060188146827700c450a412b80621c82094c0311205049e018895c823f00c4228411b80623e1208cc0312381009e0188026822700c453e410f806224a2085c03113b904260188b22820f00c44894105806223d2081c03116d503ee0188b5a81f300c448f40f5806224ca079c03113e103b6018893881d700c45b240e980622da2071c0311659038601889ec81bf00c458740dd80622e02066c03111c9030e018890a817300c44cd40af8062233a056c0310bd102a6018892e814300c4336409d8f0e47c40da4099806e44240094097806e488a049c031006e00240498f852292240a049c031120600c401b860105fa1eb449e891f1252242c47a809312260c8401884d70cc623d43009223229224cc46b87710a6e118c4974093806200dc47a860105fa242c8c692230baa45248c2408f9dee0fa4778408da3924a6c299408b85c2025a02fc05f021d021e3e8817d11d1012e048922f00963a0a041c4910371018e1948437120e018a03cc47d231252848c9407386d24134251901680db14bc2948c1518da057407c40639a163f9c2098fce808f245c1008fca80634504018810b006e011c5298992808f00dc018810b146100c6023803107d2015401081eb000625ac4bd899920c6058c940405587d2000c1cc810c808f00c41f492fb046500c636483e9008e4bec018808b145623844ff83fb000628d2023c0310d920fa401b8979008e2564a36839906cd011e4ac897912d20d1c36c869106424ac44d0860b052a19843fb867125f241e4175950100c617340b188cb132e1c8c02a811d25024dec3dc87a7029207b426c87130b2e08b2018c3e90db201b497d85e5008e4bec19487a10cbe193c2f285ed0db21df4137923706824a1c018809909aa0c8497d93ab0bca1b64205953118ba38645144047801e2834a76845d04d6011c943406d87d21b64348843300da01cc040807912c1020619083470e5d01e62c894ed0ce20824a8087b926922502039c00f00db0fa436c869100f201b4039407987d21b643488591086619c4048936300da109499a87bb0f7209c43ba8209273e25ca039c9510e5d01b61a6847a80c71a24084874480ab1c8c3c14051891641ba023c34d11b900ce07b807f0ca642a42c0806901d640e2013c0370d95008649e88cd14a608ca009c021008500468d394570b59000ea608003002200cc0ea907121aa316c0b380132c32009c03981130a4624aa013c03300060754ac8801121aa418424880268027000c01981d520c20b94ac8801121aa12440098027839609040ec83df15ea0cc40074013890e) (ReplayFast.packedGroup 6 0xfa47f44019802e0ca4095800f00423c7400c81ad0352368c74b83650f122a4a00cc01702560ca40248f1d001e00841378fc1003633b4066801880933c740078021033e3b7c3c481751c3d00fe0cc8b9e805b00841ef8415007d006e1b2801a802f09bc74190d1002e009c056801500f603ec074922900962c041b28099021e039c024807d063a15cc016409984de03cc868407b802e009c741807b013201f40559307284a1f1203ec26f21a2044c1b34017802e046403e80a31fc205543e2407d818e005e00b810504de434474180fd06ae01f4010836508b2030c081410585d609bc8688e83024226d40b681038042116495f8ad70f8903f600983a306cd00fe61b803e81c702b408d80770211036e013812b085d03462fd8c2480bf03440ad805f0b29034606881d50a5a057c83895ea81a3009c0444059a1660ee402c401f803e004c07140cb82060e2430480da816f01ac01080b710aa089c06540bd817a03446e181bf1d65020e05980fd010503361f480c4818701bc8b740afab76115c05b40a980fe06c40e28d4e8103053c00040798066037a02fc00300bd008606180af0152041403c8081004102be06680ae818700840618128819b04a42b680cc805b57e401640138c26004a061c0c30059035e06b802c823f04bc016411d8c264422008c613002101b6036802c80a7014c0164015802a00b2030c0610059005e00b802c80ef01dc016411b85f200b208bd5690059044e1f1802c822311d4016410f83c600b2085c1a100590426646802c820f2d3401641038b5200b207dd59f005903e62a2802c81ef1d6c01640f5875a00b2079c7e7005903c63d6802c81db57ec01640eb8f3200b2074d4cb0059039ea4b802c81c7450c01640db8c2616b206ac59f0059009e30980268183188c01640bf8c0600b205dc601005902b62ed802c814f1764016409d8baa00b204cc2d500590246241802c811311f4016407b85b600b2020c613015900d631f802c803b007c3568013a266004c01a80990059004e044801d0176007c016803710ca44cc0209595002601ec911929b097e09b400880bf116e078404889cf09ae2732044c01d005a01ac1ad809d006e05bc0099223018e4c6c94f84bf002204d200ed133011202ec00f802d006e01ac00180a726fe13fc574807b0216007409c4089804e452401684fb006a029c0098099018e10d404440bb804e00b414a80bb05c502fe00480bb805a219404c40b78932035205ac037131d01fe0e1807e814f13fc0534045816e0112009c0370025025641a811e80bf025408f405b806e096a020c037214900fe0ce82ec806713fc0608316805b000c8d6882f005a03b4019803510c500ce352802d017203b2016c19d0066218c01b802c80671dcc074850b023a06740138130805b00b405b882e805b03b48d680e9023a038c28481310ee5006e4da807c800b00cc05a8005022e006c05a80330ace006c05a8033005a001415b80e70b9d00ce00d8033055600140ee81d11582173a019c0b5000a07740e881d7003602ec388803301d619a43cb80f4806700cc05a93bf000a07740eb8ee502ee3442019c00503a2010479c80b5277e077400d805f27ee036c0fa805b0bb6093200dc0b5000a00cc00d81d12535006e01f80051dfa006c0ee836d1ef1006e01f8efd016a00cc88980bf1ec6006c01f800523f203ca019c03f000a00cc0ee8f7903a23bf41b883731ede0c947b14033816a00140738033007e3bf405a92d919d603c40bb8ece806700fc77e8275007e03dc7bc800506e200cc7b740f7807e02d400282ad1ec603dc77e837b022e3dba07bc0b5000a039e073959c81eb29fc2e740f386f63dba073c01b247d02de01b80b6816b100c05a906103aa001405a906903ae0d9420193010082039c71984611a3e03640c48f3881cf001405a9069010a03f422f816b264a039c0798005016a41a40eb80f50992173a07ac0e7016a41a4042800501fa075c01f80411efa117c22d812302d503ce05a90690a060012078c241000902d60738005272a03940eb81d1016a079c40e80eb1c523b940ba8f2881d7208c4048351109d039e00281dd01ca001401f9069136a0d542bc802f056e3bf47b7837b1ec5039689086ed20d903868028dcb037e3ae206fc0df09fa03ea044c089030d032e26e80ca81bb070c52040d781ce035a03cc0790ac5017e06e805f06d618c49e9896681bb03740c7837919dd037666a805f112e060c9e98ec081af039406c85a88187030c01b83dd01ae000c018810f01f2328408240d787d602ba061c0c30042037400180d681bb06842ed80ae81af043c03c8563020e00c488087b90f6e1d643b480d70baa02a429a8661020a03e4338869901c1035e06b810f00f2158c08391010f761d241fb803101ba02a403c85630d3214d488087b70cc21ee43b487590ce2041407c80e1891e12e483d830d0c8d03762ff80790ac617e49a695ad0b3e11b422583a728c615fc32482a30aba08bc15340d7821e01e42b1810722021ee43ac803101b9030e01080790ac6030c2ec848307fa530497a81a1021e041c01891010f721d6406b80a9269a037607c82e901e9035e03c856322021eec3bf86ab01ea17fcb11853f015d034e001803080f300dc03c80d301da046c04c800880f3034c307812906b201e2069c129003e)) (q (ReplayFast.packedGroup 6 0x4c6d640118012001c001810d000a07e494e8021004e004403580870bdd004e0e08ea08023001c001810d004e001409d836321721954005d4bb0b69001e00180070022003a003c0b9000a0024003854907a230dc8ed40078016004405c80070041004601b8042800f00440498013002209a4a128011000d004e005802707bd002e008800f01720084005801104d2004c0ea809118b610f2009c01104d206741e8801307d210f4007836300023112009c4590023004400983d1002e0fa45e28094802f004c1e8815300720042009c01103aa0b945c3801100aa14b2008d121000900260128013002e009c008802506ce005c0088025000600b408e8009004602cca5d87bf006600842019457234e00a40ea852329b20c4403980bd0266000405b4029819600a2008c003004a00cc01080230806039401580110676423c22c81d518b64b8ca5d802f017a01e4010834d0c8500bea5d852303aa01cc62d805f06c61f14031401180060094019801700460214058802f0022101c20183630002049c0208745042a15640e380670d9e03ba017c0b1004a0d9401180850056000c07280330042005c201805d29764c8c858815d005e0a1c0ea80af29b20c44039800109360b4c033806315f60102017d4570162469c042802f000205bc13a897f00b25482017c08502764bac03a85b48057009c00b4029980603745aa4025802e050405c4017801e02e4001801701d6008c014806923fe00ac2a080c100e2009407a83c3046a506432983e920dd00ae00b802301d602141f494d900a100a600b80eb01ea022401183e9264641c4262852a802f022400780b900520f4406b81f3001e02e400b81270046003c05c8017011200a41e894bb02b602fc03780608053003c05c800301ea022401484c502ba14ba014c0eb0046000c61b91ff011203d404284eb0216027461980a100520ab428c802102020172014c03501ee15c41dc82d30541008ea6f83e9000a1a5c05c401f81be04e405a4017815a042a009c00f002600dc04b8017011646e400291a725d60f0c62a81d5050d006670c8047086d003e05d8037028603c400e8655001e0f7c619930700320014a12801e803303c4029400f81e2014c00e8005297602ec0a186550031002e007800a803f0c1409d40198b6a04ea008c2b5281d003674f8ff71fde3fcc09f837f096651f2002c005004200440db800d0032007c1b28507126a03640f98ad10045007e00c8021000a00440db81bb007a358200cc027002200a400f8029003600340108005002206dc0dd801900561654294808d1ac100660148021000a00440db81bb001a00647f0802b829e358200cc029000a008400881bd037636b400691a728ae075401580290042001400881b703760d8c00c8d608057488c0834029801a0d9400280d903e6008c49a8507004200440db802f0a3e2b4200dc01b0275006691f836701fe09d419e4011801a0064002800d00220d9406c81f30306008a008c005001a00840bf818307a6090c6a481b31bbd00160068011000a3bb42928ef6800b0044006803b000a00ac77480c9019e35ac1b28cca800b00fc0068011005200140228155048610d40248ccb1dd2015c39b8ef7004e11cc047404980220034a2b8fe11dae093c1978ede808b00446f88199011d00fe0088145027e37c49318e5c8077004400683d91dd200ae2938ef6805300ac0148df10486332a002c03b000a35aa008c011007e008408a803d801a0066001929c802300fc006945706ca03642838935041607cc09b815d005e0754008802100320114032803c808b008473080191dc20c4c1b382b71da10046006893506ca515c8d3806b244601940838011138900fe00683e90a1e007a017c50f0019007e010802f07d202941f4937f003d00be1f4802e807b3bbc0048e61199e3b847758df5096200f4459824f009d007e02d94df01a6037a00cc89f1dcd003600f801900420034134802f89e64354376401f80320084134800324a5006e00081268033000c00c801b09ea299c22b846480370fa40108423011a003200cc2cd0275005e0ed8044801f02a403f8d55035e399a005c0d1034d001e01f809e8003003c0038017065204ac000826f0042002c00d8365003e006406c802f1c2e036c67e80e307d2065c7df402f82560ca4010801906ca06f40e18e530f7e07e420d8e99004e149c08880ed01f2047c06a830a803f09bc000801702560ca4003801b0042141c00f81bd03623afc0019120803f09bc000801702560ca4003801b0a0e008478a80db034a02b476d807726060f4200dc0210036007c0178f931b3500be0e281b11ae9007e0179637247d006e1dd81c50386354a005c0210f120064b1c89350015006602681b10449001e00b83290256001c3c483a30042006449a801b033d00661d18021002e001c3c4832902564ec4708400f802e003a003c017001e0084194812b000e0fa400c8185105202041b28b668033008400b83290256000400d80c51b4a070474c4007802e003c010832902560004024801f0382006404080070f45012600b800f065204ac1b2801b10b1007e6d081991a7d006674a81991ba900060258017001e00840958329003200040aa814f1c3e3a5c0248da3037e3f040cc81951fc6341c1f484cf050a007c09e404b818e0062024c3650322) (q (ReplayFast.packedGroup 3 0xfa400180b300260c7432a85b4800b002c00780b900090006005800f0172002c0038009000a515c8d381f9001a149c4128021001e004c1b18001002a049a006c0050016001c00680a72396045ca8f849928ce00040b9400d8012001c00291a729b2002c007839d002215f40018083077e005c00281f90a4a007c1b1800c8023001c00294bb2b66469ca6c839d002200742928f070256006200ec007234e002c036852920c20a4a00bc2930a51004600280072976026a006c021017a00c41a6800d1ff9002e008801d0172000c00380090042001494e81f90016009c009400b8022001419980070016006a009c0e1113a) (ReplayFast.packedGroup 0 0x6c003800b001e001405c8021000213aca5d800903f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29283 : (runProg 6 (evenMask 217) (s29283,get4 s29283 0) p29283).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2603 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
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
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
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
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h30 h32 h64 h78 h91 h96 h106 h109 h111 h112 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u94 := (R u30 Z1500 30)
  have u29 := (R u32 (R u30 (R u14 Z1503 14) 30) 32)
  have u26 := (R u32 (R u30 (R u14 Z1512 14) 30) 32)
  have u22 := (R u32 (R u30 (R u14 Z1514 14) 30) 32)
  have u62 := (R u32 (R u30 (R u14 Z1516 14) 30) 32)
  have u45 := (R u109 Z2295 109)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s29283 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4178 u22 22) u124 124),(R Z7791 u111 111),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5324 u26 26) u91 91) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1909 117),Z6294,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2834 117),Z7078,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4588 u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1114,(R (R Z5497 u62 62) u91 91),Z1114,Z1114⟩,⟨Z2068,Z6716,Z2068,Z2068⟩,⟨(R u57 Z3014 57),(R Z7226 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4975 u29 29),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1335 u94 94),(R Z5696 u62 62),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u112 (R u109 Z2377 109) 112),Z6833,(R u112 (R u109 Z2377 109) 112),(R u112 (R u109 Z2377 109) 112)⟩,⟨Z3493,(R Z7422 u64 64),Z3493,Z3493⟩⟩,⟨⟨(R u14 Z659 14),(R Z5127 u22 22),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R u65 Z1689 65),(R Z5864 u62 62),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2665,Z6944,Z2665,Z2665⟩,⟨Z3792,(R (R Z7631 u64 64) u111 111),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4314 u29 29) u91 91),(R Z7817 u64 64),(R u65 Z31 65)⟩,⟨Z914,(R Z5369 u26 26),Z914,Z914⟩,⟨Z1957,Z6402,Z1957,Z1957⟩,⟨Z2895,Z7126,Z2895,Z2895⟩⟩,⟨⟨(R Z280 u78 78),(R Z4704 u62 62),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1155,(R (R Z5532 u29 29) u106 106),Z1155,Z1155⟩,⟨Z2151,Z6740,Z2151,Z2151⟩,⟨(R (R Z3208 u94 94) u125 125),(R Z7264 u64 64),(R (R Z3208 u94 94) u125 125),(R (R Z3208 u94 94) u125 125)⟩⟩,⟨⟨Z515,(R Z5020 u106 106),Z515,Z515⟩,⟨(R u32 Z1401 32),(R Z5722 u124 124),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u112 Z2497 112),(R Z6868 u64 64),(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3616,(R Z7443 u64 64),Z3616,Z3616⟩⟩,⟨⟨Z707,(R Z5183 u22 22),Z707,Z707⟩,⟨(R Z1762 u106 106),Z5982,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2699,Z6988,Z2699,Z2699⟩,⟨Z3858,Z7665,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4407 u29 29),Z7838,(R u4 (R u1 Z92 1) 4)⟩,⟨Z970,(R (R Z5405 u26 26) u124 124),Z970,Z970⟩,⟨Z1977,Z6498,Z1977,Z1977⟩,⟨Z2911,Z7165,Z2911,Z2911⟩⟩,⟨⟨Z334,(R (R Z4906 u22 22) u91 91),Z334,Z334⟩,⟨Z1179,(R Z5554 u29 29),Z1179,Z1179⟩,⟨Z2224,Z6764,Z2224,Z2224⟩,⟨(R (R Z3263 u111 111) u125 125),Z7298,(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z5058 u22 22) u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1553,(R Z5775 u106 106),Z1553,Z1553⟩,⟨Z2560,Z6892,Z2560,Z2560⟩,⟨Z3677,(R Z7476 u111 111),Z3677,Z3677⟩⟩,⟨⟨Z723,(R Z5221 u91 91),Z723,Z723⟩,⟨Z1814,Z6054,Z1814,Z1814⟩,⟨(R u117 Z2744 117),(R Z7030 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3959,(R Z7702 u111 111),Z3959,Z3959⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4520,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z1012 68),(R Z5443 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2024 u111 111),Z6646,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2948 57),(R Z7187 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4948 u26 26),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1230 u96 96),(R (R Z5585 u29 29) u124 124),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2267 u48 48),Z6791,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3375,(R Z7352 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z595,(R (R (R Z5088 u22 22) u29 29) u91 91),Z595,Z595⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5805 u62 62),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2609,(R Z6916 u64 64),Z2609,Z2609⟩,⟨Z3729,Z7574,Z3729,Z3729⟩⟩,⟨⟨(R Z754 u111 111),Z5299,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u68 Z1851 68),Z6150,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2786 117),Z7051,(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z4118,(R Z7724 u111 111),Z4118,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4199 u29 29),(R Z7802 u64 64),(R u1 Z14 1)⟩,⟨Z864,(R (R Z5329 u26 26) u29 29),Z864,Z864⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6314,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2844 117),Z7096,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4606,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1123 u94 94),(R (R Z5504 u62 62) u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u112 Z2076 112),Z6723,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z3039 121),(R Z7235 u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z440,(R Z4999 u124 124),Z440,Z440⟩,⟨(R Z1339 u94 94),(R Z5702 u124 124),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2419,Z6837,Z2419,Z2419⟩,⟨Z3505,Z7428,Z3505,Z3505⟩⟩,⟨⟨(R u14 Z663 14),(R (R Z5136 u22 22) u62 62),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u65 Z1700 65),(R Z5868 u62 62),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2671,Z6962,Z2671,Z2671⟩,⟨Z3808,Z7638,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4355 u91 91),(R Z7824 u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨Z935,(R (R Z5376 u26 26) u106 106),Z935,Z935⟩,⟨Z1963,Z6426,Z1963,Z1963⟩,⟨Z2899,(R Z7142 u111 111),Z2899,Z2899⟩⟩,⟨⟨Z302,(R Z4716 u62 62),Z302,Z302⟩,⟨Z1160,(R Z5538 u29 29),Z1160,Z1160⟩,⟨Z2161,(R Z6745 u111 111),Z2161,Z2161⟩,⟨(R Z3233 u64 64),Z7279,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z526,(R Z5027 u62 62),Z526,Z526⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5745 u62 62),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u112 (R Z2501 u111 111) 112),Z6874,(R u112 (R Z2501 u111 111) 112),(R u112 (R Z2501 u111 111) 112)⟩,⟨Z3635,(R Z7458 u111 111),Z3635,Z3635⟩⟩,⟨⟨Z711,(R Z5189 u22 22),Z711,Z711⟩,⟨Z1782,Z6002,Z1782,Z1782⟩,⟨Z2715,Z7005,Z2715,Z2715⟩,⟨Z3862,Z7674,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4415 u29 29) u62 62),(R Z7843 u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z980 4),(R (R Z5410 u26 26) u62 62),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1995,Z6570,Z1995,Z1995⟩,⟨(R u121 Z2930 121),(R Z7169 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4915 u22 22),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1191 32),(R Z5572 u29 29),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2236 u111 111),Z6775,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u112 Z3304 112),(R Z7304 u111 111),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z5063 u22 22) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1561 32),(R Z5779 u106 106),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2585,(R Z6898 u111 111),Z2585,Z2585⟩,⟨Z3684,(R Z7482 u64 64),Z3684,Z3684⟩⟩,⟨⟨Z729,(R Z5234 u29 29),Z729,Z729⟩,⟨Z1818,Z6074,Z1818,Z1818⟩,⟨(R u117 Z2751 117),(R Z7034 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨(R Z4060 u26 26),Z7707,(R Z4060 u26 26),(R Z4060 u26 26)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4541 u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1023,(R Z5453 u91 91),Z1023,Z1023⟩,⟨(R Z2028 u111 111),Z6666,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2979 121),Z7194,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4952 u29 29) u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1250 57),(R Z5663 u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6813,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3413,(R Z7385 u111 111),Z3413,Z3413⟩⟩,⟨⟨Z639,(R (R Z5098 u22 22) u91 91),Z639,Z639⟩,⟨(R u32 (R u30 Z1607 30) 32),(R Z5812 u62 62),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2623,Z6928,Z2623,Z2623⟩,⟨Z3756,Z7579,Z3756,Z3756⟩⟩,⟨⟨Z758,(R Z5304 u124 124),Z758,Z758⟩,⟨(R u68 Z1859 68),Z6182,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2805,Z7057,Z2805,Z2805⟩,⟨(R Z4142 u22 22),(R (R Z7731 u64 64) u111 111),(R Z4142 u22 22),(R Z4142 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4252,(R Z7807 u64 64),(R u65 Z21 65)⟩,⟨Z895,(R (R Z5336 u26 26) u29 29),Z895,Z895⟩,⟨Z1939,Z6330,Z1939,Z1939⟩,⟨(R u117 Z2848 117),Z7114,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z228,(R Z4616 u62 62),Z228,Z228⟩,⟨(R Z1127 u94 94),(R (R Z5508 u62 62) u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6727,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R Z3074 u64 64),Z7242,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z487 u78 78),(R Z5009 u124 124),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1347,(R Z5708 u106 106),Z1347,Z1347⟩,⟨(R (R Z2424 u45 45) u48 48),(R Z6853 u111 111),(R (R Z2424 u45 45) u48 48),(R (R Z2424 u45 45) u48 48)⟩,⟨Z3550,Z7432,Z3550,Z3550⟩⟩,⟨⟨(R u14 Z667 14),(R (R (R Z5155 u22 22) u62 62) u106 106),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1729,(R (R Z5872 u62 62) u124 124),Z1729,Z1729⟩,⟨Z2677,Z6976,Z2677,Z2677⟩,⟨Z3827,(R Z7642 u64 64),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4368 u91 91),(R Z7829 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z944,(R (R Z5381 u26 26) u106 106),Z944,Z944⟩,⟨Z1969,Z6450,Z1969,Z1969⟩,⟨Z2903,(R Z7151 u64 64),Z2903,Z2903⟩⟩,⟨⟨Z317,(R (R Z4721 u62 62) u124 124),Z317,Z317⟩,⟨Z1165,(R (R Z5542 u29 29) u106 106),Z1165,Z1165⟩,⟨Z2196,Z6755,Z2196,Z2196⟩,⟨Z3242,(R Z7284 u111 111),Z3242,Z3242⟩⟩,⟨⟨(R Z543 u91 91),(R Z5048 u124 124),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5752 u62 62),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u112 (R Z2505 u111 111) 112),(R Z6880 u64 64),(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,⟨Z3644,Z7464,Z3644,Z3644⟩⟩,⟨⟨Z715,(R (R Z5194 u26 26) u29 29),Z715,Z715⟩,⟨Z1793,(R Z6018 u111 111),Z1793,Z1793⟩,⟨(R u53 Z2721 53),(R Z7013 u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3875,Z7678,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4480,(R Z7848 u64 64),(R u4 Z153 4)⟩,⟨(R u4 Z989 4),(R (R (R Z5415 u26 26) u62 62) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2001,Z6610,Z2001,Z2001⟩,⟨(R u121 Z2936 121),Z7176,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4921 u26 26),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1209,(R Z5577 u29 29),Z1209,Z1209⟩,⟨(R Z2240 u111 111),Z6781,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3341,(R Z7331 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z5073 u22 22) u26 26) u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1571,(R (R Z5783 u106 106) u124 124),Z1571,Z1571⟩,⟨Z2601,Z6905,Z2601,Z2601⟩,⟨Z3696,(R Z7486 u111 111),Z3696,Z3696⟩⟩,⟨⟨Z736,Z5264,Z736,Z736⟩,⟨(R u4 Z1828 4),Z6094,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2756 53),Z7038,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨(R Z4082 u106 106),Z7712,(R Z4082 u106 106),(R Z4082 u106 106)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4554 u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1059 117),(R Z5463 u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2052 u48 48),Z6682,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z3000 57),Z7198,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4957 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),(R (R Z5670 u62 62) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),Z6821,(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨Z3424,(R Z7392 u111 111),Z3424,Z3424⟩⟩,⟨⟨(R u109 Z645 109),(R (R Z5103 u22 22) u29 29),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u32 Z1612 32),(R Z5855 u62 62),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2647,Z6933,Z2647,Z2647⟩,⟨Z3776,Z7586,Z3776,Z3776⟩⟩,⟨⟨(R u112 Z793 112),(R (R Z5310 u62 62) u124 124),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R u68 Z1864 68),Z6210,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2810 53),(R Z7065 u111 111),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨(R Z4156 u22 22),(R Z7775 u64 64),(R Z4156 u22 22),(R Z4156 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4302 u26 26) u124 124),(R Z7812 u111 111),(R u65 Z27 65)⟩,⟨Z905,(R (R Z5353 u26 26) u106 106),Z905,Z905⟩,⟨Z1948,(R Z6346 u64 64),Z1948,Z1948⟩,⟨(R Z2881 u64 64),Z7120,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z270,Z4679,Z270,Z270⟩,⟨Z1135,(R Z5527 u29 29),Z1135,Z1135⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6733,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7247 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z5016 u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1364,(R Z5716 u106 106),Z1364,Z1364⟩,⟨(R u112 Z2493 112),(R Z6860 u111 111),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3581,Z7439,Z3581,Z3581⟩⟩,⟨⟨(R u30 (R u14 Z671 14) 30),(R (R Z5162 u22 22) u124 124),(R u30 (R u14 Z671 14) 30),(R u30 (R u14 Z671 14) 30)⟩,⟨Z1744,Z5966,Z1744,Z1744⟩,⟨Z2683,(R Z6981 u64 64),Z2683,Z2683⟩,⟨Z3831,Z7658,Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z88,(R Z4386 u29 29),(R Z7834 u111 111),Z88⟩,⟨Z966,(R (R Z5388 u26 26) u62 62),Z966,Z966⟩,⟨Z1973,Z6474,Z1973,Z1973⟩,⟨Z2907,(R Z7160 u111 111),Z2907,Z2907⟩⟩,⟨⟨Z329,(R Z4730 u62 62),Z329,Z329⟩,⟨Z1174,(R (R (R Z5548 u29 29) u106 106) u124 124),Z1174,Z1174⟩,⟨Z2212,Z6760,Z2212,Z2212⟩,⟨(R (R Z3258 u111 111) u125 125),(R (R Z7291 u64 64) u111 111),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨(R u4 Z548 4),(R Z5052 u62 62),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5758 u106 106) u124 124),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6885,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3671,(R Z7471 u111 111),Z3671,Z3671⟩⟩,⟨⟨Z719,(R (R Z5212 u91 91) u106 106),Z719,Z719⟩,⟨Z1803,Z6034,Z1803,Z1803⟩,⟨(R u117 Z2738 117),Z7023,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3883,(R (R Z7686 u64 64) u111 111),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4508 u62 62),(R (R Z7852 u64 64) u111 111),(R u68 Z160 68)⟩,⟨(R u68 Z1004 68),(R (R Z5422 u29 29) u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2009,(R Z6626 u64 64),Z2009,Z2009⟩,⟨(R u121 Z2943 121),Z7183,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4936,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1218,(R (R Z5581 u29 29) u124 124),Z1218,Z1218⟩,⟨Z2250,Z6787,Z2250,Z2250⟩,⟨Z3355,(R Z7342 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z5084 u22 22) u26 26),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1594,(R (R Z5787 u106 106) u124 124),Z1594,Z1594⟩,⟨Z2605,Z6912,Z2605,Z2605⟩,⟨Z3719,Z7510,Z3719,Z3719⟩⟩,⟨⟨Z743,(R (R Z5275 u62 62) u106 106),Z743,Z743⟩,⟨(R u4 Z1836 4),Z6122,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2782 117),Z7047,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z4107,Z7719,Z4107,Z4107⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4578 u106 106) u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1067 117),(R Z5476 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2059,(R Z6702 u111 111),Z2059,Z2059⟩,⟨(R u57 Z3010 57),(R Z7212 u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4968 u29 29),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1328,(R Z5678 u62 62),Z1328,Z1328⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),Z6827,(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,⟨Z3430,(R Z7397 u64 64),Z3430,Z3430⟩⟩,⟨⟨(R u30 (R u14 Z655 14) 30),(R (R Z5111 u22 22) u29 29),(R u30 (R u14 Z655 14) 30),(R u30 (R u14 Z655 14) 30)⟩,⟨(R u32 (R u30 Z1620 30) 32),Z5859,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2659,Z6940,Z2659,Z2659⟩,⟨Z3784,(R Z7602 u111 111),Z3784,Z3784⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5317 u26 26) u91 91) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u117 Z1900 117),Z6234,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2820 53),Z7071,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨(R Z4174 u22 22),(R Z7786 u64 64),(R Z4174 u22 22),(R Z4174 u22 22)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4182 u22 22) u62 62),(R Z7793 u64 64),(R u1 Z9 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5325 u26 26) u62 62) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 (R u109 Z1911 109) 117),Z6298,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2835 117),(R Z7079 u111 111),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4599,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1115,(R (R Z5500 u91 91) u124 124),Z1115,Z1115⟩,⟨(R u112 Z2070 112),Z6718,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z3015 57),Z7227,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4977 u29 29) u62 62),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1336 u94 94),Z5698,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u109 Z2382 109),Z6834,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3495,Z7423,Z3495,Z3495⟩⟩,⟨⟨(R u30 (R u14 Z660 14) 30),(R Z5129 u22 22),(R u30 (R u14 Z660 14) 30),(R u30 (R u14 Z660 14) 30)⟩,⟨(R u65 Z1692 65),Z5865,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2666,(R Z6945 u64 64),Z2666,Z2666⟩,⟨Z3797,(R Z7632 u64 64),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4315 u29 29) u91 91),Z7819,(R u65 Z32 65)⟩,⟨Z916,(R (R Z5370 u26 26) u124 124),Z916,Z916⟩,⟨Z1959,Z6406,Z1959,Z1959⟩,⟨Z2896,(R Z7127 u64 64),Z2896,Z2896⟩⟩,⟨⟨Z289,Z4706,Z289,Z289⟩,⟨Z1156,(R Z5533 u29 29),Z1156,Z1156⟩,⟨Z2154,Z6742,Z2154,Z2154⟩,⟨(R (R Z3209 u94 94) u125 125),(R Z7269 u111 111),(R (R Z3209 u94 94) u125 125),(R (R Z3209 u94 94) u125 125)⟩⟩,⟨⟨Z517,Z5023,Z517,Z517⟩,⟨Z1403,(R Z5723 u62 62),Z1403,Z1403⟩,⟨(R u112 Z2498 112),Z6870,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3619,Z7453,Z3619,Z3619⟩⟩,⟨⟨Z708,(R (R Z5185 u22 22) u62 62),Z708,Z708⟩,⟨(R Z1763 u106 106),Z5986,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2705,(R Z6989 u111 111),Z2705,Z2705⟩,⟨Z3859,(R Z7666 u64 64),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4410 u29 29) u124 124),(R Z7839 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z973 4),(R Z5407 u26 26),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1982,Z6502,Z1982,Z1982⟩,⟨(R u57 Z2918 57),(R Z7166 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4909 u22 22),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1180,(R Z5555 u29 29),Z1180,Z1180⟩,⟨Z2225,Z6767,Z2225,Z2225⟩,⟨Z3292,Z7301,Z3292,Z3292⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z5059 u22 22) u29 29),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1558 32),(R (R Z5776 u106 106) u124 124),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2576,Z6895,Z2576,Z2576⟩,⟨Z3680,Z7477,Z3680,Z3680⟩⟩,⟨⟨Z724,(R Z5224 u29 29),Z724,Z724⟩,⟨Z1815,Z6058,Z1815,Z1815⟩,⟨(R u117 Z2745 117),(R Z7031 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨(R Z3963 u124 124),Z7703,(R Z3963 u124 124),(R Z3963 u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4538,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u68 Z1013 68),(R (R Z5444 u91 91) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z2025 u111 111),(R Z6650 u64 64),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z2949 57),Z7190,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4949 u26 26) u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1232 u96 96),(R (R Z5586 u29 29) u62 62),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2268 u48 48),(R Z6792 u64 64),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3382,Z7366,Z3382,Z3382⟩⟩,⟨⟨Z599,(R (R Z5090 u22 22) u91 91),Z599,Z599⟩,⟨(R (R Z1602 u91 91) u96 96),Z5807,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2610,Z6917,Z2610,Z2610⟩,⟨Z3732,(R Z7575 u111 111),Z3732,Z3732⟩⟩,⟨⟨(R Z755 u111 111),(R Z5300 u124 124),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u68 Z1853 68),Z6162,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2787 117),(R Z7052 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z4120,(R Z7727 u111 111),Z4120,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4239,Z7803,(R u1 Z16 1)⟩,⟨(R (R Z885 u22 22) u26 26),(R (R Z5331 u26 26) u29 29),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1924,Z6318,Z1924,Z1924⟩,⟨(R u117 Z2845 117),Z7098,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4607,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1124 u94 94),(R Z5505 u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2079,Z6724,Z2079,Z2079⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7237 u64 64),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u14 Z453 14),(R Z5000 u62 62),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R Z1340 u94 94),(R Z5703 u62 62),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2420,(R Z6838 u64 64),Z2420,Z2420⟩,⟨Z3539,Z7429,Z3539,Z3539⟩⟩,⟨⟨(R u30 (R u14 Z664 14) 30),(R Z5137 u22 22),(R u30 (R u14 Z664 14) 30),(R u30 (R u14 Z664 14) 30)⟩,⟨(R u65 Z1703 65),(R (R Z5869 u62 62) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2672,Z6967,Z2672,Z2672⟩,⟨Z3809,Z7639,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4359 u91 91) u124 124),Z7825,(R u4 (R u1 Z37 1) 4)⟩,⟨Z938,(R (R Z5378 u26 26) u106 106),Z938,Z938⟩,⟨Z1965,Z6430,Z1965,Z1965⟩,⟨Z2900,Z7143,Z2900,Z2900⟩⟩,⟨⟨Z303,Z4718,Z303,Z303⟩,⟨Z1161,(R (R Z5539 u29 29) u124 124),Z1161,Z1161⟩,⟨Z2162,Z6746,Z2162,Z2162⟩,⟨(R Z3234 u64 64),(R Z7280 u111 111),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z532,Z5042,Z532,Z532⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5747 u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u112 (R Z2502 u111 111) 112),Z6876,(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,⟨Z3637,Z7459,Z3637,Z3637⟩⟩,⟨⟨Z712,(R (R (R Z5190 u22 22) u62 62) u124 124),Z712,Z712⟩,⟨Z1787,Z6006,Z1787,Z1787⟩,⟨(R Z2716 u124 124),(R Z7006 u111 111),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3864,(R Z7675 u111 111),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4416 u29 29) u62 62),Z7844,(R u4 Z145 4)⟩,⟨(R u4 Z984 4),(R (R Z5412 u26 26) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1998,Z6578,Z1998,Z1998⟩,⟨(R u121 Z2932 121),(R (R Z7171 u64 64) u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4917 u22 22),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u32 Z1200 32),(R (R Z5574 u29 29) u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2237 u111 111),(R Z6776 u111 111),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R (R Z3312 u96 96) u124 124),Z7305,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨(R u4 Z566 4),(R Z5064 u22 22),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1562 32),(R (R Z5780 u106 106) u124 124),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2598,(R Z6900 u64 64),Z2598,Z2598⟩,⟨Z3689,(R Z7483 u111 111),Z3689,Z3689⟩⟩,⟨⟨Z732,(R Z5256 u62 62),Z732,Z732⟩,⟨(R u4 Z1822 4),Z6078,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R Z7035 u64 64) u111 111),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,⟨(R Z4066 u29 29),Z7708,(R Z4066 u29 29),(R Z4066 u29 29)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4546 u62 62),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1053 117),(R Z5455 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z2029 u111 111),(R Z6670 u64 64),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2981 121),Z7195,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z384,(R Z4954 u91 91),Z384,Z384⟩,⟨(R u121 Z1268 121),(R Z5666 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u109 Z2328 109),(R Z6815 u111 111),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3417,(R Z7387 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u109 Z640 109),(R (R (R Z5099 u22 22) u91 91) u124 124),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R (R Z5814 u62 62) u124 124),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2634,(R Z6929 u111 111),Z2634,Z2634⟩,⟨Z3757,Z7582,Z3757,Z3757⟩⟩,⟨⟨(R u32 (R u14 Z761 14) 32),Z5306,(R u32 (R u14 Z761 14) 32),(R u32 (R u14 Z761 14) 32)⟩,⟨(R u68 Z1860 68),Z6198,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2807 53),Z7062,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨(R Z4143 u22 22),(R Z7732 u64 64),(R Z4143 u22 22),(R Z4143 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4258 u26 26) u29 29),(R Z7809 u111 111),(R u65 Z24 65)⟩,⟨Z897,(R (R (R Z5337 u26 26) u29 29) u124 124),Z897,Z897⟩,⟨Z1942,Z6334,Z1942,Z1942⟩,⟨Z2859,Z7116,Z2859,Z2859⟩⟩,⟨⟨(R u14 Z243 14),Z4620,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R Z1128 u94 94),(R Z5521 u29 29),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2123 121),(R Z6728 u111 111),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3075 u64 64),Z7243,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z5010 u62 62),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1349,(R Z5713 u106 106),Z1349,Z1349⟩,⟨(R (R Z2425 u45 45) u48 48),Z6854,(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,⟨Z3575,(R Z7433 u64 64),Z3575,Z3575⟩⟩,⟨⟨(R u30 (R u14 Z668 14) 30),(R (R Z5156 u22 22) u106 106),(R u30 (R u14 Z668 14) 30),(R u30 (R u14 Z668 14) 30)⟩,⟨Z1734,Z5954,Z1734,Z1734⟩,⟨Z2678,Z6978,Z2678,Z2678⟩,⟨Z3828,Z7655,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4379 u29 29),(R (R Z7831 u64 64) u111 111),(R u68 (R u65 Z63 65) 68)⟩,⟨Z950,(R Z5384 u26 26),Z950,Z950⟩,⟨Z1970,Z6458,Z1970,Z1970⟩,⟨Z2904,(R Z7155 u111 111),Z2904,Z2904⟩⟩,⟨⟨Z322,(R (R Z4722 u62 62) u124 124),Z322,Z322⟩,⟨Z1167,(R (R Z5545 u29 29) u106 106),Z1167,Z1167⟩,⟨Z2198,Z6757,Z2198,Z2198⟩,⟨Z3244,(R Z7287 u111 111),Z3244,Z3244⟩⟩,⟨⟨(R Z544 u91 91),(R Z5049 u62 62),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1485,(R Z5755 u106 106),Z1485,Z1485⟩,⟨(R u112 Z2506 112),(R (R Z6882 u64 64) u111 111),(R u112 Z2506 112),(R u112 Z2506 112)⟩,⟨Z3647,(R Z7465 u111 111),Z3647,Z3647⟩⟩,⟨⟨Z716,(R (R Z5206 u26 26) u62 62),Z716,Z716⟩,⟨Z1796,Z6022,Z1796,Z1796⟩,⟨(R u53 Z2735 53),(R Z7015 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3880,(R Z7681 u64 64),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4499,(R Z7849 u111 111),(R u4 Z154 4)⟩,⟨(R u4 Z990 4),(R (R Z5416 u26 26) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2003,Z6614,Z2003,Z2003⟩,⟨(R u121 Z2937 121),Z7177,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4923 u29 29),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1211,(R (R Z5578 u29 29) u124 124),Z1211,Z1211⟩,⟨(R Z2241 u111 111),Z6782,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3351,Z7332,Z3351,Z3351⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5074 u22 22) u26 26) u29 29),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1572,(R (R Z5784 u62 62) u106 106),Z1572,Z1572⟩,⟨Z2602,Z6906,Z2602,Z2602⟩,⟨Z3708,(R (R Z7487 u64 64) u111 111),Z3708,Z3708⟩⟩,⟨⟨Z737,(R Z5265 u124 124),Z737,Z737⟩,⟨(R u4 Z1831 4),(R Z6098 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2759 53),Z7040,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨(R Z4084 u106 106),Z7713,(R Z4084 u106 106),(R Z4084 u106 106)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4556 u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1062 117),(R (R (R Z5470 u91 91) u106 106) u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2055 u48 48),(R Z6686 u64 64),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z3001 57),(R Z7199 u111 111),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4960 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R Z5671 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),Z6823,(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,⟨Z3425,(R Z7394 u64 64),Z3425,Z3425⟩⟩,⟨⟨(R Z646 u78 78),(R (R (R Z5105 u22 22) u29 29) u106 106),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u32 Z1614 32),Z5856,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2648,Z6934,Z2648,Z2648⟩,⟨Z3778,(R Z7587 u64 64),Z3778,Z3778⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5311 u124 124),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1865,Z6214,Z1865,Z1865⟩,⟨(R u53 Z2817 53),Z7066,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨(R Z4167 u22 22),(R Z7779 u111 111),(R Z4167 u22 22),(R Z4167 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4303 u26 26) u124 124),Z7813,(R u65 Z28 65)⟩,⟨Z908,(R Z5354 u26 26),Z908,Z908⟩,⟨Z1949,Z6370,Z1949,Z1949⟩,⟨(R Z2883 u64 64),Z7123,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4681 u124 124),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1137,(R (R Z5529 u29 29) u124 124),Z1137,Z1137⟩,⟨Z2138,Z6736,Z2138,Z2138⟩,⟨(R Z3205 u125 125),Z7259,(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨Z493,(R Z5017 u106 106),Z493,Z493⟩,⟨Z1366,Z5719,Z1366,Z1366⟩,⟨(R u112 Z2494 112),Z6861,(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3585,Z7440,Z3585,Z3585⟩⟩,⟨⟨(R u30 (R u14 Z672 14) 30),(R (R Z5163 u22 22) u62 62),(R u30 (R u14 Z672 14) 30),(R u30 (R u14 Z672 14) 30)⟩,⟨Z1750,Z5970,Z1750,Z1750⟩,⟨Z2684,Z6983,Z2684,Z2684⟩,⟨Z3835,(R Z7659 u64 64),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4398 u29 29),Z7835,(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z967 u91 91),(R Z5389 u26 26),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1974,Z6478,Z1974,Z1974⟩,⟨Z2908,Z7161,Z2908,Z2908⟩⟩,⟨⟨Z330,(R Z4731 u62 62),Z330,Z330⟩,⟨Z1176,(R (R (R Z5549 u29 29) u62 62) u106 106),Z1176,Z1176⟩,⟨Z2215,(R Z6761 u111 111),Z2215,Z2215⟩,⟨(R Z3259 u125 125),(R Z7292 u64 64),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u4 Z551 4),Z5053,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5759 u62 62) u106 106),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6886,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3672,(R Z7473 u64 64),Z3672,Z3672⟩⟩,⟨⟨Z720,(R Z5213 u91 91),Z720,Z720⟩,⟨Z1805,Z6042,Z1805,Z1805⟩,⟨(R u117 Z2740 117),(R Z7026 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3884,(R Z7687 u64 64),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4512,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1006 68),(R (R Z5427 u29 29) u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2010,Z6630,Z2010,Z2010⟩,⟨(R u121 Z2944 121),Z7184,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4937 u26 26) u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1221,(R (R Z5582 u29 29) u62 62),Z1221,Z1221⟩,⟨Z2256,Z6788,Z2256,Z2256⟩,⟨Z3357,Z7344,Z3357,Z3357⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z5085 u22 22) u26 26) u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1595,(R (R Z5788 u62 62) u106 106),Z1595,Z1595⟩,⟨Z2606,Z6913,Z2606,Z2606⟩,⟨Z3721,(R Z7511 u64 64),Z3721,Z3721⟩⟩,⟨⟨Z745,Z5281,Z745,Z745⟩,⟨(R u4 Z1837 4),Z6126,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2783 117),Z7048,(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z4108,(R Z7720 u111 111),Z4108,Z4108⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4579 u106 106) u124 124),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1069 117),(R (R Z5478 u91 91) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u112 Z2061 112),(R Z6710 u64 64),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z3011 57),Z7221,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4969 u29 29) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1329,Z5693,Z1329,Z1329⟩,⟨Z2348,(R Z6828 u64 64),Z2348,Z2348⟩,⟨Z3465,Z7412,Z3465,Z3465⟩⟩,⟨⟨(R u14 Z656 14),(R (R (R Z5112 u22 22) u29 29) u124 124),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R u32 Z1623 32),(R (R Z5860 u62 62) u124 124),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2660,Z6941,Z2660,Z2660⟩,⟨Z3786,(R Z7604 u64 64),Z3786,Z3786⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5318 u26 26) u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u117 Z1903 117),Z6262,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2821 53),Z7073,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨(R Z4175 u22 22),Z7787,(R Z4175 u22 22),(R Z4175 u22 22)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4184 u22 22) u62 62),(R (R Z7795 u64 64) u111 111),(R u1 Z11 1)⟩,⟨(R u65 Z851 65),(R (R Z5326 u26 26) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1913 117),Z6302,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2836 117),Z7080,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4600,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1118,(R (R Z5501 u62 62) u91 91),Z1118,Z1118⟩,⟨Z2072,Z6719,Z2072,Z2072⟩,⟨(R u121 Z3036 121),Z7229,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4978 u29 29),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1337 u94 94),(R Z5699 u124 124),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u112 Z2388 112),Z6835,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3498,Z7425,Z3498,Z3498⟩⟩,⟨⟨(R u14 Z661 14),(R Z5134 u22 22),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u65 Z1694 65),(R (R Z5866 u62 62) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2667,Z6955,Z2667,Z2667⟩,⟨Z3801,Z7634,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4330 u91 91) u106 106),(R Z7822 u64 64),(R u65 Z33 65)⟩,⟨Z917,(R (R Z5371 u26 26) u62 62),Z917,Z917⟩,⟨Z1961,Z6414,Z1961,Z1961⟩,⟨Z2897,Z7139,Z2897,Z2897⟩⟩,⟨⟨Z291,Z4708,Z291,Z291⟩,⟨Z1157,(R Z5536 u29 29),Z1157,Z1157⟩,⟨Z2157,Z6743,Z2157,Z2157⟩,⟨Z3211,Z7274,Z3211,Z3211⟩⟩,⟨⟨Z518,Z5025,Z518,Z518⟩,⟨(R Z1418 u26 26),Z5738,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u112 Z2499 112),Z6872,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3620,Z7455,Z3620,Z3620⟩⟩,⟨⟨Z709,(R (R Z5187 u22 22) u124 124),Z709,Z709⟩,⟨(R Z1764 u106 106),Z5994,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2713 u124 124),(R Z6991 u64 64),(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3860,(R Z7670 u111 111),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4413 u29 29) u62 62),(R (R Z7841 u64 64) u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z976 4),(R Z5408 u26 26),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1984,Z6510,Z1984,Z1984⟩,⟨(R u57 Z2928 57),(R Z7167 u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4911 u22 22) u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1181,(R (R Z5556 u29 29) u124 124),Z1181,Z1181⟩,⟨Z2230,Z6768,Z2230,Z2230⟩,⟨(R u112 Z3293 112),Z7302,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u4 Z561 4),(R Z5061 u22 22),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1559 32),(R (R Z5777 u62 62) u106 106),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2581,Z6896,Z2581,Z2581⟩,⟨Z3682,(R Z7478 u64 64),Z3682,Z3682⟩⟩,⟨⟨Z725,(R Z5230 u29 29),Z725,Z725⟩,⟨Z1816,Z6066,Z1816,Z1816⟩,⟨(R u117 Z2747 117),Z7032,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3971,(R Z7704 u64 64),Z3971,Z3971⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4539,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u68 Z1015 68),(R Z5445 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2026,Z6654,Z2026,Z2026⟩,⟨(R u57 Z2954 57),Z7191,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4950 u26 26) u62 62),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1233 u96 96),(R Z5660 u124 124),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u112 Z2273 112),Z6798,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3385,(R Z7367 u111 111),Z3385,Z3385⟩⟩,⟨⟨Z637,(R (R Z5091 u22 22) u91 91),Z637,Z637⟩,⟨(R Z1603 u96 96),(R Z5809 u62 62),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2611,Z6920,Z2611,Z2611⟩,⟨Z3753,Z7576,Z3753,Z3753⟩⟩,⟨⟨(R Z756 u111 111),(R Z5301 u62 62),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u68 Z1854 68),(R Z6166 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2788 117),Z7053,(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨(R (R Z4126 u22 22) u26 26),Z7728,(R (R Z4126 u22 22) u26 26),(R (R Z4126 u22 22) u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4248 u62 62),Z7804,(R u1 Z17 1)⟩,⟨(R Z888 u26 26),(R (R Z5334 u26 26) u29 29),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1935,Z6322,Z1935,Z1935⟩,⟨(R u117 Z2846 117),Z7107,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4608,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1125,(R (R (R Z5506 u62 62) u91 91) u124 124),Z1125,Z1125⟩,⟨Z2083,Z6725,Z2083,Z2083⟩,⟨Z3072,Z7239,Z3072,Z3072⟩⟩,⟨⟨(R Z464 u26 26),Z5003,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1344,(R (R Z5705 u62 62) u124 124),Z1344,Z1344⟩,⟨Z2421,Z6850,Z2421,Z2421⟩,⟨Z3540,Z7430,Z3540,Z3540⟩⟩,⟨⟨(R u14 Z665 14),(R Z5139 u22 22),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1706,(R Z5870 u124 124),Z1706,Z1706⟩,⟨Z2674,(R Z6970 u64 64),Z2674,Z2674⟩,⟨Z3823,(R Z7640 u111 111),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4361 u62 62) u91 91),(R Z7826 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z940,(R (R (R Z5379 u26 26) u106 106) u124 124),Z940,Z940⟩,⟨Z1966,Z6442,Z1966,Z1966⟩,⟨Z2901,(R Z7144 u64 64),Z2901,Z2901⟩⟩,⟨⟨Z304,Z4719,Z304,Z304⟩,⟨Z1163,(R (R Z5540 u29 29) u62 62),Z1163,Z1163⟩,⟨Z2189,(R Z6747 u64 64),Z2189,Z2189⟩,⟨(R Z3235 u64 64),(R Z7282 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z540 u91 91),(R Z5044 u124 124),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5748 u62 62),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z6878 u111 111),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3639,(R Z7460 u64 64),Z3639,Z3639⟩⟩,⟨⟨Z713,(R (R Z5191 u22 22) u124 124),Z713,Z713⟩,⟨Z1789,Z6010,Z1789,Z1789⟩,⟨(R Z2717 u124 124),(R Z7008 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3866,Z7676,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4418 u29 29),(R Z7845 u64 64),(R u4 Z147 4)⟩,⟨(R u4 Z986 4),(R (R Z5413 u26 26) u62 62),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1999,Z6602,Z1999,Z1999⟩,⟨(R u121 Z2933 121),(R Z7172 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4918 u22 22) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 Z1202 32),(R (R Z5575 u29 29) u62 62),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2238 u111 111),Z6777,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3337,(R Z7306 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z5071 u22 22) u62 62),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1563 32),(R (R Z5781 u62 62) u106 106),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2599,Z6901,Z2599,Z2599⟩,⟨Z3691,Z7484,Z3691,Z3691⟩⟩,⟨⟨Z733,(R Z5258 u106 106),Z733,Z733⟩,⟨(R u4 Z1825 4),Z6082,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2753,(R Z7036 u64 64),Z2753,Z2753⟩,⟨Z4076,(R Z7709 u111 111),Z4076,Z4076⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4548 u62 62),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1056 117),(R (R Z5461 u91 91) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2030,Z6674,Z2030,Z2030⟩,⟨(R (R Z2998 u106 106) u124 124),Z7196,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z387,(R Z4955 u91 91),Z387,Z387⟩,⟨(R u121 Z1270 121),(R Z5668 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u109 Z2330 109),Z6818,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3420,(R Z7389 u111 111),Z3420,Z3420⟩⟩,⟨⟨(R u109 Z641 109),(R (R (R Z5100 u22 22) u62 62) u91 91),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u32 (R u30 Z1609 30) 32),(R Z5816 u62 62),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2635,Z6930,Z2635,Z2635⟩,⟨Z3763,Z7584,Z3763,Z3763⟩⟩,⟨⟨(R u32 Z766 32),(R Z5308 u62 62),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u68 Z1862 68),Z6202,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2808 53),Z7063,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨(R Z4144 u22 22),Z7771,(R Z4144 u22 22),(R Z4144 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4274 u26 26) u106 106),Z7810,(R u65 Z25 65)⟩,⟨Z899,(R (R (R Z5338 u26 26) u29 29) u62 62),Z899,Z899⟩,⟨Z1945,(R Z6338 u111 111),Z1945,Z1945⟩,⟨Z2878,(R Z7117 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R Z251 u22 22),Z4674,(R Z251 u22 22),(R Z251 u22 22)⟩,⟨Z1129,(R (R Z5522 u29 29) u106 106),Z1129,Z1129⟩,⟨(R u121 Z2125 121),Z6731,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3076,Z7244,Z3076,Z3076⟩⟩,⟨⟨(R Z490 u106 106),Z5011,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1358,(R (R Z5714 u106 106) u124 124),Z1358,Z1358⟩,⟨(R u112 Z2491 112),(R Z6855 u64 64),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3577,Z7435,Z3577,Z3577⟩⟩,⟨⟨(R u30 (R u14 Z669 14) 30),(R Z5159 u22 22),(R u30 (R u14 Z669 14) 30),(R u30 (R u14 Z669 14) 30)⟩,⟨Z1735,Z5958,Z1735,Z1735⟩,⟨Z2680,(R Z6979 u111 111),Z2680,Z2680⟩,⟨Z3829,Z7656,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4382 u29 29) u106 106),(R Z7832 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z956,(R Z5386 u26 26),Z956,Z956⟩,⟨Z1971,Z6462,Z1971,Z1971⟩,⟨Z2905,(R Z7157 u64 64),Z2905,Z2905⟩⟩,⟨⟨Z327,(R (R Z4724 u62 62) u124 124),Z327,Z327⟩,⟨Z1169,(R (R Z5546 u29 29) u106 106),Z1169,Z1169⟩,⟨Z2207,Z6758,Z2207,Z2207⟩,⟨Z3246,(R Z7289 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R Z545 u91 91),Z5050,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1487,(R Z5756 u106 106),Z1487,Z1487⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6883 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3649,Z7466,Z3649,Z3649⟩⟩,⟨⟨Z717,(R (R Z5208 u29 29) u91 91),Z717,Z717⟩,⟨Z1799,(R Z6026 u64 64),Z1799,Z1799⟩,⟨(R u53 Z2736 53),Z7018,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3881,Z7683,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4501 u124 124),(R (R Z7850 u64 64) u111 111),(R u4 Z156 4)⟩,⟨(R u68 Z999 68),(R (R Z5417 u26 26) u62 62),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2004,(R Z6618 u111 111),Z2004,Z2004⟩,⟨(R u121 Z2938 121),Z7179,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4928,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1212,(R (R Z5579 u29 29) u62 62),Z1212,Z1212⟩,⟨Z2242,Z6784,Z2242,Z2242⟩,⟨Z3352,Z7339,Z3352,Z3352⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z5076 u22 22) u26 26),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1573,(R Z5785 u106 106),Z1573,Z1573⟩,⟨Z2603,Z6908,Z2603,Z2603⟩,⟨Z3710,(R Z7488 u64 64),Z3710,Z3710⟩⟩,⟨⟨Z739,(R Z5266 u62 62),Z739,Z739⟩,⟨(R u4 Z1833 4),Z6106,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2780 117),Z7042,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z4085,Z7714,Z4085,Z4085⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4567 u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 Z1064 117),(R (R (R Z5471 u62 62) u91 91) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2056 u48 48),(R Z6690 u111 111),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z3002 57),Z7200,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4964 u62 62) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1316,Z5675,Z1316,Z1316⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),Z6824,(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨Z3427,(R Z7395 u111 111),Z3427,Z3427⟩⟩,⟨⟨(R u14 Z653 14),(R (R Z5109 u22 22) u29 29),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u32 (R u30 Z1617 30) 32),(R Z5857 u124 124),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2649,Z6935,Z2649,Z2649⟩,⟨Z3780,Z7599,Z3780,Z3780⟩⟩,⟨⟨Z811,(R Z5312 u62 62),Z811,Z811⟩,⟨Z1871,Z6218,Z1871,Z1871⟩,⟨(R u53 Z2818 53),(R Z7067 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨(R Z4168 u22 22),Z7783,(R Z4168 u22 22),(R Z4168 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4304 u26 26) u124 124),(R Z7814 u64 64),(R u65 Z29 65)⟩,⟨Z911,(R (R Z5360 u26 26) u124 124),Z911,Z911⟩,⟨Z1951,Z6378,Z1951,Z1951⟩,⟨Z2893,Z7124,Z2893,Z2893⟩⟩,⟨⟨(R Z276 u78 78),(R Z4683 u124 124),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1146,(R (R Z5530 u29 29) u62 62),Z1146,Z1146⟩,⟨Z2147,Z6737,Z2147,Z2147⟩,⟨(R (R Z3206 u94 94) u125 125),Z7261,(R (R Z3206 u94 94) u125 125),(R (R Z3206 u94 94) u125 125)⟩⟩,⟨⟨Z512,(R (R Z5018 u106 106) u124 124),Z512,Z512⟩,⟨Z1367,Z5720,Z1367,Z1367⟩,⟨(R u112 Z2495 112),(R Z6862 u64 64),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3586,(R Z7441 u111 111),Z3586,Z3586⟩⟩,⟨⟨Z705,(R (R Z5181 u22 22) u62 62),Z705,Z705⟩,⟨(R Z1760 u106 106),Z5974,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2692,Z6985,Z2692,Z2692⟩,⟨Z3837,Z7661,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4402 u29 29),(R Z7836 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z968 u91 91),(R Z5403 u26 26),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1975,Z6486,Z1975,Z1975⟩,⟨Z2909,(R Z7162 u64 64),Z2909,Z2909⟩⟩,⟨⟨Z332,(R Z4732 u62 62),Z332,Z332⟩,⟨Z1177,(R (R Z5550 u29 29) u106 106),Z1177,Z1177⟩,⟨Z2217,Z6762,Z2217,Z2217⟩,⟨(R (R Z3260 u111 111) u125 125),Z7295,(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z5054 u62 62) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5760 u106 106),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6888,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3674,Z7474,Z3674,Z3674⟩⟩,⟨⟨Z721,(R Z5218 u91 91),Z721,Z721⟩,⟨Z1808,Z6046,Z1808,Z1808⟩,⟨(R u117 Z2741 117),Z7027,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3885,Z7699,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4514 u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1008 68),(R (R (R Z5429 u29 29) u62 62) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2016,Z6634,Z2016,Z2016⟩,⟨(R (R u121 Z2945 121) u125 125),(R Z7185 u111 111),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4938 u26 26) u29 29),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1224,(R Z5583 u29 29),Z1224,Z1224⟩,⟨Z2258,Z6789,Z2258,Z2258⟩,⟨Z3359,Z7349,Z3359,Z3359⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z5086 u22 22) u26 26) u62 62),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1599,Z5802,Z1599,Z1599⟩,⟨Z2607,(R Z6914 u111 111),Z2607,Z2607⟩,⟨Z3725,(R Z7561 u111 111),Z3725,Z3725⟩⟩,⟨⟨Z748,(R Z5283 u62 62),Z748,Z748⟩,⟨(R u4 Z1838 4),Z6138,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2784 117),Z7049,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨(R Z4112 u124 124),(R Z7722 u64 64),(R Z4112 u124 124),(R Z4112 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4580 u106 106) u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1105,(R (R Z5479 u62 62) u91 91),Z1105,Z1105⟩,⟨(R u112 Z2064 112),Z6713,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z3012 57),Z7223,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4970 u29 29),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1330,Z5694,Z1330,Z1330⟩,⟨(R u14 Z2366 14),Z6830,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨Z3488,(R Z7420 u111 111),Z3488,Z3488⟩⟩,⟨⟨(R u14 Z657 14),(R (R (R Z5113 u22 22) u29 29) u62 62),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5861 u124 124),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2661,Z6942,Z2661,Z2661⟩,⟨Z3787,(R Z7615 u111 111),Z3787,Z3787⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5321 u26 26) u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z6270,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2822 53),Z7076,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨(R Z4176 u22 22),(R Z7788 u111 111),(R Z4176 u22 22),(R Z4176 u22 22)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4186 u22 22),(R Z7796 u64 64),(R u1 Z12 1)⟩,⟨Z859,(R (R Z5328 u26 26) u29 29),Z859,Z859⟩,⟨(R u117 (R u109 Z1914 109) 117),Z6306,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2843 117),(R Z7081 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4604,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1121,(R Z5502 u91 91),Z1121,Z1121⟩,⟨(R u112 Z2073 112),Z6722,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z3037 121),Z7234,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z436,Z4993,Z436,Z436⟩,⟨Z1338,(R Z5700 u62 62),Z1338,Z1338⟩,⟨Z2418,(R Z6836 u111 111),Z2418,Z2418⟩,⟨Z3500,Z7426,Z3500,Z3500⟩⟩,⟨⟨(R u30 (R u14 Z662 14) 30),(R (R Z5135 u22 22) u124 124),(R u30 (R u14 Z662 14) 30),(R u30 (R u14 Z662 14) 30)⟩,⟨(R u65 Z1698 65),(R Z5867 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2668,(R Z6958 u64 64),Z2668,Z2668⟩,⟨Z3806,Z7637,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4354 u91 91),Z7823,(R u65 Z34 65)⟩,⟨Z922,(R Z5372 u26 26),Z922,Z922⟩,⟨Z1962,Z6418,Z1962,Z1962⟩,⟨Z2898,Z7141,Z2898,Z2898⟩⟩,⟨⟨Z301,(R Z4714 u62 62),Z301,Z301⟩,⟨Z1158,(R Z5537 u29 29),Z1158,Z1158⟩,⟨Z2159,Z6744,Z2159,Z2159⟩,⟨(R Z3232 u64 64),(R Z7275 u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z523,(R Z5026 u124 124),Z523,Z523⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5741 u62 62),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u112 Z2500 112),(R Z6873 u64 64),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3633,Z7457,Z3633,Z3633⟩⟩,⟨⟨Z710,(R (R Z5188 u22 22) u62 62),Z710,Z710⟩,⟨Z1765,Z5998,Z1765,Z1765⟩,⟨(R Z2714 u124 124),Z7003,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3861,(R Z7672 u64 64),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4414 u29 29) u62 62),(R Z7842 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z978 4),(R (R Z5409 u26 26) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1986,Z6526,Z1986,Z1986⟩,⟨(R u57 Z2929 57),Z7168,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4912 u22 22),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1182,(R (R Z5557 u29 29) u62 62),Z1182,Z1182⟩,⟨Z2235,Z6774,Z2235,Z2235⟩,⟨(R u112 Z3298 112),Z7303,(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩,⟨⟨(R u4 Z563 4),(R Z5062 u22 22),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1560 32),(R Z5778 u106 106),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2582,Z6897,Z2582,Z2582⟩,⟨Z3683,(R Z7480 u111 111),Z3683,Z3683⟩⟩,⟨⟨Z728,(R (R Z5233 u29 29) u62 62),Z728,Z728⟩,⟨Z1817,Z6070,Z1817,Z1817⟩,⟨(R u117 Z2748 117),(R Z7033 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨(R Z4057 u26 26),Z7706,(R Z4057 u26 26),(R Z4057 u26 26)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4540,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u68 Z1016 68),(R (R Z5452 u62 62) u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2027 u111 111),(R Z6662 u111 111),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2977 121),Z7193,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4951 u26 26),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1234 u96 96),(R Z5661 u62 62),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u112 Z2275 112),Z6809,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3386,(R Z7369 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R u109 Z638 109),(R (R Z5096 u22 22) u91 91),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5811 u124 124),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2613,Z6923,Z2613,Z2613⟩,⟨Z3754,(R Z7577 u64 64),Z3754,Z3754⟩⟩,⟨⟨(R Z757 u111 111),Z5303,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u68 Z1857 68),Z6174,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2789 117),Z7056,(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨(R (R Z4130 u22 22) u91 91),(R Z7729 u64 64),(R (R Z4130 u22 22) u91 91),(R (R Z4130 u22 22) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4250,Z7806,(R u65 Z20 65)⟩,⟨Z892,(R (R Z5335 u26 26) u29 29),Z892,Z892⟩,⟨Z1937,Z6326,Z1937,Z1937⟩,⟨(R u117 Z2847 117),Z7109,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z225,(R Z4612 u124 124),Z225,Z225⟩,⟨(R Z1126 u94 94),(R (R Z5507 u91 91) u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2086 57),Z6726,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3073 u64 64),Z7241,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z469,Z5008,Z469,Z469⟩,⟨Z1346,(R Z5707 u62 62),Z1346,Z1346⟩,⟨(R (R Z2423 u45 45) u48 48),Z6852,(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3543,(R Z7431 u111 111),Z3543,Z3543⟩⟩,⟨⟨(R u30 (R u14 Z666 14) 30),(R (R Z5146 u22 22) u62 62),(R u30 (R u14 Z666 14) 30),(R u30 (R u14 Z666 14) 30)⟩,⟨Z1712,(R Z5871 u62 62),Z1712,Z1712⟩,⟨Z2675,Z6975,Z2675,Z2675⟩,⟨Z3826,Z7641,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4363 u62 62) u91 91),(R Z7827 u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨Z942,(R (R (R Z5380 u26 26) u62 62) u106 106),Z942,Z942⟩,⟨Z1968,(R Z6446 u64 64),Z1968,Z1968⟩,⟨Z2902,Z7150,Z2902,Z2902⟩⟩,⟨⟨Z315,Z4720,Z315,Z315⟩,⟨Z1164,(R Z5541 u29 29),Z1164,Z1164⟩,⟨Z2194,Z6749,Z2194,Z2194⟩,⟨Z3237,Z7283,Z3237,Z3237⟩⟩,⟨⟨Z541,(R Z5045 u62 62),Z541,Z541⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z5750 u62 62) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u112 (R Z2504 u111 111) 112),Z6879,(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨Z3642,Z7462,Z3642,Z3642⟩⟩,⟨⟨Z714,(R (R Z5192 u22 22) u62 62),Z714,Z714⟩,⟨Z1790,Z6014,Z1790,Z1790⟩,⟨(R Z2718 u124 124),Z7012,(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3868,(R Z7677 u64 64),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4419 u29 29),(R (R Z7847 u64 64) u111 111),(R u4 Z152 4)⟩,⟨(R u4 Z987 4),(R Z5414 u26 26),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2000,Z6606,Z2000,Z2000⟩,⟨(R u121 Z2934 121),Z7173,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4919 u22 22) u62 62),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1205 u22 22),(R Z5576 u29 29),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2239,(R Z6778 u64 64),Z2239,Z2239⟩,⟨Z3339,(R Z7329 u111 111),Z3339,Z3339⟩⟩,⟨⟨(R u68 Z577 68),(R Z5072 u22 22),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1570,(R Z5782 u106 106),Z1570,Z1570⟩,⟨Z2600,Z6902,Z2600,Z2600⟩,⟨Z3692,(R Z7485 u64 64),Z3692,Z3692⟩⟩,⟨⟨Z734,Z5259,Z734,Z734⟩,⟨(R u4 Z1827 4),(R Z6090 u111 111),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2754 53),Z7037,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z4080,(R Z7711 u64 64),Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4552,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1058 117),(R (R Z5462 u62 62) u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2033,(R Z6678 u111 111),Z2033,Z2033⟩,⟨Z2999,Z7197,Z2999,Z2999⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4956 u91 91) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),(R (R Z5669 u106 106) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u109 Z2339 109),Z6820,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3422,(R Z7391 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z5101 u22 22) u91 91),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u32 Z1611 32),(R Z5854 u124 124),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2639,(R Z6931 u64 64),Z2639,Z2639⟩,⟨Z3775,(R Z7585 u111 111),Z3775,Z3775⟩⟩,⟨⟨(R u112 Z791 112),Z5309,(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R u68 Z1863 68),Z6206,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2809 53),Z7064,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨(R Z4148 u22 22),(R Z7773 u111 111),(R Z4148 u22 22),(R Z4148 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4290 u26 26),(R Z7811 u64 64),(R u65 Z26 65)⟩,⟨Z901,(R (R Z5339 u26 26) u29 29),Z901,Z901⟩,⟨Z1947,Z6342,Z1947,Z1947⟩,⟨(R Z2880 u64 64),Z7119,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z264,Z4676,Z264,Z264⟩,⟨Z1134,(R Z5523 u29 29),Z1134,Z1134⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6732,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R Z3078 u64 64),(R Z7245 u111 111),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z5012 u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1363,(R (R Z5715 u62 62) u106 106),Z1363,Z1363⟩,⟨(R u112 Z2492 112),Z6858,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3579,Z7438,Z3579,Z3579⟩⟩,⟨⟨(R u14 Z670 14),(R Z5161 u22 22),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1736,Z5962,Z1736,Z1736⟩,⟨Z2681,Z6980,Z2681,Z2681⟩,⟨Z3830,(R Z7657 u111 111),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4384 u29 29) u106 106),Z7833,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z964 u91 91),(R (R Z5387 u26 26) u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1972,Z6470,Z1972,Z1972⟩,⟨Z2906,Z7159,Z2906,Z2906⟩⟩,⟨⟨Z328,(R Z4729 u62 62),Z328,Z328⟩,⟨Z1172,(R (R Z5547 u29 29) u106 106),Z1172,Z1172⟩,⟨Z2210,Z6759,Z2210,Z2210⟩,⟨Z3255,(R Z7290 u111 111),Z3255,Z3255⟩⟩,⟨⟨Z546,(R Z5051 u124 124),Z546,Z546⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5757 u106 106),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6884,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3651,(R Z7467 u64 64),Z3651,Z3651⟩⟩,⟨⟨Z718,(R Z5211 u91 91),Z718,Z718⟩,⟨Z1802,Z6030,Z1802,Z1802⟩,⟨(R u117 Z2737 117),(R Z7021 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3882,(R Z7684 u64 64),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4506 u62 62),(R Z7851 u64 64),(R u4 Z158 4)⟩,⟨(R u68 Z1002 68),(R (R Z5419 u29 29) u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2007,Z6622,Z2007,Z2007⟩,⟨(R u121 Z2942 121),Z7182,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4935 u62 62),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1215,(R Z5580 u29 29),Z1215,Z1215⟩,⟨Z2245,Z6785,Z2245,Z2245⟩,⟨Z3353,(R Z7340 u111 111),Z3353,Z3353⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z5082 u22 22) u26 26),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1593,(R (R (R Z5786 u62 62) u106 106) u124 124),Z1593,Z1593⟩,⟨Z2604,Z6910,Z2604,Z2604⟩,⟨Z3713,Z7508,Z3713,Z3713⟩⟩,⟨⟨Z742,(R Z5273 u106 106),Z742,Z742⟩,⟨(R u4 Z1834 4),Z6110,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2781 117),Z7044,(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z4088,(R Z7715 u111 111),Z4088,Z4088⟩⟩⟩,⟨⟨⟨Z175,(R (R Z4577 u106 106) u124 124),Z175,Z175⟩,⟨(R u117 Z1065 117),(R (R Z5472 u91 91) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u112 Z2058 112),(R Z6698 u64 64),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z3003 57),(R Z7201 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4965 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1317,Z5676,Z1317,Z1317⟩,⟨(R (R u109 Z2346 109) u125 125),Z6825,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3428,(R (R Z7396 u64 64) u111 111),Z3428,Z3428⟩⟩,⟨⟨(R u14 Z654 14),(R (R Z5110 u22 22) u29 29),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u32 (R u30 Z1618 30) 32),(R Z5858 u62 62),(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2658,Z6937,Z2658,Z2658⟩,⟨Z3782,Z7601,Z3782,Z3782⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5316 u26 26) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1874 53),(R Z6222 u111 111),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2819 53),Z7070,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨(R Z4173 u22 22),(R Z7784 u111 111),(R Z4173 u22 22),(R Z4173 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4306 u26 26) u62 62),(R (R Z7816 u64 64) u111 111),(R u65 Z30 65)⟩,⟨Z913,(R (R Z5363 u26 26) u106 106),Z913,Z913⟩,⟨Z1954,(R Z6398 u64 64),Z1954,Z1954⟩,⟨Z2894,(R Z7125 u111 111),Z2894,Z2894⟩⟩,⟨⟨(R Z279 u78 78),Z4695,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1154,(R Z5531 u29 29),Z1154,Z1154⟩,⟨Z2149,Z6739,Z2149,Z2149⟩,⟨(R (R Z3207 u94 94) u125 125),(R Z7262 u111 111),(R (R Z3207 u94 94) u125 125),(R (R Z3207 u94 94) u125 125)⟩⟩,⟨⟨Z514,(R (R Z5019 u62 62) u106 106),Z514,Z514⟩,⟨Z1394,Z5721,Z1394,Z1394⟩,⟨(R u112 Z2496 112),(R Z6866 u111 111),(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3613,Z7442,Z3613,Z3613⟩⟩,⟨⟨Z706,(R Z5182 u22 22),Z706,Z706⟩,⟨Z1761,Z5978,Z1761,Z1761⟩,⟨Z2693,Z6986,Z2693,Z2693⟩,⟨Z3854,Z7663,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4404 u29 29),(R Z7837 u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z969 u91 91),(R Z5404 u26 26),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1976,(R Z6490 u64 64),Z1976,Z1976⟩,⟨Z2910,Z7163,Z2910,Z2910⟩⟩,⟨⟨Z333,(R Z4904 u22 22),Z333,Z333⟩,⟨Z1178,(R Z5553 u29 29),Z1178,Z1178⟩,⟨Z2223,(R Z6763 u64 64),Z2223,Z2223⟩,⟨(R (R Z3261 u111 111) u125 125),Z7296,(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨(R u4 Z555 4),(R Z5056 u62 62),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1499 u125 125),(R Z5774 u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6890,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3675,Z7475,Z3675,Z3675⟩⟩,⟨⟨Z722,(R (R Z5220 u62 62) u91 91),Z722,Z722⟩,⟨Z1813,Z6050,Z1813,Z1813⟩,⟨(R u117 Z2742 117),(R Z7028 u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3931,Z7701,Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4517,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1010 68),(R (R Z5430 u29 29) u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2022,(R Z6642 u111 111),Z2022,Z2022⟩,⟨Z2946,Z7186,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z371 68),(R Z4947 u26 26),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1229 u96 96),(R (R (R Z5584 u29 29) u62 62) u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2264 u48 48),(R Z6790 u111 111),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3373,(R Z7350 u111 111),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z5087 u22 22) u26 26),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1600 u91 91) u96 96),Z5803,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2608,Z6915,Z2608,Z2608⟩,⟨Z3727,Z7567,Z3727,Z3727⟩⟩,⟨⟨(R Z753 u111 111),Z5298,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u68 Z1848 68),Z6146,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2785 117),(R Z7050 u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨(R Z4116 u62 62),Z7723,(R Z4116 u62 62),(R Z4116 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4586 u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1108,(R Z5494 u91 91),Z1108,Z1108⟩,⟨(R u112 Z2065 112),Z6714,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z3013 57),(R Z7224 u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4974 u29 29),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1334,(R Z5695 u124 124),Z1334,Z1334⟩,⟨(R u112 (R u109 Z2376 109) 112),Z6831,(R u112 (R u109 Z2376 109) 112),(R u112 (R u109 Z2376 109) 112)⟩,⟨Z3489,Z7421,Z3489,Z3489⟩⟩,⟨⟨(R u30 (R u14 Z658 14) 30),(R (R Z5114 u22 22) u29 29),(R u30 (R u14 Z658 14) 30),(R u30 (R u14 Z658 14) 30)⟩,⟨(R u1 Z1663 1),(R Z5862 u62 62),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2662,(R Z6943 u111 111),Z2662,Z2662⟩,⟨Z3789,(R Z7617 u64 64),Z3789,Z3789⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5323 u26 26) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1907 117),(R Z6282 u111 111),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2833 117),Z7077,(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨(R (R Z4177 u22 22) u124 124),(R Z7790 u64 64),(R (R Z4177 u22 22) u124 124),(R (R Z4177 u22 22) u124 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29283 ok29283)
