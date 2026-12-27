import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s41600 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3326221) (lf 7674566187574735667212) (lf 90119)) (node (lf 3288670245) (lf 117656804573238) (lf 7010591500505180471332) (lf 3288670245)) (node (lf 1630279) (lf 8043645206227906461748) (lf 1630279) (lf 1630279)) (node (lf 130307766132933) (lf 1022425976594284558) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1646745) (lf 3408193) (lf 7305649321597894688782) (lf 1646745)) (node (lf 12550824083) (lf 1144026463994478599) (lf 8117450202418946539582) (lf 12550824083)) (node (lf 100344827939109294114947140) (lf 1117019159478976566) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941731) (lf 124805710135322) (lf 1941731) (lf 1941731))) (node (node (lf 46732801122323) (lf 3178857) (lf 7010609506107596963860) (lf 46732801122323)) (node (lf 1116998273120764056) (lf 1135043454465704056) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 5839167571) (lf 9372081002112122585152) (lf 5839167571) (lf 5839167571)) (node (lf 2007267) (lf 1022425978204897318) (lf 2007267) (lf 2007267))) (node (node (lf 2214780943) (lf 125353251864620) (lf 8191345243114743496726) (lf 2214780943)) (node (lf 140200686117051) (lf 98961684070446) (lf 140200686117051) (lf 140200686117051)) (node (lf 1117012018962432152) (lf 9298194960918998990938) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 136905641107641) (lf 990895278759051324) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1335431) (lf 3244321) (lf 666610811921399822) (lf 1335431)) (node (lf 1400875) (lf 864793391962521658) (lf 7674674288259443916838) (lf 1400875)) (node (lf 8486466157489704943750) (lf 8412679166894570913844) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407277777095) (lf 1022408384810631188) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9887797105876965343236) (lf 3375437) (lf 7305766415188206534670) (lf 9887797105876965343236)) (node (lf 103916265447573) (lf 1106004) (lf 8191345269503022563398) (lf 103916265447573)) (node (lf 8117504253868195217548) (lf 9371864826031473524794) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315693645) (lf 1022408385615937568) (lf 7315693645) (lf 7315693645))) (node (node (lf 963853893275631750) (lf 3506547) (lf 882787994900316182) (lf 963853893275631750)) (node (lf 9224227824150620029098) (lf 918833285130780716) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 51133264076821) (lf 9298194953222417596492) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121131109) (lf 1130507971886301232) (lf 8121131109) (lf 8121131109))) (node (node (lf 10551960982613844508686) (lf 112159112134702) (lf 855780690384781338) (lf 10551960982613844508686)) (node (lf 4362575921) (lf 1135009369000722478) (lf 4362575921) (lf 4362575921)) (node (lf 1126021967399051466) (lf 9372063008604333998182) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 2056379) (lf 1130525565012131902) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1351813) (lf 3440941) (lf 7231799294908138962958) (lf 1351813)) (node (lf 90673421238059478307651596) (lf 1144016568860000314) (lf 8117396151526836600880) (lf 90673421238059478307651596)) (node (lf 14027399365) (lf 918836583665713206) (lf 14027399365) (lf 14027399365)) (node (lf 108807751456828358694338600) (lf 1044959918052671508) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 2214731791) (lf 3490133) (lf 6051207677487115059220) (lf 2214731791)) (node (lf 31339772698647) (lf 1035947770123173978) (lf 31339772698647) (lf 31339772698647)) (node (lf 100949364644899552838074382) (lf 125356808634426) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523735087) (lf 1022435873407041568) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805780631) (lf 3359103) (lf 6125057705276382412822) (lf 10805780631)) (node (lf 106115557187765) (lf 1026922976333217836) (lf 106115557187765) (lf 106115557187765)) (node (lf 119311441748167) (lf 9372081009808703979598) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 1022421581366280248) (lf 2023543) (lf 2023543))) (node (node (lf 55528357437477) (lf 139647037456430) (lf 6125057710773940551712) (lf 55528357437477)) (node (lf 106115288670369) (lf 688174) (lf 106115288670369) (lf 106115288670369)) (node (lf 6376087639) (lf 1022420478901846028) (lf 6376087639) (lf 6376087639)) (node (lf 140203773386943) (lf 1022438074980466758) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 598041) (lf 3408183) (lf 6051252710184853962766) (lf 598041)) (node (lf 35737416605713) (lf 1135012668140126272) (lf 7969849224932702535736) (lf 35737416605713)) (node (lf 13758980235) (lf 13825065014) (lf 13758980235) (lf 13758980235)) (node (lf 16712016041) (lf 1022421579084578838) (lf 16712016041) (lf 16712016041))) (node (node (lf 11879587985) (lf 3473755) (lf 8117288049742616723476) (lf 11879587985)) (node (lf 35737953542169) (lf 17046741118) (lf 35737953542169) (lf 35737953542169)) (node (lf 8781650092016033906830) (lf 113262583201856) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 130857723101360) (lf 1022425978070679588) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 12684894349) (lf 98964972404780) (lf 8191183113528157863958) (lf 12684894349)) (node (lf 35738356211759) (lf 14362001452) (lf 35738356211759) (lf 35738356211759)) (node (lf 9076798002144061571222) (lf 1144052852273938516) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781975) (lf 855787289937690684) (lf 16577781975) (lf 16577781975))) (node (node (lf 56628540153895) (lf 1026919680147488820) (lf 7674701306558673305632) (lf 56628540153895)) (node (lf 1613893) (lf 981883680853508148) (lf 1613893) (lf 1613893)) (node (lf 139652943757518) (lf 137998238957582) (lf 139652943757518) (lf 139652943757518)) (node (lf 3326211) (lf 1044959922616074328) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 286731) (lf 3227925) (lf 7231862344203410636812) (lf 286731)) (node (lf 7046832169) (lf 442375) (lf 8117414159328276348964) (lf 7046832169)) (node (lf 98530627489893313900199942) (lf 112162266251316) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 134705543946405) (lf 972855591482097678) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1006739467) (lf 3178821) (lf 7010510423617259749390) (lf 1006739467)) (node (lf 33538930286613) (lf 981897977524863054) (lf 8117504245614475083838) (lf 33538930286613)) (node (lf 114912724082829) (lf 864793388674187322) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958115) (lf 124807186710554) (lf 1958115) (lf 1958115))) (node (node (lf 83418980840614172431630340) (lf 3342697) (lf 8191210134026410508308) (lf 83418980840614172431630340)) (node (lf 1531963) (lf 1144052852743716988) (lf 1531963) (lf 1531963)) (node (lf 14430134467) (lf 981896874993287244) (lf 14430134467) (lf 14430134467)) (node (lf 2023651) (lf 1022435873809694758) (lf 2023651) (lf 2023651))) (node (node (lf 6375612431) (lf 136348368306220) (lf 846764694902669338) (lf 6375612431)) (node (lf 139650863194298) (lf 1144013269854748718) (lf 139650863194298) (lf 139650863194298)) (node (lf 52233044189267) (lf 138553766936676) (lf 52233044189267) (lf 52233044189267)) (node (lf 1121531563521802424) (lf 1044938474623098940) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1597579) (lf 3359011) (lf 7231790287708884205582) (lf 1597579)) (node (lf 3959808043) (lf 102263507550266) (lf 7305757421183091310630) (lf 3959808043)) (node (lf 5973286983) (lf 9371927873127721943092) (lf 5973286983) (lf 5973286983)) (node (lf 135805189808295) (lf 1022420479438716948) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1171471) (lf 3457359) (lf 7305793436785970806798) (lf 1171471)) (node (lf 6936804533563976614036) (lf 136348368306260) (lf 8560289170271767347292) (lf 6936804533563976614036)) (node (lf 8707854109071898083468) (lf 12482936890) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315497005) (lf 1130504672277626912) (lf 7315497005) (lf 7315497005))) (node (node (lf 1253401) (lf 3408249) (lf 999881586956779542) (lf 1253401)) (node (lf 1126004372998078634) (lf 1035926877187244076) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 102762974726248130400632900) (lf 13825114190) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389566549) (lf 1022431476434206768) (lf 8389566549) (lf 8389566549))) (node (node (lf 12953329817) (lf 9060384814) (lf 855787287454646298) (lf 12953329817)) (node (lf 4362543137) (lf 12885426222) (lf 4362543137) (lf 4362543137)) (node (lf 51133398294605) (lf 124809334710364) (lf 51133398294605) (lf 51133398294605)) (node (lf 8389500989) (lf 1022431477776384068) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 319495) (lf 3408175) (lf 8191029986742780477454) (lf 319495)) (node (lf 26941189316623) (lf 927847085414924352) (lf 7674692308155511570480) (lf 26941189316623)) (node (lf 15638077641) (lf 12482723894) (lf 15638077641) (lf 15638077641)) (node (lf 136904835916005) (lf 1130491477466808342) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 3288473613) (lf 3473751) (lf 7010438369321756573716) (lf 3288473613)) (node (lf 34638307581975) (lf 15301927012) (lf 34638307581975) (lf 34638307581975)) (node (lf 131405666967751) (lf 139650460008506) (lf 131405666967751) (lf 131405666967751)) (node (lf 1958095) (lf 1022439171941974048) (lf 1958095) (lf 1958095))) (node (node (lf 12416393365) (lf 3473791) (lf 7010510428015306260502) (lf 12416393365)) (node (lf 139100906021045) (lf 918839882200645676) (lf 139100906021045) (lf 139100906021045)) (node (lf 122610110881943) (lf 1026940568519524436) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147447) (lf 1022425979412856888) (lf 8121147447) (lf 8121147447))) (node (node (lf 88255274378863047984037892) (lf 837768495797583924) (lf 6789194540624220913696) (lf 88255274378863047984037892)) (node (lf 869299194036617376) (lf 14630469678) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 69825364418639) (lf 1130511268005314572) (lf 69825364418639) (lf 69825364418639)) (node (lf 1148555359906676926) (lf 1044959921408114758) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1187975) (lf 3211577) (lf 6936696425724523053070) (lf 1187975)) (node (lf 12953460881) (lf 112159112200268) (lf 7231979464182001549372) (lf 12953460881)) (node (lf 14698504387) (lf 981902372551442486) (lf 14698504387) (lf 14698504387)) (node (lf 1007725) (lf 1130512368188047382) (lf 1007725) (lf 1007725))) (node (node (lf 1543675923) (lf 3514795) (lf 7010501419716539875348) (lf 1543675923)) (node (lf 94300641405253634983526424) (lf 1035953267681312868) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 12396576851988690042896) (lf 1035933474257272896) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958547) (lf 1022438072698765348) (lf 958547) (lf 958547))) (node (node (lf 14832279693) (lf 102263641554988) (lf 8191201127926667378710) (lf 14832279693)) (node (lf 69823350956079) (lf 15301640236) (lf 69823350956079) (lf 69823350956079)) (node (lf 1777753) (lf 126458199326806) (lf 1777753) (lf 1777753)) (node (lf 66528440295481) (lf 882808887701962812) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 88859811120682653817520134) (lf 1135006071204577332) (lf 7305793446681575456800) (lf 88859811120682653817520134)) (node (lf 55531042054213) (lf 7084387492795500675124) (lf 55531042054213) (lf 55531042054213)) (node (lf 843875) (lf 1022408384407977998) (lf 843875) (lf 843875)) (node (lf 3547567) (lf 1044959922884509788) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548899) (lf 3162391) (lf 6936768482219049484300) (lf 548899)) (node (lf 12416524455) (lf 126452763508790) (lf 8191237164420267802660) (lf 12416524455)) (node (lf 127008023060679) (lf 113261777895476) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003056068993060733092) (lf 1130524462279262222) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 11476770955) (lf 3293509) (lf 6936804512115580141582) (lf 11476770955)) (node (lf 93091568025198314593337380) (lf 1135020364855738446) (lf 8191345265104976052286) (lf 93091568025198314593337380)) (node (lf 114912724033677) (lf 9371810782835944980538) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859787) (lf 138002668584986) (lf 1859787) (lf 1859787))) (node (node (lf 12147957909) (lf 3457387) (lf 7969930269934786052116) (lf 12147957909)) (node (lf 94905178124558541550665770) (lf 112155286683692) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 981902380672499858) (lf 8412697194487219961932) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056403) (lf 1044959919260631078) (lf 2056403) (lf 2056403))) (node (node (lf 6375563287) (lf 139647037456428) (lf 936836688792256538) (lf 6375563287)) (node (lf 4362592317) (lf 442414) (lf 4362592317) (lf 4362592317)) (node (lf 104576584825608357357895706) (lf 139653412798566) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056315) (lf 1130511271360757822) (lf 2056315) (lf 2056315)))) (node (node (node (lf 7158066364012550996100) (lf 3260709) (lf 675618011176157198) (lf 7158066364012550996100)) (node (lf 33538124898341) (lf 12482723847) (lf 7305766428382346068006) (lf 33538124898341)) (node (lf 7047028805) (lf 138550545711156) (lf 7047028805) (lf 7047028805)) (node (lf 9076843046387410583718) (lf 1022424877485293588) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81605370723237347941498886) (lf 3244369) (lf 8191237152325639897102) (lf 81605370723237347941498886)) (node (lf 9002857884217955877012) (lf 981902375571374166) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 61028331806791) (lf 117660227125306) (lf 61028331806791) (lf 61028331806791)) (node (lf 16980484325) (lf 1022421579755667488) (lf 16980484325) (lf 16980484325))) (node (node (lf 5972893719) (lf 3219847) (lf 6936696430122569564182) (lf 5972893719)) (node (lf 68723839311931) (lf 138546787041324) (lf 68723839311931) (lf 68723839311931)) (node (lf 52232775721031) (lf 119860592590926) (lf 52232775721031) (lf 52232775721031)) (node (lf 7852433461) (lf 1130524464560963632) (lf 7852433461) (lf 7852433461))) (node (node (lf 87650737709102135901454371) (lf 125353251864622) (lf 990896377800671258) (lf 87650737709102135901454371)) (node (lf 106115691421873) (lf 1144019866924613678) (lf 106115691421873) (lf 106115691421873)) (node (lf 139103053766861) (lf 1022399588180606988) (lf 139103053766861) (lf 139103053766861)) (node (lf 1139548161054703804) (lf 1130524465903140932) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1368199) (lf 3522863) (lf 846754799297970190) (lf 1368199)) (node (lf 91277957943850287122169870) (lf 981890280943468608) (lf 8560136023695180660784) (lf 91277957943850287122169870)) (node (lf 5302231115) (lf 12885426230) (lf 5302231115) (lf 5302231115)) (node (lf 136904835915977) (lf 1130494776001740822) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5436219409) (lf 3211609) (lf 7969669061156398088212) (lf 5436219409)) (node (lf 93696104730989123407757334) (lf 16644087928) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122609439694991) (lf 9298194943326812946490) (lf 122609439694991) (lf 122609439694991)) (node (lf 16040927409) (lf 1022418281489170468) (lf 16040927409) (lf 16040927409))) (node (node (lf 14564139161) (lf 3277185) (lf 8560036930209727168534) (lf 14564139161)) (node (lf 16980123837) (lf 112155823800364) (lf 16980123837) (lf 16980123837)) (node (lf 122609976631495) (lf 16643981396) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986798679) (lf 972878681226281016) (lf 7986798679) (lf 7986798679))) (node (node (lf 125906229469349) (lf 98961684070407) (lf 6936804522011184791584) (lf 125906229469349)) (node (lf 97322144410151951708749891) (lf 16643981358) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 122610245099727) (lf 1022438071088152588) (lf 122610245099727) (lf 122610245099727)) (node (lf 8523817025) (lf 1130525566220091472) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 1187973) (lf 3326265) (lf 7674566188674247294990) (lf 1187973)) (node (lf 3959857203) (lf 13690830855) (lf 8117423179721670639676) (lf 3959857203)) (node (lf 51132458688581) (lf 1135026961187029046) (lf 51132458688581) (lf 51132458688581)) (node (lf 1007727) (lf 1022435872735952918) (lf 1007727) (lf 1007727))) (node (node (lf 1812127763) (lf 3457381) (lf 7010510426915794632724) (lf 1812127763)) (node (lf 106115288703129) (lf 1144039658604183652) (lf 106115288703129) (lf 106115288703129)) (node (lf 14027448525) (lf 119859653066816) (lf 14027448525) (lf 14027448525)) (node (lf 974899) (lf 1022413883576811558) (lf 974899) (lf 974899))) (node (node (lf 120957017686156) (lf 112159246352428) (lf 8117423158830949711894) (lf 120957017686156)) (node (lf 69823216705591) (lf 17046683692) (lf 69823216705591) (lf 69823216705591)) (node (lf 103972048106303450790821912) (lf 8486529212276024311894) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8120901689) (lf 1022425979681292348) (lf 8120901689) (lf 8120901689))) (node (node (lf 1035920284480454790) (lf 102263641554998) (lf 8191345248612301635616) (lf 1035920284480454790)) (node (lf 97926681115941660810297348) (lf 8043618184630142189620) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892579) (lf 1022418280012775438) (lf 1892579) (lf 1892579)) (node (lf 3227913) (lf 6124958620587021942796) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335429) (lf 3408159) (lf 8191237151226128269324) (lf 1335429)) (node (lf 15637749925) (lf 138547391594550) (lf 6936768496512700645414) (lf 15637749925)) (node (lf 7896134315035445444742) (lf 12080283700) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731273252903) (lf 1022399588717477908) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 909820592747806859) (lf 3227975) (lf 7231970431693979353102) (lf 909820592747806859)) (node (lf 101716973740197) (lf 119855827861588) (lf 8117504248913009967172) (lf 101716973740197)) (node (lf 121509793800333) (lf 112162668904506) (lf 121509793800333) (lf 121509793800333)) (node (lf 1663147) (lf 138003608223770) (lf 1663147) (lf 1663147))) (node (node (lf 5838921751) (lf 3359091) (lf 792716001010728982) (lf 5838921751)) (node (lf 94905178124557991190806554) (lf 139646432821292) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 51132995625029) (lf 126457528238156) (lf 51132995625029) (lf 51132995625029)) (node (lf 1728691) (lf 846773493613166640) (lf 1728691) (lf 1728691))) (node (node (lf 4228046863) (lf 102263507337262) (lf 747687700647411738) (lf 4228046863)) (node (lf 35738222010417) (lf 981886979388424238) (lf 35738222010417) (lf 35738222010417)) (node (lf 122610379350219) (lf 9150621013826612281444) (lf 122610379350219) (lf 122610379350219)) (node (lf 1007675) (lf 1022435875420307518) (lf 1007675) (lf 1007675)))) (node (node (node (lf 303109) (lf 3227943) (lf 6493929531958414721038) (lf 303109)) (node (lf 33538393350157) (lf 1035930177937129530) (lf 8560145025396877279270) (lf 33538393350157)) (node (lf 13490512069) (lf 9371972909123995729972) (lf 13490512069) (lf 13490512069)) (node (lf 57731273498697) (lf 1130517865612050452) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 113259362508934) (lf 3375445) (lf 8191327224318187470862) (lf 113259362508934)) (node (lf 31339772796951) (lf 1144031962157006934) (lf 31339772796951) (lf 31339772796951)) (node (lf 43435743043599) (lf 119859250413626) (lf 43435743043599) (lf 43435743043599)) (node (lf 8523735143) (lf 1022425977802244128) (lf 8523735143) (lf 8523735143))) (node (node (lf 3825475609) (lf 3441021) (lf 7674566193072293806102) (lf 3825475609)) (node (lf 35738221977645) (lf 102260219002924) (lf 35738221977645) (lf 35738221977645)) (node (lf 103367511432038939215151174) (lf 136353267253326) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980549861) (lf 846777891659677752) (lf 16980549861) (lf 16980549861))) (node (node (lf 11476983971) (lf 136348502523950) (lf 999913472794427418) (lf 11476983971)) (node (lf 106115691323553) (lf 1026932871938015278) (lf 106115691323553) (lf 106115691323553)) (node (lf 138553297944780) (lf 1022408384273760268) (lf 138553297944780) (lf 138553297944780)) (node (lf 2089087) (lf 1022431477910601798) (lf 2089087) (lf 2089087)))) (node (node (node (lf 204817) (lf 3375413) (lf 936826793187557390) (lf 204817)) (node (lf 26941189365801) (lf 1026926277217255488) (lf 7969840217733447778360) (lf 26941189365801)) (node (lf 6107521035) (lf 981896874993221686) (lf 6107521035) (lf 6107521035)) (node (lf 15638241449) (lf 846759199962005526) (lf 15638241449) (lf 15638241449))) (node (node (lf 14026940559) (lf 3342681) (lf 747678904554307604) (lf 14026940559)) (node (lf 31339772813353) (lf 16912523388) (lf 31339772813353) (lf 31339772813353)) (node (lf 8191291231262545068174) (lf 112163071557696) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15638077617) (lf 1022421580024102948) (lf 15638077617) (lf 15638077617))) (node (node (lf 50031738707979) (lf 112159112134663) (lf 6936804516513626652694) (lf 50031738707979)) (node (lf 35738356244535) (lf 1135020364117164076) (lf 35738356244535) (lf 35738356244535)) (node (lf 135804653068439) (lf 1144039658134208596) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712130791) (lf 1022438074040942648) (lf 16712130791) (lf 16712130791))) (node (node (lf 1026919682161262724) (lf 12080685108) (lf 7010609512704666730528) (lf 1026919682161262724)) (node (lf 13624729795) (lf 1144050653250650158) (lf 13624729795) (lf 13624729795)) (node (lf 1144036915530088654) (lf 1022398488803180558) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3162371) (lf 1130524467245318232) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1253521) (lf 3473723) (lf 6125057700878335901710) (lf 1253521)) (node (lf 12550840499) (lf 1135019265209892940) (lf 8191291220809935880252) (lf 12550840499)) (node (lf 59928820162629) (lf 16912449590) (lf 59928820162629) (lf 59928820162629)) (node (lf 811051) (lf 1130525562327777302) (lf 811051) (lf 811051))) (node (node (lf 12013723795) (lf 3408231) (lf 7674674278363839266836) (lf 12013723795)) (node (lf 136902151184553) (lf 1135033558861054054) (lf 136902151184553) (lf 136902151184553)) (node (lf 14027432137) (lf 138551351017536) (lf 14027432137) (lf 14027432137)) (node (lf 679987) (lf 1130506871703568422) (lf 679987) (lf 679987))) (node (node (lf 2214813719) (lf 360453) (lf 7969876227838769135638) (lf 2214813719)) (node (lf 4228309039) (lf 1144050653250650156) (lf 4228309039) (lf 4228309039)) (node (lf 136903762043033) (lf 136354072559706) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905775456441) (lf 1130517868296405052) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2751782949) (lf 113258623778870) (lf 7231871364596804927524) (lf 2751782949)) (node (lf 8412634141899923931268) (lf 9297996781644673400884) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731139018789) (lf 1130506870092955662) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178765) (lf 6124994649384040972300) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 155655) (lf 3211535) (lf 6125057699778824273932) (lf 155655)) (node (lf 3825541157) (lf 119855693643830) (lf 7305739405685070168100) (lf 3825541157)) (node (lf 47834058006599) (lf 105565196386356) (lf 47834058006599) (lf 47834058006599)) (node (lf 134705812644037) (lf 1130512367651176462) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1646761) (lf 3473729) (lf 8191093037137563779086) (lf 1646761)) (node (lf 837768498751226002) (lf 1144026464598868044) (lf 7969885257028256448574) (lf 837768498751226002)) (node (lf 100344827939107644646129676) (lf 1135033558256894006) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2056429) (lf 124806381305882) (lf 2056429) (lf 2056429))) (node (node (lf 46732801155093) (lf 3211625) (lf 7231979442191768993812) (lf 46732801155093)) (node (lf 1116994424494424216) (lf 1135043454599921784) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 6107603027) (lf 113263388508236) (lf 6107603027) (lf 6107603027)) (node (lf 2007251) (lf 1130512369261789222) (lf 2007251) (lf 2007251))) (node (node (lf 4228128791) (lf 125353386082348) (lf 747685501624123418) (lf 4228128791)) (node (lf 12886466746) (lf 963869282075574318) (lf 12886466746) (lf 12886466746)) (node (lf 1117012018962432152) (lf 9372081016405773746266) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 136904835801273) (lf 1022438074309378108) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1597575) (lf 3277089) (lf 5903624714399380570126) (lf 1597575)) (node (lf 3154485291) (lf 864793392096739386) (lf 8117396146029278461990) (lf 3154485291)) (node (lf 1646665) (lf 9298122882434240004148) (lf 1646665) (lf 1646665)) (node (lf 135805324288199) (lf 1022413882368851988) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 13758472331) (lf 3457357) (lf 7674701296663068655630) (lf 13758472331)) (node (lf 101716973625493) (lf 125353251864660) (lf 8191327260602071187536) (lf 101716973625493)) (node (lf 8707800064226900869260) (lf 113262180548666) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315693613) (lf 1022413883174158368) (lf 7315693613) (lf 7315693613))) (node (node (lf 963853893275631750) (lf 3539315) (lf 891795194289274902) (lf 963853893275631750)) (node (lf 1126004373065261234) (lf 927840484519739436) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 48933972254741) (lf 9371981929517390020684) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121131093) (lf 1022424879364341808) (lf 8121131093) (lf 8121131093))) (node (node (lf 10551960982613441822734) (lf 112159246352430) (lf 990888681219162138) (lf 10551960982613441822734)) (node (lf 4362575905) (lf 1144016568389681198) (lf 4362575905) (lf 4362575905)) (node (lf 1126020867820241098) (lf 9372081023002843512934) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2072701) (lf 1044959920871243838) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1613957) (lf 3457325) (lf 7305586271203111387150) (lf 1613957)) (node (lf 90673421238057828838834188) (lf 1144016568994218042) (lf 7010609521500759752752) (lf 90673421238057828838834188)) (node (lf 14564270277) (lf 927843783054671926) (lf 14564270277) (lf 14564270277)) (node (lf 13282196222757367775272) (lf 124804636295190) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 3288473615) (lf 3359063) (lf 6124994653782087483412) (lf 3288473615)) (node (lf 65424767508519) (lf 1135026961925505114) (lf 65424767508519) (lf 65424767508519)) (node (lf 122609573945547) (lf 126456320278586) (lf 122609573945547) (lf 122609573945547)) (node (lf 7449731119) (lf 1130522264463933472) (lf 7449731119) (lf 7449731119))) (node (node (lf 12416393367) (lf 3383707) (lf 6936714444521079078934) (lf 12416393367)) (node (lf 12953559227) (lf 1116994970222805036) (lf 12953559227) (lf 12953559227)) (node (lf 119311441748119) (lf 14362001492) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523817079) (lf 1130507972423172152) (lf 8523817079) (lf 8523817079))) (node (node (lf 55528894308389) (lf 98964972421172) (lf 6936714450018637217824) (lf 55528894308389)) (node (lf 869299194305118384) (lf 138546787287086) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 69825364451407) (lf 1022421578413490188) (lf 69825364451407) (lf 69825364451407)) (node (lf 1148555360443678942) (lf 1130524466037358662) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 598057) (lf 3424567) (lf 6125039686479826386958) (lf 598057)) (node (lf 11215908654132681310224) (lf 1135012668274344000) (lf 8117423177522647384120) (lf 11215908654132681310224)) (node (lf 13893198019) (lf 688182) (lf 13893198019) (lf 13893198019)) (node (lf 9150634525732254580904) (lf 1130507970141470742) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14027071633) (lf 3490139) (lf 8191075026037589147668) (lf 14027071633)) (node (lf 66524816023605) (lf 17046683655) (lf 66524816023605) (lf 66524816023605)) (node (lf 1712209) (lf 8486430120989594075200) (lf 1712209) (lf 1712209)) (node (lf 130857454665904) (lf 1022431475628900388) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 14832377997) (lf 98965106622508) (lf 7010609507207108591638) (lf 14832377997)) (node (lf 4362592311) (lf 14630469676) (lf 4362592311) (lf 4362592311)) (node (lf 9076770979996205891734) (lf 119861129461846) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1144050661371723990) (lf 1022421581634715708) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 30239724199971) (lf 1035926879268028468) (lf 7969849211738563002400) (lf 30239724199971)) (node (lf 55530505150531) (lf 12080037940) (lf 55530505150531) (lf 55530505150531)) (node (lf 1144036915530088654) (lf 1022405085873045518) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3416479) (lf 999920070199853148) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548875) (lf 3277077) (lf 8191093036038052151308) (lf 548875)) (node (lf 7046897705) (lf 1105974) (lf 8191201135623248773156) (lf 7046897705)) (node (lf 98531217785703672605851654) (lf 9298077846437966217268) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074085041039229124) (lf 1022435872199081998) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1812045835) (lf 3195205) (lf 6936768483318561112078) (lf 1812045835)) (node (lf 31339638464533) (lf 13825531982) (lf 8191291221909447508030) (lf 31339638464533)) (node (lf 121509793849485) (lf 105565599039546) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056431) (lf 124807320944666) (lf 2056431) (lf 2056431))) (node (node (lf 10182981059645284720644) (lf 3359083) (lf 8560145015501272629268) (lf 10182981059645284720644)) (node (lf 34638710399003) (lf 1144052852877934716) (lf 34638710399003) (lf 34638710399003)) (node (lf 14430134419) (lf 13690896460) (lf 14430134419) (lf 14430134419)) (node (lf 2023635) (lf 1130522264866586662) (lf 2023635) (lf 2023635))) (node (node (lf 6375858209) (lf 138547391594540) (lf 855771894291628058) (lf 6375858209)) (node (lf 17047224511) (lf 102258474139694) (lf 17047224511) (lf 17047224511)) (node (lf 52233044189211) (lf 139653278580836) (lf 52233044189211) (lf 52233044189211)) (node (lf 9187586568371679461560) (lf 1044959920737026108) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1335443) (lf 3424547) (lf 7969660050658608447502) (lf 1335443)) (node (lf 12550758563) (lf 963872583899070522) (lf 8191201136722760400934) (lf 12550758563)) (node (lf 7047028807) (lf 125356405981236) (lf 7047028807) (lf 7047028807)) (node (lf 9076870068535266394310) (lf 1130506870495608852) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 3154255887) (lf 3490127) (lf 7674728318260832927758) (lf 3154255887)) (node (lf 9002857885867424759972) (lf 138547391594580) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1695823) (lf 1026922976333430842) (lf 1695823) (lf 1695823)) (node (lf 1941733) (lf 846764697520144416) (lf 1941733) (lf 1941733))) (node (node (lf 1677910037) (lf 3424633) (lf 6125039690877872898070) (lf 1677910037)) (node (lf 1548349) (lf 1144013269854748716) (lf 1548349) (lf 1548349)) (node (lf 102762974726248130400632852) (lf 1135020364117213262) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389566517) (lf 1022435874480783408) (lf 8389566517) (lf 8389566517))) (node (node (lf 12953329809) (lf 117656804573230) (lf 999902477677985818) (lf 12953329809)) (node (lf 4362477601) (lf 1035933474257109038) (lf 4362477601) (lf 4362477601)) (node (lf 68725718605909) (lf 1022395190134030348) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389369917) (lf 1022435875822960708) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 581639) (lf 3440943) (lf 720654007852548110) (lf 581639)) (node (lf 34637904994319) (lf 105562042433600) (lf 7969840213335401267248) (lf 34637904994319)) (node (lf 15638143177) (lf 1026922976333217846) (lf 15638143177) (lf 15638143177)) (node (lf 16712016103) (lf 1022407285433204758) (lf 16712016103) (lf 16712016103))) (node (node (lf 5435957261) (lf 3490135) (lf 7231799298206673846292) (lf 5435957261)) (node (lf 65425170161703) (lf 15436128358) (lf 65425170161703) (lf 65425170161703)) (node (lf 114912858267791) (lf 9150611983537613340730) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114718439) (lf 1130525562998865952) (lf 17114718439) (lf 17114718439))) (node (node (lf 14563877013) (lf 3506559) (lf 7674593214670058078230) (lf 14563877013)) (node (lf 16980091067) (lf 12885426220) (lf 16980091067) (lf 16980091067)) (node (lf 135804250415303) (lf 1135026961187029076) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800679) (lf 1130512370469748792) (lf 8523800679) (lf 8523800679))) (node (node (lf 88255274414891845003001860) (lf 864790093427638324) (lf 6936768493214165762080) (lf 88255274414891845003001860)) (node (lf 869298094524989600) (lf 1026940568519524398) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 6376054863) (lf 1130512367516958732) (lf 6376054863) (lf 6376054863)) (node (lf 9408965512754617893054) (lf 1022435876628267088) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1253511) (lf 3227961) (lf 7010483402019495477262) (lf 1253511)) (node (lf 105564995911824) (lf 112159246417996) (lf 7305766440476973973564) (lf 105564995911824)) (node (lf 14698504331) (lf 14362001462) (lf 14698504331) (lf 14698504331)) (node (lf 893003) (lf 1022431474689376278) (lf 893003) (lf 893003))) (node (node (lf 1812111379) (lf 3375461) (lf 8560027921910960783380) (lf 1812111379)) (node (lf 94300641436780481776779288) (lf 1117018060839911524) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 1513254010252525584) (lf 1116998268757901376) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 958515) (lf 1022439172210409508) (lf 958515) (lf 958515))) (node (node (lf 14832607381) (lf 105562042269740) (lf 7231979443291280621590) (lf 14832607381)) (node (lf 8523358271) (lf 15435874348) (lf 8523358271) (lf 8523358271)) (node (lf 66526426882133) (lf 136353804124246) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121131065) (lf 1022424880169648188) (lf 8121131065) (lf 8121131065))) (node (node (lf 88859811120685952419553286) (lf 1144013270325116980) (lf 7674728328156437577760) (lf 88859811120685952419553286)) (node (lf 55531042086981) (lf 7527109350565335220276) (lf 55531042086981) (lf 55531042086981)) (node (lf 811075) (lf 1130494775464869902) (lf 811075) (lf 811075)) (node (lf 3383707) (lf 1044959923018727518) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211543) (lf 8191147079233580695564) (lf 77978150488493595035746308)) (node (lf 15637749927) (lf 126452897726518) (lf 8191246171619522560036) (lf 15637749927)) (node (lf 118211393151171) (lf 9298086853637220974644) (lf 118211393151171) (lf 118211393151171)) (node (lf 9003074083391570215076) (lf 1022439170734014478) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 13624254603) (lf 3342661) (lf 7010591488410552565774) (lf 13624254603)) (node (lf 93091568025198314593337364) (lf 1144027564110495822) (lf 7674737355146901635140) (lf 93091568025198314593337364)) (node (lf 130306960662733) (lf 7600977394952135344186) (lf 130306960662733) (lf 130306960662733)) (node (lf 1859755) (lf 124809065988122) (lf 1859755) (lf 1859755))) (node (node (lf 810731505810817156) (lf 3539307) (lf 8191291198819703324692) (lf 810731505810817156)) (node (lf 94905178124558541550665754) (lf 5637521452) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133264076883) (lf 8486484170782192386124) (lf 51133264076883) (lf 51133264076883)) (node (lf 2056371) (lf 828759095103651888) (lf 2056371) (lf 2056371))) (node (node (lf 4228079631) (lf 98964972404782) (lf 972865486348091418) (lf 4228079631)) (node (lf 35738356228145) (lf 138546787041326) (lf 35738356228145) (lf 35738356228145)) (node (lf 104576584816600607743361050) (lf 138555109113976) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1024123) (lf 1022431477373730878) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1089541) (lf 3309861) (lf 5903633721598635327502) (lf 1089541)) (node (lf 24741897609229) (lf 12483354682) (lf 7674701309857208188966) (lf 24741897609229)) (node (lf 5973352521) (lf 139650057355316) (lf 5973352521) (lf 5973352521)) (node (lf 9076870067985174806694) (lf 1130511268542185492) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 79174434898054) (lf 3260753) (lf 8191246159524894654478) (lf 79174434898054)) (node (lf 9002857885867424645268) (lf 14362402902) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 44535523106831) (lf 8412679170193105797178) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906676941) (lf 1130507970812559392) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214797333) (lf 3375485) (lf 7010483406417541988374) (lf 2214797333)) (node (lf 33539064504365) (lf 139646432886828) (lf 33539064504365) (lf 33539064504365)) (node (lf 52232775720983) (lf 9298140911126400680014) (lf 52232775720983) (lf 52232775720983)) (node (lf 16980582645) (lf 1022439173015715888) (lf 16980582645) (lf 16980582645))) (node (node (lf 11208532131) (lf 125353386082350) (lf 999903577189629978) (lf 11208532131)) (node (lf 106115691421857) (lf 927853678659469358) (lf 106115691421857) (lf 106115691421857)) (node (lf 14832853197) (lf 124803965206540) (lf 14832853197) (lf 14832853197)) (node (lf 1139548161054572732) (lf 1022439174357893188) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1630343) (lf 3211569) (lf 855761998686928910) (lf 1630343)) (node (lf 91277957943850287122137102) (lf 12885991488) (lf 8191345257408394657840) (lf 91277957943850287122137102)) (node (lf 6107537483) (lf 1135012667535654966) (lf 6107537483) (lf 6107537483)) (node (lf 136904835915945) (lf 1022413882503069718) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9731956877) (lf 3227993) (lf 8117243013746342936596) (lf 9731956877)) (node (lf 93696104730988573316399126) (lf 16643981319) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122609439662223) (lf 9298276008120105762874) (lf 122609439662223) (lf 122609439662223)) (node (lf 16040730801) (lf 846766896543399972) (lf 16040730801) (lf 16040730801))) (node (node (lf 7969822190145161576596) (lf 3309953) (lf 6936768487716607623190) (lf 7969822190145161576596)) (node (lf 16980091061) (lf 13690830892) (lf 16980091061) (lf 16980091061)) (node (lf 118211661586583) (lf 16912449620) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986798647) (lf 1022435875017654328) (lf 7986798647) (lf 7986798647))) (node (node (lf 810740302977712260) (lf 98965106884660) (lf 7969822190140798730272) (lf 810740302977712260)) (node (lf 13356277955) (lf 16912449582) (lf 13356277955) (lf 13356277955)) (node (lf 140202699612375) (lf 1022439170599796748) (lf 140202699612375) (lf 140202699612375)) (node (lf 8389599297) (lf 1044959922079203408) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 1253509) (lf 3359035) (lf 7969714093854136991758) (lf 1253509)) (node (lf 3959873587) (lf 13691314252) (lf 8191210156016643063868) (lf 3959873587)) (node (lf 42336231399437) (lf 15301640246) (lf 42336231399437) (lf 42336231399437)) (node (lf 909387) (lf 1022438071759241238) (lf 909387) (lf 909387))) (node (node (lf 10134659219) (lf 3506533) (lf 6936768486617095995412) (lf 10134659219)) (node (lf 136902151184565) (lf 1144039658738401380) (lf 136902151184565) (lf 136902151184565)) (node (lf 114912858316945) (lf 125357211287616) (lf 114912858316945) (lf 114912858316945)) (node (lf 1007667) (lf 1022418281623388198) (lf 1007667) (lf 1007667))) (node (node (lf 120958896832660) (lf 8926167084) (lf 8191210135125922136086) (lf 120958896832660)) (node (lf 4228341807) (lf 1144039658134208556) (lf 4228341807) (lf 4228341807)) (node (lf 12691900403601495359512) (lf 9372081014206750490710) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 66527500640313) (lf 1130512370738184252) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 126455112851590) (lf 105562042269750) (lf 6789149506826970382372) (lf 126455112851590)) (node (lf 97926681115943860034904068) (lf 102266661453876) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1859779) (lf 1130504671069667342) (lf 1859779) (lf 1859779)) (node (lf 3260681) (lf 7231763265011608305676) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1597573) (lf 3522847) (lf 8191291194421656813580) (lf 1597573)) (node (lf 12416589993) (lf 138547525812278) (lf 7010555472807673069606) (lf 12416589993)) (node (lf 8486430125394151096454) (lf 1026919677798547508) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563847118798918) (lf 1022405086275698708) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1155085) (lf 3260743) (lf 7969840194643703595022) (lf 1155085)) (node (lf 101716973740181) (lf 688133) (lf 8191291225207982391364) (lf 101716973740181)) (node (lf 130305886822541) (lf 8412634134196832010298) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023323630321834) (lf 127558583386138) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 84023517546404981246148614) (lf 3391859) (lf 828744798566563862) (lf 84023517546404981246148614)) (node (lf 105016045559987) (lf 98959670804524) (lf 105016045559987) (lf 105016045559987)) (node (lf 51132995624981) (lf 136353133035596) (lf 51132995624981) (lf 51132995624981)) (node (lf 9224480056518695862450) (lf 1022420481317765168) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6375530511) (lf 102263641554990) (lf 828753594659684378) (lf 6375530511)) (node (lf 35738222010401) (lf 12482723886) (lf 35738222010401) (lf 35738222010401)) (node (lf 122610245066955) (lf 9298194966416557129828) (lf 122610245066955) (lf 122610245066955)) (node (lf 2072827) (lf 1130522266477199422) (lf 2072827) (lf 2072827)))) (node (node (node (lf 565253) (lf 3309863) (lf 6789077437138304417806) (lf 565253)) (node (lf 33538124849165) (lf 1116994971095728186) (lf 8117450189224807006246) (lf 33538124849165)) (node (lf 14027399367) (lf 9298194940028278063156) (lf 14027399367) (lf 14027399367)) (node (lf 66527500738633) (lf 1022435872601735188) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 113259295359110) (lf 3391829) (lf 8191345238716696985614) (lf 113259295359110)) (node (lf 34638441930791) (lf 14630838362) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232104501263) (lf 8412697184591615311930) (lf 52232104501263) (lf 52232104501263)) (node (lf 7449927759) (lf 1130512368859136032) (lf 7449927759) (lf 7449927759))) (node (node (lf 5972959257) (lf 3473789) (lf 7969714098252183502870) (lf 5972959257)) (node (lf 68723839311925) (lf 963872580610506796) (lf 68723839311925) (lf 68723839311925)) (node (lf 103367511432038939215151126) (lf 138552290541646) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549813) (lf 1022420481854636088) (lf 16980549813) (lf 16980549813))) (node (node (lf 12013887651) (lf 138547391594542) (lf 990910671452045338) (lf 12013887651)) (node (lf 106115557171377) (lf 1135019264605519918) (lf 106115557171377) (lf 106115557171377)) (node (lf 1826911) (lf 1022413881831981068) (lf 1826911) (lf 1826911)) (node (lf 8523604031) (lf 1130517868967493702) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 335889) (lf 3424565) (lf 972855590743392270) (lf 335889)) (node (lf 35737416622125) (lf 1035933476337795136) (lf 8191201146618365050936) (lf 35737416622125)) (node (lf 13893214411) (lf 13690830902) (lf 13893214411) (lf 13893214411)) (node (lf 136904835899593) (lf 1022420479572934678) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10805715085) (lf 3359067) (lf 828743699054936084) (lf 10805715085)) (node (lf 31339772813337) (lf 16912449543) (lf 31339772813337) (lf 31339772813337)) (node (lf 8781587041621250719886) (lf 9150503900445091135552) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 130857723298000) (lf 1130507971080994852) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10805747853) (lf 136348368306183) (lf 7010591492808599076886) (lf 10805747853)) (node (lf 35738356244527) (lf 117653516222508) (lf 35738356244527) (lf 35738356244527)) (node (lf 135804116066455) (lf 1135033558256894036) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130775) (lf 1130524465097834552) (lf 16712130775) (lf 16712130775))) (node (node (lf 1026919682362613892) (lf 12080021511) (lf 8117414157129253093408) (lf 1026919682362613892)) (node (lf 14161600707) (lf 1144052852273938478) (lf 14161600707) (lf 14161600707)) (node (lf 122610177982670) (lf 1022399588314824718) (lf 122610177982670) (lf 122610177982670)) (node (lf 3195139) (lf 999917871176597592) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1384593) (lf 3506491) (lf 6789140487533087719438) (lf 1384593)) (node (lf 12148170915) (lf 1135019265344110668) (lf 8191327249606954909756) (lf 12148170915)) (node (lf 44535388872717) (lf 17046683702) (lf 44535388872717) (lf 44535388872717)) (node (lf 614443) (lf 1044959918186889238) (lf 614443) (lf 614443))) (node (node (lf 14161207443) (lf 3424615) (lf 7969822183543728963604) (lf 14161207443)) (node (lf 136902151184537) (lf 1135033558995271782) (lf 136902151184537) (lf 136902151184537)) (node (lf 14027432081) (lf 139650862661696) (lf 14027432081) (lf 14027432081)) (node (lf 111830139851395718072385586) (lf 1022421580158320678) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214813711) (lf 1089580) (lf 8117450180428713984022) (lf 2214813711)) (node (lf 69823216672815) (lf 1144052852273938476) (lf 69823216672815) (lf 69823216672815)) (node (lf 136354006221000) (lf 138553095848026) (lf 136354006221000) (lf 136354006221000)) (node (lf 136905775325369) (lf 972880880249536572) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3288670247) (lf 113258757996598) (lf 6936768495413189017636) (lf 3288670247)) (node (lf 1026930679425286276) (lf 9371783757939645825076) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 107598678076773038304280644) (lf 1130507969604599822) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195149) (lf 7010438364923710062604) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 548871) (lf 3178773) (lf 6936714439023520940044) (lf 548871)) (node (lf 7046766629) (lf 442373) (lf 7010609514903689986084) (lf 7046766629)) (node (lf 56630687899719) (lf 8412580087702768582708) (lf 56630687899719) (lf 56630687899719)) (node (lf 134705812644005) (lf 1022431474152505358) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 7379454317793767374980) (lf 3547567) (lf 6789149494732342476814) (lf 7379454317793767374980)) (node (lf 1482805) (lf 113258758045774) (lf 8191246185913173721150) (lf 1482805)) (node (lf 100344827939109294114897932) (lf 1144050653250650166) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941707) (lf 101161713991706) (lf 1941707) (lf 1941707))) (node (node (lf 10182836929063844724740) (lf 3260777) (lf 7305766418486741418004) (lf 10182836929063844724740)) (node (lf 1116998273120665752) (lf 1144050653720461432) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 6107619411) (lf 8486430127586663841868) (lf 6107619411) (lf 6107619411)) (node (lf 2007219) (lf 1022431475763118118) (lf 2007219) (lf 2007219))) (node (node (lf 6375612439) (lf 126452763508780) (lf 792721498568917018) (lf 6375612439)) (node (lf 139650863194298) (lf 12080021550) (lf 139650863194298) (lf 139650863194298)) (node (lf 136354006106264) (lf 126459138850916) (lf 136354006106264) (lf 136354006106264)) (node (lf 1121531563521933528) (lf 999902478013808700) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1204363) (lf 3293473) (lf 6051198666989325418510) (lf 1204363)) (node (lf 3020251171) (lf 918836587491065914) (lf 7010609516003201613862) (lf 3020251171)) (node (lf 4899528773) (lf 119858847760436) (lf 4899528773) (lf 4899528773)) (node (lf 135805324288167) (lf 1022418280415428628) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 13758505101) (lf 3490125) (lf 7969849201842958352398) (lf 13758505101)) (node (lf 134702591025317) (lf 126452763508820) (lf 8191345275000580702288) (lf 134702591025317)) (node (lf 8707854109071898132620) (lf 9150512904345811009594) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389501005) (lf 828750299010629664) (lf 8389501005) (lf 8389501005))) (node (node (lf 117657945956486) (lf 3252619) (lf 936831191234068502) (lf 117657945956486)) (node (lf 1126004373065261226) (lf 12080021548) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 64327403610133) (lf 9372062994310682837068) (lf 64327403610133) (lf 64327403610133)) (node (lf 8121131061) (lf 1022425978875985968) (lf 8121131061) (lf 8121131061))) (node (node (lf 1318945) (lf 113258757996590) (lf 846777889042399258) (lf 1318945)) (node (lf 35737953509409) (lf 927847081589604398) (lf 35737953509409) (lf 35737953509409)) (node (lf 1126021967331868874) (lf 9372081032898448162936) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8389566525) (lf 1022425980218163268) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 122887) (lf 3522861) (lf 7674521152677973508110) (lf 122887)) (node (lf 90673421238059478307602444) (lf 918839886025949248) (lf 7231970450385677025328) (lf 90673421238059478307602444)) (node (lf 15638012101) (lf 102260219002934) (lf 15638012101) (lf 15638012101)) (node (lf 13282196222757233557544) (lf 137998775828502) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 5435957263) (lf 3408215) (lf 6789077440436839301140) (lf 5435957263)) (node (lf 34638307680295) (lf 1144034161180262490) (lf 34638307680295) (lf 34638307680295)) (node (lf 114912858300559) (lf 136351925076026) (lf 114912858300559) (lf 114912858300559)) (node (lf 1958119) (lf 1022438072430329888) (lf 1958119) (lf 1958119))) (node (node (lf 14563877015) (lf 3408255) (lf 6789149499130388987926) (lf 14563877015)) (node (lf 139101174472891) (lf 1135009369000722476) (lf 139101174472891) (lf 139101174472891)) (node (lf 122610110881991) (lf 1026938369496236116) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147495) (lf 1022424879901212728) (lf 8121147495) (lf 8121147495))) (node (node (lf 55528894341157) (lf 98965106638900) (lf 6789149504627947126816) (lf 55528894341157)) (node (lf 869299194305118368) (lf 14362001454) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 6376087631) (lf 1130507969470382092) (lf 6376087631) (lf 6376087631)) (node (lf 1148555360443678910) (lf 1022439174492110918) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 79791760605869320014184452) (lf 3473719) (lf 6493974567954688507918) (lf 79791760605869320014184452)) (node (lf 11215908654132547092496) (lf 1144019867394883648) (lf 8117450199120411656248) (lf 11215908654132547092496)) (node (lf 14698537163) (lf 126450682986550) (lf 14698537163) (lf 14698537163)) (node (lf 909421) (lf 1022424877619511318) (lf 909421) (lf 909421))) (node (node (lf 14027202705) (lf 3539291) (lf 6789140490831622602772) (lf 14027202705)) (node (lf 66524279119897) (lf 17046757502) (lf 66524279119897) (lf 66524279119897)) (node (lf 1513254010252525640) (lf 9150512907644345892928) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 129757943038128) (lf 1130517866685792292) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 14832607393) (lf 8925921324) (lf 7969840199041750106134) (lf 14832607393)) (node (lf 69823350956087) (lf 1135026961187029036) (lf 69823350956087) (lf 69823350956087)) (node (lf 9076798002144061472918) (lf 9298140915524447191126) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2039929) (lf 855787291548303420) (lf 2039929) (lf 2039929))) (node (node (lf 56628540203047) (lf 1035926879402246196) (lf 8117423164328507850784) (lf 56628540203047)) (node (lf 55531042021443) (lf 1135006070465806388) (lf 55531042021443) (lf 55531042021443)) (node (lf 1859683) (lf 1130491476929937422) (lf 1859683) (lf 1859683)) (node (lf 3482023) (lf 1022439175968505948) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 286739) (lf 3293461) (lf 6936723446222775697420) (lf 286739)) (node (lf 11342766245) (lf 125353251864630) (lf 7231979450987862016036) (lf 11342766245)) (node (lf 98531217821732469624815622) (lf 9371864822732938641460) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041039229092) (lf 1130522263255973902) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1812062219) (lf 3227973) (lf 7010555459613533536270) (lf 1812062219)) (node (lf 33538661720085) (lf 1026933973664432206) (lf 8117540274411494113342) (lf 33538661720085)) (node (lf 121510062301381) (lf 8412580091001303466042) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958091) (lf 138001460477978) (lf 1958091) (lf 1958091))) (node (node (lf 10268876947) (lf 3391851) (lf 7969885233938512265236) (lf 10268876947)) (node (lf 33539064487963) (lf 3624255532) (lf 33539064487963) (lf 33539064487963)) (node (lf 14698569923) (lf 117661435084876) (lf 14698569923) (lf 14698569923)) (node (lf 2023603) (lf 1022438072832983078) (lf 2023603) (lf 2023603))) (node (node (lf 1812127759) (lf 138547525812268) (lf 882793492458504218) (lf 1812127759)) (node (lf 17047216314) (lf 112155286749230) (lf 17047216314) (lf 17047216314)) (node (lf 104576584825608357357961290) (lf 136354877866086) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1121531562716496056) (lf 1130531062436134972) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1597587) (lf 3178789) (lf 8117234003248553295886) (lf 1597587)) (node (lf 12550758539) (lf 12482723845) (lf 8560136018197622521894) (lf 12550758539)) (node (lf 5436416069) (lf 126455917625396) (lf 5436416069) (lf 5436416069)) (node (lf 9076870068535266394278) (lf 1022421578950361108) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5301739535) (lf 3178833) (lf 7969876223440722624526) (lf 5301739535)) (node (lf 9002857885867424759956) (lf 139646903238740) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 44535523139655) (lf 1116994970223018042) (lf 44535523139655) (lf 44535523139655)) (node (lf 2072813) (lf 1022420480244023328) (lf 2072813) (lf 2072813))) (node (node (lf 2214797335) (lf 3449251) (lf 6493974572352735019030) (lf 2214797335)) (node (lf 35738222026805) (lf 102258474139692) (lf 35738222026805) (lf 35738222026805)) (node (lf 102762974726246480931749908) (lf 117661569302606) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7852564565) (lf 1130522265537675312) (lf 7852564565) (lf 7852564565))) (node (node (lf 105563922038928) (lf 1089582) (lf 936853181466918938) (lf 105563922038928)) (node (lf 96716463925156082222497824) (lf 1116998268757737518) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 68725718605901) (lf 1130481581190922252) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852565098911132447113276) (lf 1130522266879852612) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1171591) (lf 3457327) (lf 792711602964217870) (lf 1171591)) (node (lf 34637770711055) (lf 105562176651328) (lf 8117414165925346115632) (lf 34637770711055)) (node (lf 8560262142083443769540) (lf 1135009369000722486) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257865) (lf 1130493676490096662) (lf 15638257865) (lf 15638257865))) (node (node (lf 3288604689) (lf 3539287) (lf 7305586274501646270484) (lf 3288604689)) (node (lf 93696104730989123407855654) (lf 15436144742) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122609573945487) (lf 9298185936127558189114) (lf 122609573945487) (lf 122609573945487)) (node (lf 16040911055) (lf 1044959918857977888) (lf 16040911055) (lf 16040911055))) (node (node (lf 12416458905) (lf 3539327) (lf 8117315072439892623382) (lf 12416458905)) (node (lf 12953559221) (lf 1026926274868150316) (lf 12953559221) (lf 12953559221)) (node (lf 119311441649815) (lf 15301640276) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800663) (lf 1022431476971077688) (lf 8523800663) (lf 8523800663))) (node (node (lf 88255274414894044227608580) (lf 918833288956182580) (lf 8117360113933724549152) (lf 88255274414894044227608580)) (node (lf 4765294659) (lf 1135026961187029038) (lf 4765294659) (lf 4765294659)) (node (lf 8523604055) (lf 1022431474018287628) (lf 8523604055) (lf 8523604055)) (node (lf 8523849849) (lf 1130522267685158992) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 1384583) (lf 3277113) (lf 7231844330904412749838) (lf 1384583)) (node (lf 1466419) (lf 13690830853) (lf 7674701321951836094524) (lf 1466419)) (node (lf 8043708269824413548682) (lf 1135024762163740726) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 892971) (lf 1130517865746268182) (lf 892971) (lf 892971))) (node (node (lf 3422724115) (lf 3391845) (lf 6789149498030877360148) (lf 3422724115)) (node (lf 94300641436780481642561560) (lf 1135032459349426276) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1513254010252492816) (lf 8043744292016778559552) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 974947) (lf 1130525563267301412) (lf 974947) (lf 974947))) (node (node (lf 14832607373) (lf 105562176487468) (lf 7674701301061115166742) (lf 14832607373)) (node (lf 34638576148527) (lf 16643981356) (lf 34638576148527) (lf 34638576148527)) (node (lf 12691760790363645214744) (lf 138552827412566) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 8121032793) (lf 1130511271226540092) (lf 8121032793) (lf 8121032793))) (node (node (lf 92370185240710) (lf 1144013270459334708) (lf 8191237162221244547104) (lf 92370185240710)) (node (lf 97926090784102505085681668) (lf 7600896326860307644468) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 811043) (lf 1022413881966198798) (lf 811043) (lf 811043)) (node (lf 3178761) (lf 5903597691702104670220) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138821) (lf 3277079) (lf 8191201122429109239820) (lf 1138821)) (node (lf 11879653541) (lf 136348368306230) (lf 8191291207615796346916) (lf 11879653541)) (node (lf 127008023044291) (lf 9371873829932193398836) (lf 127008023044291) (lf 127008023044291)) (node (lf 1892455) (lf 1130525561790906382) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 3162439) (lf 7969822180245194080270) (lf 11476787339)) (node (lf 93091568025196665124454420) (lf 117656804573268) (lf 8117459212916736180292) (lf 93091568025196665124454420)) (node (lf 121510062301325) (lf 918836584202731578) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056395) (lf 124809334456346) (lf 2056395) (lf 2056395))) (node (node (lf 1237015) (lf 3285391) (lf 8191345242015231868948) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 119852807602220) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 48933972369477) (lf 9298140910026889052236) (lf 48933972369477) (lf 48933972369477)) (node (lf 1859795) (lf 1022418282294476848) (lf 1859795) (lf 1859795))) (node (node (lf 6375563279) (lf 98965106622510) (lf 990879885126008858) (lf 6375563279)) (node (lf 4362592305) (lf 864793387331960878) (lf 4362592305) (lf 4362592305)) (node (lf 104576584825607806998102042) (lf 139654620758136) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1040507) (lf 1130517868430622782) (lf 1040507) (lf 1040507)))) (node (node (node (lf 106501) (lf 3162407) (lf 6051207674188580175886) (lf 106501)) (node (lf 33538393350181) (lf 1026922978548154426) (lf 7969849215037097885734) (lf 33538393350181)) (node (lf 7047094345) (lf 8486529193584326639668) (lf 7047094345) (lf 7047094345)) (node (lf 1908841) (lf 1022425976996937748) (lf 1908841) (lf 1908841))) (node (node (lf 927820697673220230) (lf 3293521) (lf 8191291195521168441358) (lf 927820697673220230)) (node (lf 34638441930803) (lf 1035945571099918422) (lf 34638441930803) (lf 34638441930803)) (node (lf 61029271347279) (lf 9150548933142830039098) (lf 61029271347279) (lf 61029271347279)) (node (lf 16980484301) (lf 1022424878290599968) (lf 16980484301) (lf 16980484301))) (node (node (lf 3825410069) (lf 3391869) (lf 7231844335302459260950) (lf 3825410069)) (node (lf 68723570860085) (lf 864793387331960876) (lf 68723570860085) (lf 68723570860085)) (node (lf 48934106488855) (lf 125358150811726) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712114405) (lf 1130525564072607792) (lf 16712114405) (lf 16712114405))) (node (node (lf 11476967587) (lf 126452897726510) (lf 972885277557686298) (lf 11476967587)) (node (lf 106115691389105) (lf 981896874993221678) (lf 106115691389105) (lf 106115691389105)) (node (lf 16980353243) (lf 1022405085738827788) (lf 16980353243) (lf 16980353243)) (node (lf 1139548160517701820) (lf 1130525565414785092) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 204807) (lf 3260721) (lf 882783596853805070) (lf 204807)) (node (lf 91277957943849737030778894) (lf 12886007872) (lf 7010609525898806263864) (lf 91277957943849737030778894)) (node (lf 6107553867) (lf 1144019866924613686) (lf 6107553867) (lf 6107553867)) (node (lf 16712016101) (lf 1130500273559961622) (lf 16712016101) (lf 16712016101))) (node (node (lf 10805715087) (lf 3277145) (lf 8559964871516177481748) (lf 10805715087)) (node (lf 1515577) (lf 16644104312) (lf 1515577) (lf 1515577)) (node (lf 131406606491791) (lf 9372080998813587701818) (lf 131406606491791) (lf 131406606491791)) (node (lf 15906709681) (lf 1022420480512458788) (lf 15906709681) (lf 15906709681))) (node (node (lf 6107389979) (lf 3342721) (lf 7010555464011580047382) (lf 6107389979)) (node (lf 1135012671898730676) (lf 1144026463994478636) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 135804653068487) (lf 17046683732) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986667575) (lf 972878682836893752) (lf 7986667575) (lf 7986667575))) (node (node (lf 1026913085091496068) (lf 963869285364187188) (lf 8117396142730743578656) (lf 1026913085091496068)) (node (lf 13624713411) (lf 17046683694) (lf 13624713411) (lf 13624713411)) (node (lf 140202699612367) (lf 1130525561656688652) (lf 140202699612367) (lf 140202699612367)) (node (lf 1729451534465302592) (lf 990910671921840216) (lf 1729451534465302592) (lf 1729451534465302592)))) (node (node (node (lf 1384581) (lf 3391803) (lf 8117288046444081840142) (lf 1384581)) (node (lf 3691405347) (lf 1026932874152804428) (lf 8560145037491505184828) (lf 3691405347)) (node (lf 51132458688525) (lf 15435874358) (lf 51132458688525) (lf 51132458688525)) (node (lf 909355) (lf 1130524462816133142) (lf 909355) (lf 909355))) (node (node (lf 12013707411) (lf 3539301) (lf 6936804515414115024916) (lf 12013707411)) (node (lf 136901614280873) (lf 1117019160351539302) (lf 136901614280873) (lf 136901614280873)) (node (lf 14027448521) (lf 126456722931776) (lf 14027448521) (lf 14027448521)) (node (lf 811091) (lf 846767996055027750) (lf 811091) (lf 811091))) (node (node (lf 120958896832652) (lf 119855693643820) (lf 8560145016600784257046) (lf 120958896832652)) (node (lf 69823216705583) (lf 1135033558256893996) (lf 69823216705583) (lf 69823216705583)) (node (lf 12691900403601361141784) (lf 125358956118106) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 113643491687329514818043960) (lf 936852083230507068) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 126455045701766) (lf 105562176487478) (lf 6936723459416915230756) (lf 126455045701766)) (node (lf 125907840311491) (lf 8412553066105004310580) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859747) (lf 846754801915494414) (lf 1859747) (lf 1859747)) (node (lf 3293449) (lf 7674485122781442850828) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138823) (lf 3178785) (lf 8191345237617185357836) (lf 1138823)) (node (lf 15637815465) (lf 139646903238710) (lf 6936804525309719674918) (lf 15637815465)) (node (lf 8486466154191170060422) (lf 1135006070466052148) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563847118798886) (lf 1130491477332590612) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 42334217707533) (lf 3293511) (lf 8191201123528620867598) (lf 42334217707533)) (node (lf 103915996995749) (lf 1089620) (lf 8191345268403510935620) (lf 103915996995749)) (node (lf 130306960629901) (lf 9150503897146556252218) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941613) (lf 1022407286104293408) (lf 1941613) (lf 1941613))) (node (node (lf 118207768879251) (lf 3424627) (lf 846759197344481302) (lf 118207768879251)) (node (lf 105016045559979) (lf 837768490630152236) (lf 105016045559979) (lf 105016045559979)) (node (lf 46734814781461) (lf 138552156323916) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007157) (lf 846773495223779376) (lf 2007157) (lf 2007157))) (node (node (lf 6375858199) (lf 105562042269742) (lf 846767993437601818) (lf 6375858199)) (node (lf 4362575929) (lf 1026922976333217838) (lf 4362575929) (lf 4362575929)) (node (lf 9224371956933029675210) (lf 9371981942711529554020) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2089211) (lf 990896378270679102) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1155205) (lf 3326247) (lf 6936651389728249266190) (lf 1155205)) (node (lf 90671650296583557193433100) (lf 1135009369605242938) (lf 8191345251910836518950) (lf 90671650296583557193433100)) (node (lf 14564270279) (lf 9371981916323250487348) (lf 14564270279) (lf 14564270279)) (node (lf 66527500738601) (lf 1022438071625023508) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1187857) (lf 3424597) (lf 675621309711040532) (lf 1187857)) (node (lf 34638441930775) (lf 1026940570734198874) (lf 34638441930775) (lf 34638441930775)) (node (lf 100949364644900102929465358) (lf 9150566947541339553850) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449927727) (lf 1022431475360464928) (lf 7449927727) (lf 7449927727))) (node (node (lf 5973155865) (lf 3506557) (lf 8117288050842128351254) (lf 5973155865)) (node (lf 68723839311917) (lf 981886979388424236) (lf 68723839311917) (lf 68723839311917)) (node (lf 103367511432038389123694614) (lf 139651802185806) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443547829) (lf 1130506872911527992) (lf 16443547829) (lf 16443547829))) (node (node (lf 8338730055520019054755) (lf 138547525812270) (lf 999917870841004058) (lf 8338730055520019054755)) (node (lf 106115557171361) (lf 13825065006) (lf 106115557171361) (lf 106115557171361)) (node (lf 52232909938767) (lf 1022418279878557708) (lf 52232909938767) (lf 52232909938767)) (node (lf 115457101795695841518534718) (lf 1022435875957178438) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 598033) (lf 3473717) (lf 990869989521309710) (lf 598033)) (node (lf 26941189365777) (lf 1035933476472012864) (lf 7305766438277950718008) (lf 26941189365777)) (node (lf 13758980291) (lf 1035940071326974006) (lf 13758980291) (lf 13758980291)) (node (lf 136904835899561) (lf 1130506870629826582) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11879456909) (lf 3391835) (lf 882786895388688404) (lf 11879456909)) (node (lf 66524279136309) (lf 16912539772) (lf 66524279136309) (lf 66524279136309)) (node (lf 8781650092566125297806) (lf 7896134310629814681664) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 130857723297968) (lf 1022424878559035428) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 12684894357) (lf 8925855788) (lf 7674674279463350894614) (lf 12684894357)) (node (lf 4362592315) (lf 688172) (lf 4362592315) (lf 4362592315)) (node (lf 9076798002144061571270) (lf 1144040757645852756) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783975) (lf 1130525564609478712) (lf 17114783975) (lf 17114783975))) (node (node (lf 1368103) (lf 12080701492) (lf 8191201133424225517600) (lf 1368103)) (node (lf 14161633475) (lf 837768490630168628) (lf 14161633475) (lf 14161633475)) (node (lf 139652943790294) (lf 1130485979371716622) (lf 139652943790294) (lf 139652943790294)) (node (lf 3227907) (lf 1022439175700070488) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1646737) (lf 3522875) (lf 6936714440123032567822) (lf 1646737)) (node (lf 12148170899) (lf 1144026463994478597) (lf 8191345264005464424508) (lf 12148170899)) (node (lf 51132727140365) (lf 1035953265466703926) (lf 51132727140365) (lf 51132727140365)) (node (lf 109412288176133264657432618) (lf 124805307432986) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 945853788350218387) (lf 3457383) (lf 8117396136133673811988) (lf 945853788350218387)) (node (lf 864792845361676440) (lf 1144040758115811430) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 941365585509941392) (lf 9298185939426093072448) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023669) (lf 1130507971215212582) (lf 2023669) (lf 2023669))) (node (node (lf 4228128795) (lf 360455) (lf 8117540252421261557782) (lf 4228128795)) (node (lf 8523341879) (lf 98959670804526) (lf 8523341879) (lf 8523341879)) (node (lf 119311374549144) (lf 139652607492186) (lf 119311374549144) (lf 119311374549144)) (node (lf 136905641238745) (lf 1022435875286089788) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 3825541159) (lf 8926167094) (lf 8191147092427720228900) (lf 3825541159)) (node (lf 1026932878448541828) (lf 7527136372163099492404) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 107598678076773038304280612) (lf 1022424877082640398) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244301) (lf 7231799293808627335180) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155659) (lf 3195157) (lf 7010501415318493364236) (lf 155659)) (node (lf 3825606697) (lf 1089590) (lf 7231970443788607258660) (lf 3825606697)) (node (lf 56630687948871) (lf 9298023803242437673012) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108474179749) (lf 1130517865209397262) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1138699) (lf 3490115) (lf 6936723447322287325198) (lf 1138699)) (node (lf 33538930286629) (lf 963883579015348302) (lf 7969930293024530235454) (lf 33538930286629)) (node (lf 121510062301387) (lf 1144052852273938486) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941675) (lf 103360737280026) (lf 1941675) (lf 1941675))) (node (node (lf 10182981044251920580612) (lf 3309929) (lf 7969849205141493235732) (lf 10182981044251920580612)) (node (lf 9150449853405299277976) (lf 1144050653854679160) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14698602707) (lf 963882476215369804) (lf 14698602707) (lf 14698602707)) (node (lf 2056439) (lf 1130517866820010022) (lf 2056439) (lf 2056439))) (node (node (lf 4228128783) (lf 126452897726508) (lf 828750296124751898) (lf 4228128783)) (node (lf 139650863194298) (lf 1135006070465789998) (lf 139650863194298) (lf 139650863194298)) (node (lf 1794139) (lf 136354743648356) (lf 1794139) (lf 1794139)) (node (lf 1121531563521933496) (lf 1022439173821022268) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1335435) (lf 3326241) (lf 6789068429939049660430) (lf 1335435)) (node (lf 3959791659) (lf 927843786880041018) (lf 7231970444888118886438) (lf 3959791659)) (node (lf 5436416071) (lf 9298140896832749518900) (lf 5436416071) (lf 5436416071)) (node (lf 128108608413863) (lf 846758100450377748) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 918813498284261508) (lf 3408207) (lf 8191210130727875624974) (lf 918813498284261508)) (node (lf 134702591025301) (lf 126452897726548) (lf 8191345279398627213400) (lf 134702591025301)) (node (lf 8707854107422429315212) (lf 963872580610719802) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389500973) (lf 1022418281220735008) (lf 8389500973) (lf 8389500973))) (node (node (lf 117657878806662) (lf 3375481) (lf 990874387567820822) (lf 117657878806662)) (node (lf 1126003273486450858) (lf 1026919677798285356) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 51132995510293) (lf 9372081008709192351820) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389566565) (lf 1130512369932877872) (lf 8389566565) (lf 8389566565))) (node (node (lf 1297071879269580816) (lf 8926167086) (lf 855785088431357978) (lf 1297071879269580816)) (node (lf 4362543153) (lf 963875879145439278) (lf 4362543153) (lf 4362543153)) (node (lf 1810525) (lf 138001326563388) (lf 1810525) (lf 1810525)) (node (lf 8389501021) (lf 1130512371275055172) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 188423) (lf 3359023) (lf 8117243010447808053262) (lf 188423)) (node (lf 34637904994343) (lf 918839886160166976) (lf 7305757426680649449520) (lf 34637904994343)) (node (lf 14564335817) (lf 981886979388424246) (lf 14564335817) (lf 14564335817)) (node (lf 15638257893) (lf 1022405086409916438) (lf 15638257893) (lf 15638257893))) (node (node (lf 2214731789) (lf 3424599) (lf 6936651393026784149524) (lf 2214731789)) (node (lf 34638307680279) (lf 15301910628) (lf 34638307680279) (lf 34638307680279)) (node (lf 122609573945543) (lf 138550948364346) (lf 122609573945543) (lf 122609573945543)) (node (lf 2089199) (lf 1130524463487221792) (lf 2089199) (lf 2089199))) (node (node (lf 10805780629) (lf 3441023) (lf 6936723451720333836310) (lf 10805780629)) (node (lf 12685107381) (lf 1144016568389681196) (lf 12685107381) (lf 12685107381)) (node (lf 135804653084887) (lf 14630469716) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121147479) (lf 1130511270958104632) (lf 8121147479) (lf 8121147479))) (node (node (lf 88253503491431971867082756) (lf 837768495663366196) (lf 8560036935707285307424) (lf 88253503491431971867082756)) (node (lf 869299194305052832) (lf 1135024762163740718) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 8523604059) (lf 1022424876948422668) (lf 8523604059) (lf 8523604059)) (node (lf 1148555360443547838) (lf 1130525565549002822) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1106053) (lf 3522871) (lf 6789122473134578204686) (lf 1106053)) (node (lf 12953460905) (lf 1144019867529101376) (lf 8191345261806441168952) (lf 12953460905)) (node (lf 13893197963) (lf 138546787287094) (lf 13893197963) (lf 13893197963)) (node (lf 893027) (lf 1022425977131155478) (lf 893027) (lf 893027))) (node (node (lf 1204243) (lf 3318163) (lf 6936714443421567451156) (lf 1204243)) (node (lf 94298575369917379513745432) (lf 1035953267547095140) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 12396576851988690042896) (lf 12885590080) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974965) (lf 1022435873675477028) (lf 974965) (lf 974965))) (node (node (lf 12684796045) (lf 102263507337260) (lf 8117414151631694954518) (lf 12684796045)) (node (lf 4362592303) (lf 1144034160575987756) (lf 4362592303) (lf 4362592303)) (node (lf 9076798001593970114710) (lf 125358687682646) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147497) (lf 1130507972691607612) (lf 8121147497) (lf 8121147497))) (node (node (lf 88859811084653856798556166) (lf 1116991672560844852) (lf 8191210140623480274976) (lf 88859811084653856798556166)) (node (lf 55530505183301) (lf 1144013269854765108) (lf 55530505183301) (lf 55530505183301)) (node (lf 827491) (lf 1022407284896333838) (lf 827491) (lf 827491)) (node (lf 3514795) (lf 1130525567025397852) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548883) (lf 3326229) (lf 7010510422517748121612) (lf 548883)) (node (lf 11879653543) (lf 125353386082358) (lf 8117450188125295378468) (lf 11879653543)) (node (lf 98531217821735768226848774) (lf 7896134304032744914996) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8707908163813707907236) (lf 1022438071222370318) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 9597722763) (lf 3260741) (lf 8117360104038119899150) (lf 9597722763)) (node (lf 93089501971846011145191444) (lf 1035941173053407310) (lf 8191327250706466537534) (lf 93089501971846011145191444)) (node (lf 130306155323589) (lf 9298023806540972556346) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958059) (lf 124807723647002) (lf 1958059) (lf 1958059))) (node (node (lf 12147925139) (lf 3441003) (lf 8191246162823429537812) (lf 12147925139)) (node (lf 32439015923739) (lf 102258474074156) (lf 32439015923739) (lf 32439015923739)) (node (lf 14698569875) (lf 119860458373196) (lf 14698569875) (lf 14698569875)) (node (lf 2056419) (lf 1130524463889874982) (lf 2056419) (lf 2056419))) (node (node (lf 4228079639) (lf 139646903238700) (lf 891800691847462938) (lf 4228079639)) (node (lf 1581121) (lf 119852807667758) (lf 1581121) (lf 1581121)) (node (lf 104576584825608357357961242) (lf 138553901154406) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1121530463204868280) (lf 1022424880303865918) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1597603) (lf 3195173) (lf 8191020979543525720078) (lf 1597603)) (node (lf 102266058326154) (lf 12483338298) (lf 7231979452087373643814) (lf 102266058326154)) (node (lf 5973286981) (lf 136351522422836) (lf 5973286981) (lf 5973286981)) (node (lf 8781695141208057757862) (lf 1130507970007253012) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5301985295) (lf 3211601) (lf 8117450176030667472910) (lf 5301985295)) (node (lf 9002839869819446395028) (lf 139647037456468) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232238784583) (lf 1135009369000935482) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941709) (lf 1130506871300915232) (lf 1941709) (lf 1941709))) (node (node (lf 3825410071) (lf 3187075) (lf 6789122477532624715798) (lf 3825410071)) (node (lf 35738222026797) (lf 442412) (lf 35738222026797) (lf 35738222026797)) (node (lf 1761367) (lf 9298122896727891165262) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 1022438073504071728) (lf 7852564533) (lf 7852564533))) (node (node (lf 2617548835) (lf 1105966) (lf 972881979022753818) (lf 2617548835)) (node (lf 106115691421881) (lf 1135012667535654958) (lf 106115691421881) (lf 106115691421881)) (node (lf 68725718556749) (lf 1022398488668962828) (lf 68725718556749) (lf 68725718556749)) (node (lf 1139548161054703836) (lf 1022438074846249028) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1237127) (lf 3506479) (lf 828740400520052750) (lf 1237127)) (node (lf 91277957943850287122169894) (lf 963875882433953856) (lf 8191201142220318539824) (lf 91277957943850287122169894)) (node (lf 1663051) (lf 1144016568389681206) (lf 1663051) (lf 1663051)) (node (lf 15638257833) (lf 1022408384944848918) (lf 15638257833) (lf 15638257833))) (node (node (lf 5436088337) (lf 3178841) (lf 7674521155976508391444) (lf 5436088337)) (node (lf 93696104730989123407855638) (lf 16643981317) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122609439695047) (lf 9371972912422530613306) (lf 122609439695047) (lf 122609439695047)) (node (lf 17114718415) (lf 1022408385884373028) (lf 17114718415) (lf 17114718415))) (node (node (lf 14563942553) (lf 3211649) (lf 8191102048734865047574) (lf 14563942553)) (node (lf 139101174472885) (lf 1135012667535654956) (lf 139101174472885) (lf 139101174472885)) (node (lf 135804250415255) (lf 15435874388) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800631) (lf 1130517868027969592) (lf 8523800631) (lf 8523800631))) (node (node (lf 125905424130211) (lf 98964972666932) (lf 8191147090228696973344) (lf 125905424130211)) (node (lf 5570617411) (lf 15301640238) (lf 5570617411) (lf 5570617411)) (node (lf 8523604047) (lf 1022435872064864268) (lf 8523604047) (lf 8523604047)) (node (lf 8523849793) (lf 1022438075651555408) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 1646727) (lf 3309881) (lf 7305631307199385174030) (lf 1646727)) (node (lf 3691421747) (lf 13691297868) (lf 7969849227131725791292) (lf 3691421747)) (node (lf 1679437) (lf 14630469686) (lf 1679437) (lf 1679437)) (node (lf 909411) (lf 972859989528608790) (lf 909411) (lf 909411))) (node (node (lf 5570207763) (lf 3424613) (lf 6936723450620822208532) (lf 5570207763)) (node (lf 106115288703145) (lf 1135032459483644004) (lf 106115288703145) (lf 106115288703145)) (node (lf 1513254010118275088) (lf 117660629778496) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 974931) (lf 1044959919126413348) (lf 974931) (lf 974931))) (node (node (lf 103364831641740) (lf 112159112134700) (lf 7969849206241004863510) (lf 103364831641740)) (node (lf 4228341815) (lf 16912449580) (lf 4228341815) (lf 4228341815)) (node (lf 12691900403601495457816) (lf 139652339056726) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 8121032761) (lf 891816086956720188) (lf 8121032761) (lf 8121032761))) (node (node (lf 1035920284480454790) (lf 102263507337270) (lf 8191327234213792120864) (lf 1035920284480454790)) (node (lf 97926681079912863791333380) (lf 837768492375031860) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876195) (lf 828740403405979662) (lf 1876195) (lf 1876195)) (node (lf 3211529) (lf 6051171644292049518604) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3326231) (lf 8117423153333391573004) (lf 1204357)) (node (lf 12416524453) (lf 136348502523958) (lf 8191345250811324891172) (lf 12416524453)) (node (lf 127008023109831) (lf 981883680853753908) (lf 127008023109831) (lf 127008023109831)) (node (lf 65427989127207) (lf 1044959917650018318) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 13624270987) (lf 3211591) (lf 7010609502809062080526) (lf 13624270987)) (node (lf 103916265447603) (lf 119855693643860) (lf 8191246189211708604484) (lf 103916265447603)) (node (lf 130306155323533) (lf 8043699252721969889338) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056363) (lf 124809468690458) (lf 2056363) (lf 2056363))) (node (node (lf 5838675991) (lf 3482023) (lf 720658405899059222) (lf 5838675991)) (node (lf 94905178115550791936065562) (lf 376876) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 48933972369429) (lf 125358016593996) (lf 48933972369429) (lf 48933972369429)) (node (lf 1859763) (lf 1130504673351368752) (lf 1859763) (lf 1859763))) (node (node (lf 6375858203) (lf 8925921326) (lf 999887084514967578) (lf 6375858203)) (node (lf 4362592289) (lf 102260219002926) (lf 4362592289) (lf 4362592289)) (node (lf 122610379350227) (lf 139654889193596) (lf 122610379350227) (lf 122610379350227)) (node (lf 1007707) (lf 972881979761164350) (lf 1007707) (lf 1007707)))) (node (node (node (lf 172037) (lf 3211559) (lf 6124994650483552600078) (lf 172037)) (node (lf 26941055082509) (lf 1026922978682372154) (lf 8117423167627042734118) (lf 26941055082509)) (node (lf 7047159881) (lf 9298185932829023305780) (lf 7047159881) (lf 7047159881)) (node (lf 66527500755045) (lf 1130512368053829652) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 927820697673220230) (lf 3342673) (lf 8117540248023215046670) (lf 927820697673220230)) (node (lf 31339772796967) (lf 1135024762902249558) (lf 31339772796967) (lf 31339772796967)) (node (lf 52232238784527) (lf 9298122885732774887482) (lf 52232238784527) (lf 52232238784527)) (node (lf 1957999) (lf 1130511269347491872) (lf 1957999) (lf 1957999))) (node (node (lf 5972893717) (lf 3416479) (lf 7305631311597431685142) (lf 5972893717)) (node (lf 68723570860077) (lf 918836583665713196) (lf 68723570860077) (lf 68723570860077)) (node (lf 52232641372183) (lf 126457662455886) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712114357) (lf 1044959919931719728) (lf 16712114357) (lf 16712114357))) (node (node (lf 12013838499) (lf 136348368306222) (lf 990899676335603738) (lf 12013838499)) (node (lf 106115691389089) (lf 13690830894) (lf 106115691389089) (lf 106115691389089)) (node (lf 16980353229) (lf 1022407284762116108) (lf 16980353229) (lf 16980353229)) (node (lf 9335178535360133824700) (lf 1044959921273897028) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 204805) (lf 3309873) (lf 891790796242763790) (lf 204805)) (node (lf 1450033) (lf 1026926277083037760) (lf 7231970454783723536440) (lf 1450033)) (node (lf 6107521091) (lf 927853678659469366) (lf 6107521091) (lf 6107521091)) (node (lf 15638241481) (lf 1130504671606538262) (lf 15638241481) (lf 15638241481))) (node (node (lf 11879456911) (lf 3293529) (lf 720657306387431444) (lf 11879456911)) (node (lf 35737953558581) (lf 16912449541) (lf 35737953558581) (lf 35737953558581)) (node (lf 8781650092566125297862) (lf 7600977398250670227520) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906513073) (lf 1130506871569350692) (lf 15906513073) (lf 15906513073))) (node (node (lf 50031738707987) (lf 8925921287) (lf 8117360108436166410262) (lf 50031738707987)) (node (lf 1564735) (lf 13825065004) (lf 1564735) (lf 1564735)) (node (lf 122609976533143) (lf 1117018059967332436) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114800375) (lf 990893079735795768) (lf 17114800375) (lf 17114800375))) (node (node (lf 8412526037914533249156) (lf 12080021509) (lf 8191183119025716002848) (lf 8412526037914533249156)) (node (lf 14161584323) (lf 1135033558256893998) (lf 14161584323) (lf 14161584323)) (node (lf 140202699579599) (lf 1044959917515800588) (lf 140202699579599) (lf 140202699579599)) (node (lf 211114555015232) (lf 1022438076188426328) (lf 211114555015232) (lf 211114555015232)))) (node (node (node (lf 1646725) (lf 3440955) (lf 8191075022739054264334) (lf 1646725)) (node (lf 3691405331) (lf 1035940073541779532) (lf 8191246184813662093372) (lf 3691405331)) (node (lf 51132727140421) (lf 16643981366) (lf 51132727140421) (lf 51132727140421)) (node (lf 811083) (lf 1022439171270885398) (lf 811083) (lf 811083))) (node (node (lf 14161191059) (lf 3359079) (lf 7010591491709087449108) (lf 14161191059)) (node (lf 136901614280857) (lf 1117019160485757030) (lf 136901614280857) (lf 136901614280857)) (node (lf 14027448465) (lf 136352327729216) (lf 14027448465) (lf 14027448465)) (node (lf 811059) (lf 1022420480646676518) (lf 811059) (lf 811059))) (node (node (lf 120958896734348) (lf 119855827861548) (lf 7674728322658879438870) (lf 120958896734348)) (node (lf 8523341883) (lf 1144040757645852716) (lf 8523341883) (lf 8523341883)) (node (lf 136903762043081) (lf 126458467762266) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905775456473) (lf 1022431477239513148) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1384489) (lf 112159112134710) (lf 7010510435711887654948) (lf 1384489)) (node (lf 918844288368394372) (lf 9150422829054728552500) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876069) (lf 1022420479036063758) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 5534689831825006821388) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204359) (lf 3211553) (lf 5534689832924518449166) (lf 1204359)) (node (lf 15637881001) (lf 139647037456438) (lf 7010591501604692099110) (lf 15637881001)) (node (lf 8486466157489772093574) (lf 117659824472116) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563297027211302) (lf 1022407285298987028) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 9887652990688889487364) (lf 3342663) (lf 7231979438893234110478) (lf 9887652990688889487364)) (node (lf 103916265447589) (lf 688135) (lf 8191327255104513048646) (lf 103916265447589)) (node (lf 8707854109071898132676) (lf 9298077849736501100602) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389501029) (lf 1130493677161185312) (lf 8389501029) (lf 8389501029))) (node (node (lf 83573018345606) (lf 3473779) (lf 855766396733440022) (lf 83573018345606)) (node (lf 105015911276715) (lf 864790088797028396) (lf 105015911276715) (lf 105015911276715)) (node (lf 51133264076869) (lf 139651667968076) (lf 51133264076869) (lf 51133264076869)) (node (lf 8389599349) (lf 1130506872374657072) (lf 8389599349) (lf 8389599349))) (node (node (lf 6375858191) (lf 105562176487470) (lf 846773490995822618) (lf 6375858191)) (node (lf 35738221944865) (lf 1116994970222805038) (lf 35738221944865) (lf 35738221944865)) (node (lf 1126021967399051474) (lf 9372081021903331885156) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 2056411) (lf 1022439173955239998) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1220741) (lf 3375405) (lf 7010438366023221690382) (lf 1220741)) (node (lf 90673421238059478307651620) (lf 1135009369739460666) (lf 6936804530807277813808) (lf 90673421238059478307651620)) (node (lf 15638012103) (lf 9372080995515052818484) (lf 15638012103) (lf 15638012103)) (node (lf 13282128667113555558440) (lf 1130525562193559572) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1140973581) (lf 3473749) (lf 5903633724897170210836) (lf 1140973581)) (node (lf 65425170178103) (lf 1026940570868416602) (lf 65425170178103) (lf 65425170178103)) (node (lf 100949364644900102929432590) (lf 9298140900131284402234) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8523735119) (lf 1130517866417356832) (lf 8523735119) (lf 8523735119))) (node (node (lf 10268893333) (lf 3539325) (lf 8191075027137100775446) (lf 10268893333)) (node (lf 68723570810925) (lf 12482723884) (lf 68723570810925) (lf 68723570810925)) (node (lf 122610110882003) (lf 8486529207877977800782) (lf 122610110882003) (lf 122610110882003)) (node (lf 1135043461982748852) (lf 855785090914435128) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1351717) (lf 139646903238702) (lf 999920069864292378) (lf 1351717)) (node (lf 106115557105825) (lf 119852807913518) (lf 106115557105825) (lf 106115557105825)) (node (lf 69825364451415) (lf 846753702403866636) (lf 69825364451415) (lf 69825364451415)) (node (lf 140204310257855) (lf 1130522267014070342) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 335897) (lf 3522869) (lf 999877188910268430) (lf 335897)) (node (lf 35737416605737) (lf 1116998269764829248) (lf 7674701319752812838968) (lf 35737416605737)) (node (lf 14698520779) (lf 1135019264605519926) (lf 14698520779) (lf 14698520779)) (node (lf 16712016073) (lf 855766399216762902) (lf 16712016073) (lf 16712016073))) (node (node (lf 14026940557) (lf 3440987) (lf 990873288056193044) (lf 14026940557)) (node (lf 66524816023607) (lf 17046683653) (lf 66524816023607) (lf 66524816023607)) (node (lf 8781650092566125265038) (lf 8043708263219759530048) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1071986469257216176) (lf 1130511269615927332) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 14832378005) (lf 9060073516) (lf 8117396137233185439766) (lf 14832378005)) (node (lf 69823350956091) (lf 139646433132588) (lf 69823350956091) (lf 69823350956091)) (node (lf 8191327264458147414166) (lf 1144050653250650196) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114783959) (lf 1044959920468590648) (lf 17114783959) (lf 17114783959))) (node (node (lf 56628003282983) (lf 1026919680013271092) (lf 7305766425083811184672) (lf 56628003282983)) (node (lf 8338874188302428700867) (lf 98961684086836) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 139652943790286) (lf 124804099424270) (lf 139652943790286) (lf 139652943790286)) (node (lf 3260675) (lf 1044953867785887832) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1384601) (lf 3350935) (lf 7231862345302922264590) (lf 1384601)) (node (lf 12550824099) (lf 1144026464464650316) (lf 7969876249829001691198) (lf 12550824099)) (node (lf 51132458639373) (lf 1117018059967332406) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958125) (lf 137999446966298) (lf 1958125) (lf 1958125))) (node (node (lf 1220629) (lf 3539303) (lf 8560117993903508357140) (lf 1220629)) (node (lf 1116998273120764072) (lf 1144040758250029158) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1728595) (lf 9298194946625347829824) (lf 1728595) (lf 1728595)) (node (lf 2056437) (lf 1022424878693253158) (lf 2056437) (lf 2056437))) (node (node (lf 6375612443) (lf 1105964) (lf 8191327228716233981974) (lf 6375612443)) (node (lf 8523341871) (lf 837768490630152238) (lf 8523341871) (lf 8523341871)) (node (lf 136354006220952) (lf 9298185953719744233562) (lf 136354006220952) (lf 136354006220952)) (node (lf 136905641238713) (lf 1130522266342981692) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7046766631) (lf 117656670355510) (lf 6936804524210208047140) (lf 7046766631)) (node (lf 1026932878649892996) (lf 864790090139303988) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 107598678076771388835266596) (lf 1130511268139532302) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260685) (lf 6051252709085342334988) (lf 3260685) (lf 3260685)))))))
set_option maxRecDepth 524288 in
private def p41600 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bfc38387870c96197c330878906561a2c9f386e107920d5c471936386ae1e7c3c887a1198236145638ac91aea1ae43a5808509ee13ec69a8d170b86115435285ad0f7a251449b936304522f3a471c79f0f221e842bc8cc11aea359c6a685ab02aa238a9f3c32b0f3e1e443d093e50af233046c28d75179e359c6a6874b06ea140463987290b5609cc97553e584d24f8e5638ac901094f664d989b127714f2651b8a3527714c0e9dd8d890f3a4f2410f865f0c964f6498193c4a7b707949e953038d160ebc1dd86e127c24c0c3d0806901b24f6c7908dfb03e62f3c1248efca7c31e746c553dfa77636249eec79d27894f6e660837118e54f663d093d8a7a71e743d0838527a54f6617b82fb06a94f4e0f98efca6074c0c563808527a601344d98f211dfa09246fd53c5a78a362a9ebd2c310c14f569e380850f9e29629e9c79d05f64f1c3d092f3146e0dd44d953d18aea1fce03287f311a94f2e9e587f0a79f10cc09d8575279b13bc46993cb924a22c29e4d3bb1b121e74383868b0dfe1b7436d87850776086c072844702a24f149e3caf115e602129e2c7cf19e54eee383868b0f421bfc32a93bb0dba1e1c1dd8354a7871e743d08388a783036404253bf82a20212471c74d0b7e14142c788e311d221ec4a583150cea1ef29dec5c31a5d4eee38787070e6e19543c3829f0c194ee6134826701094ede113833706294ed618a93b10b294ece3cb827302aa4b2c2c793b190fa221447253af8f3a1d7436587c4a71f1d549c753ad81c206b29bad3750f89231e49688c6a75723a445553a982a2086c9d3c0e501094e96442887ca74721949d0c91711f94cf63cc837126794e7e36180af273b096c12848a18f3209cc1b78310890b179c47588a10bfe08ec242539b882e18aa9ccd2e112654e5e3cc835926794bde3cc835d02aa4e54189867b25ed4e561ae92b4a68f17a49a3539381ae02d29c8c6910e2a168a9c7c11905a54e36203861aa7171ab43d8538984360c1a9c3c4f109b54e1622d849ea7071114042536391ba24349b153818c6a1b6a9acc7a1255a0c9c957827f05024d629bfc7f300c94ab63d08699045608b4956537d924a21aa437c8e710dd4dee282853aa6f3189c33147eb8fd620fa9bbc6af0db54dd638683209223244433e53738d8e1f0a9abc7a10e3209fc14093570b4924d6290928e8fc71f8c49a48db9286236a9b8c6c125e14dbe3d0822d064d4db635686c90db54dae1a587a10d6a16dc3da52d78f424b5a2bfc6c70f9115ee2bd80810afd159610e826a8abf1594385855ea6d3119c23180308c3f17a430f53678ebe1f0a9b2c213041a18320f7c5f10bea07ba9b1c58d0dea19f2485c7eb121619f29b0c67d049e243449b8848a6bf1eb433e89331286242a9aec8e325624bc23f3c7e711c54d6e49b88dca6b311ac9abc46900614b7e96f88dca6ab23ec4a353538be617d401853519276228e48b88a2a69f140c2d4858c90a317bc39c86b10c191f962f4867d121a1f8c42488f9128a095430f84bb0f7912e62f4887510f21f8c3f2884911f2244412a861f097219f23f4c7e910a14d0e3ca822326854d3630e934b909623ee49688faa69308a41274301860219f29a3c4070c3d4d1647e891711914d0e1b4825b26831ef499a824ea67f19f4470891712214cf61398310a67708a41398318a673236c4a18932a66f245c4265335909a245c4a44121817602e4012807902414cce0798112a66301440f642eb85d6019443687f3922a1fca159c3d308350aa6154870505654cbe028820f03d94cb6283859ea65703dc07a871a8a8f14fc2a3871aa65300fc0a48084a64f06cc0ea81d3264b1cf4156532383660752990c2ad05521cdc39e82190cc54c7e02983d908b6106298ec4c309f94c6e26783d908314aae9559319083e107426383d3093d4c6621c843b093d4aae26792aaa62f01441088084a62b117c34d53139262214a988c053087e0212987c3030c92075a986c5f10f3a1d7438d530b860a0bf439b82b0a613056c0b082b08de71bdc37986f10cfa1874486893711f120be498882ea60301449805305841a4c12983c3b707820ef4921530580a206cc0f8530380a20844980c1f10032021297fc051041e07ca97ec06508121fb444ac92f1129068e18c81a310ea24dc40c52fb8f264be42c8831311b61bac3f589330f594be63c9887310f61fac3f3893311c6163c2c886e90cd61eb20d0c373015e068297bc6f90b254bd63cd86b10e721ec2979c2f905f60212978c7950e9e0df43de52ef88920212976c7290f2a1d3428092eba5d21eb449987eb10e6246418886790df54ba6333866d25cf1bec18892e5923a24b443b52e380f215f2970c94310e54b7e3f189448a1b14342d252bf8bce1cbc35192bea5bb09e415852db91b6140c1f587eb117214a296cc5ef0c154b5e19183250e0a1a1c3db52d5837e095c11f52d384ae0902968c79f08be168a967c2f305594b362218784a597055418c52c98f3e141c2e884650b394b1e3cf85070ba211942d252c5928a4b0e49b8874a58309c418852bf838a17fa95ec4650a0e169295dc67d128a0c0649b890c85ff0c0403f82fea5731e5c28185ab0b194ade1e984390e6a0fea95ac79702aa0c52959c94312814ac63f3894aa55f168c38c8326a55b168c286c50d0a1e00c2955c3d90841) (q (ReplayFast.packedGroup 6 0x170c5ac4cff9dae3e32613c79f0f3a30fc61385c31825301e3888707180e04546e285bb0aba33fa6e2c2d50f3a1e443d08dc51f1a3b5c61f8c3b0e9638ba76bc333038a3b5c1d78eda9f1b1e846634e2f9baa089c3ce879118f20b3c4308867126e221443a894d06220ccc61f86b90f793756138827317c937165a28b7516622dec3a782730d721ef41678da3928e35964968862980f1e7c3ce87110e0e368c2b185d91dda3cd46ea823716dd2ebe4cc829f0c96198451b8baf1aca301a6d1c7110e0e16ec2b08cfe975f0a7c34586e101c601a44cc864b0cc22eba603c79d010a4c5c6038b0a9ae71cbc48ec92d123a1bea6b2c06b029a2eba6a0c92511a534ce46989251041314e6298eca99ff1e7c3ce8cff1b0635042de8d7299ff33fc9de8d6499ff16fc2e48d3298a70eac79a4baf8f3a1e841c293d31e423acc1d58bae853f266433088e3146e1c1c37f93010f120a7c03c82fb04d52ebe67f8baf03ca314a647cda3191e0dc46294da386be0d946264b4f8e961ae42b18b4f0ac133463a586b909ba136c5a7c5bb08021ef49aa861a853f198432587070dfe1e246d187a1053e0ed49dc92ff147e2bec4de8a1b12db0dd44b6429f8cc2192c38386ff0f12368c36c87a1169e4bfc603829f19a2323c5d08c4d06d24f6a14fd2ff180e021406b80e101ba02f414f8f8d19fe314c1ba93da853f1e743d08385050a17dc1af93d31f363e547598dc51bf6012421983a3027600d40448f67053e0a8476d8e2f03f201943f789310ff6201c050810b08de0fac1ff8f90980f1e743d0838515f626f45318a1b06d225b25fcd3a110f12d3e2fb87a106aa076c5a78c8f168a2fe40e283391dad2d3e3d0835527b22d3c603833327a94f663d0835516de0d7c3ce87a1065e0e247b34da38f3a2c2c9ec93b90f3a1e8466a8bdb1a020d6c6d18b0b27b6321a9ecc79d17b6368c3d08cd505f64bfc6808c87070a0d6c4b653d5838a3b5a980c79d2602365a9e4c7510a724d1430d53c5915e4eee49887faa6c73d6c1d48ec6a6031e7c9808d7aa607035c042530193321b643258661146e1a543458d8f260615e46b685bf0e961ae43d08cc704ae1e445b78bd3044e0dd49809340a6072b7404280d7260616ec2e184dd1a754c0e56e93b919f22f4c5b7874b0d724d0c980c1e518f13e369dc8bae9edb4ee41c24c8d829e27be070808493670dd45c9499991c628dc383868b0dfe1b7436d87872776086c072899915b22b7404249998dfe1c1c3c3879d0f4226cc0208c8d05e60eec1da89ef1c5626644e38967038a3b6a646ca530f9e2b824f7c04100863e3476b85f91ed926663d08c8d1c5626641bd89ee9c570cdc19a8960991b1e743d0898f066e29024d9c0e50dfe1c1c3c3821b27761e74387868b0f42021498b802100a618b47158c8d05e60eec1da8b4d1d5e26cc3d08a33066e25fa757ca3915fe27945098987038a0cd41b892049c571e7467ec7cf15c93236345870f0e0e4c5c316821b010a2d0652e89838f3a299c3d08a23133e0dd41c289f512db079477e48e3946e1c3c383868b0f421bfc47193031306195436e86db0c161e1c306821b01ca010c04293170042014c3168b4d168232345118a5d13660cdc4b64c8d8d161c3c383862d00a61e743d08c8d13661f3c57f4c8d867a0cc44b44b418d161c3c383862d00a61e8457d8a3f14c62d044d94b4d84360bcc0e94b41865e26324d9cf8d1df218647b94983946e1a2c4c189b30436198436e4a378e0e1a2c37f865f0db6283e22387849367260c98188e31d5e26cc67e879d0f42283c9ee93c904d24f641da93c706ea3d9a507ca0f04d228da4d9ceaf13064c0c471868b0f421b8436e864b0f0636244d98a3705e62d345a08bf4969b0cd49ea4a37991a0cdc5a64a0f941e295c52c8084941f0bcc50792f3146a0cd44ef4a0f946e0cd44f049b38f3a4f149b193011df238ac5748a0f03ca26ca715cf7f25e64ca40218e2b1eda148c55153638f3a4f140719363078d3c5e07180849d5f36241c793dc93074c0c471879d0e0e1bfc3c386610cbe260c79e8f17074e0ea478f93e91d5d3c5e98186ff0e0e1e1c330865f1e2e4f7c67ecaed15de4ee467e53df8f3a4f949e24f1791c64c0c37f87070f0e198432f868b0dc24f7c5768aef19fa4f84042498391c64c0c37f87070f0e198432f8f1727ce260c19a8d889e2f1e741d083a3073a3c5c75493e981c24f1c3e78aed15de02129f3c68b0f42323451b8a3527924f9c04249838e261a2c37f93d5055a00fc4c18aef19fa02149dc93e78dc24f8607183ca93070cdc5a6803f130602149dc81ab07954f5661b8337164d4c0e9dd865526054eee38386ff0f0a05443c3530391c61e746c4930305f64f12981c7070dfe1e240a587130dfe0ab4615807300fe1e840ed9303066a2d0619f8b40a6071c4c37f82ad1e7a38ac76b828b1855238e3cf879d0e0e1bfc9dd8d8926061e2447193d50af2053c9f393e11aea359c6a685bf0b563b2c76385d909e216e29f3c7070dfe1e243c3864b0cbe19843ce868b0dc2362c3e793e719e54f5637f870726061e1c325865f0cc21e249dd8d890f3a1a2c9ef86e127d24f1c3e793e714ae4f529f4c26927b94f7e37f87070f0e192c32f86610f3a1b649e293e301c60f249b1d3631b15238e98193bb1b121e749ef8d8b034a) (ReplayFast.packedGroup 6 0x1a2c37087270d3e192c31a85e70f3a1e4438887070d2a013c026805309b625a4195896d0f060eec2b189c913aa1aec51384071f763efc3a8938d11ee250c47589330bf61eb41f085a708ee147c24f8a6a923724dc48d86fa944f2ae43e78a4e93931e745138a9292db1a54026868b00a6136c028804f0f3a282c4b68e571cda37747348e51057612cc73189c91525289e3e78a4892db1a54026868b00a6136c3ce87a112da2a4c513837114560b044e48f4294571e7454980511dfa27263e783b1149125b64b68051009a26d41608f07096637aa4dacf4f096637ca4b6c05300a23d2c1608f0292d31a54026868b00a6136c028804f0cc217dc4b4896d1ef23cf46fc8ef91ee6397416089ab896627ea4b6c0210e261e8437f81d5055626d24b4c64b0f3a1e843c1896912da26ac52187cf144526ae0288331168125b6388804f00a61c1c2b18695009a1a2c26d8f791efe37e47b98e5d096614d454349698e22013c02987070ac600843ce87a105e60ed45a68eaf12da25a44d58f7f1ee614d472e49698f3a1e84521896913e227244cd837b067e3d9a15cc8e3053e266451b8f31057126d64d58969067e27224d5c335066e258a4b6c0510f3a1e8455c8a2b140225b44d5498388062cd419a8b1e88070cdc19f8be885731c1c37f82b90f121b64393864b0cc217dc3cf8e0313060bec9799317009a008c1fd89b509e226bc2dc8e3f0805260e3ce8e5500a2275467e89829cab1c1c37f87890bee0214994814d028638747618e5507f60ffc2468ec70a420f4c7248ec30e221c1c2b18ebb0a6a350a72ace1d1d863adc291879d1f19380e38386ff05721e24393864b0cc23ec2558c0cd034d2a5601d8a5d8a4638440838a3991a22796498880693ab2bfc3e78a5c936b1e7c3ce87110e0e1e8417982fb25e64c4498b804f003e158c08989d514722bfc5608aa7156a284c4da89e504e60db42d5833525d92756388804f0e0e158c3ce8a95157228043a589d4952b013454a8f2d1c1a3c2c7df8249080e269254ac04d152a3c9c7018fa71c6e3c0c291824913512a56026804f0a6a101c72a8ddd1ca209244d249d58f3e1e743c887a1152a2ae451589ab156227542d5850306ea09cc19a92ea9f631e7c3ce87910e221c1c3d08f5d009e01440298acd0ac626bc50581e51e1639447818f918a6a2aca7aec08525e60bdc7ae89b31f1a1f3c2d58d7c9ebb3e347c88cfb19ea322c6788c0318a21d2c2818f5c9f231f3c1cb83a31afa33246c88c3318f6140c138875325d53e366aa8f5b8f9e339a798c7070dfe28dc4718999053e0ae43c486d90e4e192c2fb879f0f3a1e443d080e309ee13ec1ff85b91c7e3f647d88f311d8e0eac7ad851507d6346466c8d1f19321d2c1798c0918b63d76138833506e24baa7adc79f0f3a351c6948d550b86177c73c4f359afa16b468f4f2191a624942024f0f8bb23c3a3fdc7fb26260992787cdc51f8d39d619a8b3e96572cac19a8b469c2310bc2ba4c53a7761fba202c821034d0ae636c864b0cc217dc3cf87650f060ae403480bd01c6036427b84fb18a60ffc2dc84051cf238fc70881891d8d10162a484050a8a38fc7e144059c7e012c9b18fb11cea3cc47ad803b084a04bc10382eb03e6101273ccfe71c7f2dd47904c538f3e1e742ec8dc51d96385462981811cf1314e03c806902490ae63c186d90c96198415c44039e6238441248f0e85731a7c3cf82b909fa16e42fb83ff080602140a28e3f18a63c863cf8edb9a8e16bc6874e3f96ea314e7d881f3080a316c1f58c6296eb16b42d58d0a880b3c3c73a82c11eb5100e3ce86950d161e84026805309c226bc2dd840315ca28cc5508a0b06ea08a42d585032765100e3cf8aba85731e7c3ce87910f4213c415c8abb135e2b945668a8b1466282c1ba86c10e96115411481e50fc90ae63cf879d0eca02140948579029e05140a585d9083e37147ae8f351d9639e471f8fc70806314c5ba83c907960d5c15c44039aee34c42038d6285730cac01b8047019a081c6e2879d0f423b5c15c8d291a5a34dc65185ab25da101413982ea857300dc22a82b91a8632c42d5817925f50ae602384070806330c6a782eb0b560ae49764ed79a7a35bc2038d909b8b1e746e28e2f9c5e34f42de8d6e9c5f16fc2e18d2c9b8b1e7c3ce8d019afa33fe69885c91ac5323e3cf879d187733ec67885bf19dd2dd63cf8f5d1e6a3b2c73c8e3f1f8e081c0668047006e26cc7f3848d1f6a109417582c1057a4f4a4d9ccf10b56339a14fc9990cc228dc345829f0dc226cc5ba4c279af634742d48d52980f051408f4baf9b2e35ec2df8d6c96eb2dd43ce87a107192dd638386ff0f122dd47908baf0792053c0718085009a01446fd8efd049226f25d7c7070dfe1e245ba8f431e420e9c67c4b758f3a1e841ab8baf16ea02140a783c9180d2dd61ab80e30792309a4d9c9b316e9309e3ce87a1180f323c6808cd506b2321a4d9c79d0f4226cc6038cd506f62e82603c37106da2f6a4d9c79d0f4231344d98c86975f1e743d08b0b147e0dc450d4b7593321e0c345829f0dc2192c330863511c628dc5d782f305f617dc0ed8b750f4228fc4c68ed713d12dd62fb81db0bce1e743c887110e0e021406f84f7180e107c6138dc5022a2dd467f8c3f169e30ea5bacb75169e2dea613c79f0f3a309c67f8b6516f6))) (q (ReplayFast.packedGroup 6 0x217254bc227065e4e5a543c2f3069a0aa2535c72f0bce1a8c12d8223067217f411f8a4f91de24b44204a498c3a2fe418842b984b60ae251bc26f05ae0b32515c68f0dc1289e99b887893ab4b9437d49b58d7a1d4c0f2934d04a5211e4a188469333071476a497d83f23c424b4cc5300c9201e403803d00823fbc0639060900f00f4020880691c713c436d486b8d8e1f12403c0c1017e3ffa3c8c1c523e91a56362862c8573088c127429f8bde1cd432a860a816f02dc56c829f016e1f3c3ce8ae0853f02dc01e8043133218d44718695053e129c2d382b915b11c4e17982ae857325ec34f803f00821c4c37f8807055e0bcc529429f8c9629bc56c86a10c6a179c3cf879d0f221e84393829f0571201e39385e70f22276419f81c50f5a12c42fe4707922e23c215cca2912e629a45568aa5152e0cdc11386b908a616b49af429f8e4e1a7c01f803d0082010c2f387910e261bfc1f585af0bf637247198edf11de24b449c87ad065608ec14682b112c102de4cc866111c628dc383868b0dfe1d9414f82b90dc225a438880b712fa0e3c13493b925e604a43c48ea9028a052c7248e1d10d600dc07488071d3d25f605b86ff0e0e28dc4cc86610d160ae437088e3053e25a4388879d0f4225f43e789b507123aca4dac79d0f420d74664497d8dfe1c1c51b868b0dc21c443ce93c31d6633ec3d085e386ee322a05bca3711c6179c4cc829f05721a2c3708969016e178c4ea89b5075215a432586610c6a1e7c3ce869512fa035c0428579191e33bc6708cfb19e233d428286b9279210042ee84d692fb28dc47185e713320a7c15c868b0dc225a405b85e313aa26d41d4864b0c6a1e743c8869512f927562f180b70dfe1c1c51b89990cc21a2c15c86e111c60a7c4b485f70f3a1e843c489d5145602f406b8a49144e22cc48a8823149e38340c383891f35293e09d81a694931a2c15c86e1146e238c2fb89990cc20a7c4b480b70bc61c1c37f87891456035c3ce87a11c0e061c1c48f94945702144ea8a2b028639b49e181831f2928ae0428129019e289c45989151046069a513c4ed09d610cc213842d08de3efc7d683d307f127561cb89d513df035c13547f1924a1fc403249d58f3a1e844ea808502860e146fd81811cc527564f789d502f63a324f7c0790f3a1e847b68dfa93ab01e43ce87a11ed9272627693cb00c926d632586610c6a1e743d0878311a6021406b89b5072e0e247a149b58f3a1e4434a868b12fb1e845d48ce119f633d4645837519a1234e03c826a8bc702dc4718999053e0ae44b4868b0dc2192c33086350bee28dc38386ff0eca0e3c13493b925e604a43c485690af205140a5886b0bc63d3c06781a71046245445984ed09d610b423783ff1e8d21ae2fb87130dfe076c1a682ac8bc71c4c37f82af0bc639b471c8ee501d200dc403c28b04060bb44348931100e04122f1c79f0f3a033c2f18e4d030a177477645e38bee179c3cf879d0bc6109c216886b0516307c6198c25185a141435c85bf279121ae7198e3707a60fea2f1c203007213b4458892510d61fc41768065038a25f2258c8ef125a24e205bc4b10956238c4cc829f057225a434586e10c9617dc51b879f0f3a1c1c34a86ff04d24ee497987890af2107c2ec8dc513923f442598e15016e00a404783fb094616e473c44b189561bfc3838a371332198434582b90dc2238c14f89690e22192c258841b0052178c75f93931d2205ec703461b9a6615ca2f1ca370956266432588e3053e0ae44b484b1083600a434586e1272628dc4cc8661053e0ae434586e111c625a425884ab0c96107c20d80290bc6186c25b817f1bc1186e30d8e151bc2155c0bc8ddc8c3706040bd8e450aae3a622f1c4ab0dfe1c1c38885e32726186a388cc8d12da1e2230dcecb1cfe37942ab818d1c91178e38887070dfe16ec25b861b0f1215844b681430bc5186e64685790bc74c0c6f244b18956238c4cc829f057225a434586e10d3e192c33085e7146e1e7c3ce87070dfe186c258878912da234c4da84af13aa178c7654811925e20424eac7070dfe1e244da84af096612ac393879f0f3a275406b85d91c29275638386ff0f121e7c3ce87910f423d724dac96d09561e7c3ce87a11d7e26d404281431cda060c0c285e3070e3e824dac4ab0f3e1e7406b8e070976178c7e848d3946e2664330868b05721b84471829f12d21c1c37f85e70d3e186c258878912da1c443b2852f0ac6050c04280bd01ba035c4da8fcd1d7e10a409d857311a6249441082b9146e2664330868b0dc2238c14f896912da3afc0d3839727863e524dac5f7084e12cc7068de51b5a04ec2b988d3124a22c4277846f08f60ffc6ff44b18c9619843cf879d0f221e843c18c8d13aa15e404280d7136a27bc25984b1095a12bc6f283a919163e345d48cf1257208a499f49ef89561e7c3ce8e070976177c7e849d589561e7476b87cf19de101c67a461b91c6266414f82b912d21a2c370864b0cc218d42f38a370f3e1e744ea8783191a3d2c75d83a919ea33ec6788f8d0d761d2c2e184552572186c9d088e093ab0ae47dd88e313320a7c4b4868b0dc219842fb8a370e221c1c37f87650f123efc219896d1d76033c09d89d50a5e158c2b9814311a6021449280dd1162372c277847b08de0ffc7d349d5895627263cf879d1e1d25b60a689ee92d3) (q (ReplayFast.packedGroup 6 0x824218825d026a169c23f82eb094e25624e3c36d06f629024c9c6350db91fae05b8ad910ea006c4a087ea92c3079430e49419c56271c19f89668fd7006c4bd87eb13b1218e09a82ea8fd7010c14f8ac7038a0d5c3c98a2f1b9609c44398943100e2a72389c7eb10e5077e38185430f11006e00d873704f21c4a00dc06700ea00640f68dad008200f4021829f0036297450381df10c60cfc4c989eb13c60dec0f291f70476403a431c03f008225744c78961130a0dec0f291f7051a43c20efc06700ea00640f6803d0082010c4a081df0e9e218c4c989df13c61b04111837b0bce079491791f7201e17e411b861d2696093a431c06700ea00640f6803f007a010443189b115ce0dec0f291f7244a403c87882370516486c1dd921e90c70714431837b1359077e02089bf13d62bc457e81c503bd25064ae898f130a0dec0f283432449218e02083432409006e0338075003201cc0f68dad008200f43c98043053e01c400b80150eca0d5c1c080b3023e372400d874f10c625ec19f899313c61b0411181e51282450483c9003033608e49a0494184461b0411a823b26823fe40cd8ff090c7010c14f89f9158d2136360874f127624e44998917125a250c42688631282095450182d293f301d400c806700e607b46d68017023e25ec4ec801500e2019c0598041038a314c56581e51359255e2f388eb10b217f4148863505aa1e1a403c7270d3e179c3c988eb10b224cc2ff82950a4e1eb20efc1e5068647d200dc0410702372400b807300ce047c00a8071016601d400c81ed071e1e4c01f80330036010c03b8a0d12ae270c4cb896514221a7c39386c1067e088c0e2874b18a6077c4ff86c913f2106c057907d20fe40d4840902507660ebc0958425100e0bac83d4a0383361ef24ffc3571442250c4a087bd0b7617342e385cf13fe280c95e89f89b93005c0398067023e005403880b300ea00640f68041137e27ac5788a1d131e2bf419f81c503ca314a6d6c5f11c05314e8fa914120f20ecc0c091c0968315342be4a5d8eae21aa52dc92d10c60b3a510c5e711d620fc2fe823f0c6a272e12b86dc933b47fc8a182c123e92436148823f11e32174421c917108521d656c879300860a7c01f8041016e21d438085f10e2e23c452e8b4114ae26745108a5b121a272c34f872705620abc4f9832b05aa0db413981e50ea61eb41668d6512712d0638485f1070621ac3e78df294cb07945654a5d91e221d42f88ad900860a7c05b8a5d1b92385252ec72b0e121e4c52b899d14421a7c19a890d0f5a24cc4a188731bc20d5c1ba886b14c92436348803d0086169c2538a450b5e292a47ec455257123c6033807510ea07bc2f88071007a0104478899d14b627cc135896b03ca3bc46dc82371d9d23c643a8ad900860a7c47888fd14ba243471c899294bb0cac19e8e3312c124365a0806700ea07bc52e890d068e277a52ec01700e6019c08f807503de17c401f80330082010c5a0890d14ba07941a389e294bb1d947108eff1d9e3a847278e810bf204b41d480f114ba3c4477987831e1124362f88ef71c6607944f148f190ea2b64384870100e60a1403a82fd0f0e18d4021829f1c1a1c043848073050a01d417e8043053e17c447e87870c6a019c0f785e511e228346d68ae691fb01cc03881ac91e31a7c19d872b0f2600fc01e81710b4e1eb449d891711e217f40e2897a90eb2b64021829f007e019c00c804100ea02dc629890d0f7238743e78a57133a28844e585e70d8208a41ba81ed13e60e14701874f04e6296c0f2922f23ee17e430e88f911fa24dc48b887510ca4cf4166832b05aa0aa270ece1d139638e61a38e329c6f1b2436e4e33807e010439b92dc9c3b1f3c486ca53121a019c03a801903da380c021829f1c2b38546f9c06700ea00640f68041008628744df8af115fa0e1452083610bce1af43a981e5245e47dc19882290bf24e5c5fc861c921b37cc3ab886b135a019c3638075003207b47018043053e01c401f80411682276439b827905620c74135869b0dba113c31a8acb158e1a7c2f387930d7a1d4c0f2861d11f224dc486867d044625ea5a0c03f00822d044e14df3807e01044f58b418e6e2d02629cad91be6314a6e4c7b900e60a1403a82fd00ce00640f6803f00820e143e7899d144227cc52d837503ca487c878828b23ed314e0398071035a019c03a801903da380c039828505fa02dc6e48e15143a0e1453289bf15fa0d846294e158eae0e0c4354de184524b026e4c07515b2010c14f8071016e09ac6f0875726e61b1c4358dc90dc138364d88997166a25726e4c03f007a005400d8dc9063a05c434d85990986121c2364de19bc22bc2703d12f20ce06348c34e038c961d6434a4dff9be62b626fdcdeb03ba37e612b824e9be71f3c5294deb8c96379636286dc9bc31a7c3958793007e00f453289bf131e0cec111825b038a08fc4228885127e1eb42d381709bbb377493a48a9922e22a26eec5f924d1372e6e58271145d372e51789ad04520c426e4c03f007a05ba6e2c5410e351c4e01f80410e252cd60e28b3494d707145354dad83ca0b5c7794d3384e20a42668c2830e35323e3cc822906da0c42629c1e505ae487a51bd3a3146d2fa601f8041150d2d3601f8041168309e41a382b0966b1a8c2f3872f067209bc16b85fd163f0a4455cc8f1122e) (ReplayFast.packedGroup 6 0x3b5e3cc93b4890b1a8c2424e91842e4c3a0d1c799034539e63c992ea9c3b089c7484de1809a39e2578c5e9279129961b793b28a1b1e7c28649b580824c9a334c66925d125b61bc8e1c8c1717bc30549558bd226d24a9c0cf279d250e3a8938c926f1e749ba49318d824d0a497c053255524b621984ec92571e8495749258f324b2a491c11d15e1100e19e840283bf1c2c0ef49218f32378248fc21b12d924663ad8a64922f1e649db491582860bf2090c04f0241244e1b6933a920b1e5c9a748f7888e4c7218ac799062917ee2f385fa820b00dc08241c9807207220e5c0390395071e01c81c687df00ec1f743ed80760fb21f8c03b07e1027e01a809e814300d4050411b808e046a084c037021102c602280b083cf01240f341e9809207a2085c03702150fce01d83f2839b00e40e641eb809207aa083c037020d102e025840a881b012c206440980961022207c04b081d18762f4861c917724dc45d48ed926e23b2414c94310511fd64a187f491d3250c47b48c39286230a3efc9150fbd223e48a888e9063245441847ff922a1ffa459c9151209215648a8854913724544594899922a226a3eec9250fb92236492888c9073249441c4809924a2022442c9251131219e442886690bf221442f4845910a211240dc88510350f4647483d0919723a446548c191d22302452c8e91149244648b8910836324b40d848ef925a24aa42dc92d10b522f649688bc912724b4477487f90fe224a484c87f1211236643f88d8916f21fc45b490790fe255244fc87f113d239e473890690af239c42b483b91ce20ea419c8e71065243e47389528fb724c43ed488b9262222a3ecc92f0fb120d649788348df7248c37d488792421bea415c91f0df520a648c86fa8cfb244c33e47f7921e19f21e8c88707a106c641581b08feb20a40d840658fee01923f7c7f500c91fb63f780648fc31fb403240138fc2004a3efc7df00251f763ee80128fb71f6c009487d90fa22144a687bc91bb171c1bb815506261be43ca83150cf61bc433a87bd128a24dc46e859486231e6418843198f320c62189c79906250c5e3cc83168f5b1e4c3d647bd8f2a1ef22c8c7970b2116563cb85948b1b1e5c2c6458f8f2e163a2c9c7970b2517f62f385fc8bff179c2ff43d980a60f62603c04f180d29763ce8a5c90d71e7443546958be21a52510c4f1144125863578960816f1e6c05b457f8f3a15fa765c79b27153b1e3ce93729d871e749b34ebf841a4cc275dc5ef26c93ade01f93328567014c1594eb38f3e4cb2757c05326353aa6106932283e301440f841f580a207d220ec0530839108602984208837014c20d441980a6106220fc053083d1f1e3ce87c68f8b1e743e247c98f3a1f223e1c79d0f851f2e3ce87ca83e701440f941d5808207522d0c79f0b41167e3cf859e86531e8419445a58f3e16922cec79f0b39168e3cf85a28f671e6c3d941bd8bea06f21efc5f307bd02ee02680ba8c6717c43194123809e048a093c04f024d049602781248173013405c40b3809a02ca05ac04d0169029e01e80a6822700fc089411f809e047a306c5ef0c1918462f786108c6317c4318462f8be218ba316c5f10c5918ae2f8862a83a701040e941db8082076a0ebc04103ad076602081d887f3010c1fc43f780860fda1fec04307f90fee02183fa87ff010c1ff43218f420c82191c7a106450c963d08324864f1e84193460f8bde183a309c5ef0c251ede3cd87b68f6b1e6c3da47b18f361ec23d7c79b0f5d131602684c49c731e4c71c4d838f26360a501c04114050a7e355829e9d3f1e7c9c841ef80a207ba74cc043256d3a4619b8e8d82aa4be495a47d98fb2004a740ca2704a939fe21389c89cf302cc04a8e6d812e1a6a734c065020a27943f74e5d883a17cc1ed871a9caf1c6c07e8e4c9cab1a4c116822b0e363946284850b006139363498e4c952b04dc54a4e4d8d2202649a94e49a43248fc16091529c7f38fc8e883a7239538fe1d483ab247d2cd616b8b35038a480c30c91f291571e5435f84bd0f7a4ac445544c581b2131471f43d987b2106a722c7010e121e1271fc097016938e63cb8799197d38ce39a85ef0c1a1e1c10b8a489c3b1b042e780af25e24cd412a4e158e6a19543c24e0d8d46071411f4e038b8e35ea6c1c7970f2a360a6f9c75b0d9217c4325939a9b974aa490b85f92539182e39a92cd0c1537263ad85610e061e225ebc6c10d722f5a3c7cd3b0b8635ea3c6c78d0dfa1e3a629c77f0efa054a578c50b14c92a1e0a281430f1129962bc856294931e143c3815105f92886364845b09b9280e036802103ad27fe889902f0966443a4fcd1df20d612cc8f049eba0da44d40c6918c938f465489e818d20e9258636484f10dc1256636484f70dc12506364865f09ea1b6a43ac2f30551006e43a803f00822a1c00d487386ea0db450e47eb92ca25741b6896683db17a435e875312c1019e4c2896512ba259c2f486bd0ea607941148a4880372764021829f158e2b6405b887500361fac4bd8a5d00ce006403a887303da26b44e38dad038a010453291f690e702dc56c887500361fac4bd89ad016e29744398a2f06ea2872439c223038a179c56c86a70e5621d44a0838f0f2600fc01e80330082010c3b2900721d2483451782711bc221cc4a188eb107e21644998a210bfa08fc14887ad0d1a)))) (q (q (ReplayFast.packedGroup 6 0x531613f822b064d530e08282e7298321bc40654a7884a0f3408394a707d952fe30c81e68c0300d406587e0891f180424783f88a97188c2a5841ca97b031c01a804701d252eea4187eca973053406a9382a96b0e8c0d3447980c6017c02d94b9034e207c41089e5111652d46a0810b020e11e42ba8725001e03bc076874710520fc447585fca973018c02f805b1e433c842b654b78546044aa5ac06300be27944458107001e0fb20e1c1c307e152ce3558662902f227c40b54998a460f341f644df81fe0a2c29182af1835136626c84de905b526441654b187da21fc40054af8892111c0418081060a0bf439b8784a95b529c08354ab887e107aa54c67f0d1a1292a53c87f101d52960a78582a94710ac3f844978e761eda244c489092e1a6aa50c2030072011c097937ea93f04dc0748535023552769d0882aa937023c05a5499906a079aa32c0d328c9525e30383faa92b0364a49c4cb016952460748106a91f18140eb548d8f061612a45c3a705d952260758106a90f131c2ab8418a90b025405a548393ca041aa40c007014151fe419880ca8fb0b040d781e8a8f70f4c772864907f551e63e68cf8a8ef0a2c082880b0ffe20c40508009039551d603c84fc8163022405854738c060feaa38c08f01a602d2a37c21503ad51b610b81d4a8d709bc16b8290a8d30384a2d5467835e072c0f485f70c2a198a9c1c0432705519604780a6a8c7353c2d58d76a8c314142808d4aa8bf2cfc19e8cc6a8bb27544904c6d8e921d1c63644eb84e639e2272c4e500ba13aaa2dc14d035922d647388b4a8b33ef478486191fc1515e2908106a787035c9e18de0a8ab1fbc4738644a8a7050c18254519ca21582a27c22904a13b9621c8ee4a89b06bc0e349839c820a3477744039306100c198833b1639512e021803d094551260f2896c897f100425f544782820492a22c1c520f9510e06a80b8a8830dfca1fc6c10f7950f60c6906aa8771cec1a482790f621a1c193542986c650a2a1cc26f271950de16e8292a7931ca49e4543587020d0ca1854338a024ef27e8c7291fa150c619183250e1a1a3c3e2542f8d424fe2a16c271065a0c4aa15c453090550a608c87552849509e3ab87330f09509616b942384de0b3aa10c367283f088c9b3541d84524ad2a0dc3830f89485e2b49216a833071439785fca82f09bc48e54158cf60c62a09c3430789504637887bca81f0cd4490540d8e761ec2a05c381068a4c9e99193270f6150263998788a80f1d1448e54058e760d3c3d8540386e608a449254018cda1eb29ffc155062d4ff60e28290a7f7140c2c753f987d617fa9fbc38b27eb0d1c9c553f388aa1b0c26053f183ca4e3a9f7c0af08a209549f6c7e90cf94fae72a8326a7d31d8438d52b78d9a4ada9f3c73d25b14f9633b858ca7231cac3539390a7c322ec46253df8eae1f1a9eec08f00614f6e0578954a7b31ae49c6894725e14f563ad93b2a7a7100426053cf8d7e4bc29e5c75727654f2635287aca77b04649dbc56b0a754ed63528fd8a7671cdc1798788a7470464203853ca6bb04fc08f4a6582aa29942c7867526b94e6e0f2824ea72f1d3c46f87e7123a252c33792f0a7274e8c1665391867e1eb29c6c5e90ea624729c5c27906453bb63618eeca6f708b4192537584ae4d9a9b9c227066e22829b3c0af0d8609429b2ce6f22694d8e139938ea6bf020c03f8584a69f09b4190534da26a14ea9a1c11926f54b3e39b92cea68304643aa937aa67709cc1895339828a049299ac50504522992999c85f0df54cb622d85daa64f19fc3438936a6471bf438287c50d1e0c8298ec1e524494c6e03e81aca6270534182530f84f20ab2981c141023d4c0628b891ca5d727943f652e980f21612972c5010a514b3622f85b30b454b2e13c871aa583025405d52bd829a02128efc75923bd4ade20b84d6a5631c6c957c3d707ed4aae3ae86cb0f854aa6398891ca45f2214458521b87d61a8447087070bf5485e31a8784a4071cb42808529117e22e438388c30bf614e431a84010c55477e3248ebb8c5618c433f8ebb23bd47de0db81d2a3e70d0c9ac51dfa66206cc306518d87a6106289ac8cb110d444e39085050ad640ba887c213266142061f6887f00c941fe35887390f5d196e6f084da8c17196c305507b86561eb281ac7e7110d3f0e3588fc2a05f0fac79650258286047a807c1510b09401e1a38326a007086c17e4fff918e237a2c8cfd90b2121f61bb887d11b93fe60e2895690af1fbc42b82629fe318dc787c6a11e1d3cb62d48f2d12093fbe4a28fe7a6b624127ecd3390f593f4635387ac9f9b0d441a583829f8f046c40887e09f871ce496c4fbf8eae1f0a7ddc3510f653ed62fd85291f6323044794fad86a24bd27d3c6b50b621eba7d0c34525e93e6e06c80b89e9f11547a792b89f2b1b3c7614f8d8b6e1ad43da4f7f8d6a3de62db87ae9ee714142d68f6d88a616327aec68d0f853d3e47088a909793d2e10382ea9e8f08540ed4f438e661e1a79ec5031e6311542c64f2d8a523c9e45e88de84cb1fbc42b82649e1f0fac2fd4f0b8d3e1eb2783c22906313c0e3ab8efd8d9e1f0a77cc0d701713bb6111891089b31a3426c4ee587a6107276fc7d90fc12416229890492af1cbc4ab40678fd6019a3f2c6c30fc92d3e3ca8b4e89731b0c25c4e7f809639fa426c3791099) (q (ReplayFast.packedGroup 6 0x9478d8f1f08f2221439e87370cc601f421f84490896111492392492496491429181091016226c447949908ee11ec926901102c6472c27695ebac2212ac78ec0b5211511e614280f321e6467c07c81f7003e005c37e82ad0562050c3bc81bf060a0e3c23c80851e3a06ac8e54f1d828605fcaf58559249d11e631a806300be039c78e8f19087e11242258445248e492492592450a460424405888f293211dc23d924d2022058c23c91caac2b03ec01588852bb6523ab09c1f1243158460bd919eac1f148cb06c3f72489582e1e9843907ed582624884fcac0f110c2be560382be580c9265605819611ec050560382b640448cf80cb08fa580604580a0abff200445b84eeab6b1d7c2eb95b4abfb109c20455fb843e0212afcc4cd017157de22584470dc557d6265908aabe702cc84555f18caa1aac36e55efa2a657b60bc919eabd705e40929152abd3132ca4d55e781e6048aaf2c21926211f2636787c8abc707f40fc923f054647eaa51c04b2945578639b82790a8d577e00b801f0109577600a801d0109576e15282990e355766a60810aabaf003c003847f29620282aeac47f0141574e22380e309f957461ea83f8ab9f246c47c861ea903111c2638545083122be45888af10124eeca408104ab9b12641fb55cb8eb61d6420e55c980960f3484055c7843e198aae2cd171aea16b46c4429b82260a6c153871aa91304cca4455c38122024c34d55c1888e05142a4857cab7f00dc0d3881f104227943f88003020d525e2229496aa430834a9054bb806e52eaadec037026e10cca5d55bb879a186420555b9807a036c04255b79116225aadac6cf0f953e56196835b12413b6e2eb8f94984f56d476d8c26ab6b2dd461355b381d6149ca53559381d60a2c082424583fa564a11ec23d0cda0912ad8c549024556be07581370a4256b608395ab947215b2ad4c4d308314b8e03e92e2a637053c98d94a4ab4f07e40d781caab4b087c10b860cab4740d42c955a189fa567e35784a6ab3b10e4269918ca5df0394977559b807610bc9bf4e35891a0fda710ce210c3238d279dc5351cf523b647688f887370e6c78d83a51e750e6e1cd839f1e293b46abd8ed11e760a34712559981823812acbce1b026e3b02acac289026a0412ac9c2bb05cd56462238584aaf303f49a95575aaea3edc2168fd292fb55e44be8eeeab1f0a34a26558d827604cc71d558b9016041aac4c0d32b0f023c0595585818e560e045809ea8df17bc2fa946eab03052c2c2557f81a2030c702557d851a306a5efc2c117bd55eeabd8e29050e387aabdc28905163b52abcc20503fe3b3aabbc03b00723b72abac43508623ea2ab9c0c7019e3732ab8c2a32a7155be02480451bd13cdeab78f3703f63c42ab7c20903fe3bc2aa4c43d2a9155b60a8843d0b0955ae71a85351c3155a60758a94860f0204041830697ff38b42918f8e97fb2ffc60283eb17f9559e23b851f1a15559616f8be2aa7317bc2fa9538aac74b8442c55619e9a3d1423d8dbcaabf17e475a555d911e2052aadc7090e2a17c42f985630ac2131c20d55598a4e306aaabd5570eda1dbc7a955579ebe1dc47f055558cf6164aaa9c5ef0bea08640eb4fb58d420fac7da55519d6a148c760554f899a51c2aa6c5ef0be60feaaa5c8e70fdd55262f885f30a8a107251bc75306c207b40f28a36aa8f3bbc720828b1ebd551648e85190bf5550e76885f91e8955060f28efaaa7f037c27e553d8cbe1b6a507c7090e021124507553b8b9e34b2a9cc21703ad54de39785f9052133fe3dc8e2f19fd54d67538e9d0516386a7eecfdd1d4e0e9c7514fdd87520eac78a4fc59f8a3f7429a8e76aa67083c0f85531843e0bf2a97c7010f5d0c4e47293a5062554b639c87b6a6f310fc9bc47f38fe615b2a95c89911a954a621f8662aa4f05142a6843d0b014de61099378aa4b0f4c1fd4629911e23522adc62903e1154e2a9855b0e35548e10881f09d6f04fc75b55218366074aa8fc24d243118c6107821d0c6109fe13f822b0641443e319910f0c555476309821925b154263ab9508a417038c07283c6a02b40549058237249d546e06e80e5094554662d99358aa2f1b5c369869aa6af1c649ab55158d3208ac116850ca9d70faca7552b788b613c495b551388be1672a88cdad1bd6503410794f8a81b1b1432586da86930d24a0653b59ee616b49da550f838a4cca372d3b90dc71b9433f86e2928717a44a1550d8e663b2aa85c141024554261c087c4aa0f09bc3aa8828aa0b1d7c3e3550380564cc2a80c7331f4d53fe0a18124a6af16942359356880b1fc420254fd87c217eaa7dc21504d553e6072826a9a670b8c69954f78902138c36d54f58c8e1b1436d54f38d8e3b0aa78c76d0a5153be488882aa66751ac1379332a9db1c1c47054eb8bf61204a74c8a511e5539e10c81daa9cb11141ff46e984de20a2373c6eb0dce1ba438e8d65118e0b3c29d82d50ad21e22a71c2270621538638682aaa9bf0bcc3c654dd829e536e07181aca9b309f408782aca9af052c2be54d58a0e4b32a69c1ed03ca23fc43382d2a9a3198400d8084a99f2d745b185ab16dd533607c80fb29971df43bb871aa8a300ac012811d28a1532614581c6a98f048c442c0fb01f21c6a254c0c501421ff444284b30811128629180e90211127625486850941122e24e848b0d35) (ReplayFast.packedGroup 6 0x6148e54e91829e038caef42a5815a491c21f802b005a0a942a58e9100f23f1c0e981d504fa4c927e3c025003e005c0158f1b1e3e1e0c30d8e512bb60c0a748c017262220760a791cb0c4710fc0168185249e1514b2042a58056492c15281d28c0b524c84544a180f256e4071901108f64922152c2a50c0a17dc87980ad248e156c92285230256011c01b81c3004a005c142827d09420ab4405888f26fe0fcc05e846f2622029c0a69011018e472a152c0ad248e156c92290f30256011c08a8037038600ac0eb828504fa1284405937f054a0ab438180fc854b005c05e93110056075c21f802d1e363c7c0a682f72396198c06780c10c46492484595db0996142c20c40ada1e600b440a82a5249602b4b18447981964922056c5350256011c01b81c3004a00ac1e6852308f2128414281d70bee0fc4444888b112a02b43f644798a6a011c0e18025100a202c44a937f015b102405e84ab015a3c72152c81508f243cc0958047006e070c0158f1b1e3e112c2ad9245079a205c3f08e91112a075c13e82a526420ab430a8737103a103240bc115003e005c01580bd102e0212748c3cd089604ac0238115006e070c01587e1112a3a447e381f1291a39227e3c44b0c2a1924206852f0b013a4608a881782a24cc47244815884a156c9224479a1e604ac0238037038611e4925844b0ab64914748923f102e205429b924f1f8e15f42bd814f0eca38fc1754fc7803e005c05e8085029e472c06380cf01824044924908b099a54fc2378495233e56cc9264815879a112c02381c301ce007c00b811b102a22649bf8409017a12ac042814f2396031c06090112936422a40bc3cd0896011c0e180e7003e005c297811b102e204c40a8615111622649bf8409017a12ac042814f0af2472c33180c7019e17dc808924907de11bca9f4e918896011c0e180e702a21e0caef861b017a14bc7e3481d8a5e15ea40bc11b102e1032152c27d0896009400f801700561e0c46882a50cc639449f4455b805a525a23cc02b005a58c4a4f881313ca04ac23c84a10bee0a140eb44798a460f34a4f955d07e1070e0e19625247d0a9e0a795b883c3181c33141c388f2454c016855b248e070c142827d2c320a9c879881d0562525c92281e1249605443c19638903b0a9c879961903860a142ad924708f2454c01687370e7a58cc92281e12c76492a153d619038609f40fb802b1e363c7c07b82a72bc61c6c90c862503e1078629a806300be128429195aa838707dc01595ed1d22156c923847922a6018c0fb802b005a3c6c78f8f21249614d40e185f7103a07c490c81f923f6525c92283cd23be43cc29183f111122254408840d03c2527a8efc14926561de418146298c5215b240ec47922a6491c0fb8f21249614d4031805f00b6009430a91df06060bfc03c814d23962074af5840e903b0e3c44a881c838711e48a981f7005600b478d8f1f03ae47ec0fc921903e21854312932b21e6070cb1a4f2182a21e0c18141c3879a018c29a840d112e279444581c29d23156c923847922a6018c02f805b03ee00ac0168e910efe0c0c17f808102a205240a6838f249643cc8e58535291e47ec0fc921903e21854adb83fb1e4156de2fb8603248a0f34291840d2b6e0fc2748c1f72bd9156e0fb802b2bda586c2ad876508f2454c031805f03ee005c015802d1e363c7c3bc843f0efe1e0c313932b2496486487981f923f6525c92285232c3a3a4414284a1101e2364b0b8570ac3b11e48a98025003e005c015802d08361074728856109a655b2b0dc55b03ee00ac0a88149249643ccb0c86272432586cb0e46278c4e07c2b0dc02d0eca525c9229569233d58660fb802b2bdb5864928455b88f2454c0fb855b262657b48e5561788f2454c016852f0a66493cad4956da11606348cf455bac7a156c879847922a607dc00b838f2ada472c0a693072c3648640ff9251262203540cc908a8ab707dc0158f1b1e3e052499583032bc6156c90c556d83ee00acb0b956d2496591c297806300be016c01681ff03f249448fd94971e4349142918f20ac8f11e48a9805f00b607dc0d3881f13ca591c04084390606491414284a0ac7b11e40fb87030e0a58f4181814901f9591e23c91532c87590cb22c185249d590e0169641ab5258feb08908a903b20740d3563d8e061bf478d8f1f2bb61cf48fd81f9040a48649bc9250ac770544b1cc44b0b09070e031805f0942148c0e15637893258048085635a48a58ce22283faac63525c922562f887e107230dc1510c3558ae26980b491a305443c1861b8896160223cc1f71e363c7cb12923f028611e418182fd2c46492c46892452c56186c0d581f7003e00acaef93830872494410281ff23f648640eb81f10c12477ab16c01f002e110478b461b871e1d94031805f00b6472c30d81a6ac57589491f96298286589a468cf1f1e3607dcb12923f028611e4b11924b06061d9407990f300c6017c29185752c4a48fc23c814303ee03cc8798f1f1e36588c925852300be039c46854838ae22346a4188d0ac4f14bc092562583ee00ac0fe9616ac470c0c3bd96218f022212b0fc38f035958760fc91fa88f3050c23c80fb1e363c7cb0d921903f247ecaed87610249586e0fb9502ac3307fcb0bd331243111e60fb802b08f249440ff961288f30a1407990f300c6017c02d81f701ce))) (q (ReplayFast.packedGroup 6 0x3a440659011015a2072748c435006e070c07394a329761ff4293924d02c640448cf88ad8116581240ec163294e149c92648158942454c0a7801f002e10f42b7c08501aa55b2250c14f0942491c21e8b408943467c00492510c4e49240a783f321e600dc0e1801f002e00b42509245088656e40429011017a022ca5187fd014211bc1fb44a18096467c21a803703861284808808b019625a4b0244a1a33e02b4ad9949a87e7002492890f3005604a40308133025604dc09a91cb22a6492c91f80fb233e0fcc808808b0ade491430d9247079a12849248627888e3a4230dcf1b1e3e10f42a684e92c42160a2b7c02d1e363c7c22184e9110a0fec39e962289d31dec40a44a19e363c7c23d96050ffa22341f785f70bf247ec0eb95db0ef6153c2bd43f3a1e604dc925813323960164030812900124944012801f0056036cadc843d0886111c923924524920a9405683f3112a22b427443f3879a56ec20592190c2a07c2056c47729350026879801f001202b409981372396524c92540ad815a47ec87984a107e6492c22585850896070c073802b028a054491f828b020a2014405883510624cc490c8e4928cd0fce2508009291a43cc0e180e7002e00b43018107100a202c41a888f0c36189c237856f248a10bcacd949907e60fb492385f7002210fc98893790cc6486430a81e9102e472c06080cf211657a49244817828205347244627801243cca46802d0c06186c311c025014d186e0e180e7017a037cade92488adf039c0168603020e203c46c948d0386007c24892492b7a10cc06280bd019e422c2b69383239614bc0a091530a6614d4927959d248d128600480ad23f643cc01684a10ade492c301c5230a42491492684452b9915be3b281c301ce007ca4987831c7e48fc145810529820bb2250c765001202b48fd90f30386039c00f8107101a21bc250924b29261e0c71f923f05160bb2250c0e721e6041c40788d90eca002401684a1248a11142ba856f085210cc2979247249258bc248864907f1128687980e7020e203c46c87651c210026879948d2022002431184a1249604dc40e80e7020e202c0e1802d0c36205c31394bb2b7a566c2149249248a491c301841909e20fe240ec1c301ce108c22484792975205e808800921e6188c250924b0e0a1c0c30d95df023a03f230dc0e7026e041c405948d038600b405e95bd2b364924922860309f60fe2250d48d0386039c00f8017005a112c3be9473248a12848a9812b0c3602142c180bd297610942169247249215147488fc7249d186e09581c3029e20748e59247084a52f2250c44b291a070c073801f002e051404280bd094252ec2129247095315342c144a1a33e022c00b844b003e05140428061026604d48e5923f1d22128406a861b2492422c297854d248e0f342544623a1e63c6c78f8623025604dc09a9153249648fca66948f1109188e8088623017a189e05f908b004a02ca311d0110012039c879948d038600b4a5d84230c4e11bc311842f2c19188e87990110012189c237948d01ce070ca5d8423005a492cb068423005a3c6c78f8425085a491c924854b1d2222148e5862322a50f9e23784230bee0f9c1fc92448c4f039c083880b0ffe0284045919e801352348798037038600b4004924b026e148c2909245249a11141fb846f091a492406584330fe20ba645884ee801302b48fd90f30386039c0168f1b1e3e112c313924d0a4e4914a3983fb07ee17dc23794770eca53343c19153247e04ac1458105101620343ff883110de072c1748009102e0282a3bc46f089602b48fd90f30386039c78d8f1f2942454c0959639029e05448e5923f018e51daa50c145201f221440ac54f0b01189e2258f1b1e3e189c8a981451029189e22581c301ce00ac08a812b201e1d943c1923f05160414405880d10de0ba417688171c9238fc31394a11d22491c2139248a01f04ac225803701ce525c8e580c72aba0414145900f247d5576023844b038600b4405937f0b0a20749238425084e491471a9248a92f053c2c2549388960a9a8efc5232c1e1264922455b8eca0bfa152c4ab09663c72056d0f3015a454c8ef91cb054a05040168f1b1e3e525c922852324965334b1c42a5a1e602b48a99493291a477c8e58141054a070c073801f002e156ca5d9245017a02149888449248e4924a5380cb2a4f11dc808949b82c64932a49cf1b1e3e04dc09a924b247e5334b0a948f8a9e186aa46c02b29194c8602594baa3bf00b4b1890f3015a454c09982a50386039c012801f002e00ac8ef93212492112404281452496148ca4694bb018257caa46c04b0092491c3139218a643477c15280ad22a6467c87980cf2902492c0a2844b2641520606781330386039c01285232976012c022817f248e4c96845962b249d477e87980ad22a6467c09982a50386039c016807d00f202f48ef92492642492c29194bb009601140bf92472116493c2ab95a8a64343cc09980ad22a63c6c78f94cd054a03e48798037038600aca938581248e14bc2a7854900962214b0a924f0fc2523c99084af112a185420751df817a01e403e81330386039c78d8f1f01b2422c02294bb0a46492c40ad4cd0b090a96056915308462054923855b248a10bc9258145168102b605692470ab64914152842f249600b421692492902493c21f8e911f8f) (q (ReplayFast.packedGroup 6 0x12c27480f321e600dc00480830386039c0168897112a1f6c3f083cd018a02fc922924928ce4042274c4a122a603cc879919f001201fc03d8083004a3c6c78f8137026a492c91f84e9110a1e042c18549249e02cc0ca908a916301fc041857c911f552c32046278112189a40bc009010600b429185212c1e51549224815ac3e0bb2400c07f00f606b2313c0bf01411816359860c8adf0f34afe454b895e57f2250d19f001201ec012818d2be50fce01d842d26fd02b621e80848013002405691cb01e657ba069c423086a109c92892471e363c7c2168433248a0fcc92540ad8012051c05680d32bbd0fcea39854b0e35034e8cf80f322a603540c6908a815b02b492480090056108c069924b089610f42219251248e49141e6810f02be056cb01924d20221ff423e888d102a0fba183c77b0f024caa069c07d001203cc8a9919f004a034c9238191031a4c92069c00901e6454c211807d015a49248cf8025005614d41839245088a49440698895031a422c7e380b50956103a183c0f322a614d4211807d004a0f340698895054a1022069c7f92c0502b6004814701e6454c00f80170c4e038cb16924b010a49142118449087649449238535079a034c44480ad0a3e057c92640d3805622547e3840c815b002401583f10bee17e48fd810f03ad00260e180e7003e005c879800924a20fcc056924b086e034c18384a1028215bc92480e32c5a0214922843b0a464c84923456f81a612840a080ad249643cc2b78523248a18140258045248e422c21c80d52bbd1816879919f094202b4925856f060e0024928843707e600dc0e1802d0fda4eec302807d01b6583c808846f2c01181687980e7004a034c8cf84a1015a492c1f9800924a210dc0e18307006e4dfc4058105050a00ac0e991fb051648fc30281932be5181698389148adf034c2508141060e002492880ad249610dc1f990f30386039c00f80172976041c025804500020014405924721161ffc44780d5010a10e492296052a4e0fb2250c30701a6467c0049251015a492c21b83f321e6070c07391cb094249242b792450a46520454a95bf00f21d943b9838f060a48fa2b7d19f086e070c073856f2976012c022817f248e422c92785572b3915be01b81c3004a15bc03e8439248e0a9473f456f8a4249348cf8437006e070c016960f23be11bc808808b01421ff440094a3116e491c27384ab02fe10642ab924e894305bc879830700124944056924b086e0fcc0e180e7004a037c25092450a4652ec02580450c0a491a250d0f30386039c01684410922583ca5d804b008a54fcafa9246860f034c056924b21e600b425085230a42491492683072396033c0639249202211048ef4307828258b40b183068ab7033c06080c72492422caa790108943002492880ad249610dc1f990f301ce041c40788d90eda15d223cc5230a42491492684392c16477c246830788f24042174c43b09961062069c00924a202b4925843707e643cc0e180e7005a454c02382e9248a148ca5d83070a5e14cc29a924f248e034c21d924901960314808908b09a651c2183c4370eda520a174d153008e002492880ad249610dc1f990f3006e070c458881723960ba4250856e85d310dc18382e90ab50c1e4588047006e070c07384412492033c3f0937f080a204440588d5071e046c082857305ae0a143b28307247d0ba6290924d086e00dc0e1802d2c1e477c237848d2022492406394a305d1156e290924d086e22c402380370386039c01692470872477c80880c71cd24dfc91f8405101623541c781050ae60a142ad48b1808e00dc0e180e7005a14bc2998535249e491c21c841901a612ac26387f129764924458960f08de139a40bc00924a202b4925843707e643cc073801f102e491c21c8e912022058cadc924d029a148491f877329053a4640b92470872454c023800924a202b4925843707e643cc01b81c301ce00b4734923f029a577c05e80d50fda52ec84593bb1d2139a69238439086e00dc0e180e7005a1dcca41960f07f617dc734852124925156246924c9cd3011c0659454902f454c023800924a202b4925843707e643cc0e180e7005a205ca4f8813102227940838521249a058c808860124921104246960e902f43cc004925107e602b49259153008e10dc01b81c300563f1c7349011102e422ca46924909660314207889f913e0192a46c02d28ef1104a33c49107ed205e015800924a23f1c8a980ad249610dc1f990f301ce540c90c8e49102e0b2498382fd050a51c408284ab100a22542074e6980564cc48a9804700124944056924b086e0fcc87980370386039c90c8e49102e0b24983962d05fa492414280cb1cd13f1e30a86192c253a46b07808908de028240ac5f70bf2075c8fd44a1819e1fca069c419098e56a492480c5211502b605691cb0942491c21e88151d22454c0a295df01a658fa748d643248d20761379134902b15342a2964522a5034e069816e894302b48e584a12492111c40a9153028a577c06c963e902b02b48e584a10adf492401281852c22493c84584cd01b202d2250c3f3001249448798037038602b48e580cf29462084215804b01ce4dfc4058105050a57bc05691cb019e0fcc0d3838f122a38fa056c3f300124944879801f002e053c31392490942454c0238815248e15bc0738443248a) (ReplayFast.packedGroup 6 0x36b22c8c4530b5a1642a7ac7b50f6619fc37e87c4a9a70ccca6954e384e20ccca7145fd8e5e21e443b870710b617f43b78290a9a709c4113831110f221dc421885b0e5e0714706829104ae0b541e153ef8d864fba3f2c7950fc953462f495cea993197ca6853eb8f424faa5a7c5e9169d18a62178628a90704dca4154c3884a572214dc1490535530609a94c2a77b1d549de53978f2a4e5a9ecc79527b139563d08e549cbb014c72e484d8f2a213249ac729126952fe3d095e0a8a301cca2854bd8ea6534aa19c59726b140be3aa943294cb171c532487d8b8e21f2796c5031e5926d6396902e841b08344da548584e65212a40c6cb2901042e09a810a9e2f013c78b54b9826a564aa5bc4312b75528e0fc958ea943087ca5c549b83fe52faa4cc203299151ee222947aa8f31f44a3c41b18bda06c23fac5ed0fe90f462f583d0925b034449652e5828a4b920f0c21903c1075e10c81d6891f112424744c9887e13226a2c3531a89524e09f95e69e43087c790544d83f25132a48c149296d250e35d8942a91f1aaca7a54878876521a058c0bf0161523610a81d4a79f173c9e749238eb6248a489c7991225463621c95249d7f110caa646838872463205bc683016d06ce0d98ebe856710e41594ea980823aa2a42c22706e20c42a40c75d221d43ce13e90f29a6721ec3f385928e4b1c9469953e7a7ce339aa39c1372b5938ce32a8e32a8cf1d5c763545788be16cc2d054558fa6339a9f3c7d31aa14f5eb05862aa77f2d743518d4d0d4e354c3548d0b0b6e41fa992c3511d954c863e78d54a60f086c9df52ef842a074a972c54f02454b2e48d8861059918161fb860507f54a8e21d84c7083d078622281e0881314c4204952b0ad9102629884af08114a7e041807d03aa009c053525183a64f9c0ea524d810601f413552498e6a1832736c0d7016a5214736488d8d921b7c303c68509b9075e30381d687db03ac09b9456800b00ec44687f1000a0fb2085c28b0215491e6be87cd1af549162668f9aa4330eac0d351fb8752069a8efc75b0acd1246248960a8c43087497744c98c42132420d50f384f600c2272c8b709c9404607284fca01f133406c84fc9f8f1b2422d86af0d353c7e35284530b5a120278bc1411e2d3c7613982d327ae0c42314c62907d93a463af886a9cff1e849654e6984f609f49b44d458b6e125a610c6af14422d0606b8de0926b16bc972481788a212022aec7030e161e220efc55f0eb6077c2ae48158be617c438a87090aba202621d841a8d9b1ecc399873b185d180e358952c8ae316842d185070bc1156e325878c89d31c1c2ff44a98a0e174c2ce44a1926a442223cd0b9254612cc94f42a58d8a18aa0e1c4070c6e2bc207dc12b2921034e9bf88d50ae5002606984a122a6002403f962681a713a4250915301e643cc00480e7054a491c06980fb24a2086410f84a923f648fc925828b0386042440788d90ee215c20e1c00901f64944109921900920a9492384a92496034c27484a122a603cc8798037233e020c0e1802d08f2180cb0787ed202211bc9dd960081f70a9492380d309d212848a980f321e600dc8cf80090106070c073802d01f6492c2ad92450d9a085c106923f24321dcc024948308f2583c29087ed08de49349dd96368d9b156c92280fb24960a9492380d309d212848a980f321e600dc8cf80090106070c01691fb0d9a11e4b07852108de493424c90112c021ff440487f12b26012491f821124311b3607d924b054a491c06984e90942454c07990f301ce56b230dc6ab0c19156e250915301f6492c07990f30a460a9492380d309d2039ca4180fb0eda492a1f3c5f91a8903ee31a82a5248e12848a980f321e6002403f8083005a3c6c78f861b0a9a48fc2c18419083a572c36688850c5a3a6439a8737041a49148fd85f905163082069c4a122a6002403f808301a6494421b8b412495034e01684a122a603ec07c80d32492017427480f321e6467c004807b01ce00941098219043e48648fd923f051612a492588170212202c3ff88312b4e0f9cb00842f202239fc92244a98942454c07c80fb001201fc0418f1b1e3e532c25442a58942454c07c80fb001201fc041802d1e363c7c1528429084a10ac925924524a2532ca39900e854b12848a980f321e600247349219042248fc10691fb051613a48cf8083038600b4ac988051016225441882a5249e156c2048011079a072c92285f707f5156e004807b004a12ac25d8f1c854b12848a980f321e613a40048e69243208348fd8211247e467cac9807b004a156c25582a51d2249222adc4a122a603cc87980370386012c274880b26fe156c8e5880d10de20c44028895001239a490c8211247e08348fd828b0426494403f807b081e102400881cb0c6e2052734c00900f60094af9800900f6009473484ab054a12ec924924f1d2313a4250915301e643cc07d800900f6020c07384fd0d5e4b342ef85db0d8e152436e924b043e205ca418771247d39a62509153233e012c27480f321e600dc0e180e71cd200442048897112a27943f080c52492041c40b924b2b8206549274e69809613a4250915301e643cc01b919f0012070c734840f081218641e69251248a086410f91fb247e3a449bf880b2b253a46004807b004a031405f9249202239fe24880a69cd312848a9919f011a))))) (q (q (q (ReplayFast.packedGroup 6 0x1f4c35787231a8a35b41ae85010ad61d1c63c82df04e63b5e08c82cf10c2246c7a894ff1cdd29ae7be96b32135238e60f8d672a562d8240ec6350d29206e38087b086b7206c1ad87d30d5e1b1cb5e8ed7103a16dc3da907f0f5e0d2c66086fd167e2fcc5cd8a6b1d8e18d447185da903b140c3cb87650af60e3c3918c311ada0b8c2b587470b820bfc63c8f51103a4d0a76bc7d30d5e1b1c3918d451ada2dbc2b587470b8231e45e9822304b60b7c9a188c911864cdc493966b0eea4e0469d481b86ba0d6c3e986af0d8e0e3c3918fcd0a06206c76b85b70f6a41fc19596bb2d6e13c44b096af043a1b6a76bc15506ba1e646188d6d17a609c4196942d0e8e170411488772c863b5a40dc7d306ba3f340aa835b0d5e1b1c1c787231a8a35b42b587470b822f4c114881b09e2258436d8635043a5abc2d393fb11be239447793a50eea0e749ca481b86ba206a7e6c6af1af63514b5c435b86b63a441ab86c71d8616ec76d87d30d5e592cb5e939d0b6e3f343da539daaca30c463c874904de4e74b0cc33916dd4e7669d8bd316de1b0c057822304b64e74b0c884b266e359444182cf02f20eb2b5ecd7b197216dc1a587b4ac971d7c35786c71a8a2b6456e8d7b1a76331c1a3827916de2f4c11180af0d864e74424935b27d63cf439e85a72c955aee0aa85032cca5a944728227274a50b459256b99af616dc83f96b486b73a441ab8edb0fa61abc40d8d450b6e1ed483f832b2d6a05541ad887b0fce5994b5bcc1116ae54ac69a56b5984a2d8ca958d74903735ec69d8bd30a060554114881a86b70d6ca168b84ad674b0498a56b18ba63b0a9c0c4f127015abead180a504d55ab665c966f19455aae33c891aad530d7418855a18b66568c2ea96231441512e03b8043007a01c4ad0944aab471abc27895a2ac972f4c3cb86af1b12179c351958f1a7613c422d849f094a463405280a30166136aa15c50307d6592ca1556a7ac1e5852b09c4f108b6128a40dd6130b8a5a94b0c88e5073e206c0d056a588aa05541ae85c51dad5a8e22083fead430fac660569f8d4a345ab2dc1552bdd591e3cc874906b209ccb23965aad3b053c0d646e98e921ba2b4dc44307fd34ce113832f06ba34cab4cc5470af558fe281963e8c27010c0208612ad2f16ec2c6569582fe06548e890912bfb03546f0556585c65592752cea523ae246c0c895fc936b140c4da5693993216a465c56918a1e4b32b47c45f09495a3649d83eb11461202b45c5e90d76115448854078bd2501a96ad2d50c19154e0298e510aa603f2b44d60b25b15a1e348871aace709cc3949672ad0b10dc0694e558eb61cdc13c8e55200d5a0e879871aad031ca43c986f78a0258f233cc6790dee0c42b39c5012ce559fe2de88fcacfb16ac9fd55bf8b5656fa803c279200d205e1f5881697ff2ffc7cc567b885e034ab3cc7590c5559861f59660acef063485d56758d862442b39c7551cf14bde97088db066216ac97b567180a2014c31944eb8e9213aab37c5ab2cdb171479e566b86ce4d9a9e2c17f02f6163433d825089cf4f142735669abde05fc482566781d60412b32c1552c2558f62f4963cacc70f84227809b094d3346016802f19a13ec67d885feacc314b4a1580ff2cbf026c0b7565d8f3209cc54b875513a9232e465887a86b70d6c1148314acb70d6499d54e9a9d250aab2cc5291182221ab2bc6a9065a1c8c0e283eb0e4a2ae42ff56558bd21aec488420d841a0aa2b29c5070e35594635d890aa85716a4a1543f5805e0fd4a8e564f844e0cb411f88f10e4958ee391963aac9b0fec24e564b8a5a026c07f8176ac9351940b85647ac62591643b85932c8719dc48e564187d6495ab1fd6312bdd58f63a8891c8fef224c3fb563b8bd21d14add56378d961d743165635944e4d9ab18c79911be239448e93a50cf20c62b16c44307ed57be2d495eeac57055476b533f8f3205542d48453267d589613987492069588e05280a3016534ce28181550b52114c69992b4ac430f5cb1053b78e8e4edab10c44507ed568e22d84a4a62b1abc98a4e858f2e3a14ad1561f8b5257a2a0bc749282d5876b05860e91a701fc469561b81ba029a99fd33f2bdd58669b3961326b62122b0bc6a91221585610d826aac27140c2e284550b2958462e28904ac1f01ec03c8304ac1b54549ab83268f970ca434786990f96580e38585a4abfb218416755f58bd21d4c0f292caabd31cb41f595e92bdf140caf755f384de40d2af7c4530b2557b687a92590a46495aaf5c82911d557a6a7685feabcf409408f81110559578e33f868d093d578610d8304ab9f1d6431655bdaa3a56f41fb43d587aa0fdaae6c38b06451846306861108720f4c35983f6ab9705e4752488f886a223aae4c14b0225196e34786930d32196aadfc5030b250f761ee85108c4b5484312860cab7b5474041844503a61832addc7970a06246aadcc305055d56de3aa85e9080e534444382c9119614f2a8ec6132a3a074aad6d3a10c3d56ae11482732b530794acdc2cd049e564e99b8864a9c31bf4a70409581760254193558f8d86096c111955caadb010403a803f00e64c2c15443db805e0f6ca40555d88aa4fb49b3553fa98a0752a96c6ad10d61bf43d8552b865a0714a7195630e49549e19c825b04463832a92c7570f894e4e0f293932a0718dc0f64dfb9bf6) (q (ReplayFast.packedGroup 6 0x40bc7aa8f5122690d664658293071e492c1aa85b52a560d64149859f0b421c2c7ae4359aaca16ec1ac8bf3196231241b18119205e09bc3a382cf10ce23321acc5bb24960cac39188e3165e2d843a4835904e640bc28096ab1189238e3b2857b071e492c1aa956505fe0d6c391907f11c614042b58f5128be59745f1965718e5238e635835911c554ae1aa85b524b1232e92583532a56492c1a987232ada5afc3cc88cb0fa64aac63c8d6d1b1e09cc54b8501271a21daae5d5cb18b5232e2dd87d318f235b454b850111964ef2ae5c5af18f155b614993d78ba653ca9cdc22304b64e6a925d3d72495495e2da87b30e061c14ae5524bad96492cb0c92570526401c34c822104f20e3cab696250fa60e8456e8c7917a635b4a8a85010b7617549de8d3b119258fe99b966aac4b141c2e985a4a4b312a434696b0a4975b2ca9587652c4a15ec1c787d317a631e46b6825b05be15ac92596a724b1589692b82930f3e0e3c3b285070ba6169434286990d1a1a4480382ff2aca496cb4a91a4ab9716d419386990b4554ae3e98b6ea4af1f4492b545f98b63434280965ca843010401f82b0a4af0d6c92b8d1f19925b2c5b892f50d5a362c3d896570e7630ca92bd25727af0a4c9b0c6ad0b6a1ed292bc7d305261c8c3b2945f198e2dbc36396b10af635b4280856b1ef6597463c4f57a5c2538a149c7d10525105e20b910e85270a4c3918f5724ae5b2c3568b7106961aa41a48c3325ea362c0e293f911ea2114a938bd4a4af3d5c9eb93612842495c9b0834b0525495e97a85a90f2e0d6c39186c70d5a5b7c3d886fd0f8653dc2dd8c2b16d20ce492b5421a6c24f5c7ab829306b60e3c3b28c2505c61b1c17f8b6306720d2c35692f52dbe59046ba53d7852650ec9b0c7d31eae35ec3e98c7916de2f4c35484530f2e0d8412d822323a6363c95585bb120a238446f9337118e59ac8178d3b0bae35b2999c25b28411c963628724a4cb1d849f551d38bd21af40f293609eaf0a4c1ad8f570fa60d2c68e4f5786b6343c28187971a3e0a4c39187d31a3a2edc62d86c70d5a4bd43a482df06c21ed41a487b11a2e169c60486fd0bce09bca0b87c32b764b2c9c988df0b7623140ee8d191e7a40bc3198d03082e3432149c7d105253a9631a86471e1e3302742c3eb18551d9e2df91128e4b191c9eb92d88cf317346b1429386b61c8cb1f82931a3e35f466487970a0619e41a98c3316e21aa4b2b8d8b0e721ac45ea82711f2a096c43b964f280e06fcb698d908cf335f4281879706b6347c39192f51b160fac35086ad0f621cec61982710cf23e545ea46798bce21e443b8707123a1d9c2fd4293ac7e4ccc1498cb906b65a4c1c787650d8e0d4c5f982e305fe19e43568c9920fe5b7c66083eb24c919e63918765071e0bfc2818bf305c63124137874906b6326422981651d0a2fcc624826f0e921d941c782ff05c6140c3cb835b19321c8c1b1867911be2414b3485bb1d4919e65f98c4904de1d246b296af2b960b3a149d3332c7e1e641c787230eca1ab41a982ff2aca0a4c281867920fe1ebc37e8ec710d616ec1ab87250b5253dc4828f572da91c961ad8c091a2e54ac5a946798526140c1ad83532aca1d941c782ff0f320cac39185a702ca1c94229962504e219e43a0875f0eba474c1ac964710ee2484a718b16ac8f1d942bd8723280e24746b4856b1ea1474e3b2857b04e21e643918b2f18d631d42b5963d23a621dc1cb94e28cf31e64763886b0b760d5c2c688df11ca4e9433c94e3282e2cbab12c72306b6140c3928d3316491c9662d81552c8d0a4e35683532aca1e64195872318de30943a4835904e65ad45b18739152e21dc42d88ef0e4a0a4c0df860d0c6a191c3ba8d770a2e4e32999d63f06b61c8c97a96c30dfa4cccb498cb919323304a7bc6a107d6114c36386ad1d8e16ec48288e10e0e228ca7b8f0ea6671cec37e95650eca0e3c17f879925ea0d6c39186c70d5a3b1c2dd96df2dc2140c92b832d181230ac5f189050bce589292bc5032aca1d941c782ff0e463ce492b9333120a0facb6ac8df18e6505c6155333aaca0d6c3918c0918b6345c13786e90e924ccc42c89270bf25b5414956e19a1e30946ba832d2c815b7ea7283ff08821b6aa7bc63529ed5b0e765963f86b61c8c3e98c791a3a35ec663874906b209cc0aa963ea8bf5b0ca2f56dd8b863cf2b6dd35b27c95b6636496d789e21b7ab69c6470c195aae3cc92c32d5554ee2e6953aad9b1b04b66435b86b64dacb69435bada60d6cb6b87d1199230cc2db907f1b162dc4a9586a3038a0e54b2752dfa5be3cc2b6bcd452da55b562918774ada70d6cb6556d1ab762512b67d6cf0b9e171c69856cf9afa171469e56cd8d7e2ef2b0cd6cd2c3230c2b66c33b067a2c923c7c78f1b2d5b2e1c794790fa6365ab64c43f0abd5b1e2f484552ca15b166108960ad870cc4b60c32f16dd5afe3e98cc6ad7b1d7c2e987c69dfb175477e56bb8b764aaab5ccc31282e31e2b57cbf3282e31227e6c56b16c1351635a8d4486b73f34363835b0fa61e74b2596aead6f00bc11756af8b662b6456e8cc7255a3a7c98a538186ae21aa7e6cfcd06b616cc18487650d8e5ac42bd87d3071e0d749c0856b05fe55941c19260ac973e9ca16c70325994e76253939589f20fea9c0cd6d20fe238a7e6c35b0f321d9436396b10af6) (ReplayFast.packedGroup 6 0x512213ac0130eca09dc13a8d9708ae15ec6b684e518f21e64b8344e58b9a35b222bc27516de09d413b8d9718f21d2430f84571b1e1d8496386c51a761afca6a8d1d0d521394195834d290a30c443c82dd2dc25c3c79f8d8907764ade355969289cb34746cb8d3b0d7e1394b8785e71ec2362419986ab0e4a1cf461844e59b2e34ec35f84e488af4b1c13a8c7904ee365c22b85b31a3a1ae42f487491a765c3c272c94911c61ef222bc6b90bd2141c9648d3b279e2524b8792cd1a3909d613b827508ae1f3495b8b710d8a187c19b84e50bce3d846c5834d0d56191c61986dd05ba0eec79f52b78f9a36442f48b7109cb1d243cc861f0e461d941138337062221dc9d2885b123a24fc7e885130a32146c272834d286e30ca272d26f24d24404221958088af0c3413bc2750f32115c13b8c7888af1e6495b87492d7a4ebc435857f0e1616ec2ea84570eca15ec2728799044e0cdc188887910ee4a346b48d2d0d76585c9668d0ca56f5af49d784e50e4631d463587450a0215ac48d88c50afe16ec2ea8539080e3182946c7232e194a1e0f293ee88af1d942bd87992e0e2d8213ac27318f209d4b5e830d8f9a31ea13ac61f04e609c45f1834d0eca15ec1864013802609d422b8cc7197228c473cc7cd199128c69d78cc32c7623142818e910afe32c42dd93bc88af09d43a480131c721c8c22b8d7b04ee1f2eb848d9684ef1d94748857f1ada15ec13b44578e921c8c3e684571afa140c2d596571cf1115e22b87230e9215fc2dd87c889cb1d942bd85e91f2e15ac6b444578eca3a442bf857b1ac609de2dd970684eb004c391876518f231bc62485030f9a31ec748886b0afe15ec63587410b7615ac0aa96b280271f2c3b292b704ee09cc13a8cc7145a28c42d587cd19923a442bf857b196216ec2b5928d0b7211bc99388c526b659fc95c8ca308b2115c278801309ca4a1a993c5bb0df24ef295bc26d0c3e1d9463c8c4904e22f8c1a687cd18f621ac2bf879d1d221bf43849699061b31ac2b5926f061a46ba443d55506311f2e65c827318dd1e3e6cb85bb0f1e16fc95b8d6c8c3f0a4c30f87cb110e4b5e2c383092ddd221e149932719f633c428187970f96187c62887490e460d2c9b5971125ea4b5c66c8b4b19e6169c22986a90bce0fac44388290fce229447596dd09023c3c67084e30c6a4db2993c7cb0c3e0d2c9935711869609b4191570f8f32089cb0bc4512c2d5c36280856b1f2e2472b85d5eb1e1d5b9e28186bf0f7a25149ad96ab2dba0cac2d387b49fe31c8c7f847cb85261c8c628874919161f2c67d970919e20dc430f86ad2d6a16d4601907f2dce33cab84c5c70f911f2e1498c8b2e161f2a9a5d34b04a907ce10981f28f970a4c62887490e461f2467896bd0f320a4c3b2857b2e1233ba3e4c36f04e61e6428181552e0a165433d867713aa249230fc29319f2187c3e68cfa8c3f0a4c7488cef0c3e33c43e487caa0f71ba449947cb8526187c678970d19163a44677850119f2314439187cb118a4ef23e5c5ab26b61f8c95c866b20f650c230fc2932e1a322c7488cef0c3e16ec3e3870d0f95187e149850118a24ef41498c510e9223249d093af19ea15fc2ea8ce10d76101c30f81e517511f262dd85bd0f923382b86c2931d2233bc3b2857b19f21e4cb84970b8b7615fab84c29318a25c1e139856b0a021d24391836f277a3e5c89a570586de09cc0aa9630ae072fcca058c32ae033b6c67056ff949e3832b7ecab905295bee2dd85a4aac709c411381c5062e558c14a56f986ee538ab7bc02d005656f2b7ac5c71fde5102b79d36b19b15bc697a8d74addf33c464592578696495ab76c3512dd71cec76556e986660b92b73cb4b2dcb1a8cb7056e386a25b4a24bc353092d3c9e48e88df0b1914ae2958f270b195b86138833329c607142fe56d586a24bd46ba86ad2d6a3094b6a94d316c55b561ba8bc8a9e30faca788f0e8c7b1e5431e482b8d5a5ad231ec5e90d7253ba172c271044e1d0c3ca85e70d46071441586fb0e0e210c42f93a5283238341218291062218f431d80c905ca0dd442b56d38d5a1ed2b61d2e111d557a61a886ad280a4bd43da8c331b16169c2da85b71afa347c0aa86a12bd25afe0e28b70ac8705543cc94032c6221dcb218594ad6b1cec1a987b0ad671e647cb9631123a165443b9414ad4f1afc3de52e786664b9ab4acb4109b55a4e32386dcaceb1b0c228890aa7db02bc36182571df24d9c70493ecacd71e7c2d98fd72d6642dab34c1c5100d4b9e7cb92e6acaf0cdc5b85651ac9e2382b20c1550b564ad443d93a50fce24fcb20564f88aa59d2b23c7c50f8e1b3c2ed56418f5a19acadf56258bce141c96692c71a3a34ec3508451060156a62d99512a5b31aac96c556d8bd25942ab2c343064554ae35c861e8e8f1c8c280856b0e8e3dec48e545fa5f231b2a0ec33716c5492e97093fe9ebb035405a4f558bce3bb44704c6d86e650721add4e507fe110436f43598d5a1eba149d24b05260d6c1ac8c6d069616d41a987d120fe33245b88d1f1866595c6c54c6d86b25b2a471cd970b9e34ea465cae515c200c21acd24b06b20d2c1a395652ada232c3e992ab16de31e46188c6d17a6363c137822304b60d8435e95a891971d941ac924b06960d1cab6857b2aca0e3c17f87230b761f4c63c8c311ada31b413785010ad6))) (q (ReplayFast.packedGroup 6 0x2f5c61986b30b7233fc5b846b398660d0c3cb8b71272224e4a0b85e70d66362a67fc33f27223e0483d43f58f9a1c645e986c106f62b6456e85030f2e161c3a480130c3e1c8c1a1827f17ae30c4137832506462dbc110822d0e0a0a04018868707ea16e46138d1d1f3a114c35494ee87eb1e3c1fa8d888f1f30c413782dd0d820dec3cb85870e92179c9c996b91b1e251c3c787bc97af4fd40094a058ec21452359c6b304fe0c94191822d0e0a0a041fa88ca9253104c1ef48f98dfa16c23b3c28106451c663b392470026187c1a1827f27ea0c9419182210d0e1a3c34c870504da1c3438c85a32a3a4b342d285a72c1616ec88782e51b2e2f546198b711a3e36443c993910bd21af449d89392c2e5a0469e92c71add0b963a487cd18622f4c5eb8d8f05ba0dec0f282e50f791d9e92380130c3e0d0c13f93f5064a0c8c0ec86870d1e1c6496687671b2e362c6198b711a3e071419f83eb2dbe481a3b3c7cd1b1230c45e98d1d16de0dec1f581c52dbe483228ac6470d8a1aac88785150d2916c635586471f4d14560d9961c8a2716142b142e59b460b32128c50727d1004e30f80130a2a0b9412880132bd2187a172c61f00261ab4a02825105261c8c3b382e5141228142898be285cb187c0098fad04a20dc43b387430c3e004c17285b104e61ab4a028c2d184a30acb1d88f92a062e123b3c61f00261c962da96e28b630b7413985b11b0a2da45e794e30c4b079443b8d65059916c616e82732dca2dac9c98b1685cb187c0098251275e57a430f80130d5a501412882930e4616c45048a0517c60b94289cc6f0a060d4497a8c732dd22cba172c2510c3e004c2d882930e46144c63585010b6a1ab4a028be3140a2824b69907f065631cc1728b2e8a271ab4a028be30ec22e441ba87250a262cbcb728c728b63187c0098fad1d4a16c47e6861f00264ebc312825106e209cc3a186c50d5a50143cc87231f2e498448e887719fe538c49484f116d22d843b38b5292533f3400986ad0db618d44944fcd8a0614046b1492984a20dc47cb82dd04e61d0c49492609f2f1d942bd85e71f2e15ac6b349298f321c8cadd891d125221dc3ba94e31f9933fe3b2857b0e86307c6128b85251a16fc36088ef928e1ef2312c7650af609441b8874300261ab439185d919fe4a3c2b58d63250634b22d8cea50d8a17c430f80130d5a50143cd85b108ca1a6c110872511de1ce432385130c4a3e9eb44862e91df1d942bd825106e209cc3a180130d5a1e6439196df11de21e443b8707251a34346b383eb1e1e1db493f48ef84a2004c99e832b26c116c675286c50c3e004c356940504a21d942d888ef04d23e9c39c86470a26523c312909e9f4f187c3b288ef2d9a09a41b882730e861c8c7d392a30a0234346b38b610d425b82951c2dd0eca15ec13987990e464a8c6b38bcf16d215ac11492e6a54709cc36287990bce4db4965863503ba1b6c84fc62f087613f27d3cc1f1822140495145b18eca3a942bd825106e209cc3a186c50be2004c3cc879b08be16c47d393152da61c0c110832b0b3a4cf42dd8877274a4a344a696a71a593a9684f82510e86187c00987231d494db63cc85e710521bec47593a51e1e4c9ea718b52a5471e645c28b251856302411486a30bce1144a77509f8ec209441b886c50be2187c00986ad280a1e6c3b292c72d9a1c9428996df11de095c1338b4103b6427c6088d3516ae0b74a6981c50776480284fc371213e0dc49e78949128a4cdc96194e3162e02bca27509f970a30ac60480af07d6427a477c6c50dba1b84326864f11de13f2941c37104e6170cb73526184a2187cb6a80129d4b5c24b6a48ef80f2038c18183c88e4b16c4b7142518c3e004c128851586a254b2163c2c7189109466248cc904a20b1e1bd8b9a856b173481742519992004c30f82c70c3e004c3569405056a32e42818c4917e609bc16e87950e921c8c2e393970a2a095c5cd8b3f0d8251041118949128e4cdc6b296af04a20b3c33b818d0b2914562e38503272e241464c86c5256e25846608ca30bce5b449e742b58026187c15a82c799862e6c62486ad280a2fcc13782dd0e924e4c7d68cc0856b312430f80130d5a50145f9826f05ba1e543a487230eca1b1415a857b196214042b58f9724c2246c965892903ba1dd431a86dd0c5a0eec37e8eca856b1e5415a82c68a271ab439c8724882b312413782dd0e921c8c37492cb11d607747528694858f312496393cf19450ad63b086c51892187c00986ad280a2fcc13782dd0e921c8c4a489470e0e359447782cd03ba18cc34a84150c6a191cb1987751982179c78796af1932145428985b12501004e00982b5058e004c1b782b4946324e4499891d11b64f92163c37317210b161b68bd4856b004c3918cc718921d2457882c51972140c363857f14623a442dd82c7056a32c49db856b118a230c9ad89272cfe24143ba8ca3193218d479fc4f126ed0b163c996bd1962140462487490e4615fc9d785bb0baa330c65186bb080e56dc9de82c51cf356b44644af19cf2331a272c30d18f1115e3a481e503da1dbc1664275a5861f8ca0083108387244c5fc81ec8027004c3b28275198e115c2bd8cb10a0215ac3e68cc90d8e15fc9d785bb0baa330c65186bb080e070c5789283198218d495186ab0db5115e13a8cc700265af473c42778446) (q (ReplayFast.packedGroup 6 0x9bc16682e503ba1d84323869488af1d242b585c12685105e11186c115ba1abc13c90070e7a1a3c9328d8f03ca09dc0f6824f1a7618d412b96d6882b4e845e982230f2e179c3c786a32a06593c8038d8f1a761a3c186c761082d025615b834300260e043a483570e461d9493f9247061a531420a8ae11b2e347c5ea91f30f261a9404a8d8b08ae30cc16e826f097e15ec6b785010ad63b5a25fc38117aa347ca628357258e34f45028d910bd207949f7822316e1115e2f78d1f15c21e841ab8279200e1cf4110868f2a2a165c38d84570ec64adc99785b088af4b1c3b08d3d1f2e364204acd971a3e16bc3c98bd5298a1d2400983570e461d942f385f707d60254619873f05ba09bc9c98d9108ae35bc280856b0dd222e449a44578d8a17c45ea8ae10f424b1c3b082511a7a443c9ab86c3015e114420085bb0982229c3f1939116e1025668f83eb0bee1a943c98ae100260d5c3918279200e2dc411086870d1e5454b6f85bb012a4b1c6b7856b205e4f8449a409587d6179c5ea8d3d012a1b0c05784512cea426418088eb109250bc11a9366882b0adc1a180130702491ca62830d24fe1d2439187650f2a1f3456c8bd31a3a47cc22b8d89082a30c4137853b0af60ad46b688c50a0215ac25f891a8a771f34618826f258e238c50282e4882b17bc56c87a10e9209e4803873d16de54542dd859728821c6c4a388c7056a4b1c3b084151a75115e56c87490e46115c803832718624d5c2dd944112921c1ca1781c516dd115e3608ad90f2a1d2411095150b7651044a38945118e589415a430d86860e0422f85b3061a15c41dc8960882b09dc6c7430d8d5e1e8422f85b3061a24ac2b8817526b213c40528ea487eb007c7d642b7882a140c1fa82b706a21d2400983570e465b4c2d384ea882b0fd415b83511f1a004c1ab87250d5a5bc468794050d423094b708b6287eb0adc1a88f8d19320fd465c87970a064bd466085e700260d5c39186ad1d96501437e8bf3082a1ba466188eb1fe10fd639282b78e92004c1ab872307ea140c15b84570a7609cc28187970e921c8c5e994030f9221dc2dd94072556363a29dc5ab09d709cc3cb81552e0a591444344578e921c8c3e5850300260d5c39185ab0f9a595c27542b78e92004c1ab8cc70f9a33245cd82b71932115c658856b0b823dcc7ff934288af1e5c2c38edb08ae328cb5686ab0d86238459f8cc10446179cb0b42b780262e6c36385ab0a06161c3a483570e461abc22b8cb10ad617049a188c9118a230c99b935b124e5ab42c684f112c219ec33986770db6095cadd8635049e0adc3ba44578d8e161c76d8ec319465ab42dd86c3015e23847a7933709c61b8459f8257283d0fd63a487230eca42543cc8273250e0fd422b8d7b17a64f5c2bd8d6d0a0215ac08c92831a7602bc2e5902f118a246c70481211cdd12fe2f38fdf1b11115e3918457184e343c35292e716c5115e9eb8457250609cc3cc8b17045212fc36387650af6004c1ab8b5316c24d847d38b5716d21a942b5867727da4ada25fc5e726c1115e139801306ae1c8c3538337044e0c44951887910ee16bc9d08d65118e2edc6868457205e5aec68c43f5a50e425413987990e921c8c3b283f51af6117c2d984a90af635b4280856b02324b34a2b850f0b76049c9b2902e87eb004c943909504e60d5c1fa8bc90d8e1abc114853b10f221dc9d08d65118e115c6bb875d255616ec81784bf1ac63b6c698453ba6e62d8a25fc0af0d8621e443b933711524e846b2936704aa115c12b81dd1aee1b8431984e3097d0fd694390950eca117c2d984a90af61e7413987990d8e1abcad092610a7617bc98a822107ea1eac19b936116c215ac7ea43f58eca15ec13987990e92004c1ab8723062221dc1fa85010ad65a043a3891d07620ebc1a692b71ea20b7461643f590ee359443c93a1266e2f14696936708ae095c1fa453b84e61d2400983570e46359c69a8b690a0215ac08c85cb066e5aac462853aa4c309cc3cc874900260d5c39185e724c24d863a4872316c22d5c280856b0232172c9a652618d3e179c3cc8337044e0c44951887910ee1c1c99b891d24c2140431a8bc51a5a4dd436e4fdf8bd2363c36292b70c8e0ed47ef876f1ea14a8e9518310a5cf0cdc9b992a3a7321eb2946c6c5256d4a1e1c68012a4ff2b943e68adca4c3179caa2509580261d9465c8cc70f261f3466486c72d6215ec658856b212a3264352926119821b1cb588cb102321d942bd8b3f25062e6c111856b00260d5c651845124fe4fb42f492b719854a0e2ea84652c063bf293fc2230a021b0c2e5961711924eda930c56b07d624d445f88b90e0e230c7f8902f2d76330a84ac7cd19922e6c363879f0d5e568465180af2cd61eac53583b1075e0d343708bf31f360b7484a520d8b821f2215ac2b51ad91aceb4881268c3f216c148430d8d5e0c321fad2b71ad10c36021803d2c26512a009c61f00260fd418686b318f1427eb7a8b90a0f716d48f9430d8026187ca1a83f506193eb603581129f4f1e4c58b8b5316d62d5c1bc86a51f2d3e761bc8f978bd24a1a1fac0130c3e50d41fa4ea580a6196a6d1c68f0d0e2584278826704d21b6ca94865a99ff1c147654bd798121c66b7a8b8487eb004c30f83f50d670d1476587052ac90fd638c83f51b2e16ac28187970b0e004c30f87230686) (ReplayFast.packedGroup 6 0x58d44654c7589e2135a5ebc219055129ae35392e6940b0d447c647c787061f1a308c1b30c21264e77e84fc869f1cec1a787b2926b09cc1b781790631184e3588612924f191c30748f980fa4ba2476c6850f6d238e1b68b88919b07949a59502909f4eac42744eb86de13aa465c273191d23261148310918b0f4c1fc4867a5864d6c43348c38d92136a45dc6b9122122e635f9616910f1b7c24f863529f9219ea0a8594905b1e64360822912212076390827305ba0714a7183330f97187c43b473f8f9a1cfc04a8d528f933fbc3de478f8a76170c96f4467a8ca586c23384dc8e7f1cfcb75878f012a30641998b5c8f1f1cfcb75878f012a2d723c7c73f04e6521497a8095183218ac6a64775a74a253443d87e70a0a16fc3de86730b29042697581088e7f1cfc04a87638f9a354a3a3c1af105a072a39fc3510fa2025467346f3ae1e21e2374c5c919d918ae0e286a30bf915ae3648f3e8a771afc2e187bc8a2b08a458a44e58d7e17243de44a189424a4225ec14b02e512a6342868d0db9105e99783ca88231b1431743498bd252740f6430d8c9a1d8436284110c550b962f383eb2cb10a4e05184610949094e05785cf214d004e149809518a20b941a882e506560a4c04a8c5100260d5c3918c7904a631bc1868c7b07022e4462482292c810c3604a87cd18f1094e04a801305263144129838118922e441148c7905ca0ec419583570e460d345978be30d4e538c138887725465b842d395cb18e6117c36392b7095231d4b408c6a85cb0a4c04a8c510e460b941868c6f25ea31cc2f38f8d18b616a4350834918f6502c6248b9104524cfc35e8c750eba53da1a4c09505ca3e3462d830d18de1d0c84f430d85ca0a4c04a872518a10b96149809518a2004c1ab872318f2094c1c08b91189208a41728c6f2c820cdc59742e5812a004c1498c5104a60e046248b9118f21d9436396b10af631ac2b582e518b6572c59786a504521e4c19b8fd11ef624ccb3a928318c10b9604a825318f21b1cb588c6b0ad6004c1498c510eca1b1cb58857b070231245c8879d2b422cbc6308337015e29aa129c4e5012b0c34129834b012a0a4c18682e504a64bd4679841719e20d246708edb09790d261498095082e33c412992f519e61c8c2e2834919b226d4b08876d243512f6677856b0b8226d4b794349861a4dac12942e584a60c341a580950526094c1868cfb0d5a0d24601841719e2140c3ca872325ea1ed467985a70bce1ba447588b905ca5bca20bc0950526094c96b830c84a702541498cf904a60cac20b8cfb097a33c42d585151fa22d2a25ec0950526105c67d86c7061a004c129874906ae4a0cb588ce119de04642e5902f119a219c1a38c0308af0b74a1142538526025467c801306ae105c67d8ba90a76336435284bd19e2114c1298cef08ae17047f388c484a71e4c76d825319c21aacb378cf31eaa2d2a25ec0950526105c67d8cf90a7633642d7809505261b1cb588cef0a020c345d48a5514a64a0cb068ce10b761b0c0578451205e23244628707115222ec17284c1097a33cc20384e3291e33d229dc0950526004c20b8cfb175233e41ab87230d8e1abc29d8cf10a0616ac1298cef0ad6115c2e088c526b622ecb37858d0a52338422783e112c213c4a8d865b8aca1b6a129c6c71db63b0c3af8ce10b7659bc36180af11c23d3c99b88a92742138c9f986e10db6100412b863504a607b40ee863319e914ee04a8293061a295452995188a2b025414989391266231c46d84572cde5c046774417812a51e220ac33716950c3604a838300250ade232859c856b08a495142518be2094204ac013056e0e0415a8ae5012a2b8483d8d7d0a061e5c5ea834306121d241ab87230d5a3b2cb6992f5280a1bf42db8d8b2e06347c2f382dd04de1ba435083eb0a764b2c47585fb1b22077440e42b5856a025415b83430e921ab476596d3280a1ce42d385b717ae0c3468b96f5179d0c3628187950e921c8c2f394170dd2251c47588b905ca2edc2e39440856b025415b834300260e043a487250d5a3b2cb6996f11792501437e87390b4e16dc6128d0f0d420fac29d8d770d8a5b7c15a8d63298a2d8c0ec830d038a5b3c2ef9210856b15ac2e69202812b0adc1a1801307021d241ab8723012a161c3cb850324fe0ad46cb85ab298a10542dc8d1f0d4a114c20b8d8b0bde1aac32d86c5256e145499788f88cb753145ea8ae10f4236440fa81e50cb61b243798221064e1a6c14093688de71af40f285e923a653bc12b89930de5196eb6785df2479105e68f8bd50b0e0fac29d8d91082e35bc2e091128a77540c4768ff0882f1b143b0830d221e5b3c2ef960b25391056009838117aa161c1a187a10eca2dc429d8d8b0bde105c2bd85dd1ade15ac2e08fdb082a16c636496c4882f17bc1c08b710d5e0d0ca628bd515c21e842d88d910bd2105436484f112c2105cb6286db04ce0ed41dc8269045a196c2ab854508264c44465810d02a516c636292b70c8e1d8499786948a7753145ea85870f42179c2fb84150d92105c34984bf9b465b1418685dc882f1e8419387171f8d105611186a70f2e161c69e96cf2ca223f2172c72329e10ad600982b707020254281858706861d241ab87230f9a2b645e98e032dea510468e8949128e4cdc9d08d65118e2dbc15a94c5082a362420b8c3105ba)))) (q (q (ReplayFast.packedGroup 6 0x20661b3958e8e770fa431d85fa897f229c9a5873b0d3e1e4c97584bf0462179c38e86fd10d63b1c1ab85bb18c61d246548bc104e62064b218d290a0a3b6c6a148a7a7e6351c6948bc1097e1b1c9758ca926961cec34f87930462179c38186fd04521b0c43587c306ae318c05785bb119a353c9668d0b08a24fbc18081dd114e4f4c31953f3897e1bf477e8d46a733171440cc15508aa4e4c43c88e11032500a39dc73b1aa5206637c85948343055422a81a110324d6c96185950df23c1a975c73b1aa608c4a2a92eb097d4dde3c99376a703025419b8b32a6db1b148875323815e59b42e29322a6d7117c3579398a62b127c0b684a2a023121c36d49138db6404436e44bf897e08c4472c0131aa922e6654873f18c522d636484d68e7b090c064823e897f08c400984be8e6f1c1c78746ff83ba4d2225fc73b1aa61f3411844818ad6568c4b080dd0ac90c561b983148463239439b82311b2908ce2e293e884631cdc118823318ee120469c873d17a21b0425f85bb2755120639b823109021afc63b84bf8e9e1ef4241c37b17a1120639b82330e0616ec2e195a91af108ce9b687371aa2346c2d7823126961a7c38e8b6d04661eb419b8cc517a231dc360874f25e25bd42dd93151af108ce39b8b6d1aa24d2c68d83eb26da16bc118869f0f26179c49d870711463d4478784bf038208cc240867308a635e42418337198a4c5463b85bb25e1120e39b934b0bce4db43c9869f1276354468d85af07d62db43838f5104663c3c45184bf038212042298d790ce624cc970823118ee4cf49788cc50b764c52240c8a31222120424186b9086a032c32188b509d908ce4518451046622e225fc67b04651216111830084631cdc6a889450fc64d2c9b6869f0e3a1c0c11887ad27da16bc9b58d7884631cdc4898cf7069a35444a2935b11ca4d2c9b6869f0e7a1cec38e87010dfe1eac1188d792dba34e436484851f8e2db419b8cc5045612fa242cd791aa2251c45e8949114616e4a158d1a84634db43d587371aa2252438392b326961c74a168d1b07d63d44787863516da1e4c2f383370462121466288b909c634e480386c90d0e1b6a9abc5232201244e47287370e764262472c8e526ae244c363934b26da1a7c3c985e70e6e1c7438196b11aa231dc6b58bd104e61d5428086c3045253bc228936ba59a346a472c8e50e6e35e2489c6fd26d61cdc48993f2a6d71cdc662491392264d5e47287370e0635e49ab8d38922723949a5936d0d3e1e4c2f387370e3a1c149b58d79198a50b468d85af08a2244c9c087ad12762db47768bd0a7030cac19349138f2608845e88b6d2cea0cf449987ac91cb1cdc6a888e527021cdc9b6934b0d3e1c742e293e9067a2db2472c7371aa233dc9c0873726da1bf44358ec70b76115495c88e5274a244a9c9c2292c9d4e069c087371db634e29c0c6fd27024e4a9f9d3bd19ed4e4e39b8b6ca7034e0439b93c526da4fb470e9392a7db16ac6a853938e6e4f149c98d50a78b17046b553938e6e33142c386fd1d8e176c9de850326964db434f873d0e6e1c741a393ed27260cf43d6893b12664cdc46d92b92cfa24143398d1b1ad62f4463b896104b6046446993c5275a44c29f6d4ff024a524c03f953f05514fa647e85ab1fb14f96b188594a7c34ec4b3253bd870221aa906c75524194ede26d8b4112c14eae278845b0d92288426b9623231a3cfa9d4c74f0f7914b628183eb0b5214b26eecddd24094e662d9849ea72f1e5435f8451122221e44a4941106214b4e22985a90a061a841f587950bce4adc48289b511c2237c38388a3122222f4787848309021ae42968205086a032c09b92d29cf339e429e49d58f2a09cc4ea933c92270e046628bd1122631da9c9c73719ed4ddeb28966ea6eb16cc2ed534d8f3209cc08c87552699068e08c81a2a6db1cec39b8d92a6d71cdc6a853658b5e3c3c25887aca6c3140cb30534b8e6e1cf49a58d869227055448953578baa4d0a9a5c0130e7a35329a1c4650b494cfe36a869aa647238445493f2a62b1c143818347064e1a642d252eb87020d0499152e98a9215ea973c8d32759327e66689b5193d4b5639a92d4a5bf4acc27252d78caa1b8a119c23309054b5636387570c154b4eaa58642a56f2414a768f50a50f16cc9645261887a1072923c75b0f15182e35586552be2385430586db27521e1a91ec4492bf53de63998f78a4371ccc992521184de1cc448d5203841e06e499851139152130284fc125023e1d6c4425099ad96364c3e78d94a12b1ab483dc7330f5d40be0a482a105f9042609b80eb02113ffe78783eb29d13fc619c950e9fdf116c278849e881310a420448ed91da16d49564fe7822605ba30fd391067e071430f89388b7b14142de8f309f5b3eb449948878d46116c27895a30d92221c04d92d29fbf1aac946864725a93f6e07494ba9fab114c488474783f21d1a7d6c7972d8d3e9e39693f89f2f1e7c98a4f5580d65142272c74d09c909463cf82509ea31cb4a174f4f8e9654aa79fc6af2c253c3e3968f0e9daf1a8ca0c492b809a5282476c5b506960c9c38288ed1255137e16a84de9d4b025439f8d54963f1a8ca0c81c5163d39be35786dc8c4b09cc31288ca9c1316bcb394da384ae4a32518c44709f9199e28185ab14621eb4333866b123a237c95c4ced8a0616ac2754c8f8452) (q (ReplayFast.packedGroup 6 0x4ffa67fc20d198a0eb43f396651aa12f461068cc50f323b6c6b58505123a1d5463b4acf8622364c22989cb940a346a33bc20d198a220c567867708aa34e476d89ca95a70c446c983ad0fce179c2f486f51b0e363483f92ab0b4e5a5a567c3ad0fce0834662815527f250442ca49cb9ad631dc282965c91070c446c996b5185e1cc46a848818146129a188cb6d041a3314113833718ee09cca0a8311274a24fc9f68fd11aa1211e37a8594862b08a418a47cb8be217bc33146eba5d6346a317c7291aa1183649d87071dad14f619b948489071a8439385ad0f590eb643d820d198a2f4463b827306da4e645b6424f86da232c0f28a27049d0966138940f066a1cac3e5420d95aa2b445b68483041a211ca628bd118ee09646ca838128160c8c6c98279282e30bc441833f263909665b6884717a2088c63b84830d8214f46c681e50c5e096413c83270d0e1a3c1d68949266e272c127425997a231dc29e8d8d03ca17a43a786c10f2a2db4111848315a62b3c617826f0c1a1c741d68949128e09dc99b93a11aca247412a824f03da3d3c16982cd271e0f3c0558259085604bc97e460d908e31dc617826f17a214f46c681e5298a07d43a786c116da088c241860d1aca0b4c1d68949266e09540c686eb233918365e886c10c191bae765833f1b2518be5e88c770a7a3634360863503da23ec306c947075917ee10f83028a7b211c63b874f17a21b043ca8b6d0446531456a8ad10c1a361c2f386a3075a25244a38707122235942278881185e08c413c9265064e35ac347853d0dd6443c317870b0bf51bae11881b32662084415545fb908e31dc08c8279064e08b41188b6d1b0e1a8ca62848315aa2b4431a8a5b05560b5416786eb0bf60f841ef88cd0061296e10c81d48a7b211c63b8881185e09e45688ad5046249946b581190b9a2f4436083ad128e231c3a7853c91032f4436083ad12921c1c4a38b6d0c1a361c2f38c770e9e1e54137872f1dae247431a88810d2a1d8467f8d6a910318346c3872f16da1a8c4238bd10d820eb44a48707038a17fc76b843118ee09bc4a38d650c2a1d3ca62848315a62b3c0ee933111020b4c16681f70156190c097954a8c1b211c63b874f17a21b0456a8ad1075a251c4638a5b185e08c413c92651ad6173408c884704f20c9c347868715a22b5411892651ad6191c30681b30c5e14f6200853d19ff14046a84a5b97a21b041d689491b461aac323933710862db44238bd10446120c12781dd0d2a1bf4765860d1b2606fc353833f047d220ea628323064a1c1438682810d0e1a3c116951d221e0f4c018488197a21b045b682230906077412a933712920eb2423c34304190eb663b93cf25e234e42e685c71ad64b1c6bc420d99ee31dc10682d7185e37bc1d688811106083416a8cf718ee0b5c6178231055606cc0df930f064e1a64349868f0d0e0c8c5b68bd104b6088ca6284830f42296c5a0821504d6075403e80e525ea364c353823f107e211c9b38d3909ba136c3df85d7291e397252dc00926ba3922106c88111060c9c11686930d1e1a1c5b68cf717a2096c10687a114b630bc67f960f2c2a02cc6f78009285e472a6f7cdef16d933fe3d08b6d19ee08344408bd104b6220c19386870d1e1a4c52d8c2f19fe37be19e941e99ff1e845b68cf7041a22045e8825b11060c9c343868f0d26296c6178231247e4744a6c8b412bce50aa52dc28506720bfc8d2923f23a22d040bd909091072db467b888117a2096c1068c77050209e461782ff06720b5c8d2923f23a2234c0bc811f22b122065e88347185e0d2c6c9872b16da1a9c3c98cf718ee0b5c13782ff06560eb412d86c7110235e44418edb1ad64f143aa86671aa1220e5b6825b090634e4ac780af1e263be46f7488196da088c24192832d6234e46b5936702321d5452d884a875b33dc84c834b0759083667b820d21320d2c10683adab9a33fc9f9420d99ee2db48ff8d93067a1b1c5e8825b11020eb46178347200e1a1c97386e100120834071811103590eb65e88cf723fe364c0d28c770e560b5ca1b816102ca0eb2440c70d04f221ac617831b286d0eb65b6833d0d4e120c111825b075a220c44093370fc64d9c3d68d392b464a0c68d85ad1af150de14282ff19ee31dc16b8b6d23fe364c19e8bd104b64b9c91f51ff98ee33dc5b6834b28764bd4a628c2f05fe361c0ec833905ae07148ff420d98ee33dc10680792c1e047ca1b420d99ee516c0d6923f02820b5c724820d185d50de724923f041a0b5c617542fa856409408f88d31c7d50ae1d494232c1e58548a981812115508e848818122b1507ea1d8d92a63b36340fa931ca833088c12d91d2a82f361c13f848316da30bc0ec833f038a4812241c48317a14d1e35d93468907120c67b836118ed50565e8837918ed120e24194351b29120e2418c76a823140c6a8540790b651aa9fcc5bb29e64f129f9d09919ed4fbe3cf9652a733089ca718311185e0cac19b82311d96364a9a5c2730f261bec9d28ebb06214bae2d78d509d770dcc5e848878d6a0cac398834b198a2db4a718271044e1a8c0e2887910ee21ec383884310b61f9c44385ff052a34e42938f3c98eb08c4020803f055d233611894d9021e51b496e462d846201d4020803f00e656e2308c6471d76184431648a788b631d225fc799273108c61188013097d) (ReplayFast.packedGroup 6 0x1a2436e4bd9946e07c461f4b7b9b4232140f28bd896bf2d7c5bd47458e021c240f88785146e0b5434486930e2e1a042f88c3f0e8a1b72041c08101060c12a6cc08101060bf2710ce211c81534e38b86810e020d4ca6984969f7353647dc54a1a9423ae2a6ccfd30c323c12a69c15f0561528675086191d99527621884371f5551e62f885f52a45514620d8fa4a8973e942fc8ee0a8933a7c6134d5d9b8e373c2918dae9ab317bc2f88d5d1ab128de0f886890d021b7410d94492d6a514451b944aa8a307c438487010f0a3f7aa25c1f10d021a2436e87090db652bc072930700363f7aa24c7090e02292417f5437aaa2386a3d7c7b102ca1eba9f9d33d1d994c3639693f2990f4c347954c4f9c4655a474148e391c62fea5f3cc8717ce0cd46274d9f87563ad25bcc1432bbe409251bca6719fa2c2a0f8cd9f0be217d410f81f1146e0bccaa985ef0be236446c58bd518f630cc0f296bf1d9d28de51b85f10bea087c0f88b7898ab32441b68c54946f18d451b8d9f0c6a0b542f786810e020bcc1d787b11b1631ec6198d9716e209bc397833f163d4e062f88d90946f0e1434985f1200e28da5bcccfb1b222f5463d83612a8128de67d8c331b222f5451b8c7a96bf2de45a3938116bd367e2f885ef043e3e543318081060a367c16a86890d261c5c34086e10e8b095c1da8321041a2dc46c88cc917aa31ec3a28273044e1af40f2836d2b354aa6422824294873b5cb6194e293db27b49548a42a85f112c5b9542b8d121a0436e86e11fba507e10f8f9496e708743e54b078bde17c45838b72a82f1a0434486daa82b3b8c6db847b1db950466e3847d1f514ffe75182351d59367e344868107761b8261fc6890d020eec36e4b2b9656367c61f4b2b96564fe619f833717f53dde6e08f6b08f63dda9f9c69f26c93cd679a8d96a7db1c5c34983269c87390c6ef81811cf90b8e1719560a78b112c3e541ef841e07ba9e0c07500e209aa9ccc14103594e5e7978ee9046e37429c3c5f10bea099c0f8537b9db23d041458e2ca6c71a2434086e0a6c31c243808788a6bb3bcc30c8f48a69717c42f9854d08394d1e76785f91dfd357e34486810db9266619f8998960f2de431b8b7695ff2bfc31b8b069abb357431b8d5ea67b557c74e481b8d02206a6cfcd9f038a2dea98ec03904061012440c6910d022202986ce230a463c8a97ec6810e0205840b187b6a5d7058c24f52cb842607ba1cdc39b1d5a3a9c1cc8ea2a56b17bc2fa948ca55309c43978227038a38344788290a5433ba42fc8faea4cb12ac05c523f8e1247fe380878b233b555c106509991ca08327efd09919f53e9ea3c820c9f2b11243e54f4f8d0e1a3c36e476380261d8a789c01319cd335e229845519ad3aee22393c09d67004c1064e5f8f9e354a724c74b0f1d181e33f86069bdf004c54e4da38cbe19840424d95a54a42ec25992a09b27141ca894d8d8ebe141c67b477588ca1dd26bcc6c900a6013422d93869ad71b2c3ae967089871b2434284c30db5354621e844709ad34e63259678890b1a9c2424d1b8082579267fc211266133de02780530acd33160f68cc298ef1f4c1064a4b949629340424c2f81e64d72056c05301592f461a1951896db4e3cac98254834709cc0d14ad3928a4b0c4a3885b1292210c38386a3044e09c419994e30e5e071476b933d047e0a4439e829506be17fc218820910c51c4e7ca87132a4d0e7e137873105ae4b2a0d0c35d0b8a068422a822902aa5a942ca839f2c7e2382567c6bd049d272e1b8967291430dbc9b14887a6f602ca433c17b214d1dd636784e0863316fc282877510ce0c644a286750f791cde39b89488de710ec20e46eb84e21cac95146cd8e9a17343de46bb82323c72235c751268d0c46118879f0d2211acb4142518f3e5a1c2d2420d862235e41068cc5282a09446c985b520fe2db46c386a30d76346c36694e3038a21e43838fa71aa11b361888d7904a2364c2da8c2f06a61b3235dc2511b260c44b258d7884a309446a887290b4e08346628c7714d62db2317c74b0f7909463178c2f04620942317c3111af218bc22f872b16da1aec6a8462f862235e42d185070e0618bc63b46bb841a331413886a7066e089c68d8ebb0b5e4a8a317c20d198a094461782710c5e2db41888d7914d61aec96686ea8d7708346628227066e228443c884310ee35ac353879909fe1aecb1e85e71b1a3f7c6c346bb841a331419b82270de509465b6820d198a0cdc11386a704a21aea379c755269509461888d79041a331456a8ad10a0e4b2475992cd0b4634e42dd85d31a3611a42358d9521e60ddc12893970bd2363235dc62f16da083466283370d760c446bc850f09fe35ac1068cc5066e089c75d8c77024e04643aa934b1cb2397c1a683828d770c446bc820d198a089c56a8ad1259a167c2d18d1b08ca11a42358d390bc243cc9868c771b1a22842f486bb0de50d662da83588c4b1d4c3124677a9c64b1427243ad8d424d82188c6770622364c6a883ad0fce0834662965b13951ed628192a88cef1ed433b85c71b291ed61068cc50cee365467b835f1aa20c446c983ad0fce241468d86b51a8a16dc61787b520fe221c6c346778622364c3568676910708a49b38a27256919de5b688830622364c1068cc5044e19dc67b9405185e09c41998acf15a633fc69c8bd110ee))) (q (ReplayFast.packedGroup 6 0x2c60588f6b04c708eca5140b19b8e004405593bb02ca3a3c7d794112c0102ae7d480c50196033c6fe8dc7187a3ad2008d47901fe00dc77f8049016239940958f8b04c61fb40088fa90196190c6e3401180223bfc0588e6502563e2c01b804904c61fb405e80ab072a371c06480c71e46103e75a81e7878251a2055c0bd112e111c21d84491f563e947db85350c3202ac20792651bf9004677f80b11cca04ac7c580370092098c3f680bd01fe079c6e3864300223ea2321c7170bde17d406880cf1e463ad410d948d02c205341e0930a8023079c6e380b104c6399477f8837112e0e54223843b08923eac7d28fb70a6a526c30c801108190e5601e8eff016239940958f8b006e012440982630fda03fc38487150e2e1c3c2f88701072a3eacaad8e5d1f4a527c1648f8f18fe3c8c0618dfd009a023cabc43959dfe02c4732812b1f1600dc024881304c61fb448187090e2e1c3c2f8870102a2200c7db83950a5e39747d286190b061d94321439582a203a4095811b05923e3c63f88531e45098e73285f10be6108c131839510063edc2158fa50836131c2658fb3033637f2401c21f0f063e521cac4230e121c5c38785f10e02200c7d541e79dfe02c4732812b1f16012401b87090e2e1c3c2f88701072a079c0408151029a3eac75a80c70fda098c401c4292ab62dea1cac07d017a1fb413180d901c637f40c08eb484c717bc2f893811f51079e0588e651bae3e3c0c78e8e8163200c1ca8f8f25d6098c7918d87084601dc058821b02860ed417e95e1009e3bfc0248837006e17bc2fa948d1dba06bc0fc81e71b463edc30c8fa5087a10ec7d58fa9026e3e8c3f64d878162086c5bc40b18be217cc03e80d701ca03746fe8fa91b8e02c425584b328a1214e0668d8684c7098c05e80c9018636946e342639dfe07ec1ca8f8f0286012401b826310a61fb40998d879b0e3ad2429c4231ab23edc10f8b7884c73bfc0fd92eb10a601c403d807d04ae4d8c1318f171b3d4bae0a18eff009200dc2f785f125d63c8c0fd82491bfa047c01280b300fa02f406a80d91d6a3ea409987ed270310ccaba8fab0f06571a975c3951f1e0ed41c593810e121a243e1439586ae0e54975837f03e14bae38486890f890e5677f885325d63c8c0fd93871f5203441ca8262a70f3bfc9758f2303f61a241ab88530e121f141ca81f10f763ecc9228dfd0186098a975c3570e121a2497587c503e14bae1ab8eff106e207c34987170be217cc3dd8fb327020f041dd8eb51ed60c840998f8b270e1b64a4392eb1f6d4e1e7d480cf29694e0610d81431dfe0124481803705fa0c149c08fa91f464e1c7d5813708663e2c3f653878eca55243c18fa51f6e55d430c81ff0c854e060a1821b060a1c2436c94af01ca3914aef95b0a5d73e9430c81eb06e2330a7d1c7170bde17d438080cf01963ad46e3948d26113e2e0fc81fb1df73b7495a8f229baf361c6d0ceb51b3b05e47474d87876e06b263fc3b518fe37f406b8e8f02f2516c75a4c7f830251a475a471181c21c4416082bb1cca3e3c5f3c1411b0d1c465f382d50e121c04388878718fd361e1dc81ac98ff3edc2f785f1190226ae57f8c7e8e230874384870113560204039806b0e221f2a4d5c6890d22361c3d786d9009a014c7d48dfd09b626ac7d24d8785aa367495a8edd035e55dc07081fd00ee112421f844b1f523e947d58d871b8e36840628da5ab0e37f26d0c0490fde034c4e4883b1b41361e02486011b0e20d406989c91b43101c0f447af843a038434087010f5e1f2a6cec21d01c21c24340870108461f2c3c486d9029e3ea42138fa500a61ebe3d794c89b0f032c05f8fa91bfa01343104d59884652742158cd5a6963e925f3cbe70eca2dcc22587711f5532160b08f6a987b1a4434092eb28c92f9e3b78fb697b32dcc1318f2296f739747d24b77818203346f64b5f8d121a049c392cb0db92cae6c387d119e52c1e1098f9495ff18dc1064983930605e40bd8dda83e32f5463d837903e128de38487010f0e1e240a58da293db1a2434086e101c653220f8c1f118f5260e723818d1bc5255e13988e3844e4a8a3a2d2e112ad0ca66d18d5e83e307c45ea424f9c9e39ec30c8e6683e317c42fa81f503e2093c1c28efb03ca4e02127c1f10d261c5c1c5832883e307c41a193ec83e333243a282730be207c419588c910f24e840f68d9083e307c418488e30e021a043d881f10e8a08a418485f10bea07d438b85ef04ae4ad415589830d7a07941278b2b1d9d260e2f785f11b3a2ddc5218c3c91c70e341e147458be217d40fa81f10e121a2434087010c6a1e1c36e8b070e8a3bcc77d876f07621ec477b83371b491d16384870103e218d43c385f116f602546ac41f1946e51e40f886930e2e1a043808bd90f621d147888f8b190a0ed41908fa313da51bc5f382c91cf6238c75b898293db2f640f88745146e32141da8fa30e2e1a4c19087010d021ec417992b505623bbc7c58b5f0476375c0b48fe91d361eac1858cd48e8b07c434486810dba2bfc3a249918ea61af41b695aa8e8b086c3a2815106061c5c5ec8693146e0ed419082570e021a043d881f105aa1a242f786db04d2006c22393b9278e2c2c4c893f913d92bfe10d8bd90e8a054451b81f10d121c5c2f786810be21c0417994210db609a422393b915fe4f1a642c68103e2) (q (ReplayFast.packedGroup 6 0x37c409f84df1bb1352600683cd0bf252dc44b882f1116569c1f882850a463adc6ec4cd589560304700800d16ee1b6470b85f90e121c542f78ddb19aa111c70585630a6a359a66ac0c11bb600345bb86d91c2e17e42f785f119aa382caad85351ae218640f78de899ab03046ed800d0bf22ddc02d80bd0bde17c40f78de9296e186444e8ae910764c1ca3e8df08b1703045bd8809098e33540608b7716f6003436c8e170bea17bca468de70bf203bc21d8809098e162c9a58e0b001a352429181691bb135262f78d4c8b17384c00685ef1c1e4b2466a934b1bbe382c2c5851f1a91335670981851bb5132e2658808990b00341f0944b0c324d1a18cc74f04e60c62404c5f10be620225bdc08f017a02ca5bbc0cd16ee2dec0678f292a9e3a0c0bf8f3290231c24380881098ff3804aa48e12987b17bc2fa8f37291a25f25f3d479164d2f6610f93828237013c08d43a5874a10125bdc0cd018e36ea594c13b025a39c2593c04b00923c02298c5311f812c8e09c8f529563033cacc486f9a9e18dc6a6485580263062429cfe11e763f22409c21f265120463c3880d8ede0832402c04d277206b2006c00d2a9a11042f985ef2c66505a3c5ced113b91cee16094c08e4704ac7ed464381c6064c0c68dc317ce36c2298cfd70a6a39ca24bc3370f59103e5f68c13066e2c8a1cac771041903b6344868116e61b82055cfc5015614c42998e6681573ef429b8e70801b003471880ed0c8614bc2078fab072a155c7d28429092e05ac0af81691d1e3dac75a8dc7027602acac287fd1a82004224bc00d1c620e54079813f0c86103c3888faf1d3e125a388c7090e2a013c0298562881f190c0768549072b399420783951f5e00347188da105cf1a44340870105cd125e01f868126a6044c4408497184d1bcea318d8e8c87003471894931cca0e5474f800d1c62524c73283951f5e1a4434087010c863ad4173c15b02ba0b9a321c00d1c62524c6ce8e64872b00341ca8e30881f00347188e9f072b057c6d042e7894e1edc6134263809a4f720e3c4472b01046e0799352820b1a04a9740ed9f6603b47d78e8f0b161a4438a859d0bde1a042fa8105092e046a082c6910d0203b408284a71f5e1c542ce8c268237076476e8d75184a07145b141059f6603b47d78e8f0b161a4438a859d001a38c4340870102ce3dac3db87ab1af503be2f885f30de503b60068e3101da057c75a40ed9f6605fc74740ab847608e477d40118ada004c2b9400d801a00447a2820704063bea006c00d00223d1409a80ef1cca03a407681050156046a076c0111e8a17bc2fa828501d9046e07480471f5200447a28135006e17c42f98805101620449bf84232aea109c7d2841d0a5e046c16092cb1dfd03be077880b00223d1409a85ef0bea071c76e8e8f01d6041414281d8838f03bc40580111e8a52e474740ef801a02ac0068fa901de00447a28135006e1c24380937f00963e940e3843d087e3eac7db878b048b1dcc10641c7806e00347d480ef00223d1409a937f00963e9444d85f10be60e5420d40ef884610cc2138cd51f5500360088f45026a03fc01b87170be21c040068e8f01d603bc14282af020a4ad4405880d1e46215443781c71bfa0114061937f08460e9c1768765260a3bfc0c682491cca2f646ac8fb6838f004407f87170e0203bc15792b51e463d141d380d91d1e03ac0088f45026a03bc1428105101a21bc07f87170e020abc156800d0be253049828eff048a0b047c78e65038e3ad41d99398838f3a3c07580111e8a03bc14280ff0e2e1c041578135020a279440f92b515623c8a077ce8f01de3ad40bf817b1f6649146fe40ef80223d1409a85f10bea03bc38895331dfd03be0e38edd1d1e03ac0088f45026a03bc082880b0ffe3c8c1318dc7046e042a131cf23038e3b7474780eb00223d1409a80ef020a2034437880b1062003413182351909098e2f785f1164e2ca4a2682631dfe4b2c7db426380223d1409a86372915071e2f785f503b1042e04580c9013d03be0088f450bde17d4076c28b03b23b72006c20b040e214a001c82126fa207c41789e5026a00dc101828b0216041417682e70006003407780ed0e921c8c3f881c7039620a435188eb0e7502c60669218802302c475a801127763a3c3218dc704c6079c79142638192098cac140b19d1e190c6e380b100224eec099958516f6098c7b58f230436039420746439d1e204c32148539e461b647db481390263c8c4298c8516f703ac00889e5020a0a1414695391db9214e0a680b101be00f4008882f026e04ac7d58e65088e4c5c78b8eff042e3b740b08f6b046a528a409c0b1007a03ac00889e50436204c082813702563eac73284471e2d204e2fa85ef291a3b741468c848c873ad4747864302f637f2321ceb51d1e02c4aa7817f1f650e5625584ec816302c49b142638bde17d411b946d1db902c6008882f28f23bfc1ca8dc704c63ad495a80b11db9098e1318dfd02f63a3a1cac21b01ba0e54207c3bb04d50e562fa85ef291a3b7400889e51ed60a3474780eb020a04cc20742638022279402686431dba0e5475a813304c600f4047935301ce204c7b5828d0209204e348868102da127ca324263a8f23bfc008882f0c863b746e382631ed60eec06b96148c87086c2f785f503a90e56008882f28f23bfc76e8c3d1b8e) (ReplayFast.packedGroup 6 0x1b64729409d898e202202ec05b09be02f402e815b013a3af406295871bc5027626f805b00ba056c04e8e7d130617d42f7948d001a0f840ad86d927e61c5c3498167064e3ab4340870102d21edc2f881ef04c6132ca50810f198630d419a8d9a813b016c02e84df02b6059c38a869102d2168c75180c31bc6098c087809d2ae2554c75388111d99027634087010f6e3b1474e93ff299d017602d84df0e2a1c5c07e82630ace1c5438b80fd00ba016c01e80590d2217bc2fa870102c6058497e85a3013a031406183e7049e523436c81ef26121cec0c68e948e7700341f085f10de6309c237888126a6014c7108053001a03a429394a713a63dc41468ee0849f0634741409d8e2a1a440b185a3001a4bf413180591bb2383c6ef80e90a4e309c23794a7032231fa02ec05b007a003434887150d261c5c2f785f50be61c0402e948d049e03f439d816302c24bf498485a3064e02747058dd91c1e37dc6f38523051a274c5f78c17183a00c419b85ad01462d4204ec71700b60174127873b02c2058c38085f50bde523498492fd001a03141f386d9013a3f8471d8ee71efa3f5c2fc828d2ab10f9e38a86910b4600341f08681093e309c7e7409d8bea17bca46800d0c8603bc36c809d1c7a387cab58e410a3e0f9a04ec00d07c217bc291809d1f923dc4770944b2af90276074809c8e77137c2b3c9831cf9093e02d87150e2e03f4131409d8a6a093a02ec05b0e2a1c5c07e826300ba159c70585350139159e29780c501863ca479580ef0a6a3c9204ecded1c021cecabf405d80ba02740618dd901d2093c7054263807a17d42f98262849f0174006852328e5027600683e11e56388c64380e928e5016e26f8059001a0f8402d80c9049e159c32180ef100a3c947518e531e5614d4419815f1c46321c07494a7013a2d6a419c00d07c21a4434084a710663cba402c567049e190c07784df001a0f842f785f10db220140f789ab1c8e3b0476694a11d7214d46b892b5267926ae36c814d07823914af048058ace093c3d7c7090db247fa321c7090e2a190c2b14567849e016c06480cb09be02f475e8f290ace3d347e587090e021e241ca4567829a2012127c05b0192032c26f80bd049e3af4794814f100a1c2438089c3087a016c065824f01923ca405f8e0503de3c1402684df1d7a053c73585ef1e9a0b043d78fd30ace1e1c3b789aa9387016c05f80cb049e381402684df1d7a053c0648f29275a0f044e1844b0f5d270e02d80c901963ca40f78fb90acd20161e081ac8acf016c06580c91e5207bc7828e6b001a0f843488681094617bc2f88f4d058231f462e83eb18c9093e02d80c9017e02f42238b77029e093c6f6804d0ace525c19480150169159e127805b019202fc6f684cb16ee053c22387090e2a13342b3857c849f2ddc0a7844700b602fc05e800d0bde1b6412780530996376c70b88051be207bc6f482c1138602b410a8de70bf231ca4e1c00d0bde01045ef8a0c900b053c05e800d0bde086c98380411bce17e49f1424f93c6093c0f786d9088e2dec4ef424f93c61b640f7824f138620144efce171c0218646f449c383de1c5c2f78041007e31d44e18c8526ba277c506957b05ae0efc52b49c38e2e31d401f80411e22551c7af82c11385278e36c84470e2e17bc2f881ef1902284c4028041007e2b9c63a8a1113c6551c00683e10bf24d1caa182c11c9520160a784471009284e00685ef0be2376c70b8de91be20b045098c7d142217e464682151bcd320636c84470be22dec70b8acd001a17bc2f89307256a2b9c5efc5f91bcd2dee0a783c104361a040269307256a4c4c17e94d300352dde223805b019202fc26f80bd001a0f842f785f11bc63a8c02684cb0db207bc75094a116ee4c1c02093f315cd2dde7668e470e1217c43808ea70f0e0b043b78c80906711fc28f8d068e7703bc321c43b2ab5016e6d8805b032236ca02dc8331b62137c6da86431b9a03446dd81ef1b72016c6d78db1001a0f8438b8701029a053c95a8dbd1aba36dc157828b17bd016e6d780e909be36d402d80bd035a0e3c1e083bf256a36f4768873a8c87374c3218dab017a57e2321c4df1b6a03143218dcc9563111c2be4833801a0f8434886811066128c6e680d11b7607bc6dc84df1b6a051c6d880bd001a057c6e88477035a0f046de82c118b520ce26f8db5106636ac321c0c31b76190c6d948339b6202f46d981912bf2374a2c5c44729ad137e06384df1b66137c06380c11b5655cc922817f1ba506960d2816e89bf137c5bd8ab089bf17d45bb85f12a6603045bd84df1c16162c700800d16ee1b6470b85f50bde52346f385f90e1217c43808de90c3220cc3c28d9890671b643b68e1689bf03045bd858b1c0200345bb86d91c2e17d42f7948d1bce17e401e80bd0be2111c26f8ddb03de37a430c8ae9260e37c41608c7c89bf111c26f800d01822dec2c58e01079a2ddc36c8e170bea17bca468de70bf200f402e80bd0e1217c40278145260e02146f8820f1bd2186469f81e92b823b1c44e8e1303e2172420641e9835e017402d883b1066239c0f495a705ba190226fc0c116f6162c5bb85f50bde52346f3803d0d121a442708cd52b8200f45bd85f516ee17bca4680c11bce162c66a804f0956380400686d91c2e17e402e80bd0e2e1c0470584f51a9237a41079479010a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10c14f801b13762bb4530872f1316549c0e283391082216ca358a18803700544bd847300362ab4020847300ea01cc038807700860a7c9e38c87131d006e3958043053e25ec3ab8a5d28ce006c1ab85bb0d3a00f401f8a5713622a8c4c0833b0b5e335411187ad157a24ec77e9337273e2a3201fc03d2782019c01f89a7190e2572033c07300e201d403b896b149500fe4bd801b0d5e1a74a3385bb0eae1cac0388077067600fc4b9936519aa18d44ba89930dc500fe19d872b2a4e0714643884110b651ac4fe403d92f6006c357872b00860a7c01f896f134229d419d9527038a210442d946b007901066428a7e807f25ec6428a44807b25ec64289f6802f538c0e28744802b00f44bd89d9002a0cac1a18017131625744b287eb12e6259c13789cc802f01d400c93311b5a25ec00d86af00860a7c01f8aab1452269c5528aa314d21e4c4e78016807f01d400c93311b5a25ec00d86af00860a7c020803f14ba0d5c03389bb14322bb457c8a79038a07941f591f880cf25ec00d86af0d3a010c14f8067139e1bac2d78271139a2682033ca35190e289201fc97b08e626fc5848a1d148209bc43989cc807b00541a1803d002a0cac5038def136e28ec57588cb17f2357201eca07007a26dc04a89a6807b2764137872f0bee0054195897b007a256c5808a3b0d3e08a4465836d0dd6262443c887725c226b40e287071086216c40385ff052a0964121873d086204d416c95d7297500f62398ae112f600f451e836d103a262a01ec2dd00ea0064998826f0e5e1a7c01e81c5163e18d431b85fd2c6e232c661403d84de17dc4b388cb012a18aa00ac30313b225ec00d867f08e6005401e8b09131654241998a3c807b11cc43a833f12ce54244c7401592f6006c3578043053e006403a93311b5a005450c899712ca28344fb8a1100671e4c11180178d7a11c200ac07500324cc46d68043053e01044bd80151376262c5768af903ca1e4200ac26f00ea00649988dad12f6006c33f8043053e01042398793002a263c4ae8985130254240f2806723ea17e4913401580ea0064998897b003619fc021829f08e601cc038803d008201dc00a93c715ce26c4a8481e5146a40348fa8237159d005603a8019266236b42398041038a47d400a89bf03ca2bf200ac04100ea006499881c523ea012401e90050086481c01f90e70e5609bc1c7807300e200cc00b801514ba02cc08f907d133a450c05f82d5076e04ac58f91c3086207fc2024303808225ec0398017003201d46f789e713122c0419f8c5d26620c0c50a826f06922bac0e2811f13390d264bd8b010f2626dc01f804100861aac493860f15522bd431a875303ca0d24913851d21dd25ee4e1950d12f6270a565ca0715962b3e1148ace92f70d2c4bd43598e660d62563c72f27f925ee4bd835114df0e0c52e462b95462aa43158972939f08a4113895c935b2bac51d8a43131125ee2398ae080bb017485590b1095e42a2309c5a929ed11ce2398613139e1f4456389ad041a1ab4a8696b5069627644bd8713145d273e4e7847388e62b624e7ca5306a254344e1484584624b72408c7330f6111d6808891288e72044039807100ea01dc3e687cf08e631d45544471867e1a942f3847088e71f3453786a510221e5402189a7139e2aa4360829f1546179c4b98223067e11c60e28475257e11c49c8893b108611cc488447188e211fc954867c88eb0cfc35288eb11ea224c48588451272090c23a939088e711cc1214d398d8a34e262ec71f0e56279a408c81118ba2fa462e8043053e01cc038807500ee4f8c6a48a6f98ba1e8c00d86af14dd27ce39485c327d1249e3558926902320443e789f292d7321c4b54d3f86ea503a408c7a31bfe26b41bd87a31a7e28bc1398811139b08a439487a300860a7c00d869d0d5e21d446492a325c216bc4b789cd2cd229d243ac03f00820cac43a8e2a9a7f1e8c69f8d591021357602080430d56183c493863503da2bd26acc043053e2b1c3d1801b0d5e29bc6a4c5af07d62764258897a9a7f00fc020823106824b72493c0410086249a4e6c7a300361abc5f489cc92df1abc4b74ae780860a7c6d68ae69a0f09bc5bd4cd58b561ca43528fd91209321e1f585af09613216357801a9903140c3c74c7f8eb2192c524495786e20cdc4ab44b1a72212c495f46b58d6a3de263ec72d25a531d65f48a4a98cb07746d64723808e1c8a4c2cdad130931763d1881093ab1d3c4ea4c3587d607149074bdf86be538a5cad537257d2dee2f38d7296ef141489a934096b708e48fe45918d4a16425a8c195031a44fa582d077032240ca54ed18b287a44ca544c1550625284e31a8a4286270c4c2c749e3a41a046437349df8e663eea4e9c2bd21a1270e7598a9c91c71a9c471462d960a28743168ea504f229024d5c72d1f69231676b83332dfd20ce1f592be902308343e68ad8900b4bdcb2089332801184e39c86128e77171c2e78a888c4f171c55d44e78c4e12cc273456788722312263d499097751fca5c44b787e62ec41ae8ba287e70ddc1b58b9487cf03141f942638ea60d22127c6a129d5017602e929b09664a5a02ec4bb096e4a4a02dc4df001a1c5438b85ef0bea1c0402d805d1c8e058c0ad81611ce6386407e8e5b0a4e098c6ed80c3049e394c73d948d1c964c242fc957c849f017406280c31cd6) (q (ReplayFast.packedGroup 6 0x2c7e09884290a6a0042337c6730cde3c9a584d60508f652c22c7c5c70b1d2c063a2921713692bf601b8133019a1f8257cc14b2c0d2bd63e8820c95db0dd4a1f4aeb842a0aaa324c7590c921cd43c34ae78e66192c6f5940d2ce23d0c3c2844702a201c229cc7591a72192c20087850ad214e2570c74f19052b661a585b88c5f1ae43174ad5ab86029a568c21d041e1a52565c45b2a36035c77284da957b1e5c7ea4aad88ba0f7a555c38114b92aa60d581a914d12a9632a86da95471d5c3c449bb868e26ea546d32b2b9123f63c98503206a23f2235c2d50f190a3e1bd846a847b09c401a8039006e2f7c43c88771086216c11e83a7051d29feb7e92be94f30a54478824292d3175478143298b76364a085c0c903f625a40854015802a0ca251bc015146d046e00a811a94eb005475d4a69802a368a188c015062102b600a80ac94c300545e84a57802a4b52305c0150c151b9600a86e491db00544764a53802a58322a9c0150aa5292e00a8e54948b005478b4a41802a39a251ec01521e528ee00a9306946b00548f94a2f802a5462514c0152a29188600a8620944b0054a194a1d802a4faa50cc0151ca1285600a8e56942300547264a0d802a323248fc015123d281e00a92ac93fb00549dc49f7802a4d624f3c01526d1277e00a93528a1b005428649d9802a4c5a4e7c015262100c600a8030810b005404249cd802a4bca4e1c70d0f1126fe03581ac88d7079423549bba7da25ca4dbc7271e1511ae235935509c926c62f3872f04de246a4d6c015088e4e9a0d1c36f0345184636286108ccf1e4c33346138e5a184a3dac7970f69269e1bc93f092af1a9c4ab44718f2611c200dc27100351bae19a86ea890b1e4c242488386e6220a40bc6a1102d268609c91fa84671ca411948cd8056233245cc0131171265e3cb93928c3f1cac30f49938e524fa24c7c72919d90d2675f834887cf01141f343f386fe0fca24bc6a7092d262e3e888e493130354a2d452d8e5a14b24c2c6a11ffd18961b6862480330ccc00c49818d42587a4bdc0eb2b2924a606b80b28a13142449447758baa1dd24bac231261d25ce1188e7e855708c415542b184620ac2156c231055925be2e98d8c92d705240a5878c92cf1e5caae42e58e5a0b923f2c74b0fc918f63a5863c92cb1ca4b2048198f2e20624aec6c91841256e118930884a70dfc12940198e5e558a005c03b2985001600a844b043a3232000c47b000a1ff4050800100160062181c47b06051fbe3e88f1285330134029829909b21fbc2ee84651185249e8dd90b7031a45f2462c7330f6d21d60bd90468fdf1fbc14c92c915ca2aec53986c910e62b343a589af2dea2a82439c7612ce11fbe6bc82988a271ccc0358053009e01bc37e87030a2519fe33f868509b50a6614c8ae48fd7149c074812b294d1e4637e87030ac50d3e029804f0a0e1faa14cc34f15161e442f0829915411fae3ad85628533141c3c8879f00a60084011804f00da01bc759875b0ac61fac3f788732a9a0fec39a85470caa019c0e982990f0d21ce22f86af093d1fbe011806f14e60fdc3f78add0b5e21ca3f7c02300de0fdc539806b00d20074026804f00da41fc9f183eb0fde029c43a8181215611f47f948759ffa11f48bb47eb9d6601ac034805300460134036806f0fd6540453983f720fe4f8c1f589df035a47a48f584b320d91fae56e87eb25a23acc011806f14e60fdc439c7ef07d6207614f8ac88fdf014c0269299215e12cc94a47eb8b5e4b4453947918b9e1e4405789ae8f230134027904900a642cc035806f15423acc39d8ab30afa14d423c473b80a6013c28391de869f177c572873b069e1f3c3e88add212a2b521a7c06b00d20084036806f14aa2aec54587910fde2b741a7907f0fd625fc0ea89dd27c6071490a47ef8b562a823f5c06b00d2014c010804d00da01bc1a7907f12fe07544ee93e3038a484c25990828f23014c0268d948e8b2414a768f0e8c9f15ac4b084f10d5e116c36485f30be20034b1783e109b63cfca8d9586898f00542b58961043a13c4364845b1442135cb6280d7087e4c4438087150e121f2c2bc8a870ac106be0d784c689a31354268869a855f08c4157462d8a924ce2315c2311d6d15660a1811f024a1564442460f801a370c23d8f92807b1abc69c8dad0be202dc6f5940d007a480c98f95168c0b193c6f245fd8472042a28ec015247911ce1e6842507e1118601a80cb0fdd0d260a584430b0a15f43c0877b0f060c1c14d94910a12181219dc0150e161e142ae821f25790c0e0639600856b1cbc1998227118a2c7c1c98a428527089c19796a884b33e9c7ef40778286427c11882fc80eb08c413e82b080e700540429307043a1e1a038c01501ca1884983878680cf1aac32a924880874a2480b847b2501010639485ab1fb256fa01fc02908c24e74149403d8d5e1b1427c864d0db5006601d847b085a420200ac9c30032294c5f480148033006401e89b70082010c1c78a6e80330064021838f008200f45378988807b1f4c01e401980ce00f412d833d003201d4998803f1b5a2b2a033c041145d010e23989bf131e096c01e804108e6290419889bf071e005400c8075266218b450e8acf1b5a2bf2020c01504622d3200dc72b066a0ad200ac9d9002a294c00d803f807a1f4c568403d92f62b6200dc01512f6) (ReplayFast.packedGroup 6 0x3e2e10a8f8a9f1f04cc87e4863806e218a7c5cced03b53bee7c58efb02fe06148934f8ba32a44f40c891f09ef30bcc1e54e3f889615f2700ce011c7d0c4e28183129ee305442be4f1388864abcb4d962d0e6a334271fcf131c7d3dae223849c9ea74b8c05945118886159cae884da87b70f6c288466d86f219b214bc29706a93d361db87869e8b31840578b909e7b117c99640038006069a79dccf919c233c44c98ce68ccf1ca43334f37998e005c6c44e438e021c5c38a8a149307260c7214ded85e60aaa544ca891e6e05ec6f64f37a0b205e48224f3383fa48b2793c78726560a6a792d08b233e06348a94f2396960cfc6014f1788ee3472789c3a3073a47223d9c7330f653c2e8479157031a468a780c0dd00e53bfe037806b0b05395611882a10f0d27ae4f58e5502f605e48204a498e361e1c14b8a489baf375c77f817b02f240e277fd065031a44b273fc0d52d3936f606b8072951344e4838818d2321271e2828a8890eb39fc6de8875138d194e32980849df746fc0bc9180853b0a748fb4ee1a3c244e40c791909dbb119422d85b89d7f3afc24f4ebba49e472c0c29152893f1a04348849e9d6b1a0434884a699db0ab467682a893bf1c5c38a89de947b28f41564e8f99b233e42d78ce69d0301bc035857c87ab110c1ea427b84f60aba73fcdbd224d39c610e8db09cd744f48f2818f23290f76aa483dc9cd30af417540bba1aa0af487f4097812e02ea201c4032c3233e2733d15924aa0b2490e4e65831205ec8dc4e5d8d62547272bce5724be45b416092329caf395c8ae82bb2295395e15e82c924412c1615e82c924452a765828a9c93bf03f44ef4cd18be6334271dc0471c75395682a8181224139360c49030883b1364231841c95cf00ec0678e4c953b2a74573904b0332445a729c179030606148d94e139c2633e20dbc1b703b217d438d4e5180521072726c42d080937f6101828b1bf938ee0248045206d38c6830828720d138be028820f010938ae71590ff040a4392715c203041643aa711c2890516450a275c50509d5386670c91a10332446270cc193031a45526fbce191bed388621683f09b6301346d84e1fabba029a70cce1902f605e480f4e19a17e385e0c69022960b2b9c5828187030640c2063ca4109b502fe06380bf019603147f640bfa00202fc83840c7818e033c0608ff49c2733642d68cf09c0b0edcb234e01874238fa20ac41519f137fe1e5814f035602126fec1352bb20bb26fbd02121ae060485e4df180a610e40424ded830244926cec5f50d021c5c92882ae99cb155c0934bb18bc62ec2671c6af1fdd335e6ce8c32975b11bcb054bab8d021a4425146098c120ffa146c289051a48025d3c13926392e9675985c71a8d2d46229962a961341a48c4818d22612c1688f918b0302414a573cae7032605f40c7903295cf2a740bd8179207d2a560078b5102f205fc824400f801e2d44582400fa096445c0cd9196800f2a542918007001e2c22339d09502ca5432000c42d000119b60f285cb080e37b2305c7350c1519ae3ac8ae68633055418c4665829a038c28e458d8b8e16ac3948def0b1a23843f39337127a252c3d6862f0cda1a743328cf50f461ee412c8dfb175116362e38def0a0616ac3e687291e7a163433d866b0ce61eb449d8933266e4acc31786cd174e335c6728ce30d5e37ec5d24ba78f4633bc67a87b91be609625d2cbad174a2e9c6f98baa9bdf0dfc5d44ded815e1b0c9c78b6d10ca19ec8894de9826214d42b94a75809a29d21eec6910d12136a1ebc5b90a220f740b483d70945204e029843f1025379e06f84412c11379629a80e92905376e0a7857c9bb30b741064b5182f62d426ebd04d230a060488c4dcd805600941174a4f838a38345278f509b8f14043aa93a29b6716fc4824dab804e36aa2d8c5b11b6536f608a89c702f2060482e4db9a58a52126cfcd9f16c536de35480169b4b09c46d24db396662d1a6d8c0d701091b3e2ee85db0d9e549233cc6791ade17046be4daf8e9621f20ddc1bb045e36ae01282829b4b09bc6244da38e961ed2109c05104260212131c26f04c50be60ed94e705f21e326d0c72d25b657ba0dbc1b703b135661388d58802f09c419980169b3f16fc5b04d9d984a16fc60f4d9b8e5a1cc461c46798b8e19e25add01516b608d411d901296b72d6c8054b9586662e526ccc37705892ae65638ab9257d365611d85f916d1193e3ad96c90f0916c62d8864e9b2700ec01c803520110b1e16382c599920b1463d42c7858e0dd41b88b9097472e8c1be8b8a859b1d3c1664d8d8d463fe2235c63508d52e561388a4329c618d443c88770f1a1c1c42d82d5172934067178d009b0f442c2fc91029ae700a4b5b4d718b862d5a625d1290302417a5cecc4b03ca2e726aecc4104de2faa6accbf104de311a599c37f161d2c361bf8b7e8c9f2ccc1b68b188b630dd41b88b0c898f131c32785b09a93481492a828b220133b613d81d4991b079435e8379045209cc740892488d301ec99843a5840e0e92188c469062101e603c82fc86c70d8c13787970a0a046448d886128490ad613882b4990b440487a82bb21dd0d161a2950d28164262641c219043e0aba63ac67f0dc131761b6801a98430d349674b7b84e22dea5fcc5bf1af52fa622283d707f52f4635686c70db52d36155827b2661))) (q (ReplayFast.packedGroup 6 0x16dc6198b710c7a347c13882271b161aa4ab68d8c83a31f3c0e8430f9a060fac69a42e5ad4232620e8cd1d198e2b7469d86c91be6363c2f486b90e960b946c480670d5619540e886df09ee0212172c5030e5a0fac3508da105ca14a41878abd117d275e4b087cf1a7526de4ac8a6892f31abc32a8a6909f6029422e4965a9521b7a47ec6af2db122ee68f86a50f5a24e445e852907c20fac14f8d8a8a2b0bd404242838d9225640edca690db900ce3ad85692436076c76d82830d8e3b1c43593bd2be25ac42dd854506ae34e4613832b069a22ec28a803312ca342460b88fd177d259670e815528be2c4a019cc9517de2ce46558cc300662e5a47ec6a50035145639488fd12ca25e440b88e30a2925e6139827117c1259664b8b3d1976321c5f848fd99aa23f470e896504522c4247ecb3713ae324a45dc8bb178634ac6a58caf18ce356c0578c8c9177309c4bc8dd5062635ea141c1db0f3a15e43ad85770d8e3b1c9de86af1cde14fc3708661299613ec53495df00420d3414148a3a58a2bb240bc8e3094a4a8a32ecdd506ea23249d2894d0c5e2b84576463d816e1cd4355829d2b4a1972252c69f16d1076e1a1834d24361d6c2bb856903b61b8c96b86350efa1e0c252881707920d5c31e88bb114630645ae8ca914863532451c343069a0cac51688fd11462d4a47ec6a7044e2d1c2d7930d0dd630aa45dcd1d18622dbc3548f368c7b0cac6aa8d9711fa27cc31e8b5511474c345b4481782ca0a64554463d9b361a9c11388e30dd61be460689ab1871129696b80b70dc60d0c1a686af0dc21a3498a8be919a20fea0edc343069a486c19584e3094a076c31e88170d9237cc33495f1184e228c60c8b5d1a1632a46a68d4f044e1ae423848a3945a228c5928b6916d62d8c13885e7136e1d2c3da893891471e5435382271fa224ec49c88a316ce2ec46ba8d8508a617a445d4bb1990e0fac78f8c2496cf302468b8d0f1a3209c42f38da2902f02dc2718343069a1d6c2bb84fd00f60a7440b8c1916ba342c6948ca91a9a089c35f8470902f0d0c1a6832b145a2d9c5ab8b5316d216bc40b9351136d2d9e5a385af1fa224ec49988a325c22d9c608881718552d9e6438d3f179d2d1e6048d1704e2071440392e11a7e2eda516cc9917e62cfc3fbcc87198118f60ed84a506860d3490d87f7146237cc3348b6f243630c46bd8d1d1aa6331c6c782710e62114c28186a9044e18f23fbc1db094a02dc90d875b0aee01ec27b829d16de1e541a1834d243634ec6188d1d1aa6331c6c486bf08a21aa41f582270bce1fdc95f4979993e32fa0edc4a5016e138c90d875b0aee076c33484fd2ba601ec06c829d1aaa365c4f9897916e127ce2d78d1e92f30d346aa832b1fa224ec4518979181a305440b8c3892f30d341a18d5511fa089c35386eb06ae0f246e28a9c91fb32845fd8b47190e333a334cfbb2591076e271834324360cac61389791992076c51886c92be235543348b5516ce2da435284532d1a26da334c34d1aaa486c613832b044e3f4449d893311464b843348271062e05546be4669981a30a461c83eb1e3d076e1a6921b184e2ec405b807b053a5a6c6aa81db1a3e30cc5b88c351b150a760338735053e0a7495844a58af21d6c2bb84fb29aa1abc6f5896106860d3490d832b1b0612943348a2d1cde1adc47e8cb917922aec6a38b631aee30941ba8d3f139a021439486a70bd21d2c138801b10f221dc32e8707123a35d428c92be91fb3f7c4f98b5716d62d745928d710bd21d2c394827111f927ce353822713e6353c6948bc10e96170c7d3837512921ef24f9c5ab13e62ef4608837500353f7e6548ca3167e1a9c4f94a2d8caa29a45648a8b15422aec4bf86a313e519a66f5921b1a7630c46bd8d5316de363c6638bd308aa09c43988503044e1d2c1ba86690c7912961a1834d058a12924ebc6a7046512964bc8d551afa2f546648c3316e216ac2524979a436365a252c6a70035117622e84a4847b2b7c5168979047a275a6dec04d1b793f6e0a793ac9fb331e46c48d8f166a2dba22ec45d2c993f5628385a49f8b1d6c2bc80709f6b06548354e4da62a16e25d1c36f06f62e8a70cce191f69315610680131a152ec61a885b88bc7178c62a8bb098970f34212840c952b2a548379137031a463a54aca9520ae06048914a9582f605e4821400f952a003c62581851c990c4e0aa83129f774b1c2dc42539a76365c1298bd29f73141c96840018196000201fc0a3007d139e21384e686330dc418c4fa78f2e5a2a6f4c4291bd136862d48da09ab30a146ac466b8d5a19aa11ec339047926260fc947c919b0d1c46643dd87ba3e9a453c6c9114d14261db898888c7118c28445538056154a038c44700e12db61bc8b6c821300dc08449678d86259a273c0cb09cd3ede1b094189f6b423481c818f2099268641089a09b8b1e042bc909e992305fc0c4905c948313646e284dd00a6290225bc4b707e60dcc1b38c909f673cec67d8ce10b8633c232ec7350cba1e1a0e8c1d106a93ebe5508add0b562aea45cc20d117242627d5c20d0fde42624d9c9b319f13ea67d18bc09b8b13646e28fa78d221a2426e4fa5857a0aec8a64fa3979216ac5e94f938d3206f44f34d9f9b3e2dc223ec47d254a407423d929c88fb11f480c8477203511f623e847f2535030606780c12169) (q (ReplayFast.packedGroup 6 0xd0c3cf94d505260a5c5a3801705061d6c283825312e615dc019834329aa1e7c14982970cd209543e7829c852f0a5c6aa429d9696300c66c8c8719e5095612a8cf8852f365c5b88c331a3e321c6c5429380ce085414e42838ba6519a129c5770af200cc12984010aee15e40198253002e1d6c195835504624fbc136829705060a4c67e832b0aee1d6c2bc803304a60d54118801727de09b414b828305261f3c3948cc916e2366447185a70a8e27ca149c72914aa322c5a585e311c6169c2a38e8e85071d6c00b85770af200cc129835504624fbc1368cc719f22b745b78d9705060a4c2dd8545274a34e44a68b1284a7095c195826913fa38bc5198a0b135e36b4063cacf1599005e00b834b002e00cc12b875b0686031c6a38aa1277e339c5ae8e5f1aaa21ac52b8edb06ae35345e08d290bce088c4b340c7802e0d0c3ad80c700a22b7455d8a551b5a1e4c2818acd0bd233f4435946706ae52fc50589af073e2772063c0330aee15e400b83431fb61e843ad832b018e1b1c435946714ae3b6c18d831d1df216ec29f85490a8a52fc80194cb1a723d1c23a92ff04a60ae443a94cf0b56518c6378d75166a309215ccb4b0d4e3cea129ccf91fb230c2063c017068615a40638b670ad2031c00b8343065628b43e7832b0066005c1a18569018e28b43d08b6f1c060dac12986c91be6363c3a586b90f923474357895d09e2116c2a2969484a70dac7018d3b04a6309c357884f1b1e18bc4a4933726662f4a129cd3b0d7e0dac2818ad92cda36b447081dd17a64cdc15c40c7865635f46cb86f116e2140c2d587291a7a3f4449c88bd0a520f8414f8d8b07d6347c35784f108b6393467140178066005c063921b0e66094c3ad886b24360e0a129c5490af21d6c2bb8dbd1fb60e2454e40c780661d6c063886b07620e0a063c0170a8a34e401985790aee0cac18080c71a8e35546a987cf0b1d031e00b85df0b760cac0638add157635e466a8a72818f15dc2bc8033002e0c042ef85450a7e0d5411886c90af21d6c2bb80b71f8a36f4063871a802f1d6c763803304ae15e42bb832b0ad2094c39986ad212a0d4c7bf8dbd109e059431e88dd1f8a2c4456882e5277e32a45ae8c191a9a0ddc00b4b1189b2153400742e58e663dfc90d832b15a215041728d3119462d5c6998d0295a333246be8d3d11062f52129c75b1d8e00cc2bc8577181a3f6c46e825308012376027804d001d094e2bb85790066303412985a715a1094e2bb85790066303452082528a832efc678425386561d6c76385770af200cc6068b1106aa08c40398dbd00f615041c488dd0f9e094a606c3bf04d227f413395dd0166013c0074bfb809a014c26c4a418d9202dc2bc875b0aee0d541188dbd1f8a2902568c5790eb615dc7d78c2706aa08c47e28f0115a12ec63e78a5495b3363c7248d3a95a31abca5489790db5150611880b70eb634e43258541149123766648d7d1b2e364469e8b71044e1a9c7d68fd08a57140c29544758f422b6435784750d3521ce85d817b237d213e2bc875b15a21b1443989ad28190e7e3a981e5073d151e4bc878686030efc1d889fd009e013454e42838a0e0c041aa40338eb600cc141879d109e1b1c43594672d623b6c18d853f0a92151ca6587330dc639bca6e8f9b117f16e46138874909f0a0c019884e9177375c1d383ab1c0d22ae27d94c8909f1d6c1c1886a898309c4189430186223f52141c28306b20c040198401968e3552180c28306b20a0c45d88ab0cd210043e782559a3a34ec2e786bf06d611443ca8b6f0d522f4c0578223266609544248d8f0bd20c02200c283115619a445d832b1b2e34f468f872913e61a943d6893b266e2dc49998bd484ab36b469c81dd0802095442784c091770a0c019832b19f633e439488ab1d1e336433486a519c21eb449992b3279e3142455d4d50505138e342868d0dc10a0e01982831176138c1a58b4689c70a0c1a58033050622ec5b38033050622ec1958a2d0b8e0dac27187cf1a7637cc4b08d8f1a3a1ae43a587c889c70cac01985770af20a0c45d8a2d06d6171c22a87cf15ba22fc2d38c2712f21abc6f586e31b1e138c3a588ab015e3e8a45fc36b0f9e140c3c7874b1b1e34e45e98401264522ee6aa832b069635f42b485031b2e1ca42d586f11a7a258445d46f18b561ca428185c51e62264c46f869f117a362c29483e1053d0a0e019832b117e0a0c5a386ad1bd632a46a38bb11a9d163e6448bb119d10a0e45f80330af21d6c2bb832b0ad2074435690950b4e37ac2c78abb0de20a0c69846f185ca33c22c7cdeb0a062efc1b586f10f1e2fec0aa88dd2762163a5fdca330506328a378c5c70de21d2c1898cc2977f322c67a8bb18d7236ba0e8c1d116cf35ec4ebc7cf19e107463ca85790aee0cac2b48a2d16ce275c61381d096cf1f3c66393e111b928b62c68cf8917f35542bc875b0aee2d9c35688bf15ca28b245fc6ad1bd633246be88bf1b212d9e019832b19f6365c6648d7d100b1ca42d5835d10092d1e72f8ce6967b1cac60c4b1398f2363c1b2862e96233ecc5a586a719f12b86421952685cb42542d3873306a616dc31e82e506be2b846128d7516c636dc6874ae18d7e140cb6e878f11c2237c376874b16ce5c3c5b542e599722fcc64c82e50b861cc47964a2d850634f245fc4550f321ccc84a832b06a6) (ReplayFast.packedGroup 6 0x2eae342868d0db52dee11882ad16cf1c343c3470b8e061c2c3c344c38986230a516d5f7294922ae4558a2d23cd2d26568918b033a445a5a3ce9702f239da59ac6ad2785290667f8416937f00341f08baa842f085c0e949b38e2e4ad4158495980d226fa47eca411dc1223673e81931bc517f62fe8b33031e412232cc8fd114e51ec79f46578cb2195c04241b5836a52323fdc9b323c626cc8c9819320e517f60c98b32847308e43fd85fc883b10744ac888c883b1b2426e888d0c961072455ca2d11552cce85391b3031a45ca590d28f22fe063c8de49658d5e2592174d49500520ba2589d0b902f646f2588d24f213a09249154b0d803a0084117848890cf2c340be8866961b46cc0c3905e945b28b472991290316447a56cc77f0ef21c6a568c191032e44ca520ca4102fa05e48b64a41a35a060c892484f8da6213a516c17d02f245ca4f9c17b02f240f24dbc0dd15a926ce4d991af02f642924d9c17d030e416a3b1c76304190296052817302ea524cac4800e92f3304460f828f185925ce19f8b5692b310fc26c4953aa7635bc2e58d3c92972f543e68bd292271e343c4873529c9143e34f969e89cf1cfc63740a5814a139c51a85dc89cf1774273850f014a22e40b9870b0aba4ecc17d811291bb244c46e833f1ce9244e6188bf3066e2c9246ecb6f0666331a463c33716b90a4e1068eb3052522f65788b6f1b12290c61848aba32e063c89f484f8dae15023e4c4f509ee4ca23dbc3751e0d1ece160913a8f531ca4393872b18351e9e1478cc28f4b4ecc38692ce894b1a9c25246f189ea13dc4e686df8f1a19a636c83ca86ef19a41bb8b0d067e2cca334c37706fe2e821c8c335066e2c82052c669014a1c0434087b70dbe4fb433480a50e021a043db81f1001a0e447be8f830a3e397a36fc00d07c217bc6788cf91876339c35f85ab19c617647f246bf99e6339c1f58cd88cd33a7c052c0a50cd21ecc10687d1213119a667387b31d6518f62f3879904e257ac95f45e396d20fac5a445bd8f322dea273c5a30b3e11942f040a5814a27dc0ba84e702e516563e6820c8a2b0bdc28a458f94d21e122a3c66105ea1e3229fc4fb09f2021229cc08128e9139ea4983892b122a72052c0a509ce177433c927c89cf139c052853f0a8e096429c83a323e2163c2ec45398a8e33bc6788cfb19f233645a58f730a0a1d3419f88df0fce300c463894b046214e46288cf50c5e0dec5d4458f8d921e84b0c900702ea1a1c1168ad52c3625622a3cc3b1b3e0cf45d7454181be2b52273c0a50a7e360c2408d010bb247c47f1927d074633846778cf119f633e42de84550d7e1d3428287a90f4a238446f878f122224741ab8221269d02962a080a51e6a1f3c70940a58a8202942a387a70902163c2d584e71e75163e2a380a50902176493d91dd04b21d94357846f0a82254c93c84f9264233bc670951119ea107c20392768a8f12046804541984e365c6b68d7b0b7e1d342828cf9014a12042ec8d3b23ba11541d483970756496c29d924f043625144f7935b213a05ec2ca40a58f56309c6b68d9717f233e41d1839d074212042ec91cf23ae05d405296148a7f0e4429f91db0a820e5c1c292708a7f09641c885410a7e35b46638d7b1b2e16fc63c8c27299e00f454b92c5162514fe1c8853f0a8333bc6458cf9136631442f1967319cd14fe3e784e70b5635521c8c53f082a0e8c1c8838523c9105620a8c8a8a7f26cc3d596c1198d139e3e78d7c802f005c66344e18d9213c49db447598a23a94645440199923a9463d43dd95e21f3400bc0171b2d0e7e3b0936c86b31a2434080ed0db50c068c09677237d0b9688d904f0302461a15cc44b088e1b7a12ac2551cd50a4e3b18d5484ab09540c1817923610956893817d22e1076e36484e083a3111c80741b788863daa019c00d086210947e440178e7e31e200ac015002e041400b85ef001a00cc00a85b700e72a8456483eb14e500ce00b8015006616d474f4033802a005c08280150696486c00b86890e2a1c5c38786810be21c042bc875b0aee0cac0b581650b6e05b401981f10a8201cc6de8fc5142a0f742a483872d9e0b1c7cf40738d121a0436e87831fb900ce2bc875b0aee3b6ca3389130a92198414b8a14802b15dc00b954d001a1a4438a85ef0d021d6c195801515ba2a8467b8ac90b761a7c1f58a73262a13c4545899300662aea00ac01703b63a7c2bb954d0bde15e43ad8073184e00540e88ec71fca06dc0f88e03068e1f3c14e8ce683a33a7c2bb875b0af255340398c27001a1c042a4854505263f046de8fc51e02383c7e78dd108f6139a0dbc5770eb615e400b954d00e6309c7638fe503a22904b674015801a1c5438785ef0d0217c42f98701071e09541a689fd16be1e1c7ac81b7002a3c344f689b71dd202f40248ec508362e9c2128fc083b7005c34486910e2a1c5c38786810e0215e43ad857702d605b40ed8fd500664b1c2a48a15201e0ae473886e080e71a44340870105ca546c03942e58d121a0436e88ab0dc10ae68078ef90dbd0a5e6de8a750dc10a4e34486810dba1b844f68979201e309c7078e7303023b120e8c01703e207445a341db8aee005caa686890d221a0438085790b72393427d8fc503b509563c18c3e84a71b643c340338b663a7a00bc01706b215dc01980170506094c3ad850712e6)))) (q (q (ReplayFast.packedGroup 6 0xe143408701000e55c43848785043e00341f08691094605242f885f50306043ca918c2f06050e160b5800681df00341f080ef1d823af41c2849f2ace3b121c2c169000d03be26f8de3000e55c4006803b07c21c2434087010f0a381c4098be702d2127c74f907b184e059c7eb8ee91f0604ec1d1840503f251e478640ab89be3a8c0648db4800f001c6ec8765070a02ac6338171020a037c74f84df001a00ec1f085f1184e1bcc7d7888113be050ca3c851d187a0ebc07784cb0a5e55bcb3d83f31d250ebe006803b17ce178ca2c851f27a102ae344851502de02ac1a183af103d02ae1c280070eca003438485ef0e0202ac2db86bf0f0a1b641d58c4f00190e5e40a8d00870b1d946e7800c815714540b780070e121a2438a87010f0a283c36c821f070a4b3427d896116f2202432185db1f7e02ac0f88aed19dd0e1638487010f0a087c507800d0d121c5438b870f0bde01cc2dc8251201e390c1cb941b07091456003800d0bde037c24a80730a2a283c4e6451582da1a0438087b1000e12542f7800d00e61d940b68db70d261c5c19380df0806283c28a4007800e3a7c00683e1093e1d946338825820a309a003c6890d261c5c9b1800707760ed4193881faa4a0b1c6e248118aae04921cbc3471229001e9b187650d261c5c2f786810bea001c19388111b6e100ca4682b0800f1c24380878526c6086c00686930bde207c0278a87104a1afc0b68007072e371448a90070705209600683e10d221a04a8d8a68903f4d8c10d800d07c21c24348870f0bde1a040b6931500e61f5e4f78e428bc7337c006430396461a4c38b83271bc61d9400686890bde1a0402d8daf1b7622b46d083a3103e069c18185e3104a243ca9e87d71b620cdc5118a10915b016c38487010f0a378c3b2800d007617c42f9937f165222b446a852f2c5e0e8c7608e471bd23ae20c1c7090e021e14ab881491bc617c42fa8eb700b62c8ca9195311b5e0e3c4568da106060ed4708818302f23a2a708ce4b03f2393a456c00d00761fb420293bb1d7a39f44568db49b773ab474481791cb5368674e81f91d41207e1d18765001a00ec0d38405104235047088ee703f23c22181c00d0076069c202881f1b424eec6dd8f2906063a0a705cead02763df2703c6890d0203743704dcf9d82386cab48e7c9b6f00347be8e292ad23a22627cc4f1e552ca66f1800d0076373a591cb291b6d04f609e8b231d81001e6f18765001a3b0475e80071c35373eb3d8dcf1d81378e006842d085e3f2a1c2c38503e10fce0bd8e0a870b0e141f98dc49bb35634acb4007800e36d26e7c00d00761fb4b3d93bb1f963a4c1818dce9bab00341f094369b8b1d940068f991c5a55a47454dbd9d3a3ab46da8d951d9904f609e813b1d4d36de76081311c8d36be02480471c9d368e78281f91dc5368610081fb1d9d21be106801310dd160eafb85829b3f3be454e4637841a2b2431b8acc9b331a243408d990db9366e037806d0f950f2634486810dba0f246ccd41f0dc109ee0d9827b266136363638ce89ab71b1c6ad40978d8e1abc6b892c1012d35c636484cd1ab72d043704d4b8da24cfa1b9c37906e6312264ac0b91539195e134868f0d0e27f432b86db08824b620fac433192906e634381b903e913462ef8fb90bc1025e34d84d1012d0b961728d4b20ce06348974d4b82f605e481d4d2b884e102c91784ec9a1321d44f58477151133fe10694551aa533f6a1191d099ef44740c0905099d31b8ca5986e099bf10942178fbc90a321447e181d3005e0fda64bc6af2d1d32269ca8bae8c9f176c74885de8ac31b1c36485de8abf4c6420d433b8eb6157c64b856100a6193c19d4c3b991230ea66ecd8f0f9a3642668c433279a30fa4a5c94b041932fe3ad87331022324e00a878895e31dc42b9476b997e399c8b182c12449158e3ad855d0ac5005e6688c93041a369457880170ed6238a668cc931bb22cba0fac1f5266128ae3438a2a8c0f1b2430386e08c0b49fc10641f58c0a07d2667c20b1e6532fe73382bd0576451a582cb051f4a457a65dccbb02723e3a65dd1d5026a4382164d0c521da0b2487b4c89848e3222657d2252486092484b424b808a092c42b4c9f850203f264bc6fd0e061582633c00d1c7a3a54ab48fd6953708340098a9b153e319a64ac429085e4a4a329c5790aee0212328c6510ca5324e1068c3317c61cfc5f94c8d851a43a414390f69913092c843485590aa0832633c4330fe530fe21985729877547c845407980f601e261cc1c50d46090a61ac7530d7a30d2335c6c50cd52a96259911092371aac55246e993fa0f0a0edc04d00a6076a2e1c6e90b8616fc66e46e98dd2337a477c5e90d7a2af229bc1e506f61ae42f4826f0e9a23bc48d94d110c214dc1694c3583ca0d8413782d72b351bbe3aa8d068a77088c22a8797186a1bbc37a92bb0a7530d622a87971e621e3c47086ed1dd930a61b086bd273508fe12d8223047d23be360837b04de4e344774c178d4e3bb260ac1e524612fe62f38bf8981b08c428a878897f31e64138873128b92efe96f8932967b18d498642178caa019c10b878c95db1f3c6b64a49928e2514b6d87b488d711acafa46258c4a0e9c56749218e522cf2451c75504e624721bac375114624823dbcaed258a1eda17ac78705ea29225d7c45f2b3d19266c786491b11) (q (ReplayFast.packedGroup 6 0x4d7c3e540ef9306047c09392c70a7103b66ec800d00760f8426f87ed01da27947168e8b17fe5222055c6890d021b74055868100061a2438b86e11b323e5415682191da2000c42a40ed911a05f40c38dde81571a2434086dd0d121a04370809d02da059405580032856376434486810dc23e5410c81f7160e36642f18b27052e03ba00fcde3001a0f847bb8e0b003d00061c78dd91bc6000c00680ed087e2d7c087836d1d7a36d46ea8da100010db600683e109be007ca0a8ba72ac10d6610d80030e121c5438b870f0e02514c4f78a1481df1c5c157953501dd0a5e006803b09be101211ac00301020d620f7c22718f901c6001961500fa0d6202dc6890e121f0c0f88f870f763d8a00fc01f1b42069c411889b09de368a00fc00d0076019420288b709de3af2001c0030d0241ec038804d009e07ba001c00300e2057c2d386930e2e17bc3408701003e1ec41938a3300b60ab45018ed113c227144f48963132a09cc1b6872703a30cdc471405b8006074402d880303ce357a02dc071009a013c340805b20f607be74f8faf1d2a39cc0c68e0e80b701c438487010f0a1e2402985e3009e016c0368003001a1a2434987170bde1a042fa816502be058c3d8832703a21b640ea82b103de0e3c1db87c503e208d47be8f1b1daa38a472d82010a461c8a11ac06d0bea17bc0ea804f00b601341bb8e191db23a2c6e18201047107be38b807100da17d42f781d500d64c2a0e8c00302c6003403885ef137e01ca0d7cf831e5e3d647868ee91c7a3a5411a81ae80e3000c0e887090e0207bc0a780710736000c14b81ef029e1c2434087010f6227b43c3439b8006074407186890d02053428e839b088e247c36e439b800605340e880e30a3a39120e8c1d100064d8c002941686070c0c7c343999f063d641cc8f2e870b307460583eb186d0c0e00685ef1fd6374c6ca8eea852f000c0f7814f002a2ac4a0b81ef002a000c2258dda83df391400181d10e121c04332878883a31c24380878926c6000c38080e10e1205342c740a39e5e3c341248e0e803f05940014007800e082c0ff8ef2800f3d7c0fe8f10800707bc0e880030e2e17bc2fa8007291a0aaa003c0a3000e007cae481d128de07bc05180030f15028e0e881ef0006028c38b92b50555028e0e887090e0207bc3c386d900061a043d88007001a0f8434882972a36128c51b94c9028a028c4ef429783a251bc0f78003000e0a5c0a58ed104a50a5e0e887090e0207bc3c3821d000e112c00186810d120a5c780816f1d6e260a0f7c00703a2086c0a881ef088e039453a8b7913050a867dd8a3083a3000c150839b0d021c2438b85ef0bea1c043d887870796296c15581d08543001c3c18d5e84a700342f78c191d0a30220e8c5ef180633e467989991695000e00683e103a2000c15081d10d0241ec001870904a63954a248eb70605094e00380150006052c71f400384a6074400380150e121c040018ebf0db21e1c2238f708007094c00380150e121a2434087011d02000c3c381511ee201c4a9e400383a2001c340907b04a64ad43c18e9f184e36a4762800307523d62150c1671d69094e1298007002a162c9b14253800e07449b18447002a3a042be814504a600341f0888113bd094e0e8868120f651240e88f2f000e005476286890d02094c36e800d0be217cc9308fc1084a012c26f876500761e0c7ac81391e964b2c7869339058239ca129cec507563cba001c5e51d8a3d6471e8ee91976137c00141d182d61c2438082a1075e094c00383af002a111c34484a71f7e05b41c281d1099a4dd2253c007075e005428a921b02da111c00683e10d221c542be8385028a129c2d285b91e7e3404265451585423f7400685ef0a2a16dc35f45158542001c1d780151fba05b40f88447001a0f8434887150afa0e140a284a70b4a16e479f85c309972d1c76444a783a213342d985d8875f0a843848701075e1e1a20ac133027238921d7c3af0d121a0495a86e0875f001c2259363002a0ebc90d88d30af90ebe0b69363000e0054150844b075e0d0c1d88a5d001a0f8438486910e2a1c5c34087010afa3934094814504a2016c47e85e10956003421682c709da38b43078dc326f622ba1f9c9bd15f62b3c50d43af82da001c00a9363043a112c4f783858e121c3c2be8e81028a390a150c00703de111c00a8f7083df001c3c19416800f001c9b0410f83de2c9a084c1fd03f63c52077cec11c3639f46ea89d10211001e087838502ea001c15080ef021e001c75b83f5001a0f843488681070a129c74f81490e121c043c2907b0a3a309c06c8874870b043c340800702ce231407780df1d3e052438487010f0a283c10f851d10262de43888ab31f5e14c2087c00702d20e14087418391ba0bcc20a410f800e55c43498717064e03bc0a487090d021c043c287b10db251e408588dd021e060c56e8a3306620bcc52a41838a3a0364508410b801a00ec7be8e891c16370476a8f1b1dee10bc11b8049021503be003800d07c21a4434080ef0946060c74f817505423adc41283039d8a3a540bc8e7283f300342f78dbc830700341f086910d0203bc25180072ae20e140c18ebd1d3a36d4756847b04762d4a0c1c0072ae20e1434087010f621a4c38b83271bc6003401d84df03060e3c179947911ba3bdc7058ed5009207e4202418381de) (ReplayFast.packedGroup 6 0x3a6c7e481372b6501c60008e9f003e002c00683e105cd016e0008105003e000474f800b000600341f087170bde17d4613849f1d6a296ca0f816112b6094a00fc01f02fa002c0a786890d021b6c36e844713fa536a019c14f000658e200fc00b000200341f0801f093e3ad40ad81610106016a00fc0011d3e000c2f785f1003e00047eb800b001a00cc0ae815b1d2a3744045809900e23f3a04cc0011f06000c36c941f1f2a3cbc1cc81f7019208e2038c42f002d00ce0008fd71c7a04dc0388dd1000600340008fd7085e00cc62a40718016058403880838002000c36c941f1f2a2c1c10c81ae80e3000471e8fd7026e0034291800b1d2a03ac083880f11b2058497e842f00061c2434486810dc2004414982e319fe14bc702405b80023f5c0068e3d0a463fa41f080030d1217bc2fa8e6f291a1db49508d56806711ec7e786d9283e3e545838f2f1eb207dc10c80c9074e016a00bc47b019657fcb02400b8002000c00683e10bde1a042fa800b006601c424f84472b02020c9af85851c36005c92881510a4e3b346ce933d2a6a306a041c00100e200341f0800b093e111c2378033000617bc2f8886f000600349af8585002e05147208e7b030a1fac7f595491f9101c603880030bde17c443740718066002c00080030af623e49af801700e23f4c51892c9104901c6001800d08ee315202dc0011e1a0124797800d0076099442b939728ca028a019c0010016000c2f785f126be005c00fc86f1fd1005e00193c48017000c2f885ef10de007c000800d007617bc34085f11fd23b347f084df085e147c09d8d4d153e3a7c6a380171aa6309c2d694cf00661fcc00585c10a5e3f244978fea806717bc2fa81f703820754777401f8002000c00683e10be217cc00f846f093e13e467186d9283e2c1c20d813d057208340098d4f1a5200cc1e6800b080e137c3148ec080673ef43b88f48803f0004001801f283e0414106944900023f5c3b88f58803f000400f80172891007e001800118aa378c2f885ef0be63b147eb8fcf09be04ec00b801f2c5e10fc9bc852f16e6571c78681091535007e000800d000608340098ec51fae04ec7e0847b1ba2007c2b688cf112a3a542b7817b095651c4707401f8006083400980011aa600342f78d4d07c63b147eb813b1f82102426f87210be2353c20384ed1d3e22dc6a38827296a4ed200bc10500030004001806b00de161400080078006366c029804f0bde17c43888ab30c6e214a000c6810e02001c0b587b10e2e1c0438a80010e12001c128816b02d2005c001801f038e1b6400187090d121f0c8ce86d9043655c43e483970605007e0038169003d005e00b80070d021c040b587b0802f001c0af80171abd007e38b87010e2a0004384801e802f00cc340800702d617d42f78a5b00064fb434487171b321b841e582ab160e071c0854007802e001c0b282e30006247c1e08082803f26fc12885b8802f1a0438080170f62357c00b87170bea17bc52d82b10006000438486890f86366402d81f0802f0594003c6810e02001c3d880070002007c9f680030e121a2438b87c303e2005c95a82ad00b73b4410687cd1861005e34487090f86000c12c83b500b626cc46e400780021c24344800706a21f0c0018faa800f007c95a871700e20abc19580010b4e000c3848689000e0d0c1d887c3058e005c7a04071803e00cc1dd8358806700040b680030e121a2434087010f861ec4149401f80021c2434486810f864d8c00f86dd0d021c043d88003283e19a412c401f8d121a0436e800126c61a2438487c303e2000c38b85ef0c6a3e54641801f07920d5c1a1835100661f3445e40338006083200fc001000617bca1586890e121f0c0f8800d04b22cac2db87ef19d60fac66d40078002000c34487090f860962000c0ab003e02ac000800300e2001c0e387ae800f01c405592b501320e3c00086d9013a00cc08785f10bea03b4a99800701de07e420a829681df1a0438087b1092a553cb0d802501de16e2076c0710156026400086d90e121a241d883430f8a48fc22389fd058e05147458eb102f2398204cc0710156000436c80030132071c8ce409980e202ac171816d0156046c00180ab00021b648ce80718156000410d8071076a03b40b487c91b3e1a44349809881db02ac03883b500020eec9f6836d0db20274019810f02de1b6400185ef0bea523424a8b5f28ca25f40768ec11cfa3ab47668dd51d621db41858cac80e302ac00080e52c2900060558001003f057c0b281e705c50006340870100021ec4055800127da08d40389417071e000c38b942f16e62d7c21f82e3256a043c0b482ab11ba007a171c0030e2e4ad415682539da2215211ac0ab0e1201c41da886b0469007e75684df003d08d6001829280e3000c7598cfe800302ac001800d07c21a44340816d262a00041a88353046a4e24001800d07c217bc106825318aa0b8c35f4001815601c40b592b502da505c001942f1d66000467f407181560eec038436d81ca111c51d411b80061c2438792e926be1f5a055c0ab02d6206c08d42b982123bc41038ef2823702ac0af80ab00061a24340811b0572560208dc0ab06da4fb46af816900061c5c2f785f514b64d8ca0f8b070cd20aac085c4030215026608d924501310db60b580aa82fb000c0be40ab9abe000c055817d8896))) (q (ReplayFast.packedGroup 6 0x115e167853119510dd65e0837f0d820b3c6548aa106ea23b490d820d174a1d0c3de894916ba115c7d08d4c88af2f0411182cf19522a844768d47277e179c55e8a051a150dd66a982cf19520d0c5e086c11542115c2d385150b72294c63185bb25e21f344a2820d0fc62d742d382cf19520d0c5508375272234a460c8279200e4b3c343811102be25044fe8f788a2b0b3c654834317820dfc36087b90f424efc5508a2f0d5e2d746a385c70f9a14ec1068d2908b613c42b584c70736503431a85dd0aaa15142ab8551169e353a22bcd5317820dfc36082cf19522a8451a8d470b8e318c9788515184e2d7422b87628a2b2a841678ca9146a351c2e38bc10d82318c978894506fe1f3410685151a16115c5ae4515a6b62f0436084531eda1bd42428b5c88af2f0411186af059e32a43d093bf1292251499b8dfb1a9e17a47d384851a52113c36484f119c60e6c48d918c86eb2f04111896d04ee15b21aec4f10d5e117ca0684c707364dac2e88ee485eb2f041bf94410c5e1d0c6a7866b04190b3e22b8d5518c609cc1ba84ff0d8e4efc1b782cf1db63b0cb588bc11a5216ec6a384bf02aa115437a86ed27c90b3e17a837506ba306425388c718c6350c08c875506de09cc17a8bc10452232c2778f1d10ee353c0ee8d651b5a0b3c106857b0ee2459217ac35d18320d3417a837506564f9c3258d4f18c6339c3128bc089ff2a8438f8727041a295c6a642f586ea1e8c17a8cff06ba0d3460c42f588ae35543ce837506ba30641188aa10eae295c3c287871a9a318c00a82f30bce1c9c6a18ce705ea13fcb2e8b5c88af0dd47ad845706ba306455082f3069a157c7bc81ab155213343c688b10a29157e22b8c6306e20dd412b8bc116ba1b0419b853d144e15ba22bc7b906ea1e8c14943759aa60d744158c1886bb0c241ae84570abe115c3d182931782115c6aa8c6306e21d3c19a828512421e649df86c10452006ca0783750b4e21e443b85bb266e15bc12b85751a9e17a4a1c891109fe1624227859d1a8d15d6362864b251a39bc6a68b5d08e2342a2b7cacf269215b66328d4e8abf354c90d88b888af4efc36384571a9e17a42b68edb2d622f042af8d288adb318c6a1836f08ae353c6318b5d066613bc5e0445786ba318c36393af06ae2f042b68d472d62350c22b88612586503c3928d528adb2f0411493af06ae4aac2dd8c6304e24efc0aa892510f221dc43d8d650fce115c6a18edb1a52265c22a884688af0464450845703ba36b4106455f897e351a1aecce70f324efc2af835d0d5a35545ae8bdf044e4e942b6907b0cd6353c2f486b90d6a16d433e8d0b08a6351a2b6c35d1f55157e6a98ce70f9e355467f8a5d06120e0a1aecce70ada21e499b835d1a522f049998b5c86bb0d7476d8d4318c650a443092c30abd15b61ae855fa9c62d72268d4570b661342240d3bf0f5a169c2408b748ab3519c1064161894e459a00fc01f02c1154e2f485e70c91150632386952a42186a1b2cc5524360d9466c453186964bd21b2c3650696543462a4365993220ac6048365071e34342988877264d14c613887b90f2a3eac68585010e621ab4a88963d1a310d961b28369171914761a5950c894f049c07c84a68a2b57dc6ff44f382ea05ccac48c2f10e913be114875103ca1aea270c577002a15e437444df83662d3226dc27316f91336118875b05e64ecc3c3857914d1132e2258bab1aa1130e1148e8c81ef1d5c3e3409d915603dc04e44a7985e53fc15644a3a76a16440aa8ca6893f0cfc9da405b8bce1cbc02d449587d602aa245c6a50d3e3442244c33d132511ae1a3897484c709bc235826288af1d2422b404182aa1ca413883350f5a0104499867b249510fe6dc862e839f195403382170f1a073ca6c8850882b3d3c1934409876a0eec190440582aa4bea000c0011ab50f8e0008d4a812f000404b43e1800257f217ac00105e90f5e0008b34879300044db43af80022c321d6c00115b10eae000884e873700042704399800215021cbc0011e4d0dde00094c686c7000456a435980022a3203bc00100ed0c1e00085588607000484f42e78002154a171c00116810ae60008f96855f0004736429b80023f1a14bc00112b9099600095da84b3000414d425380020c1a128c0012a2d08e60008884846b0004a6641f98002122a0f8c001299507060008488837300046f041af80024caa0d1c0010d35062e000871a830b02bc11481a2800f001c9a2894282fb1f3c2c6416d83ca21320b0ca4925e105762198575147203ea08dc0010d921a1c34c811a827b1a1c34786da823735c426d410f823207948a3410b868225d2006c6f9001904265df9390820f1cac3938c04820b3be4544409d915602745a48e53223d03de0c58b4881df03bc07b81970316067c82540f781de219c8cb819320ed03be07780f71f6a462a07bc17f0312414a077c86723cd03b638289c2802f10b400b40c989861362055c72f0c79028e90181b8813b05fc56840998e5a0eb2041c75516ed01c607b83d680b71d541b1403389e62b2a00fc6710cdd00363a88e788017033c0d340078b96371a001c4291bc90006001800100de01ac2c280070003002c000814f00065644a0b800b00660006000810500e2016c00f80011d3e000c00683e10d2217bc34085f10be6309c2378ce30abe21bc0068fe11c82) (q (ReplayFast.packedGroup 6 0x3efc34685a085a3156490d8027021e09cc12b835705a2105c114940310f221dc43d93370fce4d9c2368155059e263cb3e87530b764aac7818d3688db1d5c1678d3b1db63c0c6b685bb13c5105e2ac921b17a6009c1ab810f0ab2486c13982cf1f521ca40e88b1685a32f242ac921b1af60d5c0638027021e156416884170ad211b42ed946688db3c0c1678d630b761ca47e6934d14ae179c6ba441786ae009c0878559076a0b443ab93cb0f121cd41678d63184a35d47e68755066a2fe2168cedb05a10b7619a8c8e85a3095c698941d191d09069418ef8830344744f99130822b1d54275410f83020454087802704ae0d5c637820d17222cbc0aa871f04520cdc3538917110621e49d28c61108624fc12084970136169c2d695a318b50a9611c8c06830304540878027018e0ed41d883570f4609a41338a57015212941ba8be318de2e442d5801a822b0454a3380271d660b3a08ac5d51df2043c3d180c7076a0ec41c0826904ce045452b80a91e8e2cbc7a28c7317c62374a2241158baa3be42e9810f004e0ed41d883b904ae0d5c5c8820d165e31847a286c3066e513c834909110921dc4961909b122e4ce44f9410f8ab2486c63c40278702009c62440a994ae1d5c087402781521d5c06383b5076209a41338a57004e043e11893cb19da1e1c0a58a68804f031c0548a571e8e0e041dc83b1076a009c66192ff04ce09a490d879d03021e3432f8115185e043c76d856307b2155420d411584d202a406383b50f1a29a43ab87890772314c05483b50f1a18d41c083b90762031c0138cc30d8e486c3ce8357022a07e412b8edb05060a9413794bd174214ec5cc42a596fe4f6c5f641f9824e05bc0b9802b004a586c11781f88303486c3299339021f2fcc0878181067e2e846668cb703ca071408c9140830309bc3a985e9161e2d1459d8b39134e1e4c280921110c1043e4ce8181038a2c3c0878b3a83032e746598119228d009e13382690d8e192cae78d390ab6105c05686530296009c01e80a702dd02a61da83b107020ee43ce835701521b1c134826705a2330c955875d03020a94b1b86330c8e19344e7846d1d5e0f8c24f82dd1b9a049a16ec2dd0419127e0888cec88db099c134875d0d8e18ccb1b89cf2556060412b8edb27ae155c2a2815302220b7427f42a58eba1b1c95581810f3a095c0ee84172406137c0178027093e3b6c9eb84ff05ba30bc2ab82a507c605bc0b981f908d913fe5cf8b43194a13fc5fb80af067e37d224fc02b255616ec3ae86c703021e74093855f0baa0a6c16e8b43196a2fdc65e8c9d0e56127a16ec7a305b9157e3d1855f05bb2fcc46e82dd19f9157e5cf8b43196a32945fb82230d8602bc1378b6c8aab35cc1f142d18bd202a41da83b107020ee412b835705a23b6c9eb855489ff2e7c5a18ca509fe32f22aacb9b167e328c65c84ff84461a9c4b342d18ea608345cd8b3f05a232c226fc20f09bd02a61c080a90eba330c3af87410dfa0ed41d883b906ae3b2c5a28cd3174232dc168c22303ca1af408c84ff1096359447d82d10ede1872054c3b107020ee42aa80a88ab30b4c1064555985e09a466386c70f3a1ab47c6836302dd02a6054820c85a7004c22b40a987720e041d883b50152330c95586cb03020b4c1c08cc685a74bd4b768a050e4a0b4c16e82e485a72fd45f88bef0c262faa0c0cef901ae02cc2698027221d02a61c08b9b0c2a4bfc1d88381077207941698cd325ea332c05496ed03022d0c7a38bf7038a47020c0cccb2dda2d0c7a38bf7038a45040c090788153095c1ab80a915fe2552169c1e50c2a4bfc1da83b107020ee412b835705a602a44aa85550ede45140bc919a8aab1dbc8e242d38d7a079412b855105ba1dbc0f682d311fe1fa427f82230daa2d14a028b1c8aa34714842818122890b4e0f282d2818f0e040638a3285a725548e3818122a1031e1da83b107720d5c0638a0b1ad6095c2a8855505a626e404a89a88aab2bdc04a8aa685a708a4139875303ca1af427f884b1092359496182d31e0e014402685548aa309cc6b58051009a486c2a88afb137a1d4c0f286bd045213fc42588491aca4b0c1698f070aab24d40c690628aa30cdc4af8337066a1d5c3b28273009a0e3c11485510ea626440f286bd09fe212c4248d6511f64b0c169861d1e0e04bc31a820b05da1e1c434823113ca0fd4b3381791c2d15466b58986818f35ac12b8a0b018e26ba29dd4670b762e2c587826f0ea60cfc3338b968a632aa47a645158f26305a27fc3c507960d5c6fc448188ae004c2ac4457859e32a41ba834b1f1a0bd46aa82cf1952318c1ba92571a8e1e5c1a5940b19ce2f045ae93bf1a16114c7db8d4f298a5204b0584572876306222bcb5d05ea35541678ca906ea502c6738bc1050a09bc16b83db1a9a1ce472e43db8672549c4788ac686eb2d746a9837519ce0cf417a8d5517822a8427f84570eae2974a338a5706ae318c6a683db1832549c0e2940710810f6e6a685e718c6339c19e8bc104b6088c17a8d55059e32a49df8aa113760d1c4668a251a8e259c6948edb09020f6c49d8d4f266e30a222bccff06eb0b3c65482f5286a355217ac37519ce397c5ae82f51292210c1678ca9154223b46a3837519ce2f0436093bf0446115c6a685e7157a549c6858d4518310bd61678ca9154223b46a385c705e9) (ReplayFast.packedGroup 6 0x230c3708a7b089e11944c6825715861aa4111879705fa2c2c6b58afb06f2474a17ec04d00a6230c2328ac30f2e19fc36486e104ae113c5fd85bb06a20dec69c91d315f50b7e208827d1435041606383a9020a0bf416f840513790b7e1af8add00d60144027806d05bd0bf61af836100d60144027806d0822079425682df8d5a5ad41f9839f0bde0bf452f8e5705be162a256c05315f635ac69c85e488232b74202c3f30bde285c1cfc6ad009a013ca86907b02ca2a72082c0c707520d7c13e8a1b04fa26f41b08053004204140f2839f15f50d860298051009a1632082c27d06c22c2c255805300a22adc08284e5291e104469c894915de18d45818707131a1cfc76b8a3f27ea27a21b0c9bd00a601446b58e9115f62adc50d840718290d7e1af827d137a0de450d435f880a0fcc1b0835f133e0dec4fa435f86c20da43e8835f0a3a26e21b0c9c114ce0d8450f4405937a298c1b08a1a87e729742d0435f933e27041af899a8753031c24487a30c0a12240298d39159a26bc057879300a60134572897f0b9e0dfc31786a7044642848518949095a5952063c06d00de0fcc2f98d6b018e363400585d8870316b420242998bce17a457440c78be635ac1f9829900d60144026804f00da031c4ac8acd14aa26bc1c08a33141602bc0f2906307520e8c2a89087068e0bf21c0c3310c4a282a063c6c7123635ac3c980c707021b8425286af159a26bc5198a0b14e608a47ce45f38532014c2f98d3915ca2b344d7897f04ee282a2f9c3f30be31e8c30245ef93161fbc53345e59606298c3e88b0a8b431ab42cd85a087e715641f9921b15b90fce1f98add0a3a0e221f9c6c712360fcc577921b0bc90fce36380531a720a640348051009a17bc2f885e515f6298c50d83f3147e0d1c4de81e5015e421c1ce83a3210a516c83143f38d8e17bc2f885e514c6014c69c898d137a0cbc12d83f28be31b1c0298d392dda2aac0638afb147e1b844de8a1b0f321a7435782291f3a29ea2f7c3570bde486c55580c713d228fc3718a13131917be36385e514c61b1c2f289e900a634e457d806b00a2013403689bd05fa286c05782d703ca42122f2c6ad0dc201a4036826a85330a6454545c387d6014c02885ab0e8a4a5430c923a89b3013402988c3089e35e453b85e90d7218bc4a289a3090a25c214cc4d90b86013402986c918ea230c23285e30bca35e414c45e5809a014c4618465019218d46bc8bfb0bae014c69c8acd15762b745398ab31ee623849d089af03da282a2f1c06900da486c13545c389b2014c0268a8b019219fc6bc88c30c6a11941a885c30b3616840c245c38b862b742ecc20d0fa629522e1c04d00a61b2463a80c70c090d460268053118611946bc86c90cfe03243dc8605030318d4029805100da01bc2cd86630c661bf43d8835115ea06022d0c06d00de35ac3318bd089b3014c02685bb09b22a2a2ceccc313e207944cd459bad6a0084011907f0e7216dcade45918b5e115a14cc5b9053116368449231096648ca2c5c053009a497425990928b13096c6eb438780a601340278a94847353fc8128239070d15d61d685fa8adf1d5ca0442df85be083226dc27109b515b639886f68ac71b1c15c455f8d821b320a6c14d05f91556971969c8aa71aac71941a18a0606822a7cb1b066e2f9208dc79b0b6e338c14d84f1098e463408d4543819a0e9229dc1970322458a27fc0db035913ae8d3915b031a424a00fc7310a061d3c137801e897b4c0ca2382398ebe08e2152c2a50a9e4ce21aec0b70bba0d742f0448994ba156223cc34d1ef10f6e16b83da84fb486c2ac425984fa0ab2079c0f302464b9412c444991f2005497143e7854654821c2c62b02dd0b7600a88b085b71d6c3c48e9903bd09662a1825885b3112410942d18d4e1222167c5af279109063d487ac83f32afc5608a990e6e18ba0c2ca83155e2b143a28af2830329645288a4d0e8a291a02ec05d13fe148c23c410f81ba53ea082cab7137a2c2c5488afb051e286a054c015248d009e2258085043e2f5a005c55928ce0b441d8838107721e743e085d303f20b442e982dd0ab2486c0878027076a0d5c0058d6d0eae3bf43c4871d1a7609cc3cc82570eaa0b3c5e985530a0208a49b387e90df5002e16885d325c616ec05482dd0ab21d5c77e824124361d940878027076a0ec41c083b9071e1e743dc825706ae0b943ea894f12a2241c4f28827097a002c08283591bee0604144897b18262e1c0c28c228303060408c8bc7191e34ba082d42d05a1002e1728a31020a13ac2cb8f1313d613fc3c38735070a0b6416d83e700163d1c71844ff8efa07c41ac8dab2c3605ba275c8750b463c5c385962113d512f69718f3d0b320f5447b887513d63c5c08240a985a2156406383b5076202a49e542dd8ab20b749e582d1018e0ed41d880a9a7ae02a216ec55905a20b7414185b30ab20b741dc838105a2169c3ab8efd0482043c01383b10f3a0d5c24087c1097a07e661781f8897b095c23681810232343435284bd18ba2f1225ecb83191e303a236d21b11b9105e34685991f7d0b76063855905a21d5c77e810f004e095c1ab9259082e11b479e859b062212f416785af1812340c16e8bb6897b0ee41d884f281534b8c45880a8893f15742d1446d87720ec42ac82d124b20ed42d1870b0aba112c25e857c882f))))) (q (q (q (ReplayFast.packedGroup 6 0x282257c227066609c40e286a30e5e006453c815901411166281863b086e10c431c8d250a1a348c2d5866b1a4d0f46199808b08b214aa127c1d91aaa30cc5b883d111ca0834664921b066614c467d41d9986617dc2c38d1f049e0d141a184970b722dc40e283d11ac20cfc0ec43d1990e365a04cc5a9106623cc45288c10131076690494c503b1093e22b8cfb16e230cc39781c510660ce447a885f28d631ea04fcd55013e347a112c60d2721027e2818c330e5e179c3cb845307d616a435089850e8a3c3c4d5824f11d623cc21988db118257bc296852901160404571809f11aa1704008409f819600d444d87ff09da027c25a84af12160f4411287de8a53140c2d483eb0a5a04dc2944531844e09c41f58833149e2ae447583931ead14ae281822704e2006418b887910f61c1c3f392bf0a4e164a00fc5c7003d144e22d86af0345125e2d4845687f30fe4040838687af1ab41eb84970dc107e620280150aee15e43c18023241607e2286c72d1f6214a21b2c3651a3d13869fd845689b305049d644cd8a72536a25fc5dd0bbe155c46141af835e044a029c34700a50b366b282cc895b28ac1f98f4e8027004c1ba449f8d1e1a1c24bc0d90371124e13482de804f051417a401d803a009a208c01d0a61101600e84e087f70074266436d803a0db21fcc01d18190fd600e865687e7007433243af803a19421d4c01d0ca50e7e00e87c8870f00742c7437b803a1bc2052c01d01490d8600e853e86bf00747c94351803a28f21a7c01d0c150c4600e8aa885fb00745ec42f5803a26b2153c01d054d001600e800485bf00745344299803a0c42136c01d14c1088600e8a2883f3007437241db803a295a0e0c01d14a5066600e8a4a830b007451d4181803a28d2082c01d0c41031e00e8a24815700749c14085803a2872039c01d143101be00e8a0c80db00745034069803a27f2029c01d13ed014600e89e6809f00742864031803a00c2026c01d0109008e00e89cc80430664894401d804215640298023003a1ee4028804f15662b3455d85bf1416177408c914f03ca26ba010c0c7004201a4037846508be13f2010c01d00462acc2e6855900a62b34010921b15ba115c74085010e52013450593d904de09b44ee82f31842057c24f404d809a013c54e83571416031c2ac8053159a115c0118ab30042486c56e801d0b9a18bc4a39681128a140474085e90e9a1e541399211146627741a182f30dbd008e0558023003a1ee43d1806d0e761812036c023003a1e8c1ba8abb1f5e140c313806d128a4d6c95c8f31089e076c545406d803a1ee43d1860500a62b3435c92f11415008e082856900da00743dc860505ea01cc2dd802300de177c55d8d7914e60fdc4da881c820b008403685bb003a1ee4302875b27660d3c55d8faf05ea277400f8a0a815701b456e4073818e01a403785d129aa13f2036c0210a264c92010c01d05ea01b4184801d004204142db85b500de282c3a7802307ee1ee445c8abb2a1a0a7c281897f06a601cc56480ab13b901b60368a32820b0084064d0950ab1014e0298d3880db007452a8af50f9e147456e406baa1a1562010c01d17622b7200ec559018e01a4029804d00de0074064802109fa425457287751e0616ec56e9095053e014c69c8acd157629cc56485c306e90086064801d15ca1ad4063879d1ad61b1ca33829f09e216ec01081c1020a08844ac8a8b00d62aec4b78acd1566101c1c3406b95ba115456684a51f4e238495c84568043031c27886b50042256403581710eae01b41fa82310f1240bc0ba406b80d601bc2be801502e900865d78faf2b3e113c6b5829f0532519c2dd8a5d06ae00840368aab03aa060407f83f527960d346f68569146609b456e84a5030a2a1454c84bf13510616394852b03a225da0c0c171076605da082c79d018e54241d740c9804601bc1fd8ae500d201b43638a5d2be2002c135401d818e008c0378e3515ca031c06481050b0e16e424384930f3a060436381a3053e007406480c700d2161c2dc848709261e7436381a3044235ac14c806b00da06b41358185094a2a2c1ba9377135d0616026804f14c626f42c4898c8303161c6bc85b8803b00740109509045d0326063806b00d201bc35a873309fa3b2c76d83531d020322082c053009a04143ba8aba820b031c034806f09fa16cc55d40c9a43615bca989426818f031c5058379135d031e0c08105018e03240fc8185151635e453941f980a601343ba8a8a830b2aec52e8e911ad6114c16f81850e3e2bdc4dc8a1703ca07e216fc6a500da29746b5806f0d8e33a412b879300a60134110869911862a3c4fd91d31349061652e8e9103f206144d741f980a60144027914924623bfc7c89234830b16b4352857f0b763a443638d6b030a4ed47b9832b11c21f9c49b893d0b3a125c11488ef130d061650081e5156903260c0810503f217c402680531526230c2328d7917f616ec06486350d92246c0c241f9830204140638a8b004601bc6bc86c917f616ec1a8891b07f2014c69c84d9009a230c23280c90c6a1e8c035806900da07e42d68e1f1dba010a0c0c105018e01a4029804d00da0b7c0c08a910cfe1b2413586e08303014c02686ad07e6166c54580c917f61b246bc88c30c6a16ec37084650bc606040c242df85be09f4029804d152226f433f86c91af2) (q (ReplayFast.packedGroup 6 0x226402293390c5a14bc2a68f850a963dba022c899185e389c7558037004e3dd40088f1900aa17ac2f48f7b086601147b7809b081a58a479c4045804e3dd47bd8433113630bc0088f19008a14bc34184ab125901167bd8e271d0e56bc7c0960b093205ba013c0271ef611046038c2f005a51dc1fb848d02ed009e22080111e3201540228eab004e01dc03f81431e72023c04d84911edd026e066804b08520e92047cdbf008a30bcb2f407f985e013403dc0df02dd01de01b80351c4e36fc09f80df0099009e0fb807f00f60114755844100223c642f685eb023e04946178e87004a039c07c8e27004e00dc79c82fd13b23e2477a8437009202cc57e8df5011a1f62022c44100223c6402a85ed0bd6050452280e303ee3a1ca239303185e009407380f91c4e00dc0138f3905fa27647c48ef5086e01240598df50186023476f40279c4e00940fb85e90bce009c7c4821905b23b4c77a828b0e8e09240598df4804f389c012852f1d0e11046d385eb0bd210dc0988901120622544f2882f081a0fb40998f6f1f023b4c173848d0c110046022844100ee3ce40088eab0282291408281f7042a3e2476980271ef604c4481882f0266017e6178e26804f017c6ed4011808a01dc79c80112926389c0478f7b004e07dc10a8e8701ae3b4a047c04500ee15a479c86d91f121e341224011808a01dc79c844100be00447bd405f81ca051401381051c5e07dc10a8f891dea017c7694077843607ea008c0450a5e01dc00884371f12041408e808e80230154008408f808a369c2148f6f19ca0f4c2648f85091e06241718df480ef011446b88e702621b647c4404580ee3ce404d8045011e14bc7558f751ef610cc0678f7b1d5601540088d411341023e04d8eab011e37d40bd8e86811f03fc6df808f125103fea49809b2cbd011604d8eab00ee3ce47ba8da7028a110c0228f891ce237d407f8123046a160207fc54903123e12022c145019e01542f685eb041610d407f8ed3042a01346d880dd1bea36fc02280350c02022407987d901ce048a07fc20b007203cca498e871c4e035e25d8132813701dc79c809b1ef6110c002806f02563e2466782151dea3b4c99c805f807217a42f3805f01e607a444e409b81c2050403b8f391eea0154219809b1c5e013477a81f7043a08540248f891da604c401c890911ce019423080c51b7e561c6fa409b886605042f585e9088a10e47c48f6f0262240444a9627081901de6d381430436035c17e8df11f123dbc04d8eab078201dc182409b84362de421185ed0bd617a42f3809b1c4e524c2978eb7081a0a1415188971da620bc10281ca81373dd406785eb0bd2026c6df95891bea12cc695409b81fe026c0d240d781ae37d40708eab0286369c0c48f85030e3d8418383b50462400a0fdc44101ca2de209cc42f025904ce2f685e70516072a055c21d015504c62f485e70ee6082c21b8640825b17ac2f3852307e104ae107806e81e715347b7804b00aa017c215889e80c321fc40794891d0d017e2f585e90a5e15347b7842b081901660fd81ff1e3200147c44057828a17ac2f383f11c4211cc21184311eea3dbc7c480e30a9a0b7ca52405580aa3aac0968e590266389c09c8f3902763dec0948da701e5015602a8f39026a04bc7138c2f1cb1015674380591c4e04ac72c81371ef6369c02a82310549015674380591c4e04ac72c81371ef603ac02b80550bda17ac0988dbf01b6017c48087d9011a091c6fa405f9e423e24030805f0bd2179c31f41319d0e016471381371ef63c847c480eb00ae0154030805f0bda17ac2f485e701161f6c481863e80b3016402b80551b4e17b42f5815f02b63e046df808b185e396409880f11ef61f643fc95d506923da2130c15b1b7d093e0788e86848f02cc0128c0684871b3c2d1868d08ca54942f041eba4364f7c2cf8679184e4a420eccb33036306c40ca8191207d06c6829819b223d055e1b5836717a9046e6f78cfa82034d5c93440fd8eb608c417984050f11003633681190b96101c0064073a18a0a1c860404181fa00c200cc5f70032040408d85870bee006408080731aaa30cc6cb8cc90d3e0102039c45b0d5e1e849d585dd07361e8414d822d045601cc27886af231a104c2ab93851e7e00c40b48c9e820713c436486af0cb62582080c0190206355408081571b2e2dc49c88c3282af365c5b8893b0bce34f422a851517a9040e2db9095213104062d385ab213242546cb409f856a1c4c113832d04e2140c2f3879704be09840d88ab9158e0fa41f2885d10b2040442192e11052040c61c8a97062e12bc1e881570ffa20e404f87dc8363098412f82b50d460e4c17094e3020221e41f484e8808316ac02041598fbe562a050c271066a201a04fc1eb0fe9006604f8c330e5e179c3cb81d91aaa140c1278a8114fa2d5465086a3038a09c4199822708b20564706873d0486082408083d10142040c3fe8295003220e442e885902ae1c1c97088290bfe538c1f287dd0fea0b2c12381ea82b30ccc13881c50d46140c31a872f1082210c449885b0b7a24ec2ff829505221d0429382d50ed24e446928f431a4d0406113833304e2071435185030e5e1fc43f087fd106a12bc08084b50486210441f889310b616f49708291062e538c3b48159057e218c38981eb0bfe06c41f287d883d7185c0f544b587a2) (ReplayFast.packedGroup 6 0x1be1b7808680cb02241dc8065077e4c0c07c8323004a01cc1e0806f190a038415d90db061602cc03a8b9a81130ee403283bf260603e419183c100e601bc64290d90616021e1bc8b9a80eb0aec126902680e70f041dc90f700de021c1df8c8500ca08341dc83bf260603e419183c100be11b2037c065260600ac997406587820ee40328089077e01d40d980b1017a1d9403789d321f501be032820f00de053c17a8005088610f4211808f1c5602ec04d90c100e6432c86685f9079a1914481882f111607341f7823b08ee3fdc0b190d2817b02c41e080bd218a434410680050ede435205ec3c10772019404d8088816315a41e083b900ca01fc0d98089077e01d4901836f013643148608395050e03b41908bf281370af40c790da811f43e415e90ce8113083c1df80e107820ee41c790f7219204bc0d9806121d2080c04382ed041a21b443888b311b20224883878d163e06a44e79104811301bc00284430846442c6c38644810f1dbc3b8910b000a441a03fc3bf0782137a03ad0f522020af486340658592019487882c12191019615e82bb21850156582805480c70c8c140930280c332346a4405f985e0964981405980b245a48d5818f24e5016629d91a9033a447202bc7551e39015691b8b0522e20b0493140458eb6324a01dc01527a900d63998558804f337410640119d0e009c0088e59032206347c292451be9009e743802700b23aaa013c0271ed200ec7bd84431eea004472c804700aa17b42f5814f1d0e03c40228dbf006a032c04587db0fb21fe402b8df501aa01340fb87ed084e58045d68f6e80af00440c68e58808b01140ad8e26808b009c7b4803b1ef6058c7c08443008a0f54b4d92af0c06012e2d18c26808b00dc0138f6900763dec0b18f8108860a9c0fb80db1d0e053c7ba80111cb2011c02a85e90bce126c022804b1bb6161403b8fb90a8a1d9446286f3075e18c4a678fa31f123c6412e888e8097004472c81911f09011606d80111cb2011c02a85ed01e200dc2f58159011a37d404380b28077004472c824f00be3aac7ba803b1d0e012c71380610866004472c818f031a3d846fa80452b5e3e02022c4330022396402380550bda17ac2848f3915e2233c02287d88097018421980271ed2004472c80551d0e06346fa804b119e30fc578805680c300dc01a82611c4d00ee0088e59007637d40c68e868077004472c853300763e1202bc76d1e7224ac7c4403b804e3da40088e590a5e14d4ace8f6e804f009c7bd85e70bd6015c21783f10a3e3e0409c8e2702be01d2013c0570bd6179c0138e2700763dd4223805f1d56053c071806107de0fc423785270b0a15f47c0950d0541018601d8f75088e017c755814f01c601340fb80271c4e10c421280611f123dbc41b83f31a3620bc79c81331da500ee2f585e700ae10b41f7847b1b7e009c7138e210a4e3e0402f81631d55009e02b803b0bd6179c0318f8908620fbc0138eab00fe3ce404480111cb2011c02a85e90bce0db478c8209019a0194484863e80ff009c75585eb0bce015c0318f8908620fbc0a5803b002239642f4820b01623c6403f8f75088e039417a8e2f042a3bd4769876f13121904484883c80ef15f43ad8584804f179c2f5805700c63e2421883ef02b636fc23f802680c7052c01d844b00c6023c7ba81051e32026c79c80b11d56038c03b40b18022396402380550a85026e0478f750f06071a047c5e70bd6015c031807f07dd02267ba807f88f611dc6df81691f0101de16f858480c7052c2f685e700c610b42128f751ede041478c805f1d56018407188371a3620bc76981c9046e098202bc05700eb3aac02fce8700b300440bc8e5880af222401d805700b23dec291804b1c4d0166448883b00c221fc444803b0022396402380550bda17ac02f80bd01c2035406d80651e3237d46df8059040e08040448ef51e723b4c3ec83e701d2389a02fc05f1eea053c448883b00c2222444a803b0bd617a403a8f6f081612ac25994431be901d643f88910022396402380550bd2179c21e80ad03ee019406280d11bea3c647388e2f030a08547c48ef51e7207a4769405f829e224441d80611112225447380111cb217a42f380e3088e01342c28ddb03ee1d94297864118963e247b783f30426017a030c0111cb217a4217842d086210947bd8f751f123dbc0a780e305b20fcc02fcd1b1dea3ce44c48ed280af21fc40780111cb2015c07d8e2680af222401d804b8022396402385ed0bd6056c6df8e87011603c43ec402782be3e02008c05f004e3a1c07580111ed201542f494470a5e012c44b8c4b1ede15347bd8523295a04e2025c0271d0e03ac0088f69007617b42f5888b02723dec2a680571ede149c0258f810fb6011604581631b7d009e75580271ef618b4743817f1f09009e6178e2700223da4217852300c204b2008cc2f004e3dd40088f190bd2179c0228141288e4c0c07c8077116620c403a8f89041210d431f4075804a00ac0168e271b4e01d479c8351040e04cc0eb8ed280ef011498180f9004a00ac016944702823a1c6178e271b4e202c03b8f8900ea3ce41a881d729723b4a03ac50b075a15d403a82650ec2078203bc8d5008a511c2978c2f1c4e00dc0088f19004e3dd40688055041203cc7bd876d187d01160088f1900aa3aac0228823016101160138f750bd6))) (q (ReplayFast.packedGroup 6 0x99c03480610886578ca9e4043816e029c048809307c61c2c0254039807200140b84039876200c41348267005600a490d949302962be42498061015a1c2c5d58d3902ce567c2d192ff184e01541a18c5b058e010a018c00504d200ac3c686d50da200a405283b10aba02dc0dc824301dd00ae13480230cbe00e409e83b507760c9401c826900460bec17983b5077600a490d8005071e00ac024805128ca00c2028c65f027a02dc14d947100a21dec3c083771539014605288dd09320dd4163810124dd00ae011865f027a2eac17d82f3016e486c1c7811304a600b401580251482085c6d68051053602d40184051814a16e41fe804f089a1084269803080930eec002816e807309a401182fb05e60ed41dd80b704ce486c002838f09ea1b5c3698361055e0e6401887671fcd00a605b826704d200141fd875b075200a41dd802305f60e1c01c86d70da60d8421d83990f223adc0b740398eb609a413383a900520bec1c3870500460c3497f865f076a0eec70a83fb05f214bc90d8005071e04f41908765058e060c93691d924de481491292750276033c01c820500925a12018c2c70306425c8ec817b235100a6014826704d20ea43c686d50da202dc0028031037203ba018c005005209a41fd803104ce0ea42ad878d03e61b5436c82df0da203b43ad8e1505f202dc02882af0f1a0b7c094875b0a5e02dc3b2838f0c9e53544898363017e2a742ab82c70ff607d42b988d51a82226c41081a723c227e4276405183722a742e8811d06be12fa018c005282600a6134826707521e3416f81290ab607cc32f86d50db21b44076875b0f1238541fd82f90a5e02dc90d8765000a0ec40148dc903be0b6c7aa83751d6e0e340dc80310d32088426e96cf070a0d8c237805123da47bc29190e280a303045898cd11cca42d2018c3e3037a01441ec402984d2099c1d4878d05be15740148919071a248c36a80b70da206e41d886d901da1d6c19394c50d3208b425f803107be4b34489402984ce09a41d4878d0daa02dc36881b905be04a42ad81f30cbe1b643ad8e1507f60be42978765000a0e3c8c6855702a638ec02f841b07b200a401783e3045e177c0368169017e364c1728a8913d610b403281fd01a60bac57387b280cb38ec037806522822e9c895406fa3322e9c8c14065831a05e4831405fa31a133c231838d07c608ac116810d006100161e082670ab2021c1dc921b00ca00141df81a9062201a4030878d027a110c190829f004e3d1c6398b9106e63772013c02700bd01960d4800507820ee413380690ab2023c52e806101fa0c44385815b02be2eac3c682430b46110c0db867908fa316a013c7a3004e0cfc19a8b2c80c72cbc19f8be280bf2cc4626833317c9009e2a78bdc800b017c0138147077e0ee4002938b064603d4089400584fa0ee41e08027185e0efc002806311ba1daa031c005004e051c997802b02250016013814701c2099c026815b02be0f041dc82c7052601840318005036e0ea4385824303d5018e07083c107721e342ae93d50156090c24e81ea80bf0f0402f823100ea156202fc3b90782009c0af8c2f286a017c1df876b29ea2372030c10505ea1e3202fc3b9275e4bfa013c027077e0ee41c783c100ca01bc02f832500c61e84343868f24060f84275820d0ed61dbc04482c1012a45d202fc3c1010e0ee41df8323004f09f403783bf07820ee402f9255004e21ac38682ad11b9009e03783c10772017c1df925500e6018497f921f03ca009c04788dc80c301bc1e083b900be0384133806100fe511c8ad820d02320f746b7407f84ce038418681a9009901862ad8d39029e02b202fc07300de01941df83c107720e3c12b805f00fe026c13988c910f221dc99b808d016207740d9934900c21b0461940b181c21dac9128141288e4c0c16191a90a5e009407380b3212e02c49378549032a49ca058cf6500221dc40588525260102c66fe9483240a108c10a804c811b3d947b38011026a00dc9d792ff0ed648940a09447260612f402482c303c646a4ada9505004a039c38e8f5d0a92204448e909724de49ac28b808d079e056204dc0e117e6018410a81b30ed648940a0944703ca01341868cc280bf017c46e409583fa0a2409a800522de1dc4176886913ca25ec88f405f80de01941df83c107720e3c26f805f011e02544069175000a0e548b74095851204d407482c10112025491c820b05da21a44f29594812b00141ca923481131dbc3b89239000a48d2039c065013601cc044809505122e12044c06f077e0f041dc807f170a01840d9876b260600ac977407380de0efc1e083b925ea486c044807f1f160184039408980de022204dc06f077e0f041dc925501122e6c03783c107720efc92a8095170a0cd45e94095877e0f041dc82ad0e1a023c435894a811f0efc1e08b7b000a1e92044c065077e0f041dc92f524363e2c154828d00e7083404a8b8080df0ee41e083bf00e60224037810b06fa0de41a2943117122f6c19f8b1880eb1d5c03a8aa28113023c044876a811f4cbc97f827f275e2e8c162408981c24c0c8d280250166064c848407f877e0f041dc805f00fe1daa043c0ed0e0a1c3403ac0050f0d01ce15d82bd00ca0efc1e083b900e60a14144828b00ea388c0d9876a80eb0efc981802b265e4bbc8fa4073878201bc08583791709) (q (ReplayFast.packedGroup 6 0xc43ab8ec70baa2ecc62b803901123412016c02f0062006c9eb87571d8e175401680391a5a2ef469b808918c100e601887571d8e006c2ea8aab0016486c1958f79081e0cd41998b58805b2aac005921b071e00f401c802f0062006c9eb921b005a18d422b930d1ada31e45e980891b1d00b60168038805f006c9eb87571d8e175401486c70016192cb3c8dad0dc610ec20c84fd005e11a201cc1db16d200e4018879900364f5c52e835703b6089c3548c731ace2f3c7ce811900ae31946c240398062076c005921b06563de45b48337066630da018caab03b6330401c8aab2436002c1c78031007b0cac0c183ca80732aac0148c9880632aac90d8cc7005a18d49868456805b006c9eb87571d8e175401481db00161b8c92296a30a720494015c45707d627aa00dc01b00562aac65c402b80562aac90d801b198e1d5c76385bb00723354622802b1556486c00d8cc70eae3b1c2dd803919aa002c01683cb173600c4393848312764e8401e878d002a128a01ec6350c96331201cc00b005a0f2c555801b005200e41a68d5c807300a4555801b001600b41e58b372436331c0ed8c9b0e4e179c6208b9b0eae3b1c2dd803d17d600fc3c68569002a00e201fc6350c963b5c66188eb11d207b201ed3cb007615a401cc0551a1900b60158aab2436006c663802905aa0bcc65c8c990eae3b1c2dd85ad0062120c01689330df2236c7b640318eae3b1c2dd8cd503b632aa016c7571d8e16ec66a85ad17de187c59c401b803600ae195800b07962aac90d838f0305006e014921b184e486c00d8d7b00361d5c76385bb02aa00ac636887b0fce1382015c7571d8e16ec52e835724362e4c13983131785006e01487571d8e16ec52e83570036055401892f9062a4cec5c6401b88ae00a40ed848b0e521eb449992e1179200a40ed848b005629741ab800b0036232c5f08c6900763de2015c0290eae3b1c2dd8a5d06ae076c005921b005600b4352803108ae59cc5c7801b08f22f82018c6a508a60e02016c7571d8e16ec52e8357243600b4a308b51138e08a41398b92805b486c5e68c7102321d5c76385bb14ba0d5c90d82291196022402b887703ba1b9c6d681151b0100ae0158c5f17764cd468a402b80562e342618c58805700ac5dc8bb50e4e0452015c11904520224746805718ca344a014c00b0d8e1abc37084fb1cde197c01183cb0eae19841b086351bd6258476385bb14ba0d5c55581db069a00a42e98579008a1c74195921b005a00ac5c28bf317c630b40aa81c28057115c01685031c7200ac3798fa90b56098c63c402d96c632e46128b951ae900ae71c802b005a13046618cc704c612944c98c42805b38e46ac802d1986098c623402d8452205c6bf8b9516c900ae5cd84db06262f2c5ca8b148053002c3638e6f0d5e1b8427d865f00460f2c0ed8757016e3b1c04b896115563cf42ed81a30b661acc01f822f005e0144b19816710ea27ac6fb852708ad002e014800b14b900a60028269016e00a401c802b06ba0e3426380b901dd00ae0148039007a010c0028269005602dc90d835d098e02e40188049076201844a980650f1a195424994ab02a6049c016805d23ba42740bd91aa80bb115cb19805d182225cc69d4065a672003a030c269016e00e4014800506ba131c05c9493001d01260158041868601ba018c0b7007200a4133802b06ba131c01e80310db20d84246848709f20244385878d0102094420f8145045608b45568040807300c40028267005602dc90d806500721b641d580610f1a14e40a28edd04a201fc54e83b102dd00e60218031005209a4133802b2436012403484930e162eac3c6813d015a110c2dc8d39053e02042d285bb01360cac1a185a70126115c04a8039198e2f4c32e8d96813700ac0378327071902063828b66809301940188029000a099c90d80810b7201241d8838d298a05bc0e0933128ca586c2cc85e11b5a394446140498102099c021804903a63d1c01783f7053d0126015921b006201bc1a1832b0126010c2d3802900ce115c04a803916de34746b68c791b12331c3aa8501092900e601c8d1f1b16321c5b840399b4a00e463592ed189100e601c893325c2012429e87f7193102565f98c33183e2f8c4e58c3081270d5c0378343058d0196133802b00ca024636c896b00c101960218031000a099c015921b02d600a42dc806f071a07042f084ab298a074c033933102d2524c05b838f01221b5424994e5010e04a46c980bf1c760b9454489eb085a27240fe8064812325ac09e811301ea0c9a021c2670056010c1a6811100de0184249838d027a401a021c26700560d34021408f84620fe2046c799114502261bc84ee810f13541714083800a136203fc697093d01d60028fda80e700149d6406f878600141e2405f8186092a02ac797010501466448c9680971e5429b4049967e2dc44e58b6080734f247e88b528063001401580310072012c0ba817304d2052cae480490c45012e01580050072099c0188029016e08c4021814b15f201a42498049053e1c2c1cb94e1253e05d2021cced0caa2dea01cc031005600a413480390086051402486230245010e021800507620952021c269007200ac00283b1069a0d0c01880b72436010c024814500961b24671856b09e2144c48d87770efa2fa40dd818a809751c454e40498d5e) (ReplayFast.packedGroup 6 0xcac1c781db00ea004c400815f01a654fc42240138656004c069407587420e743d5838f011e045403a94dd0dc61e0c920411587420e8c3d5811306560e3c0098115239a01e4a6c8184811f044c07b832b07421eac06987a1046201540478013060603540398f0a822b1eac1d1839d23a9044e19e8331167d043e00292e68093002c2ac403d8602012401e410d821a465483a819523e104366488872821722c4135408d8bce0232082ce6f1461040e03a8a2c8203304405b8993184903fe0698f23018503ee5158565027903e61a3801281ef1d5c2ac40f5801657c2006c1e50d7a0032079ccf3180608945a540f199b2347c3e780a681d7316c2d780ba8103001418880810829010e021858281d30bcc037404d8896054402640e780860b7c801878c81cb0d1c0e0407b866201ea015c02b117d037e015894a81bb00ac20140d98056384a06bc02b1f51034e0159618819f00acae240cd8056309a065c02b1c0503260158d82818b00ac6c440c3805633e2060c02b1af502fe0158ada817b00ac56b40bb805631e205bc02b186102d60158d8e816300ac6cb40ab8056331a054c02b1ad9029e0158d1c814b00ac69d409f80562f4a04dc02b06a9026601585b8812f00ac5b7409580f2536427e40938f3e06ba03fc14700e501ee0158b6f065e33e2038c121013901ae1a0801280af0094812403582be168a019c02b11b900c635786c912c200cc081402b816a01ac01885590ce61ccc3af803504fa1e6c35686c710d614740ed8cbf04722da402b83d700562d4a018c031006a2d82035c03500622d842ac8035012a2d8c03580351056115c281875b0e661e545928731212a1474a86866b00f616dc59f80150f0a2dac5b48b5304e218d42f4874b2e1501ae01a8b7080bb07143978a7e806b115c75986b51d6600d404a851d0d5a5434b5a832b00e201746878cb9184a14c46ba405d812a09f403f8c00806b1564415803500ba01ec058405d80ba20ac01a806b0126025c6398497003d025e03d85588127156403d8c2a80d7156400c851d0bce024c281879700d60cac04c8bf318921d3c04b40998e5a179c298822713aa2f8a01ac82b0126156402e80310ce634cc01a8cb1183e0d2c97a80991acd00d60498d330ab219cc01a86a904fa3b6c04d809f0d625bdc97a8cbf0696409403c80a51929027e0498c2b198234d419c834b002220645e7409b8ab21d5c339803504fa2c042dd85c501ee30441a5809880bb01744158c0880bb017428e8eb280bb0a14759805d00f6345a02eca6d14e23acc01a8c99044e09c4398807f067200c468686a3038a0ad404f890d0c6a0b54054950c8063026c2978095006a156422b87651056029c05580b10a3a54347bf823d06560d9405b803116c635d42988cb8806314bc22b85590eca20ac05380ab0162026c28e823d006a3dfc1b280b70cd61e542df8db300ba237c66080311b0902de04a89db164a30946158cd703de2fca05ac0351efd02c604a8d7d0032362a055c559105601ea053c5590eae14bc04a96470a3a029613e83828137156404983532a19025e3978ff0812709f404940958b6a0322049c07f180502460ab811a811b1404396808c810b177cb67929080d301a4521407f8ab20a1413e845700fe01ec679407f84fa03242da8cf10ab21ccc7bf8cd9169619cc0e2809913020d2c0aa8c8a80f742542db807184fa543432a829f039e0054458844310a101a60e286a30e5e089c199827110f221dc383884310b64afc706873d158e0a54218820710c5017628187330f2e241458092b711be1d040e28d070b7a2cb202bc3ff249a00b2028cc3b195d00862fe81d90042417a024c191032a411a009c04f002628ac028401380d20174009805704f20124a1d804f0f420c9ca6286870d1e1a64116826b027a246c06e81b505560eb4038817480af09e41188056802750ec009820c805f09e49b782310f420c8c19394c503821a6401787bf031501c6017807080bb01a4088805d04f20aac118807b064d01a613c8231055a0ac4034840905e201ee1fa81b480d309e4158810f02dd01963d080d9004d018617882ef009901761da938a809f1564027805585ee04444ba404f809e151c13c823100aa015e3ad808480ab015400594f880ab015c02a946706c254340278279038201741588067073e34042dc80a5200e256c343868f184e2d6c5b483f306b6372a02ec0570546017416f8f4f200d0176071807a80af0154a3383612a1a013c02b80e3014a07042dc4057809e0b7c3c6405584f208c43d08055009a13d42ed80c703161d5c2f0405584f213dc07285db018e015415583270d1e08acaf881d480ab09e43d083ad0829013e13c804f055a0db402a87830829015613c804f055a0544ac8405184f20c9a027c447029616140cc857c8093086c575404581ca53ea021c2df0dc500fe0d8819d033e065c818403da0ba066c893403986e210fa018c2710ad900be2cb804e805b5394b5186e28053179c39582710f32140441480a0804f02e436481b88037006c18886c7001639bc00d8a5d076e002c371878d2bee574c76d8dda803700a40168bb7007200a4555801b27ae00b4686802f0062002c90d803d06563de4013839104e619b4690403d806200a400d93d7005a34340178c5b0112346201cc02900364f5c0168d0d005e)))) (q (q (ReplayFast.packedGroup 6 0x9bc9c8816d1a3101660118343005e029c0ba817309e6519461787ab01e5008e64c802300b2302462d8d0316a6029c19a9485274a25349e74059814e1f3410680231932029c36487b91812316c078833501ea345c5a99485038a4b8405084568047029c01187b900161652011c7b901e1002e024834d1ef2023c00583110046537a021c00918a101062738d7c807f30445928c33185a09dc5f1403180ee2d2c0618337191500be2ac8027804e0ecc1db8080804f0d0c192806f009202441e34005868600141ab812a800b0d5c0208357000a0ef42568324801b032c0584009817631dc0ed8c730012000405d80130d3e3184637823308ad002605d81db18e6519c2eb85bb071e001c00080130e4e316c63593b518dd001e0189466800315640048481005e01e400085d50ba6010c0ed878d0aba18d432592cd08ae03fc02c8103000e014c0068fd112764e8401f930d044a3022006c5af01d62edc681800d1a3100262448095090201e400080430f7e15640ed87890f1a08c433080dd001201fc013810b013603ca013c02708ad01fe24080950012115c00080430ab21e3403c87bf0f1208c40ed8c2f004e1b1c36a809b0f3a0f240b7402781363804081400988ae01e400084810f7e010c2ac87890462037448981db0ba6009c61780832a16026c0818009074e57b2013c0790902175426685d30ab2076c00080430f1a1efc22b864b2956244c045879d015e009a02cc0591a19009e2d1802709c601fc04e40af8086120403c80010f7e15643c482310baa13343c6863503b61e742d3841702ca02bc07080fb07c502be03c84810baa037400080af2886049c1d38f24800f02ec05a80070149022e0008043011502560008043259a022e2ae85588003000403cc01b0ab1000603c85630d5e12042e994ff0122022c92280008123079c25640798902174ca7f85d50086031c01782ff012a01e4073945b029202e404840c794de156204ec09d018e034c290917b236e063485740d3a2f242b40c691b4818f40a4865818d21b90276187809d0a4e147c8158aa522190276493852321a640b40c690de8123022c2408df70ab2076c52e84570baa1e74017809500f253641ff89eb0a4e21d42cb80ff2c2a03cc371831b0759022e2ac8a5d0ac629bc017831d01fe03ca021c6c72d6215ec45892e30036010c045826b1cdd022e02185630d8e5ac42bd875714ba519c3ce877d01160c7418f80c70315022e36396b10af6018600d8a6e80b3359c98680a880871b1cb5892e30af625a405c8a3103b65a6c00d969d0eae2974a33879d00b257dc02186e31ee205140a5806103e229bc18d8df705ca22ec4f580f3051226ec5fe40618b2e22ec6848cd880b31b1cb58857b0036034a01fcd851ace250c69a40278d0a0184098402184621842001c09d0006008200bcee509ae229cae8400381aa15fc00b94dd000605940af945b1f56221c02c80ed055a0372001c57f1f56005ca6e80d50afe009c590876506760ba40d68091028e45cc88492850942000a013d4dd28b63eac19d812e802f39fc2bf80910afe3eac00b857f01aa1d9419d81ad28b604a4076812f004e051c947928b22120594250815c804f221c02c80dd02220ab200bc57f01aa04cc01f816502c6221c25b8e6322da3fec045801722d6035401394430d0a1aac3578567116900fe2bf803f012245ca01fc57f01aa5a74a2d8fab1b92157401f41338afe024488f4131898a138a097c5bb0aba19e49a18952807f16ec33c82b712a5008601f8020825b02640668efa825701241e34047808e39a2093d159234a06348484125837e019c6c540fd816230cc5b884b11b15002e07e800b27a901b63cf85b309a201b414d41238f9e2f5202dc0c1017602a405b805b0189047e92791531d76066c0d680d52115024e0a48092823b1b2426540df8226544201dc03b01bd046e0288554822b00bc9fb4055868e0152089c0491bd5042e02489ee820b0dfc2af4103853a030a000c79d000103a602483ca81bf01247bc40b38a02541a056c0131009023e1a680e8810f0714014407b829602b2031c08f014901860438ef880af0d0c6644051829e15f40a780050356111c021402380460e32026c0630175008e01183b30102040a00ec023029e0ecc00e8b7a80470134071814f088e27641b6807b29b60ef40118061294a3a4425680df020a014492280b300ae0162082c32500650136026814f00e61b8a026c21f009a1e0c468807b1d2206ac7d5407b829e01ec0829639076e57843714105876e01ec7d586c70216038c1f9836d020901ee03d83b72d3901ee3c1807a82173b6c98d407b81c60384371407780260e3c03d80aa80d7013c03580051456401a005c34d0462002cafb8f79029e01dc20840f785ba4d7a079cb0913e633da069d2e3021502be07980c2811f02ac06081a1013d01d638185a480a701d40298013071e03dc22b85591d8e076c2dd84a519aa264c5a98b5700631abc2eb95110061014e5b180d301ee2c5c047802f164a014c0368b2f0d8e0ae45a980af24b22d82057c4510d8602bc2e59429001a1f4c4328b6b041a22a49e98d3880a700bc59280130b662d4c2ac8457059e24e46b28283165e50a45b0402f80a60d1c01740d3871e0e0c3e98a5d0419023e77e8b56802731dc009833d00eb1f3c5b840138226) (q (ReplayFast.packedGroup 6 0xb32006c001001a05543db40118d56000c05d855901ea044c364800f816a029404b809f000209dc0584007a5c20282001c0011f56001c628800717520044000838b000e2ea467d800319de04144a38d6506fe4e3c450826f19164fd460140038002001c5d48cfb0006003c08a8c8b18a208a4009896d258e3382009c0010006003c08a800708ea08346288ba9002307740f28dad19e9003e000800701862ea467d8c03001e322c69f887904e20374395837f00062d2c04d86a703a2004441685a7089e4b242b8400f8002001c601800319f62ea436080c300da2d2c00482230f9a11c41068cf30eb6154a003c001001e001c00987cf1b21004e001800700361f3c00b802500260084011402580021d64200820c8027000400987591f55004e0008003000e006c3e780171992014c6c58713186608c41c483670026156469c8dad0c961e148c68ea91bba005422480f7007a01ec13d401780021f3c009806d002e014c0048c330446096c01280231b16293c22b40258eb21562011c5410e6a156200dc0010246001a00bc00127ed003e00080070246005c35e85e9000e000c1b392c729aa014c004822304b6003c9b38451090a2122007c001001d005e00080070026000c00b806d00a600242ac8457059e4fdc49d87cf0e0e210c6198833024a009200bc001000e004c3e78d6f1992022463d400f8f9e34f2003c0011f5602c404f83690d82025c12d8007015600c405d88cb0c4a21e405a93370dfe36b2003c001013e025c12d82231f5602c400180bb0e9e001c05a81e5186a24c405b85bb01c9001e3ac8dad01be077405186851262401c2dd80750055000e0008fab0eca000410680070cf2177400d8017001e000c57180b11afa2b7c67d8d6f00a6004c0118c330e564ed40048457000202c416880591a79008e009820d068e015402784a724f245a493d8073023e0344219811704be272416893d08007001c106802313ae08340038023000603fc0be845680070004011801b001e005c2ee834700aa013c0d684ff00e6035420e87cf0006169c06c86af29521b82011c0010036003c2ee8679018202a4061874d0a0a0dac011834700aa013c0d684ff00e601f406a841d014a1e3c2d3806a804702dc06180a9100202ec0a6944702320b5c8b0401b88ae000400d80b11afa008c67d401b8036275c3e78cef19160c64628401b818202a405583190175001e1068457000e006c06080c30086011405a8df300c5011605586b90e9600c443e40438002006c00680c10332025c061875b016e011405a86c51be60d3c05280c50bce010a022c09701860dac317894910864cdc04f93332a4e029402280c48037006c07f817d13ad006e0cc89d70a0616ac3e78c8b14ca3142003c00108ae02c46be8cfb015a33240298199000202c422b80130b563f4449d88430d4e00646c58067037e08fc5ea4001800e00042ac80c103b6006c062805b0186179c052809700871a8c40c809e800f15640ed84a50036001c02d94670b76115c000804300be066407f810104de01841198d7519e22d8c1ed8bc880c309bc5ab8ce11a6a0f6c5de405f80c2156202dd4670bae001a023c08d10ed00f6468815115621b8c02492e32c29001e0038a5c806f0014163402b8c9636b463f82110f0d001e003838304620004007801704f20d1c0878aa3095a0c9a003d4670002176c0038009008616ec0ed802b0f2e00dc0618cef19e6300c08387550a0a3dcc2f395f2806f519c00085db000e00242dd81db00b6004c66a84568057010c0008d6319e230946ba942910ca2f245708b62800720042ed94670cf2000c015803728b6036c06a9447007a0594a6293f700dd000e0718002806f176ca338047035a035401b949302be00f201bc679100211ac03892a7222a499c92992a5217600dc09b82070866017c03b40478bb6519c33c88010eca04a402a8141028e01c49539181222a499c92992a5006e081c0688433008e01de1c5808480e305940b194c500df074c5ad8b4a80d70334357845d0caa2592015c10f001d000e0079467035a05041c58002801f01ac038800f28ce01bc02c838b005501c6035946700de01641c5807080df033404c812d021a524cb24406b88ae3f342dd85db0bba076c003804301f2002408180ff00b60b3c66a8793127235d46b186ef184901663d08a21052e562432c402b824203ba012c6a9047d005e02c811b002e13d42788025201e4ce4015402580b2005c27884f5023600942be80cd028a3bea012c059002e13c404c401780b21b243d0891b004a519c263811d001219e400b806b013211f2035c6c928ca119c30340178d92159c69c8016804b046c02c85dd000e009404c86c912365194288800926723422012c0590bba001c0049339023603e404c817115f2572468480251ea5016699c85db02364b8c05c800e808b195403386ab0d9238dc022891a804702b46644009814e008c1c780f10002008c0098457019a02643948d0f0ab2519c0ed8a5d0b76143c68b89930f5a179c681893912663b6c6b280091a1a50a402c811902c2302202cc35708ae1ca400080cd0046004c3c99673016632641a38c08804701640118d1e80b301e466c40238f72008c078402f868601aa011c023068601ac0538023005e01642d38343298a16545208bb718b62d4c6048dad0446) (ReplayFast.packedGroup 5 0x5c00e801b14122f8c59780692df1006e000800f08ae0c241638013002e007401980110006006c024845f09522cf4004401d800200446198b71038a001ca71401b8002003c1398309002e00cc00982c70022115c39685e70036089c9b98a6b13aa4e942d3851b0a322534964805d279e304200dc00f04e60c2401980110d3e115c3968507164a006c2d382750dd6251433a96fb2751006e28385a2802f156400b80028027156400180bb0026005e283875b0532023c01d93b3035600d400e40138002025c05880bd017e0b4c22b800f0612004401980b7290a07145698879279e1c1c0528f51250e0022007c559000200442fb8003002e00141a1818104da070422b85a7298a00241f58049001600b401380e9148203f416a8dad001e178401e94ff06f627ac37195890efe1de4049816e801f16ec00885d12d9a003c00d8c87165e2c5c5b592f104de004a00dc001007e2e12007c00f0175005e00080171892332400180490d5e25840898ca3167e330c13b8b9a802f002400b80ab0022115c6438b3e802f0004001800b17e500560008041197100462ac80110036005c00087930006012435580f500ce195414f8deb0d1a1adc36481b3037e1b8c1598037002a008c2d3802b004230cc5b88bd51b2234f46b7833f0d4e088c0f28753080e12e4914940f00ad008600180491bd6008401286a70e9e000c0248deb0f261cac19f80311ad22f14696822303ca12e43f2940f08aa32c40c08d628063000c0248deb00622ef469b804b0a02115a018c26f0cee13944a3885b05220b543c6805101d20d0c3d38b9a8057000400180370d9201245c88c7b165e01346308c6b17c619dc2e48c490686060403285611621008e0008003006e008c63d8b2f18c231ac0848be2804700040118c33004b25e45c240238002000c395826f004635bc5b88bd51b2234f4203833f03a2079402b922880470004137872b00420cfc9c889391266216c959829127520b542dd8d010e161692010cb6b16ae2c5c1478b60802b0a7c07a86c9009219543718de70d161cd43ad8e150f0e07e41ac8015076e05ba00bc01b00221ea46158c73002e2da400080211aea362c008939112664acc5e785c726e100860008d8b0022000c5b4895727223304499834303824acc5e785bb26e1005e5b4801b185631cc00880170b22002200bc001002e00840088d8b1982008c19a85a70006012435789611bd634d46c2867700720ca46b34023802235d42d58456804300042d380030092362c0c08bcf019e1abc4b08deb16d234d413b8d84803700040058002802f00046c58003000a0dc4660401180220312009c94703ca))) (q (ReplayFast.packedGroup 4 0x3c2d58011000615640058019001a179c5f98c491b4a1d3c3da893927222cfa007c001001e001c6be8003179231bc06080490d5e2d8c3e6820d022625846bb82771a61003e0008009000e35f40068cb917921b0400880c116c6088c2388c25005e000a006c001000e0044007800d1afa0304393801316c603344ab4013800e00345b18001000e003c184800d002a083400880c10d3e1c9c6be80c90006089c19b89570a7a169c43c80490d5e002c08989610e0e210c6128d771a624afc61c96632ca9003622b80011d66003c18480070022000c1c6800d011e0062006c50304e61d3c532898f001a035a007c0010006115c759800b0002004405d869f08ae001c63785ab18f617dc5f18335048224cc9708016800f0004008800f0026006c00e8007017631ec635874d010e115a003c0010022006c00e81c50026003c22b80211ade02a4003853c8043000422b8011003600740e2800f044e0c2414280330e5e179c3aa850100522754058401d8002003c184801b050a00cc0098003012e2dc459785b116c2012400e84e516ae25840048e0908ad00760098b61001e2cbc0088947011a115a00dc0010ab2000c005800108ae004c007801117c630cc60f80b7164a011c29e40179a7e2e42009c001001e0c2416382d308ae0044001838f0026) (q (ReplayFast.packedGroup 2 0x25149b840058002004400780030ab2002c00c845700921a7c2e3800d046633540048961000a3182006c001000615640058013009a00160008003001a15640028457001e16ac008800b00321d3c00f8c811821004e00080030ab2115c00785ab0022002c00c804912c20134004874f003e1c62006c00108ae) (ReplayFast.packedGroup 1 0x1001e001c06480110006156422b800b0a06006400280bb016e1d3c4d8809f0b8e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41600 : (runProg 6 (evenMask 217) (s41600,get4 s41600 0) p41600).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3927 := (m.poolC true [37] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6535 := (m.poolC false [29, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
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
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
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
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h48 h64 h77 h78 h86 h87 h91 h106 h112 h120
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s41600 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3380,Z6787,(R u1 Z8 1)⟩,⟨(R u4 Z982 4),(R Z4336 u91 91),Z7513,(R u4 Z982 4)⟩,⟨Z1765,Z5344,Z1765,Z1765⟩,⟨Z2598,Z6074,Z2598,Z2598⟩⟩,⟨⟨(R u68 Z172 68),Z3615,Z6952,(R u68 Z172 68)⟩,⟨(R u121 Z1280 121),Z4511,Z7772,(R u121 Z1280 121)⟩,⟨Z1945,(R Z5500 u91 91),Z1945,Z1945⟩,⟨(R u117 Z2738 117),(R Z6242 u77 77),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z450,Z3793,Z7128,Z450⟩,⟨(R Z1443 u91 91),Z4722,(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨(R u57 Z2086 57),Z5652,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2932 121),Z6422,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4166 u86 86),Z7287,(R u15 Z710 15)⟩,⟨Z1583,(R (R Z5198 u87 87) u106 106),Z1583,Z1583⟩,⟨(R Z2292 u106 106),Z5830,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3094,Z6553,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3471,(R Z6885 u77 77),(R u65 Z26 65)⟩,⟨Z1023,Z4370,Z7582,Z1023⟩,⟨Z1817,Z5384,Z1817,Z1817⟩,⟨Z2645,Z6118,Z2645,Z2645⟩⟩,⟨⟨(R Z250 u14 14),Z3671,Z7002,(R Z250 u14 14)⟩,⟨Z1326,(R (R (R Z4564 u48 48) u106 106) u112 112),Z7827,Z1326⟩,⟨Z1972,Z5531,Z1972,Z1972⟩,⟨(R u53 Z2759 53),Z6298,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z541 u79 79),Z3840,(R Z7180 u77 77),(R Z541 u79 79)⟩,⟨Z1495,(R Z5076 u86 86),Z1495,Z1495⟩,⟨Z2149,Z5700,Z2149,Z2149⟩,⟨(R u57 Z2948 57),Z6460,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z729 15),(R Z4206 u87 87),(R Z7334 u77 77),(R u15 Z729 15)⟩,⟨(R u64 Z1621 64),(R Z5233 u87 87),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R Z2345 u77 77),Z5867,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6592,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3530,Z6909,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1100,Z4418,Z7639,Z1100⟩,⟨(R u68 Z1857 68),(R Z5419 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2690,Z6162,Z2690,Z2690⟩⟩,⟨⟨(R u4 Z339 4),Z3713,Z7039,(R u4 Z339 4)⟩,⟨Z1349,Z4632,Z1349,Z1349⟩,⟨Z2003,(R (R Z5566 u48 48) u112 112),Z2003,Z2003⟩,⟨(R u53 Z2821 53),Z6330,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3880,Z7202,(R u68 Z577 68)⟩,⟨Z1527,(R Z5109 u86 86),Z1527,Z1527⟩,⟨Z2217,Z5752,Z2217,Z2217⟩,⟨Z2999,Z6498,Z2999,Z2999⟩⟩,⟨⟨Z877,(R Z4252 u87 87),Z7398,Z877⟩,⟨Z1649,(R (R (R (R Z5270 u48 48) u87 87) u106 106) u112 112),Z1649,Z1649⟩,⟨(R u15 Z2414 15),Z5990,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3257,Z6638,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3574,Z6932,(R u4 Z156 4)⟩,⟨Z1196,Z4462,Z7700,Z1196⟩,⟨(R u117 Z1907 117),(R (R (R Z5457 u48 48) u91 91) u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 Z2710 120),Z6198,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u68 Z377 68),Z3738,Z7078,(R u68 Z377 68)⟩,⟨Z1406,(R (R Z4670 u48 48) u112 112),Z1406,Z1406⟩,⟨Z2029,(R (R Z5601 u48 48) u112 112),Z2029,Z2029⟩,⟨(R (R u120 Z2909 120) u128 128),Z6374,(R (R u120 Z2909 120) u128 128),(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4126 u86 86),Z7245,(R u78 Z692 78)⟩,⟨Z1558,(R (R (R Z5158 u48 48) u86 86) u112 112),Z1558,Z1558⟩,⟨Z2238,(R Z5788 u106 106),Z2238,Z2238⟩,⟨(R u121 Z3039 121),Z6533,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z926,Z4292,Z7455,Z926⟩,⟨Z1712,(R Z5319 u91 91),Z1712,Z1712⟩,⟨(R (R Z2452 u79 79) u112 112),(R Z6040 u77 77),(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,⟨Z3327,Z6682,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3415,Z6798,(R u1 Z13 1)⟩,⟨(R u4 Z989 4),(R (R (R Z4343 u48 48) u91 91) u112 112),Z7527,(R u4 Z989 4)⟩,⟨Z1787,(R (R Z5356 u48 48) u112 112),Z1787,Z1787⟩,⟨Z2606,Z6081,Z2606,Z2606⟩⟩,⟨⟨(R u1 Z176 1),Z3632,Z6962,(R u1 Z176 1)⟩,⟨Z1300,Z4524,Z7783,Z1300⟩,⟨Z1954,(R Z5511 u106 106),Z1954,Z1954⟩,⟨(R u117 Z2742 117),(R Z6254 u77 77),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z464,Z3800,Z7142,Z464⟩,⟨Z1447,Z4730,Z1447,Z1447⟩,⟨(R u121 Z2123 121),(R Z5664 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2936 121),Z6430,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u15 Z714 15),(R Z4178 u86 86),(R Z7297 u77 77),(R u15 Z714 15)⟩,⟨(R (R Z1603 u79 79) u87 87),(R Z5207 u87 87),(R (R Z1603 u79 79) u87 87),(R (R Z1603 u79 79) u87 87)⟩,⟨Z2296,(R (R Z5841 u48 48) u112 112),Z2296,Z2296⟩,⟨(R Z3101 u128 128),Z6561,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3477,Z6893,(R u65 Z30 65)⟩,⟨(R u53 Z1038 53),(R Z4382 u106 106),Z7590,(R u53 Z1038 53)⟩,⟨(R u4 Z1827 4),Z5396,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2659,Z6130,Z2659,Z2659⟩⟩,⟨⟨Z281,Z3684,Z7009,Z281⟩,⟨Z1335,(R Z4578 u106 106),Z7849,Z1335⟩,⟨Z1976,(R (R (R Z5544 u48 48) u106 106) u112 112),Z1976,Z1976⟩,⟨(R u53 Z2763 53),Z6308,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z546,Z3859,(R Z7185 u77 77),Z546⟩,⟨(R Z1499 u77 77),(R Z5083 u86 86),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2157,(R (R (R Z5710 u48 48) u106 106) u112 112),Z2157,Z2157⟩,⟨(R u57 Z2952 57),Z6470,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z796 78),(R (R Z4216 u87 87) u106 106),(R Z7353 u77 77),(R u78 Z796 78)⟩,⟨(R u64 Z1625 64),(R (R (R Z5240 u48 48) u87 87) u112 112),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2353,Z5939,Z2353,Z2353⟩,⟨(R u64 Z3173 64),Z6606,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3538,Z6914,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1135,Z4428,Z7646,Z1135⟩,⟨(R u68 Z1863 68),(R (R (R Z5424 u48 48) u91 91) u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2694,Z6176,Z2694,Z2694⟩⟩,⟨⟨(R u4 Z346 4),Z3721,Z7044,(R u4 Z346 4)⟩,⟨Z1358,(R (R Z4652 u48 48) u112 112),Z1358,Z1358⟩,⟨Z2009,(R (R Z5571 u48 48) u112 112),Z2009,Z2009⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6338,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u68 Z586 68),Z3884,Z7218,(R u68 Z586 68)⟩,⟨Z1533,(R Z5115 u86 86),Z1533,Z1533⟩,⟨Z2222,(R Z5762 u106 106),Z2222,Z2222⟩,⟨(R u57 Z3003 57),Z6506,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z887,Z4260,Z7423,Z887⟩,⟨(R Z1657 u128 128),(R (R (R Z5285 u48 48) u87 87) u112 112),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2418,Z6000,Z2418,Z2418⟩,⟨(R Z3261 u128 128),Z6646,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3582,Z6936,(R u68 Z160 68)⟩,⟨(R u120 Z1228 120),(R Z4474 u106 106),Z7733,(R u120 Z1228 120)⟩,⟨(R u117 Z1914 117),(R Z5473 u91 91),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2723 53),Z6208,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3763,Z7086,(R u1 Z389 1)⟩,⟨Z1418,Z4676,Z1418,Z1418⟩,⟨(R Z2053 u56 56),(R Z5612 u106 106),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2917 57),Z6386,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4136 u86 86),Z7254,(R u78 Z696 78)⟩,⟨Z1562,(R (R (R Z5172 u48 48) u86 86) u112 112),Z1562,Z1562⟩,⟨Z2242,(R (R Z5797 u48 48) u112 112),Z2242,Z2242⟩,⟨Z3061,Z6537,Z3061,Z3061⟩⟩,⟨⟨Z941,Z4308,Z7461,Z941⟩,⟨Z1726,Z5327,Z1726,Z1726⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6050,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3339,Z6694,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3422,Z6819,(R u1 Z17 1)⟩,⟨(R u68 Z1004 68),(R Z4350 u91 91),Z7543,(R u68 Z1004 68)⟩,⟨Z1799,(R (R Z5366 u48 48) u112 112),Z1799,Z1799⟩,⟨Z2610,Z6088,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z207 65),Z3639,Z6982,(R u65 Z207 65)⟩,⟨Z1310,Z4548,Z7791,Z1310⟩,⟨Z1963,Z5520,Z1963,Z1963⟩,⟨(R u117 Z2747 117),(R Z6272 u77 77),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z478 78),Z3806,Z7158,(R u78 Z478 78)⟩,⟨Z1469,(R (R Z5061 u86 86) u87 87),Z1469,Z1469⟩,⟨(R Z2131 u106 106),Z5681,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2940 121),Z6442,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z718 15),(R Z4188 u86 86),(R Z7301 u77 77),(R u15 Z718 15)⟩,⟨(R u64 Z1610 64),(R (R (R (R Z5215 u48 48) u87 87) u91 91) u112 112),(R u64 Z1610 64),(R u64 Z1610 64)⟩,⟨Z2319,(R (R Z5846 u48 48) u112 112),Z2319,Z2319⟩,⟨Z3105,Z6572,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3493,(R Z6901 u77 77),(R u65 Z34 65)⟩,⟨Z1081,(R (R Z4395 u48 48) u112 112),Z7598,Z1081⟩,⟨(R u4 Z1834 4),(R (R Z5401 u48 48) u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2663,Z6138,Z2663,Z2663⟩⟩,⟨⟨Z304,Z3691,Z7013,Z304⟩,⟨Z1339,Z4592,Z1339,Z1339⟩,⟨Z1983,(R (R Z5552 u48 48) u112 112),Z1983,Z1983⟩,⟨(R u117 Z2784 117),Z6314,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3868,Z7192,(R u4 Z555 4)⟩,⟨Z1504,(R (R Z5100 u86 86) u91 91),Z1504,Z1504⟩,⟨Z2194,(R (R Z5725 u48 48) u112 112),Z2194,Z2194⟩,⟨(R u57 Z2956 57),Z6480,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z833,(R Z4230 u87 87),(R Z7366 u77 77),Z833⟩,⟨Z1634,(R Z5246 u87 87),Z1634,Z1634⟩,⟨Z2382,Z5962,Z2382,Z2382⟩,⟨(R Z3206 u128 128),Z6616,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3543,(R Z6922 u77 77),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1153,Z4440,Z7650,Z1153⟩,⟨(R u53 Z1874 53),(R (R (R Z5436 u48 48) u91 91) u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2700,Z6184,Z2700,Z2700⟩⟩,⟨⟨(R u4 Z353 4),Z3726,Z7048,(R u4 Z353 4)⟩,⟨Z1366,(R (R Z4662 u48 48) u112 112),Z1366,Z1366⟩,⟨Z2018,Z5579,Z2018,Z2018⟩,⟨(R u120 Z2892 120),Z6358,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u68 Z592 68),Z3890,Z7225,(R u68 Z592 68)⟩,⟨(R u78 Z1542 78),(R (R Z5128 u86 86) u106 106),(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2226,(R (R (R Z5771 u48 48) u106 106) u112 112),Z2226,Z2226⟩,⟨(R u57 Z3013 57),Z6513,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z905,(R Z4275 u106 106),Z7434,Z905⟩,⟨Z1680,(R (R (R Z5295 u48 48) u87 87) u112 112),Z1680,Z1680⟩,⟨Z2438,Z6014,Z2438,Z2438⟩,⟨(R u64 Z3271 64),Z6664,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3587,Z6940,(R u68 Z164 68)⟩,⟨(R u57 Z1242 57),(R (R Z4487 u48 48) u112 112),Z7737,(R u57 Z1242 57)⟩,⟨Z1929,(R Z5486 u91 91),Z1929,Z1929⟩,⟨(R u53 Z2727 53),Z6214,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3780,Z7098,(R u1 Z398 1)⟩,⟨Z1432,Z4690,Z1432,Z1432⟩,⟨(R u120 Z2059 120),(R (R Z5625 u48 48) u112 112),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2922 57),Z6402,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 (R Z700 u77 77) 78),(R Z4144 u86 86),Z7261,(R u78 (R Z700 u77 77) 78)⟩,⟨Z1566,(R (R (R Z5177 u48 48) u86 86) u112 112),Z1566,Z1566⟩,⟨Z2266,Z5802,Z2266,Z2266⟩,⟨(R u64 Z3071 64),Z6542,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R Z967 u91 91),(R Z4316 u91 91),Z7483,(R Z967 u91 91)⟩,⟨Z1736,Z5332,Z1736,Z1736⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6058,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3353,Z6718,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3462,Z6860,(R u65 Z22 65)⟩,⟨(R u68 Z1012 68),(R Z4362 u91 91),Z7568,(R u68 Z1012 68)⟩,⟨Z1813,(R (R (R Z5375 u48 48) u106 106) u112 112),Z1813,Z1813⟩,⟨Z2623,Z6102,Z2623,Z2623⟩⟩,⟨⟨(R Z225 u77 77),Z3645,Z6993,(R Z225 u77 77)⟩,⟨Z1316,(R Z4560 u106 106),Z7804,Z1316⟩,⟨Z1968,(R (R Z5525 u48 48) u112 112),Z1968,Z1968⟩,⟨(R u117 Z2751 117),(R Z6284 u77 77),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u15 Z512 15),Z3833,(R Z7176 u77 77),(R u15 Z512 15)⟩,⟨Z1473,(R (R Z5072 u86 86) u87 87),Z1473,Z1473⟩,⟨Z2141,(R (R Z5688 u48 48) u112 112),Z2141,Z2141⟩,⟨(R u121 Z2944 121),Z6453,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4198 u87 87),(R Z7307 u77 77),(R u15 Z722 15)⟩,⟨Z1617,(R Z5227 u87 87),Z1617,Z1617⟩,⟨Z2323,Z5854,Z2323,Z2323⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6582,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3501,Z6905,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1090,Z4404,Z7603,Z1090⟩,⟨(R u68 Z1848 68),Z5407,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2669,Z6148,Z2669,Z2669⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),Z3707,Z7028,(R (R Z332 u79 79) u87 87)⟩,⟨Z1344,Z4620,Z1344,Z1344⟩,⟨Z1990,(R (R Z5559 u48 48) u112 112),Z1990,Z1990⟩,⟨(R u53 Z2817 53),Z6322,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3876,Z7196,(R u4 Z563 4)⟩,⟨Z1511,(R (R Z5105 u86 86) u106 106),Z1511,Z1511⟩,⟨Z2210,(R (R Z5735 u48 48) u112 112),Z2210,Z2210⟩,⟨(R u121 Z2977 121),Z6493,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4244 u87 87),(R Z7385 u77 77),(R u65 Z849 65)⟩,⟨Z1640,(R Z5252 u87 87),Z1640,Z1640⟩,⟨(R (R Z2395 u106 106) u112 112),Z5978,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3211,Z6630,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3563,(R Z6926 u77 77),(R u4 Z152 4)⟩,⟨Z1183,Z4448,Z7692,Z1183⟩,⟨(R u53 Z1891 53),(R Z5446 u91 91),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u120 Z2705 120),Z6193,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u68 Z367 68),Z3732,(R Z7055 u77 77),(R u68 Z367 68)⟩,⟨Z1396,(R (R Z4666 u48 48) u112 112),Z1396,Z1396⟩,⟨Z2025,(R (R Z5591 u48 48) u112 112),Z2025,Z2025⟩,⟨(R u120 Z2904 120),Z6366,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z619,Z3927,Z7238,Z619⟩,⟨Z1554,(R Z5146 u86 86),Z1554,Z1554⟩,⟨Z2234,(R Z5778 u106 106),Z2234,Z2234⟩,⟨(R u121 Z3027 121),Z6518,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z915 u86 86),(R (R Z4286 u48 48) u112 112),Z7444,(R Z915 u86 86)⟩,⟨(R u65 Z1698 65),(R Z5311 u87 87),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2448 u112 112),Z6030,(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3317,Z6676,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3594,Z6946,(R u68 Z168 68)⟩,⟨(R u121 Z1268 121),Z4506,Z7756,(R u121 Z1268 121)⟩,⟨Z1936,(R (R (R Z5492 u48 48) u91 91) u112 112),Z1936,Z1936⟩,⟨(R u53 Z2732 53),Z6224,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3786,Z7122,(R u65 Z427 65)⟩,⟨Z1438,Z4702,Z1438,Z1438⟩,⟨(R u120 Z2068 120),(R (R Z5636 u48 48) u112 112),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z2928 57),Z6412,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z706 15),(R (R (R Z4161 u48 48) u86 86) u112 112),Z7267,(R u15 Z706 15)⟩,⟨(R u15 Z1570 15),(R Z5191 u86 86),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2278,(R (R Z5820 u48 48) u112 112),Z2278,Z2278⟩,⟨Z3087,Z6548,Z3087,Z3087⟩⟩,⟨⟨(R u4 Z973 4),(R Z4326 u91 91),Z7493,(R u4 Z973 4)⟩,⟨Z1761,Z5338,Z1761,Z1761⟩,⟨Z2576,Z6064,Z2576,Z2576⟩,⟨Z3372,Z6751,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3384,Z6793,(R u1 Z9 1)⟩,⟨(R u4 Z984 4),(R Z4338 u91 91),Z7515,(R u4 Z984 4)⟩,⟨Z1770,(R (R Z5345 u48 48) u112 112),Z1770,Z1770⟩,⟨Z2600,Z6076,Z2600,Z2600⟩⟩,⟨⟨(R u68 Z173 68),Z3617,Z6956,(R u68 Z173 68)⟩,⟨(R Z1282 u91 91),Z4512,Z7777,(R Z1282 u91 91)⟩,⟨Z1949,(R Z5501 u91 91),Z1949,Z1949⟩,⟨(R u117 Z2739 117),(R Z6246 u77 77),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z456,Z3794,Z7137,Z456⟩,⟨(R Z1444 u91 91),Z4724,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u57 Z2089 57),(R (R Z5656 u48 48) u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2933 121),Z6424,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4168 u86 86),(R Z7294 u77 77),(R u15 Z711 15)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u91 91),(R Z5199 u87 87),(R (R (R Z1600 u79 79) u87 87) u91 91),(R (R (R Z1600 u79 79) u87 87) u91 91)⟩,⟨(R Z2293 u112 112),Z5837,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3098,Z6554,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3472,Z6886,(R u65 Z27 65)⟩,⟨(R u53 Z1027 53),Z4372,Z7584,(R u53 Z1027 53)⟩,⟨Z1818,Z5388,Z1818,Z1818⟩,⟨Z2647,Z6122,Z2647,Z2647⟩⟩,⟨⟨(R u78 Z263 78),Z3675,Z7003,(R u78 Z263 78)⟩,⟨Z1328,(R Z4566 u106 106),Z7834,Z1328⟩,⟨Z1973,(R (R Z5535 u48 48) u112 112),Z1973,Z1973⟩,⟨(R u53 Z2760 53),Z6302,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z543 u91 91),Z3841,(R Z7181 u77 77),(R Z543 u91 91)⟩,⟨(R Z1496 u77 77),(R Z5077 u86 86),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2151,Z5701,Z2151,Z2151⟩,⟨(R u57 Z2949 57),Z6462,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4208 u87 87),(R Z7339 u77 77),(R u15 Z731 15)⟩,⟨(R u64 Z1622 64),(R Z5234 u87 87),(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R Z2346 u77 77),Z5868,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3158,Z6594,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3531,Z6910,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1101,Z4420,Z7643,Z1101⟩,⟨(R u68 Z1859 68),(R Z5420 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2691 u56 56),(R Z6170 u77 77),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u4 Z340 4),Z3716,Z7040,(R u4 Z340 4)⟩,⟨Z1350,Z4644,Z1350,Z1350⟩,⟨Z2005,(R (R Z5567 u48 48) u112 112),Z2005,Z2005⟩,⟨(R u53 Z2822 53),Z6332,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3881,Z7205,(R u68 Z580 68)⟩,⟨(R u78 Z1529 78),(R Z5112 u86 86),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2219,(R (R (R Z5754 u48 48) u106 106) u112 112),Z2219,Z2219⟩,⟨(R u57 Z3000 57),Z6500,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z879,(R Z4254 u91 91),Z7401,Z879⟩,⟨(R Z1654 u128 128),(R (R Z5275 u87 87) u106 106),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2415,Z5994,Z2415,Z2415⟩,⟨(R Z3258 u128 128),Z6640,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3575,Z6933,(R u4 Z157 4)⟩,⟨(R Z1207 u56 56),Z4464,Z7701,(R Z1207 u56 56)⟩,⟨(R u117 Z1909 117),(R (R (R (R Z5466 u48 48) u91 91) u106 106) u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2716,Z6200,Z2716,Z2716⟩⟩,⟨⟨(R u68 Z378 68),Z3739,Z7079,(R u68 Z378 68)⟩,⟨Z1407,(R (R Z4671 u48 48) u112 112),Z1407,Z1407⟩,⟨Z2030,Z5603,Z2030,Z2030⟩,⟨(R (R u120 Z2910 120) u128 128),Z6378,(R (R u120 Z2910 120) u128 128),(R (R u120 Z2910 120) u128 128)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4128 u86 86),Z7248,(R u78 Z693 78)⟩,⟨(R u15 Z1559 15),(R (R (R Z5165 u48 48) u86 86) u112 112),(R u15 Z1559 15),(R u15 Z1559 15)⟩,⟨Z2239,(R (R Z5789 u48 48) u112 112),Z2239,Z2239⟩,⟨(R Z3050 u91 91),Z6534,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z928,Z4294,Z7456,Z928⟩,⟨Z1718,(R (R (R Z5320 u48 48) u91 91) u112 112),Z1718,Z1718⟩,⟨(R Z2453 u79 79),Z6042,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3331,Z6689,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3417,Z6803,(R u1 Z14 1)⟩,⟨(R u4 Z990 4),(R (R (R Z4344 u48 48) u91 91) u112 112),Z7528,(R u4 Z990 4)⟩,⟨Z1788,Z5361,Z1788,Z1788⟩,⟨Z2607,Z6082,Z2607,Z2607⟩⟩,⟨⟨(R u1 Z180 1),Z3633,Z6972,(R u1 Z180 1)⟩,⟨Z1302,(R (R Z4528 u48 48) u112 112),Z7784,Z1302⟩,⟨Z1959,(R (R Z5514 u48 48) u112 112),Z1959,Z1959⟩,⟨(R u117 Z2743 117),(R Z6258 u77 77),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z466 u14 14),Z3801,Z7143,(R Z466 u14 14)⟩,⟨Z1450,Z4732,Z1450,Z1450⟩,⟨(R u121 Z2125 121),(R (R (R Z5665 u48 48) u106 106) u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2937 121),Z6432,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z715 15),(R Z4182 u86 86),(R Z7298 u77 77),(R u15 Z715 15)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u91 91),(R (R Z5208 u87 87) u91 91),(R (R (R Z1604 u79 79) u87 87) u91 91),(R (R (R Z1604 u79 79) u87 87) u91 91)⟩,⟨Z2299,(R (R Z5842 u48 48) u112 112),Z2299,Z2299⟩,⟨Z3102,Z6562,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3481,Z6896,(R u65 Z31 65)⟩,⟨(R u117 Z1067 117),Z4388,Z7594,(R u117 Z1067 117)⟩,⟨(R u4 Z1828 4),(R (R Z5397 u48 48) u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2660,Z6132,Z2660,Z2660⟩⟩,⟨⟨(R u15 Z289 15),Z3686,Z7010,(R u15 Z289 15)⟩,⟨Z1336,(R Z4582 u106 106),Z1336,Z1336⟩,⟨Z1977,(R Z5545 u106 106),Z1977,Z1977⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6309,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u4 Z548 4),Z3860,Z7189,(R u4 Z548 4)⟩,⟨Z1500,(R Z5087 u86 86),Z1500,Z1500⟩,⟨Z2159,(R Z5715 u106 106),Z2159,Z2159⟩,⟨(R u57 Z2953 57),Z6474,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z798 78),(R Z4220 u87 87),(R Z7359 u77 77),(R u78 Z798 78)⟩,⟨(R u64 Z1626 64),(R Z5242 u87 87),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2354,Z5954,Z2354,Z2354⟩,⟨(R u64 Z3174 64),Z6610,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3539,(R Z6917 u77 77),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1137,(R Z4430 u106 106),Z7647,Z1137⟩,⟨(R u68 Z1864 68),(R Z5425 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 Z2697 120),Z6178,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u4 Z347 4),Z3722,Z7045,(R u4 Z347 4)⟩,⟨Z1359,(R (R Z4654 u48 48) u112 112),Z1359,Z1359⟩,⟨Z2010,Z5574,Z2010,Z2010⟩,⟨(R u117 Z2843 117),Z6340,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z587 68),Z3885,Z7221,(R u68 Z587 68)⟩,⟨(R u78 Z1536 78),(R (R (R Z5120 u48 48) u86 86) u112 112),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2223,(R Z5766 u106 106),Z2223,Z2223⟩,⟨(R u57 Z3010 57),Z6508,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z888,Z4262,Z7424,Z888⟩,⟨(R Z1658 u128 128),(R Z5286 u87 87),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u15 Z2419 15),Z6004,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3263,Z6654,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3583,Z6937,(R u68 Z161 68)⟩,⟨(R (R Z1229 u86 86) u87 87),(R Z4476 u106 106),Z7734,(R (R Z1229 u86 86) u87 87)⟩,⟨(R u117 Z1917 117),(R (R (R Z5474 u48 48) u91 91) u112 112),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2724 53),Z6210,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3775,Z7093,(R u1 Z392 1)⟩,⟨Z1419,Z4682,Z1419,Z1419⟩,⟨(R (R Z2054 u48 48) u56 56),(R Z5614 u106 106),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u57 Z2918 57),Z6390,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z697 78),(R Z4138 u86 86),Z7257,(R u78 Z697 78)⟩,⟨(R u15 Z1563 15),(R (R (R Z5173 u48 48) u86 86) u112 112),(R u15 Z1563 15),(R u15 Z1563 15)⟩,⟨Z2245,(R (R Z5799 u48 48) u112 112),Z2245,Z2245⟩,⟨(R u64 Z3065 64),Z6538,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z942,Z4310,Z7462,Z942⟩,⟨Z1729,Z5328,Z1729,Z1729⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6052,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3341,Z6702,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3424,Z6826,(R u1 Z18 1)⟩,⟨(R u68 Z1006 68),(R Z4352 u91 91),Z7549,(R u68 Z1006 68)⟩,⟨Z1802,Z5371,Z1802,Z1802⟩,⟨Z2611,Z6090,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z208 65),Z3641,Z6983,(R u65 Z208 65)⟩,⟨Z1311,Z4552,Z7797,Z1311⟩,⟨Z1964,Z5521,Z1964,Z1964⟩,⟨(R u117 Z2748 117),(R Z6274 u77 77),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3809,Z7160,(R Z490 u106 106)⟩,⟨Z1470,(R (R (R Z5063 u86 86) u87 87) u106 106),Z1470,Z1470⟩,⟨Z2137,Z5682,Z2137,Z2137⟩,⟨(R u121 Z2941 121),Z6449,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4190 u87 87),(R Z7302 u77 77),(R u15 Z719 15)⟩,⟨Z1611,(R (R Z5220 u87 87) u91 91),Z1611,Z1611⟩,⟨Z2320,(R (R Z5850 u48 48) u112 112),Z2320,Z2320⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6578,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨Z35,Z3495,Z6902,Z35⟩,⟨Z1082,(R (R Z4396 u48 48) u112 112),Z7599,Z1082⟩,⟨(R u4 Z1836 4),(R (R Z5402 u48 48) u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2665,Z6140,Z2665,Z2665⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3692,Z7019,(R (R Z328 u79 79) u87 87)⟩,⟨Z1340,(R (R Z4596 u48 48) u112 112),Z1340,Z1340⟩,⟨Z1984,Z5553,Z1984,Z1984⟩,⟨(R u117 Z2785 117),Z6316,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3873,Z7193,(R u4 Z557 4)⟩,⟨Z1505,(R (R Z5101 u86 86) u91 91),Z1505,Z1505⟩,⟨Z2196,Z5730,Z2196,Z2196⟩,⟨(R u121 Z2973 121),Z6482,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4232 u87 87),(R Z7367 u77 77),(R u65 Z840 65)⟩,⟨Z1635,(R Z5247 u87 87),Z1635,Z1635⟩,⟨(R u78 Z2383 78),(R Z5966 u77 77),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R Z3207 u128 128),Z6618,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3546,(R Z6923 u77 77),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1154,(R (R Z4442 u48 48) u112 112),Z7682,Z1154⟩,⟨(R u53 Z1879 53),(R Z5441 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2701,Z6186,Z2701,Z2701⟩⟩,⟨⟨(R u68 Z361 68),Z3727,Z7049,(R u68 Z361 68)⟩,⟨Z1367,(R (R Z4663 u48 48) u112 112),Z1367,Z1367⟩,⟨Z2021,Z5584,Z2021,Z2021⟩,⟨(R u120 Z2895 120),Z6361,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z595,Z3891,Z7228,Z595⟩,⟨(R u78 Z1545 78),(R (R (R Z5131 u48 48) u86 86) u112 112),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2230,(R (R (R Z5772 u48 48) u106 106) u112 112),Z2230,Z2230⟩,⟨(R u57 Z3014 57),Z6514,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z911 u86 86),(R Z4276 u106 106),Z7439,(R Z911 u86 86)⟩,⟨(R u65 Z1689 65),(R (R (R Z5296 u48 48) u87 87) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2439,Z6018,Z2439,Z2439⟩,⟨(R u64 Z3277 64),Z6666,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3589,Z6941,(R u68 Z165 68)⟩,⟨(R u57 Z1248 57),(R (R Z4488 u48 48) u112 112),Z7738,(R u57 Z1248 57)⟩,⟨Z1931,(R (R (R Z5488 u48 48) u91 91) u112 112),Z1931,Z1931⟩,⟨(R u53 Z2728 53),Z6218,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3782,Z7108,(R u65 Z415 65)⟩,⟨Z1433,Z4692,Z1433,Z1433⟩,⟨Z2060,(R (R Z5632 u48 48) u112 112),Z2060,Z2060⟩,⟨(R u57 Z2925 57),Z6406,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u78 (R Z701 u77 77) 78),(R (R Z4150 u86 86) u106 106),Z7262,(R u78 (R Z701 u77 77) 78)⟩,⟨(R u15 Z1567 15),(R Z5182 u86 86),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R Z2267 u48 48),Z5816,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3072,Z6544,Z3072,Z3072⟩⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R Z4318 u91 91),Z7490,(R (R Z968 u87 87) u91 91)⟩,⟨Z1738,(R (R Z5333 u48 48) u112 112),Z1738,Z1738⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6060,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3355,Z6723,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3467,Z6871,(R u65 Z23 65)⟩,⟨(R u68 Z1013 68),(R Z4364 u91 91),Z7569,(R u68 Z1013 68)⟩,⟨Z1814,(R Z5376 u106 106),Z1814,Z1814⟩,⟨Z2634,Z6110,Z2634,Z2634⟩⟩,⟨⟨Z228,Z3647,Z6996,Z228⟩,⟨Z1317,(R (R (R Z4561 u48 48) u106 106) u112 112),Z7805,Z1317⟩,⟨Z1969,Z5526,Z1969,Z1969⟩,⟨(R u117 Z2752 117),(R Z6286 u77 77),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z517,Z3835,(R Z7177 u77 77),Z517⟩,⟨Z1474,(R (R Z5073 u86 86) u91 91),Z1474,Z1474⟩,⟨Z2143,(R (R Z5690 u48 48) u112 112),Z2143,Z2143⟩,⟨(R u121 Z2945 121),Z6454,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4200 u87 87),(R Z7321 u77 77),(R u15 Z723 15)⟩,⟨Z1618,(R (R (R Z5228 u48 48) u87 87) u112 112),Z1618,Z1618⟩,⟨Z2332,Z5855,Z2332,Z2332⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6584,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3505,Z6906,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1093,Z4410,Z7608,Z1093⟩,⟨(R u68 Z1851 68),Z5410,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2680,Z6150,Z2680,Z2680⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),Z3708,Z7031,(R (R Z333 u79 79) u87 87)⟩,⟨Z1346,(R (R Z4624 u48 48) u112 112),Z1346,Z1346⟩,⟨Z1995,Z5560,Z1995,Z1995⟩,⟨(R u53 Z2818 53),Z6324,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3877,Z7197,(R u4 Z564 4)⟩,⟨Z1513,(R Z5106 u86 86),Z1513,Z1513⟩,⟨Z2212,(R (R Z5736 u48 48) u112 112),Z2212,Z2212⟩,⟨(R u121 Z2979 121),Z6494,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4246 u87 87),(R Z7388 u77 77),(R u65 Z854 65)⟩,⟨Z1643,(R Z5256 u87 87),Z1643,Z1643⟩,⟨Z2401,Z5982,Z2401,Z2401⟩,⟨(R u64 Z3221 64),Z6632,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3566,(R Z6927 u77 77),(R u4 Z153 4)⟩,⟨Z1184,Z4450,Z7694,Z1184⟩,⟨(R u117 Z1900 117),(R (R (R Z5447 u48 48) u91 91) u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2706,Z6194,Z2706,Z2706⟩⟩,⟨⟨(R u68 Z371 68),Z3733,(R Z7057 u77 77),(R u68 Z371 68)⟩,⟨Z1397,(R (R Z4667 u48 48) u112 112),Z1397,Z1397⟩,⟨Z2026,Z5595,Z2026,Z2026⟩,⟨(R (R u120 Z2906 120) u128 128),Z6368,(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨(R u78 Z689 78),Z3963,Z7239,(R u78 Z689 78)⟩,⟨Z1555,(R (R Z5148 u86 86) u106 106),Z1555,Z1555⟩,⟨Z2235,(R Z5781 u106 106),Z2235,Z2235⟩,⟨(R u121 Z3028 121),Z6520,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z916 u86 86),(R (R Z4287 u48 48) u112 112),Z7449,(R Z916 u86 86)⟩,⟨(R u65 Z1700 65),(R Z5312 u87 87),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2449 u79 79) u112 112),Z6034,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3319,Z6677,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3595,Z6948,(R u68 Z169 68)⟩,⟨(R u121 Z1270 121),Z4508,Z7760,(R u121 Z1270 121)⟩,⟨Z1937,(R (R (R Z5493 u48 48) u91 91) u112 112),Z1937,Z1937⟩,⟨(R u53 Z2735 53),Z6226,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3787,Z7123,(R u65 Z428 65)⟩,⟨Z1439,Z4704,Z1439,Z1439⟩,⟨(R u120 Z2072 120),(R (R Z5637 u48 48) u112 112),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2929 57),Z6414,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u15 Z707 15),(R (R (R Z4162 u48 48) u86 86) u112 112),Z7268,(R u15 Z707 15)⟩,⟨Z1571,(R Z5192 u86 86),Z1571,Z1571⟩,⟨(R (R Z2289 u106 106) u112 112),(R (R Z5821 u48 48) u112 112),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3088,Z6549,Z3088,Z3088⟩⟩,⟨⟨(R u4 Z976 4),(R Z4328 u91 91),Z7502,(R u4 Z976 4)⟩,⟨(R Z1762 u106 106),Z5339,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2581,Z6068,Z2581,Z2581⟩,⟨Z3373,Z6755,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3412,Z6796,(R u1 Z11 1)⟩,⟨(R u4 Z986 4),(R (R (R Z4341 u48 48) u91 91) u112 112),Z7522,(R u4 Z986 4)⟩,⟨Z1773,Z5346,Z1773,Z1773⟩,⟨Z2601,Z6078,Z2601,Z2601⟩⟩,⟨⟨(R u68 Z174 68),Z3620,Z6960,(R u68 Z174 68)⟩,⟨Z1288,(R Z4516 u106 106),Z7779,Z1288⟩,⟨Z1950,(R Z5507 u91 91),Z1950,Z1950⟩,⟨(R u117 Z2740 117),(R Z6249 u77 77),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3797,Z7138,(R Z461 u14 14)⟩,⟨(R Z1445 u91 91),Z4726,(R Z1445 u91 91),(R Z1445 u91 91)⟩,⟨(R u57 Z2095 57),Z5658,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2934 121),Z6426,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z712 15),(R Z4170 u86 86),(R Z7295 u77 77),(R u15 Z712 15)⟩,⟨(R (R Z1601 u87 87) u91 91),(R (R (R Z5201 u48 48) u87 87) u112 112),(R (R Z1601 u87 87) u91 91),(R (R Z1601 u87 87) u91 91)⟩,⟨(R (R Z2294 u106 106) u112 112),(R (R Z5838 u48 48) u112 112),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R Z3099 u128 128),Z6557,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3473,Z6887,(R u65 Z28 65)⟩,⟨(R u53 Z1030 53),Z4374,Z7588,(R u53 Z1030 53)⟩,⟨(R u4 Z1822 4),(R (R Z5390 u48 48) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2648,Z6126,Z2648,Z2648⟩⟩,⟨⟨(R u78 Z269 78),Z3677,Z7004,(R u78 Z269 78)⟩,⟨Z1329,(R Z4570 u106 106),Z7837,Z1329⟩,⟨Z1974,Z5539,Z1974,Z1974⟩,⟨(R u53 Z2761 53),Z6305,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z3854,(R Z7182 u77 77),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1497 u77 77),(R (R (R Z5081 u48 48) u86 86) u112 112),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨Z2152,Z5706,Z2152,Z2152⟩,⟨(R u57 Z2950 57),Z6466,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z758,(R Z4212 u87 87),(R Z7343 u77 77),Z758⟩,⟨Z1623,(R Z5236 u87 87),Z1623,Z1623⟩,⟨(R Z2347 u77 77),Z5872,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨(R u64 Z3171 64),Z6602,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3534,Z6911,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1102,Z4422,Z7644,Z1102⟩,⟨(R u68 Z1860 68),(R (R Z5421 u91 91) u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2692 u56 56),(R Z6172 u77 77),(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u4 Z341 4),Z3718,Z7042,(R u4 Z341 4)⟩,⟨Z1352,Z4648,Z1352,Z1352⟩,⟨Z2007,(R (R Z5569 u48 48) u112 112),Z2007,Z2007⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6334,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u68 Z581 68),Z3882,Z7216,(R u68 Z581 68)⟩,⟨Z1530,(R Z5113 u86 86),Z1530,Z1530⟩,⟨Z2220,(R Z5755 u106 106),Z2220,Z2220⟩,⟨(R u57 Z3001 57),Z6502,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z882,(R Z4256 u91 91),Z7412,Z882⟩,⟨(R Z1655 u128 128),(R (R (R Z5278 u48 48) u87 87) u112 112),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u15 Z2416 15),Z5996,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨(R Z3259 u128 128),Z6642,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3577,Z6934,(R u4 Z158 4)⟩,⟨(R Z1208 u56 56),Z4466,Z7708,(R Z1208 u56 56)⟩,⟨(R u117 Z1911 117),(R (R Z5468 u91 91) u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2721 53),Z6202,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3741,Z7084,(R u68 Z379 68)⟩,⟨Z1410,(R (R Z4672 u48 48) u112 112),Z1410,Z1410⟩,⟨(R (R Z2051 u48 48) u56 56),Z5605,(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R (R u120 Z2911 120) u128 128),Z6380,(R (R u120 Z2911 120) u128 128),(R (R u120 Z2911 120) u128 128)⟩⟩,⟨⟨(R u78 Z694 78),(R (R Z4130 u86 86) u91 91),Z7252,(R u78 Z694 78)⟩,⟨Z1560,(R Z5170 u86 86),Z1560,Z1560⟩,⟨Z2240,Z5794,Z2240,Z2240⟩,⟨Z3052,Z6535,Z3052,Z3052⟩⟩,⟨⟨Z935,Z4296,Z7457,Z935⟩,⟨Z1720,(R Z5325 u91 91),Z1720,Z1720⟩,⟨Z2507,Z6044,Z2507,Z2507⟩,⟨Z3335,Z6690,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3418,Z6808,(R u1 Z15 1)⟩,⟨(R u68 Z999 68),(R Z4346 u91 91),Z7531,(R u68 Z999 68)⟩,⟨Z1789,Z5362,Z1789,Z1789⟩,⟨Z2608,Z6084,Z2608,Z2608⟩⟩,⟨⟨(R u1 Z186 1),Z3635,Z6973,(R u1 Z186 1)⟩,⟨Z1305,Z4530,Z7787,Z1305⟩,⟨Z1961,Z5515,Z1961,Z1961⟩,⟨(R u117 Z2744 117),(R Z6260 u77 77),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z467 78),Z3803,Z7153,(R u78 Z467 78)⟩,⟨Z1453,(R (R (R Z5058 u86 86) u87 87) u91 91),Z1453,Z1453⟩,⟨(R u121 Z2126 121),(R (R Z5673 u48 48) u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2938 121),Z6434,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4184 u86 86),(R Z7299 u77 77),(R u15 Z716 15)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R Z5210 u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨Z2316,(R (R Z5844 u48 48) u112 112),Z2316,Z2316⟩,⟨(R Z3103 u128 128),Z6564,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3488,Z6897,(R u65 Z32 65)⟩,⟨(R u117 Z1069 117),(R (R Z4393 u48 48) u112 112),Z7595,(R u117 Z1069 117)⟩,⟨(R u4 Z1831 4),(R (R Z5398 u48 48) u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2661,Z6134,Z2661,Z2661⟩⟩,⟨⟨(R u15 Z290 15),Z3689,Z7011,(R u15 Z290 15)⟩,⟨Z1337,(R Z4586 u106 106),Z1337,Z1337⟩,⟨Z1978,(R Z5548 u106 106),Z1978,Z1978⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6310,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u4 Z551 4),Z3861,Z7190,(R u4 Z551 4)⟩,⟨Z1501,(R (R Z5088 u86 86) u91 91),Z1501,Z1501⟩,⟨Z2161,(R (R Z5718 u48 48) u112 112),Z2161,Z2161⟩,⟨(R u57 Z2954 57),Z6476,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z809 u79 79) u112 112),(R (R (R Z4226 u48 48) u87 87) u112 112),(R Z7364 u77 77),(R (R Z809 u79 79) u112 112)⟩,⟨Z1627,(R Z5244 u87 87),Z1627,Z1627⟩,⟨Z2356,Z5956,Z2356,Z2356⟩,⟨Z3183,Z6612,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3540,(R Z6920 u77 77),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1146,(R Z4432 u106 106),Z7648,Z1146⟩,⟨Z1865,(R Z5429 u91 91),Z1865,Z1865⟩,⟨(R u120 Z2698 120),Z6180,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u4 Z351 4),Z3724,Z7046,(R u4 Z351 4)⟩,⟨Z1363,(R (R Z4656 u48 48) u112 112),Z1363,Z1363⟩,⟨Z2012,Z5575,Z2012,Z2012⟩,⟨(R u117 Z2844 117),Z6342,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z589 68),Z3886,Z7223,(R u68 Z589 68)⟩,⟨(R u78 Z1538 78),(R Z5121 u86 86),(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2224,(R (R (R Z5768 u48 48) u106 106) u112 112),Z2224,Z2224⟩,⟨(R u57 Z3011 57),Z6510,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z890,Z4266,Z7430,Z890⟩,⟨(R u1 Z1663 1),(R Z5290 u87 87),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u15 Z2420 15),Z6006,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R u64 Z3265 64),Z6656,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3585,Z6938,(R u68 Z162 68)⟩,⟨Z1235,(R (R Z4485 u48 48) u112 112),Z7735,Z1235⟩,⟨Z1919,(R Z5479 u91 91),Z1919,Z1919⟩,⟨(R u53 Z2725 53),Z6212,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3776,Z7096,(R u1 Z395 1)⟩,⟨Z1420,Z4686,Z1420,Z1420⟩,⟨(R (R Z2055 u48 48) u56 56),Z5617,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u57 Z2920 57),Z6392,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4140 u86 86),Z7259,(R u78 Z698 78)⟩,⟨Z1564,(R (R (R Z5175 u48 48) u86 86) u112 112),Z1564,Z1564⟩,⟨(R Z2264 u48 48),(R (R Z5800 u48 48) u112 112),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u64 Z3069 64),Z6540,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R (R Z964 u87 87) u91 91),Z4312,Z7465,(R (R Z964 u87 87) u91 91)⟩,⟨Z1734,Z5329,Z1734,Z1734⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6054,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3351,Z6716,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3427,Z6845,(R u65 Z20 65)⟩,⟨(R u68 Z1008 68),(R Z4358 u91 91),Z7554,(R u68 Z1008 68)⟩,⟨Z1805,Z5372,Z1805,Z1805⟩,⟨Z2613,Z6092,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z213 65),Z3642,Z6987,(R u65 Z213 65)⟩,⟨Z1313,(R Z4556 u106 106),Z7799,Z1313⟩,⟨Z1965,(R Z5522 u106 106),Z1965,Z1965⟩,⟨(R u117 Z2749 117),(R Z6278 u77 77),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z493,Z3823,Z7167,Z493⟩,⟨Z1471,(R (R Z5065 u86 86) u87 87),Z1471,Z1471⟩,⟨Z2138,Z5685,Z2138,Z2138⟩,⟨(R u121 Z2942 121),Z6450,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4192 u87 87),(R Z7303 u77 77),(R u15 Z720 15)⟩,⟨(R u64 Z1615 64),(R Z5222 u87 87),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2321,(R (R Z5851 u48 48) u112 112),Z2321,Z2321⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6580,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3498,Z6903,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1087,Z4398,Z7600,Z1087⟩,⟨(R u4 Z1837 4),Z5403,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2666,Z6142,Z2666,Z2666⟩⟩,⟨⟨(R Z329 u79 79),Z3694,Z7024,(R Z329 u79 79)⟩,⟨Z1342,Z4604,Z1342,Z1342⟩,⟨Z1985,Z5556,Z1985,Z1985⟩,⟨(R u117 Z2787 117),Z6318,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3874,Z7194,(R u4 Z560 4)⟩,⟨Z1507,(R Z5102 u86 86),Z1507,Z1507⟩,⟨Z2198,(R (R Z5732 u48 48) u112 112),Z2198,Z2198⟩,⟨(R u121 Z2974 121),Z6484,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4236 u87 87),(R Z7372 u77 77),(R u65 Z843 65)⟩,⟨Z1637,(R Z5250 u87 87),Z1637,Z1637⟩,⟨(R u78 Z2384 78),Z5970,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R Z3208 u128 128),Z6620,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3548,(R Z6924 u77 77),(R u4 Z145 4)⟩,⟨Z1155,(R (R Z4444 u48 48) u112 112),Z7688,Z1155⟩,⟨(R u53 Z1885 53),(R Z5442 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 Z2703 120),Z6188,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u68 Z365 68),Z3729,Z7051,(R u68 Z365 68)⟩,⟨Z1394,(R (R Z4664 u48 48) u112 112),Z1394,Z1394⟩,⟨Z2023,Z5586,Z2023,Z2023⟩,⟨(R u120 Z2898 120),Z6362,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u15 Z615 15),Z3892,Z7229,(R u15 Z615 15)⟩,⟨(R Z1548 u86 86),(R Z5137 u86 86),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2232,(R (R (R Z5773 u48 48) u106 106) u112 112),Z2232,Z2232⟩,⟨(R u57 Z3015 57),Z6515,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z913 u86 86),Z4280,Z7440,(R Z913 u86 86)⟩,⟨(R u65 Z1692 65),(R (R (R Z5297 u48 48) u87 87) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2441,Z6020,Z2441,Z2441⟩,⟨(R u64 (R Z3286 u56 56) 64),Z6673,(R u64 (R Z3286 u56 56) 64),(R u64 (R Z3286 u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3591,Z6942,(R u68 Z166 68)⟩,⟨(R u57 Z1250 57),Z4490,Z7739,(R u57 Z1250 57)⟩,⟨Z1933,(R (R (R Z5489 u48 48) u91 91) u112 112),Z1933,Z1933⟩,⟨(R u53 Z2729 53),Z6220,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3783,Z7118,(R u65 Z421 65)⟩,⟨Z1435,Z4698,Z1435,Z1435⟩,⟨(R u120 Z2062 120),(R (R Z5633 u48 48) u112 112),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2926 57),Z6409,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 (R Z702 u77 77) 78),(R Z4158 u86 86),Z7263,(R u78 (R Z702 u77 77) 78)⟩,⟨Z1568,(R Z5185 u86 86),Z1568,Z1568⟩,⟨(R Z2268 u48 48),(R (R Z5817 u48 48) u112 112),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3076,Z6545,Z3076,Z3076⟩⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R Z4320 u91 91),Z7491,(R (R Z969 u87 87) u91 91)⟩,⟨Z1744,Z5334,Z1744,Z1744⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6061,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3357,Z6725,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3469,Z6878,(R u65 Z24 65)⟩,⟨(R u68 Z1015 68),(R Z4366 u91 91),Z7578,(R u68 Z1015 68)⟩,⟨Z1815,(R Z5380 u106 106),Z1815,Z1815⟩,⟨Z2635,Z6112,Z2635,Z2635⟩⟩,⟨⟨Z244,Z3649,Z6998,Z244⟩,⟨Z1319,(R (R (R Z4562 u48 48) u106 106) u112 112),Z7812,Z1319⟩,⟨Z1970,Z5529,Z1970,Z1970⟩,⟨Z2753,Z6294,Z2753,Z2753⟩⟩,⟨⟨Z523,Z3837,(R Z7178 u77 77),Z523⟩,⟨Z1475,(R Z5074 u86 86),Z1475,Z1475⟩,⟨Z2145,(R (R Z5691 u48 48) u112 112),Z2145,Z2145⟩,⟨Z2946,Z6455,Z2946,Z2946⟩⟩,⟨⟨(R u15 Z724 15),(R Z4202 u87 87),(R Z7322 u77 77),(R u15 Z724 15)⟩,⟨(R u64 Z1619 64),(R Z5229 u87 87),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨Z2342,Z5856,Z2342,Z2342⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6585,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3506,Z6907,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1097,Z4414,Z7627,Z1097⟩,⟨(R u68 Z1853 68),Z5411,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2681,Z6154,Z2681,Z2681⟩⟩,⟨⟨Z334,Z3710,(R Z7037 u77 77),Z334⟩,⟨Z1347,Z4626,Z1347,Z1347⟩,⟨Z2001,Z5563,Z2001,Z2001⟩,⟨(R u53 Z2819 53),Z6326,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3878,Z7198,(R u4 Z566 4)⟩,⟨Z1515,(R Z5107 u86 86),Z1515,Z1515⟩,⟨Z2215,(R (R Z5737 u48 48) u112 112),Z2215,Z2215⟩,⟨(R u121 Z2981 121),Z6496,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z859,(R Z4248 u87 87),(R Z7389 u77 77),Z859⟩,⟨Z1644,(R (R (R Z5261 u48 48) u87 87) u112 112),Z1644,Z1644⟩,⟨Z2412,Z5986,Z2412,Z2412⟩,⟨Z3237,Z6634,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3568,(R Z6928 u77 77),(R u4 Z154 4)⟩,⟨Z1185,Z4452,Z7698,Z1185⟩,⟨(R u117 Z1903 117),(R Z5449 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2707,Z6196,Z2707,Z2707⟩⟩,⟨⟨(R u68 Z372 68),Z3735,(R Z7060 u77 77),(R u68 Z372 68)⟩,⟨Z1398,(R (R Z4668 u48 48) u112 112),Z1398,Z1398⟩,⟨Z2027,Z5599,Z2027,Z2027⟩,⟨(R (R u120 Z2907 120) u128 128),Z6370,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4122 u86 86) u87 87),Z7242,(R u78 Z690 78)⟩,⟨(R u15 Z1556 15),(R (R (R (R Z5150 u48 48) u86 86) u106 106) u112 112),(R u15 Z1556 15),(R u15 Z1556 15)⟩,⟨Z2236,(R Z5782 u106 106),Z2236,Z2236⟩,⟨(R u121 Z3036 121),Z6524,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z917,(R (R Z4288 u48 48) u112 112),Z7450,Z917⟩,⟨(R u65 Z1703 65),(R Z5313 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2450 u79 79) u112 112),Z6036,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3321,Z6678,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3596,Z6949,(R u68 Z170 68)⟩,⟨(R u121 Z1271 121),Z4509,Z7763,(R u121 Z1271 121)⟩,⟨Z1939,(R Z5494 u91 91),Z1939,Z1939⟩,⟨(R u53 Z2736 53),(R Z6234 u77 77),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z436 u77 77),Z3789,Z7124,(R Z436 u77 77)⟩,⟨(R Z1441 u91 91),Z4706,(R Z1441 u91 91),(R Z1441 u91 91)⟩,⟨(R Z2078 u112 112),Z5641,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2930 121),Z6416,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u15 Z708 15),(R (R (R Z4163 u48 48) u86 86) u112 112),Z7283,(R u15 Z708 15)⟩,⟨(R u15 Z1572 15),(R (R Z5193 u87 87) u91 91),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R (R Z2290 u106 106) u112 112),(R (R Z5822 u48 48) u112 112),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3092,Z6550,Z3092,Z3092⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4330 u91 91) u106 106),Z7509,(R u4 Z978 4)⟩,⟨(R Z1763 u106 106),Z5340,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2582,Z6070,Z2582,Z2582⟩,⟨Z3375,Z6756,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3413,Z6797,(R u1 Z12 1)⟩,⟨(R u4 Z987 4),(R (R (R Z4342 u48 48) u91 91) u112 112),Z7523,(R u4 Z987 4)⟩,⟨Z1782,Z5350,Z1782,Z1782⟩,⟨Z2602,Z6080,Z2602,Z2602⟩⟩,⟨⟨Z175,Z3629,Z6961,Z175⟩,⟨Z1299,Z4520,Z7782,Z1299⟩,⟨Z1952,(R Z5508 u91 91),Z1952,Z1952⟩,⟨(R u117 Z2741 117),(R Z6253 u77 77),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z462 u14 14),Z3799,Z7140,(R Z462 u14 14)⟩,⟨Z1446,Z4728,Z1446,Z1446⟩,⟨(R u121 Z2121 121),(R Z5663 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2935 121),Z6428,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4172 u86 86),(R Z7296 u77 77),(R u15 Z713 15)⟩,⟨(R (R Z1602 u79 79) u91 91),(R Z5206 u87 87),(R (R Z1602 u79 79) u91 91),(R (R Z1602 u79 79) u91 91)⟩,⟨Z2295,(R (R Z5840 u48 48) u112 112),Z2295,Z2295⟩,⟨(R Z3100 u128 128),Z6558,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3475,Z6890,(R u65 Z29 65)⟩,⟨(R u53 Z1032 53),Z4380,Z7589,(R u53 Z1032 53)⟩,⟨(R u4 Z1825 4),Z5395,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2649,Z6129,Z2649,Z2649⟩⟩,⟨⟨(R Z277 u86 86),Z3682,Z7006,(R Z277 u86 86)⟩,⟨Z1330,(R Z4572 u106 106),Z7843,Z1330⟩,⟨Z1975,(R Z5542 u106 106),Z1975,Z1975⟩,⟨(R u53 Z2762 53),Z6306,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z3858,(R Z7184 u77 77),(R (R Z545 u79 79) u91 91)⟩,⟨(R Z1498 u77 77),(R Z5082 u86 86),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2154,Z5707,Z2154,Z2154⟩,⟨(R u57 Z2951 57),Z6468,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z784 u14 14) u48 48),(R (R Z4214 u87 87) u106 106),(R Z7344 u77 77),(R (R Z784 u14 14) u48 48)⟩,⟨(R u64 Z1624 64),(R Z5238 u87 87),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2348,Z5914,Z2348,Z2348⟩,⟨(R u64 Z3172 64),Z6604,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3536,Z6913,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1134,Z4424,Z7645,Z1134⟩,⟨(R u68 Z1862 68),(R Z5423 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u120 Z2693 120),Z6174,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u4 Z345 4),Z3719,Z7043,(R u4 Z345 4)⟩,⟨Z1353,(R (R Z4650 u48 48) u112 112),Z1353,Z1353⟩,⟨Z2008,(R (R Z5570 u48 48) u112 112),Z2008,Z2008⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6336,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u68 Z583 68),Z3883,Z7217,(R u68 Z583 68)⟩,⟨(R u78 Z1532 78),(R Z5114 u86 86),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2221,(R (R (R Z5761 u48 48) u106 106) u112 112),Z2221,Z2221⟩,⟨(R u57 Z3002 57),Z6504,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z885,Z4258,Z7421,Z885⟩,⟨(R Z1656 u128 128),(R Z5283 u87 87),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u15 Z2417 15),Z5998,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨(R Z3260 u128 128),Z6644,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3579,Z6935,(R u68 Z159 68)⟩,⟨(R u120 Z1226 120),Z4468,Z7727,(R u120 Z1226 120)⟩,⟨(R u117 Z1913 117),(R (R Z5471 u91 91) u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2722 53),Z6206,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z387,Z3756,Z7085,Z387⟩,⟨Z1415,Z4674,Z1415,Z1415⟩,⟨(R Z2052 u48 48),(R (R (R Z5610 u48 48) u106 106) u112 112),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2914 57),Z6382,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4134 u86 86),Z7253,(R u78 Z695 78)⟩,⟨(R u15 Z1561 15),(R Z5171 u86 86),(R u15 Z1561 15),(R u15 Z1561 15)⟩,⟨Z2241,(R (R Z5796 u48 48) u112 112),Z2241,Z2241⟩,⟨(R u64 Z3057 64),Z6536,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z940,Z4302,Z7458,Z940⟩,⟨Z1724,(R Z5326 u91 91),Z1724,Z1724⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6046,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3337,Z6692,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3420,Z6809,(R u1 Z16 1)⟩,⟨(R u68 Z1002 68),(R Z4348 u91 91),Z7542,(R u68 Z1002 68)⟩,⟨Z1790,Z5364,Z1790,Z1790⟩,⟨Z2609,Z6086,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z202 65),Z3637,Z6978,(R u65 Z202 65)⟩,⟨Z1309,Z4536,Z7788,Z1309⟩,⟨Z1962,Z5519,Z1962,Z1962⟩,⟨(R u117 Z2745 117),(R Z6262 u77 77),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3805,Z7155,(R u78 Z472 78)⟩,⟨Z1464,(R (R Z5059 u86 86) u87 87),Z1464,Z1464⟩,⟨(R u121 Z2128 121),(R (R Z5680 u48 48) u112 112),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2939 121),Z6436,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4186 u86 86),(R Z7300 u77 77),(R u15 Z717 15)⟩,⟨Z1606,(R (R Z5214 u87 87) u91 91),Z1606,Z1606⟩,⟨Z2318,(R (R Z5845 u48 48) u112 112),Z2318,Z2318⟩,⟨(R Z3104 u128 128),Z6570,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3489,Z6898,(R u65 Z33 65)⟩,⟨(R (R Z1070 u86 86) u87 87),(R (R Z4394 u48 48) u112 112),Z7597,(R (R Z1070 u86 86) u87 87)⟩,⟨(R u4 Z1833 4),(R (R Z5400 u48 48) u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2662,Z6136,Z2662,Z2662⟩⟩,⟨⟨(R u15 Z301 15),Z3690,Z7012,(R u15 Z301 15)⟩,⟨Z1338,(R Z4588 u106 106),Z1338,Z1338⟩,⟨Z1982,(R Z5549 u106 106),Z1982,Z1982⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6312,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u4 Z554 4),Z3866,Z7191,(R u4 Z554 4)⟩,⟨Z1502,(R (R (R (R Z5095 u48 48) u86 86) u91 91) u112 112),Z1502,Z1502⟩,⟨Z2189,Z5723,Z2189,Z2189⟩,⟨(R u57 Z2955 57),Z6478,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4228 u48 48) u87 87) u112 112),(R Z7365 u77 77),(R u1 Z814 1)⟩,⟨Z1633,(R Z5245 u87 87),Z1633,Z1633⟩,⟨Z2365,Z5958,Z2365,Z2365⟩,⟨(R Z3205 u128 128),Z6614,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3542,(R Z6921 u77 77),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1151,Z4436,Z7649,Z1151⟩,⟨Z1871,(R Z5430 u91 91),Z1871,Z1871⟩,⟨(R u120 Z2699 120),Z6182,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u4 Z352 4),Z3725,Z7047,(R u4 Z352 4)⟩,⟨Z1364,(R (R Z4661 u48 48) u112 112),Z1364,Z1364⟩,⟨Z2014,Z5576,Z2014,Z2014⟩,⟨(R u117 Z2846 117),Z6350,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3888,Z7224,(R u68 Z590 68)⟩,⟨Z1539,(R Z5125 u86 86),Z1539,Z1539⟩,⟨Z2225,(R (R (R Z5769 u48 48) u106 106) u112 112),Z2225,Z2225⟩,⟨(R u57 Z3012 57),Z6512,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z894,(R Z4274 u106 106),Z7431,Z894⟩,⟨(R u1 Z1674 1),(R (R (R Z5292 u48 48) u87 87) u112 112),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u15 Z2421 15),Z6010,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨(R u64 Z3268 64),Z6658,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3586,Z6939,(R u68 Z163 68)⟩,⟨(R u57 Z1239 57),(R (R Z4486 u48 48) u112 112),Z7736,(R u57 Z1239 57)⟩,⟨Z1924,(R (R (R Z5481 u48 48) u91 91) u112 112),Z1924,Z1924⟩,⟨(R u53 Z2726 53),Z6213,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z396 1),Z3778,Z7097,(R u1 Z396 1)⟩,⟨Z1431,Z4688,Z1431,Z1431⟩,⟨(R (R Z2056 u48 48) u56 56),(R (R Z5618 u48 48) u112 112),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u57 Z2921 57),Z6394,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 (R Z699 u77 77) 78),(R Z4142 u86 86),Z7260,(R u78 (R Z699 u77 77) 78)⟩,⟨(R u15 Z1565 15),(R (R (R Z5176 u48 48) u86 86) u112 112),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R Z2265 u48 48),(R (R Z5801 u48 48) u112 112),(R Z2265 u48 48),(R Z2265 u48 48)⟩,⟨(R u64 Z3070 64),Z6541,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z966 u87 87),(R Z4314 u91 91),Z7480,(R Z966 u87 87)⟩,⟨Z1735,(R Z5330 u106 106),Z1735,Z1735⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6057,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3352,Z6717,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3430,Z6852,(R u65 Z21 65)⟩,⟨(R u68 Z1010 68),(R Z4360 u91 91),Z7561,(R u68 Z1010 68)⟩,⟨Z1808,(R Z5374 u106 106),Z1808,Z1808⟩,⟨Z2622,Z6094,Z2622,Z2622⟩⟩,⟨⟨(R u65 Z214 65),Z3644,Z6992,(R u65 Z214 65)⟩,⟨Z1315,(R Z4558 u106 106),Z7800,Z1315⟩,⟨Z1966,Z5524,Z1966,Z1966⟩,⟨(R u117 Z2750 117),(R Z6282 u77 77),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u15 Z500 15),Z3830,(R Z7173 u77 77),(R u15 Z500 15)⟩,⟨Z1472,(R (R (R (R Z5066 u48 48) u86 86) u87 87) u112 112),Z1472,Z1472⟩,⟨Z2140,(R (R Z5687 u48 48) u112 112),Z2140,Z2140⟩,⟨(R u121 Z2943 121),Z6452,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z4194 u87 87) u91 91),(R Z7304 u77 77),(R u15 Z721 15)⟩,⟨(R u64 Z1616 64),(R (R Z5225 u87 87) u106 106),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2322,(R (R Z5852 u48 48) u112 112),Z2322,Z2322⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6581,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3500,Z6904,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1088,Z4400,Z7601,Z1088⟩,⟨(R u4 Z1838 4),Z5406,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2668,Z6144,Z2668,Z2668⟩⟩,⟨⟨(R Z330 u87 87),Z3696,Z7027,(R Z330 u87 87)⟩,⟨Z1343,Z4616,Z1343,Z1343⟩,⟨Z1986,Z5557,Z1986,Z1986⟩,⟨Z2806,Z6320,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z561 4),Z3875,Z7195,(R u4 Z561 4)⟩,⟨Z1509,(R Z5103 u86 86),Z1509,Z1509⟩,⟨Z2207,(R (R Z5733 u48 48) u112 112),Z2207,Z2207⟩,⟨(R u121 Z2976 121),Z6486,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4242 u87 87),(R Z7373 u77 77),(R u65 Z845 65)⟩,⟨Z1638,(R (R (R Z5251 u48 48) u87 87) u112 112),Z1638,Z1638⟩,⟨(R u78 Z2394 78),Z5974,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3209,Z6622,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3550,(R Z6925 u77 77),(R u4 Z149 4)⟩,⟨Z1182,Z4446,Z7689,Z1182⟩,⟨(R u53 Z1888 53),(R Z5443 u91 91),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u120 Z2704 120),Z6192,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u68 Z366 68),Z3730,(R Z7053 u77 77),(R u68 Z366 68)⟩,⟨Z1395,(R (R Z4665 u48 48) u112 112),Z1395,Z1395⟩,⟨Z2024,Z5587,Z2024,Z2024⟩,⟨(R u120 Z2901 120),Z6364,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z618,(R Z3915 u91 91),Z7234,Z618⟩,⟨Z1553,(R (R (R Z5141 u48 48) u86 86) u112 112),Z1553,Z1553⟩,⟨Z2233,(R Z5776 u106 106),Z2233,Z2233⟩,⟨(R u121 Z3026 121),Z6517,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z914,(R (R Z4285 u48 48) u112 112),Z7441,Z914⟩,⟨(R u65 Z1694 65),(R Z5305 u87 87),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2444,Z6022,Z2444,Z2444⟩,⟨(R u64 (R (R Z3290 u48 48) u56 56) 64),Z6674,(R u64 (R (R Z3290 u48 48) u56 56) 64),(R u64 (R (R Z3290 u48 48) u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3593,Z6943,(R u68 Z167 68)⟩,⟨(R u57 Z1251 57),Z4496,Z7751,(R u57 Z1251 57)⟩,⟨Z1935,(R (R (R Z5491 u48 48) u91 91) u112 112),Z1935,Z1935⟩,⟨(R u53 Z2731 53),Z6222,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3784,Z7119,(R u65 Z422 65)⟩,⟨Z1436,Z4700,Z1436,Z1436⟩,⟨(R u120 Z2066 120),(R (R Z5635 u48 48) u112 112),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z2927 57),Z6410,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 (R Z703 u77 77) 78),(R Z4160 u86 86),Z7266,(R u78 (R Z703 u77 77) 78)⟩,⟨(R u15 Z1569 15),(R Z5186 u86 86),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2276,(R (R Z5818 u48 48) u112 112),Z2276,Z2276⟩,⟨Z3086,Z6546,Z3086,Z3086⟩⟩,⟨⟨Z970,(R Z4322 u91 91),Z7492,Z970⟩,⟨(R Z1760 u106 106),Z5337,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2560,Z6062,Z2560,Z2560⟩,⟨Z3359,Z6731,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3470,Z6884,(R u65 Z25 65)⟩,⟨(R u68 Z1016 68),(R Z4368 u91 91),Z7579,(R u68 Z1016 68)⟩,⟨Z1816,(R (R Z5383 u48 48) u112 112),Z1816,Z1816⟩,⟨Z2639,Z6114,Z2639,Z2639⟩⟩,⟨⟨(R Z249 u14 14),Z3651,Z7001,(R Z249 u14 14)⟩,⟨Z1325,(R (R (R Z4563 u48 48) u106 106) u112 112),Z7824,Z1325⟩,⟨Z1971,Z5530,Z1971,Z1971⟩,⟨(R u53 Z2758 53),Z6296,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z3839,(R Z7179 u77 77),(R (R Z540 u79 79) u91 91)⟩,⟨Z1484,(R Z5075 u86 86),Z1484,Z1484⟩,⟨Z2147,(R (R Z5692 u48 48) u112 112),Z2147,Z2147⟩,⟨(R u57 Z2947 57),Z6456,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 Z725 15),(R Z4204 u87 87),(R Z7333 u77 77),(R u15 Z725 15)⟩,⟨Z1620,(R Z5232 u87 87),Z1620,Z1620⟩,⟨(R Z2344 u77 77),Z5862,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6590,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3527,Z6908,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1098,Z4416,Z7633,Z1098⟩,⟨(R u68 Z1854 68),Z5417,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2689 u56 56),Z6160,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u4 Z335 4),Z3712,Z7038,(R u4 Z335 4)⟩,⟨Z1348,Z4628,Z1348,Z1348⟩,⟨Z2002,Z5564,Z2002,Z2002⟩,⟨(R u53 Z2820 53),Z6328,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3879,Z7199,(R u68 Z574 68)⟩,⟨Z1518,(R (R (R Z5108 u48 48) u86 86) u112 112),Z1518,Z1518⟩,⟨Z2216,Z5738,Z2216,Z2216⟩,⟨(R Z2998 u106 106),Z6497,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z864,(R Z4250 u87 87),(R Z7392 u77 77),Z864⟩,⟨Z1646,(R (R Z5269 u87 87) u106 106),Z1646,Z1646⟩,⟨Z2413,Z5989,Z2413,Z2413⟩,⟨Z3256,Z6636,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3570,(R Z6929 u77 77),(R u4 Z155 4)⟩,⟨Z1193,Z4460,Z7699,Z1193⟩,⟨(R u117 Z1905 117),(R Z5452 u91 91),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 Z2709 120),Z6197,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u68 Z373 68),Z3737,(R Z7064 u77 77),(R u68 Z373 68)⟩,⟨Z1401,(R (R Z4669 u48 48) u112 112),Z1401,Z1401⟩,⟨Z2028,Z5600,Z2028,Z2028⟩,⟨(R u120 Z2908 120),Z6372,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4124 u86 86) u87 87),Z7244,(R u78 Z691 78)⟩,⟨Z1557,(R (R Z5156 u86 86) u106 106),Z1557,Z1557⟩,⟨Z2237,(R Z5787 u106 106),Z2237,Z2237⟩,⟨(R u121 Z3037 121),Z6526,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z924,Z4290,Z7454,Z924⟩,⟨Z1706,(R (R Z5317 u91 91) u106 106),Z1706,Z1706⟩,⟨(R (R Z2451 u79 79) u112 112),(R Z6038 u77 77),(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3323,Z6681,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3613,Z6951,(R u68 Z171 68)⟩,⟨(R u121 Z1279 121),Z4510,Z7771,(R u121 Z1279 121)⟩,⟨Z1942,(R Z5496 u91 91),Z1942,Z1942⟩,⟨(R u117 Z2737 117),(R Z6236 u77 77),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z440,Z3792,Z7126,Z440⟩,⟨(R Z1442 u91 91),Z4708,(R Z1442 u91 91),(R Z1442 u91 91)⟩,⟨Z2083,Z5645,Z2083,Z2083⟩,⟨(R u121 Z2931 121),Z6418,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u15 Z709 15),(R (R (R Z4164 u48 48) u86 86) u112 112),Z7284,(R u15 Z709 15)⟩,⟨(R u15 Z1573 15),(R Z5194 u87 87),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R (R Z2291 u106 106) u112 112),Z5826,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨Z3093,Z6552,Z3093,Z3093⟩⟩,⟨⟨(R u4 Z980 4),(R Z4334 u91 91),Z7512,(R u4 Z980 4)⟩,⟨(R Z1764 u106 106),(R Z5342 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2585,Z6072,Z2585,Z2585⟩,⟨Z3376,Z6779,Z3376,Z3376⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41600 ok41600)
