import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s23975 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3408231) (lf 155659) (lf 155659)) (node (lf 1466515) (lf 9298194960918998990938) (lf 1466515) (lf 1466515)) (node (lf 8855446076609906966728) (lf 8191246171619522560036) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 8523735143)) (node (node (lf 3288473613) (lf 125356405981236) (lf 3288473613) (lf 3288473613)) (node (lf 94905178124558541550600218) (lf 1022435873407041568) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 136904298930377) (lf 8121131061)) (node (node (lf 14563942553) (lf 123156980039726) (lf 14563942553) (lf 14563942553)) (node (lf 125907840311491) (lf 124809469722718) (lf 125907840311491) (lf 125907840311491)) (lf 53332287299617) (lf 1139548161054572732)) (node (node (lf 12416524453) (lf 8043618181331607306286) (lf 12416524453) (lf 12416524453)) (node (lf 12249124497688531337228) (lf 108861583835156) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 66528037642313) (lf 3424565))) (node (node (node (lf 1188989886728962064) (lf 3473779) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 101716973625493) (lf 9372081023002843512934) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973368901) (lf 103365904662576) (lf 5973368901) (lf 5973368901)) (lf 9372026984762097385646)) (node (node (lf 1204243) (lf 125358016593996) (lf 1204243) (lf 1204243)) (node (lf 8389107771) (lf 15235055652) (lf 8389107771) (lf 8389107771)) (lf 122610379350227) (lf 8121147495)) (node (node (lf 158331889188880) (lf 126456320278586) (lf 158331889188880) (lf 158331889188880)) (node (lf 127008023109831) (lf 6493974566855176880140) (lf 127008023109831) (lf 127008023109831)) (lf 1013431976446263456) (lf 3162371)) (node (node (lf 4093992973) (lf 9371981916323250487348) (lf 4093992973) (lf 4093992973)) (node (lf 1695823) (lf 8191246163922941165590) (lf 1695823) (lf 1695823)) (lf 8855486620552901755048) (lf 3227973))) (node (node (node (lf 11476770955) (lf 3539325) (lf 11476770955) (lf 11476770955)) (node (lf 12013854871) (lf 124809334865934) (lf 12013854871) (lf 12013854871)) (node (lf 103367511405016791359471638) (lf 8191210153817619808312) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 8892402629997261095088)) (node (node (lf 1243022086067363858) (lf 125358687682646) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 12819325103) (lf 11812167728) (lf 12819325103) (lf 12819325103)) (lf 138553499295948) (lf 66527500640313)) (node (node (lf 125355601207458) (lf 136353267253326) (lf 125355601207458) (lf 125355601207458)) (node (lf 7047159881) (lf 114358605185036) (lf 7047159881) (lf 7047159881)) (lf 134705812644037) (lf 3326223)) (node (node (lf 97318524510351) (lf 9371873843126332932172) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092566125297862) (lf 90170691190816) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1941707) (lf 3260753))) (node (node (node (lf 9961593105863934074890) (lf 1867876) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 16711622837) (lf 1022435872735952918) (lf 16711622837) (lf 16711622837)) (node (lf 9076798002144061472918) (lf 114362497499206) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2007251)) (node (node (lf 2214797335) (lf 136354743648356) (lf 2214797335) (lf 2214797335)) (node (lf 104466222547104) (lf 1022425980218163268) (lf 104466222547104) (lf 104466222547104)) (lf 140202833862875) (lf 1040507)) (node (node (lf 1384489) (lf 136354475212896) (lf 1384489) (lf 1384489)) (node (lf 13893214411) (lf 122055320911886) (lf 13893214411) (lf 13893214411)) (lf 128108608413863) (lf 3178785)) (node (node (lf 7583703081) (lf 9150548944137946316878) (lf 7583703081) (lf 7583703081)) (node (lf 101553901350691461298454544) (lf 14765260832) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 8389501029) (lf 3539291)))) (node (node (node (node (lf 548899) (lf 3391851) (lf 548899) (lf 548899)) (node (lf 31339638579221) (lf 8855464099248444571744) (lf 31339638579221) (lf 31339638579221)) (node (lf 8855446076609906933904) (lf 122056797306916) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 8523735087)) (node (node (lf 5436219409) (lf 112162668904506) (lf 5436219409) (lf 5436219409)) (node (lf 105016045559963) (lf 15235022880) (lf 105016045559963) (lf 105016045559963)) (lf 1117015867454570648) (lf 958565)) (node (node (lf 1270046982567772170) (lf 139649654702126) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 125358017388738) (lf 1044959923018727518) (lf 125358017388738) (lf 125358017388738)) (lf 123710025212121) (lf 69826975096895)) (node (node (lf 15637881001) (lf 8486529190285791756334) (lf 15637881001) (lf 15637881001)) (node (lf 114912724033677) (lf 127553281785876) (lf 114912724033677) (lf 114912724033677)) (lf 136905372803303) (lf 3227961))) (node (node (node (lf 1384601) (lf 3375481) (lf 1384601) (lf 1384601)) (node (lf 6936804533563976614036) (lf 1022407284762116108) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1531287650886631492) (lf 107763951239216) (lf 1531287650886631492) (lf 1531287650886631492)) (lf 13577312605488510992464)) (node (node (lf 1812127763) (lf 138552156323916) (lf 1812127763) (lf 1812127763)) (node (lf 139100906021045) (lf 1022435873809694758) (lf 139100906021045) (lf 139100906021045)) (lf 9224371956933029675162) (lf 7986798679)) (node (node (lf 15100813465) (lf 123158993305676) (lf 15100813465) (lf 15100813465)) (node (lf 1035945575865450695) (lf 8191093036038052151308) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 843875) (lf 3178761)) (node (node (lf 4093943821) (lf 8043699252721969889338) (lf 4093943821) (lf 4093943821)) (node (lf 52232104534087) (lf 122055857782806) (lf 52232104534087) (lf 52232104534087)) (lf 909421) (lf 3260743))) (node (node (node (lf 13624270987) (lf 3441023) (lf 13624270987) (lf 13624270987)) (node (lf 1107989974287270038) (lf 1022405086275698708) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 135804653084887) (lf 14765457464) (lf 135804653084887) (lf 135804653084887)) (lf 974965)) (node (node (lf 12080816274) (lf 138552827412566) (lf 12080816274) (lf 12080816274)) (node (lf 12819341489) (lf 1022439173552586808) (lf 12819341489) (lf 12819341489)) (lf 69825498701915) (lf 13872496542763149099064)) (node (node (lf 1368103) (lf 125358687682646) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 127552744914956) (lf 15638012103) (lf 15638012103)) (lf 9003074085041039229092) (lf 3277077)) (node (node (lf 105015240155279) (lf 8412697194487219961932) (lf 105015240155279) (lf 105015240155279)) (node (lf 8781650092566125265038) (lf 7305703374689027883040) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1958091) (lf 3424597))) (node (node (node (lf 113811198697611) (lf 2064508) (lf 113811198697611) (lf 113811198697611)) (node (lf 16711622825) (lf 1022420479841370138) (lf 16711622825) (lf 16711622825)) (node (lf 8120901719) (lf 999920077514719312) (lf 8120901719) (lf 8120901719)) (lf 2023635)) (node (node (lf 3825410069) (lf 136354877866086) (lf 3825410069) (lf 3825410069)) (node (lf 4765294659) (lf 124809335324742) (lf 4765294659) (lf 4765294659)) (lf 122610245099727) (lf 2089211)) (node (node (lf 7046766631) (lf 136354743648356) (lf 7046766631) (lf 7046766631)) (node (lf 13893198019) (lf 8191029990041315360788) (lf 13893198019) (lf 13893198019)) (lf 9076870067985174806694) (lf 3326241)) (node (node (lf 16174686383) (lf 9298140911126400680014) (lf 16174686383) (lf 16174686383)) (node (lf 114912858316945) (lf 8191147092427720228900) (lf 114912858316945) (lf 114912858316945)) (lf 1024109) (lf 3375457)))) (node (node (node (node (lf 1597579) (lf 3375473) (lf 1597579) (lf 1597579)) (node (lf 33538661720085) (lf 9298194966416557129828) (lf 33538661720085) (lf 33538661720085)) (node (lf 745555) (lf 8191183122324250886182) (lf 745555) (lf 745555)) (lf 16175194319)) (node (node (lf 14026940559) (lf 123157785346106) (lf 14026940559) (lf 14026940559)) (node (lf 9224227824150620029098) (lf 1022418281489170468) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1794139) (lf 16712114405)) (node (node (lf 120409073868947) (lf 125356405981236) (lf 120409073868947) (lf 120409073868947)) (node (lf 12027664488512367419458) (lf 6493893502061884063756) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 123710025179297) (lf 14093884496544902398014)) (node (node (lf 11745452195) (lf 9371783757939645825076) (lf 11745452195) (lf 11745452195)) (node (lf 121509793800333) (lf 87970996813846) (lf 121509793800333) (lf 121509793800333)) (lf 136905372803301) (lf 3391803))) (node (node (node (lf 1138699) (lf 3187075) (lf 1138699) (lf 1138699)) (node (lf 9002857884217955877012) (lf 1022431474018287628) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106587207) (lf 990906279042613296) (lf 48934106587207) (lf 48934106587207)) (lf 13577312605488242360368)) (node (node (lf 14161191059) (lf 123159127523406) (lf 14161191059) (lf 14161191059)) (node (lf 69823216705583) (lf 1022418282294476848) (lf 69823216705583) (lf 69823216705583)) (lf 123709890977997) (lf 2040055)) (node (node (lf 11208532131) (lf 138552156323916) (lf 11208532131) (lf 11208532131)) (node (lf 5436416071) (lf 7674638245168773726220) (lf 5436416071) (lf 5436416071)) (lf 1859747) (lf 3293449)) (node (node (lf 1433647) (lf 9371972912422530613306) (lf 1433647) (lf 1433647)) (node (lf 122609573945543) (lf 8191093043734633545754) (lf 122609573945543) (lf 122609573945543)) (lf 909355) (lf 3457357))) (node (node (node (lf 1207006482650996746) (lf 1425454) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 1515577) (lf 1022420479438716948) (lf 1515577) (lf 1515577)) (node (lf 135804250415255) (lf 107764756545596) (lf 135804250415255) (lf 135804250415255)) (lf 974931)) (node (node (lf 1252047977019793426) (lf 131956025983066) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 12819243169) (lf 1022424880169648188) (lf 12819243169) (lf 12819243169)) (lf 52232909938767) (lf 136905641107641)) (node (node (lf 1324114368627277863) (lf 139652339056726) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 14564335817) (lf 7674566188674247294990) (lf 14564335817) (lf 14564335817)) (lf 1892455) (lf 3211543)) (node (node (lf 7010555477762724118670) (lf 8486511192379956658252) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843434573) (lf 101165807632416) (lf 62127843434573) (lf 62127843434573)) (lf 2056395) (lf 3473751))) (node (node (node (lf 113261375783055) (lf 125356003328046) (lf 113261375783055) (lf 113261375783055)) (node (lf 16711622809) (lf 1022407286104293408) (lf 16711622809) (lf 16711622809)) (node (lf 8120901705) (lf 14765719640) (lf 8120901705) (lf 8120901705)) (lf 1859795)) (node (node (lf 10268893333) (lf 138554572243056) (lf 10268893333) (lf 10268893333)) (node (lf 13624729795) (lf 1022435876628267088) (lf 13624729795) (lf 13624729795)) (lf 1008928926708973774) (lf 14020088513050675347516)) (node (node (lf 3825606697) (lf 138553901154406) (lf 3825606697) (lf 3825606697)) (node (lf 1679437) (lf 8191075026037589147668) (lf 1679437) (lf 1679437)) (lf 66528037642343) (lf 3260711)) (node (node (lf 1466419) (lf 9298194954321929224270) (lf 1466419) (lf 1466419)) (node (lf 123709085573265) (lf 7231970443788607258660) (lf 123709085573265) (lf 123709085573265)) (lf 16175177933) (lf 3514795)))) (node (node (node (node (lf 106663500726410) (lf 3482023) (lf 106663500726410) (lf 106663500726410)) (node (lf 101716973740181) (lf 9372081021903331885156) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134419) (lf 8191246172719034187814) (lf 14430134419) (lf 14430134419)) (lf 16040911023)) (node (node (lf 11879587985) (lf 113263388508236) (lf 11879587985) (lf 11879587985)) (node (lf 9224227823600260169882) (lf 1022431475628900388) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 12765696389844703002650) (lf 16443547829)) (node (node (lf 119859250946194) (lf 112162668904506) (lf 119859250946194) (lf 119859250946194)) (node (lf 118211393167559) (lf 81373255860236) (lf 118211393167559) (lf 118211393167559)) (lf 123709622460577) (lf 1148555360443678942)) (node (node (lf 12550758539) (lf 8486529193584326639668) (lf 12550758539) (lf 12550758539)) (node (lf 8707800064226900869260) (lf 101165136543766) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 136905372803273) (lf 3309887))) (node (node (node (lf 2885902347) (lf 3416479) (lf 2885902347) (lf 2885902347)) (node (lf 12416508055) (lf 1022405085873045518) (lf 12416508055) (lf 12416508055)) (node (lf 52232641470535) (lf 1044956071641022512) (lf 52232641470535) (lf 52232641470535)) (lf 132507057856721)) (node (node (lf 12013756563) (lf 136353267253326) (lf 12013756563) (lf 12013756563)) (node (lf 17114325179) (lf 124809335144496) (lf 17114325179) (lf 17114325179)) (lf 1135030266232520908) (lf 16577781975)) (node (node (lf 1351717) (lf 123159127523406) (lf 1351717) (lf 1351717)) (node (lf 5973286981) (lf 103363488743436) (lf 5973286981) (lf 5973286981)) (lf 107598678076773038304280644) (lf 3162383)) (node (node (lf 34637770711055) (lf 8486430127586663841868) (lf 34637770711055) (lf 34637770711055)) (node (lf 122609573945487) (lf 14765211674) (lf 122609573945487) (lf 122609573945487)) (lf 109412288176133264657432618) (lf 3457359))) (node (node (node (lf 13691363466) (lf 1687630) (lf 13691363466) (lf 13691363466)) (node (lf 1405189058262892568) (lf 15234924564) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 9076798002144061571270) (lf 999920076709412932) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 111830139851395718072385586)) (node (node (lf 14429642899) (lf 131956428636256) (lf 14429642899) (lf 14429642899)) (node (lf 12416589985) (lf 1044959920737026108) (lf 12416589985) (lf 12416589985)) (lf 12913153249393756520526) (lf 1121531563521802424)) (node (node (lf 127005338427555) (lf 131956025983066) (lf 127005338427555) (lf 127005338427555)) (node (lf 5302231115) (lf 108861181181966) (lf 5302231115) (lf 5302231115)) (lf 108203214782563297027211302) (lf 3326231)) (node (node (lf 8781505959233624260750) (lf 9298194953222417596492) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192781) (lf 8560181050895361425440) (lf 62128917192781) (lf 62128917192781)) (lf 7584194661) (lf 3391835))) (node (node (node (lf 2214731791) (lf 113261777895476) (lf 2214731791) (lf 2214731791)) (node (lf 33539064487963) (lf 1022421579755667488) (lf 33539064487963) (lf 33539064487963)) (node (lf 136904298930391) (lf 127558247841886) (lf 136904298930391) (lf 136904298930391)) (lf 2007157)) (node (node (lf 10805780629) (lf 139654889193596) (lf 10805780629) (lf 10805780629)) (node (lf 6778560579) (lf 124809335472216) (lf 6778560579) (lf 6778560579)) (lf 1843297) (lf 139104664395965)) (node (node (lf 11879653543) (lf 8043591159733843034158) (lf 11879653543) (lf 11879653543)) (node (lf 59928820162573) (lf 96766955749396) (lf 59928820162573) (lf 59928820162573)) (lf 66528037642341) (lf 3457325)) (node (node (lf 12550840499) (lf 9150566962934502342742) (lf 12550840499) (lf 12550840499)) (node (lf 123709085556881) (lf 7674728330355460833316) (lf 123709085556881) (lf 123709085556881)) (lf 7584211047) (lf 3457381))))) (node (node (node (node (node (lf 286731) (lf 3424615) (lf 286731) (lf 286731)) (node (lf 12550824099) (lf 9298239996915272777818) (lf 12550824099) (lf 12550824099)) (node (lf 8265082710607389065360) (lf 8191291207615796346916) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 7449927759)) (node (node (lf 5435957261) (lf 126455917625396) (lf 5435957261) (lf 5435957261)) (node (lf 94905178115550791936065562) (lf 124809335013408) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 136904298930329) (lf 8389566565)) (node (node (lf 14564139161) (lf 125356003328046) (lf 14564139161) (lf 14564139161)) (node (lf 112163609419970) (lf 1802339) (lf 112163609419970) (lf 112163609419970)) (lf 1585320401457315920) (lf 1139548160517701820)) (node (node (lf 15637749925) (lf 7896134300734210031662) (lf 15637749925) (lf 15637749925)) (node (lf 121510062301387) (lf 114359142055956) (lf 121510062301387) (lf 121510062301387)) (lf 66528037642281) (lf 3473717))) (node (node (node (lf 1253521) (lf 3506547) (lf 1253521) (lf 1253521)) (node (lf 134702591025301) (lf 9372081032898448162936) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973368853) (lf 104465416306736) (lf 5973368853) (lf 5973368853)) (lf 1974385)) (node (node (lf 1543675923) (lf 126457528238156) (lf 1543675923) (lf 1543675923)) (node (lf 8389107765) (lf 1022420480646676518) (lf 8389107765) (lf 8389107765)) (lf 122610379350171) (lf 8121147479)) (node (node (lf 1297089471455625232) (lf 138550948364346) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 963883583378350274) (lf 7674566187574735667212) (lf 963883583378350274) (lf 963883583378350274)) (lf 1013430876934635680) (lf 3416479)) (node (node (lf 4094042149) (lf 9372062981116543303732) (lf 4094042149) (lf 4094042149)) (node (lf 52232238784583) (lf 108861718052886) (lf 52232238784583) (lf 52232238784583)) (lf 9150634525732254580904) (lf 3342661))) (node (node (node (lf 13624254603) (lf 3359103) (lf 13624254603) (lf 13624254603)) (node (lf 12819161239) (lf 1044959917650018318) (lf 12819161239) (lf 12819161239)) (node (lf 122610110882003) (lf 8191237175415384080440) (lf 122610110882003) (lf 122610110882003)) (lf 1085498367919390896)) (node (node (lf 98966248267922) (lf 126458199326806) (lf 98966248267922) (lf 98966248267922)) (node (lf 17114325179) (lf 16845766704) (lf 17114325179) (lf 17114325179)) (lf 1826911) (lf 13872496543863466164312)) (node (node (lf 1026919682362613922) (lf 138552290541646) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 13490512069) (lf 999920072951316492) (lf 13490512069) (lf 13490512069)) (lf 128108474179749) (lf 3178773)) (node (node (lf 105015240155303) (lf 8412679180088710447180) (lf 105015240155303) (lf 105015240155303)) (node (lf 8191291231262545068174) (lf 8191102054232423186464) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1941675) (lf 3342673))) (node (node (node (lf 96216999387275) (lf 1884262) (lf 96216999387275) (lf 96216999387275)) (node (lf 1515689) (lf 124809334931478) (lf 1515689) (lf 1515689)) (node (lf 9076798001593970114710) (lf 14765572166) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2007219)) (node (node (lf 3825410071) (lf 138553766936676) (lf 3825410071) (lf 3825410071)) (node (lf 104465954111648) (lf 15235317828) (lf 104465954111648) (lf 104465954111648)) (lf 123710025162959) (lf 1007707)) (node (node (lf 2751782949) (lf 139653010145376) (lf 2751782949) (lf 2751782949)) (node (lf 13758980291) (lf 127552879132686) (lf 13758980291) (lf 13758980291)) (lf 131407143297191) (lf 3211553)) (node (node (lf 7583703057) (lf 8412697195586731589710) (lf 7583703057) (lf 7583703057)) (node (lf 101553901350691461164236816) (lf 122056528871456) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 7315693645) (lf 3277151)))) (node (node (node (node (lf 1161964990027153418) (lf 3457387) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 33538930286629) (lf 8855473106447699329120) (lf 33538930286629) (lf 33538930286629)) (node (lf 8855446076609772716176) (lf 127554355527716) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 7449731119)) (node (node (lf 9731956877) (lf 113262180548666) (lf 9731956877) (lf 9731956877)) (node (lf 103916399648923) (lf 16845635616) (lf 103916399648923) (lf 103916399648923)) (lf 1117012018962432152) (lf 7852564533)) (node (node (lf 1270064574753816586) (lf 102266661453876) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 125358017413317) (lf 15235530846) (lf 125358017413317) (lf 125358017413317)) (lf 123710025212113) (lf 69826438225983)) (node (node (lf 385067) (lf 8855464071760653877294) (lf 385067) (lf 385067)) (node (lf 130306960662733) (lf 84672461881366) (lf 130306960662733) (lf 130306960662733)) (lf 132506789404873) (lf 3277113))) (node (node (node (lf 1646745) (lf 3408249) (lf 1646745) (lf 1646745)) (node (lf 9002857885867424759972) (lf 1022408384273760268) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1531287650886631444) (lf 8191246178216592326704) (lf 1531287650886631444) (lf 1531287650886631444)) (lf 13577312605488510992432)) (node (node (lf 10134659219) (lf 139651667968076) (lf 10134659219) (lf 10134659219)) (node (lf 16980091061) (lf 124809335062566) (lf 16980091061) (lf 16980091061)) (lf 9224371956933029609626) (lf 17114800375)) (node (node (lf 15100813457) (lf 125358016593996) (lf 15100813457) (lf 15100813457)) (node (lf 1035945575865442498) (lf 90169349013516) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 1876195) (lf 3211529)) (node (node (lf 11068532865974057386020) (lf 8265060181606887161914) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 52232104501263) (lf 127553416003606) (lf 52232104501263) (lf 52232104501263)) (lf 893003) (lf 3293511))) (node (node (node (lf 11476885643) (lf 3473791) (lf 11476885643) (lf 11476885643)) (node (lf 1107986675349635222) (lf 1022407285298987028) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 122610110881943) (lf 122058139484216) (lf 122610110881943) (lf 122610110881943)) (lf 958547)) (node (node (lf 12080840853) (lf 139652339056726) (lf 12080840853) (lf 12080840853)) (node (lf 12819341473) (lf 1044959920468590648) (lf 12819341473) (lf 12819341473)) (lf 53332690001999) (lf 136905775456473)) (node (node (lf 56628003282983) (lf 126458199326806) (lf 56628003282983) (lf 56628003282983)) (node (lf 14027399365) (lf 82472901722126) (lf 14027399365) (lf 14027399365)) (lf 8707908163813707907236) (lf 3293461)) (node (node (lf 131403519221903) (lf 8486484170782192386124) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781650092016033906830) (lf 7674638256163890004000) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1958059) (lf 3473749))) (node (node (node (lf 95667176464522) (lf 2080894) (lf 95667176464522) (lf 95667176464522)) (node (lf 12416622761) (lf 1044959918455324698) (lf 12416622761) (lf 12416622761)) (node (lf 66526963769431) (lf 14765654096) (lf 66526963769431) (lf 66526963769431)) (lf 2023603)) (node (node (lf 5972893717) (lf 138553901154406) (lf 5972893717) (lf 5972893717)) (node (lf 13356277955) (lf 1022439174492110918) (lf 13356277955) (lf 13356277955)) (lf 140202699612375) (lf 2056411)) (node (node (lf 3288670245) (lf 138553766936676) (lf 3288670245) (lf 3288670245)) (node (lf 14698537163) (lf 82473304375316) (lf 14698537163) (lf 14698537163)) (lf 1908841) (lf 3195173)) (node (node (lf 16174686377) (lf 8412724217184495861838) (lf 16174686377) (lf 16174686377)) (node (lf 123709085573321) (lf 96768029491236) (lf 123709085573321) (lf 123709085573321)) (lf 893005) (lf 3408225)))) (node (node (node (node (lf 1335443) (lf 3408241) (lf 1335443) (lf 1335443)) (node (lf 93091568025198314593337380) (lf 9371981942711529554020) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107619411) (lf 101166210285606) (lf 6107619411) (lf 6107619411)) (lf 16175194287)) (node (node (lf 10805715085) (lf 125356808634426) (lf 10805715085) (lf 10805715085)) (node (lf 9224227824150620029082) (lf 1022420480512458788) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 52232909905995) (lf 16712114357)) (node (node (lf 120409073868939) (lf 131953475846196) (lf 120409073868939) (lf 120409073868939)) (node (lf 12027736546106405347394) (lf 7674485122781442850828) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 123709890961617) (lf 14093884496544365527102)) (node (node (lf 12550791339) (lf 8412697181293080428596) (lf 12550791339) (lf 12550791339)) (node (lf 130306960629901) (lf 8191147084731138834454) (lf 130306960629901) (lf 130306960629901)) (lf 132506789388489) (lf 3440955))) (node (node (node (lf 1006739467) (lf 3219847) (lf 1006739467) (lf 1006739467)) (node (lf 9002857885867424645268) (lf 1044959917515800588) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232775721031) (lf 8191291214212866113584) (lf 52232775721031) (lf 52232775721031)) (lf 13577312604388730732592)) (node (node (lf 10403111059) (lf 125358150811726) (lf 10403111059) (lf 10403111059)) (node (lf 174826577149998) (lf 1022424879364341808) (lf 174826577149998) (lf 174826577149998)) (lf 139103322218715) (lf 17114783975)) (node (node (lf 11476967587) (lf 139651667968076) (lf 11476967587) (lf 11476967587)) (node (lf 5973286983) (lf 8191147079233580695564) (lf 5973286983) (lf 5973286983)) (lf 1876069) (lf 3326217)) (node (node (lf 26941189349415) (lf 9372062984415078187066) (lf 26941189349415) (lf 26941189349415)) (node (lf 131405666967751) (lf 8191147086930162090010) (lf 131405666967751) (lf 131405666967751)) (lf 811083) (lf 3490125))) (node (node (node (lf 112709673787531) (lf 1474612) (lf 112709673787531) (lf 112709673787531)) (node (lf 66524279119913) (lf 1022435872601735188) (lf 66524279119913) (lf 66524279119913)) (node (lf 122609976631495) (lf 114361826410556) (lf 122609976631495) (lf 122609976631495)) (lf 974899)) (node (node (lf 152837887819799) (lf 136354072559706) (lf 152837887819799) (lf 152837887819799)) (node (lf 12685090993) (lf 1022425979681292348) (lf 12685090993) (lf 12685090993)) (lf 69825364451415) (lf 136904835801273)) (node (node (lf 11745435815) (lf 123159932829786) (lf 11745435815) (lf 11745435815)) (node (lf 15638077641) (lf 87970459942926) (lf 15638077641) (lf 15638077641)) (lf 57731273252903) (lf 3227927)) (node (node (lf 8781505959783715651750) (lf 8855446073854818779212) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843434569) (lf 7305793446681575456800) (lf 62127843434569) (lf 62127843434569)) (lf 1663147) (lf 3178841))) (node (node (node (lf 113261375774858) (lf 138550143057966) (lf 113261375774858) (lf 113261375774858)) (node (lf 1531963) (lf 1022408385615937568) (lf 1531963) (lf 1531963)) (node (lf 8120901657) (lf 122060286967896) (lf 8120901657) (lf 8120901657)) (lf 1859763)) (node (node (lf 10805780631) (lf 139654083887216) (lf 10805780631) (lf 10805780631)) (node (lf 14161600707) (lf 124809335406672) (lf 14161600707) (lf 14161600707)) (lf 1144037465621479638) (lf 1711436586065756220)) (node (node (lf 7046832169) (lf 136355548954736) (lf 7046832169) (lf 7046832169)) (node (lf 44535388921869) (lf 87970862596116) (lf 44535388921869) (lf 44535388921869)) (lf 62129454243913) (lf 3309863)) (node (node (lf 3959857203) (lf 9298239990318203011150) (lf 3959857203) (lf 3959857203)) (node (lf 132505178595473) (lf 8560136017098110894116) (lf 132505178595473) (lf 132505178595473)) (lf 16980484325) (lf 3375461)))) (node (node (node (node (lf 204817) (lf 3359091) (lf 204817) (lf 204817)) (node (lf 103915996995749) (lf 9298240003512342544486) (lf 103915996995749) (lf 103915996995749)) (node (lf 14698569923) (lf 114360350015526) (lf 14698569923) (lf 14698569923)) (lf 17114718415)) (node (node (lf 14027071633) (lf 117661435084876) (lf 14027071633) (lf 14027071633)) (node (lf 1548349) (lf 124809335046180) (lf 1548349) (lf 1548349)) (lf 12765696389844702937114) (lf 1135043461982748852)) (node (node (lf 119859250946186) (lf 113262180548666) (lf 119859250946186) (lf 119859250946186)) (node (lf 118211393151171) (lf 82472767504396) (lf 118211393151171) (lf 118211393151171)) (lf 1013431976714764496) (lf 1148555360443678910)) (node (node (lf 837765199679471754) (lf 8855464075059188760628) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8707854109071898132620) (lf 8191210135125922136086) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 136905372803241) (lf 3350935))) (node (node (node (lf 5033385995) (lf 3441021) (lf 5033385995) (lf 5033385995)) (node (lf 16577405079) (lf 1022413881966198798) (lf 16577405079) (lf 16577405079)) (node (lf 52232641372183) (lf 14765391920) (lf 52232641372183) (lf 52232641372183)) (lf 132506789224625)) (node (node (lf 14161240211) (lf 138552290541646) (lf 14161240211) (lf 14161240211)) (node (lf 1564847) (lf 1044959919931719728) (lf 1564847) (lf 1564847)) (lf 123160135155916) (lf 2023655)) (node (node (lf 6778429477) (lf 125358150811726) (lf 6778429477) (lf 6778429477)) (node (lf 7047028805) (lf 107761535320076) (lf 7047028805) (lf 7047028805)) (lf 107598678076773038304280612) (lf 3211535)) (node (node (lf 91277957943850287122169894) (lf 8855365009061525962828) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131405666967695) (lf 122056126218266) (lf 131405666967695) (lf 131405666967695)) (lf 1958125) (lf 3178833))) (node (node (node (lf 13691388045) (lf 1753174) (lf 13691388045) (lf 13691388045)) (node (lf 1405189058262794264) (lf 16845537300) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 8191327264458147414166) (lf 14765555780) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2023669)) (node (node (lf 117657945956498) (lf 139653010145376) (lf 117657945956498) (lf 117657945956498)) (node (lf 855787295642878112) (lf 15235252284) (lf 855787295642878112) (lf 855787295642878112)) (lf 12913288357932668993614) (lf 1121531562716496056)) (node (node (lf 15503515811) (lf 138553095848026) (lf 15503515811) (lf 15503515811)) (node (lf 6107537483) (lf 8191291195521168441358) (lf 6107537483) (lf 6107537483)) (lf 131407277777095) (lf 3162395)) (node (node (lf 1450033) (lf 8412679181188222074958) (lf 1450033) (lf 1450033)) (node (lf 62128917192777) (lf 108862389141536) (lf 62128917192777) (lf 62128917192777)) (lf 8389533805) (lf 3440987))) (node (node (node (lf 3288473615) (lf 117659824472116) (lf 3288473615) (lf 3288473615)) (node (lf 34638576115739) (lf 1022424878290599968) (lf 34638576115739) (lf 34638576115739)) (lf 123709622509721) (lf 8389599349)) (node (node (lf 12416393365) (lf 112161863598126) (lf 12416393365) (lf 12416393365)) (node (lf 6778593349) (lf 1022439175700070488) (lf 6778593349) (lf 6778593349)) (lf 53332690018385) (lf 139104127525053)) (node (node (lf 12416524455) (lf 9371756733043346669614) (lf 12416524455) (lf 12416524455)) (node (lf 12249124497688531386436) (lf 8191183112428646236180) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 62129454227529) (lf 3522861)) (node (node (lf 12148170915) (lf 9371927891819419615318) (lf 12148170915) (lf 12148170915)) (node (lf 132505178579089) (lf 990899681167441956) (lf 132505178579089) (lf 132505178579089)) (lf 8523751535) (lf 3506533))))) (node (node (node (node (node (lf 548875) (lf 3457383) (lf 548875) (lf 548875)) (node (lf 12550824083) (lf 9372063002007264231514) (lf 12550824083) (lf 12550824083)) (node (lf 8855378520966094717072) (lf 114360215797796) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 7449927727)) (node (node (lf 3288604689) (lf 131953475846196) (lf 3288604689) (lf 3288604689)) (node (lf 94905178124557991190806554) (lf 1022439171941974048) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1117015867454570696) (lf 1024117)) (node (node (lf 1269787) (lf 126455514972206) (lf 1269787) (lf 1269787)) (node (lf 1026932878649893058) (lf 1859804) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 1585320401457315872) (lf 9335178535360133824700)) (node (node (lf 12416589993) (lf 8412643134799017001006) (lf 12416589993) (lf 12416589993)) (node (lf 121509793849541) (lf 14765162516) (lf 121509793849541) (lf 121509793849541)) (lf 132506789404901) (lf 3178809))) (node (node (node (lf 1384593) (lf 3539315) (lf 1384593) (lf 1384593)) (node (lf 103915996881045) (lf 127558583541864) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973254165) (lf 7305793455477668479024) (lf 5973254165) (lf 5973254165)) (lf 62129856913489)) (node (node (lf 1812111379) (lf 131955086458956) (lf 1812111379) (lf 1812111379)) (node (lf 12685107381) (lf 1022424878693253158) (lf 12685107381) (lf 12685107381)) (lf 122610245001371) (lf 8523800679)) (node (node (lf 1297089471455625232) (lf 113263388508236) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1035941177416278210) (lf 87970325725196) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 1859683) (lf 3514795)) (node (node (lf 3288637453) (lf 9372080995515052818484) (lf 3288637453) (lf 3288637453)) (node (lf 44535523106831) (lf 114359276273686) (lf 44535523106831) (lf 44535523106831)) (lf 9150666052579047833768) (lf 3162439))) (node (node (node (lf 10403045515) (lf 3383707) (lf 10403045515) (lf 10403045515)) (node (lf 855785096216887446) (lf 15234875406) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 119311441748119) (lf 8191246182614638837816) (lf 119311441748119) (lf 119311441748119)) (lf 1085498367650955440)) (node (node (lf 10201768082) (lf 131955757547606) (lf 10201768082) (lf 10201768082)) (node (lf 17114325167) (lf 1022420481854636088) (lf 17114325167) (lf 17114325167)) (lf 53332690034775) (lf 13872496543863466164280)) (node (node (lf 125356406513826) (lf 139651802185806) (lf 125356406513826) (lf 125356406513826)) (node (lf 14027399367) (lf 14765096972) (lf 14027399367) (lf 14027399367)) (lf 130307497435301) (lf 3195157)) (node (node (lf 97318524477583) (lf 8486466156383682871372) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781587041621250719886) (lf 91270202834976) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1958115) (lf 3375445))) (node (node (node (lf 113809185431691) (lf 1966192) (lf 113809185431691) (lf 113809185431691)) (node (lf 1515673) (lf 1044959918186889238) (lf 1515673) (lf 1515673)) (node (lf 1777753) (lf 122059079008326) (lf 1777753) (lf 1777753)) (lf 2056439)) (node (node (lf 5972893719) (lf 139653278580836) (lf 5972893719) (lf 5972893719)) (node (lf 103366442483872) (lf 1022431477910601798) (lf 103366442483872) (lf 103366442483872)) (lf 140202833862871) (lf 1007675)) (node (node (lf 3288670247) (lf 126459138850916) (lf 3288670247) (lf 3288670247)) (node (lf 14698520779) (lf 5903633724897170210836) (lf 14698520779) (lf 14698520779)) (lf 9076870068535266394310) (lf 3244321)) (node (node (lf 11879702697) (lf 8486484171881704013902) (lf 11879702697) (lf 11879702697)) (node (lf 123709085573325) (lf 127554087092256) (lf 123709085573325) (lf 123709085573325)) (lf 893029) (lf 3318163)))) (node (node (node (node (lf 1204363) (lf 3506539) (lf 1204363) (lf 1204363)) (node (lf 33538930286613) (lf 8855473108646722584676) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728595) (lf 8191147093527231856678) (lf 1728595) (lf 1728595)) (lf 16175194343)) (node (node (lf 10805715087) (lf 117660227125306) (lf 10805715087) (lf 10805715087)) (node (lf 103916399583387) (lf 1022408385884373028) (lf 103916399583387) (lf 103916399583387)) (lf 9150593986187843141784) (lf 958517)) (node (node (lf 1270064576834265106) (lf 112162266251316) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1630279) (lf 15571116136) (lf 1630279) (lf 1630279)) (lf 123710025212065) (lf 14093884496544902529118)) (node (node (lf 483371) (lf 9371972905825460846638) (lf 483371) (lf 483371)) (node (lf 121510062301325) (lf 6789122477532624715798) (lf 121510062301325) (lf 121510062301325)) (lf 132506789404841) (lf 3309881))) (node (node (node (lf 1646761) (lf 3424633) (lf 1646761) (lf 1646761)) (node (lf 9002857885867424759956) (lf 1022420478901846028) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1531287650886516756) (lf 8560181059691454447664) (lf 1531287650886516756) (lf 1531287650886516756)) (lf 111225344864161882050265136)) (node (node (lf 10403094675) (lf 117661569302606) (lf 10403094675) (lf 10403094675)) (node (lf 138551150198964) (lf 1022439172344627238) (lf 138551150198964) (lf 138551150198964)) (lf 9224362949183415074970) (lf 16712130791)) (node (node (lf 123156108083344) (lf 126457528238156) (lf 123156108083344) (lf 123156108083344)) (node (lf 1646665) (lf 7231916387398939181068) (lf 1646665) (lf 1646665)) (lf 1892579) (lf 3227913)) (node (node (lf 11068532865974057385996) (lf 8855355991966666555450) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 100949364644900102929465414) (lf 6493974574551758274586) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 909411) (lf 3342663))) (node (node (node (lf 13624369291) (lf 3506559) (lf 13624369291) (lf 13624369291)) (node (lf 1107989974287171734) (lf 1022413882368851988) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 135804250415303) (lf 127555697705016) (lf 135804250415303) (lf 135804250415303)) (lf 958515)) (node (node (lf 1237015) (lf 125358956118106) (lf 1237015) (lf 1237015)) (node (lf 12819308721) (lf 15235219512) (lf 12819308721) (lf 12819308721)) (lf 69825498701911) (lf 136905775325369)) (node (node (lf 1324083581899038754) (lf 131955757547606) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 14564270277) (lf 84671925010446) (lf 14564270277) (lf 14564270277)) (lf 9003056068993060733092) (lf 3326229)) (node (node (lf 96218744414351) (lf 8855419052257054507084) (lf 96218744414351) (lf 96218744414351)) (node (lf 1712209) (lf 96767761055776) (lf 1712209) (lf 1712209)) (lf 1859787) (lf 3490133))) (node (node (node (lf 113259362508938) (lf 98967723868206) (lf 113259362508938) (lf 113259362508938)) (node (lf 16711622837) (lf 15234973722) (lf 16711622837) (lf 16711622837)) (node (lf 6510288969) (lf 122059750096976) (lf 6510288969) (lf 6510288969)) (lf 2056419)) (node (node (lf 3825475609) (lf 139653412798566) (lf 3825475609) (lf 3825475609)) (node (lf 13624713411) (lf 1044959921408114758) (lf 13624713411) (lf 13624713411)) (lf 140202699612367) (lf 2056379)) (node (node (lf 3825541157) (lf 139653278580836) (lf 3825541157) (lf 3825541157)) (node (lf 13893197963) (lf 6493974571253223391252) (lf 13893197963) (lf 13893197963)) (lf 62129454243941) (lf 3260709)) (node (node (lf 16174686353) (lf 9371954909019137376334) (lf 16174686353) (lf 16174686353)) (node (lf 132505178595529) (lf 7231952429390097743908) (lf 132505178595529) (lf 132505178595529)) (lf 16175177957) (lf 3473761)))) (node (node (node (node (lf 1597587) (lf 3441009) (lf 1597587) (lf 1597587)) (node (lf 93091568025196665124454420) (lf 9298276031209849946212) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14698602707) (lf 8191210143922015158310) (lf 14698602707) (lf 14698602707)) (lf 17114718439)) (node (node (lf 11879456909) (lf 131953878499386) (lf 11879456909) (lf 11879456909)) (node (lf 9224227824150619963546) (lf 1022421580024102948) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 52232909840411) (lf 16980549861)) (node (node (lf 102264984453258) (lf 138550545711156) (lf 102264984453258) (lf 102264984453258)) (node (lf 12027736550504451858498) (lf 78074720927756) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 123709890961569) (lf 115457101795695841518534718)) (node (node (lf 11745452171) (lf 8855419039062914973748) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898132676) (lf 96767089967126) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 136904835899593) (lf 3473723))) (node (node (node (lf 1812045835) (lf 3375485) (lf 1812045835) (lf 1812045835)) (node (lf 12416606359) (lf 15234859020) (lf 12416606359) (lf 12416606359)) (node (lf 52232775720983) (lf 114361021104176) (lf 52232775720983) (lf 52232775720983)) (lf 132507192074449)) (node (node (lf 12013723795) (lf 126457662455886) (lf 12013723795) (lf 12013723795)) (node (lf 1564859) (lf 1022431476434206768) (lf 1564859) (lf 1564859)) (lf 139103053766861) (lf 17114783959)) (node (node (lf 12013838499) (lf 117661569302606) (lf 12013838499) (lf 12013838499)) (node (lf 7047028807) (lf 96766418878476) (lf 7047028807) (lf 7047028807)) (lf 57731139018789) (lf 3195149)) (node (node (lf 26941189316623) (lf 9372080998813587701818) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858267791) (lf 96767358402586) (lf 114912858267791) (lf 114912858267791)) (lf 811051) (lf 3408207))) (node (node (node (lf 9664831626) (lf 1523770) (lf 9664831626) (lf 9664831626)) (node (lf 66524279119897) (lf 1022439171136667668) (lf 66524279119897) (lf 66524279119897)) (node (lf 135804653068487) (lf 108864805060676) (lf 135804653068487) (lf 135804653068487)) (lf 811059)) (node (node (lf 118207768879251) (lf 139652607492186) (lf 118207768879251) (lf 118207768879251)) (node (lf 12685090977) (lf 1022431477239513148) (lf 12685090977) (lf 12685090977)) (lf 69825364451407) (lf 1121531563521933528)) (node (node (lf 15503532199) (lf 125358956118106) (lf 15503532199) (lf 15503532199)) (node (lf 15638143177) (lf 7674638246268285353998) (lf 15638143177) (lf 15638143177)) (lf 108203214782563847118798918) (lf 3277079)) (node (node (lf 8781505959783715651726) (lf 9371954907919625748556) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62128917192783) (lf 8560172043696106668064) (lf 62128917192783) (lf 62128917192783)) (lf 9224444023323630321834) (lf 3227993))) (node (node (node (lf 1187857) (lf 102266661453876) (lf 1187857) (lf 1187857)) (node (lf 34638710399027) (lf 1022413883174158368) (lf 34638710399027) (lf 34638710399027)) (node (lf 103972048137830297584074776) (lf 14899970142) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 1728691)) (node (node (lf 12416393367) (lf 138555109113976) (lf 12416393367) (lf 12416393367)) (node (lf 8338874188302428700867) (lf 1022439175163199568) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1144037465621479630) (lf 14020088513050675347516)) (node (node (lf 7046897705) (lf 138554572243056) (lf 7046897705) (lf 7046897705)) (node (lf 42336231399437) (lf 7231862348601457147924) (lf 42336231399437) (lf 42336231399437)) (lf 66527500755017) (lf 3375405)) (node (node (lf 3959840787) (lf 9372062995410194464846) (lf 3959840787) (lf 3959840787)) (node (lf 123709085556937) (lf 103365099356196) (lf 123709085556937) (lf 123709085556937)) (lf 15906676941) (lf 3391845)))) (node (node (node (node (lf 335889) (lf 3391859) (lf 335889) (lf 335889)) (node (lf 103916265447589) (lf 9298276032309361573990) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698569875) (lf 8191183127821809025072) (lf 14698569875) (lf 14698569875)) (lf 17114718383)) (node (node (lf 14027202705) (lf 119860458373196) (lf 14027202705) (lf 14027202705)) (node (lf 4094124085) (lf 1022439172210409508) (lf 4094124085) (lf 4094124085)) (lf 12765696388194831515674) (lf 2023543)) (node (node (lf 981886983751221386) (lf 117660227125306) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 127007486173379) (lf 6493947545257412608012) (lf 127007486173379) (lf 127007486173379)) (lf 8302034753247350751392) (lf 1148555360443547838)) (node (node (lf 3288686605) (lf 9150611980239078457396) (lf 3288686605) (lf 3288686605)) (node (lf 8707854107422429315212) (lf 8191237156723686408214) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9150666052579048063176) (lf 3547567))) (node (node (node (lf 9597722763) (lf 3473789) (lf 9597722763) (lf 9597722763)) (node (lf 12819259559) (lf 1022420479036063758) (lf 12819259559) (lf 12819259559)) (node (lf 103367511432038939215151174) (lf 122057602613296) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1085498367919587536)) (node (node (lf 7748434236364146507923) (lf 139651802185806) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2089151) (lf 11811971120) (lf 2089151) (lf 2089151)) (lf 138553499295962) (lf 2023639)) (node (node (lf 10773348927599102173218) (lf 126457662455886) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 5973352521) (lf 8191246158425383026700) (lf 5973352521) (lf 5973352521)) (lf 107598678076771388835266596) (lf 3244303)) (node (node (lf 91277957880799342247591950) (lf 9150512914241415659596) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 122609439694991) (lf 127553684439066) (lf 122609439694991) (lf 122609439694991)) (lf 1941731) (lf 3211601))) (node (node (node (lf 1215997189231337482) (lf 1785946) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 11511308765289616048152) (lf 1022405086409916438) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9076798002144061571222) (lf 122058944790596) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2056437)) (node (node (lf 1253401) (lf 126459138850916) (lf 1253401) (lf 1253401)) (node (lf 104466222612656) (lf 1022431477373730878) (lf 104466222612656) (lf 104466222612656)) (lf 123710025195735) (lf 1121530463204868280)) (node (node (lf 15503581351) (lf 139652607492186) (lf 15503581351) (lf 15503581351)) (node (lf 6107553867) (lf 114358739402766) (lf 6107553867) (lf 6107553867)) (lf 131407277777063) (lf 3195163)) (node (node (lf 7583703087) (lf 8486466157483194499150) (lf 7583703087) (lf 7583703087)) (node (lf 101553310987325458780586000) (lf 114359947362336) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 7584194637) (lf 3473755))) (node (node (node (lf 5435957263) (lf 119858847760436) (lf 5435957263) (lf 5435957263)) (node (lf 94905178124558541550665770) (lf 1022425977802244128) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 136903762043081) (lf 8121131109)) (node (node (lf 14563877013) (lf 113261375242286) (lf 14563877013) (lf 14563877013)) (node (lf 6778626117) (lf 1044959922616074328) (lf 6778626117) (lf 6778626117)) (lf 53332690018337) (lf 1139548161054703836)) (node (node (lf 15637749927) (lf 7600896323561772761134) (lf 15637749927) (lf 15637749927)) (node (lf 12249124497688531386380) (lf 101165002326036) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 66527500738633) (lf 3457327)) (node (node (lf 1532083) (lf 8486529212276024311894) (lf 1532083) (lf 1532083)) (node (lf 132506252353737) (lf 8191237164420267802660) (lf 132506252353737) (lf 132506252353737)) (lf 7584211023) (lf 3539301))))) (node (node (node (node (node (lf 286739) (lf 3359083) (lf 286739) (lf 286739)) (node (lf 1482805) (lf 8486529217773582450784) (lf 1482805) (lf 1482805)) (node (lf 8855446076609906966672) (lf 14765293604) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 8523735119)) (node (node (lf 5436088337) (lf 139650057355316) (lf 5436088337) (lf 5436088337)) (node (lf 105016045559987) (lf 1044959918857977888) (lf 105016045559987) (lf 105016045559987)) (lf 1008925627905540248) (lf 8389566517)) (node (node (lf 50031738707987) (lf 138550143057966) (lf 50031738707987) (lf 50031738707987)) (node (lf 125357748953282) (lf 2056412) (lf 125357748953282) (lf 125357748953282)) (lf 1585320401054597152) (lf 2089087)) (node (node (lf 15637815465) (lf 8412679163596036030510) (lf 15637815465) (lf 15637815465)) (node (lf 121510062301381) (lf 122055723565076) (lf 121510062301381) (lf 121510062301381)) (lf 136904835916005) (lf 3211577))) (node (node (node (lf 1646737) (lf 3252619) (lf 1646737) (lf 1646737)) (node (lf 134702859460773) (lf 1022395190134030348) (lf 134702859460773) (lf 134702859460773)) (node (lf 7852466197) (lf 8560172052492199690288) (lf 7852466197) (lf 7852466197)) (lf 62129454063665)) (node (node (lf 3422724115) (lf 136353133035596) (lf 3422724115) (lf 3422724115)) (node (lf 16980091067) (lf 1022431475763118118) (lf 16980091067) (lf 16980091067)) (lf 9224371956933029675210) (lf 8523800663)) (node (node (lf 1297089471455625232) (lf 117661435084876) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1035945575462789314) (lf 6493992581253686394892) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 827491) (lf 3383707)) (node (node (lf 4094042125) (lf 7896125300132025040954) (lf 4094042125) (lf 4094042125)) (node (lf 52232238784527) (lf 14765178902) (lf 52232238784527) (lf 52232238784527)) (lf 9150666052578913616040) (lf 3227975))) (node (node (node (lf 11476787339) (lf 3408255) (lf 11476787339) (lf 11476787339)) (node (lf 1107989974287270054) (lf 16845488142) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 122610110881991) (lf 114361557975096) (lf 122610110881991) (lf 122610110881991)) (lf 1085497268139327664)) (node (node (lf 98966248267922) (lf 136353804124246) (lf 98966248267922) (lf 98966248267922)) (node (lf 12819341497) (lf 1022421581366280248) (lf 12819341497) (lf 12819341497)) (lf 53332690034767) (lf 13872496543863466033208)) (node (node (lf 125356406538405) (lf 119861129461846) (lf 125356406538405) (lf 125356406538405)) (node (lf 14564270279) (lf 122055186694156) (lf 14564270279) (lf 14564270279)) (lf 9003074085041039229124) (lf 3227925)) (node (node (lf 131403519221927) (lf 8855401037858544992332) (lf 131403519221927) (lf 131403519221927)) (node (lf 8781650092566125297806) (lf 7231916398394055458848) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2056431) (lf 3391829))) (node (node (node (lf 113811198713999) (lf 2031736) (lf 113811198713999) (lf 113811198713999)) (node (lf 2039993) (lf 16845553686) (lf 2039993) (lf 2039993)) (node (lf 6510288983) (lf 127556637229126) (lf 6510288983) (lf 6510288983)) (lf 2023651)) (node (node (lf 2214797333) (lf 131956831289446) (lf 2214797333) (lf 2214797333)) (node (lf 1597507) (lf 1022435875957178438) (lf 1597507) (lf 1597507)) (lf 140202833862863) (lf 2072827)) (node (node (lf 3825541159) (lf 131956697071716) (lf 3825541159) (lf 3825541159)) (node (lf 13758980235) (lf 6789077440436839301140) (lf 13758980235) (lf 13758980235)) (lf 9076870068535266394278) (lf 3277089)) (node (node (lf 11879702673) (lf 9150566958536455831630) (lf 11879702673) (lf 11879702673)) (node (lf 132505178595533) (lf 8191102056431446442020) (lf 132505178595533) (lf 132505178595533)) (lf 8389501005) (lf 3342687)))) (node (node (node (node (lf 1335435) (lf 3285391) (lf 1335435) (lf 1335435)) (node (lf 31339638464533) (lf 9150621013826612281444) (lf 31339638464533) (lf 31339638464533)) (node (lf 712787) (lf 96768163708966) (lf 712787) (lf 712787)) (lf 17114734831)) (node (node (lf 11879456911) (lf 119859250413626) (lf 11879456911) (lf 11879456911)) (node (lf 105015911211163) (lf 1022413883442593828) (lf 105015911211163) (lf 105015911211163)) (lf 1117015867454455960) (lf 16980582645)) (node (node (lf 1270064576834265098) (lf 119858847760436) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 56630687948871) (lf 5903597691702104670220) (lf 56630687948871) (lf 56630687948871)) (lf 123710025179345) (lf 14093884496544902529086)) (node (node (lf 3959808043) (lf 8855473078959908634670) (lf 3959808043) (lf 3959808043)) (node (lf 130306155323533) (lf 8191075027137100775446) (lf 130306155323533) (lf 130306155323533)) (lf 136904835915945) (lf 3359035))) (node (node (node (lf 109962438312080) (lf 3449251) (lf 109962438312080) (lf 109962438312080)) (node (lf 9002839869819446395028) (lf 1022425976460066828) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 108863462883376) (lf 1761367) (lf 1761367)) (lf 13577312605488510795824)) (node (node (lf 12013707411) (lf 119860592590926) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 1044959919260631078) (lf 1564735) (lf 1564735)) (lf 9224371956382669815962) (lf 16712130775)) (node (node (lf 2617548835) (lf 131955086458956) (lf 2617548835) (lf 2617548835)) (node (lf 4899528773) (lf 7305703363693911605260) (lf 4899528773) (lf 4899528773)) (lf 1859779) (lf 3260681)) (node (node (lf 11068532865973654683660) (lf 8486529196882861523002) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 114912858300559) (lf 87971265249306) (lf 114912858300559) (lf 114912858300559)) (lf 909387) (lf 3375437))) (node (node (node (lf 7453250302387237781643) (lf 3539327) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1107989973884518550) (lf 1022418280415428628) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 119311441649815) (lf 8560172059089269456956) (lf 119311441649815) (lf 119311441649815)) (lf 974947)) (node (node (lf 152833727062034) (lf 126458467762266) (lf 152833727062034) (lf 152833727062034)) (node (lf 12819308705) (lf 16845832248) (lf 12819308705) (lf 12819308705)) (lf 69825498701903) (lf 136905641238745)) (node (node (lf 1324114368224616482) (lf 138552827412566) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 15638012101) (lf 6493974567954688507918) (lf 15638012101) (lf 15638012101)) (lf 9003074083391570215076) (lf 3162391)) (node (node (lf 105015105904783) (lf 8412724216084984234060) (lf 105015105904783) (lf 105015105904783)) (node (lf 53331750412365) (lf 8191183119025716002848) (lf 53331750412365) (lf 53331750412365)) (lf 1859755) (lf 3424599))) (node (node (node (lf 927837190414786698) (lf 117659421818926) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 16711622825) (lf 16845586458) (lf 16711622825) (lf 16711622825)) (node (lf 8120967257) (lf 127557308317776) (lf 8120967257) (lf 8120967257)) (lf 2056403)) (node (node (lf 5972959257) (lf 136355548954736) (lf 5972959257) (lf 5972959257)) (node (lf 14161584323) (lf 15235334214) (lf 14161584323) (lf 14161584323)) (lf 140202699579599) (lf 1711436586065756268)) (node (node (lf 7046766629) (lf 131956831289446) (lf 7046766629) (lf 7046766629)) (node (lf 14698504387) (lf 6789122476433113088020) (lf 14698504387) (lf 14698504387)) (lf 66527500755045) (lf 3227943)) (node (node (lf 1080961229026295952) (lf 8486529207877977800782) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 132506252353743) (lf 8191183121224739258404) (lf 132506252353743) (lf 132506252353743)) (lf 16980517101) (lf 3490145)))) (node (node (node (node (lf 1597603) (lf 3457393) (lf 1597603) (lf 1597603)) (node (lf 101716973740197) (lf 9372063007504822370404) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134467) (lf 8191237165519779430438) (lf 14430134467) (lf 14430134467)) (lf 16040911055)) (node (node (lf 14026940557) (lf 139650460008506) (lf 14026940557) (lf 14026940557)) (node (lf 9224218816401005428890) (lf 1022425978070679588) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 12765696389844703002698) (lf 16980549813)) (node (node (lf 119857170497674) (lf 139650057355316) (lf 119857170497674) (lf 119857170497674)) (node (lf 12027736550504854519879) (lf 8191020978444014092300) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 123709890896033) (lf 140203773386943)) (node (node (lf 12550758563) (lf 9371927873127721943092) (lf 12550758563) (lf 12550758563)) (node (lf 8117504253868195217548) (lf 8191183113528157863958) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 136904835899561) (lf 3522875))) (node (node (node (lf 1812062219) (lf 3391869) (lf 1812062219) (lf 1812062219)) (node (lf 12819308695) (lf 16845471756) (lf 12819308695) (lf 12819308695)) (node (lf 48934106488855) (lf 118759067680816) (lf 48934106488855) (lf 48934106488855)) (lf 132507192074417)) (node (node (lf 14161207443) (lf 131955220676686) (lf 14161207443) (lf 14161207443)) (node (lf 12819325103) (lf 1022435874480783408) (lf 12819325103) (lf 12819325103)) (lf 139103322218701) (lf 2089207)) (node (node (lf 11476983971) (lf 119860592590926) (lf 11476983971) (lf 11476983971)) (node (lf 5436416069) (lf 8191183108030599725068) (lf 5436416069) (lf 5436416069)) (lf 64328208785445) (lf 3244301)) (node (node (lf 34637904994319) (lf 8412643151291691417676) (lf 34637904994319) (lf 34637904994319)) (node (lf 131406606508239) (lf 114359544709146) (lf 131406606508239) (lf 131406606508239)) (lf 614443) (lf 3440975))) (node (node (node (lf 112159850864778) (lf 1671244) (lf 112159850864778) (lf 112159850864778)) (node (lf 1405154423310975000) (lf 1044959918052671508) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 122609976533143) (lf 114362363281476) (lf 122609976533143) (lf 122609976533143)) (lf 679987)) (node (node (lf 14429659287) (lf 126458870415456) (lf 14429659287) (lf 14429659287)) (node (lf 12685025441) (lf 1022435875286089788) (lf 12685025441) (lf 12685025441)) (lf 69825364418639) (lf 1121531563521933496)) (node (node (lf 11745419427) (lf 126458467762266) (lf 11745419427) (lf 11745419427)) (node (lf 1663051) (lf 96766553096206) (lf 1663051) (lf 1663051)) (lf 108203214782563847118798886) (lf 3293463)) (node (node (lf 8781505959783715618958) (lf 8855464088253328293964) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750395977) (lf 107762877497376) (lf 53331750395977) (lf 53331750395977)) (lf 1941613) (lf 3359067))) (node (node (node (lf 1140973581) (lf 112162266251316) (lf 1140973581) (lf 1140973581)) (node (lf 34638710399003) (lf 1022420480244023328) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709622509769) (lf 15571058792) (lf 123709622509769) (lf 123709622509769)) (lf 9224480056518695862450)) (node (node (lf 14563877015) (lf 139654620758136) (lf 14563877015) (lf 14563877015)) (node (lf 1613893) (lf 15235416144) (lf 1613893) (lf 1613893)) (lf 1144037465621446862) (lf 1711436585663037500)) (node (node (lf 11342766245) (lf 139654083887216) (lf 11342766245) (lf 11342766245)) (node (lf 44535388872717) (lf 8191102047635353419796) (lf 44535388872717) (lf 44535388872717)) (lf 66527500754985) (lf 3440941)) (node (node (lf 1482931) (lf 8412697199984778100822) (lf 1482931) (lf 1482931)) (node (lf 132506252353741) (lf 8191210142822503530532) (lf 132506252353741) (lf 132506252353741)) (lf 16980484301) (lf 3424613)))) (node (node (node (node (lf 598033) (lf 3424627) (lf 598033) (lf 598033)) (node (lf 103916265447573) (lf 9372063008604333998182) (lf 103916265447573) (lf 103916265447573)) (node (lf 981902380672499858) (lf 101166881374256) (lf 981902380672499858) (lf 981902380672499858)) (lf 16040714415)) (node (node (lf 7674638256168252850316) (lf 123158993305676) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 68723570860085) (lf 1044959919126413348) (lf 68723570860085) (lf 68723570860085)) (lf 104576584825607806998102042) (lf 8523817079)) (node (node (lf 1318945) (lf 125356808634426) (lf 1318945) (lf 1318945)) (node (lf 127008023044291) (lf 84671790792716) (lf 127008023044291) (lf 127008023044291)) (lf 1013431976714698912) (lf 9408965512754617893054)) (node (node (lf 2885984269) (lf 9371972909123995729972) (lf 2885984269) (lf 2885984269)) (node (lf 8707854109071898083468) (lf 107762206408726) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 9150666052579048063144) (lf 3195205))) (node (node (node (lf 10403029131) (lf 3506557) (lf 10403029131) (lf 10403029131)) (node (lf 12819259543) (lf 1022431474152505358) (lf 12819259543) (lf 12819259543)) (node (lf 103367511432038939215151126) (lf 127555160834096) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1085498367919587504)) (node (node (lf 1220629) (lf 119861129461846) (lf 1220629) (lf 1220629)) (node (lf 17114325167) (lf 15235153968) (lf 17114325167) (lf 17114325167)) (lf 138553297944780) (lf 2039929)) (node (node (lf 98967322140834) (lf 131955220676686) (lf 98967322140834) (lf 98967322140834)) (node (lf 7047094345) (lf 8191291194421656813580) (lf 7047094345) (lf 7047094345)) (lf 130307766132901) (lf 3260687)) (node (node (lf 97318524510375) (lf 9298086866831360507980) (lf 97318524510375) (lf 97318524510375)) (node (lf 122609439662223) (lf 8191093047033168429088) (lf 122609439662223) (lf 122609439662223)) (lf 2056429) (lf 3244369))) (node (node (node (lf 1216014781417381898) (lf 1835104) (lf 1216014781417381898) (lf 1216014781417381898)) (node (lf 1515701) (lf 1022431474689376278) (lf 1515701) (lf 1515701)) (node (lf 9076770979996205891734) (lf 127556503011396) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2007267)) (node (node (lf 1677910037) (lf 131956697071716) (lf 1677910037) (lf 1677910037)) (node (lf 104466222612640) (lf 1044959920871243838) (lf 104466222612640) (lf 104466222612640)) (lf 123710025195727) (lf 1024123)) (node (node (lf 1035923583082487970) (lf 125359358771296) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 6107521091) (lf 14765113358) (lf 6107521091) (lf 6107521091)) (lf 135805324288167) (lf 3244315)) (node (node (lf 62125695688745) (lf 8855401038958056620110) (lf 62125695688745) (lf 62125695688745)) (node (lf 101553901283135817486237712) (lf 118757993938976) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 925805) (lf 3490139))) (node (node (node (lf 2214731789) (lf 123157382692916) (lf 2214731789) (lf 2214731789)) (node (lf 94905178124558541550665754) (lf 1022431475360464928) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 136903762043033) (lf 991349)) (node (node (lf 12416458905) (lf 117659421818926) (lf 12416458905) (lf 12416458905)) (node (lf 11953940561512800755778) (lf 15235481688) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 53332689952801) (lf 1139548161054703804)) (node (node (lf 11879653541) (lf 7896044228741662457902) (lf 11879653541) (lf 11879653541)) (node (lf 12249124496039062568972) (lf 8191210134026410508308) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 66527500738601) (lf 3375413)) (node (node (lf 1466531) (lf 9372062999808240975958) (lf 1466531) (lf 1466531)) (node (lf 132506252353681) (lf 107763145932836) (lf 132506252353681) (lf 132506252353681)) (lf 7584210991) (lf 3359079))))))
set_option maxRecDepth 524288 in
private def p23975 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b62421c845108634aa3bfc5270fe61dfc29d82130ad6094436b4da98d061784378c6df0de1369e3558d908ef320643bc4da586ba31fa379c6df0de5322e0c78c8a9b4716243568d8e9b4318441f786429b3f16246a7c60d0c7d33d63788cf51a9d1ee640c87b88f1f134c38646f58dea1e3a6cec1e90576099c17147f984261e0e3fc88190f051dde3fb882f0eed366e09d8a929b3318441f7863c9b2f099c15a82469b2b0bf45ff4d9387ce18f26c8c60f0e35363e30685668faf1f5c42287e90a05363630981e90c7d362e13386b10dad36262958d889007200c41787b69b131a442c885469b0f20643fc4d858c021552396c8270e5a00823b4c7c302461e6c3b44d8387c2356e6ad80209b031fdc417883a9aff057c1254d7d81f603120e1c1c302bd1f4e3e9874f90621d3a6bdc483005d207641c881d0cb135e60918d679ace1d4a3a2c8330e8935de3b281269aeb028c0684d73812201c2673c1210e6b339c39a4d71890635be1ff802e9adb1a2c40fc82f103e19623eac8270fa935ae3b0873990621ce26b4c1230faa359e41387649acb099c36c47d18d5210f43e885549ac720cc39a4d61820202640174d5f823e0b926aec73510661d42332c6eb097912e6332865d04ce1b6437584b9090612f458344b98cba199413386d70b36166401786eb0db2171c6ae8d570c860fec25c8b069abb171c241802f1aae0ffc3214d5b8e5a209c3df4d59812200ba08dc103005d046608d800d0231355e0f681eb005d0a060c682a105011bbe63f86850b561bba6aac41505e60c8a6a9c24f048e02cc07a80da9a631ba435986150e3532c665887d68f9f34c438d47b5905e1f3a2dcc5fd07a216e43da83ac9aa3040c0c28805813a00ba3cbc79d0f2d1ebe40c88048703149c3f987af0a7a06a41c04d4f90861e3c387c6e10e1e194c13e4d4d8fd614126a5ccb51069352631581db03a5351e68985d49a8b20e43f54d438d4a18043864d41811e01b269fc1931a2134f61878554991f064c37682b7054e323a69dc5ef0dfd34e61a7802e9a6f1d843adc8310eb520263b3872f8e5e00823c4c8270f111ed640488390f691e363f2878c9a6b104c21f4d338ac2168a244c5fb091134c633582909a5f17ec3864d1b8c26190a405c80b0b7133e6307871899db1ad438c47238e4620da393c3d10c5d126e68d85d489131b8c244849b0fae1c34393864919f1194642287d689371b8c24d84990b5e1942389c6e10e251fbe013802b02591f661908c7a89131b7c42188470e4e1c8c41a87d909111c9639287ee8c970084676825c8913126c24c85ab0c961bba242c48500561222230c4c30dda0b0c2cf445b88c219a422d436986da0da400c4d2d8dc21bbc67f8d2b8dc21a94300870e8ab314a42ac4d298a5a185c19086b90ad1349e2f386f78d0a1bda692c17d02ee1522691c52d0a62057a403c727100e16e23efc7250fbd348626a86e11a3e1bbc41a87270fae210c6514d1f89aa0d7430386e10c92192c3868407092d347641c87d8992f1bb40fe8c969a370d9c1b180189a331c34203c4070fb1345e00a81169a2b33cc42446518ca21c32689c52f0a620062688c2b50dda07f414c4d0f8d4e135c3864d0d907a1ec640c87b09a1718ac41b88391025342663e88109a0f17ec682c6e10e1d340e29586950be61522680c1dd0c5d33fe67a884299e720bc40147d1900a20643e841bb8e2a33cc0dd4cfd8bb633ee36f86ee8e1b1b843864cf9906a1bba67bc7d719eb211441a477d90321df2679c77d1032212a678c25b19df0084676c78b0e5f203c3974ceb840219dc05b8248846705dc0988142845308a4331823299d31d14673c8330ec5043e20a84a8821b043c000810c816301fc09040af816202bc33b4ce583f20a42671c6bd01b53386309805b00aa17c402181950ba9337e0fb824899bb1a4c0654c7b8d7631ea66dc66b0cea116266cc443089219da66bc0fb005d158e29685630ba92f660988141027e1a641164bd5826205025e9cbd317b20cbc5ea4bd3866a0cec5e94cd586c21752061c0ad0185334e0b8825699a302b407d80c288ab0d942ea445388aa114c33b4ccf869200ba666cbe50c4e2f72665c2cd1799332605682210185331e16782d918451dae419876a998b000c2f2813c8f4b20c43d24cc38dd21aac65f4cc187ea00ba37ac727106a1bd265fc61d057e1c6a65ec6e70be61a5437f427184de09c40174cbb86a600ba65cc0ab019132de0118486901b1ecc2dc87251019320e20a86eb190612bc1b78324996b21143c74cb39932140a658c8450fd1101e39188468803100401384068837106c2574c898a4e1a2c2f28c88995f07e41184cad88ce140a655c52b0a8d32a63a988270e79329e35e8676994b1bac1b284ac99471b84303835d0e1a194424b4ca18dd6320a64fc26d045932761a686d4993707f433b4c9998fa1fa264bc2b505211c063738700992b1bac20a84e906d6129a649c6eb082a13a41b584ae99231a1c2f482a30de1323e0fe8290991b211c3c8c8390f21322e0f9827c991304ec29e4c87879e140a642c6e10fae1f643938723106a211c37785a90e191eee39c88310f75320e1b58415095d32062dc88471072202263fc6e30822125a63ec8451085106e20d841d003131ee296861902ba15a22cfc6b70e3d16762ce802d0b3d) (q (ReplayFast.packedGroup 6 0x3a6634f87109d2f1ac441c4e9582ba093a749c0b301b537d61308df49d231adc161871a9d1f172c14c4e8d8d3e39aa0ddc60903753a2e15385c3192d3a2630b86b906421592743c3550b4d3a1609d868b0a753a0e2f08cfa9beb07dc6fa4e8184ce0b7a73fc6850de5351e34b86fe8f9f0ae41538d470f9e1bfa73ec6b7197d39ee133868f0db139e6350881e9cef1a5c15586fe9ceb07fc0af4e73892212f2738c411093139be17e853c99cb07e46e28ce49cdb0a2c33b4e6b99f633fc38847c78f8e211a734c3611c7b185c71e4e678bea399634c8caa8b6716cc24b4e4d807a006230ec61d1c99398e2f48cfa9cc31ab42b4498f8c12263a72cc6ad10710ade15b8e589cbf1abc41c4e5d88d210fa72dc469085120e6349826d0db10a5630588388333066414a4e59832638ea72bc733106920264048120993f1a4c64f4e55804a00a409647cf8b76170c3e74d478cb6198c38d85cb05210a3e0898111051e351a729c023081539460fc822c9c9f0a2408c4e4d857e1c7a725c5f5060d39262d58cfa9c8f187c2ea4e45881e10a26adcd5b07bd321634f867b1909390e4238e418e4633ea71fc5e10d0633ea717c4111c5d36ae1b28daa9c7b0c841e04e319c62141271dc2a519c938e617783029c6f1acc71ac6150e3138be3428c859bee321424b88471c5d38ce3ce87be9c631fac3f4872318fa33ec2d4870c9c5f16bc3864e2d8ad60c342b24e2b8ad638a623286c29c4f33fc3784e25826a04fa711c7cd107d380e17583228b2b19ec3518e0308d231fc18687db0b2a1592710c4b71bdd387e30a86b3068e0d542b24e1d8ad215940be85a6994300ac20a8ca1063211dc22c845b1c3702cc6714e199a3a125a70bc30d078138563428dde9c2717cc34a86fc9c2301241e2482d905a383e3618e0d8f8220a22cac7e70ad61b0a2a3c5950a8d37c62f98df099970bf46654e0b808a01aa704c68f1b0a0d5436c4e078e4620aa702c67d0ade1b126a6cdf71a99380e209846918fe10f43da87da9c03064c1484dff82761dfa039c04500e537f62b78ca38bc6328a665cccb106137ee4238d1d106137e667b86f09bef347439186ee9beb1a4c1164df38e9e1ca26f8c695195537be2fb86fc9bdb01146a04deb808a01b26f4c6ab0e31379e0f381e5005d167e15f861d0b3d37960f982849bc714e46f0c4290f9a1fea6efc5e719f537762fb84b50df9376e1538cbc9bb333dc67d4dd78bee1bfa6eac61b19d9374e23785029ba3026c0964dcf882637361ad84969b7f0c342aa4dab8962129a6cbc61b09ce1c626c2c68f0dad35c60c385a09a7b0d7424b4ccb88521f243ed4cc98cfe11bc3614ca385fa14e2645c61b0e311ede3db87b50879211604780709073062c40543c38b920f0a419c4690d8520c61ad8c7e8eff1a2c3bf43818bca0e022dcc3590b7106ee37081ba8fa314a43e8482f87fa35c2377c6df0ddd106e375841a8a8f14ac2a3482d8d5234f23e7c6e90f9d209e26a8ca2904b14a46df48238cd236aa40cc6e51915205e2948d84901f07f46cb42818dca0a023ffc0fb19911fd61678cca8a73149c29c45558a521552388c6e10e21155e29485568f8f20e43e347f190721fd2399c8450e651f0642287fe8ee3203c3b8476d901e1db239fc80f0e7d1ea640787c08f4f203c3d447a1904e1e823b7c8270edd1d4e41387528e8f209c3a3479d904e1e9a3bdc79d0ef51f363f887cc8f671fc43d9480b9032202a3fbc819102d1f9e417882c8f0320bc3c047c9905e1f223f2c82f0fed1e6e3cd87e68f471e6c3d147c38f361f0a3d6c79b0f591e663f287988ee71f943b9479f90661e7a3aec8330eb9002e418800a8cb3209432c48219046196240dc8210cb11cce40d865880431ccc01047318e620082395c72b00411ca6394802084fb1b9413e42858dca0a1213fc6e504fd0a0e37282828e2b1b8438a449f8dc6127a24bc6e3092d12663718498893b1b8c24e453b8a4e14ea29ec5270a79369e3748da69b231ba46c84d8f8a5a363a6dac3e71b6936ce2f88db289731b9c25c4d3b8dce34ea67cc6e919f133b63748cec9b97025402a4d258a563492687c6071a1d043e375810e99cb1bb46724bd582ee2f526c4c03f00a932fe3748cbe8e3b1ba438e471b8dd21c6a38cc6e90e311c7e374871e8b3f1ba42cf44ab8dd612aa254c6eb09510a663768298895f1bac25744a78dd6129a256c6eb09590bd629782f48ad314b42b445498a5615222a6c52b0a99159e29685668acb14b42b242918dda0a42149c6ed05250a563768294852f1bb414b4c918dbe32422a5c52b0a95153e295854e8e0b1b9c38247038dce1c0a37fc6e70dfd1bf637386fc965717b46c441a7834e068c595472185720462005c721001501260358047009217526e4c4e10231371e251811885e70c9c29782f30ced370633b80bd1b8137162e78199032e19dc6e1c417083200626e0c5cf0b9a013c6894dbf8c02155a6dec091075e36e26ddc65f0cce1b526dcc04900d9368e296815d1b4536de34885910da91b762f2813b0355151e3488c9d0a8d1b6e36d865b0db935ee2408d7a81eb03dc07a86d89b6b18441b083c69b6718441f3864287e718441f986429b6318442cc83ed0c791bd636f86f49b5f31f43f94d458a0e20de6a2883699eb1b7c67a4dad81d233c26d5c661088a) (ReplayFast.packedGroup 6 0x27465d500590d62154801c2b110a140063f88800958b01146894a4f80f23b4a3ebc4110fad082e1058a91158a08445274fff80f228fa7fec2611415292652480eb1501267610680e90181266e06f80a3019d26664cc899d0ae2266a529c0ef01ce294a7e1cfc302413fee00680c49db314ac2988ed89ff303f42474ff7818a08b27fac08900f628fa7f9c34d060d3fbe7f7822c9fe3199c3398fef8492292e07880ab0189082e7f78a510416292a7f7c20d041e2a4a7f6c38d00ad28c603f808714613fae1108a0a9f9f0d1c7e74afb95f62a0454284fb14fd2bee57d8af109fa2bd257dc50109fe2bea7f4c103068e123a7f3c75501a13f964778b0c9a13176468448ef8a5614b44774fdb815a0322477c8ef1fb615c42bc88dc9fc701dc3974fe18e6a048a7e1c7610e9e033a505c52b0a623f0a504ca09140e15e45054a098ade15c45044a7b8a6a29ea7efc0e101a13f7633386710a5a14bc22f845d07620c9257fcb0d15fe1b045664fdb8a5614b4473856f11bd3f662db849c9faf14ac29881830285378e2f182fd1bc53f56571842515fd3f4e1dc8ee09fa314ac29783069f9f14b42978447064d3f3657f8af70a022a227e5c34b06092b2e54f8a57041e2b2a477c52b0a5a23844778fc98ada23a27e3c0fb01953f161a580970712102a46bc8d70ada2362788c0971e2135fe33386730a5a14c401481031afd3f0e0c081429f8302b47dfc03f1a253ef6295852d005600a42d047e18fc21e5c13f4fbb813a10227dcc5fb0d3e3412699c3491a65334e398878d19a53ede07b844f068e122a699c17d1a653ed617583069f670dac1e3424199c609027d8c131027d3ebe0fe86bb04913eb60a182330306159a7d5c203032e0a427d4c54f030632aa0ccc11303313d1633e8f449f4f025404e83989e7711bc34f8f3b0a093e960468e0a920323f426789009f470d9425884aa9f430ad41714f9f8c8a0b6436d4f9d84e200bc2cd86da9f370d841f38e3c9f330d942534f978302051a6a6c60d0b1218f26a3c46f1a990aa62f782a91a8d3e56713870c8c8f355c322c6470b7619127c9c5f107ee18f269ec0f301b533de67d8cf71a791f5e3eb8d3c996332c46e94dbf9b7e0f027c8c6a308d63e3e67d8e070d853e3635a871c9f1713ac38f482d8bfa14a42b8882c9f131f0441a4f87907a1fdc3144f85882a11627c1c3210d7211623c7c6a70f1d35de3968d769f031ac464d4f7f8af21b0a7bec2a7192d3dee15e8d3099371bb464d4f799e8614ea7bbc4dd1b553dd67a186c29c1b1b0c70685549ee734142d8827c9ee31b147b7c7e710293db635c85649ed711ec2904f698d8210a27b3c80b10353d9671c830305d611627b1cd870fb93d8629c837b1ebf1ecc3fd4c9d86160d3c64e4f5d84121cca7adc4e10e313d660c181469eaf0d3c1854f55861e343c26b884b0f720eb27a9c2bd0e353d462fd85dd07b218a27a7c18d04f93d362b581db0c5534262fd869f0af234246824f4b8cd608aa7a0cf4110953d2626e84589afb07e46578d7d04553d1e13686da90271fc44094ecb9d9621227a2c5790a713d0e3f8882a9e831fdc3154f3f8d62098466f4f3d8d0e0a7c3784f3b99321c32672c6ed19c9342668486289e731a1467d40b5816a03dc06d8445047e3afa79bc59b005d02d605a80b71d7f1b3c365867681ab004c00680d51d7d3cd605b80b50ced3cce01e808b00a93cc61888f2f8f5a1d02796c61903a53cae007808d02ae01aa794c0f7089e036a730c5bb0b920e621cfc5a11cc2169a1cbc39f0b820e5a3b4c0870ed20f72793c203032e0a5a792c0c104ae1e343a54f2381f2031266ac307060617d466a4f2181061ca278fc5c30ba60e6a78ec013001e045278dc6390c6a17523acc5130c850f263d6875887870f0c1e44f198c2a1c7a78bcc2f07562d5a78ac09d08153c4e011848c9e230e342054f0f812e1022786c0cf000e0532785c5bb0b920e6a63cc62718f13c26016802508113c1e2b682fe9e0b1b4c2d24f039d6e03142478693015d342e2ed8d0a9e0330f427f8c349dff0cd43964efd83ee3b5277dc6b70e393be635d861902ba159a126c16d01c61cba122c24d0cd6091277bc43701a13b4676887be9deb02e433b4ef383ee19da778c42f090d3bbe05680c49ddb08ec11a86768483090433b4eeb8a860c1a774c03f00ad3b9e019805f00a2358c39d4ead81823ab4068420184020062772cec10e793b8e054810b01a21d4c3af41518ee60542770c03d011601b276fc6730cce092a387c6e50c9e202c3ca884b0e1d193e32786551dbb341476dcc8d04f93b660bf81429a17342c67d4ed78302050276ac6b1048d3b4e0708ec501521cf4768c75301a1360e19e8501010e360a767c54306153b3620a845c9d971f9c3624ec98b523412763c07b00f22f2a762c03700bd3b0e043807d169d3b063a980ce95cf1aec2b44aa995ce2aa42a98afc9d7f370c22e4d158d4a34ac68a88169d7b1f9c4244ebb94ae084454f4eb98dda07f46534eb781fa032a75ac101090e009c0964eb3881e10aa758c08d00e13abe30b815b0ad13ab63a287509d57011408b4ea98116016a753c6bb02ba354a752c6090e293a8e34b82a903f21bfc2e182969d4307f41244e9f82de1cba748c1fd056a0a4a747c1fd05863a3c7484e9d8bc639ba74dc35b06fd))) (q (ReplayFast.packedGroup 6 0x20ce33f8832a1cb19fc872511d881e396a88dc61f06d6175288cc2fd1e89445e0ae8246a22b1efc81851138c3e0f02419c6a31065444601485a6a21f17642bc8628a21b17f42bc85d905fa0f44885cf451027204c31451098d52207a883c14904a2091a882c6150d66159a881c34d060544062739014a1f30d8487c50ff8022005408a4e5d8d46397287ec3610735047600a811ca1e70bf487944558be2115287dc5eb1015127e1ae849e8e4f17f439350f987ca0f1a50ec579143943de33484ae893b10441ad849ca1eb3ddc08b50f38bb215e47a290f1902618aa877c7330fe543b604a805a861316ec2e4839485db0bb418450eb8d1217642bc841105fa0d6c29c8f63093943a62ff862a8a933b5c2a483029a2f004468b50e78082372a872c6a308d21b1a871c31f003105ee0bd815ea1c3025c6c450df83a6074430f8dea9c23172c2e785d31c2136fe2b88dbe81b703dc06d4f2d82ba3cb274ac6bb1d29284e2b88a12940b3bd408b49ff882212724faca0513ea13444ff50dd8cea0a2c25650db9f62153a868c1d31a82076285fc20321a20a627d4cfa90b4a32aa2a4ced7005a0d3c2a44d259a4a057a2a4c13f0a913fde3718411103920b633f882c9daf153c7d4813e9c3317c430883611b6a0f047998fb507311e3e3c7841309a638644234ea38d2e3a8c86881f89afb00fc02c4caf896e42fa0fcc1f91afa02b46578ed7045935f60fc8d7d028200a40c08ff69e97196c7a550d982ba1aec77c82470ad609443624f4d8c32074c7a68566851f0d942f8828e8d071784341853a99830fe466050d78c22137c1e34ecb8af23b2c7dc4f418bf617647dc85791e8143560c586dca1a71aac38d4d498c323be40ae856b1a913dde20a8f76a1a3003c00981169ee33dc431548418546062c0ee8c910dba1dec4204e279c4e34126b7c3fd1add3d3e0f9829d1e9d42ce07088089e6f166479b428f8dda0a3a640c6e119011ef604187bc843303ec10c4f2581d23c926c1c0ef1b0537163768dc48b7317742dc4f95867a42ca722c6851c893b4e0548ed29af302a46bc4f558d3e3e52327c6071ea916b62d6864e99971a246654bd982ee2f6285ec0e521791dce0748772a0c301f4830502180fa4082813c07d204d407619d901c9def039477b4ee780ee3b9a782c1891e0938163508e049943137c6504d73877235ca85cc3492171050e0c08142a07303c481c4543869e150a10bc34d042d3d162ec8f449aff03dc6bf4efd84c23bf2757c6bb1d5d433e0bf81409d8f01f47634ec381123b0a412c6a5104935d606f8d74902f1a9440b41c382f2070a407c6b1101d433607c8eee9f6b0d0c7da50cb869a3f4278cc6b31e31380e1a18e02897316fc25c4c818a52320469550c98d5633e2863c5910d22362a862c355091d046e0c2811aa0db0c0c8368306a1870cf40448728a183025c02d50bf8bee1c1285ec4370152034285dcdeb0c3e382a732c13f1cca050285cc561064942de04883b91bd542d630f83c49d9f0d3c76750b389f60e9c1ee50b1812a3622857c08f1c151eee3dd83dca15b172c2e983caa157025c1c68ee89977061c65d50a9809a012c2ea50a786e2413a852c44709e1428e0488402a14318441b0909f8be2175284ec41b2137044400c50998d6a364284bc1c1212b023c024509386b20dea848c68f1c41423e33086690db1208e22d86af10461162846c345064925464a8894509a22572772cec501523b92789c7390e9e017c00080ce83af009c78941d183ae172c0e8508b909e1c4a844c1f9054a327a843c5890db5421615e871ca1070af46c84e4b9c960e6a83dc1fd056a41ea840c08d1bd541fe12f8cdea0fb024c6c4482d8d5211a4416507b84ce09227cac67b1f2941e633486610da941de22b80da8f7b40c41d187bca0eb358c82550738bda15220a8c1510f5541c682180ce9deb02ec77a506f806601dc028506d8bea1522835c2e9209141a61d19048a0cf0cec3975065866e1cba769c03700f203847698ee3098e35e27f0cfe100a1418e1a3802ea0c300dc8104fed812e3fb2807c20f201d417e28a905d8202123a82dc0d107920c5282cc00d00a9415e25184bca0ab0d3c183505381260e4402b50518126015a674c0c119d20482827c2eb06860c0a1c4c38908054136041837700a1412e01a8050a06f1ad427790148f7b1efc3de879d1ac640dc824c331062135e60708d7901a10afe03882bf09ed411e0718175019e411612d90438f1a1d5a820c5c1079540fe019807700bd40f62c8903b8bda18fa79acf3501b540e605580daa06f00140285035815a403266eccdd018940ce05780c4a0630cc41d183dca05f008c013848ea05b0bb4182502b8002014266eccdd015d085e1c883028287085c0a142238312168a10cc0c70432088c33b4cd1843e3342020c04100861752814c44b2035150e2a18304a04f0e9c02f4eeb869e3baa812c1b900b93ec60bb8fb0a0471d940905021874a017a80fc89311020a7c471501d85d2154c189501b81ee3a4a80cc85910ba13544355017812600ba1d7c3af0776175280ac61b0e3d37562778dd4a0270bbc18450118bda36620e0c1c1039617523b9c0a5041e0302398c7310f1a095a0a7c773029d403e0b68256a01b03f4062500b877e0c8a65bc027196d40260b1812f0279401e0428d769977) (q (ReplayFast.packedGroup 6 0x17b42c8903d1b6e151c31e8d510dad480e2719038a4030af477d51ff899a1a9c69751fd87aa176c281883719f53c3634f870c9c831044215476f8cfe176c72088328ea71d4c3b78f0ca3f700cc02e51f98d1e1bf28fbc6d1088a19da8facc3716f210946144bdf97ae2f7c2128b72818703e40614e478326391a8f9c35b1015340e6818fb10acd45d62f29174a32714ac8c951618dc6458285fc197217d446e375911a88ab1bac22a50d787de435a7cac07d1f2946f635391bc9d3b1a2474e4ecd89ba3b328aac5f122a9328e3448ca29d0b17947424f0586aa3c1273dc6b11cf539de2f78e76828704d40a147f98bca3a1409d87f8a3e317c431f50938bc6424a8d2c4e1096647c437e91a50cb617247ad51f189c216ec2e08f5b0cd2129a8a7c1e905b91ace359914ea3df0d942fb84b5234947b61f383c0a3d713846d551db8056476a8f4c17f05c9479e8738640a3cb1a5c155870093f7104420789fa8f471e8c71f51e38af24762849c2fd2125478601184029e8715bc6fe8f4319911e8e2b787a2a3bf137420a836b192a3e0c2898e3c901b0d644065093879e424a8eec5d90af23dfc7b791d8a3b7008c20251d98bfa0f5431451d7806e3b8a3d1ce0719911d363d1874d01813ab60518eaca3ab063c13e47278bba1c9a887c5fd07aa443a8e1c6b923850c161758304a1f717ec3144d258c0e43ea414c82b10521c8c63e8d24a3a7149c2f191cea3a30dac26f84aea39f1b94304818f10154736372818d0bbe202a7bfc67d1efd472e1ea83d9136d472604288089e77181c2678f3a9bf737ec38a51b987ee46e28e3c4c91b9947162f78da09fbf1d3c7ef4c87899e321a8e1c32108c5364e30885f11b25470626783d50a0546fe2f78d8ca37b181c26b8714a3771ae430c8566a37317c468d50c38c5618a486186c2a36f17ec303893ea36b23f47448904a367246c7448920a36315c440b51af8982129a7b6c6191ed946968d286fca35b33fc71f50f789da0dac87b8c8aa3571bd413e517b8c1a45ea8cfc67f05fa467a885c5792215438e871856899af061466b51a9804607ba72bc5271cae38fa102c20502220a4a07fc0ff0259469e35a8cbea34b198425341918f4a4122087c415095e46940874159832205628d2c3650981468e2748f9aa34313ac78c4e419c8220aa8bdc5ed22f5182e0c7860a9fb33f64142519f8af23dd47a2519d8dca063487dc35921f537f633f8dfca33715c42aa51998d3e34ba7f7c69704be0aac7f7519783d236ca2d9c6e30e1a21242d98846a32b03e40964e1987ce38628c9c52d0b3a2c328c8c5d903ba3a143bbc7770db9455e35e82bd22ad44fe35d913ea0a300fc82841f9856a07e28c7c1db04a20b8a8c6c2ab19791e0e09d8e850f0608528c5c4bb1c251c162fb87049a3707a468d4edd856218240c78edca313105475c5187a15204528c2c7a90f1510862bc85270d3e1b8433f884b1092361c3f38421103d460e37085290c023d9a8c0c5ef0e0545fe65a87f2a2fb07dc12f8246a25b441c896517b8b0a18fa305c60b06b2201a140c2a1050239fa3b8c35d0ee13b2635b871b0e3a186c2784e3b8cea08041b784ae9a4b3b2467d41f983fa45cc152825f056e38ec32d86bb1f560a4c0fc85c3045a3494525824486030c0417a51798cfe11cc12a86c6a2ef15bc4124e2b9d1238ac7c14f2582ea3c9288fc529223d45d62b78e849c9334743918e4913fd45ce0fe82a504be2f6683f824714962f626eccdd91b49281e2bc8a0699a705c46694e2d8d4611a420787b50fce10f47168832a2e30a8473f4f3d83e6395c79e516f82f207ba841c6b7210508060ff8200885b178c216516da18243b43214d4b8d6a19da140cd4b050145ae3e4883b1bbd086e10d8676a2d30d2c1e04f8b89da4052737c6b51f1510b612882fd0cfe1f943e48e6f194604e43608229017e10b268ccd19106136be7dc8daf2231459e2c28e88a2cb13546d24705896a1c122d9c81f1a3a16ca2d6c6e10b59195637287910ca93dce2698e2e9c4f182468246598d76363a2dac5fb0bb6389a2d6c5ad0cb2207c3cb88491ee516b62da85ac92a7258c4a984d51271458e1a6848ea2c314a41ae911ea2bf035c862515d82260444689515ba15243c28acc6b522af13ac38e4c8b89da322a676c6971bb920762758cec8cab195440e515587ce0d841cc5151819a45428a9c34b061545461288cde99630f542638cb12291444686283552221453e30a8564a29b0d34185480d901a424a8a5c7f70fd945262638da499971044665514588de451272ec40f1cb93da665182fd1ed1451e2c28ef89cf314a473c514588e211cc6bb51438b9a19da8a0c5f5073544fe30b85648cab16d432a827c9e8f15ac7a34ecd88f21abc7664f4d94963cfa0acc1591e9944f63488ed6a277187c1e3513989a236923b8c60b1015108636184211e8905360a687710ea93ede7db83c0a26f04c40af51358bf215c43508556a26735ac0914fe1806a01fc7f051318bea32aa897c0a5018144b62b886a10d8944262949108a2571aa47b340af815e0322894c10506d6137c255512787a2424a878cef502293d7e34485dd21e2328a312c2fd0d12149c1ad85dd1b0e1ec44058ca30c4a0dea74dcf5f1d354496294860310152f665ec8228a247105433b512189ba3e1288fc603100d) (ReplayFast.packedGroup 6 0x1c943f3892b0012081c33c846f19921b1c2be857f8afe1412113c92b0d3e1a5c6a1870d0c12089c4b881b3120d089e495869f0e1a16a479c892b040e19e441f872510761f9c34f846f1992089c36349ef8d4e231a4f1c4671d6504de32d86930d3217c432f865d21420f9c1b089e30c2245f409b8fb51a66479c8aa41378cb645f409b83c5008e45cc0cd49e38c2207a415d864122fa34cc0e683c493b746e41fb85f10d32197c32e8611214236cc0f68e111f6a439c8aa44ad895e143425649b7897e146a0cfc7b106b2067c69249af8642470c71e8eaf01b20da24c6cdf91b49262e20784670851262617e8e9b1d3906ee0a481ba930f198c32d825f05762f624c2d06b1c6640c23b7c5d905fa1dbc70a496b8c2e0dac34c86930cc2196c27483211c7a3e0c1a88e1c92771a9c7b947138c2e1a6434986610cb6138c7c1832108ee387224ac2b1239e34143898653092a3f62495c69310cd240e2fd8712906f0f5479c883719591dc604e84048edf3434893476b9c7e00223a6cca31b021bc238bc0a501ce33a2377c1ef05c516ae70c84be80131a4c34c800912d1118641d87e7107a1ebc35086790cc6196c2ab91070d89089e0ba846f0a060cfc28240098012118441a8c7d044e1a7c34c86091a0a0ac40fc891e8b2b19e43308e2a80131a6400489028a0f0dac257446192d619e473142938cb61272004c0090367097c15d81b2844f089c0048e37044e0a4c42f84e109ca130c32d80090c2a25ac34c867908c227dc716883b1cc51186149885f044e139c27284c3001218544b586990cf2104423089db0bd233da230c6790cb6165471685ab05ff20ec67d429388c20bfc149896b0012089c34c891f12aa130c30a865b09d62524716883b22e113be2ed8f38892f0d942574461844e38dc004435f8732130217fc227001238dc237896b040e19e42618d4706be20d432882fe86bf1a644b582271e72176c283429392d6089c14988351e72176c27742938012089c30a84610ca20a4a17fc4111bee1bbc7388831092e1fac41d835f0a061f24214842b066e0294073874d05fd0a4e237896b0012089c30a86990cf2198c32d82a505720a4c0828e631ce220ec41f84ef1c5a1c9428183d50e2e3e2c73789da8e2f27dc81b89e28c0b11bc41d88350f921f9c65a82850cae194c0fa842b19923c9436341b38cc6196c88b419187de19120a5c6050d4214a436f85db0ae23e247c78cfb1a161dbc0a58473107a20ec0d987af0fee1dc440587e70aaa18a41af81912185127615a91728013002415a849c8aeb0c6c231449d8012196c8b940098d3223740048699123d002634c80090aea25b2004c00912d60ac424e8d2a8aeb196c7a985750e2e183c32d896b0d3219e48be814912ce3e2446e45758cb64212282c5050a0603b404387308a0f420c46f44ef8d32196c15c8d9112cd0b167038e14827b183c7ad40098d32002442f813d058a26244c6865b0d32365c4c282bd21061c744c584e5105a261a162ce7d027a089e34c896c827b04f415d813d12d61a6411382c5056e19e44d785e91a590b164b58699058a1276423872322e10b166958964844f13bc09e800910be089c15b896b0dbe1a6433c865b22fa05247c4891f12ce46e449585e71c2a0d6441a818d223d089e34c893b0012217c09e82270d320b1426f8954858b04f4004885f0d32089c15b82c512d61a6433c86610cb62554257917d20fe05240598f89022a259c02290d6858b0dac4aa42278c021a7c4b586990cf2198c71784c3044e064c7008299053604143798e49106a2004328849d13fe0d5c495865f0cba428428342278d32247c34f896b1c5e130c20886010a521b7c34c8679058a20f441d8835044e1ebc73c865104f612744ff83571256141e30f83e51b7e259a162c4110dbe33ec37985ab04ea09dc41087df13fd089e20886df107620d473c865104f612748dc892a8013002409ec69912050026162869909de25b433c896b08de3e3c34c89670cf225ac237865b057645f40a4861d0ad6097c15b86010d421a6430981e9001238c479d89b70986385441e883f0f5e1c942ac8507061a0f3432085c1078224ea004c1e90cf225ac237861d0aee15d430086a1040e197c32e811f05b60a6c1138e7f107a20ec41a87af0fce31f42ac86c71a8603b426784cd04ae1e143c3878b0f4a1dac397831100ea01fc042800919c204f459349b78c2611bc30e856b0c021a847188f3b0986247c1508e7f107a20fc3d787250ab2141c18683cd0c8217042f883c1136d18763508e0f1049167e30981e90c8113be34c8964858b11bc4b586990cf2196c30e89890b3e130c162908320fe283406685db19f620ec41f87b50e4a397428189fd07aa13bc4f75135889612127c7c6a10bb615c47c7461d92d61a6433c86630cb6097c15e9083048e05247c4898b0cf225ac32d86a108de081c30e84c3226a1fac41585050a06332436380ed010e15d42bb8730a26b19e43918e629f13176c89a8f8919f525ae34b869912d510fe33c865b0f6a1f9c21f91510d8d482e30384d50e19334e0448cd2942b15c42b68a148a8f1a442a3419f833e0dfa2a3c60f0d56151a904c4791cf5481e8cc83d919653d8e4188f631d3938c6342846f0d3e38c2902c4e7240140f61e08ec9868e0c9a6a8c0450229164615e8ec88a8f)))) (q (q (ReplayFast.packedGroup 6 0xc6430383591a0a212c14a880b031a27da18cc2930322130c34986970cc2250c8ef8e892386457c7c1428184ea04dc149819109861a5c3308dab10be133c1408943234625aa140c1910986198414982751b5624ac42f84cf026e1a7c33c88290b2a216213ac2930322130c495869f00121a6434b86790cc209d44a78281124e36ac42f849f099e24d44148f7f1c322532140c69704ea253c09b855112561a7c0048e15107a20d46c38c7d194634142b586070c1206cc4ff427585260644261892b0d3e002434b86790cc211a426684d710be36ac1138931124a38fc414883510663dfc63e856b125e34141f786090c8a07a447d422788d2276c43441378526064449580090d2e198409b827509861a7c140856f1a56212c4248d870fce37f44198cc9044e249a140c4c3050225c213ac13712561a5c1578275129e11a423942758cc20024495819109860a4c09b870b055e196c8be814904ea0a064a58469099a276c42f8dab125909d61498191098624ac00486790cc215bc30e8461093e11a470a8dab124d089e6d5885e826f0a4c0c884c312561a7c3308137044e09d4140893d0c0e133c682885f108e36ac3918e1512590a060c884c312560c640044275892a089e1498191098624ac00486970cc2196c157827512e211cc8be849f029236ac8bb9001044d09d60c8870b055e04dc49580090f0a06443858293098600242938661127a07e4267892110be36ac4968e15233a20f209bc29312561a7c0048697192a09d442f849f05020abc2398e3f0f4620ec3f38f7f12de04dc26044739256002434b86790cb625c4593917c850324ac13a885f0526324c08281910986002434b847312561a7c00482070cf2178471f8d2d106a31f40fc8d05124216c430242758526324c08280090cf209d438885e11a5a07e414089208e2309d424ac191098624ac004869708e725c418cc56f063109d60c884c3052619846d5892b00121a5c32d82af04ea25c4113917d0fe605243e0917684eb196c15781910526328426186611b5624ac0048e3f107a20ec6c38275125a41fc4c08ca301ae25bc2b583ef0c8d0c6634f86790cc2196c3884293863224ac0c8885d0992217c26984d509861a7c00486970cf2198432d82931286241c4a78bd903f225c4491856f05621c42149c3191256064442e84c910be134c26180091c7e20d463e829308e60abc4bf8d2b0c1223fc5ec890485270024208819109aa38fc41a8c7d107a32d432885e10a4e23f430484950526246a239c00910ba38fc41d82750cb645f433c820712561a7c20881910992135441e8d870fee1f9c23987c910be134c26186990d2e1c4c70c83ef136e12fc2328bd5180e1b0c29a84288e2725bc389894c863324ac0c8885d0992217c26984d5098600243498697040e19e432d82bb036645f483f8157063225c449e894b01b238fc1b4883d107632b46c387f70fce11cc4b743198cb60aec8be8153029241fc004892b22ee20043f88dfd0e460644264885f09a6135426186970cf2198432d861d08ca38fc4a18931129e187c87c80d708b2019c18c802e97b319845ec8712995b187c8dc83ef1f6e26da5ecc3ef135d2e0634b895a964f052430e49db85fa38547118e44930f15bc706461d8ade1872239c5e10d3e17ec2bc89811e8a18ac3148f7f0d061b1417d816b011211cc1ee918504ad260688c8d811c2925fe34f897da35a34123c2c56f08c238fa388cd151a560c3442484590fce38a22b3c6110781155e0d780810355101e8a484072415127e237885e852b149c2f183590529089e4988dfd12e1064611381910d2e0a4c4914471a35a350a21fc60d1f250a167bb8856844f064432d8227050a12744904285925600242f0869f0cf20a141578e6a88430c6c1e042859a8609d442442278cb606cc142849d125600242f08191044e217c34f86791c7e39ac41d8835055e10fc63e870d0c0e18244bf91df12f90a16495869f1c5e06440048e3f106a31f438686090526260213cc6610cb63d2213ac7e719e624ac00486630cb645dc8838e04832324ac113885f0d3e002434b865b04ea064448382bb036645f44b881490ade18042ab880119e61fc44248dfd233224c40d1d1b912e9064613a81a31256089c42f869f001217846d48f55107a20ec41a86010bf6181c6c38c7d0e220abc3f3892b00121a6434982070cf2196c8be907f087e292c13c89ff036625bc49e81e9032109e62f0856b1a661a0c36286c30a7205b4238847305f2109412b87850f4a0c445c04275801224ac0d1869f0562182438a88470e4636a40ddc69710d1068e34b800912560a8413a869f040e19e40d18b2712e9068e150869712560024113885f04ea0a6c34f8679130e241c304818f0e2a212c42488470f923474142865704f2068c49885f107ee276c4a181bb093e256a0ddc4b106ca3ddc1ca894f05ee396a0d1c92b0d3e182438a884b1b0e002434b865b1bfa3a746518971034615ac30681bb0acd0a163c8818f12561a7c37080090a4e1a5c33c8661103e3fdc207828512b6253c0828f7709ba12bc498835723a509d614d82af056209d4483842112ea097c8a74b27941a3d047658d0908e211cc669443f925611a4207843e884310848cc4a0d8d3e466475e8f7e93ff46d447f49f792460adc483422792561a7c1138849109a) (q (ReplayFast.packedGroup 6 0x24ae32f8d8a923b25dc13388fd2325246e333867304923b7c15d8900920f29342128ab2920b2a8455f81a5146924060be8d2291ff14ac2968027004a1682216c52d0a5e10b247ec52d11fa15e42b68a1e91fb14ac2968a13142d20ae3138abe9053199c33981c9038a091a400c52b0a62433a3f8c6d906aa35c23f5c0b315891fa6333852b0a5a197c2ce817d0db21f061aa85a0836f290c56f81b715751e8e817878586a210223c0c6bd058613923b5c18b23211c4e1a982028e23268c4cf856f13411bd60048ce489cb139438e46c991da23dc2b888f28d3301fc34bc0e702411a4e1a88d588d072f0459281a51799193e5f08c6b09fe31d2326c6d119b1192619d8df28c3b1ebc412460f8402329a305c5e70cf615c47c38dde8c0b1a3c1e185130dfa16ec82045d396ba0eac63045b18cf63e3a2d7cc6d18ca0e945b045ad882a3e622cac3590c9d15fe3038f0c8afb1a3c6f74557802a0c8a2a8c6a11e8514f635e81ff0ced14e615e84c31df514160e0804889b30e9c773421581ca3b8a109c8490f02212c3bc8d870bca06340f9829d0d1604ec74281ab0426155c10a853d067605cc6d644c586c20f941e2449d854212560c682b10c1206ea239c601031a17ac640446186c244ea21ec345064d10ae3759143095d0c6620786a70b590bfe352871485f7056c57342f99e9e32348de42958dea0a0a101c52d0a56168a0ddccf50376193476d41bb9a0a192467a41b3857a1adc7f7419f8bb61bc20a5c183028104f61018197053104de0fe800904be0a9411540a78dd6448a004c65b0cf2002409b892b02961a8c2078469027a1b8c0dd85e11c7e395c41e883b106a361c3e487b50fce194417d842908561b1c3618f7f22720be405380e90ade067c26184c510be33e46cb893e833f10f469a83130792033a09ec1b31256052c09b80090cf219841038461027a47ac42f829505fe067c23942ff826e196c645869712850a5609b8661027a47ac495885f00121a5c32d8c8b09b104f6495814b08d2002417f829513b6125409e429585fe24ac0a584690d4604dc00486970cf2196c6458294827b26e418c813d10bd0a564f889bf0ade3dd46fe413d9256052c23486a3026e002434b86790cb604f424e919f13b60a5224ec1370cb604f4495814b08d21a5c33c89b9137e3e3c4dd446188c224ac0a581370c2a196c24e8539107512763b58b8088c3255c230892b10be002434b831912b511860d981370d2e196c230849d1b2e27a224ec92b02961a8c33c8469001215bc361882b0e463a0a230cd9713c90bfe7bd813683670024495814b08d206cc10386790a0a217c4ed84610bc204dc330865b093a47ac4ab82ff0c2a14e671684c30e3114162658472836704dc8418679001224ac0a5846908c20e8409b86970cc2196c282885f0a7244340d991eb1ef6280229cc46914060a542708e348a0b0024495814b08d21a8c34b91dd12e906ce34b81b313b111ce23485e11c7e20f441d883f1b0e1f9c39282fb106615fc8724295943611844f9419186c247b20a5c137057a196c09b819110be1c7427284e1128e002423981371256064442f865b0e3a13942618d311cfa36448808679052a260c4ef814b13b911ce09b819110be196c38e84e50d2e253a0c8c473032224ac237813700121a5c32d85050a72256c4a78e6f0c1e18544ba89710d42477229cc65b0d2e00244958137032211cc28285e11c7e0c6441e87f70a72420c8f1894d234225ba29cc009125638fc41f87250632196c34b8137032211cc282846f12ae3c64261850307aa420c4ac45058a0a251c81b89368a0b3e2c26c91a112690bee17d857d0a71064609b892b00121a5c32d81910986131c2398f19202a13664a18319127912760d9892c832304dc15e892b0322452432887e91ba60f5433c8009052a04dc34b908312e9064626c892b0012081c33c849d08de10443e4842905f610ac6658e3f1a8e37dc41a80e70fd619446e98e71010e029406087490f520f7c2bc8190893b1a5c4a181370d2e127226cc13700121a5c3ed883b229238fc4a1849da06e253a24ac1370cb63e2c239c2bd026d1186351830f0c06261a216c34906490dfe372860a86331a843d142958bc23762149c36509620e52140c5d3072909d67d3865f0cba0e64113c04100a904de09b886a836704dc7bd8932833f130c71b419188de38fc41d883f0e4a1f9c41e8d870bc214e434186c905f605b4282413780120a042f08275026e1544370892b0a4e1a5c32d849d03660a54158819112320bf470a883d1b0e3a74651856b033e46cc113891c83230a4c0c884c30d3219846d5885f099e133448d891d1c3225aa14ac281032204dc14984c31256002434c86970cc20a5447d8dab10be24042668e1912d623fa14ac5e10aa21b8429382fd1c2a20f46c38e9d194615ac0cf822713fd0a0613a81370d2e196c24e81b312460ac4483427584ea04dc1498191098624ac34f80090cf20a0414a85e106320dfc24f8f39105220f441d88350b2a1b1c6c387c918fa24947b4842d1a0a195c14d82a50b6246ac48d437f8bc210bc248869f09f2477c26c89250fc60bf470a89810f5220f441a8d870f6231f46518d050afa16bc1bf837b01060f8218cc009052a24ac34f860712f90a561408275026e24ac34f86e10012149c34b89310bc6) (ReplayFast.packedGroup 6 0x24fc4ed406f8036007c521400b80f2002c522403b876a00e2005c00b2156277401e8d13014200ec4f28a62807728f401e8d40801700f451e800b1a8100e6296852f2119002e037803d1a26028451e897f06a614c429590cf0036007c00e8075136a199c2e2852507420ee41da89f702a22bb45328aaf14d62a7c51282e9134207240978a570e3e2b7c0db87090e1610ac06087430e921e943ad800b0eda0c4401d8039198a402421c84d3101614dc086827b103510ae52b85310a56433c54f821115960b4c56c41518a6228f429590cf06a600f41d083b9076a27dc339865f0cce19c4215897f003a01d44da82f70b8a072438f81b700d606c44aa890912b640742a9815092ab14ac4aa84c912be0f9475441c9839201aa4fbca3d12fe26d4295852d155a2a745758b090a6a154c4b2435386a627da037ca3d007a344c298852b219e02847f6806e9487290c0684a4d85d20c42037ca3d12fe006c00e807515362aac09789e500de06c40a6c14d019d2796066801b003e26d41d083b9076a279457480d105d2290e3aa87a7062128f60428abe944305840b9816f1441288e19a872e944314ac2988141151d287e654899a943741d43954a199496070a50bc3fb11fd284e15d8d728f071a2c3c149ff81de038453049db810e3ffa415c82b161926d657190cb15c626d44ed89fe9347268c4b049db93b62b8a4ffc5c50b7a27fa505c63d1fc928262ec910a9407037c7564a018742133c4a949ff8c7a36ec7f249f78a5614b431d8d7093e72bfc4b989f1961a20ac57b49e9995235d24f2cb0115d210ec53149df81e63a4a4eec0b31f7d276e1a58fd093b3143c4dfc09b1377040409649b9812604b24dac52b0a5e4152062c02b01890c9e1a3832693670e3426049b186a23fe24d2c9350dfd268e295852d141126860558d12933f3fec02a4991871a43024c3c09300aa0034791443d8a5a14bc21e4983811a04b24c0c49f08e925fe0bc81c51a4525f63b2878912f703a4807494f8a5614c40a5493f807a372a480c5c50b7a253c49f89010c7d24fe49f85bd1b1a346c0be8712927f07a413382bb127e0b8a4bbc6670cbe1b5c36c80fd1e6d1fc6333852b0a5a197c3f886d692e314c42978045015a00624b6c761024125ae53e8a730aa62a1a4adcae10a6a2a5a49ac21f1f8d241e5868ae30a6a2a8247ec8fd150d178634485e08fd3241c55b41b78cbe1fa40db8d3b12b625ac0c482670e2624d24b5c7e9036e197c69d895b0b7a1bf433385c5123624cc321896d0e2639ec07a875912e225ac6e882e292e31fa40db8e77122d25b63f481b71cee197c69d895b0cce19cc0be8247122e25ae295896d055e1fa40db865f1a76256c2b585cf1efa255c44b495b8b8a16f431f89591265255e742917f1e9d24c61aa85a28e23062438945a3830e080a0dbc1b70e2206243f486230b8a173c29585bd0a5a099c12f85a30e26282c013834906aa24d464b893112d62a4c56a8ad715a6346c321890105b22a8c53b81631b060e841d28071147924d62e285bd05a6190a498c1b704be269450585cf0a56325c49a4711836e1c443f4893112b6097c4ac895715b1256e0db87110fd2173c12f895915b2325c4b54931836e1fa449889598b8a16f4169863e926306dc38885cf0ce614ac56c895914162a7c4ad8fc1052e25ac49889a492d70a8c150899092b71c440db8a0b153e2b640d48a3292b3097c0db495794163aec4d2494b8b8a16f4321474d945a2b441bb8ad48bc317843a6491d9faa2962105c17d02bd06de3f481b70416199c339894f05a2091a105c1b7123a1fa42e286730b7a197c4a582cb0c7e08ac48d8cb90416245a4a5c1b70fd224fe33386730492091c07985c50a5616f429686430c7e0d4c04d817d1e6e168a0dbc7e9129624cc0db82071f420ab2499c6670ce60b244a78246836f252c48e87e90ce6197c0db822f1fe20b24499893e83ab05b40b88a8e836f252c38887e90cce17142e78673055a0ad46888249048e02cc6898045129e07544bd8d2302fa06da4a7c52d0a6207ac0f4815e929b0aec0f482e2929719cc33387e9129a07a40f58d23048e0abc2e78c97123a252c32f891d0ce608ac4d2899105422b6a4a6c5cf192e197c48e867304560b6c1578917129714ac4a58935926a26d24a5c52b19220a8c41a8a93196a04ec7a789b09267292c48d491d8fd2171429585bd0a6220040a5863e8e23197c2b58d8b0e210c9e296852f089e0c9a484ca8d0a6a2a92388c56b0fd217142de863f0a561c4450b891d0ad624243f44711923a15ac3f4852d12661c4450f890992962bfa388c91d126624242b787e90cce19cc295852d0a62197c0f581e90282348c12382b5059226cc11582a11b361c424a5c1c301ee17142de8d5706a218f249fc5c50b7a18fa48ec91d126715ac2de87e90b8a18fa48ec9090a5614b448e825f05a61c441518ada923b15ac49549098cbe15ac2958a190a5a28842b78d8b1445070e33386730a5a14c412481c31dbd23f653d8a708fd3197c4bb87e90ad6362c47e47e9961a24cc103891d12ee199c339891b1fae1fa412382bb121232e4105493592620a745494909853614ac484876b12d91fa648e87e8926724cc48b891d123619cc29585310cbe052c525822e9267197c6c59192926304ec50c492d810a33c21cfc355073d))) (q (ReplayFast.packedGroup 6 0x1bd2001c1f7045500060b287530e7a0174000800302992b8e1588ea495c31ab42c38adf8d221b5a56ac345076a428a569c68f1b0a1b6453582de95a31f842f786ad0b12367c1698d8485ff180417f445982a2404c8a68458935f18442f7863c82ef05dc89b458d995240fa0aac1550b1a19620adce891a5205f40ad83210d76185c4d784592386036407b83690d260f2a565c503229618a2562c1dd21d12aee37191f29573031c009813e956f119473d47d18c020c3c26b87d08a3f130c28f4ab58ad6362a514c6af0d2235922c9c5ed09c60fbc6cc8da10b2628a47b58d5695671abc8904aaf8da60b923dbc4b52301180e354830f0c0613441ae84130f6e0eb2556c6ed0dd60462555c32f059d2a9659c81a517e920163748d4a8f7f0d4440243df81c6033a030c03300ee1cf43df806103ba0f7a551c6af23ed2a368c68a8c9477040451d4a9f81da02c2097c0a9025d0dd636f8374953b1a146ec498d8d0a26323c1c5e50f05291621289b48097012c522466f8cde053a500c6ed1c8d0e760c6839c92670b4c49947078e0e280254dc0f3025914f6298853c952f19fc88e49898bc62622526c67b1f11030606f80c0933b02944ce4a31812228c21b6c32f149901a61b6806885270714149471f85821c7a0d9c1f703652a4e03b91fa8d370024728422b801208aa118c009046108b6004822c8cbb002434d42198cba197c330865b04312a3e15d81e502a60742546c2ab1d452a1e352918295073f4466a4a7d8dc234923fcc68b0ff11896371862494f717748934a6b86aa061c6b04a65a04e13fc89940c181460302531c37713ed298606f80a3087600147f34a5f993643c228ecdab1f463ddc7018d55068a0d1c1cb907d0a3929160cb909a847f08fc33b4a4381fa3fe452186af090d290e07e8f02845f00241174a419ad2260224dcceb093528fe2c68d4e880736f4038806d0812100c0238613213d25761d08a0112a6131c4ae4a3d887635e251dc7ef09190c46074897d0161001639f87a700be00141884a33866e021c076872a94630ed40364a2f86e20b9c181426984d23b52515c03f0946045a401c6a30bfa0c3c2b8855510060eb2514c1291aad289e1228e75049128962fe83d50ae214947b78630928f135c4a349fd9f463aa24fbc07f2095053e07e814e93cb457405349db82ce096c82180d28357177c0c581dd035527165f88f59189d25fe3478d8a823b004408e496b81ca0342034c19500d2013a36ac68f0ad615b436a895f8d5a24824adc2c10c26064c0e9411b805e046c0c386d692ab027465d811b0dad162e2c5863c803f1ad400f494983ba435249fc68719f9249e30d8909857a434a47ecf4f027632d43bf48378d6e3d4a405cc21166a06a45f547e98bde190a3f2c1f31db91f862f7868f0dfd1eae1078b78892b0a7c24a477787b231aa1bac2a30bce149c09d87771912324441e877906ea202a3bbc7e5107632421bac375035d06ee15081ba8eeb099c36d461d82921872315c5fb0c551db62f791f88eb732446c08c888e930bf409d8bfa8e87321c64c857e8e3f34fc0fe87d91d4d1c2e267857e8e13149c6b645538a121c6229bc7e1093114d634285db1bb1132e2ed84cb106d149635085711991139633d8f90892f149c40387750db910e63448de288570c9423143bf9df205743698244873b3a1414e8776858b0b14419432b8d7a00240fb80a6860b0bf464442cf85d200843d68ef106210a4e047916e852305f41a485610b4105461a18304829f3adc0049032825f03847e1403b9ace048200fc2bd09c9007626084970979001e003801f21820e34799803b0386001c00f90c1071a3ccc00e82d900772ae403d8a40803f00740038075003e00ec09789b505ee19c42e786730b7a006c75480bd01fe0b3c16a82930522046201dc1c3000e3ccc01d401f803a001c03a801f20b203e4339852b0a62197c00d80c70076433c16b822a803f0074003801f003604be16c803b9fea28ec03e8ab4803f001c03a9058803b001c005801d0016001c00f800b000e006c51c807b14ea14c429590cf136a0bdc1a988fd10c100e61d88038803f00347f68a82803b29fc03e8f331471006e298852f1c99001e51a812f02a2001c040800b14ea01d48ca8081136a0bdc3f44007838628d403b800b000e25fc16c8a38800f070c01d835302a2043421e800b0036007c00e89b506560b645408a7312d629f41748437062a416c3d58007029d0cae0e1800b05b22972086c6670ce2043422f403b946a0204041800b14fe00ec55a4151825e01d44dd8150839317142de8f370c7d05460058a88825f28d4005812f02a214642898a8282a3020c57b412f946a020c3338671025e117c22e84e300722bda097ca3500160544097832b073a072452e851714c50e76540851715f10cae4da82f70b9a16f41ce8517151107260408077001626d4295852d039228e453a8a7d06a625fc21b896b138a0bf44fe41c98a2e2c12097ca350106002c4da82f70b9a16f41cc8a7f14be2bc4579850d025d054651a8077010626d417b85cd0b7a14b4297843d06560e6452f8a3f15e20efc097caf5086a26d4295894905fa249a086c3451fb900ee16c81c2801728f4400800b00fe28f403c8a2712fe28ac51489b514620d4c5198535007628bc2a9852b0a5a2592005ca3d0016) (q (ReplayFast.packedGroup 6 0x8a436a81a117e63d5c4e245e38b6e32f448f45b78a6e0e141098cbd10c2166e7a787951b0e0c121c2c385020e004c2cd89950b6e17ec65e899304261a3c6c582bb0ad625e40ee8f5e8b6f004c2cd868f0dfe16ec48489968b372c9c0098107110a084c0098cbd0b3622040c684110d120bf431287cb156e10a22cdc01310e9084e1098e7a8453051c7ac826f0db5084e3478dd7113a004c29b8cbd0d1e375c08386bf0b3616dc23c8b2710ee226c44488a51142134c3538213045116de3478dd7002614dc2db459b802614dc3478dd70b3616de0cd890c8b371a3c37f85bb1bae1c042848de91155166665989028adb07cc135c29d11f908a62fd871483f70fc41f5802e8297134c26a88ac82830f641e788b6818b236444f83d11161004e136868f0dfe16f465e8701020e1b9c11481fb045a050472c86db0296060c2d08013018907ee33581fb029636120a0c229201a053c07e80130d5e0504135802d0a2a121a114c26d1e9608a40a78838835f07cc0d74537855e0e12299c027005a07ba27dcbb5176e189c5de441f96ba2a4c5a041e389fe2e920d7c1070d1e362c8c5868f09761bf42eb88a50ad61ac40c6829d0d7e228409d839d0efe3a143c187f903c2078c65a87fd01d20a0c3bd825b035e41d43c343858d62099c27d424d8bbe04ec3bf855512bd066e0cd88470f223d3c593888883db099c570419b83da066c49388aa841f15b44ab41ed8336041c0f681f3053a3d3c65a820f13a6177c1268d2b13a10936103868f0d5a185c6ff81f5139d083e7a78cb5053a07cc10381070d1e083c12689cd09920bfc4b786ad0c2e07d44eb83298bca37fa0fac6ad03e909367a78cb5053a07cc2ef89031a0e34ac264869d139637fc1338ae11391083e7a78cb5053a07cc10381070d1e22942ef91ff1a0e34ac34e8dff1146056c30b81f5138507b60cd810703da083c59389ad23fe269c695815b1241083e0f68107164e26b44d484c9120507b634789ab054e1c7a0cdc929124a066c0f684cf1206083a0f6c10703da24ba107c107114907b645583d50bfa330c0f688fa83eb161c68141ed8bbe3d3c3ca87f71a01066e492819b167224620cdc107237a181c26789030e2a26b44e3869d0de9041e73d897f18ca39dc2b58ad1020e313c0cd81f510f2220c1ac85e5031a1b9488f87f31945066e107897e820f099c3478d8b08ca31946278bfb0fc20a6c2b581ed079a041c2f1868919460bf421c87f31ec2195c0cd420f8ad631946278bfb12ad066e65a85b704f9041e0838c65189e2fec73b819a83eb041c73b890c83db166c2f787e10c2236c45688d1b0c8607b416486cb005e03dc513419b92ae21da083cc650a662fec3f082a71cee17bc31186e706e2041c1d08db11b660f9c6c9919705a60b5c1648d571eb203740cd89b5158e2a5453c8add001605b419b8d5a8337184485090e722aa415400880170335041e1338e7717f6313c63290910eda12d44bf856b020e130c864895312ae245c383811d899224da083c10721221db425a908309e9041e63285331cee25fc7ac85990eda12d41b88bfb0d7e1f8456882a70bde1b9c08390551f6a0e1c1c883851fa2004400a8017023a346c0cd80c9041617540fa8637049a083c6008c0316522ec45f383310106059c50d420f82da083c6158b33176630cc19880831435083e0b681a5162e2cfc59e820f01120cc4325424d97de2cdc0d28c1c820f312c34781070d5e1b643f08bfb1cee3adc0fa824d18ca14cc73b897f1eb21db425a8c090d7e1f84153816d041e09743c387450ee604645dd424d9cee3adc5c341f583ea03a40768b7f05962dc20facc4116f60b2c0738bce820f39ec4bf859915a20ca463285331cee3d642cd856b0eda12d48488c4f17f61afc3f086e70d963adc24380dd01ee04045f88d7f144e0b240fa892d020e255c4874107989e2fec35f81070fc107d60af823d002e004c20f8ebe820f041c6088c43179e31145cb8c1d02c60cbc04290b2820f0a6c0b681f5020e305460c8c1716ee2f0c164832f041e303412e8085049a1e2a0fac16d17362e845b48b8f173a0b24197820f172609740428cee820f41144ed80cf082607d40838536925b2fdc5f78bfd177e30045f382c9065e059c4968be8990300b4014848698cb431c4304c4f8fc2301e153885497e317bc5f88e7a839f073c6de85d497f71f8415385ef0d1e0abc6d38e7b1b162fc48024bf5a00621aa5f8cd1b1b3a026c0808f36877f09141df817d0b41191e095812917e23cdc24085190c8d2fc609581291f3a3cdc1fe8f9e97b30ffc1fe82710db618ec1714bc187de1482351c1f704c208ba2aac56d1d0910c63518cf30fce39e42aa84310d8509ae0a0826b23d12b4e46d88f307b222aa27dcad305b90dee208835b05fa3a747b18b810ff613ec3d9837a97030bf46f08e9c96731f3c4354b27854e1a3c38fce8b0dfd0b0625991e483b318640c982c102ba34fc38f90d1008a0762584c02b1ca506260c18189045d2be62b581491049263e30085fb131d2bd6177830695e701fc097498181ca0ccc21b898095db04946b383de8fa7039423a87d312d52bae041904a95d31a7c264870c8e87133c3a145b98a520c3c2dc415b882a13a40ad480387a2200a573c5fd07aa2b2a3a9c52b0d2219da37ac1fd0d1e37147be414d854a) (ReplayFast.packedGroup 6 0x225c44688910dc2103c8ff84cd109621246c387c9041e224c5708921038e278c88483d9041222246258ddd09e502be0cd81ff034a004c153829b020e1a3c37381e7112e22342fd840f015e2484294814703e239ec3588d8b08ca12042b582f30fa2222c10985a103da054c15d82688427069400982a7111a1a9c3478e211112099c7098597096614246bd888f0c0a134c0d782af1bf5051e353840f0dc21a3c71088890d1a207c39987db0fe609bc126888f0452224a057c013054e079c44b81a5111a1a9c20786e10d1e3884444819b0d1a07fc13382ab0dce14b43568ae10db202bc0a38893229a149c09d820f05fa2dd45f68f5d0fe5079e3478e2110ae069413381ff03361a343478e210dca07cc2ef818d03ce12cc1098329117e10441ad8a8711861ab457086d91b0a0be4460432983ce12cc42e8329034a099c0ff819b0d1a1a3c71086e503e6177c0c681e70966084c207835b06f72a1c43143298026069413381ff03361a343478e210dca07cc2ef818d03ce12cc10986a7081e0a6c3568ae104d62182109c68f1156232c4fd88d506b6084c47686ad15c21b646c288e505f311942b58438842714a42fc912a83cf06340cd81f30dca1a3c710868d03fe0694009829b0dfa384c2e181e71156232c47282fd081e149c64487f30ffa32d4399877b1e9e1aa44a486dd055e23b4109885083cf069442d81ff0bf6384c2ef819b03e61a3c710868d00260a6c20786a71cf61ac46c5848304d62284194852911ba163c6bd812b03ce0be432a88b3108e07ec28f871483cf04ac13382af05620b8c0f3885086530634372881f10361e4c53e8abb050622cc89488cc84d707cc372826a838f119c8ff84cd1965055e73d82670d6238240d2848701ee04043478d8b020e3ef400982ab0dce0aec1df82e3048a17cc7098fb1037e055c0e3854f09361754181836f0975083e74285550ad6083c49042298966384a0ffc1ff020e004c155891283ff08a4346832903e61b9413381a500260aac083868f11e6231446f8e7b1b16103c35385f315c211942b588e70a52442440d88210f261ebc3e68f4f104a10a4157814905ee3b540ff913c84531a3419481f30dca0694009829b020e1a3c29388f3118a1ac42f28dff081e08a2194c013054e041c44a426b8a4e09aa137c4d3106109ae3998dfe84531a9c39941e383c62e42109c1db1e5907d60c785b883db214444a876b112506be046808f05c5069600982ab03ea06bc48681af00260aac083888504260f6408381f50d5e1a3c1148c9d028e07b417e84f917fe315c58490c11cf62cec23e8955034a30a2114c213035e13e40fa86af00260aac083868f0dce14ac2f98e130976105473d8d8b22ae14f4232856b0a9200441b78a5f192612bc26188850bd609ac44341ed835e004c1558910835f084c27c81f50d5e004c14d81070d1e08a40f68c9d06f6051c0d783d904de1004430813b05fa2fe2137c6af193a07cc0c68dd504de324c08282830f2a32d43fb832911ca2ad47a8426f8bbe13e425d8749119a239420885fb238e2c0c55d87dc835f1abc0f6814706f608a40f9818d042613e40fa80130536041c34788a102760ca465a8283020a09bc64981ae84df13e4200889907aa30120a3c0130556051c7ac826f1b090dee009829b042607d408382290d1e07b40f9818d0d1a1abc45288df0bd604ec1948e9d06f632d43fd88d105061ecc0829093192622da0f6c229031a1b9410984f903ea1abc00982ab020e1a3c373852b0be6384c0f684bb082a029c73d8d8b22ae14f4232856b0a9244f400882f714be38ec64984c306fe25bc29488a5116e23cc2f581410c0e20321bfc18d0dca177c27c826b11562b4c47688bd0a5217e4406426b8bf62b9c56583d9113108a660380128427482442f41f583ea424442f41f5820e219400982a710aa177c0cd868f1bba004c155829b0dca06341098cc31baa217442888590bfe07748a4835d0fba125c892886110c618540fa42138d1e377442e819b03e6177c34686af00260a9c347841110d613242fd85b30d4a39ec6c5886308ca15ac2c38ae710c2216413587d9200906860be802e8337004c155885280271a3c38081a1096614dc37f85d7020e084c5938013033622444ab856d0d5a235a0cdc213002604ec29b868f0e0206842598dd7033608a408385370342084c59380130d1e1c042598dd703360dfc09d868b0dfe16ec17e8e9d112e1fec40e87cd131622321bfc13b0b36225474e87f30ff631f43d991ff1a56424c446892102b6222a114cf4f0f2a361c74e40138d1e004c6eb8877164e084c293868f0e02068425980130a6e1bfc2eb8cbd1bae08a443a887f0d120bf4372818d07b20e141c08c7d0826221c66186ab10da322c1bf887888270f642fd91ff101a34ac43d887902b6220a1c2cc5122a6314a185c15122d20c2a114c013020e244a107c6ad1b09068665e81a1119a0e140d085370d1e1bfc2eb810711a2083c593888e841f083c2b686ad119d068659381a1042732f443041a183421b8c1c285370d1e1bfc2eb821303e63d3c13587930d3a1aac35787090826232a109c38502760684109868f0dfe16ec7b184c31bd2225a0d0c21306b61b8c1c280130d1e1bfc2eb8cbd1bae041c2db85e30a4e1a2c09d88950bf6104417e8e9d170226243f98465100e))))) (q (q (q (ReplayFast.packedGroup 6 0x123427084e71a62119430140739cfa01ca246c485072b00b424684e1023200b4318803f091a142428784e10d561ba432a86d10daa0e5450246d58caa1b4c36a4655805a40a435586548dab00b4246850f0a1218c477480950e9118c6246850f09ce18c42848f0b0de918c6246802d09c21c848694323936a35dc191832f15c9169e4ec82e28a6b128c7274001979a2d4c5c88001178912366408f7b005a40a43184281807e0a2c08a40af818a31aa016c7a1091a02bc27084e70a1e1424261802d0c461b5429a8e1f0bee384c2d382808f67189c62b47a1891a02bc27384e10986424429a4307872e17dc709839b06c60c1a29ac86910ba14d442c47938ec21d8c39c8d631d8a27dc58a478b8c4e2d8a057c48504ce02ba0f7c9150542242a057c4851902330c65b862303de3ad4057478386c242d23bfc4bd0e910c2625e83088ef7197c33986711b810f3e04283ce8e0f03840768b98892f2eac5ca8627174910a624b84288d6730d460d8c47174a2d7403d86b2893b2f745db8ba516ba127407080a9006e1c1c090463184ce0af4318477787a222ea38fc8570eee217a344cb351692189c5a046319cfa18c2246c48d0d12142424246a98af631ba282c6a916f10ef61de8504891b188c344848d0e3e1212246c3510a1e2c2424646a99712189c5c1460390b21aa442e885b0c06218a3b6c0e1168a01745af476b8012087c36b474998d630ec3138c768d131a24284850f0e3f139c37ac6a918d51a2637a86888e2b0d4420547079a6e042a380c01309811a2600986888dfb2d3402e8b1e8deb43dc2c846ef999a2f32272c4e50bd221a2272c86710be216c27288688ceb19d412546df872e3c7c1b0834d15060bac1e046d590c6216c42c882d10cd1ace0718000872b432c1ca4367872e00441b38e4a8bfb17e42fe88b48d5321641e88856872b16f42e68394845b07dc11642f19f62389412342818d660bc47018280805b00b435446cb804e008c24546a98052122a345c34d05de41b2198c331067e30b2344c85910b6217c26588688c6f0f4c1ed89388bff18dc24085db1a8a1bda0cdcfcf033516a634391fc8ac705e4122451fa39627ac8e583d1139d0bc670f82f08283147c2ff40c58c4603140a085a885e31ba488286b305e2158a33ec09f005d04ce09981448caf176433e8f791efd19561618ea084d709ac4b0464b8e6e41ba0cfc5db1f0e067a31bca15143a28420cfc687033d18ce76c817f1c4a19da2b6c56d0c6517fe2ff8b6501c62dba2b6c0850ad918ce2b6808901022c8a2bdc63312d215c44b245738af616042b98a0e8c6715e47e442818b860a02318c6b7144d0c8e0438322892f021424b44298852125a28fc0e70a3d10a6044842880bb00cc0ee805c8c4b1894613832f1859189619d83351849181603a840b0ad90c8e19b8d7685e30bc4191417982f200ba240c48112c11276043849c8bff03a407380df171917960438c348bc72ed459a8a63185116e673e92051d6116de2db8c6f066a31822dbc33f0662319a2d9cb571dce2cd22cdcb5720c230ba2b6c56d00fe021c598456d9642020c5e5443988722d3c03b8b208a6f14dc2cd856c8b530f54492459b810601f4587456d964601dc5a8453780fe021c03c8b128a3f03b40708b668117022c017449d80f22d7224bcec71d862d52240c571140d10e603f8079162110de3fb86330b5218c2033c067013d10a603d8b5088270d0c01743cf80f6020458741df83be20221e4c05f0e7225b21dfc09708150e763a28a3287131a4465543858e521d3c243842f1ae90e061a3844f06ff03dc24643298e9e266a18cc5bd0b9a0e62189c3a520c23cbc1b642f981061ca439687390e6e40fc1e7805085e702ac79141659826059460f405d824235ac02e427d886e3bdc1e4831680df0ba4037426b92e60f641ea89bc836b07cc14e839d231e1fe2000c1b5000108fe222823e84d30eac530424d96ae0e9461742298b5e0e9c1d18b58843705b40b88bea8427202c0d3c1a71549083e396873d207d08265ec83fd07fe20bc13881eb05c507fe004852d0d763bca0ddc18d037507c6004821a83db17a424e4143869a1b34368814315ea19da0f3c2e90f3a1e847838312838f04cc09f41a582ea03a477f419b8b9a17141e24157812e0d2c1c441478dbe3cf209ad1c119321c2a083c0292351004e00982bd04ce004c3558e090d1e1b6466181a5020e434c38e85bb23f2142465b84870052040437740af857a0b8a009c19b03fe099c0d28013054e1a3c0578147026a071c46085df0d62055c5fa856c838f1ac40e386a7081e04d400982a7034a099c0ff819b015e051c346829b0d1e177c13587e502ae21c20e3c13500260a9c0d2826703fe066c05781470d1a1a3c46588e50bbe103c0e388ed0d5a1b646c28e090ada121c2b582af02020e740ed82e2838f149c0f986e50d5243bc2aa41358336004c15382ab034a099c0ff80af028e07cc372868d05361a3c2f98ae1038e232c46d88ed031a103c23385290d52442439987930f8a09f421482af05ee153c89e8fb1026a3b520e3c26715c2004c15381a503fe066c05781470536071c46186a50fca055c43741c784ce2b8434786b11b16165c133868f0db2382405781a5090e03dc0cd8013054e07fc0a381f30d1a0a6c0ab8a27055e0c620a3c68d0d1e) (q (ReplayFast.packedGroup 6 0x1bc042836d0bca31bc6be860587220e4c1c48c5f20ca05c40b58c4d181608747cb45e582e6189c511872f18c20cec3c98391209d0db607080b10d1101be04b86af0ed611fc23e842f00de2e4431186ef1e2217945908bad16da35d43a887551ac61cfc3d3873500ea0f3c3028785070e0e841da8bc706da2f2239ad04b06e21c54200809107423b145a745e5975e2c940408b2516e62f946ba80df02e61d443aa83851446358c19d8bdb2096429c5eb406f8c4611f404b86af0ed61794788842f0e6a01d403f8085079e1e142058b1b163a0e841da838701522cbc0378b2c8e6b025c357876b0c4611f42f28f110e69207e09087c58ec21d8c3a78d63205603422f2c5050f8a02142f247c5892e10bc3e5476b8ed63ada39ac0970c4610bc3e2881f06e21cd42cc8bb501c2188c02e8013169a12f43a4810e8e6b2e2c2878734903f12ec64984008f8b2c6c2cc8b1e8e6b339c4fb46038d5e128c22190570d1e21c22d6c6ef085e13ec24b859981c202a401dc03b01a10efe6ba8d5d20950bd6222844f05ea183a1c7c86910be216434291fc812f2c1404b40b5888e2bba04bc0b50c06025c1aa905c812f180c05a8735012e0e3c81790c51dd2040c2d68598871f10bc05a8603077e0e3a2ccce4f05c50efe05a86030b32431204bc735016a025c1dbd02f1b11025e311860306aa1cd404b80b5085e0e3e86280fd020620b204bc44b085e025c78783bf071e1d241d083b721c2089c5378a8b14ce293c52347358e6a1f14327885e8f8b1cd430180b50c46431488880fd02060b8c3e28e4f192a12948a080ae8f8b10bc4164735816a188c39a882f0f4637542648c748e6b188c3a487348eff024c4dd474987721fe2301c749016a0d4424781010b33040c17186230f46375464a8465055e0f342cc43079c26444215cc307072d0a0674382810b390a1e1d0842f19563a242bd8bab17ca2ef47998a4f16c50a060be8d28816b02d422282810d9e004c5838f8110fe3afa05ac6af016a0a0436982e308fe04b4049808d085e2c1c0a78287168a30ec3e28b5e850f2e146ba8ba685030ae43a440b585960ae4357877f0dd610543a486cf016a3afc143881f05023bd46a88602903f329438f477f85960b1c00982b90d5e10bc3bf86cf17c22c1c624881f18d630ec0a7823f0a1e05c45c28ba71aea1d543a7872f0ec20f6c092488d8d6a1ba411f413590be219c435813510b1222e33d8d0a9113021c53240d381c2034a441c5df15891476258851c8337066c3f0436381f226e2180c3630601064630881908cdf11e455946698cd219ba43ac0fd19b9182e2fc860a8c9b1ae487145a990d6216442f84cf0b5116364f683d113a90ae6582847f08fa119415c8c951baa16340488271079a19322c6c58d089e112c15c8c951baa11fc2e3887b079a1194326cdd10c99163615c8dd5192a0f3423f847d08ca37442c6809104e2193617182af0b31163615c86af08fa10bc1d08623160e2e9c0a78b850b1a35d404b8fc5077e0e3c3aa8c5b044e1e9c1d9836d18c5169e42e886310d621a42d384c990ba21ac264885e8b4f1a9471742b98c46100415c8415105e0d9465288750dd64374144864d0b4d21d6375801310ea3364009887f83ee0ab243ac009055916a642c886910be16a442942b98c4610041b8809b08fa3c3c3fc86af10ea1cd438e82c705711cd6225860285730ae439a487b846a2a8a43ac4f5101910ae27a842a850319dc77a828090e31f4408c486f90ae21ac42e88630bf61a9468c47ab97d61fec3d58c1e8e6b046439a460f888a183a2ccc85d10be21ac264885f0b3221aa436c443194a13d2417cc950b5a1002416cbe1170a2ee43a4881f09160294862812101ee1d847ef8ba687a70f4c40448219706311c602897d0d2d207e042808718612076373814e8b8f171c2e883ca90170f3c5338acf1586038c405481b8d22165c36b4735879e2ee45f08c49168a412c39a8a9e882f3fcc7da841708c5204e71c904f08c5026e1a8809b0811203608e8c74901728dc545805d148d16365a28b8516be2e9c2c68d748c070f3c5f0860318751ff661e8f170b651fee5ca8a0316f11fe604887848fc317342e283c68fa31bb473647cd8f8a35d23e5cd750e9e1d8434b47c58eaa1cfc0ee8a92823b254c3e2811d11791f1626384cf11a91ece5e68b5300f600023c9cc5f0f6630a236fd0fd1e1616fc36f46fd8dfa1e4c090476996a63b9c592433186621da23d0cc35074630ba3b6cc6d18f230f2183ce13069a0c1c8a64721902614ea37acc6916860ddc62c414b92a2052c4a388ae8dab27d436a84d509a6278236ac9e709ae27e2365c52f0a5a17342e2903c83a716ec2e181d28cab021c03c8b5a8c63024470545d386aa3ea42ce45b184da0b922d7c439045308a42e985ae839f01f40448b56805b00b49004049839e012221cc943128216c449e42ef8102020c61a426184c21a8c0f882ef1fe63bac56f43cf879e10e2301c76d174d143e07380e116d5123619d833518a9122e07380ed16f90e561108f9680e7071c2ea402d805a01cc1ca86cb1b1105460a8902d078901ce016848b091a139c039448b891a00b4270850f0c0614241cb834d09f20e54318902906ce122c08b80dd0206028429b8c4917c22bb45d346038c0600b46e4848c8c63144451d46038586) (ReplayFast.packedGroup 6 0x118202bc5f50092161c2cb86cf0da611fc3578355012e188c0338445089e015c017830100c21a4c1f4809f155a0cbc77a823f215209040e88620813f112c222806580260072030c47f005e112c22286af0702027c00e86e70c1e019403040678092165c23f83850d2617d43678097070e153c1e6858700ce1b4c357856b08ca0a6c42f85fd10b2202c1c4885d082a37740f88869033e214a1c4c4c70fad0e1602483550b0e019c1c283710da610bc19643858d5e21d480686690dd21bac00a842a87030cbc022867c865f2ab477a8117022a0a2c053432d828215b442f885907aa2f745c18b41010a2e92033c0490b2e11fc1aa806707d200ba033c0490b2e025c03382879926077e00984bc80cf1b3c23f86af06aa2ab40178ef5013e019408a811705162792031c1410ada217c3d58821005e0f6c03381df10a101761e78c3d168e01745b04061888a1abc11f860f0a7a018c02386210935015e225888d0e39012604b80570c460d44030902f08160e1c1b8848f01ee040c01487a31d120e8482f8f1100920cb41438073955a0e1c1c5837106c23a241d09057043a399c2a591310cb601bc1d98072865b188c02b8351012e3c44030905f205e1e8c24781030092102c1c383711d120e8464984bd050f37c410ec57b065d01261a8840b07160eec0b48aad009105a61dd838b192612f4373804980920b8a040c3cf0b661bf43b4405780c240bc10e80970102111422589bb02d23ba425d828700ad05a6030808114961414225876d07021bbc2b680e70dde217c27f8c3502d231ba040c061043a02041c4902f00b5020604b902f01023ba425d8057082a0a1e02184ae843b0a1c5258505043a1dfc37780e700c203dc8b1838108960dc4217848f065a217c377876d09fe3ccc61a8c6f18ae31842148173059d087614380610702112c525876d06e240bc4dd842f043a1bba143c097070a0e943bf806108ca40bc42f8393072210e437c84b51b120a1c42e88671962216221cc4c3097a13a41c743a5870a0e2604b84490886018481789bb0ada16b425190570df221c21c2c497070a025c1c8837100c210bc3bf885f0eda1bbc07084ff1e6630d46378c57085205cc19d82cf0e5e31843aa83471aea3fe4282438580c20202198d03f16ad02163e286988103125c217902f13761bbc2b685ad206a1f2c282407b88ca10e4232902f10be36e4038806d07aa140c0ca87ed0baa1fdc2eb85f50af64762037c463082a12f2030c47f00de374404b870100de1dfc030844f089601bc040822906e21abc3b585050d1201ec61f8b57089e30bc56182ef089608a481f873d034a21ec60f407b9dce0212030c06f00c21dfc344406180de01ec2db849701021abc3b58505085e0bbc0308c35049a30bc5ab80059aea00143aa406185de01bc03d83310b6e1abc3b58505092e037c0408371010a0e146378c67074a01840f0872c870b0bbc04b86af0ed6141406f862702e6318477f87372096180c27d43318d5e118c330831585aa1b5a03dc497012e01bc04086af0ed6141423f847d085e111c3b680df00f630d461f8b57074e073c19f8d750eaa1cfc397903f02c2405c344407b81be021403d87cd1aea1a243aa85e50c0a31ba042c78b16b9020623f898280df11fc357847d012e188c03784450896113c04286ef062a1dac31186ef1e220dc41c3808117a62c945f28be317b62f5c5a983ab03ce192a040c6ef0d26058431187f907422c945b98bcd17b62f5c0408aab01d22f440c08682862b1c5420080910b8e13043478eed1b090b3e39580210f3e1eb418a423383e208ca042c623012e0214037844f08961abc1678715080202442e3887b1b0a1302197cb491dce2d8a167c62308fa025c0428f110d5e1dac1c3837100de113c225847f065e2de459a8c2f18521894073807f0ffa1fe434983a102c20b3a197c6af0ed60e1c22783311712319c62f80e7065e0db60f091c886630e1c357876b089e1234198836c862b0ba4783831486631114073848b14b60cc21b6c17323910cc63688eec810b01bc225844f012e1abc3b5847f08fa10bc04284bb09821bac43d8d8482d316dc0b440858b6e1414073876d06e208741c88793010a30d43d08c3f185e021c27f81e7222902161b8876d010a0cc46378c6709fe0e8c4c243318b6e05cc3138c61059e3ccc114421d8b6e141407386890ada08740b48c350f4213fc198421d98de319c27f87bc82d305cc404406f812e1abc3b5847d0c4610bc03781690dde2e447888785070e2c945b98be5179a2f5c06f8d7502e602043244169843a025c311806f0f0a0e2c1c3838908fa3c44357876b08fe10bc1b6873501c22de459a8c3f185235d403f833b0eaa1fec74f8385040e2fac0b48233181d1cd623e86af0ed611fc217808501c20dc43118f110e6a207c5a447858d5e100425d84c109d21bac20a868f0df6118c77a87d10766461a39ac08501c2188c7888371070e1cd440f8b188e6b05cc04280e11aea0e143a7833b0ec202c459d436d8ed6143c58d8b9500fe188c5d5817306da1d9c058436d8e7e288c5d1836d08022b541d0903f16950db61c39067173d0876357876b0a0a125c070842f1aea1d543a7836d186a30fc043833f0e523a7c0b4817517d6303c60f821d1f610db624b842f012e1abc3b585051aea1d3c3b0875501c2))) (q (ReplayFast.packedGroup 6 0x16ba02dc46500b6043c120880c80af17242dd84bd0735006e2e485bb2162415c1cd400f801e130c232838e801f000416482d705a6001c0ed829b085e3e3400d8057021e40d485881410a6e01940d8800f00ce11fc6f340678c6e217c1ea8943128a25042ed85fb11163d542c181e309fe1ca47898b5280cb00041648f8d0c46041c1648465091e017415285a880bb3cfc15640579f1a10bc08e8be318da2ea45b086550e0e034c3a78761024a0f5449b8943128a293c2ed84888037113c003822910b1001e311800106a23eec78a800700360a9c02b84e90231015e8f781188037006c00080072162188c1a882d71e2a0dc421780570052037407e847f00ba2e9c5c28b4517c201fc042405da162188c78a8fbb06c20e2c25e86eb02b6169403983bb212d015e000835100360b24169809d0ac5006e00080f706a2027424780f702f2114416482d30236198c12340078c4600041a88fbb1e2a0d841d08371013a006c00386e71c2615f418385f71d12123c083861f0382089c10e40078c4600041a88fbb03b60a6c6498dd5079a1194264800710d1006e311800106a23eec78a836107420dc4788838b070e006c37386f900260aac2478029020e070430f85d5037e071c694854f00ae087200dc62300020d447dd8c930979001e2ed86f7107a20fc3fb87250c5e140c2fd8962800300040038623003627c41a880971e2214ac29882ab004b051448240078002199c00d89f106a2009441589b50a5614b432f829b08ca01740328b0d14420cec00385ff062a2a22003c0070a1e2022032c62313e226d42e285cd08960c9c3f583cb01362afc5868a8914b20cec073836c804b1dac7fc401b8c46025c00090cb0cbe16f429685d31f7a0d5447f802f0cce19cc009801b206a062425e89e50559006e31180970002432c32f85bd0a5a174c00984c10c46025c00090cb0cbe16f429685d300260d547de88ff005e006c4cf84bd0632324c784401b812e000486586230cbe16f429685d300263c1447f83551f7a00bc4dd8065048219c433980bd00ce0c6400d819b0049019e1aa86670cda3c443a4877a80cb188c04b80012196197c2de852d013e174a024c3d90b19003e5c1841f13d22e92000c0970002012408090c500ca1abc3678287002612f420a87d11caa029c00740658092000408090c50026017202dc4c3071d003e35182ac8003003c00083b700b5018e2df85d10731016e04b800f000201241aa8623218a444401480f70b4a1ae402d84bb0982128c409806280b7003c0248001218a040c17182890c460d5401485a50d7203dc88880970bea2ab47278dc7082a0d940ad84630f46156c1cc854122b50096214814102c205f435987b30c6e2022007c025000240bc02d86230092025c0128001222240bc1c8839300ba1be41558055001e3b5a02ec09708ca090425e84c319260e3a02bc59d0bea174a012c04900020d5486280f7205e025c02b805d004a12ec18184911926004403680c509390096024835500023fe402b90c501ee10bc1b880dd0049017602b80490002431431183550052169435c80f701ba444404b8ff9085e017425d84c100c7105437c86fb014e153a02ec3710049015e0248001218a188c1aa80290b4a444481780970f461c546498d290bea0e1c25e86f90556436a029c0371111011e0488714804b15b401281f102421d843b1874f1ac6011c5b587c51631011e6ba8b8b15d62c6a000c0010e02025a012c56d174a2f742cc8bb68003012436786d30d5e0d5404b862300a600041c580250b42015c3018aad065e42a42ae855b00c6011a02bc097013e188c000804906aa11fc02980250b42017404b8f110d5e0a1c1b8846500ca130c02b838e80cb0dc431183551e22090402bc4b500ad017669483e90341009604b86af00921b3c000838b0c461b4c78480250c062ab419790a907660174031c23f05c501760be80478d5e19d42314025812e00041c386231e1201241d080250d5e1b3c143838307160d5478883710da6324c25e86e7008e05a40a0808080af11fc34986d3101605041e7862306aa1684367842f03e202041d08057088e336427a8d310c2a08f41cf40579c6e257402e4047889e112c17a8047215a013a023c3af008e0bd2000c0490d9e11fc35783550002015c04b809f00260004024835508fe018c045809708ca019c25e406380a6012431183550002168404b86af050e0dc4369847f085e15b40f88065088601bc373842f065a34a4119806280df10bc1b884bd19260cb2032c42f06e239a41964001812e1abc02486cf050e060c000844500ca21c43e886a31bba0ab2032c0010896111403280968003012435786cf000201bc01f832e80df025c00084651e66077c033cc93033d000604b86af00921b3c14386d302fa163c0b0805306e20d5403380010c060cbc20b8011009a39841cc83c70df60c94037400182820002033c0970d5e0124367828700ce0114197428790ea2074332406780920dc4369842f00ce0cb20f8cb73164a2ebc1df8b90800315b4359800107a6020202bc32f007e0e02029c6af00921b3c02b859706aa11fc2fa80970722153c0178053065e019c1438443014e12f427a86e703e22012053c6eb014e07c60f88e24850f004c120c10f0979067e42f885907aa0e2424e4067850e025a030d0b5088e) (q (ReplayFast.packedGroup 6 0x14b432187c1011200046404089858e099c2e28089065a05ac19483550cce14b429784f908f214242a98ec90d960c540a584b305b60622196c5c50a5616f429688010306190c3e0432984ce05b2193c6670cda121c07b877a8647173c3398319855a0b2414c416d936a2a2457b8aa114b229b4566816d073a1dca18aca851592295407483228627052c5854311936a0bdc2de853103023992044c00b14fe022453a42ed936a0bdc53b874d145a3f84534416394e2058c53941d595ae2914528416b85da07540b58a90859f27fc167430b936a0cdc19c8af08613294c52442b185620ab2183c3530dad0bd62de865f13490bb60ea8ab083131714339852b0b7a14b43ac85a103120ab216dc5cd0a6214bc089909c859f2a040728a5c858f199c32f8d6485732a9c0b18a9885630b1c14c400384be000a02ec5c50b7a0172145c5c50b7a0a2c31f42958b8a16f431f82e305171c44321416583ee337c0b282448513086c39841658d7644dc117405d889601720a2c14502c905ee27684bc80bb01741bf411782f60922026c04d094a045a143c3e70981026604c919484c713c484c84f48197024c07f402b99723f6c75b80cb0056098a125c4db04961f8a136c26d18690a06357908f08bd09b66178b5718520c4c5da426b8ac2082a132c6c1208d098e20a845b08ba1ae464142618032370c2ba413f874e3b1206ac183027d032606580c91d6e035212ec33d08e9093e081848684971cfc81f40578562015c8ea42418986466211fc30d227d08f62ec8720808718447998db5008508ce6b7858a845313548b287df109a15fa0d6c5df03ba062c0d642278af2195a10ec7c9152d07c60c782b10e1d05a61e1834902d107be176830a83cb19ec361417f84be0b6c001822d02fe292c89b824483c71f5423a41df82923bf20e5c69f1c4d07260178d57147d071e7218d0e838b1e5c4278e26838319ac36c41bf80fa1eec762417b82f6093a0d7c5791d09067e09c813683370f442ca417182ba45f20a3c687028d05be00e84a880b70ac402d881882d317042e4863c82cf01dc772414582ce05c46074141936a0bdc18c413585d6150a092c181027d048633988010461047601580230811046e01a80371629034e06981ee820f162410540dd87ce184481d8fca81a70a741518922818b1b6c36c86911ead0306358907a805300a474940bd8d0e07cc14a40b5912a0a8447840af910a23c414f8894814f0024779409f9e261d8204dc0790791025e1948760810b20e43358c9e810318ec172407b84ca098c01740738cf63a32037c46f0e85019e01591e080cb2184433856f10c501664d1919280873ccc02c90c100860f1a031c6110fd10186048840280bb0d541a88640809318441e5400f86aa0d44322400180260004357800f0cbe017436b89010b8a173433985bd08fe11f40308d570c86092c0e4844b142e0122030c00f097a2c1202ec6d312b1015e3cb908a801f11f423f800f1aae0002024c415235d006e68f86f3106a194463e8826801f0004024847f001e006c024c0570002012400984c109721abc004826d0dae081c0a786bf18762e14624817101d209743c387450d5e053c5c2820701822e9c0fb84451d7d016e6468ae280af00043578013055a002413686d70be212e402b847f1e6d015e1fd805680371b3c00d400f8c8a374400740578c861abc0a7832b04c20c22024c0130559006e357907b088a3ae2007c2671f4100060008864800f063454340018002001c400852b0a5a188c16982d70fe2464c2b9800f136a14ac2968623085e2a845668a8923262bdc0b780ed001612041ec84ff059e02d4585400f8c461fc41a8848f01ee070a003c00f0002188c00386b500ad001e00d800f000e000431182d70026016c817861f0092325470982811d12217c32784c310de1b9c2fb82270571012630f8013205e1b9c37d8049088e13a41de87830975012630f804909760dac0e08fb280930d840e084608037003c0248449003600043118057802632fc02d401b801e012402b84470986001c00086230026384c02d91111eda006c858886d21d9006e3118e132222119415c86a90c4609ac00d8a0d0a3d015e00786e70092112437c814f00020b5c221800705a60aac319805d096a43b402b405d89ea012202bc0c516822f745c18c4706223012024c00f002600041648f8d08ca04d200dc0490b1a0f544e0400f800e003c260871e801f000400782d7000e006c02e84bd17c22c1c79986df00ae3c7c1cb8b4508960d345418ba71a2e2bcc5dc405d85a60b240d783610dd613a464990af008a079430f81c1078217d42269063065e11fc32e401b801e0d841d0800105ae001c217805d16be2f84030844b088e2e9c1e28a4f00362ee2030cc951baa39a42d3405d86c201840008623097a1bac20a84e919263ecc1e190b11cc2113c226841700ba0a2c3a9805a80bb0004164862300ba016e2998107091d003e0078007098202ba007c001000e003c02d8355069a11f403284c3108a3b840e581c52376018c03d4065800237b47708241072d016e0008007001e35046f688451dc2072c0e28de708fe0d9c25e82410dd6130c22484470ad201ea007c0010592001c007834d00b61ad438d91590611016e003800f08fa0d341aa83470002188c232805b21620e5c82b85331eda) (ReplayFast.packedGroup 6 0x224498835300b101c601c800b000617142de899100e218f4001800b007226440478071811224c402ccafb10bd00e602e80890006002c01c87130306264448240398b8a16f4321808900b22c2c57b84ff151100865868089136a0bdc339852b0a5a241c11882111331002e005803900422644027c801035100e600580030112013c01c82d3004226c44008089136a0bdc2958aff120e238201cc071016a013c010803900162644333866d011e0b4c0f581e9120202543df80f71ae61dea04ac089136a14b457f88e914b2109455440718016000c82b82be80430224010804f8016022433386730a5614b42ce804f05a20b644808246809f002c04483531262000c7e6885e8017002c02780f900063744038800b009e000c04480950fde3fe204ac5bd0b8a18fc04489f112e62bfc7f58363120901c6005804f00060224296852b0b3a03e42e285bd1ba2190a027c04f00ba0224295852d0b3a0a2c172404f801601c404485c50b9a173c2de8643052a14d44c880951342284c027409581120a2c48d805c80e30224295852d0b3a0172005c00b00bb02242e285bd0c7e3f92005c08900160d54101817d000614b4295859d00ba088c76f40258b7a02242e2852b0a5a16743218991011214b4295859d0b8a16f4321871303062412001c003004a0274038809507fa335c6ab80f10385025600185bd0cbe050437f8071004a0d4c28980fb15fe1714333850b0e32144c0448a4b012a043425883e5024103ee00185bd0cbe050437f8071004a142c28980fb030a330404a414180e200941698a18804b000c03885171322009414782e482431b545854025932200941128904804b14ac2988024812b17142e68671149612fc08684af087a25c477783cb23b501c600185130015000e0018071011224c40b1408f81123f92038c5c5000616f43ac80948007000c04785bd0cbe01c437f408f8006023c17a822a811f000c25b808e816b0a9c6e34095811214ac296859d1fc9023e2de865f0dfe087c15582a7059205ac044852b0a5a215443080650369000e05a808f0282000c28686670b9a19c425f84ad0fd6277c3f080951f0902d604780030cce19cc05a82d105b2092205ac5c5011214ac2de852d0c8606dc2ce82da812b10b40b1408f8006261c005407185aa0b5c0db400b936a0bdc48e4003811e002c0388095197202d44008002812b050410f8801024208440b5408f80160504290808f059e002c03884f90b9e19cc14b82ed031202540e18feb0351025604485c50a5616f429686430b3a052a005c00b1496025205accb904be06da04ac00b1f8201c405a81c300e2002c7e080b5012a03ec4cf40b58b9e19cc14b80890b8a14ac2de852d0c8616744f888ef016a2b62005c4f903aa2774184830b0a5614c410f90cf02c605b411c800a82c70224010c5c50b7a282a005c52b0a62433c04485c50b7a14b42ce86231e6645b41b88021001629fc03e8a38804300840b181270ece1ea41f182b8804300846bb87c307c629fa10fc089136a171429585bd0a5a190c2ce88ef15fa109452b41d580e2062429084a30b9e325c08c418980e2173c3398297011217142de81890386282c044852d0a56167433386730b7a14c41668d1b022d062604485c50a5616f429686430b3a07540a5c9f1016901c6290814b028201c4047c4a3097d01c60a58189043e0b4c29081c30b9a173c4d0804f011e20a49018070843f173c33981b7043e334415841898282148425f84a302820afc04485c50a5616f429686430b3a06220a5c14b126a08ae52581c3036f02242e2852b0b7a14b4321859d13e5052e29080890cce171429585bd0a5a08ac85885350c861c6c2ce81b713e2130c0a5422b8b9e19cc115880105a608bc18c42bf900219cc169822f064508ae04485c50a5616f429686430b3a27c4432414b8a5614b44b7897508e2259a044c14b01120b1c28c89be82970b1c04486670cbe08ac18882c7060e052c11582bf0111052e23c814a860f0b1c04486670cbe08ac183831194d61b5a183c2c70112145411582bf8202199c2e285bd0cbe1b5c32188ff025908ae04482d9060d052e04485c50a2237a40a5416b936a14ac44082fd10ed022615f8267011208ac0b58b04845719cc400822a82d70afc333865f04ce1b5c1a987f10b7a26d417b85cd1db205ac7d3839912ee42c40b6416b82d6197c04485bd0dfe13020b5c2bf0cce197c13386d7058e0d540b587f083532b6c51a81a91541084656d8a5904222a82183c6d3129627c47fe89b505ee14ac48388de831327c40c442db8622241215fc92b01122abc163414b8d96173433884a702950a3e7f5890481130224582414b82962c020c4c9b50a56237c17e88a481130b1c00086670cbe022407e8935206a062416386670b8a173433885090a26154c36584af0625000623c80008313121c1aa86d68113199c32f826701120c1c333865f04ce1b5c4a78267058e022428981890ce608bc00982e3057e144c2e28671098212f400e828f05590afe13382e300260b1c04485130312000429a83510a2626d417b89b3196e13041939155057d0626333865f0dae0b1c000852b0a5a32043e0408984ce199c32f86d7058e099c1aa832d065202240c48013136a0bdc2e685bd21620d7a0c4c7f1058e05ae2418d5681130b1c2e2852b0b7a)))) (q (q (ReplayFast.packedGroup 6 0x6c1fe83ff04e21b6c02c80f1010100ae018801b0a160f3427c80dd00560e1c258807311a2235446985db0bf613bc34f883d10761fdc3f3862f21f615ac0b985710b0215e446788cd0d72399c064887d17be45e4803407387ea0fe41e688d111aa176c277883d0fee43ec2b582710db500ae06e801b0a160f340c284bf011e3ce441e883b0fee1f9c0cd802b0d0a1af47c2830d068a413c03984050ee201d443591b7022e219487d856b021a219a08bc2b505c6219443382510c5e2f7c34f81e1228a1b1a039c01b0a16037425f808f082a1af422e80d71f0a0d140cd81851e7220d463e883d0fee0f341f88f83076a07ec0e0811700e601ec54782e5200a263c0ed8d2b0c5e239a047c0dd097e105437586af024e099c04c808e824f037425f8ecd0036142c06b819b0cde0d143578415030a0fc47c1850703f609c408280990db6206c0d08d71048e0abc35782710db219e403982e510aa0a6c3788835196a09fc329814103e616d4442411780e60ab2078c2b505590376018801b01ba12c41f288d1117e235445785db0d0a071a06ec86b030a006c0788f39107a20ec41a87f718fa21943f380dd079a17ec683862f055e076c171825110b6439443340f190ca06141e6885b031220f441a87f718fa43ec2b5813d0db60fac1f882708063124400d850b079a00c447c84bf07ca0fe41fa83f701e222ec478835d09aa45943ee87df0f721fdc42683ad23320c3447a827110461b6c464856b237a0c3c15788eb05c6161c0ed88e30bb218b2018c01b0a1613e408b8371070e0f941fc838d092200c4217886b20322f8c6398c5d168e03bc03f8339024e38bc3b2869f03c500c6248818317c631cc5a380ef00fe049c3b18d6300a241bc018806d16c1070645588f311ee182c476400380063c6a053c003014d06ee0018870836f000c79a41438006050a0dac0031401018600180608353000c77641a38006290a0cdc0030655053e001814e82ff000c84a41798006446a0b6c00308a90106001804082d7000c229415f800617520a5c0030ced04860aa8d6e822f124425f40af87fe0ff4039c1fd056a01ec35e82e3048e092406b8178803701cc00d84b110b9006e434801b00e6148426184e7022e21646d28a9d0fbe176c41f8e7f053639f48418f7b057a05fc057401b803621a2078c6090bf6068c439401b80361484208814a803703c4290886b0242397c271885310aa216414f801a824324ec42d40f190d21484261841101e204820a5c4c3024321ac642886681e301cc25881210be246e46a682b501e1048603986850a42130c35881fd03f20ad47408267101e0a6c36d86d905c60a4c34882910bd2263437888350ca239c463f810506ae0a642e185cb04ea131417b88b30eb621e208bc4b100530b0c85f81fd05861adc3c08e7d1d1e34c46a981170052057a078c267101e42fc10586da818b20d463e883d0f5e3d1c6958825055e077a04ad12d149901ce04a80f1097e413c0b580f1097e04840a580c501ba0bdc29084c309be066c0b6900500e6232447a88bb152e1f1c8de407390ce01cc74c85e71092087444d419ba36e1c3442588470f621c8c0c488a9117629ec4784189830a3ce2062d04f018a232c0b5c4dd02d5031647c868511560bdc062818911ed05060f98e97110d04860a5814110d212fc29084df0a42130c2f4868510ce048467d41418006052c078904f097e0bdc455819b0282232a0cdc8f70cfe23e40c4d16b152d06162ed85e71149060e083886a82fb07dc86c40178022005c1b7841a82db07a468d86450bda3d5a0b5c6bd1f09058e1b59112829703c4062c2670d6203120a0c279231103ee152869a81e303c404ad083012903c625f80fb097e02540788520827b343c42c40f190d6130c25184df10d203c40908e1510ad048641a8c7d0afe2162078c867165603c474b82671b3a421c36d90050ad6215442b8121027a0bfc8de88c2827b212c4238d870e46328c80f8d26824322cc43c829f0bc1041e42d84d310b903c64078267056a34fc36d813d020d0276350809c816b02b4755409d8bf2466a04ac4bf013a03c404a897311e6229447886850bce33ec41a8c7d0242148204ac0b5013a148425f84a1012902d605a88648243130c26f857f116d02d625f80f101690436429886910aa24fc24a883d10a21ebc77c91b110c502d629084dd09be043204ac00309ba138437580a703fe1a7404a86c90169025627084dd09be04842619199012a211c2b8872309de23aa090c8a711ee231c45c819b11d1043642c885310b621a44358d0f19fe24fa07dc4dd0a4102562fd84c309be1c3442380950e4613ba078c4e10a41037634f89ee817b097c11640b591ee23e446582c51155027629084bf09be099c25f84a10dd60264358808f8ea6023a04cc6630381025604a88a8811f023c42b409591e2177442588470fee1c8c3148e150eed023e430886910ca1dbc42c4089853e02f2038c60903e1015e304805680bb037432240598c8e0822027c6610d1500e60778a40804b0ccc13e40218bd206ea005c33b03cd000e58280250042000c04c800a80430084005802510020b5c0d44021801600942958531219e264416b80390b8a16f431e80208073002c012800301121fbc2d14025804a0172005c03900e2013c01c800300160164499808e80b3) (q (ReplayFast.packedGroup 6 0x21c2848c3d09f210bc0068b572036048c3b18d63002e21740c184d1005a481435b8cf9116d005e2898c350a2a2f34284801713fa12c488185e2801b2f3461e8025172a03dc0068e93176900360738052800f119400d85170a1a001c2178c35004a2e544ef8c3d1a7a003405b802916ae0e9c42c91d1240a060a014c08d0b7201b48e88182800f00945ca84650036145c61a850d01e6001c86680b313be386c01f8b3505de00a404680451bd642ec7d28127022a01640c98f2b21bd00a661e84f916ae0e9c04f4007804a2e54232801b0a1a145c01e8a4b176a2cd40128b9501e613e461a8c3d067a2de407580a5084e11948fa8423000e2d5c046803505de2b0455e885b016a1cdc3af80510212042c2f5837106e609cc0c68491136e004c00f807110ce21ac80c88650d3e00a42fd88631ece09ec23940b5867a13e43ce87d50e5a09740b084131a7230bc61f83a30aee0c5a003c0a5006a0e9c26c903f04960dc41b983790e7a1cec827879d0e8e1d74617912f0212001c18b403d976a119400d8517186a0cf42868c3d09f23ccc5ab81cf074e00dc0df805f0e7a1d043a387d50f861e6c1f084db0bba17ec01e8b7901d61cb412e912f0cfe1a7c2c182531ee100fe0599051007e43d44ef409fa07e2de40758c3d074e0cf4232873d0e821f5439687c304ba3e541f091f506e2160c7b2834f187d00f60778025804a30ec01e8c350a26006a01ec03d004a006c61d403d807a3ccc59a809f004a2f3404383cd01c213e409187610ec61d3c6b180df209a01446148371209e30bc05a8c3d0a4228f481a8bb4816b30ec05a8509176a42f461b40df804a30ec01a8bb5206a006a04fc025179a021c07084f916f2025c091403d804a30ec2848c3d179a021c07084f916ae0e9c04f8122804b13e40a08c3501be2ed40548c3b0a1a145461e8c37086a039419e896b0fa61d443aa874f0eba1cfc0128b7923ea04d459a9053072200f4827859a826b02a461a80351e420424501829d04a6308416a8c1e804b30ec28a8c370a1a30f421a80df176a02a44b587550e7e13e40a08c3501f2261c59a82ef004a023409f8b56804b0cf4072843512d61d3c79081610eaa1ea43e9813506ee30a42098d39185e30fc1d18577004904d60b0903107c630bc2c18ccf187d037e61d90cd16f204d46148141186a13e42868515187a30dc21a833d01be2d5c0e782691aea30bc3aa904f0f520dc47ca40df987a43345bc8c351e663e948408b350c3e0e8417780df06e2413c0f781630232376c25f40df867a10d405180df1da20f7209ac2f7219a47d428a8c3a81df292c5ca403981de2cd403f81230eca1f544c08c2f0ec21ce41a182eb007210bc701900b07420cc201cc0ef166a01fc09187650faa260461780390f8a0d041b88c3f026a084a0d9c11f05c102d625180b483430dc41bb8ecf18510626043807f00f230d459a8fd316ad0616121814482e70ee4285834b00c103b656180ef01da03840738c37183e2e545bc80ab207208ec11a8219088a052a0b4cf3316ad05565158c3a8283145c61d412b87da05a2094c12b025200ba093c2bb1f49048650f902481eb03d40db41178d7a091a086c4a303761aac35784f281e3350c40b84c31c2d038e153918081bb16146c78fb120e5035e0f48d1b057631ec796815d032a28c40e840719cee17bc3718491003e004c42a885310ce215c435868103e6104434f807110c614a473c87330fb61fcc1378dcd1bfa216c80c859310c101c609581290c1a055411981c880570b04546401f9ef6218c8418865005601c48d3885103ba375400f915701ae289442f40d79162035c4574071805615c42fc80dd0dca01c40d988371cfa186c42888ad10f21a040f9888308622052038c02d1cfa21440ee88370b7600ac2b885df01ba063484187cf0026289442f91a500e2384c381859d01c6148c16b8c3881c717e41e6862d1022458442e40dd8f9e215206bc02b09f2124465882bd0b2240dc42c40c9899a11ac903408f81c641c412c40818a12006a039c6b1001206dc79f405986d2108400c400783e6001a014c6171c7a3e0c19082fb08320da200dc01b00b200a48418071896e12cc038888f11a2227437292051cfa48047bd801f115e214426188cf03ea22fa038c4b710ae0d6c432801310ce48149008f7b003e216426188631006216a014c01b00b212cc0144059803612cc42e801b00b201cc25b84b30dc639dc009886b10ae2154429886700e21044418868d03e60a7434f87db1cf21c2402d886310c2451c42840738036016425b84b300e22174154885710a620c43ee8d87060a376c430407189862f0480c4059803612dc25980730102215c435805920320fac1f8885d2032041c009835b10ce219442a807b0bba19fc208808f05360aac038885310a202be0f9818d0fb20dea047c01310ce32f416f8861055e36ba040c073079a12dc6ed885710ca2ce400985fb10ce218417e8a0880e712dc2598521098621ac42b805990ba21942fd802b0d3e3462015c01310cd006e00d802b0a164802015c02b10d100c687f80168057006c015803107ee12fc2858073002e0162039c01b005600c41fb84bf0a1602bc87f8059882a0fbc1fe86bd1f0a117419280d7024100c600d850b00560fbc018885b10d62164433846909ae31ca018ce970056) (ReplayFast.packedGroup 6 0x2c3f78e5515862cd400b8c35003a2d5c03083b9076a30f422d843510b500760018bcd001a2e540518c1f18460f7c3aa873f017e001c0198077024240fc5498c0f074206c4098811d02ee18d42af917b02ca3eb200bc003179a0b5400682cb183e2e540518c2307be1d5c3c6897b17d61d5439f87511ac61e640028c3704ca30fc072833d01061cbc0a28131001e2d5c00b8bb521023e940d881cd056609cc08c81790a7e2f5200bc1a115d5003e0199021152630bc0d8826a80171cfc0018bcd000e1fbc72a800d172a001461b80e51ba204b480b8c3500ea023459a833d16ae1cbc01990211526051461781b1026209aa002c003179a001c56187ef03462de40018bcd000e1fbc080848f000a000475a4005817e001460f8c21041a08b44294005800e000c5e681010fde099c24740038006005c5ca4003800630dc0058bb5000a30d40039029187a13fc42f400580162ed40018c37002e2e5407b800f206a2de40028b3500fe03b434b87630eca358c3c4906f16ae014c01c86930d7e307c0b0825a802f000c61b800b176a40d45bc8005166a01fc01e400f800630dc0058bb5206a2de40028b3500fe03b40078b57008a42dc5188c3d185e005c5ca80a3087600ea00bc00b176a003c5ab8045000e000c61b8371008e02440358351016603dc017815312b60452007c005166a002c5da8003186e03b4019800f172a40a40598f29187a30bc1d5809a801f001459a8371000630dc0058bb5206a2de403f80ed000e028c007842f0075003e0198351090e019c1d0809a800b3ccc61d8b5700162ed40018c37023e001c56190ab186a217c27f8c3d094628ac05d80b9001e0b9400b80050d9a1b440a54017800e0e84852824c801f002c5da90ab186a001c42f84ff187a28ac05d84a30a6a014400283a107aa098c432400580162ed48558c35000630dc003885f09fe30f42518d17042e30a419b9029172a40d45bc8079001e10bc2238005185d003e0eb8d88801704140018c3701da001c00e8035020600e45ca80a90016121424791631fd210bc1a88c29185e009c0688c3505d23b843aa83a10f4e4122005c03500722e540548003186e040c00e802901da001c3698c3f004a002c127842f1af203443aa873f1d3e2fac0c0808b16ae00dc8eb8a4f1da612441c480171879002e00e8035000630dc3698c3f06a20d340078347186a30a4617800710be3ccc4328b57049a0f64830800b0e7900e60018c37158601340294035803a000c61b8007158600fc5ca803900a62de401a800101b632dc82c4035983e00a4610820d0e2d00765618003186e007401c8b9501522cd40768035019d00765bc80ed005200745ca9023014a3b0200ecb79003a000c61b811f000e2b0c07b8053009a307c02e848700020b9202ec029020a000c61b835106aa0d1c61a8c3f185e178c0d2873680a7000c61b80f7000e217c247913506a23c02026c6cd0da203d422281a8803b30ec0828003186e047c0038ac3069a00fc5ca80f722c6121c222800108960b94109801d197a050a01fc12f005301fc03c8028807303f481c80ab1972338c22280a6806b1d3c029402982d22cd200bc003186e001c830805f185e0e8485240039876001c42f8003176a017401a803f0312140461a804d10cd000e0038003187642ac00b4003800600a461d40038006357a014c039005230d201cc05d16f2000c01f80070a0210940d98c29046e00e45ca4029807e128c02e8465000e00a202ec003007e047c02e8bb500da084c3ff82e480db02b40aa405d9876001c42f80031842140461a806d13220172036c03510ce000c08f85b080bb041408f821305ca04941ca8f27197a034a029c761016100d6003849e8007000c003849f10cd005e61a850110bd000e001800710be140400b8c34800700fc232800715862cd403f8003176a00d442f8501186a30ec233804d126a216c525809905022e540b582150df239ca026c465000e2b0c8fa846708da0e1c82781730696454c6178b5706060b9c02683a1080236dc2a386af09ed01367988ec48007041401f84c308ca001c5618c3b10be01446e384a30a02103405d9079051a217461a8499009a15ac00187dd086e2192028c10d0df2415a01fcc3d09fa001c42f403d812e1a5a014d1f5070e12ea013c351069a0d1c1364025987e001c19f833b066a30d46148c2f02ae3f14175805c801b001c079800d1ba230d200bc991187500360798007025a0bcc5bc801705aa307c0748025176a0f340798007004e0234049800d16ae046c59a8ee710be21641b8837707b20f5c614886505f20fcc308821b0a8a054200bc025176a0bcc5bc811f184200a43fa8c1f133a1d2c3c68016805300945da8c21184609dc7488854804b001c54d808d16ae009460f82370472331c60781d103722142012c0f3000e26e459a8a9b011a2d5c01987ef001a020c012873d00bd00961798b7904a203cc0038e551c36277c3c4897b17d6005c61082cb18760bc40cd82ab0979005e074829b04a2083416e818504ad00365ab83a1074e093461e907708ae155a003cc3b001a001c61b8515179a00945ca8a4b16f2039c2898c35010e142461e84f902461d843b387a50f52005c23b844f185e0e8c8359069206228bc614401790b600360038c370a2a2f340128b9514962de40738513186a))) (q (q (ReplayFast.packedGroup 6 0x12c0b6400b802221ac0018851000e21a40f688550cb218340c58609002e20f43bc886117aa04dc42982a306ea1b7442b81db23e1000e00188631df2002c0018863000e21a400b883518fa20ec3f3883d1b0e0044435856b0b12161443388610cf61a7c74c8e85055e05f4429400b8016000c431800710d2005c41e8d87002221ac0068859099e135c42f885b1eee215c77c856b0b0a328c430400d8016000c431815b10b63be4008886b0d4e001c434801710761f9c2b5858910ce11a40f2400b8016000c431800710d2005c41e8d87002200342619019030639a48b38e8910ae21842b58ca2801b21740038869002e20d4328800d1b4a2162006c00d10ba002c0018863000e004c42d84e30d72459c7cd8459008616ac37a88568027001c4348017106a19446e791b910ad003642e800310c6001c43485e9002221ac69088591df2368c3ec80148017000c4318ef90c72035a004c01109920fbc80c4003802221ac30086a50c26001c4348017106a31f441e87af03d2000c42f8d43099e34ac26184c910b20abc1b5800902c603c4186856b0ab2167c0a481d280130044001800710d221ac00b883518fa217c6a184c9099a216c2678859050e3252001c1e90a52001c43485e9002e20d463e883d0f5e1ec4008886b2372215c6958003055e00241e683ef10b229f41ac819d06f900260f48d1b0c8a2be40e94007802221ac006885f00162164267800710a20024429801310ce1a7c0118855054e006a011c29d00b5006e008886b001a217c00588590026219c385884b0fee1a7c037840710ae217438287b70d2a2194887886080170024429802310aa07cc00880070036002a011c01110d6006c00388510c12004c433869f0e1a212c6c3802310c6185c0048ddb10c2214c7be86bb026604ec74281af0ad621944d7856507623022011c0091bb62184009886722ea214a00dc00d10be004443584c9099a216c64a815b192612d4431810510ae006c0098ddb10ce1544430401b802221ac352800710a200244298855200a063c0e28de4800f003442f800910a600444358c8f10aa07cc14e818d000e130c26784c9099a00c442c885b192a324c25a81051e3a215c14187951b0e0c1443086950be61522003c00d10be0044435801310ce001c42c86070e16212c3fb801b10ca177c1ea86290ad615c400fcef910c5006e008886b001a217c0098867000e216438588490fce1a7c8df856b1991001e00882bb001a21ac00385ef237e07a4031856b07e6035c1f6807b10c625346a1812d01e6212c30e8244800f187c0088c8f00260aec006885f10d6219c34f800910a61a0442a818d053a07cc37388651a5e212c42488471b0e1f9c3c881af0506218408285f3000e006c2928862803731ec86c831d040100360098867002221ac00688650bf6007c34f84b710ae0024429801b10a207748798861197a376c14d87e510a9006e008801f0966217443584b710ae004c433800d10ca1a7c2fd8d1920320d6c3c7885b08220024429868d0bd6323c008886b015e2152006c5ef0026219c00f84b710ae12cc42e835b00220034373886b0452216430883ef1b32471468d818702fe21441e3812b0c12355c094878f003611ec42d401f8026004443588670d3e007c43285ef1c261c0c14d80e310aa002442988610276004443587e510a246fc8dc8f591eae365442b401f90ce007c7098860803f004443585fb0d3e002442986810af204ec0d78227047a1fcc23283cd18fa090428d401d9e9a37d2004c01d0012004443586e11cee004c15582c110ca00ac4338caf231a21742fd85df0cfe104442a869f10ae21840c6835b1b5e149c875827b1ecd0076008886b1cee21942fd801310ce0aac42f80bd017e007442e8ae910921f2433f849f1c81007600988671cee2194008886b19da066c42b80c910b5005e73f80170546214a00bc2a103f2215200ac56b09c90046900908310ca007c43485db002a217c273801110b100568418865002a00b442d801f10d213e423384cb18e205ec42c40158a7248046ea8859003e21a484188650bb61a142758dd910b9004626184e1153a2172007cc93022604441b584e90dd618442f6815f036a012c0cb831b00b218c4024400d8a1a0202005c29d10d6215402b8850800f010403440058d7a35240ae8c7b0c3205640ca831f0c9a080406c8e948007000c5e6800d172a001461b80e5000e002c5bc80f906c646546e88b3500ea023461a8b57067a003c61082d5183e004406180c7176a0054050816707be09941d0824d0eaa30fc85c81451fc5004610382250511003e14d800700062f340058b7906c62cd48ca808d16ae00cc0028c3701f2374461a833d001a2e54072885f04260be40088221183e05140ba8131187e003c39d8d63034241ba008c003179a001c07c8e551571002e0018bcd000e001461b800d172a002c6108011166a217c1098017040e083460f80ff198e01d40468b57006604847d88c0e802f02fc4298a03010a11ac4334011801630840018bcd000e001461b800d172a032c60f820d0146127c047400b80062f340068b95014602fc0028c3705aa307c13283df187e1d5c3aa878d12f62fac0058023002e01548fa80111dd5005e0018bcd000e0b54165800d000a30dc5ca80a3183e099461f83df0eaa1d5c3c6897b17d6) (ReplayFast.packedGroup 5 0x12004c001003d00160008863000e21a4008886b0006219400b883518fa20ec3f387b510ce1a7c7dc800510b604f44198469081e43942b58009047e1102004c251055e00044318011019a3be47d79004800b0044435800310ca001c4348017106a31f44338fb9055e466400088630bf617a441e87f70012001442840098002218c35c84c3000e21a4008886b0006219400b883d0fee0774441856b1d12216480c84cf0e4e3e1442f851d10ad0006008886b000621940038869002e20d463e883b0fce20f43d786a51a8634ac26182af0002219c33d8571013a079418684650866216c35e8cdb01290006008886b000e21a400b883518fa34ac1578d43098617a4004800b000211e4264810f020a003442a818d01120074429400d8012002c23c8007002221ac4348017106a31f400188651a86132442f84cf10b23254260841500021abc69582af098620f46c3814d1f5608140cc885304c200642aa844f06022182005c0090d5e0044435800710d2000c4328017106a31f469582af107a361c0058855029a214c2aa8a2910c1002e008886b000e21a400b883518fa000c4328d4309861a9429485fb0bd220f40c691cd06ae03144298147011210342498105095e2172004c01110d6001c43480170d4a14a42f4885b081e00240058855028e0314429400b80120044435800710d2005c41e87af0eea2be44074009800e21a442d8017002221ac41a8c7d1a86133442f8107027a120c004800b01822152005c85b002221ac0038869002e20d463e8d43020e103c3758d2b055e1a9429485e9028e01cc429400981b6406c20e91d080070044435800b10c6001c4348017106a31f4695800d0ad6001c4348017106a0044435800310a218242f4818b0dc2002c4318529100e1a9463e883d0f5e40146a180090ab20524407886700ca003c8088859203204f41ac828510b5003e0038869002e20d463e801110d6217c264870b099a2164007885a8013130c0038869002e20d4008886b0006214430485e903161b8400588630a52201c1ab830d075221640248567032218c41f78009098212aa006c00d000e21a400b8835002221ac005884310c50036008886b0016218c0038869002e20f43d788250292000c40b86a5106a31f441d87e7055e40140fe880f10ce19ec0f28d430d8a10cc128811710b5002e0018851000e21a42f48017106a31f441e8d87002221ac005856b0b12161443388610cf6072c742853b200a067c429400b8cb21aec008886b00062144304800710d2005c41a8c7d03da215400590c710ce1a7c38681f9098617b430685651f6203742a5866105d6413c21f84c902de)) (q (ReplayFast.packedGroup 3 0x1f410781ac801b00140008863000e21a4008886b0012214435d81ed10aa1bb40a7800d2112214a006c00710d2005c008886b00062194004885103da21540fe86ed0002218c35d800b0ad6001441e8779054621040d5886102721a443a9804f0a990026005856b0011002e0008863000621940038869002e20f43fb888310a23be4008886b000e21a400b883d0fee000c43285e90c56076c44188510bf6000443186bb02ba076415d81d122fa056479982ad01aa069a002c00110c60044435800310ca17ec0038869002e20f43fb8d87000a1ab4005856b0b0e220c43088511d0a214c15b885500420abc0b8400b8eea) (ReplayFast.packedGroup 2 0x44435800710d2005c41e883b106a1de43be87f70fce31f42f4800310ca17ec0008863000a1194005800910a2062c0ee81ed0c5e215419f86bb0dda07f40a7800d10ce19ec34f91991f721b1c2c182af04a2091c07d814910a606f41518255074e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23975 : (runProg 6 (evenMask 217) (s23975,get4 s23975 0) p23975).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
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
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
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
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h46 h64 h78 h79 h86 h91 h96 h106 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z3973 u14 14) u15 15) u78 78) u79 79)
  have u66 := (R (R (R (R Z3974 u14 14) u15 15) u78 78) u79 79)
  have u3 := (R (R (R (R Z3975 u14 14) u15 15) u78 78) u79 79)
  have u67 := (R (R (R (R Z3976 u14 14) u15 15) u78 78) u79 79)
  have u22 := (R (R (R (R (R Z4733 u14 14) u15 15) u78 78) u79 79) u86 86)
  have u42 := (R (R (R (R (R Z4741 u14 14) u15 15) u78 78) u79 79) u106 106)
  have good : Claims4 f s23975 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3786,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5830,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2077,Z7549,Z2077,Z2077⟩,(R u53 Z2817 53)⟩,⟨⟨(R u4 Z346 4),(R (R Z4793 u14 14) u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1471,Z6330,Z1471,Z1471⟩,Z2285,(R u57 Z2950 57)⟩,⟨⟨(R u68 Z590 68),(R (R Z4930 u15 15) u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1744,(R Z6690 u46 46),Z1744,Z1744⟩,Z2472,(R Z3207 u128 128)⟩,⟨⟨(R u68 Z1010 68),Z5227,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1950 u46 46),(R (R Z7157 u64 64) u128 128),(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z2683,Z3566⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z3839,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1328,Z5868,Z1328,Z1328⟩,⟨(R u42 Z2138 42),(R (R Z7651 u64 64) u128 128),(R u42 Z2138 42),(R u42 Z2138 42)⟩,Z2857⟩,⟨⟨Z387,(R (R Z4843 u14 14) u78 78),Z387,Z387⟩,⟨(R u22 Z1509 22),(R (R Z6398 u64 64) u128 128),(R u22 Z1509 22),(R u22 Z1509 22)⟩,Z2322,(R u57 Z3001 57)⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z4974 u15 15) u79 79),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1808,Z6781,Z1808,Z1808⟩,(R Z2505 u128 128),Z3317⟩,⟨⟨(R u22 Z1084 22),Z5411,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z1977,Z7275,Z1977,Z1977⟩,Z2715,Z3635⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3879,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u91 Z1381 91),(R Z6086 u46 46),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2213,Z7702,Z2213,Z2213⟩,Z2908⟩,⟨⟨(R (R Z461 u2 2) u14 14),(R (R Z4870 u14 14) u78 78),(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,⟨(R u91 Z1590 91),(R (R Z6491 u64 64) u128 128),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R (R Z2400 u78 78) u106 106),Z3072⟩,⟨⟨(R (R Z913 u66 66) u86 86),(R (R Z5009 u15 15) u79 79),(R (R Z913 u66 66) u86 86),(R (R Z913 u66 66) u86 86)⟩,⟨(R u4 Z1838 4),(R (R Z6873 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2600,Z3390⟩,⟨⟨Z1158,Z5662,Z1158,Z1158⟩,⟨Z2024,(R (R Z7410 u64 64) u128 128),Z2024,Z2024⟩,(R u117 Z2740 117),Z3692⟩⟩,⟨⟨⟨(R Z304 u3 3),(R (R (R (R Z4745 u14 14) u15 15) u78 78) u79 79),(R Z304 u3 3),(R Z304 u3 3)⟩,⟨(R u91 Z1424 91),Z6214,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2240,(R (R Z7822 u64 64) u128 128),Z2240,Z2240⟩,(R u121 Z2933 121)⟩,⟨⟨(R u4 Z551 4),(R (R Z4891 u14 14) u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R u96 Z1656 96) u128 128),Z6602,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,Z2430,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z970,(R (R Z5039 u15 15) u79 79),Z970,Z970⟩,⟨(R u117 Z1900 117),(R (R Z7035 u64 64) u128 128),(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2649,Z3469⟩,⟨⟨(R u22 Z1195 22),Z5722,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2055,(R (R (R Z7485 u46 46) u64 64) u128 128),Z2055,Z2055⟩,(R u53 Z2758 53),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3803,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1291,Z5839,Z1291,Z1291⟩,⟨Z2081,(R (R Z7565 u64 64) u128 128),Z2081,Z2081⟩,(R u53 Z2821 53)⟩,⟨⟨(R u4 Z353 4),(R (R Z4814 u14 14) u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1476,(R (R Z6346 u64 64) u128 128),Z1476,Z1476⟩,(R Z2291 u106 106),(R u57 (R u42 Z2954 42) 57)⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4936 u15 15) u79 79),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R (R Z1763 u66 66) u106 106),Z6702,(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,Z2481,Z3230⟩,⟨⟨(R u68 Z1016 68),Z5298,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1963,(R (R Z7172 u64 64) u128 128),Z1963,Z1963⟩,Z2697,Z3583⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3858,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1335,Z5974,Z1335,Z1335⟩,⟨(R (R u42 Z2157 42) u46 46),(R (R Z7666 u64 64) u128 128),(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,(R Z2880 u64 64)⟩,⟨⟨(R u1 Z398 1),(R (R Z4847 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1533,Z6430,Z1533,Z1533⟩,Z2344,(R u57 Z3013 57)⟩,⟨⟨(R u96 Z803 96),(R (R Z4995 u15 15) u79 79),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R Z1816 u67 67),Z6803,(R Z1816 u67 67),(R Z1816 u67 67)⟩,(R u57 (R u53 Z2518 53) 57),Z3351⟩,⟨⟨(R u22 Z1093 22),Z5524,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z1988,(R (R Z7291 u64 64) u128 128),Z1988,Z1988⟩,(R u53 Z2721 53),Z3647⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3883,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u91 Z1390 91),Z6110,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2221,(R (R (R Z7729 u46 46) u64 64) u128 128),Z2221,Z2221⟩,(R u57 Z2914 57)⟩,⟨⟨(R (R (R Z491 u66 66) u78 78) u106 106),(R (R Z4874 u14 14) u78 78),(R (R (R Z491 u66 66) u78 78) u106 106),(R (R (R Z491 u66 66) u78 78) u106 106)⟩,⟨(R u96 Z1634 96),Z6522,(R u96 Z1634 96),(R u96 Z1634 96)⟩,Z2404,(R Z3078 u64 64)⟩,⟨⟨Z917,(R (R Z5023 u15 15) u79 79),Z917,Z917⟩,⟨(R u68 Z1854 68),(R (R Z6883 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2608,Z3417⟩,⟨⟨Z1163,Z5681,Z1163,Z1163⟩,⟨Z2028,Z7427,Z2028,Z2028⟩,(R u117 Z2744 117),Z3710⟩⟩,⟨⟨⟨Z323,(R (R (R (R Z4749 u14 14) u15 15) u78 78) u79 79),Z323,Z323⟩,⟨(R u91 Z1429 91),Z6254,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u42 Z2245 42),(R Z7837 u46 46),(R u42 Z2245 42),(R u42 Z2245 42)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u4 Z560 4),(R (R Z4895 u14 14) u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u1 Z1663 1),(R Z6638 u46 46),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2438,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u4 Z980 4),(R (R Z5044 u15 15) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1909 117),Z7050,(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z2665,Z3475⟩,⟨⟨(R u96 Z1217 96),Z5730,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2060,Z7509,Z2060,Z2060⟩,(R u53 (R u22 Z2762 22) 53),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3826,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1305,Z5855,Z1305,Z1305⟩,⟨(R u57 (R u42 Z2089 42) 57),Z7585,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,(R u117 Z2835 117)⟩,⟨⟨(R u68 Z367 68),(R (R Z4819 u14 14) u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1495,Z6358,Z1495,Z1495⟩,Z2295,(R u121 Z2974 121)⟩,⟨⟨Z644,(R (R Z4946 u15 15) u79 79),Z644,Z644⟩,⟨(R Z1787 u3 3),Z6719,(R Z1787 u3 3),(R Z1787 u3 3)⟩,Z2487,(R Z3234 u64 64)⟩,⟨⟨(R u117 Z1062 117),Z5339,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1968,(R (R Z7201 u64 64) u128 128),Z1968,Z1968⟩,Z2703,Z3591⟩⟩,⟨⟨⟨Z175,Z3866,Z175,Z175⟩,⟨Z1339,Z6006,Z1339,Z1339⟩,⟨Z2191,(R Z7674 u46 46),Z2191,Z2191⟩,(R Z2884 u64 64)⟩,⟨⟨(R u65 Z422 65),(R (R Z4852 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1568,Z6450,Z1568,Z1568⟩,Z2376,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u65 Z840 65),(R (R Z5000 u15 15) u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1825 4),Z6823,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u121 (R u117 Z2551 117) 121),Z3357⟩,⟨⟨Z1129,Z5576,Z1129,Z1129⟩,⟨Z2008,Z7317,Z2008,Z2008⟩,(R u53 Z2729 53),Z3675⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),(R (R (R (R Z4734 u14 14) u15 15) u78 78) u79 79),(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨Z1394,Z6130,Z1394,Z1394⟩,⟨Z2225,(R (R Z7747 u64 64) u128 128),Z2225,Z2225⟩,(R u57 Z2921 57)⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R (R Z4879 u14 14) u78 78),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨(R u96 Z1640 96),Z6538,(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2412,Z3094⟩,⟨⟨(R (R Z942 u3 3) u27 27),(R (R Z5028 u15 15) u79 79),(R (R Z942 u3 3) u27 27),(R (R Z942 u3 3) u27 27)⟩,⟨(R u68 Z1862 68),Z6940,(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z2613,Z3424⟩,⟨⟨Z1176,Z5688,Z1176,Z1176⟩,⟨Z2033,(R (R Z7443 u64 64) u128 128),Z2033,Z2033⟩,(R u117 Z2749 117),Z3721⟩⟩,⟨⟨⟨(R (R Z332 u67 67) u79 79),(R (R Z4778 u14 14) u78 78),(R (R Z332 u67 67) u79 79),(R (R Z332 u67 67) u79 79)⟩,⟨(R u96 Z1439 96),Z6294,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u42 Z2256 42),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u42 Z2256 42),(R u42 Z2256 42)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u68 Z574 68),(R (R Z4899 u14 14) u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u65 Z1698 65),Z6654,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2449 u79 79),(R Z3180 u64 64)⟩,⟨⟨(R u4 Z987 4),(R (R Z5049 u15 15) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1924,Z7079,Z1924,Z1924⟩,Z2671,Z3503⟩,⟨⟨Z1235,Z5745,Z1235,Z1235⟩,⟨Z2065,Z7523,Z2065,Z2065⟩,(R u117 Z2782 117),Z3763⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3830,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1317,Z5862,Z1317,Z1317⟩,⟨(R u121 Z2125 121),Z7615,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u117 Z2845 117)⟩,⟨⟨(R u68 Z377 68),(R (R Z4838 u14 14) u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1499,Z6378,Z1499,Z1499⟩,(R Z2318 u46 46),(R u121 Z2981 121)⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z4967 u15 15) u79 79),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1796,(R (R Z6747 u64 64) u128 128),Z1796,Z1796⟩,Z2498,(R Z3258 u128 128)⟩,⟨⟨(R u117 Z1069 117),Z5403,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1973,(R (R Z7247 u64 64) u128 128),Z1973,Z1973⟩,Z2709,Z3611⟩⟩,⟨⟨⟨(R u1 Z192 1),Z3875,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u91 Z1375 91),Z6042,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2200,(R Z7683 u46 46),Z2200,Z2200⟩,Z2897⟩,⟨⟨(R u65 Z430 65),(R (R Z4856 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1583 96),(R Z6478 u46 46),(R u96 Z1583 96),(R u96 Z1583 96)⟩,(R Z2395 u106 106),(R u121 Z3039 121)⟩,⟨⟨Z864,(R (R Z5005 u15 15) u79 79),Z864,Z864⟩,⟨(R u4 Z1833 4),(R (R Z6847 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2581,Z3382⟩,⟨⟨Z1146,Z5658,Z1146,Z1146⟩,⟨Z2012,(R (R (R Z7394 u46 46) u64 64) u128 128),Z2012,Z2012⟩,(R u53 Z2736 53),Z3684⟩⟩,⟨⟨⟨(R (R (R Z279 u66 66) u78 78) u86 86),(R (R (R (R Z4740 u14 14) u15 15) u78 78) u79 79),(R (R (R Z279 u66 66) u78 78) u86 86),(R (R (R Z279 u66 66) u78 78) u86 86)⟩,⟨(R (R Z1417 u27 27) u32 32),(R (R Z6166 u64 64) u128 128),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨Z2236,(R Z7812 u46 46),Z2236,Z2236⟩,(R u57 Z2929 57)⟩,⟨⟨(R u91 Z535 91),(R (R Z4885 u14 14) u78 78),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u96 Z1649 96),Z6562,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R Z2423 u15 15),(R Z3101 u128 128)⟩,⟨⟨Z956,(R (R Z5032 u15 15) u79 79),Z956,Z956⟩,⟨(R u53 Z1874 53),(R (R Z7021 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z2639,Z3430⟩,⟨⟨Z1181,Z5700,Z1181,Z1181⟩,⟨Z2044,Z7472,Z2044,Z2044⟩,(R u53 Z2754 53),Z3735⟩⟩,⟨⟨⟨(R u4 Z339 4),(R (R Z4788 u14 14) u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1453,Z6314,Z1453,Z1453⟩,⟨Z2274,(R (R Z7852 u64 64) u128 128),Z2274,Z2274⟩,Z2946⟩,⟨⟨(R u68 Z583 68),(R (R Z4903 u14 14) u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u42 Z1720 42),(R Z6674 u46 46),(R u42 Z1720 42),(R u42 Z1720 42)⟩,Z2454,Z3203⟩,⟨⟨(R u68 Z1002 68),Z5200,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1940,(R (R Z7117 u64 64) u128 128),Z1940,Z1940⟩,Z2677,Z3531⟩,⟨⟨(R u121 Z1268 121),Z5793,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2071,Z7540,Z2071,Z2071⟩,(R u53 Z2807 53),Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3787,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u121 Z1279 121),Z5833,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2078,Z7554,Z2078,Z2078⟩,(R u53 Z2818 53)⟩,⟨⟨(R u4 Z347 4),(R (R Z4794 u14 14) u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1472,(R Z6334 u46 46),Z1472,Z1472⟩,Z2287,(R u57 Z2951 57)⟩,⟨⟨(R u68 Z592 68),(R (R Z4931 u15 15) u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1760 u66 66) u106 106),(R (R (R Z6697 u46 46) u64 64) u128 128),(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,(R (R Z2475 u46 46) u64 64),(R Z3208 u128 128)⟩,⟨⟨(R u68 Z1012 68),Z5259,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1952,(R (R Z7162 u64 64) u128 128),Z1952,Z1952⟩,Z2684,Z3568⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3840,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1330,Z5872,Z1330,Z1330⟩,⟨(R u42 Z2140 42),(R (R Z7659 u64 64) u128 128),(R u42 Z2140 42),(R u42 Z2140 42)⟩,Z2859⟩,⟨⟨(R u1 Z389 1),(R (R Z4844 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u22 Z1518 22),Z6410,(R u22 Z1518 22),(R u22 Z1518 22)⟩,Z2325,(R u57 Z3002 57)⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z4977 u15 15) u79 79),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R Z1813 u67 67),Z6787,(R Z1813 u67 67),(R Z1813 u67 67)⟩,(R Z2506 u128 128),Z3331⟩,⟨⟨(R u22 Z1087 22),Z5416,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z1982,(R (R Z7277 u64 64) u128 128),Z1982,Z1982⟩,Z2716,Z3641⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3880,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u91 Z1384 91),Z6094,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2216,Z7709,Z2216,Z2216⟩,(R Z2909 u128 128)⟩,⟨⟨(R (R Z487 u66 66) u78 78),(R (R Z4871 u14 14) u78 78),(R (R Z487 u66 66) u78 78),(R (R Z487 u66 66) u78 78)⟩,⟨(R u91 Z1592 91),(R (R Z6492 u64 64) u128 128),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2401,(R Z3073 u64 64)⟩,⟨⟨(R Z914 u66 66),(R (R Z5010 u15 15) u79 79),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R u68 Z1848 68),(R Z6878 u46 46),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2602,Z3412⟩,⟨⟨Z1160,Z5674,Z1160,Z1160⟩,⟨Z2025,Z7420,Z2025,Z2025⟩,(R u117 Z2741 117),Z3696⟩⟩,⟨⟨⟨Z310,(R (R (R (R Z4746 u14 14) u15 15) u78 78) u79 79),Z310,Z310⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z6218 u46 46),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2241,(R (R (R Z7829 u46 46) u64 64) u128 128),Z2241,Z2241⟩,(R u121 Z2934 121)⟩,⟨⟨(R u4 Z554 4),(R (R Z4892 u14 14) u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z6626 u64 64) u128 128),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,Z2432,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z973 4),(R (R Z5041 u15 15) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1903 117),(R (R Z7036 u64 64) u128 128),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2658,Z3470⟩,⟨⟨(R u22 Z1198 22),Z5726,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2056,(R (R Z7487 u64 64) u128 128),Z2056,Z2056⟩,(R u53 Z2759 53),Z3754⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z3806,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z1299,Z5843,Z1299,Z1299⟩,⟨Z2082,(R (R Z7566 u64 64) u128 128),Z2082,Z2082⟩,(R u53 Z2822 53)⟩,⟨⟨(R u68 Z361 68),(R (R Z4815 u14 14) u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1479,(R (R Z6348 u64 64) u128 128),Z1479,Z1479⟩,(R Z2292 u106 106),(R u57 Z2955 57)⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4938 u15 15) u79 79),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R (R Z1764 u66 66) u106 106),(R (R Z6706 u64 64) u128 128),(R (R Z1764 u66 66) u106 106),(R (R Z1764 u66 66) u106 106)⟩,Z2482,Z3231⟩,⟨⟨(R u53 (R u22 Z1027 22) 53),Z5299,(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,⟨Z1964,(R (R Z7187 u64 64) u128 128),Z1964,Z1964⟩,Z2698,Z3585⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3859,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1336,Z5978,Z1336,Z1336⟩,⟨(R (R u42 Z2159 42) u46 46),Z7670,(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,(R Z2881 u64 64)⟩,⟨⟨(R u65 Z415 65),(R (R Z4848 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1539 96),(R Z6434 u46 46),(R u96 Z1539 96),(R u96 Z1539 96)⟩,Z2345,(R u121 Z3026 121)⟩,⟨⟨(R u96 Z804 96),(R (R Z4996 u15 15) u79 79),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1817 u67 67),(R (R Z6805 u64 64) u128 128),(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R u121 (R u117 Z2538 117) 121),Z3352⟩,⟨⟨(R u22 Z1098 22),Z5525,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1995,(R (R Z7292 u64 64) u128 128),Z1995,Z1995⟩,(R u53 Z2724 53),Z3649⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3884,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u91 Z1391 91),Z6114,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2222,(R (R Z7731 u64 64) u128 128),Z2222,Z2222⟩,(R u57 Z2917 57)⟩,⟨⟨(R (R (R Z492 u66 66) u78 78) u106 106),(R (R Z4875 u14 14) u78 78),(R (R (R Z492 u66 66) u78 78) u106 106),(R (R (R Z492 u66 66) u78 78) u106 106)⟩,⟨(R u96 Z1635 96),Z6526,(R u96 Z1635 96),(R u96 Z1635 96)⟩,Z2406,Z3086⟩,⟨⟨Z924,(R (R Z5024 u15 15) u79 79),Z924,Z924⟩,⟨(R u68 Z1857 68),(R (R Z6916 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2609,Z3418⟩,⟨⟨Z1165,Z5682,Z1165,Z1165⟩,⟨Z2029,Z7428,Z2029,Z2029⟩,(R u117 Z2745 117),Z3712⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u79 79),(R (R (R (R Z4750 u14 14) u15 15) u78 78) u79 79),(R (R Z328 u67 67) u79 79),(R (R Z328 u67 67) u79 79)⟩,⟨(R u96 Z1431 96),Z6286,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2248,(R (R (R Z7839 u46 46) u64 64) u128 128),Z2248,Z2248⟩,(R u121 Z2938 121)⟩,⟨⟨(R u4 Z561 4),(R (R Z4896 u14 14) u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u65 Z1689 65),Z6642,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2439,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u4 Z982 4),(R (R Z5045 u15 15) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1911 117),(R (R Z7052 u64 64) u128 128),(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z2666,Z3489⟩,⟨⟨(R u96 Z1226 96),Z5732,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2061,(R (R Z7511 u64 64) u128 128),Z2061,Z2061⟩,(R u53 (R u22 Z2763 22) 53),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3827,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1310,Z5856,Z1310,Z1310⟩,⟨(R u57 Z2095 57),(R (R Z7587 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u117 Z2836 117)⟩,⟨⟨(R u68 Z371 68),(R (R Z4820 u14 14) u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1496,Z6362,Z1496,Z1496⟩,Z2306,(R u121 Z2976 121)⟩,⟨⟨Z645,(R (R Z4948 u15 15) u79 79),Z645,Z645⟩,⟨(R Z1788 u3 3),Z6725,(R Z1788 u3 3),(R Z1788 u3 3)⟩,Z2491,(R Z3235 u64 64)⟩,⟨⟨(R u117 Z1064 117),Z5391,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1970,Z7235,Z1970,Z1970⟩,Z2704,Z3593⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3868,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1340,Z6022,Z1340,Z1340⟩,⟨Z2194,Z7675,Z2194,Z2194⟩,(R Z2885 u64 64)⟩,⟨⟨(R u65 Z424 65),(R (R Z4853 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),Z6462,(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,Z2377,(R u121 Z3036 121)⟩,⟨⟨(R u65 Z843 65),(R (R Z5001 u15 15) u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1827 4),Z6826,(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2560,Z3359⟩,⟨⟨Z1130,Z5585,Z1130,Z1130⟩,⟨Z2009,Z7340,Z2009,Z2009⟩,(R u53 Z2731 53),Z3677⟩⟩,⟨⟨⟨Z258,(R (R (R (R Z4735 u14 14) u15 15) u78 78) u79 79),Z258,Z258⟩,⟨Z1409,Z6150,Z1409,Z1409⟩,⟨Z2226,(R (R Z7758 u64 64) u128 128),Z2226,Z2226⟩,(R u57 Z2922 57)⟩,⟨⟨(R (R (R Z518 u3 3) u15 15) u27 27),(R (R Z4880 u14 14) u78 78),(R (R (R Z518 u3 3) u15 15) u27 27),(R (R (R Z518 u3 3) u15 15) u27 27)⟩,⟨(R u96 Z1643 96),Z6542,(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2413,Z3098⟩,⟨⟨(R u91 Z948 91),(R (R Z5029 u15 15) u79 79),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1863 68),(R (R Z6945 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2623,Z3425⟩,⟨⟨Z1177,Z5689,Z1177,Z1177⟩,⟨Z2036,Z7461,Z2036,Z2036⟩,(R u117 Z2751 117),Z3725⟩⟩,⟨⟨⟨(R (R Z333 u67 67) u79 79),(R (R Z4782 u14 14) u78 78),(R (R Z333 u67 67) u79 79),(R (R Z333 u67 67) u79 79)⟩,⟨Z1447,Z6298,Z1447,Z1447⟩,⟨(R u42 Z2258 42),(R (R Z7847 u64 64) u128 128),(R u42 Z2258 42),(R u42 Z2258 42)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u68 Z577 68),(R (R Z4900 u14 14) u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u65 Z1700 65),(R Z6658 u46 46),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2450 u79 79),(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u4 Z989 4),(R (R Z5051 u15 15) u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1928,(R (R Z7081 u64 64) u128 128),Z1928,Z1928⟩,Z2672,Z3505⟩,⟨⟨(R u57 Z1242 57),Z5748,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2066,Z7529,Z2066,Z2066⟩,(R u117 Z2784 117),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z3833,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1319,Z5864,Z1319,Z1319⟩,⟨(R u121 Z2126 121),(R (R Z7622 u64 64) u128 128),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u117 Z2846 117)⟩,⟨⟨(R u68 Z378 68),(R (R Z4840 u14 14) u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1500,(R Z6386 u46 46),Z1500,Z1500⟩,(R Z2319 u46 46),(R Z2998 u106 106)⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z4968 u15 15) u79 79),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1802,(R (R Z6763 u64 64) u128 128),Z1802,Z1802⟩,(R Z2501 u128 128),(R Z3259 u128 128)⟩,⟨⟨(R Z1070 u86 86),Z5404,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1974,Z7262,Z1974,Z1974⟩,Z2710,Z3613⟩⟩,⟨⟨⟨(R u1 Z193 1),Z3876,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u91 Z1377 91),Z6054,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2207,(R (R (R Z7684 u46 46) u64 64) u128 128),Z2207,Z2207⟩,Z2904⟩,⟨⟨(R u65 Z431 65),(R (R Z4857 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z6486,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,(R (R Z2396 u78 78) u106 106),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u22 Z882 22),(R (R Z5006 u15 15) u79 79),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R u4 Z1834 4),(R (R Z6862 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2582,Z3384⟩,⟨⟨Z1151,Z5659,Z1151,Z1151⟩,⟨Z2013,(R (R Z7396 u64 64) u128 128),Z2013,Z2013⟩,(R u117 Z2737 117),Z3689⟩⟩,⟨⟨⟨(R (R (R Z280 u66 66) u78 78) u86 86),(R (R (R (R Z4742 u14 14) u15 15) u78 78) u79 79),(R (R (R Z280 u66 66) u78 78) u86 86),(R (R (R Z280 u66 66) u78 78) u86 86)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z6168 u64 64) u128 128),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2237,(R (R (R Z7814 u46 46) u64 64) u128 128),Z2237,Z2237⟩,(R u121 Z2930 121)⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R (R Z4888 u14 14) u78 78),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R u96 Z1653 96),(R (R Z6566 u64 64) u128 128),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R Z2426 u15 15),(R Z3103 u128 128)⟩,⟨⟨(R u91 Z958 91),(R (R Z5034 u15 15) u79 79),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u53 Z1879 53),Z7024,(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z2645,Z3441⟩,⟨⟨Z1182,Z5719,Z1182,Z1182⟩,⟨Z2047,(R (R Z7473 u64 64) u128 128),Z2047,Z2047⟩,(R u53 Z2755 53),Z3737⟩⟩,⟨⟨⟨(R u4 Z340 4),(R (R Z4790 u14 14) u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1459,Z6318,Z1459,Z1459⟩,Z2275,(R u57 Z2947 57)⟩,⟨⟨(R u68 Z586 68),(R (R Z4925 u15 15) u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u42 Z1726 42),Z6678,(R u42 Z1726 42),(R u42 Z1726 42)⟩,Z2459,Z3204⟩,⟨⟨(R u68 Z1004 68),Z5207,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1945 u46 46),Z7125,(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z2678,Z3534⟩,⟨⟨(R u121 Z1270 121),Z5795,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2072,(R Z7542 u46 46),Z2072,Z2072⟩,(R u53 Z2808 53),Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3789,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u121 Z1280 121),Z5836,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2079,(R (R Z7556 u64 64) u128 128),Z2079,Z2079⟩,(R u53 Z2819 53)⟩,⟨⟨(R u4 Z351 4),(R (R Z4795 u14 14) u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1473,Z6338,Z1473,Z1473⟩,(R Z2289 u106 106),(R u57 (R u42 Z2952 42) 57)⟩,⟨⟨Z599,(R (R Z4932 u15 15) u79 79),Z599,Z599⟩,⟨(R Z1761 u66 66),(R (R (R Z6698 u46 46) u64 64) u128 128),(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R (R Z2477 u46 46) u64 64),Z3209⟩,⟨⟨(R u68 Z1013 68),Z5262,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1955,(R (R (R Z7169 u46 46) u64 64) u128 128),Z1955,Z1955⟩,Z2693,Z3581⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3841,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1331,Z5947,Z1331,Z1331⟩,⟨(R u42 Z2151 42),Z7660,(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z2865⟩,⟨⟨(R u1 Z392 1),(R (R Z4845 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1527 96),Z6418,(R u96 Z1527 96),(R u96 Z1527 96)⟩,Z2336,(R u57 Z3010 57)⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4991 u15 15) u79 79),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R Z1814 u67 67),(R (R Z6792 u64 64) u128 128),(R Z1814 u67 67),(R Z1814 u67 67)⟩,Z2507,Z3337⟩,⟨⟨(R u22 Z1088 22),Z5417,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z1984,(R (R Z7282 u64 64) u128 128),Z1984,Z1984⟩,Z2717,Z3642⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3881,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u91 Z1388 91),(R (R Z6098 u64 64) u128 128),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2219,Z7715,Z2219,Z2219⟩,(R Z2910 u128 128)⟩,⟨⟨(R (R (R Z488 u66 66) u78 78) u106 106),(R (R Z4872 u14 14) u78 78),(R (R (R Z488 u66 66) u78 78) u106 106),(R (R (R Z488 u66 66) u78 78) u106 106)⟩,⟨(R u91 Z1597 91),Z6494,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2402,(R Z3074 u64 64)⟩,⟨⟨(R (R Z915 u66 66) u86 86),(R (R Z5011 u15 15) u79 79),(R (R Z915 u66 66) u86 86),(R (R Z915 u66 66) u86 86)⟩,⟨(R u68 Z1851 68),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2605,Z3413⟩,⟨⟨Z1161,Z5675,Z1161,Z1161⟩,⟨Z2026,(R (R Z7422 u64 64) u128 128),Z2026,Z2026⟩,(R u117 Z2742 117),Z3707⟩⟩,⟨⟨⟨Z311,(R (R (R (R Z4747 u14 14) u15 15) u78 78) u79 79),Z311,Z311⟩,⟨(R u96 (R u91 Z1426 91) 96),Z6226,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2242,(R (R Z7831 u64 64) u128 128),Z2242,Z2242⟩,(R u121 Z2935 121)⟩,⟨⟨(R u4 Z555 4),(R (R Z4893 u14 14) u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R u96 Z1658 96) u128 128),Z6630,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,Z2433,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z976 4),(R (R Z5042 u15 15) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1905 117),Z7038,(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2660,Z3471⟩,⟨⟨(R u96 Z1213 96),Z5727,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2058,(R (R Z7488 u64 64) u128 128),Z2058,Z2058⟩,(R u53 (R u22 Z2760 22) 53),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3808,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1300,Z5853,Z1300,Z1300⟩,⟨Z2083,Z7575,Z2083,Z2083⟩,(R u117 Z2833 117)⟩,⟨⟨(R u68 Z365 68),(R (R Z4817 u14 14) u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1481,Z6350,Z1481,Z1481⟩,Z2293,(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z4940 u15 15) u79 79),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1765,(R (R Z6710 u64 64) u128 128),Z1765,Z1765⟩,Z2484,(R Z3232 u64 64)⟩,⟨⟨(R u53 (R u22 Z1032 22) 53),Z5302,(R u53 (R u22 Z1032 22) 53),(R u53 (R u22 Z1032 22) 53)⟩,⟨Z1965,Z7191,Z1965,Z1965⟩,Z2699,Z3586⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3860,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1337,Z5990,Z1337,Z1337⟩,⟨(R (R u42 Z2162 42) u46 46),Z7671,(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,Z2882⟩,⟨⟨(R u65 Z418 65),(R (R Z4850 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1551 u78 78) u86 86),Z6438,(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,Z2346,(R u121 Z3027 121)⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4997 u15 15) u79 79),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1818,Z6821,Z1818,Z1818⟩,(R u121 (R u117 Z2544 117) 121),Z3353⟩,⟨⟨(R u22 Z1100 22),Z5528,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1998,Z7295,Z1998,Z1998⟩,(R u53 Z2726 53),Z3651⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3885,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u91 Z1392 91),Z6122,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2223,(R (R Z7732 u64 64) u128 128),Z2223,Z2223⟩,(R u57 Z2918 57)⟩,⟨⟨Z493,(R (R Z4877 u14 14) u78 78),Z493,Z493⟩,⟨(R u96 Z1637 96),(R (R Z6530 u64 64) u128 128),(R u96 Z1637 96),(R u96 Z1637 96)⟩,Z2407,Z3088⟩,⟨⟨(R (R Z938 u3 3) u27 27),(R (R Z5025 u15 15) u79 79),(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,⟨(R u68 Z1859 68),(R (R Z6931 u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2610,Z3420⟩,⟨⟨Z1167,Z5683,Z1167,Z1167⟩,⟨Z2030,(R (R Z7433 u64 64) u128 128),Z2030,Z2030⟩,(R u117 Z2747 117),Z3713⟩⟩,⟨⟨⟨(R (R Z329 u67 67) u79 79),(R (R Z4768 u14 14) u78 78),(R (R Z329 u67 67) u79 79),(R (R Z329 u67 67) u79 79)⟩,⟨(R u96 Z1433 96),(R (R Z6290 u64 64) u128 128),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u42 Z2253 42),(R (R Z7841 u64 64) u128 128),(R u42 Z2253 42),(R u42 Z2253 42)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u4 Z563 4),(R (R Z4897 u14 14) u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u65 Z1692 65),Z6646,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2441,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u4 Z984 4),(R (R Z5046 u15 15) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1913 117),Z7070,(R u117 Z1913 117),(R u117 Z1913 117)⟩,Z2667,Z3493⟩,⟨⟨(R u96 Z1228 96),Z5737,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2062,Z7514,Z2062,Z2062⟩,(R u117 Z2780 117),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3828,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1313,Z5860,Z1313,Z1313⟩,⟨(R u121 Z2121 121),Z7602,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u117 Z2843 117)⟩,⟨⟨(R u68 Z372 68),(R (R Z4822 u14 14) u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1497,Z6366,Z1497,Z1497⟩,Z2310,(R u121 Z2977 121)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4950 u15 15) u79 79),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1789 u3 3),(R (R Z6730 u64 64) u128 128),(R Z1789 u3 3),(R Z1789 u3 3)⟩,Z2493,Z3237⟩,⟨⟨(R u117 Z1065 117),Z5393,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1971,(R (R Z7237 u64 64) u128 128),Z1971,Z1971⟩,Z2706,Z3594⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3873,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u91 Z1370 91),(R (R Z6026 u64 64) u128 128),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2196,(R (R Z7677 u64 64) u128 128),Z2196,Z2196⟩,Z2891⟩,⟨⟨(R u65 Z427 65),(R (R Z4854 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z6470,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,Z2382,(R u121 Z3037 121)⟩,⟨⟨(R u65 Z845 65),(R (R Z5003 u15 15) u79 79),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1828 4),(R (R Z6828 u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2576,Z3373⟩,⟨⟨Z1135,Z5586,Z1135,Z1135⟩,⟨Z2010,(R (R Z7342 u64 64) u128 128),Z2010,Z2010⟩,(R u53 Z2732 53),Z3682⟩⟩,⟨⟨⟨(R (R (R Z275 u66 66) u78 78) u86 86),(R (R (R (R Z4737 u14 14) u15 15) u78 78) u79 79),(R (R (R Z275 u66 66) u78 78) u86 86),(R (R (R Z275 u66 66) u78 78) u86 86)⟩,⟨Z1410,Z6158,Z1410,Z1410⟩,⟨Z2232,(R (R Z7802 u64 64) u128 128),Z2232,Z2232⟩,(R u57 Z2927 57)⟩,⟨⟨Z523,(R (R Z4882 u14 14) u78 78),Z523,Z523⟩,⟨(R u96 Z1644 96),Z6546,(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2415,(R Z3099 u128 128)⟩,⟨⟨(R u91 Z952 91),(R (R Z5030 u15 15) u79 79),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1864 68),Z6976,(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2634,Z3427⟩,⟨⟨Z1179,Z5692,Z1179,Z1179⟩,⟨Z2038,Z7466,Z2038,Z2038⟩,(R u117 Z2752 117),Z3727⟩⟩,⟨⟨⟨Z334,(R (R Z4785 u14 14) u78 78),Z334,Z334⟩,⟨Z1448,Z6302,Z1448,Z1448⟩,⟨Z2267,(R (R (R Z7850 u46 46) u64 64) u128 128),Z2267,Z2267⟩,(R u121 Z2944 121)⟩,⟨⟨(R u68 Z580 68),(R (R Z4901 u14 14) u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1706,Z6662,Z1706,Z1706⟩,(R Z2451 u79 79),(R Z3183 u46 46)⟩,⟨⟨(R u4 Z990 4),(R (R Z5052 u15 15) u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1931,Z7087,Z1931,Z1931⟩,Z2674,Z3527⟩,⟨⟨(R u57 Z1254 57),Z5751,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2067,(R (R Z7530 u64 64) u128 128),Z2067,Z2067⟩,(R u117 Z2785 117),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),Z3835,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1325,Z5866,Z1325,Z1325⟩,⟨(R u121 Z2128 121),Z7640,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u117 Z2847 117)⟩,⟨⟨(R u68 Z379 68),(R (R Z4841 u14 14) u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u22 Z1505 22),Z6390,(R u22 Z1505 22),(R u22 Z1505 22)⟩,(R Z2320 u46 46),Z2999⟩,⟨⟨(R Z651 u79 79),(R (R Z4970 u15 15) u79 79),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1803,Z6767,Z1803,Z1803⟩,Z2502,(R Z3260 u128 128)⟩,⟨⟨(R u22 Z1079 22),Z5405,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z1975,Z7269,Z1975,Z1975⟩,Z2713,Z3620⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3877,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u91 Z1378 91),Z6062,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2210,(R (R Z7686 u64 64) u128 128),Z2210,Z2210⟩,(R Z2906 u128 128)⟩,⟨⟨Z436,(R (R Z4858 u14 14) u78 78),Z436,Z436⟩,⟨(R u96 (R u91 Z1586 91) 96),(R (R Z6489 u64 64) u128 128),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,(R (R Z2397 u78 78) u106 106),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z888 u2 2),(R (R Z5007 u15 15) u79 79),(R Z888 u2 2),(R Z888 u2 2)⟩,⟨(R u4 Z1836 4),Z6866,(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2585,Z3385⟩,⟨⟨Z1152,Z5660,Z1152,Z1152⟩,⟨Z2018,(R (R Z7397 u64 64) u128 128),Z2018,Z2018⟩,(R u117 Z2738 117),Z3690⟩⟩,⟨⟨⟨(R (R Z302 u3 3) u15 15),(R (R (R (R Z4743 u14 14) u15 15) u78 78) u79 79),(R (R Z302 u3 3) u15 15),(R (R Z302 u3 3) u15 15)⟩,⟨(R Z1420 u32 32),Z6174,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2238,(R (R Z7816 u64 64) u128 128),Z2238,Z2238⟩,(R u121 Z2931 121)⟩,⟨⟨Z546,(R (R Z4889 u14 14) u78 78),Z546,Z546⟩,⟨(R (R u96 Z1654 96) u128 128),Z6578,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,Z2428,(R Z3104 u128 128)⟩,⟨⟨(R u91 Z961 91),(R (R Z5035 u15 15) u79 79),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u53 Z1885 53),(R (R Z7026 u64 64) u128 128),(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z2646,Z3443⟩,⟨⟨(R u22 Z1186 22),Z5720,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2052,(R (R Z7478 u64 64) u128 128),Z2052,Z2052⟩,(R u53 Z2756 53),Z3738⟩⟩,⟨⟨⟨(R u4 Z341 4),(R (R Z4791 u14 14) u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1469,Z6322,Z1469,Z1469⟩,Z2276,(R u57 Z2948 57)⟩,⟨⟨(R u68 Z587 68),(R (R Z4926 u15 15) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u42 Z1729 42),Z6682,(R u42 Z1729 42),(R u42 Z1729 42)⟩,Z2461,(R Z3205 u128 128)⟩,⟨⟨(R u68 Z1006 68),Z5224,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1948 u46 46),(R (R Z7127 u64 64) u128 128),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z2680,Z3540⟩,⟨⟨(R u121 (R u91 Z1274 91) 121),Z5802,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2073,Z7543,Z2073,Z2073⟩,(R u53 Z2809 53),Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3801,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1288,Z5838,Z1288,Z1288⟩,⟨Z2080,(R (R (R Z7563 u46 46) u64 64) u128 128),Z2080,Z2080⟩,(R u53 Z2820 53)⟩,⟨⟨(R u4 Z352 4),(R (R Z4798 u14 14) u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1474,Z6342,Z1474,Z1474⟩,(R Z2290 u106 106),(R u57 Z2953 57)⟩,⟨⟨Z618,(R (R Z4935 u15 15) u79 79),Z618,Z618⟩,⟨(R (R Z1762 u66 66) u106 106),(R (R (R Z6700 u46 46) u64 64) u128 128),(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,(R (R Z2480 u46 46) u64 64),Z3211⟩,⟨⟨(R u68 Z1015 68),Z5279,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1961,(R (R Z7171 u64 64) u128 128),Z1961,Z1961⟩,Z2694,Z3582⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3854,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1332,Z5954,Z1332,Z1332⟩,⟨(R u42 Z2152 42),Z7665,(R u42 Z2152 42),(R u42 Z2152 42)⟩,Z2878⟩,⟨⟨(R u1 Z395 1),(R (R Z4846 u14 14) u78 78),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u96 Z1530 96),Z6426,(R u96 Z1530 96),(R u96 Z1530 96)⟩,Z2342,(R u57 Z3011 57)⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4993 u15 15) u79 79),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R Z1815 u67 67),Z6794,(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R u57 (R u53 Z2512 53) 57),Z3341⟩,⟨⟨(R u22 Z1090 22),Z5523,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z1986,(R (R (R Z7289 u46 46) u64 64) u128 128),Z1986,Z1986⟩,Z2718,Z3645⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3882,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u91 Z1389 91),(R (R Z6100 u64 64) u128 128),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2220,(R (R Z7722 u64 64) u128 128),Z2220,Z2220⟩,(R Z2911 u128 128)⟩,⟨⟨(R (R Z490 u66 66) u106 106),(R (R Z4873 u14 14) u78 78),(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,⟨(R u96 Z1633 96),Z6498,(R u96 Z1633 96),(R u96 Z1633 96)⟩,Z2403,(R Z3075 u64 64)⟩,⟨⟨(R (R Z916 u66 66) u86 86),(R (R Z5021 u15 15) u79 79),(R (R Z916 u66 66) u86 86),(R (R Z916 u66 66) u86 86)⟩,⟨(R u68 Z1853 68),(R (R Z6882 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2607,Z3415⟩,⟨⟨Z1162,Z5676,Z1162,Z1162⟩,⟨Z2027,Z7426,Z2027,Z2027⟩,(R u117 Z2743 117),Z3708⟩⟩,⟨⟨⟨Z317,(R (R (R (R Z4748 u14 14) u15 15) u78 78) u79 79),Z317,Z317⟩,⟨(R u96 (R u91 Z1427 91) 96),(R (R Z6232 u64 64) u128 128),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R u42 Z2243 42),(R (R Z7832 u64 64) u128 128),(R u42 Z2243 42),(R u42 Z2243 42)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u4 Z557 4),(R (R Z4894 u14 14) u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1659,Z6634,Z1659,Z1659⟩,Z2435,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u4 Z978 4),(R (R Z5043 u15 15) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1907 117),Z7042,(R u117 Z1907 117),(R u117 Z1907 117)⟩,Z2661,Z3472⟩,⟨⟨(R u96 Z1216 96),Z5729,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2059,Z7498,Z2059,Z2059⟩,(R u53 Z2761 53),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3823,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1302,Z5854,Z1302,Z1302⟩,⟨(R u57 (R u42 Z2086 42) 57),(R (R Z7577 u64 64) u128 128),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R u117 Z2834 117)⟩,⟨⟨(R u68 Z366 68),(R (R Z4818 u14 14) u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1487,Z6354,Z1487,Z1487⟩,(R Z2294 u106 106),(R u121 Z2973 121)⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z4944 u15 15) u79 79),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1782,Z6716,Z1782,Z1782⟩,Z2485,(R Z3233 u64 64)⟩,⟨⟨(R u53 Z1038 53),Z5303,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1966,Z7199,Z1966,Z1966⟩,Z2701,Z3589⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z3861,(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨Z1338,Z6002,Z1338,Z1338⟩,⟨Z2189,(R (R Z7672 u64 64) u128 128),Z2189,Z2189⟩,(R Z2883 u64 64)⟩,⟨⟨(R u65 Z421 65),(R (R Z4851 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1553,Z6442,Z1553,Z1553⟩,Z2347,(R u121 Z3028 121)⟩,⟨⟨(R u1 Z814 1),(R (R Z4998 u15 15) u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1822 4),Z6822,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u121 (R u117 Z2550 117) 121),Z3355⟩,⟨⟨(R u22 Z1101 22),Z5572,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2007,(R (R Z7306 u64 64) u128 128),Z2007,Z2007⟩,(R u53 Z2728 53),Z3671⟩⟩,⟨⟨⟨Z225,Z3886,Z225,Z225⟩,⟨(R u91 Z1393 91),Z6126,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2224,Z7746,Z2224,Z2224⟩,(R u57 Z2920 57)⟩,⟨⟨(R (R (R Z514 u3 3) u15 15) u27 27),(R (R Z4878 u14 14) u78 78),(R (R (R Z514 u3 3) u15 15) u27 27),(R (R (R Z514 u3 3) u15 15) u27 27)⟩,⟨(R u96 Z1638 96),(R (R Z6532 u64 64) u128 128),(R u96 Z1638 96),(R u96 Z1638 96)⟩,Z2409,Z3092⟩,⟨⟨(R (R Z941 u3 3) u27 27),(R (R Z5027 u15 15) u79 79),(R (R Z941 u3 3) u27 27),(R (R Z941 u3 3) u27 27)⟩,⟨(R u68 Z1860 68),Z6934,(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z2611,Z3422⟩,⟨⟨Z1169,Z5687,Z1169,Z1169⟩,⟨Z2032,Z7441,Z2032,Z2032⟩,(R u117 Z2748 117),Z3719⟩⟩,⟨⟨⟨(R Z330 u67 67),(R (R Z4775 u14 14) u78 78),(R Z330 u67 67),(R Z330 u67 67)⟩,⟨(R u96 Z1438 96),(R (R Z6292 u64 64) u128 128),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u42 Z2254 42),(R (R Z7842 u64 64) u128 128),(R u42 Z2254 42),(R u42 Z2254 42)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u4 Z564 4),(R (R Z4898 u14 14) u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u65 Z1694 65),(R (R Z6650 u64 64) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2444,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u4 Z986 4),(R (R Z5047 u15 15) u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1914 117),Z7071,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2668,Z3501⟩,⟨⟨(R Z1231 u86 86),Z5738,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2064,Z7519,Z2064,Z2064⟩,(R u117 Z2781 117),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3829,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1316,Z5861,Z1316,Z1316⟩,⟨(R u121 Z2123 121),Z7609,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u117 Z2844 117)⟩,⟨⟨(R u68 Z373 68),(R (R Z4825 u14 14) u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1498,Z6374,Z1498,Z1498⟩,(R Z2316 u46 46),(R u121 Z2979 121)⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4951 u15 15) u79 79),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R Z1790 u3 3),Z6745,(R Z1790 u3 3),(R Z1790 u3 3)⟩,Z2495,Z3257⟩,⟨⟨(R u117 Z1067 117),Z5396,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1972,Z7245,Z1972,Z1972⟩,Z2707,Z3596⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3874,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u91 Z1373 91),(R (R Z6028 u64 64) u128 128),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2198,(R (R Z7681 u64 64) u128 128),Z2198,Z2198⟩,Z2892⟩,⟨⟨(R u65 Z428 65),(R (R Z4855 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1581 96),Z6474,(R u96 Z1581 96),(R u96 Z1581 96)⟩,Z2388,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u65 Z849 65),(R (R Z5004 u15 15) u79 79),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1831 4),Z6836,(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2580,Z3375⟩,⟨⟨Z1137,Z5657,Z1137,Z1137⟩,⟨Z2011,(R (R Z7387 u64 64) u128 128),Z2011,Z2011⟩,(R u53 Z2735 53),Z3683⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u86 86),(R (R (R (R Z4739 u14 14) u15 15) u78 78) u79 79),(R (R Z277 u66 66) u86 86),(R (R Z277 u66 66) u86 86)⟩,⟨(R (R Z1415 u27 27) u32 32),Z6162,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2233,(R (R Z7807 u64 64) u128 128),Z2233,Z2233⟩,(R u57 Z2928 57)⟩,⟨⟨(R u91 Z529 91),(R (R Z4884 u14 14) u78 78),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u96 Z1646 96),Z6550,(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2418,(R Z3100 u128 128)⟩,⟨⟨(R u91 Z954 91),(R (R Z5031 u15 15) u79 79),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1871,(R (R Z6981 u64 64) u128 128),Z1871,Z1871⟩,Z2635,Z3428⟩,⟨⟨Z1180,Z5694,Z1180,Z1180⟩,⟨Z2041,(R (R Z7467 u64 64) u128 128),Z2041,Z2041⟩,Z2753,Z3733⟩⟩,⟨⟨⟨(R u4 Z335 4),(R (R Z4787 u14 14) u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1450,Z6310,Z1450,Z1450⟩,⟨Z2273,(R (R (R Z7851 u46 46) u64 64) u128 128),Z2273,Z2273⟩,(R u121 Z2945 121)⟩,⟨⟨(R u68 Z581 68),(R (R Z4902 u14 14) u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1712,(R (R Z6670 u64 64) u128 128),Z1712,Z1712⟩,(R Z2452 u79 79),(R (R Z3184 u46 46) u64 64)⟩,⟨⟨(R u68 Z999 68),(R (R Z5053 u15 15) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1937,Z7104,Z1937,Z1937⟩,Z2675,Z3530⟩,⟨⟨(R u121 (R u91 Z1265 91) 121),Z5790,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2070,Z7536,Z2070,Z2070⟩,(R u117 Z2787 117),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),Z3837,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1326,Z5867,Z1326,Z1326⟩,⟨(R Z2131 u106 106),(R (R Z7642 u64 64) u128 128),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u117 Z2848 117)⟩,⟨⟨Z384,(R (R Z4842 u14 14) u78 78),Z384,Z384⟩,⟨Z1507,Z6394,Z1507,Z1507⟩,Z2321,(R u57 Z3000 57)⟩,⟨⟨Z758,(R (R Z4973 u15 15) u79 79),Z758,Z758⟩,⟨Z1805,(R (R Z6778 u64 64) u128 128),Z1805,Z1805⟩,(R Z2504 u128 128),Z3263⟩,⟨⟨(R u22 Z1082 22),Z5407,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1976,(R (R Z7271 u64 64) u128 128),Z1976,Z1976⟩,Z2714,Z3633⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3878,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u91 Z1379 91),Z6078,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2212,(R (R Z7687 u64 64) u128 128),Z2212,Z2212⟩,(R Z2907 u128 128)⟩,⟨⟨Z440,(R (R Z4868 u14 14) u78 78),Z440,Z440⟩,⟨(R u96 Z1588 96),(R (R Z6490 u64 64) u128 128),(R u96 Z1588 96),(R u96 Z1588 96)⟩,(R (R Z2399 u78 78) u106 106),Z3052⟩,⟨⟨(R (R Z911 u66 66) u86 86),(R (R Z5008 u15 15) u79 79),(R (R Z911 u66 66) u86 86),(R (R Z911 u66 66) u86 86)⟩,⟨(R u4 Z1837 4),Z6871,(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2599,Z3386⟩,⟨⟨Z1156,Z5661,Z1156,Z1156⟩,⟨Z2021,Z7408,Z2021,Z2021⟩,(R u117 Z2739 117),Z3691⟩⟩,⟨⟨⟨(R (R Z303 u3 3) u15 15),(R (R (R (R Z4744 u14 14) u15 15) u78 78) u79 79),(R (R Z303 u3 3) u15 15),(R (R Z303 u3 3) u15 15)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z6210,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2239,(R (R Z7817 u64 64) u128 128),Z2239,Z2239⟩,(R u121 Z2932 121)⟩,⟨⟨(R u4 Z548 4),(R (R Z4890 u14 14) u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R u96 Z1655 96) u128 128),Z6594,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,Z2429,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z966 u67 67),(R (R Z5036 u15 15) u79 79),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R u53 Z1888 53),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u53 Z1888 53),(R u53 Z1888 53)⟩,Z2648,Z3445⟩,⟨⟨Z1189,Z5721,Z1189,Z1189⟩,⟨Z2053,(R (R Z7482 u64 64) u128 128),Z2053,Z2053⟩,(R u53 (R u22 Z2757 22) 53),Z3739⟩⟩,⟨⟨⟨(R u4 Z345 4),(R (R Z4792 u14 14) u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1470,Z6326,Z1470,Z1470⟩,Z2278,(R u57 (R u42 Z2949 42) 57)⟩,⟨⟨(R u68 Z589 68),(R (R Z4928 u15 15) u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1735 u2 2),(R (R Z6686 u64 64) u128 128),(R Z1735 u2 2),(R Z1735 u2 2)⟩,Z2463,(R Z3206 u128 128)⟩,⟨⟨(R u68 Z1008 68),Z5226,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1949 u46 46),Z7142,(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z2681,Z3563⟩,⟨⟨(R u121 (R u91 Z1276 91) 121),Z5815,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2076,(R (R Z7545 u64 64) u128 128),Z2076,Z2076⟩,(R u53 Z2810 53),Z3784⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23975 ok23975)
