import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s38730 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162371) (lf 90117) (lf 90117)) (node (lf 1008894837821472912) (lf 98963563118597) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8389107757) (lf 963864884297777196) (lf 8389107757) (lf 8389107757)) (node (lf 66526426865737) (lf 7674674273965792755724) (lf 66526426865737) (lf 66526426865737))) (node (node (lf 1646725) (lf 3457327) (lf 1646725) (lf 1646725)) (node (lf 3959791659) (lf 113260301500446) (lf 3959791659) (lf 3959791659)) (node (lf 945866985711370435) (lf 8486466143189543338036) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 843875) (lf 7674674278363839266836) (lf 843875) (lf 843875))) (node (node (lf 14026940559) (lf 3359067) (lf 14026940559) (lf 14026940559)) (node (lf 96218744414351) (lf 112162668904506) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436448837) (lf 1008908578629353530) (lf 5436448837) (lf 5436448837)) (node (lf 1126030764565676202) (lf 6789140497428692369440) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 10805780631) (lf 8926461959) (lf 10805780631) (lf 10805780631)) (node (lf 6936804533563976614036) (lf 17046683768) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839167571) (lf 846754801915494414) (lf 5839167571) (lf 5839167571)) (node (lf 8389566517) (lf 7969885249331675054128) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1138823) (lf 3244301) (lf 1138823) (lf 1138823)) (node (lf 99517145063587) (lf 102263507599418) (lf 99517145063587) (lf 99517145063587)) (node (lf 4228341791) (lf 927837185984872494) (lf 4228341791) (lf 4228341791)) (node (lf 1008925627905540248) (lf 6789077437138304417806) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 13624254603) (lf 3309881) (lf 13624254603) (lf 13624254603)) (node (lf 33538393350181) (lf 116559775957036) (lf 33538393350181) (lf 33538393350181)) (node (lf 56630687948871) (lf 954876376337989686) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273252903) (lf 6789122477532624715798) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14161191059) (lf 3178857) (lf 14161191059) (lf 14161191059)) (node (lf 7583703087) (lf 126457528238156) (lf 7583703087) (lf 7583703087)) (node (lf 1062963875027697804) (lf 7896161339924160348238) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8523751535) (lf 1153022670414479392) (lf 8523751535) (lf 8523751535))) (node (node (lf 837756402512576650) (lf 13690830855) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 93696104730988573316399126) (lf 86869472100382) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48933972254741) (lf 936838890701586468) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798679) (lf 1153029269094957112) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1220741) (lf 3211543) (lf 1220741) (lf 1220741)) (node (lf 96218610196643) (lf 116557158760532) (lf 96218610196643) (lf 96218610196643)) (node (lf 69823216672799) (lf 7822347324439237607470) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101255887) (lf 1153011674090078222) (lf 15101255887) (lf 15101255887))) (node (node (lf 918813498284261508) (lf 3195205) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318390243469) (lf 11677679662) (lf 97318390243469) (lf 97318390243469)) (node (lf 4899528773) (lf 123151745499190) (lf 4899528773) (lf 4899528773)) (node (lf 1908841) (lf 1153022669743390742) (lf 1908841) (lf 1908841))) (node (node (lf 954846693886673028) (lf 3482023) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3959857203) (lf 123159530176596) (lf 3959857203) (lf 3959857203)) (node (lf 14027448463) (lf 9298122900026426048596) (lf 14027448463) (lf 14027448463)) (node (lf 62129454063665) (lf 7674638258362913259556) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 34636696838159) (lf 1089648) (lf 34636696838159) (lf 34636696838159)) (node (lf 12416614568) (lf 954849989938020382) (lf 12416614568) (lf 12416614568)) (node (lf 48934106587159) (lf 882808887701962812) (lf 48934106587159) (lf 48934106587159)) (node (lf 2089211) (lf 1153040264614051902) (lf 2089211) (lf 2089211)))) (node (node (node (lf 335877) (lf 3195173) (lf 335877) (lf 335877)) (node (lf 3825606697) (lf 8926462042) (lf 3825606697) (lf 3825606697)) (node (lf 4094107681) (lf 954862082686631988) (lf 4094107681) (lf 4094107681)) (node (lf 6510288977) (lf 5682272796012252938260) (lf 6510288977) (lf 6510288977))) (node (node (lf 7600842271574581174406) (lf 3490127) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 26941189349415) (lf 12080513076) (lf 26941189349415) (lf 26941189349415)) (node (lf 15638012101) (lf 927843783860142138) (lf 15638012101) (lf 15638012101)) (node (lf 909411) (lf 6789194537325686030362) (lf 909411) (lf 909411))) (node (node (lf 7895918115861830975622) (lf 3187075) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93091568025198314593337380) (lf 983130) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62128917192781) (lf 1035945569556414550) (lf 62128917192781) (lf 62128917192781)) (node (lf 111830139851395718072385586) (lf 1153025969352065062) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 105014031999119) (lf 954857687928700972) (lf 105014031999119) (lf 105014031999119)) (node (lf 103916399583387) (lf 6862999537914772619308) (lf 103916399583387) (lf 103916399583387)) (node (lf 14430134471) (lf 7674512144379207122956) (lf 14430134471) (lf 14430134471)) (lf 14093884496544902529086)))) (node (node (node (node (lf 155655) (lf 3416479) (lf 155655) (lf 155655)) (node (lf 11208532131) (lf 1135006070465789957) (lf 11208532131) (lf 11208532131)) (node (lf 139100906021045) (lf 963864886311043116) (lf 139100906021045) (lf 139100906021045)) (node (lf 103972048106303450790821912) (lf 1153029266142167052) (lf 103972048106303450790821912) (lf 103972048106303450790821912))) (node (node (lf 1384601) (lf 3375413) (lf 1384601) (lf 1384601)) (node (lf 3959775243) (lf 123155906297886) (lf 3959775243) (lf 3959775243)) (node (lf 11953868501719538221060) (lf 98964100300852) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15906709669) (lf 1153035863748902932) (lf 15906709669) (lf 15906709669))) (node (node (lf 11879587985) (lf 3490139) (lf 11879587985) (lf 11879587985)) (node (lf 131404458745999) (lf 12482986042) (lf 131404458745999) (lf 131404458745999)) (node (lf 7315496973) (lf 1144016568390189114) (lf 7315496973) (lf 7315496973)) (node (lf 7584194605) (lf 6789194540624220913696) (lf 7584194605) (lf 7584194605))) (node (node (lf 12416393365) (lf 11543085061) (lf 12416393365) (lf 12416393365)) (node (lf 9002857884217955877012) (lf 7895981169550786134046) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916739) (lf 140754333843470) (lf 14295916739) (lf 14295916739)) (node (lf 16980549813) (lf 1153040263674527792) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1335435) (lf 3211535) (lf 1335435) (lf 1335435)) (node (lf 99517413531813) (lf 954875280114745420) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341879) (lf 1035923578652377134) (lf 8523341879) (lf 8523341879)) (node (lf 12765696388194831515674) (lf 5903651735997144842254) (lf 12765696388194831515674) (lf 12765696388194831515674))) (node (node (lf 11476885643) (lf 3473723) (lf 11476885643) (lf 11476885643)) (node (lf 90671650296583557193433100) (lf 126455380754476) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 98531217821735768226848774) (lf 1135020364117164086) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563297027211302) (lf 8560009908611962896406) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 12013756563) (lf 3309929) (lf 12013756563) (lf 12013756563)) (node (lf 7583703081) (lf 139651667968076) (lf 7583703081) (lf 7583703081)) (node (lf 44535523106831) (lf 963883578008715342) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927759) (lf 7674701306558673305632) (lf 7449927759) (lf 7449927759))) (node (node (lf 102264984453258) (lf 14228168788) (lf 102264984453258) (lf 102264984453258)) (node (lf 66524279136309) (lf 7600896314765679738910) (lf 66524279136309) (lf 66524279136309)) (node (lf 117112149942421) (lf 846773493613166640) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783959) (lf 1153040264211398712) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 188423) (lf 3326231) (lf 188423) (lf 188423)) (node (lf 8486285992611741450374) (lf 116555749425157) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 140200551768223) (lf 954858786031042606) (lf 140200551768223) (lf 140200551768223)) (node (lf 15101190303) (lf 7674638246268285353998) (lf 15101190303) (lf 15101190303))) (node (node (lf 1171471) (lf 3342661) (lf 1171471) (lf 1171471)) (node (lf 130304007577741) (lf 11677925422) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436416069) (lf 138546787336246) (lf 5436416069) (lf 5436416069)) (node (lf 66527500754985) (lf 8560145016600784257046) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1237015) (lf 3391859) (lf 1237015) (lf 1237015)) (node (lf 12148170915) (lf 138552693194836) (lf 12148170915) (lf 12148170915)) (node (lf 13893197967) (lf 116556286345300) (lf 13893197967) (lf 13893197967)) (node (lf 13577312605488242360368) (lf 1153024869706203172) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10805829787) (lf 983047) (lf 10805829787) (lf 10805829787)) (node (lf 101716906541208) (lf 9298122870339612098590) (lf 101716906541208) (lf 101716906541208)) (node (lf 12618104419557713788998) (lf 1044938474623098940) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 141304224719037) (lf 1153030369411907652) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 598033) (lf 3326245) (lf 598033) (lf 598033)) (node (lf 11879653543) (lf 126452763590758) (lf 11879653543) (lf 11879653543)) (node (lf 1441185969646010400) (lf 1144013269854765108) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1585320401054597152) (lf 5903651739295679725588) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 2214731791) (lf 3260753) (lf 2214731791) (lf 2214731791)) (node (lf 34637904994319) (lf 12482723894) (lf 34637904994319) (lf 34637904994319)) (node (lf 1663051) (lf 7896161328929044070458) (lf 1663051) (lf 1663051)) (node (lf 811051) (lf 7010591495007622332442) (lf 811051) (lf 811051))) (node (node (lf 1253401) (lf 3416479) (lf 1253401) (lf 1253401)) (node (lf 101716973740197) (lf 15033303136) (lf 101716973740197) (lf 101716973740197)) (node (lf 101553901350691461164236816) (lf 1135030259721961562) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2007219) (lf 7674674293757002055728) (lf 2007219) (lf 2007219))) (node (node (lf 7010483411371519295630) (lf 810743599364210734) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9224227824150619963546) (lf 1135001672419295276) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14430036119) (lf 6789122472035066576908) (lf 14430036119) (lf 14430036119)) (lf 141304358887615)))) (node (node (node (node (lf 548875) (lf 3178761) (lf 548875) (lf 548875)) (node (lf 12013854883) (lf 8926216246) (lf 12013854883) (lf 12013854883)) (node (lf 1135011022429913260) (lf 1144008871808548908) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 119311441764553) (lf 1153049057351761932) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 1138699) (lf 3522869) (lf 1138699) (lf 1138699)) (node (lf 11611234443) (lf 138549069316126) (lf 11611234443) (lf 11611234443)) (node (lf 14295802051) (lf 1135006070466347060) (lf 14295802051) (lf 14295802051)) (node (lf 15906414757) (lf 6789095455934860443670) (lf 15906414757) (lf 15906414757))) (node (node (lf 1543675923) (lf 3440993) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715651726) (lf 12483231802) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 112713566560397) (lf 8265096220299510841420) (lf 112713566560397) (lf 112713566560397)) (node (lf 2072813) (lf 7969786161343779700768) (lf 2072813) (lf 2072813))) (node (node (lf 14564139161) (lf 12080685108) (lf 14564139161) (lf 14564139161)) (node (lf 34638441930775) (lf 9371729702649489375262) (lf 34638441930775) (lf 34638441930775)) (node (lf 963886882651390098) (lf 846759199962005526) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2023543) (lf 7969840217733447778360) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597603) (lf 3326223) (lf 1597603) (lf 1597603)) (node (lf 6641602578041397330052) (lf 112159112495180) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 34638576148527) (lf 1144009971319881774) (lf 34638576148527) (lf 34638576148527)) (node (lf 6107603021) (lf 7674539167076483022862) (lf 6107603021) (lf 6107603021))) (node (node (lf 9887652990688889487364) (lf 3350935) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 90673421238059478307602444) (lf 139649520484396) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 127008023044291) (lf 116556286296118) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608413863) (lf 1153012774138593302) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 46732801155093) (lf 3457387) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318524526737) (lf 123159127523406) (lf 97318524526737) (lf 97318524526737)) (node (lf 12322920480632667160590) (lf 9371954909019137376334) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7449731119) (lf 7969885240535582031904) (lf 7449731119) (lf 7449731119))) (node (node (lf 18144022454287) (lf 14362402902) (lf 18144022454287) (lf 18144022454287)) (node (lf 66524279136297) (lf 7600977379558972555294) (lf 66524279136297) (lf 66524279136297)) (node (lf 134704470204565) (lf 140754334122032) (lf 134704470204565) (lf 134704470204565)) (node (lf 13872496543863466164280) (lf 1153029269363392572) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1237127) (lf 3277083) (lf 1237127) (lf 1237127)) (node (lf 1384489) (lf 116556286296071) (lf 1384489) (lf 1384489)) (node (lf 139650795946142) (lf 9298122879135705120814) (lf 139650795946142) (lf 139650795946142)) (node (lf 17114521759) (lf 1153022669206519822) (lf 17114521759) (lf 17114521759))) (node (node (lf 96216999387275) (lf 3260743) (lf 96216999387275) (lf 96216999387275)) (node (lf 130304812884109) (lf 102266661453876) (lf 130304812884109) (lf 130304812884109)) (node (lf 7047094345) (lf 138546787582006) (lf 7047094345) (lf 7047094345)) (node (lf 13282196222757367775272) (lf 1153040261929697302) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 84022336846697872777953286) (lf 3252619) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 837768498751226002) (lf 126458199326806) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 16040714383) (lf 116556286525524) (lf 16040714383) (lf 16040714383)) (node (lf 958547) (lf 8560081975002093977638) (lf 958547) (lf 958547))) (node (node (lf 105014166282383) (lf 16912449543) (lf 105014166282383) (lf 105014166282383)) (node (lf 94905178124558541550665770) (lf 1134993975838375966) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564384979) (lf 972881979761164350) (lf 14564384979) (lf 14564384979)) (node (lf 1153060609606975676) (lf 8560226107782356140102) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 79791760605869320014184452) (lf 3260711) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12416524453) (lf 139646903238776) (lf 12416524453) (lf 12416524453)) (node (lf 1597507) (lf 837768494254080052) (lf 1597507) (lf 1597507)) (node (lf 17248821457) (lf 7969714097152671875092) (lf 17248821457) (lf 17248821457))) (node (node (lf 3288473613) (lf 3473751) (lf 3288473613) (lf 3288473613)) (node (lf 91277957943850287122169870) (lf 14362001462) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13893214411) (lf 9298113878533520130106) (lf 13893214411) (lf 13893214411)) (node (lf 1958125) (lf 7969849208440028119066) (lf 1958125) (lf 1958125))) (node (node (lf 5972893719) (lf 3359103) (lf 5972893719) (lf 5972893719)) (node (lf 99517816152213) (lf 15435956326) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085556881) (lf 1144052852273938522) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056371) (lf 7674692308155511570480) (lf 2056371) (lf 2056371))) (node (node (lf 6509830175) (lf 927837189676056622) (lf 6509830175) (lf 6509830175)) (node (lf 4094124085) (lf 7600977387255553949740) (lf 4094124085) (lf 4094124085)) (node (lf 1777753) (lf 7674584201973245181964) (lf 1777753) (lf 1777753)) (lf 17114718399)))) (node (node (node (node (lf 1138821) (lf 3293449) (lf 1138821) (lf 1138821)) (node (lf 10773096719422698307588) (lf 8926462006) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 138551150149804) (lf 9372080991117006307372) (lf 138551150149804) (lf 138551150149804)) (node (lf 1008925627905638600) (lf 1153002877996924942) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 1812062219) (lf 3473719) (lf 1812062219) (lf 1812062219)) (node (lf 12550758563) (lf 11543167020) (lf 12550758563) (lf 12550758563)) (node (lf 14295867589) (lf 102262098051126) (lf 14295867589) (lf 14295867589)) (node (lf 129757942939812) (lf 8559982887014198624278) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 5570224147) (lf 3408231) (lf 5570224147) (lf 5570224147)) (node (lf 3288719405) (lf 116561923440716) (lf 3288719405) (lf 3288719405)) (node (lf 130305886822541) (lf 1135019264605634636) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484269) (lf 7010591498306157215776) (lf 16980484269) (lf 16980484269))) (node (node (lf 10404224882845061103626) (lf 1105974) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 65424633159703) (lf 9297969747952281223198) (lf 65424633159703) (lf 65424633159703)) (node (lf 5704933397) (lf 972865487086747680) (lf 5704933397) (lf 5704933397)) (node (lf 8121147447) (lf 7969849224932702535736) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 172037) (lf 3277077) (lf 172037) (lf 172037)) (node (lf 56628540203047) (lf 1008919575154917454) (lf 56628540203047) (lf 56628540203047)) (node (lf 69823216705583) (lf 9297996778346138517550) (lf 69823216705583) (lf 69823216705583)) (node (lf 8389402709) (lf 7010483402019495477262) (lf 8389402709) (lf 8389402709))) (node (node (lf 9887797121270329483268) (lf 3473729) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 103915460059301) (lf 112161863598126) (lf 103915460059301) (lf 103915460059301)) (node (lf 8486466154191170060422) (lf 1035945568885194806) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1108016365787996326) (lf 1153018271696814102) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 10182981059645284720644) (lf 3375473) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 97318457376912) (lf 138552290541646) (lf 97318457376912) (lf 97318457376912)) (node (lf 14027448519) (lf 963886874530332756) (lf 14027448519) (lf 14027448519)) (node (lf 17114718415) (lf 1153035864554209312) (lf 17114718415) (lf 17114718415))) (node (node (lf 34636831121423) (lf 15033171975) (lf 34636831121423) (lf 34636831121423)) (node (lf 66524279119913) (lf 927828392710619166) (lf 66524279119913) (lf 66524279119913)) (node (lf 9002984002601856041108) (lf 140749837197368) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1040507) (lf 1153049060572987452) (lf 1040507) (lf 1040507)))) (node (node (node (lf 335879) (lf 3244321) (lf 335879) (lf 335879)) (node (lf 7046766631) (lf 117655261069317) (lf 7046766631) (lf 7046766631)) (node (lf 4228325425) (lf 1135002771931398190) (lf 4228325425) (lf 4228325425)) (node (lf 139653010866334) (lf 1153030365788028942) (lf 139653010866334) (lf 139653010866334))) (node (node (lf 113811198828687) (lf 3359055) (lf 113811198828687) (lf 113811198828687)) (node (lf 8707709976289488486540) (lf 117659824472116) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14564270279) (lf 8265060181606887161914) (lf 14564270279) (lf 14564270279)) (node (lf 893027) (lf 7010483408616565243930) (lf 893027) (lf 893027))) (node (node (lf 87421443301523) (lf 3449251) (lf 87421443301523) (lf 87421443301523)) (node (lf 33538930286613) (lf 139652339056726) (lf 33538930286613) (lf 33538930286613)) (node (lf 62127843434573) (lf 117655797973078) (lf 62127843434573) (lf 62127843434573)) (node (lf 974899) (lf 1153022670817132582) (lf 974899) (lf 974899))) (node (node (lf 10671579287) (lf 1134993976442454046) (lf 10671579287) (lf 10671579287)) (node (lf 105016045559987) (lf 7895990184446622285868) (lf 105016045559987) (lf 105016045559987)) (node (lf 14564384919) (lf 140751984681048) (lf 14564384919) (lf 14564384919)) (node (lf 1720444884832141422) (lf 1153049061915164752) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1646727) (lf 3391789) (lf 1646727) (lf 1646727)) (node (lf 15637881001) (lf 98966650126366) (lf 15637881001) (lf 15637881001)) (node (lf 14161584323) (lf 8486457135990288580660) (lf 14161584323) (lf 14161584323)) (node (lf 123709622460577) (lf 7674638249566820237332) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 5436219409) (lf 3227993) (lf 5436219409) (lf 5436219409)) (node (lf 97318524477583) (lf 917558) (lf 97318524477583) (lf 97318524477583)) (node (lf 13893197963) (lf 1008908577555562554) (lf 13893197963) (lf 13893197963)) (node (lf 1958091) (lf 1153035864151556122) (lf 1958091) (lf 1958091))) (node (node (lf 3825475609) (lf 3473791) (lf 3825475609) (lf 3825475609)) (node (lf 101716973625493) (lf 983152) (lf 101716973625493) (lf 101716973625493)) (node (lf 1008921229322190992) (lf 138546787582064) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8389599349) (lf 7969849220534656024624) (lf 8389599349) (lf 8389599349))) (node (node (lf 88521290481808) (lf 1135002772535476270) (lf 88521290481808) (lf 88521290481808)) (node (lf 68723570860085) (lf 918828889500385324) (lf 68723570860085) (lf 68723570860085)) (node (lf 66526963769431) (lf 7674638245168773726220) (lf 66526963769431) (lf 66526963769431)) (lf 141304291885280))))) (node (node (node (node (node (lf 155653) (lf 3195139) (lf 155653) (lf 155653)) (node (lf 123156108083344) (lf 98964972896308) (lf 123156108083344) (lf 123156108083344)) (node (lf 68723570810925) (lf 8265105209906579554348) (lf 68723570810925) (lf 68723570810925)) (node (lf 66526426865689) (lf 1153022669072302092) (lf 66526426865689) (lf 66526426865689))) (node (node (lf 1253521) (lf 3522863) (lf 1253521) (lf 1253521)) (node (lf 3020251147) (lf 116558836432926) (lf 3020251147) (lf 3020251147)) (node (lf 1613893) (lf 963869284357554228) (lf 1613893) (lf 1613893)) (node (lf 811075) (lf 1153022669609173012) (lf 811075) (lf 811075))) (node (node (lf 10805715085) (lf 3391835) (lf 10805715085) (lf 10805715085)) (node (lf 105015105904783) (lf 113262180548666) (lf 105015105904783) (lf 105015105904783)) (node (lf 44535388872717) (lf 9298167921729048674362) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 6494001599448057430048) (lf 1941613) (lf 1941613))) (node (node (lf 12416393367) (lf 10603446277) (lf 12416393367) (lf 12416393367)) (node (lf 9002857885867424759972) (lf 139654889193596) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6107603027) (lf 936826794463068174) (lf 6107603027) (lf 6107603027)) (node (lf 7852433461) (lf 1153030368069730352) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1204359) (lf 3260685) (lf 1204359) (lf 1204359)) (node (lf 99517413499043) (lf 1135009369605242938) (lf 99517413499043) (lf 99517413499043)) (node (lf 8523341883) (lf 954858784151748654) (lf 8523341883) (lf 8523341883)) (node (lf 1008925627771322520) (lf 7010438366023221690382) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 10403045515) (lf 3359035) (lf 10403045515) (lf 10403045515)) (node (lf 26941055082509) (lf 117659287601196) (lf 26941055082509) (lf 26941055082509)) (node (lf 98530627489893313900199942) (lf 963883575726948406) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029808136231) (lf 7010483406417541988374) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10403111059) (lf 3211625) (lf 10403111059) (lf 10403111059)) (node (lf 62125695672361) (lf 13691125836) (lf 62125695672361) (lf 62125695672361)) (node (lf 1062962225558880396) (lf 954876378753957966) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584211023) (lf 7010609512704666730528) (lf 7584211023) (lf 7584211023))) (node (node (lf 86871821664394) (lf 13691314252) (lf 86871821664394) (lf 86871821664394)) (node (lf 1515577) (lf 1134993975837900830) (lf 1515577) (lf 1515577)) (node (lf 5704818709) (lf 846767996055027750) (lf 5704818709) (lf 5704818709)) (node (lf 7986798647) (lf 1153030368606601272) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1351813) (lf 3227927) (lf 1351813) (lf 1351813)) (node (lf 127005338443943) (lf 116557292978260) (lf 127005338443943) (lf 127005338443943)) (node (lf 105015911243935) (lf 927837188266770478) (lf 105015911243935) (lf 105015911243935)) (node (lf 17114603735) (lf 7674593210272011567118) (lf 17114603735) (lf 17114603735))) (node (node (lf 7527046280383705464964) (lf 3227973) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304007577765) (lf 123156980039726) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436416071) (lf 126450683035702) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642343) (lf 1153024868766679062) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7822230218758660702340) (lf 3506545) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3959873587) (lf 126458065109076) (lf 3959873587) (lf 3959873587)) (node (lf 131405666967695) (lf 1008922871206723668) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577312605488510992464) (lf 1153018272636338212) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10551816850933027094542) (lf 1106032) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 12416614552) (lf 9298113863140357341214) (lf 12416614552) (lf 12416614552)) (node (lf 48934106488855) (lf 891816086956720188) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056379) (lf 1153049060707205182) (lf 2056379) (lf 2056379)))) (node (node (node (lf 598021) (lf 3227941) (lf 598021) (lf 598021)) (node (lf 7046832169) (lf 138547525812314) (lf 7046832169) (lf 7046832169)) (node (lf 4094042145) (lf 963869282075590708) (lf 4094042145) (lf 4094042145)) (node (lf 6510288929) (lf 5903633724897170210836) (lf 6510288929) (lf 6510288929))) (node (node (lf 7600842271574514024582) (lf 3178833) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 26941189349391) (lf 12080578612) (lf 26941189349391) (lf 26941189349391)) (node (lf 14564335817) (lf 8265069188806141919290) (lf 14564335817) (lf 14564335817)) (node (lf 909387) (lf 7010555466210603302938) (lf 909387) (lf 909387))) (node (node (lf 963853893275631750) (lf 3219847) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93091568025198314593337364) (lf 16912449626) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62128917192777) (lf 9298194958719975735382) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023669) (lf 6936804530807277813808) (lf 2023669) (lf 2023669))) (node (node (lf 10671546511) (lf 94565516541957) (lf 10671546511) (lf 10671546511)) (node (lf 105015911276699) (lf 810742498443296812) (lf 105015911276699) (lf 105015911276699)) (node (lf 14430134423) (lf 1153002877862707212) (lf 14430134423) (lf 14430134423)) (lf 17249067255)))) (node (node (node (node (lf 548871) (lf 3514795) (lf 548871) (lf 548871)) (node (lf 11476967587) (lf 1135006071070359604) (lf 11476967587) (lf 11476967587)) (node (lf 139100906021037) (lf 1008900880974168108) (lf 139100906021037) (lf 139100906021037)) (node (lf 103972048137830297584074776) (lf 1153030365653811212) (lf 103972048137830297584074776) (lf 103972048137830297584074776))) (node (node (lf 1646745) (lf 3391797) (lf 1646745) (lf 1646745)) (node (lf 11745468587) (lf 126454441230366) (lf 11745468587) (lf 11745468587)) (node (lf 11953868503918762827780) (lf 1144013269855060020) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 16443580613) (lf 1153049057888632852) (lf 16443580613) (lf 16443580613))) (node (node (lf 14027071633) (lf 3539291) (lf 14027071633) (lf 14027071633)) (node (lf 7010555477762724118670) (lf 123157785346106) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827885064449117683724) (lf 927853681478058060) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8389501005) (lf 6936768493214165762080) (lf 8389501005) (lf 8389501005))) (node (node (lf 14563877013) (lf 11543830572) (lf 14563877013) (lf 14563877013)) (node (lf 9002857885867424645268) (lf 774706003366477854) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295916691) (lf 846758100450377748) (lf 14295916691) (lf 14295916691)) (node (lf 2007253) (lf 1153049059767681072) (lf 2007253) (lf 2007253)))) (node (node (node (lf 1597579) (lf 3244303) (lf 1597579) (lf 1597579)) (node (lf 11611218085) (lf 963882479369502796) (lf 11611218085) (lf 11611218085)) (node (lf 4228243487) (lf 95665028251694) (lf 4228243487) (lf 4228243487)) (node (lf 6510305365) (lf 6493947546356924235790) (lf 6510305365) (lf 6510305365))) (node (node (lf 13624369291) (lf 3506491) (lf 13624369291) (lf 13624369291)) (node (lf 90673421238059478307651620) (lf 11543642156) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 98531217821735768159698950) (lf 963886874261880886) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407277777095) (lf 1153009475603660822) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14161240211) (lf 3342697) (lf 14161240211) (lf 14161240211)) (node (lf 7583703057) (lf 116562057658446) (lf 7583703057) (lf 7583703057)) (node (lf 12322920481182758551622) (lf 113257214591054) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7449927727) (lf 7969849211738563002400) (lf 7449927727) (lf 7449927727))) (node (node (lf 837756402512576650) (lf 14228185172) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 3825655849) (lf 7822257243650597011486) (lf 3825655849) (lf 3825655849)) (node (lf 134704738771141) (lf 855780692867924016) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577781975) (lf 7674701321951836094524) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 319495) (lf 3162395) (lf 319495) (lf 319495)) (node (lf 1035920284480454790) (lf 116557158940756) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 105015844126878) (lf 954858786567913518) (lf 105015844126878) (lf 105015844126878)) (node (lf 17114603679) (lf 1153018271159943182) (lf 17114603679) (lf 17114603679))) (node (node (lf 43433863667727) (lf 3162439) (lf 43433863667727) (lf 43433863667727)) (node (lf 103915460010125) (lf 138550143057966) (lf 103915460010125) (lf 103915460010125)) (node (lf 5973286981) (lf 1135033558256894006) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642313) (lf 1153025968278323222) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 30238650327059) (lf 3424627) (lf 30238650327059) (lf 30238650327059)) (node (lf 12148170899) (lf 139652204838996) (lf 12148170899) (lf 12148170899)) (node (lf 16040714439) (lf 1135023662652145748) (lf 16040714439) (lf 16040714439)) (node (lf 13577312604388730732592) (lf 7674701308757696561188) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 88521357582479) (lf 1106040) (lf 88521357582479) (lf 88521357582479)) (node (lf 1531963) (lf 86869472395294) (lf 1531963) (lf 1531963)) (node (lf 12618104419557713788950) (lf 140750105632828) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 141304224653501) (lf 8560226106682844512324) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 335897) (lf 3162407) (lf 335897) (lf 335897)) (node (lf 12416524455) (lf 138547391594608) (lf 12416524455) (lf 12416524455)) (node (lf 1441185969645944864) (lf 7527109350565335220276) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 15101272273) (lf 1153006176934510612) (lf 15101272273) (lf 15101272273))) (node (node (lf 3288473615) (lf 3342673) (lf 3288473615) (lf 3288473615)) (node (lf 34637770743823) (lf 13690830902) (lf 34637770743823) (lf 34637770743823)) (node (lf 5302231115) (lf 954865381624414266) (lf 5302231115) (lf 5302231115)) (node (lf 1007659) (lf 1153022670011826202) (lf 1007659) (lf 1007659))) (node (node (lf 1677910037) (lf 3441021) (lf 1677910037) (lf 1677910037)) (node (lf 101716973740181) (lf 15033368672) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085573325) (lf 126451354222682) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023635) (lf 7969822198936891752496) (lf 2023635) (lf 2023635))) (node (node (lf 1318945) (lf 95666437537838) (lf 1318945) (lf 1318945)) (node (lf 9224218816401005428890) (lf 7822257251347178405932) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16577650839) (lf 7674566187574735667212) (lf 16577650839) (lf 16577650839)) (lf 17249067199)))) (node (node (node (node (lf 286739) (lf 3211529) (lf 286739) (lf 286739)) (node (lf 801734203301724323) (lf 123154362794038) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 138551150198964) (lf 9298167914032467279916) (lf 138551150198964) (lf 138551150198964)) (node (lf 119311441764505) (lf 5534689832924518449166) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 1006739467) (lf 3359031) (lf 1006739467) (lf 1006739467)) (node (lf 11745452195) (lf 139648580960286) (lf 11745452195) (lf 11745452195)) (node (lf 117111747322053) (lf 1144013269855305780) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443285669) (lf 7010456384819777716246) (lf 16443285669) (lf 16443285669))) (node (node (lf 1812111379) (lf 3490145) (lf 1812111379) (lf 1812111379)) (node (lf 8781505959783715618958) (lf 138550948364346) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306155323589) (lf 9298113888429124780108) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941709) (lf 8560081971703559094304) (lf 1941709) (lf 1941709))) (node (node (lf 7969822190145161576596) (lf 12080701492) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 31339772698647) (lf 810734797969588254) (lf 31339772698647) (lf 31339772698647)) (node (lf 1744981) (lf 140754333909014) (lf 1744981) (lf 1744981)) (node (lf 8523817079) (lf 1153024871048380472) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 7158066364012550996100) (lf 3178773) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 1135019265209892940) (lf 1368103) (lf 1368103)) (node (lf 34638576148511) (lf 7600896323561772761134) (lf 34638576148511) (lf 34638576148511)) (node (lf 8389353557) (lf 1153006176531857422) (lf 8389353557) (lf 8389353557))) (node (node (lf 9887797105876965343236) (lf 3375425) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 97318390292645) (lf 98967723868206) (lf 97318390292645) (lf 97318390292645)) (node (lf 127008023109831) (lf 1135023662652096566) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407143297191) (lf 6789194535126662774806) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10182836929063844724740) (lf 3506539) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 797232803100295312) (lf 126457662455886) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 114912858300615) (lf 1035941171509903438) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114718439) (lf 8560181050895361425440) (lf 17114718439) (lf 17114718439))) (node (node (lf 34636831121435) (lf 1089626) (lf 34636831121435) (lf 34636831121435)) (node (lf 66524279136281) (lf 918821193455861790) (lf 66524279136281) (lf 66524279136281)) (node (lf 1098997070630109380) (lf 846777891659677752) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 13872496543863466033208) (lf 1153030368875036732) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1368199) (lf 3359007) (lf 1368199) (lf 1368199)) (node (lf 2751782949) (lf 1135023663256404052) (lf 2751782949) (lf 2751782949)) (node (lf 4228358201) (lf 95665028546606) (lf 4228358201) (lf 4228358201)) (node (lf 17114456223) (lf 1153024868229808142) (lf 17114456223) (lf 17114456223))) (node (node (lf 96217938927759) (lf 3293511) (lf 96217938927759) (lf 96217938927759)) (node (lf 6936768500368374268044) (lf 112162266251316) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7047159881) (lf 139646433427510) (lf 7047159881) (lf 7047159881)) (node (lf 15638257833) (lf 1153049058022850582) (lf 15638257833) (lf 15638257833))) (node (node (lf 84023517438318590189256710) (lf 3375481) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1482805) (lf 14362214486) (lf 1482805) (lf 1482805)) (node (lf 8781587041621250719886) (lf 1135023662652325972) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 958515) (lf 1153018272770555942) (lf 958515) (lf 958515))) (node (node (lf 10805829775) (lf 16912539772) (lf 10805829775) (lf 10805829775)) (node (lf 94905178124558541550665754) (lf 1134993975838441502) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311441748119) (lf 140754334236734) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153060609606910140) (lf 8560262136579375169606) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 1187975) (lf 3309863) (lf 1187975) (lf 1187975)) (node (lf 15637749925) (lf 1144052852743716988) (lf 15637749925) (lf 15637749925)) (node (lf 4765294659) (lf 9297996781644673400884) (lf 4765294659) (lf 4765294659)) (node (lf 15101206689) (lf 8560009907512451268628) (lf 15101206689) (lf 15101206689))) (node (node (lf 5435957261) (lf 3490135) (lf 5435957261) (lf 5435957261)) (node (lf 91277957943849737030778894) (lf 737334) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 13758980291) (lf 963872580879171642) (lf 13758980291) (lf 13758980291)) (node (lf 2056429) (lf 8560145018799807512602) (lf 2056429) (lf 2056429))) (node (node (lf 2214797333) (lf 3383707) (lf 2214797333) (lf 2214797333)) (node (lf 103916265447589) (lf 15436021862) (lf 103916265447589) (lf 103916265447589)) (node (lf 1008921229322191048) (lf 1144037459111051360) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1728691) (lf 7969840213335401267248) (lf 1728691) (lf 1728691))) (node (node (lf 6509830169) (lf 1035923580733145134) (lf 6509830169) (lf 6509830169)) (node (lf 4094124077) (lf 7896125292435443646508) (lf 4094124077) (lf 4094124077)) (node (lf 53332287348821) (lf 1153011673955860492) (lf 53332287348821) (lf 53332287348821)) (lf 9445881521099734106302)))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 1204357) (lf 1204357)) (node (lf 10773132748219717271556) (lf 138547391594550) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1564735) (lf 7822230230848925761582) (lf 1564735) (lf 1564735)) (node (lf 8265118743802991411352) (lf 5682272792713718054926) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 9597722763) (lf 3522871) (lf 9597722763) (lf 9597722763)) (node (lf 12550758539) (lf 102266124582956) (lf 12550758539) (lf 12550758539)) (node (lf 7822338331541218279556) (lf 102262634922038) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 134155989450916) (lf 1153006177068728342) (lf 134155989450916) (lf 134155989450916))) (node (node (lf 10134659219) (lf 3424615) (lf 10134659219) (lf 10134659219)) (node (lf 62125695688749) (lf 117661435084876) (lf 62125695688749) (lf 62125695688749)) (node (lf 1062963875027697860) (lf 9298167931624653324364) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15906480301) (lf 7305739403486046912544) (lf 15906480301) (lf 15906480301))) (node (node (lf 10404368998033136959498) (lf 12483338298) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 93696104730989123407855654) (lf 927828389891850270) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 46734814781461) (lf 140754333990944) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523800679) (lf 8560145035292481929272) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 303109) (lf 3293461) (lf 303109) (lf 303109)) (node (lf 88858040197222780681601030) (lf 113258624057422) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823216705567) (lf 9371783754641110941742) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389402701) (lf 7674566188674247294990) (lf 8389402701) (lf 8389402701))) (node (node (lf 112711552835723) (lf 3522881) (lf 112711552835723) (lf 112711552835723)) (node (lf 95119232770189) (lf 113261375242286) (lf 95119232770189) (lf 95119232770189)) (node (lf 8486466157489772093574) (lf 117655261069366) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1071984270166769830) (lf 7010591492808599076886) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 117110136283283) (lf 3408241) (lf 117110136283283) (lf 117110136283283)) (node (lf 97318323159184) (lf 139651802185806) (lf 97318323159184) (lf 97318323159184)) (node (lf 131405666967751) (lf 8486466160781729382484) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114718383) (lf 1153040262600785952) (lf 17114718383) (lf 17114718383))) (node (node (lf 17044242358287) (lf 15033491552) (lf 17044242358287) (lf 17044242358287)) (node (lf 8120639513) (lf 9298086841542593069086) (lf 8120639513) (lf 8120639513)) (node (lf 1098995421161226388) (lf 140749837393976) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1007707) (lf 1153030369009254462) (lf 1007707) (lf 1007707)))) (node (node (node (lf 598023) (lf 3277089) (lf 598023) (lf 598023)) (node (lf 3288670245) (lf 117656670568534) (lf 3288670245) (lf 3288670245)) (node (lf 4228325409) (lf 1135002771931463726) (lf 4228325409) (lf 4228325409)) (node (lf 139653010800798) (lf 1153035863346249742) (lf 139653010800798) (lf 139653010800798))) (node (node (lf 6420178585566483398790) (lf 3408207) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8707709974640019669132) (lf 12080332852) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15638012103) (lf 918836586081779770) (lf 15638012103) (lf 15638012103)) (node (lf 1007725) (lf 7674566195271317061658) (lf 1007725) (lf 1007725))) (node (node (lf 118207768879251) (lf 3473785) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339638464533) (lf 15033172058) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750412361) (lf 1135024762163773526) (lf 53331750412361) (lf 53331750412361)) (node (lf 811091) (lf 8560136018197622521894) (lf 811091) (lf 811091))) (node (node (lf 105014032031887) (lf 783720902088310828) (lf 105014032031887) (lf 105014032031887)) (node (lf 105016045559963) (lf 783720899202629676) (lf 105016045559963) (lf 105016045559963)) (node (lf 135804250415303) (lf 5903597691702104670220) (lf 135804250415303) (lf 135804250415303)) (lf 14093884496544902529086))) (node (node (node (lf 1187973) (lf 3457325) (lf 1187973) (lf 1187973)) (node (lf 1400875) (lf 10603642910) (lf 1400875) (lf 1400875)) (node (lf 13624729795) (lf 954862084565925940) (lf 13624729795) (lf 13624729795)) (node (lf 141302345441441) (lf 7969786154746709934100) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 9731956877) (lf 3277145) (lf 9731956877) (lf 9731956877)) (node (lf 131403519221927) (lf 983094) (lf 131403519221927) (lf 131403519221927)) (node (lf 927853687049044106) (lf 102262098313274) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1958059) (lf 1153040262198132762) (lf 1958059) (lf 1958059))) (node (node (lf 5972959257) (lf 3506559) (lf 5972959257) (lf 5972959257)) (node (lf 134702591025317) (lf 16912449648) (lf 134702591025317) (lf 134702591025317)) (node (lf 1008921229322158224) (lf 1144052852273938544) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121131093) (lf 1153025970023153712) (lf 8121131093) (lf 8121131093))) (node (node (lf 1008894837821472912) (lf 1144009971790233646) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 68723570860077) (lf 7896161321232462676012) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332287332425) (lf 7969786150348663422988) (lf 53332287332425) (lf 53332287332425)) (lf 141304291885280))))) (node (node (node (node (node (lf 286725) (lf 3260675) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 98964972961844) (lf 1335331) (lf 1335331)) (node (lf 11658900734477227950124) (lf 8486466138791496826924) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 66526963769417) (lf 1153024868095590412) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 1384593) (lf 3260721) (lf 1384593) (lf 1384593)) (node (lf 3959808043) (lf 117658348077086) (lf 3959808043) (lf 3959808043)) (node (lf 97926090784102505085681668) (lf 1035926877187555380) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 811043) (lf 1153024868632461332) (lf 811043) (lf 811043))) (node (node (lf 11879456909) (lf 3440987) (lf 11879456909) (lf 11879456909)) (node (lf 105015105872015) (lf 116560715481146) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436448781) (lf 1135009369001164858) (lf 5436448781) (lf 5436448781)) (node (lf 8389533805) (lf 6789149504627947126816) (lf 8389533805) (lf 8389533805))) (node (node (lf 14563877015) (lf 10603446279) (lf 14563877015) (lf 14563877015)) (node (lf 9002857885867424759956) (lf 6420241643651337650206) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6107619411) (lf 140747018625038) (lf 6107619411) (lf 6107619411)) (node (lf 2072821) (lf 7969930285327948841008) (lf 2072821) (lf 2072821)))) (node (node (node (lf 1335431) (lf 3326221) (lf 1335431) (lf 1335431)) (node (lf 11611185315) (lf 1144016568860000314) (lf 11611185315) (lf 11611185315)) (node (lf 4228309039) (lf 963865983540707374) (lf 4228309039) (lf 4228309039)) (node (lf 6107586587) (lf 7674521152677973508110) (lf 6107586587) (lf 6107586587))) (node (node (lf 11476787339) (lf 3391803) (lf 11476787339) (lf 11476787339)) (node (lf 33538393350157) (lf 11543461932) (lf 33538393350157) (lf 33538393350157)) (node (lf 98531217785703672605851654) (lf 113255738097718) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563847118798918) (lf 7674566193072293806102) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 12013723795) (lf 3228009) (lf 12013723795) (lf 12013723795)) (node (lf 3288702993) (lf 13691191372) (lf 3288702993) (lf 3288702993)) (node (lf 1062963875027648652) (lf 9298113889528636407886) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7584210991) (lf 7674692299359418548256) (lf 7584210991) (lf 7584210991))) (node (node (lf 102265185853586) (lf 13825064967) (lf 102265185853586) (lf 102265185853586)) (node (lf 3825655861) (lf 1144001175226859550) (lf 3825655861) (lf 3825655861)) (node (lf 119311307530437) (lf 936839988602601510) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986667575) (lf 7969930289725995352120) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1613957) (lf 3277079) (lf 1613957) (lf 1613957)) (node (lf 127005338427555) (lf 1008922873689800788) (lf 127005338427555) (lf 127005338427555)) (node (lf 140200551866543) (lf 927837188803641390) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101255839) (lf 1153012773601722382) (lf 15101255839) (lf 15101255839))) (node (node (lf 918828891447050372) (lf 3260741) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915728511117) (lf 126455514972206) (lf 103915728511117) (lf 103915728511117)) (node (lf 5973286983) (lf 7516930102) (lf 5973286983) (lf 5973286983)) (node (lf 62129454243913) (lf 7674701301061115166742) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 954862087049461892) (lf 3539313) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3691405347) (lf 14227996756) (lf 3691405347) (lf 3691405347)) (node (lf 13893198023) (lf 1035944469373599828) (lf 13893198023) (lf 13893198023)) (node (lf 13577312605488510992432) (lf 7010591500505180471332) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 88521357615255) (lf 983045) (lf 88521357615255) (lf 88521357615255)) (node (lf 101716906541208) (lf 963857187716382750) (lf 101716906541208) (lf 101716906541208)) (node (lf 47834326425623) (lf 936852083230507068) (lf 47834326425623) (lf 47834326425623)) (node (lf 2072701) (lf 7674737355146901635140) (lf 2072701) (lf 2072701)))) (node (node (node (lf 204817) (lf 3260709) (lf 204817) (lf 204817)) (node (lf 7046897705) (lf 139646903238746) (lf 7046897705) (lf 7046897705)) (node (lf 3825606689) (lf 98962086740020) (lf 3825606689) (lf 3825606689)) (node (lf 6510223393) (lf 7969669061156398088212) (lf 6510223393) (lf 6510223393))) (node (node (lf 1187857) (lf 3211601) (lf 1187857) (lf 1187857)) (node (lf 34637904994343) (lf 138550545711156) (lf 34637904994343) (lf 34637904994343)) (node (lf 15638077641) (lf 927843785336537146) (lf 15638077641) (lf 15638077641)) (node (lf 909355) (lf 7969786158045244817434) (lf 909355) (lf 909355))) (node (node (lf 963857191877664902) (lf 3375485) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 93091568025196665124454420) (lf 17046683738) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 62128917192721) (lf 1135024762163953750) (lf 62128917192721) (lf 62128917192721)) (node (lf 2056437) (lf 7010591507102250238000) (lf 2056437) (lf 2056437))) (node (node (lf 12819095703) (lf 94566926385196) (lf 12819095703) (lf 12819095703)) (node (lf 9224227824150620029098) (lf 954857684640120876) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 118211661586583) (lf 1153003977374351372) (lf 118211661586583) (lf 118211661586583)) (lf 141304358953151)))) (node (node (node (node (lf 155659) (lf 3547567) (lf 155659) (lf 155659)) (node (lf 12013838499) (lf 102263507337270) (lf 12013838499) (lf 12013838499)) (node (lf 139100905971885) (lf 1035922479141044268) (lf 139100905971885) (lf 139100905971885)) (node (lf 103972048137830297449857048) (lf 7969930265536739541004) (lf 103972048137830297449857048) (lf 103972048137830297449857048))) (node (node (lf 1646761) (lf 3424565) (lf 1646761) (lf 1646761)) (node (lf 11611234467) (lf 10604118046) (lf 11611234467) (lf 11611234467)) (node (lf 117111747289283) (lf 9298167918430513791028) (lf 117111747289283) (lf 117111747289283)) (node (lf 16443580581) (lf 5903651740395191353366) (lf 16443580581) (lf 16443580581))) (node (node (lf 14027202705) (lf 3244381) (lf 14027202705) (lf 14027202705)) (node (lf 8781505959783715651750) (lf 126456320278586) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724082885) (lf 9371873843126332932172) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389500973) (lf 7010555469509138186272) (lf 8389500973) (lf 8389500973))) (node (node (lf 12416458905) (lf 11678031918) (lf 12416458905) (lf 12416458905)) (node (lf 31339772796951) (lf 9297933719155262193694) (lf 31339772796951) (lf 31339772796951)) (node (lf 14430134467) (lf 140754333892628) (lf 14430134467) (lf 14430134467)) (node (lf 2007221) (lf 7010609525898806263864) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1335443) (lf 3260687) (lf 1335443) (lf 1335443)) (node (lf 12148088997) (lf 1008918475643289676) (lf 12148088997) (lf 12148088997)) (node (lf 8523341871) (lf 95665565122606) (lf 8523341871) (lf 8523341871)) (node (lf 6510305357) (lf 6789095451536813932558) (lf 6510305357) (lf 6510305357))) (node (node (lf 7453250302387237781643) (lf 3522875) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90673421184014633310388236) (lf 11543707692) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 127008023060679) (lf 1035944469373550646) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407277777063) (lf 6494001593950499291158) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7748434236364146507923) (lf 3359083) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 91882494582086001678942224) (lf 117661569302606) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 100949364581849158054887438) (lf 113257751461966) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8523735119) (lf 1153025968949411872) (lf 8523735119) (lf 8523735119))) (node (node (lf 1302559) (lf 14362001413) (lf 1302559) (lf 1302559)) (node (lf 3825655833) (lf 837756399626174494) (lf 3825655833) (lf 3825655833)) (node (lf 119311307415701) (lf 140749300326448) (lf 119311307415701) (lf 119311307415701)) (node (lf 66527500640313) (lf 7969849227131725791292) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 581639) (lf 3195163) (lf 581639) (lf 581639)) (node (lf 1035923583082487942) (lf 116555749425159) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 139650796044462) (lf 8265105211006091182126) (lf 139650796044462) (lf 139650796044462)) (node (lf 17114521807) (lf 7010591488410552565774) (lf 17114521807) (lf 17114521807))) (node (node (lf 81604190059559036492267526) (lf 3211591) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 130304812884133) (lf 139649654702126) (lf 130304812884133) (lf 130304812884133)) (node (lf 7047028805) (lf 138546787516470) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642281) (lf 1153030366324899862) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 47830836371475) (lf 3506547) (lf 47830836371475) (lf 47830836371475)) (node (lf 12550824099) (lf 14362034262) (lf 12550824099) (lf 12550824099)) (node (lf 13893165199) (lf 9298167936022699835476) (lf 13893165199) (lf 13893165199)) (node (lf 974965) (lf 7674728330355460833316) (lf 974965) (lf 974965))) (node (node (lf 105014166282391) (lf 16912449541) (lf 105014166282391) (lf 105014166282391)) (node (lf 33539064422427) (lf 1134993975838195742) (lf 33539064422427) (lf 33539064422427)) (node (lf 12618104419557713690646) (lf 140750105829436) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1153060609606975724) (lf 1153035866970128452) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 598041) (lf 3211559) (lf 598041) (lf 598041)) (node (lf 15637749927) (lf 139646903238768) (lf 15637749927) (lf 15637749927)) (node (lf 1441185969377509408) (lf 7822257255745224917044) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 17248821465) (lf 6493974571253223391252) (lf 17248821465) (lf 17248821465))) (node (node (lf 5435957263) (lf 3359063) (lf 5435957263) (lf 5435957263)) (node (lf 34637770711055) (lf 13825065014) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107537483) (lf 954865383100809274) (lf 6107537483) (lf 6107537483)) (node (lf 614443) (lf 1153024869035114522) (lf 614443) (lf 614443))) (node (node (lf 2214797335) (lf 3473789) (lf 2214797335) (lf 2214797335)) (node (lf 103915996995749) (lf 138553498501216) (lf 103915996995749) (lf 103915996995749)) (node (lf 114912858316945) (lf 126451891093594) (lf 114912858316945) (lf 114912858316945)) (node (lf 2023603) (lf 8560118009296671146032) (lf 2023603) (lf 2023603))) (node (node (lf 2214846489) (lf 95666571755566) (lf 2214846489) (lf 2214846489)) (node (lf 9224227823600260169882) (lf 8264979109117012951084) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 135804116066455) (lf 7969714092754625363980) (lf 135804116066455) (lf 135804116066455)) (lf 17114783983)))) (node (node (node (node (lf 548883) (lf 3227913) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 8926396470) (lf 1351717) (lf 1351717)) (node (lf 138551150198956) (lf 1135001672419770412) (lf 138551150198956) (lf 138551150198956)) (node (lf 123709622493385) (lf 5682263785514463297550) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 1812045835) (lf 3408183) (lf 1812045835) (lf 1812045835)) (node (lf 12550791339) (lf 95669054717996) (lf 12550791339) (lf 12550791339)) (node (lf 13758963909) (lf 9372080995515052818484) (lf 13758963909) (lf 13758963909)) (node (lf 134156258181316) (lf 7674539171474529533974) (lf 134156258181316) (lf 134156258181316))) (node (node (lf 1812127763) (lf 3514795) (lf 1812127763) (lf 1812127763)) (node (lf 8781505959233624260750) (lf 139650460008506) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724033677) (lf 1008918473160212556) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941677) (lf 1153018272367902752) (lf 1941677) (lf 1941677))) (node (node (lf 1269787) (lf 1089590) (lf 1269787) (lf 1269787)) (node (lf 34638307680295) (lf 810734800385507358) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973385299) (lf 846761398985261082) (lf 5973385299) (lf 5973385299)) (node (lf 8121147495) (lf 7305766438277950718008) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1089541) (lf 3195157) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 1144026464464650316) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823216705591) (lf 837765195719196718) (lf 69823216705591) (lf 69823216705591)) (node (lf 8389353549) (lf 6493974567954688507918) (lf 8389353549) (lf 8389353549))) (node (node (lf 81000834017446539126980612) (lf 3408193) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915728511147) (lf 11677384750) (lf 103915728511147) (lf 103915728511147)) (node (lf 7896134315035445444742) (lf 117653784674358) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135805189808295) (lf 7010555464011580047382) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10182981044251920580612) (lf 3539307) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 97318457409704) (lf 13825343566) (lf 97318457409704) (lf 97318457409704)) (node (lf 14027448523) (lf 9371981930616901648462) (lf 14027448523) (lf 14027448523)) (node (lf 16040911055) (lf 7969930276531855818784) (lf 16040911055) (lf 16040911055))) (node (node (lf 18144022421519) (lf 1106010) (lf 18144022421519) (lf 18144022421519)) (node (lf 3825639465) (lf 9298077834343338311710) (lf 3825639465) (lf 3825639465)) (node (lf 972894631594852500) (lf 855785090914435128) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 13872496543862660726840) (lf 1153035866433257532) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1630343) (lf 3178785) (lf 1630343) (lf 1630343)) (node (lf 3288670247) (lf 1135023663390621780) (lf 3288670247) (lf 3288670247)) (node (lf 4228358193) (lf 1135002771931217966) (lf 4228358193) (lf 4228358193)) (node (lf 139653010866382) (lf 1153025967741452302) (lf 139653010866382) (lf 139653010866382))) (node (node (lf 96217938911371) (lf 3342663) (lf 96217938911371) (lf 96217938911371)) (node (lf 8707709976289488486564) (lf 113261777895476) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13490512069) (lf 1144052852273938486) (lf 13490512069) (lf 13490512069)) (node (lf 128108541313192) (lf 6493974574551758274586) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 84023517546404981246148614) (lf 3408249) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339638579221) (lf 14362280022) (lf 31339638579221) (lf 31339638579221)) (node (lf 1712209) (lf 1135023662652391508) (lf 1712209) (lf 1712209)) (node (lf 974947) (lf 7674674288259443916838) (lf 974947) (lf 974947))) (node (node (lf 12819112095) (lf 17046757502) (lf 12819112095) (lf 12819112095)) (node (lf 94905178124558541550600218) (lf 9372080983420424912926) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564384967) (lf 972891875365814352) (lf 14564384967) (lf 14564384967)) (node (lf 1139548161054703804) (lf 1153040265150922822) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1253511) (lf 3326247) (lf 1253511) (lf 1253511)) (node (lf 12416589993) (lf 94568603549726) (lf 12416589993) (lf 12416589993)) (node (lf 13356277955) (lf 927840487338524724) (lf 13356277955) (lf 13356277955)) (node (lf 17248821409) (lf 1153009475469443092) (lf 17248821409) (lf 17248821409))) (node (node (lf 3288604689) (lf 3178841) (lf 3288604689) (lf 3288604689)) (node (lf 97318524510351) (lf 15033172022) (lf 97318524510351) (lf 97318524510351)) (node (lf 13758980235) (lf 963872582355566650) (lf 13758980235) (lf 13758980235)) (node (lf 1941707) (lf 1153025968546758682) (lf 1941707) (lf 1941707))) (node (node (lf 3825410069) (lf 3408255) (lf 3825410069) (lf 3825410069)) (node (lf 103916265447573) (lf 138553901154406) (lf 103916265447573) (lf 103916265447573)) (node (lf 8265082710607389065360) (lf 9372081019704308629600) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1126035163149123762) (lf 1153024870511509552) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 6509830161) (lf 95666438012974) (lf 6509830161) (lf 6509830161)) (node (lf 8389107771) (lf 918828888023990316) (lf 8389107771) (lf 8389107771)) (node (lf 66526426882133) (lf 1153012773467504652) (lf 66526426882133) (lf 66526426882133)) (lf 141304359002337)))) (node (node (node (node (lf 1335429) (lf 3178765) (lf 1335429) (lf 1335429)) (node (lf 10773132750418740527108) (lf 139646903238710) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4228341815) (lf 810743596478529582) (lf 4228341815) (lf 4228341815)) (node (lf 1008925627905638552) (lf 5903633721598635327502) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 10403029131) (lf 3211577) (lf 10403029131) (lf 10403029131)) (node (lf 1417261) (lf 112161729380396) (lf 1417261) (lf 1417261)) (node (lf 1630279) (lf 1135009369000722486) (lf 1630279) (lf 1630279)) (node (lf 134156257886372) (lf 6125039690877872898070) (lf 134156257886372) (lf 134156257886372))) (node (node (lf 10403094675) (lf 3457383) (lf 10403094675) (lf 10403094675)) (node (lf 3288719401) (lf 13690945612) (lf 3288719401) (lf 3288719401)) (node (lf 936861435992506508) (lf 9371954907919625748556) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1957999) (lf 7674674284960909033504) (lf 1957999) (lf 1957999))) (node (node (lf 102815008776339) (lf 12483354682) (lf 102815008776339) (lf 102815008776339)) (node (lf 93696104730989123407855638) (lf 954849988058726430) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385285) (lf 846766896543399972) (lf 5973385285) (lf 5973385285)) (node (lf 8523800663) (lf 1153025970560024632) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 565253) (lf 3326229) (lf 565253) (lf 565253)) (node (lf 88859811084653856798556166) (lf 1135020364721520718) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 34638307647519) (lf 918829989012013102) (lf 34638307647519) (lf 34638307647519)) (node (lf 8389304397) (lf 1153009475066789902) (lf 8389304397) (lf 8389304397))) (node (node (lf 112711552868493) (lf 3547567) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915460059277) (lf 116559910174766) (lf 103915460059277) (lf 103915460059277)) (node (lf 8486466157489704943750) (lf 117655797940278) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1108013067185733798) (lf 7674674279463350894614) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 117110136316053) (lf 3441009) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466419) (lf 117661971955796) (lf 1466419) (lf 1466419)) (node (lf 114912858267791) (lf 963886876006727764) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040714415) (lf 1153049058693939232) (lf 16040714415) (lf 16040714415))) (node (node (lf 34636696870935) (lf 15435874309) (lf 34636696870935) (lf 34636696870935)) (node (lf 94300641405253634983526424) (lf 7896161313535881281566) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1098997070629994644) (lf 140754334187576) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1007675) (lf 7969930293024530235454) (lf 1007675) (lf 1007675)))) (node (node (node (lf 139269) (lf 3326241) (lf 139269) (lf 139269)) (node (lf 3825541157) (lf 117655797940229) (lf 3825541157) (lf 3825541157)) (node (lf 4228259873) (lf 1144009971320422446) (lf 4228259873) (lf 4228259873)) (node (lf 139652339712158) (lf 1153040261392826382) (lf 139652339712158) (lf 139652339712158))) (node (node (lf 7600770206283894702214) (lf 3440975) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8707709976289488437388) (lf 123157382692916) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027399365) (lf 9298077849736501100602) (lf 14027399365) (lf 14027399365)) (node (lf 893003) (lf 7969714100451206758426) (lf 893003) (lf 893003))) (node (node (lf 118208171548823) (lf 3506553) (lf 118208171548823) (lf 118208171548823)) (node (lf 64325255864341) (lf 15435874394) (lf 64325255864341) (lf 64325255864341)) (node (lf 62127843434569) (lf 1008923971792142422) (lf 62127843434569) (lf 62127843434569)) (node (lf 811059) (lf 1153024869840420902) (lf 811059) (lf 811059))) (node (node (lf 10671579279) (lf 810742499852582956) (lf 10671579279) (lf 10671579279)) (node (lf 103916399648939) (lf 8264925065921484406828) (lf 103916399648939) (lf 103916399648939)) (node (lf 119311441649815) (lf 7674485122781442850828) (lf 119311441649815) (lf 119311441649815)) (lf 1720444884832141374))) (node (node (node (lf 1253509) (lf 3408175) (lf 1253509) (lf 1253509)) (node (lf 3154485291) (lf 102265185058846) (lf 3154485291) (lf 3154485291)) (node (lf 14161600707) (lf 9371900851529957670964) (lf 14161600707) (lf 14161600707)) (node (lf 141302345375905) (lf 1153018271562596372) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 10805715087) (lf 3293529) (lf 10805715087) (lf 10805715087)) (node (lf 105015240155279) (lf 16912449590) (lf 105015240155279) (lf 105015240155279)) (node (lf 1679437) (lf 102262635184186) (lf 1679437) (lf 1679437)) (node (lf 2056395) (lf 1153049058291286042) (lf 2056395) (lf 2056395))) (node (node (lf 5973155865) (lf 3539327) (lf 5973155865) (lf 5973155865)) (node (lf 134702591025301) (lf 17046683760) (lf 134702591025301) (lf 134702591025301)) (node (lf 1008921229187940496) (lf 138001326563388) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8121131061) (lf 1153029268558086192) (lf 8121131061) (lf 8121131061))) (node (node (lf 123156108132504) (lf 98964972421172) (lf 123156108132504) (lf 123156108132504)) (node (lf 4094074925) (lf 8486457131592242069548) (lf 4094074925) (lf 4094074925)) (node (lf 66526963769429) (lf 1153018271025725452) (lf 66526963769429) (lf 66526963769429)) (lf 17249059040))))) (node (node (node (node (node (lf 90119) (lf 3293443) (lf 90119) (lf 90119)) (node (lf 2617548835) (lf 98964099989511) (lf 2617548835) (lf 2617548835)) (node (lf 103916399665325) (lf 963864885774172204) (lf 103916399665325) (lf 103916399665325)) (node (lf 103971162662587912732344344) (lf 1153025967607234572) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 1646737) (lf 3309873) (lf 1646737) (lf 1646737)) (node (lf 3959775267) (lf 10603937822) (lf 3959775267) (lf 3959775267)) (node (lf 11953832472922519257092) (lf 98963563429940) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15906709701) (lf 7674728321559367811092) (lf 15906709701) (lf 15906709701))) (node (node (lf 14026940557) (lf 3473755) (lf 14026940557) (lf 14026940557)) (node (lf 131403384938639) (lf 117660227125306) (lf 131403384938639) (lf 131403384938639)) (node (lf 5167947789) (lf 1135009369001230394) (lf 5167947789) (lf 5167947789)) (node (lf 7584194637) (lf 7010510433512864399392) (lf 7584194637) (lf 7584194637))) (node (node (lf 10805780629) (lf 10604306462) (lf 10805780629) (lf 10805780629)) (node (lf 9002839869819446395028) (lf 7527046288075924013086) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430150867) (lf 140747018821646) (lf 14430150867) (lf 14430150867)) (node (lf 16980549845) (lf 1153035865627951152) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1204363) (lf 3162383) (lf 1204363) (lf 1204363)) (node (lf 12148056227) (lf 927853682350473292) (lf 12148056227) (lf 12148056227)) (node (lf 4228309023) (lf 1008901980485500974) (lf 4228309023) (lf 4228309023)) (node (lf 6107521051) (lf 1153003977508569102) (lf 6107521051) (lf 6107521051))) (node (node (lf 13624270987) (lf 3440955) (lf 13624270987) (lf 13624270987)) (node (lf 33538124849165) (lf 123156845821996) (lf 33538124849165) (lf 33538124849165)) (node (lf 98531217821732469624815622) (lf 113257751363638) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798886) (lf 7969714098252183502870) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14161207443) (lf 3260777) (lf 14161207443) (lf 14161207443)) (node (lf 7583703085) (lf 138552156323916) (lf 7583703085) (lf 7583703085)) (node (lf 1695823) (lf 963883577471844430) (lf 1695823) (lf 1695823)) (node (lf 8523735143) (lf 1153024869437767712) (lf 8523735143) (lf 8523735143))) (node (node (lf 102265185853578) (lf 13825531982) (lf 102265185853578) (lf 102265185853578)) (node (lf 31339772813353) (lf 7527109338470707314718) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311307530389) (lf 828759095103651888) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114783975) (lf 1153035866164822072) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 122887) (lf 3293463) (lf 122887) (lf 122887)) (node (lf 783718705347707014) (lf 1035944471454072916) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 140200551866527) (lf 9298086850338686091310) (lf 140200551866527) (lf 140200551866527)) (node (lf 17114603727) (lf 7010555459613533536270) (lf 17114603727) (lf 17114603727))) (node (node (lf 918828891648401540) (lf 3293509) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130304812916909) (lf 11677859886) (lf 130304812916909) (lf 130304812916909)) (node (lf 7047028807) (lf 8053801014) (lf 7047028807) (lf 7047028807)) (node (lf 62129454243881) (lf 7969849206241004863510) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 954862087250813060) (lf 3359091) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12550840499) (lf 14228062292) (lf 12550840499) (lf 12550840499)) (node (lf 113813078204559) (lf 116555749474388) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577312605488510795824) (lf 1153022670682914852) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 88521357615247) (lf 1089656) (lf 88521357615247) (lf 88521357615247)) (node (lf 12416516248) (lf 963857189729648670) (lf 12416516248) (lf 12416516248)) (node (lf 65426780905495) (lf 972880880249536572) (lf 65426780905495) (lf 65426780905495)) (node (lf 14020088513050675347516) (lf 8560181070686570725444) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 335889) (lf 3309861) (lf 335889) (lf 335889)) (node (lf 11342766245) (lf 1135030260326170720) (lf 11342766245) (lf 11342766245)) (node (lf 1441185969646010416) (lf 1135006070465806388) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 53332287299617) (lf 1153003977911222292) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1140973581) (lf 3244369) (lf 1140973581) (lf 1140973581)) (node (lf 26941189316623) (lf 139650057355316) (lf 26941189316623) (lf 26941189316623)) (node (lf 15638143177) (lf 9298086856935755857978) (lf 15638143177) (lf 15638143177)) (node (lf 811083) (lf 1153018271965249562) (lf 811083) (lf 811083))) (node (node (lf 963857191810515078) (lf 3391869) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 103916265447603) (lf 126458870415456) (lf 103916265447603) (lf 103916265447603)) (node (lf 101553310987325458780586000) (lf 1135024762164019286) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007251) (lf 7231952435987167510576) (lf 2007251) (lf 2007251))) (node (node (lf 12819095695) (lf 1135001673023848492) (lf 12819095695) (lf 12819095695)) (node (lf 9224227824150620029082) (lf 963864884029079596) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16577650887) (lf 6493974566855176880140) (lf 16577650887) (lf 16577650887)) (lf 17249067247)))) (node (node (node (node (lf 286731) (lf 3383707) (lf 286731) (lf 286731)) (node (lf 11476983971) (lf 116557158711350) (lf 11476983971) (lf 11476983971)) (node (lf 103916332548268) (lf 94565516918828) (lf 103916332548268) (lf 103916332548268)) (node (lf 123709622509781) (lf 1153035863212032012) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 7379454317793767374980) (lf 3473717) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550774955) (lf 10604183582) (lf 12550774955) (lf 12550774955)) (node (lf 13758931139) (lf 1144013269855240244) (lf 13758931139) (lf 13758931139)) (node (lf 15637979301) (lf 6493947550754970746902) (lf 15637979301) (lf 15637979301))) (node (node (lf 1204243) (lf 3318163) (lf 1204243) (lf 1204243)) (node (lf 8781442908838841073806) (lf 12483166266) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912724082829) (lf 954875277229064268) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315497005) (lf 7674638256163890004000) (lf 7315497005) (lf 7315497005))) (node (node (lf 14563942553) (lf 11678048302) (lf 14563942553) (lf 14563942553)) (node (lf 34638441930791) (lf 9297942726354516951070) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430134419) (lf 828744801452490774) (lf 14430134419) (lf 14430134419)) (node (lf 16443416757) (lf 7674692312553558081592) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1597587) (lf 3293455) (lf 1597587) (lf 1597587)) (node (lf 12148121765) (lf 112159112429644) (lf 12148121765) (lf 12148121765)) (node (lf 8523341855) (lf 1135002771930923054) (lf 8523341855) (lf 8523341855)) (node (lf 8389402715) (lf 7010456380421731205134) (lf 8389402715) (lf 8389402715))) (node (node (lf 1155085) (lf 3277117) (lf 1155085) (lf 1155085)) (node (lf 90673421238059478307651596) (lf 138550008840236) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 127007486173379) (lf 116555749425206) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805324288167) (lf 7674593214670058078230) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1220629) (lf 3391851) (lf 1220629) (lf 1220629)) (node (lf 97318524526761) (lf 13825163342) (lf 97318524526761) (lf 97318524526761)) (node (lf 12322920481182758551566) (lf 1008919573745631310) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8523735087) (lf 7674737335355692335136) (lf 8523735087) (lf 8523735087))) (node (node (lf 18144022454295) (lf 14362001415) (lf 18144022454295) (lf 18144022454295)) (node (lf 8120639543) (lf 9297996769550045495326) (lf 8120639543) (lf 8120639543)) (node (lf 134704738771093) (lf 140749300523056) (lf 134704738771093) (lf 134704738771093)) (node (lf 13872496543863466164312) (lf 1153025970828460092) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1171591) (lf 3244315) (lf 1171591) (lf 1171591)) (node (lf 1035923583015338118) (lf 116557159006292) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 139650796044446) (lf 963865985285799982) (lf 139650796044446) (lf 139650796044446)) (node (lf 14430101663) (lf 7674674275065304383502) (lf 14430101663) (lf 14430101663))) (node (node (lf 81605370651179753903570950) (lf 3227975) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 130303739076749) (lf 12080037940) (lf 130303739076749) (lf 130303739076749)) (node (lf 5973352521) (lf 139646433361974) (lf 5973352521) (lf 5973352521)) (node (lf 13282160193960348811304) (lf 1153035863883120662) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 47832447049751) (lf 3539315) (lf 47832447049751) (lf 47832447049751)) (node (lf 12550824083) (lf 123159664394326) (lf 12550824083) (lf 12550824083)) (node (lf 131405532684431) (lf 9298194957620464107604) (lf 131405532684431) (lf 131405532684431)) (node (lf 958563) (lf 6789194543922755797030) (lf 958563) (lf 958563))) (node (node (lf 10805829783) (lf 16912523388) (lf 10805829783) (lf 10805829783)) (node (lf 32439015923739) (lf 1035914783767707678) (lf 32439015923739) (lf 32439015923739)) (node (lf 12618104419007622332438) (lf 140754334220348) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 9445872513900345131196) (lf 1153049061109858372) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 598057) (lf 3227943) (lf 598057) (lf 598057)) (node (lf 11879653541) (lf 138547391594616) (lf 11879653541) (lf 11879653541)) (node (lf 1441184869865881632) (lf 8264979113515059462196) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 15101272225) (lf 7674566191972782178324) (lf 15101272225) (lf 15101272225))) (node (node (lf 2214731789) (lf 3424599) (lf 2214731789) (lf 2214731789)) (node (lf 91277957943850287122169894) (lf 14227767350) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107553867) (lf 954865383637680186) (lf 6107553867) (lf 6107553867)) (node (lf 109412288176133264657432618) (lf 7674701303260138422298) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 3825410071) (lf 3539325) (lf 3825410071) (lf 3825410071)) (node (lf 103915996995733) (lf 139653010145376) (lf 103915996995733) (lf 103915996995733)) (node (lf 123709085556937) (lf 138546787582042) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056403) (lf 1153022671488221232) (lf 2056403) (lf 2056403))) (node (node (lf 2214846481) (lf 918829990421299246) (lf 2214846481) (lf 2214846481)) (node (lf 1548349) (lf 837764096207568940) (lf 1548349) (lf 1548349)) (node (lf 9076770979996205891734) (lf 1153009474932572172) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17114783935)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260681) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 9060614198) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1135011022429913260) (lf 1135001672419835948) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 123709622493337) (lf 5903624714399380570126) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 5033271307) (lf 3424567) (lf 5033271307) (lf 5033271307)) (node (lf 11745452171) (lf 98967589650476) (lf 11745452171) (lf 11745452171)) (node (lf 14295834821) (lf 954865381221548086) (lf 14295834821) (lf 14295834821)) (node (lf 134156258181284) (lf 7969687076654419230742) (lf 134156258181284) (lf 134156258181284))) (node (node (lf 3422740499) (lf 3359079) (lf 3422740499) (lf 3422740499)) (node (lf 1450033) (lf 113263388508236) (lf 1450033) (lf 1450033)) (node (lf 130306155323533) (lf 112158239834188) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484301) (lf 6936804522011184791584) (lf 16980484301) (lf 16980484301))) (node (node (lf 50031738740763) (lf 442375) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638307581975) (lf 810734802398773278) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972369429) (lf 846764697520144416) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147479) (lf 7674701319752812838968) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 106501) (lf 3227925) (lf 106501) (lf 106501)) (node (lf 30239724199971) (lf 954876379626373198) (lf 30239724199971) (lf 30239724199971)) (node (lf 34638576082975) (lf 837765196256067630) (lf 34638576082975) (lf 34638576082975)) (node (lf 6510256205) (lf 6789122473134578204686) (lf 6510256205) (lf 6510256205))) (node (node (lf 9887797121270128132100) (lf 3440961) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 97318390292621) (lf 102266258800686) (lf 97318390292621) (lf 97318390292621)) (node (lf 8486430125394151096454) (lf 1008923970718318646) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108016365787996358) (lf 7674638250666331865110) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 83418980840614172431630340) (lf 3285391) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 97318457409680) (lf 13825409102) (lf 97318457409680) (lf 97318457409680)) (node (lf 114912858300559) (lf 1144027563506401358) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040911023) (lf 8560226086891635212320) (lf 16040911023) (lf 16040911023))) (node (node (lf 34636831121431) (lf 15033475168) (lf 34636831121431) (lf 34636831121431)) (node (lf 8120639541) (lf 7822347315643144585246) (lf 8120639541) (lf 8120639541)) (node (lf 1098997070630109332) (lf 972878681226281016) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1024123) (lf 1153040264479834172) (lf 1024123) (lf 1024123)))) (node (node (node (lf 204807) (lf 3211553) (lf 204807) (lf 204807)) (node (lf 3825541159) (lf 1144030862511161428) (lf 3825541159) (lf 3825541159)) (node (lf 4228358177) (lf 1008901981559586862) (lf 4228358177) (lf 4228358177)) (node (lf 123159665295518) (lf 1153029266276384782) (lf 123159665295518) (lf 123159665295518))) (node (node (lf 113811198697611) (lf 3457357) (lf 113811198697611) (lf 113811198697611)) (node (lf 8707655931444491223180) (lf 116560312827956) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027399367) (lf 7600977394952135344186) (lf 14027399367) (lf 14027399367)) (node (lf 909421) (lf 6789122479731647971354) (lf 909421) (lf 909421))) (node (node (lf 84023517546408279848181766) (lf 3424633) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 29140480991253) (lf 138552827412566) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750412365) (lf 1144030862041350228) (lf 53331750412365) (lf 53331750412365)) (node (lf 974931) (lf 8560118003799113007142) (lf 974931) (lf 974931))) (node (node (lf 105014032031895) (lf 954849991347306526) (lf 105014032031895) (lf 105014032031895)) (node (lf 94905178124557991190806554) (lf 7822203208151649861676) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16577667287) (lf 972891876976427088) (lf 16577667287) (lf 16577667287)) (node (lf 2089087) (lf 1153040265822011472) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1384583) (lf 3375405) (lf 1384583) (lf 1384583)) (node (lf 15637815465) (lf 95668115193886) (lf 15637815465) (lf 15637815465)) (node (lf 13624713411) (lf 7896161325630509187124) (lf 13624713411) (lf 13624713411)) (node (lf 141302345441489) (lf 6789194534027151147028) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 5436088337) (lf 3211609) (lf 5436088337) (lf 5436088337)) (node (lf 105015240155303) (lf 15435874358) (lf 105015240155303) (lf 105015240155303)) (node (lf 13893198019) (lf 9298122885732774887482) (lf 13893198019) (lf 13893198019)) (node (lf 1941675) (lf 1153030366593335322) (lf 1941675) (lf 1941675))) (node (node (lf 5972893717) (lf 3441023) (lf 5972893717) (lf 5972893717)) (node (lf 134702859493557) (lf 139653412798566) (lf 134702859493557) (lf 134702859493557)) (node (lf 941365585509941392) (lf 1135033558257041510) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007157) (lf 7674701315354766327856) (lf 2007157) (lf 2007157))) (node (node (lf 10625756950164884619280) (lf 95666438078510) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 33539064504365) (lf 8486421102795223040044) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332287348809) (lf 6789194529629104635916) (lf 53332287348809) (lf 53332287348809)) (lf 17249059068)))) (node (node (node (node (lf 1597573) (lf 3195149) (lf 1597573) (lf 1597573)) (node (lf 10773132750418941878276) (lf 954865384510095418) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 4228341807) (lf 837765192095285294) (lf 4228341807) (lf 4228341807)) (node (lf 977398781112287384) (lf 6493929531958414721038) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 11476770955) (lf 3277113) (lf 11476770955) (lf 11476770955)) (node (lf 33538124898317) (lf 113261241024556) (lf 33538124898317) (lf 33538124898317)) (node (lf 47834058006599) (lf 1144016568389681206) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892455) (lf 6493974572352735019030) (lf 1892455) (lf 1892455))) (node (node (lf 12013707411) (lf 3506535) (lf 12013707411) (lf 12013707411)) (node (lf 3288719377) (lf 123158993305676) (lf 3288719377) (lf 3288719377)) (node (lf 8707800064226900869260) (lf 1144026463994773580) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584211047) (lf 7969822190140798730272) (lf 7584211047) (lf 7584211047))) (node (node (lf 102815008776331) (lf 13691297868) (lf 102815008776331) (lf 102815008776331)) (node (lf 93696104730989123407757334) (lf 1035914782559354910) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385237) (lf 936838889090973732) (lf 5973385237) (lf 5973385237)) (node (lf 8523800631) (lf 7674728341350577111096) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1155205) (lf 3162391) (lf 1155205) (lf 1155205)) (node (lf 88859811120682653817520134) (lf 963886877416013908) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823216672815) (lf 9298077843139431333934) (lf 69823216672815) (lf 69823216672815)) (node (lf 1567320846488993868) (lf 7674584203072756809742) (lf 1567320846488993868) (lf 1567320846488993868))) (node (node (lf 774698310208405636) (lf 3178821) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915728511141) (lf 117659421818926) (lf 103915728511141) (lf 103915728511141)) (node (lf 1646665) (lf 1135024762163740726) (lf 1646665) (lf 1646665)) (node (lf 1108016365720617126) (lf 7969822184643240591382) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 810731505810817156) (lf 3457393) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3691421747) (lf 14227816532) (lf 3691421747) (lf 3691421747)) (node (lf 16040730831) (lf 963886876543598676) (lf 16040730831) (lf 16040730831)) (node (lf 1144045712428351662) (lf 7674593222366639472676) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 34636696870927) (lf 15436144742) (lf 34636696870927) (lf 34636696870927)) (node (lf 101716906541208) (lf 8486457123895660675102) (lf 101716906541208) (lf 101716906541208)) (node (lf 1761367) (lf 855787289937690684) (lf 1761367) (lf 1761367)) (node (lf 2072827) (lf 1153035866567475262) (lf 2072827) (lf 2072827)))) (node (node (node (lf 204805) (lf 3178789) (lf 204805) (lf 204805)) (node (lf 7046766629) (lf 8926396506) (lf 7046766629) (lf 7046766629)) (node (lf 4094107697) (lf 927840484519755828) (lf 4094107697) (lf 4094107697)) (node (lf 1843297) (lf 1153049057485979662) (lf 1843297) (lf 1843297))) (node (node (lf 7600842263877932630150) (lf 3457359) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1433647) (lf 126455917625396) (lf 1433647) (lf 1433647)) (node (lf 14564270277) (lf 7822347331036307374138) (lf 14564270277) (lf 14564270277)) (node (lf 892971) (lf 1153009475872096282) (lf 892971) (lf 892971))) (node (node (lf 711652314142883974) (lf 3539321) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 33538661720085) (lf 917594) (lf 33538661720085) (lf 33538661720085)) (node (lf 62128917192783) (lf 9298167937122211463254) (lf 62128917192783) (lf 62128917192783)) (node (lf 679987) (lf 7674701309857208188966) (lf 679987) (lf 679987))) (node (node (lf 12819095707) (lf 918828890909671468) (lf 12819095707) (lf 12819095707)) (node (lf 103916399648923) (lf 9297942734051098345516) (lf 103916399648923) (lf 103916399648923)) (node (lf 135804250415255) (lf 1152999579327774732) (lf 135804250415255) (lf 135804250415255)) (lf 1720444884832075838))) (node (node (node (lf 1384581) (lf 3440943) (lf 1384581) (lf 1384581)) (node (lf 3020251171) (lf 112160789856286) (lf 3020251171) (lf 3020251171)) (node (lf 14161633475) (lf 963869282344288308) (lf 14161633475) (lf 14161633475)) (node (lf 1153045214162190496) (lf 7010591491709087449108) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 11879456911) (lf 3342681) (lf 11879456911) (lf 11879456911)) (node (lf 131403519221903) (lf 17046683702) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535388921869) (lf 1135009369000984634) (lf 44535388921869) (lf 44535388921869)) (node (lf 1663147) (lf 6493992592248802672672) (lf 1663147) (lf 1663147))) (node (node (lf 10268893333) (lf 9060139013) (lf 10268893333) (lf 10268893333)) (node (lf 103915996881045) (lf 16912449656) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728595) (lf 846753702403866636) (lf 1728595) (lf 1728595)) (node (lf 8389566549) (lf 7674737344151785357360) (lf 8389566549) (lf 8389566549))) (node (node (lf 123156108132496) (lf 98964972716084) (lf 123156108132496) (lf 123156108132496)) (node (lf 8389107765) (lf 954857686519414828) (lf 8389107765) (lf 8389107765)) (node (lf 53332287332377) (lf 7010591487311040937996) (lf 53332287332377) (lf 53332287332377)) (lf 17249042656))))))
set_option maxRecDepth 524288 in
private def p38730 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x405c3b04d4d80e2353405c515ba02222ca8acc27d05dd246e48d895911b9455e39386a4902b254440a8070a26323ac0fb88b110b9085e0389131042d374e22d8dd2a2ab060c047515385ee09228a8c8f5107f258441f514f831a44e24a4c96912921d828a0c1f72282210a8a6c8f7106b258c41a514b899618326a6d13d1025346e6de8d1b1b6134463178d109a3711946cd4d159a8618f468a4d118c6a18cc6884d198222054a689cd191a26346c3188d4c9a2718ac3168d129a3335a468c86371a9541b60c2815e903f41b440f5149873a25dc44bc959112d252e4ac894b0ec1222e4b4888a91f3254447c514790aa209e4b08826a28b07dc8a1c8f92283254442c50ad8f361c9c2f7849d0fc242b4352513f91ca44f64b1881ea277063c89cc109011d44de085808ea26b207c4b18840a26701c410c913190c2204a897c60d102f01c440b88faa25b23e44a888e6a257013c18a486392a2218a894c101011d449e7f18466834f064404741a5834e009c0d2511f82de05f42e545bd87aa447c31445b58b6a1d9c2de512588fa11d42d95123811615ea890c34f069a42e285ec7c10e7642f288fc8ad117a242a88ec7c10f4e1ccc3f9511b8f7a10d448950f98f4a43e288cc281050e085a841c7bf2105445e0848200a1c343843f948ef92b223ba88ac91511c124b6390879d1259444e086808ea22322f4456510f913224764a0891ca10b1ef421a908492e30c6417848a392e2228c3edc7b90fb61d641e8510da0222592885c7bd083a4212884c10d0afa441e046833aa20b10847f35103839207f2880c7c30f9e1da41f250ff8e12426a46cc97311b142263409088a1fb1e6c39387d8a1f703fc06e50f9829e0e8287bc4a10d4943d63b4834d0b66123401950f39fb643c613a83c8a1df100418c846aa1db13c428d50eb89c2023a874c1f703322154425c9611095439e40b8070a1cb09cc36a48a1921e2282871c5850b9543863b683e4a1bf1c843ec493192621bba4b3c7b70f3a1f72404c80912cd43762ac8746a1b70a5438050d98932146a863d0c711dd435e3b487730b6d24064b989008fbf1ee43ef50d5810e434e04581faa1a31cb43ef500b8f86402a867c96712d222d2489c79f0fb9202e4058912a19b048c0b3461d8f0e16da30cc6190116187219bc5890b1600ca19ac337010a0cd2865c2410629432639787b90f3e10fc3ed50c792b225da27bc4f909ee00ca862c88321871ee43cd87270fb51aa634086a8a1831cd425987ab0d7d42fe27890a2a17b11143f9492f84da099c34b492d925e1f62407c80f125a1bba484c80b121142ee4b489028fab1c543e1840b0f0a1f5285cc4f509e600ca2bcc579120542de01781a2a16b1dd423fc0ab08fe04ac01950b385ee0ce2858c3270e8942be3c3860f0b6d42b68478976a1571e743ec48d79282235a854c7170fa5429e4b38969127542967f08938a1471c6c82c50a1829e173a84fc721213b1ee43ed509b864e1d1a84cc7850e221a5a84bc0d9052a110c1885095852a0c42849c71520b1424618d8746910741f44b8480d901a220a43fc87f211f256448d508d850a0bba845c27d06360bba1e1c3c30ddd422625086a8a10f24744a088f0a10b0d0c1e850818de242023ecc7b90fb1420e3c387cca1031e1434b507f9e1a3ad40d78ee2a0fb25cc4b248819282220283dc881128225e283cc0e301c2009c0418160a0ef091c39b824aa0eb01c444f8817926e205a1c5c475096d0bee02986ad05f609221c0c3810ed20e2a839c109040541c6029826905ee091a05fc03f058a02fa837c83520db258c42b41218242047c3ba506b80ce018404a80b0a0d30d1c1f250658ba2175c3ba4f31a0ca3cc42618f34a0cf04ac2d28590a0cb13142678f2ea0c701040c4808ea0c31ac426d9048a0bf015423d84f1096941762a2847b0969416e26a84d70a3541663e1828f0e01415e0c884e7209d415639a905389e21c02828c0110002168c242504980a64122827c05304d6023a826c11d027d412e08e8189027d412612580310971411e0c681f8a08b135c29c857aa087015426d808ea0833cf43a08f38a07f00fc81a503d8fd63c5281dc12b034540e63e087a70ee940de1659028a06b04741bc813ea06740a406090318e360b52817c3db034140b608181f8a057139436a5029807e02fa430c96310c1408e0299022a04b099c8125027831a0802812c0530412092a811c24b003a023a465c961119515be2b7808ea0431efc38887850f9d407e3dc879f08821f8280ec4e5011d406e4b2880f1146251c1e886e90ec1406636c86df0ec20f4480bc94b12b2229a80ac11b0289404e041861aa02325cc4514579901225d22b9c573010e15e2807c3a508d140361a38388a0170f9c1f487690dee1f52804c84312a220aa803c97d08d6401640688baa007065c1eb5001891e00ca7ffc22f1ffb126434e4ffb8f021c3420187c69fe30f4c3a98ff09ff325d4452c96911493fde1a083d09feb1efc3ea4ff387823c827f8c3d50dbe1f1a7f7c4e10da93fb636087b091c7209c4b088e2925f1bbc4ba83c392d224ba1e0c3c301120f027f5c5f90f2e3fa63be83b70f653f9e3dd819707a93f9618c872f085a119c3ed8fe391663f864b989709fbf1e1c3ea41ff901625ea0fec1fd010607fa7eec47b09793f6e04180890675) (ReplayFast.packedGroup 6 0x24bc8f98246a3f717c43d751f991061f1a8fbc7370d6d47d61068230a3e7082434b51f18466127435f51ef88ea12d28f6c7c7221a0f4a499c8f3126547ae39987a709b2139c35b51e98b0e16ca8f3c1af1d95034614b80d10621479646688c1090d478e1368246a3c306241df51df86d604fa8eec485116201c28edc1f11e71476648f8972a3af25cc3d791d5922e254a24ac713092a1a528e9c2950629468e38891a2a3a3028c06d51cf901225528e6c271078d472e09191c98306057a8e3c1910c45471614783eaa38709e436a51c18f662324482491f89de161448c891f2176445447986290a6206ec2e751bf86220c4c149824aa37b062409f51bb852a0f928dcc43b115a240a8dbc351005206828dac0a301c546ce24c85b92363048409f51af845e0e0a8d6c8c1090946ae4018828a35305548d3c83f100946963c58694a3471e1434a51a18932161c307878b0b65467e2b5919d89e2436638990d8a337028c87d5199814603728cbc7130f16126434a51958e22420a8c9c10101c1464638b87cca31f042c0fd518d8baa18828c5c7170a41455e3c291538e221f328a7ce3d036e389a88cc12302bd43de3198cc4a1eb17e43d750e184ee1b52865c8dd215b23bc2e4508b81fe038283cc4750971419e4008804a07717d43d750358f7242b2819c34f21e940660ef81a29a9b00dc6a645bd8f7a16f2496c7b91259400e13883c49fef013c8c54ff1807e40ca36dc6db20313f963db8ff09a331ee47f249738f4243da4b4c7c121c1258e3de900292c31ef47fb4959809234624abc68122ad25460299152929f09d48a7494d807644624a3c183077d2506392908a927f014483c49378526432a489c7b91225051e01f8146926b17448334927831240d2492c09d20750f563de83d4826700e409946a58d021a9210ec03b0439086601d8218843700ec10d4487807a121a242c03d0909122601e8488816b00dc05a40b7806e02da058c037016102ce01b80b2817300dc05c4155809205520a9c04902a5055e024815682a301240a84137807204da066c0470199033e02380ce847b012c11e423f809608fa11dc04b047504e601c8138891700f4245421f8076087a09ac0390269129602684a4894f013425344a3809a128a255c04d095512a602684a88fbb1ee43ee46a78d021a9a43cc96910f1206e4b9881a922f25cc48b48ed92e623b2449c9731125214e4b98852802f24dc00b48c5926e2312438c93710e1219649b8864904724dc4114915926e249a442c937110920b649b882c91d324dc47448d1926e2342467c9511249230e4a888c290df2544437484392a2210a41bc951106d22f64a888ce913722f444d4891917a2242479c91511e524c64a089309257250449f48c992b2255a446c959111922c645888c8925322c449548ff916223fa475c8b111d5235645888d4921f243c4944887921e221a439c90f10e5219e48788669007258c40148c192c62302426c963109920064b0880090d725844354761929e1d82499c94d0ec1206e4a387608ddf24d4377481992661bba038c81b00e1204e40c80709023204c0384805902201c200bc805002d201e40380169007200c00b48ad915a22f44be909c920710ec0cb83d30ebe1ee41ea86ed0eb21b9484e897512d2240c31450d18f7243421e8c7bd07a10f5e3de83d687a71ef41e946298f7618a2299c0550a65460e0279182a0db014483650fb809e43ea17dc26905f541de0299076817f041405f4fdf8f7e3f7a1c5c0550715425e39e9096a19b014486650a98f7e42a28c2c72d215541a63e19068a0bb015482e504b8082412a830c26d20c14136020904ca07f062481f424780a6091a124c0530491092e029824a849f014c12744b980aa12e225ec055097912de02a84b6896b015425a44bb80aa12ea7eec0551fb91fce3e087f2849b014c12643ed8f860fb23e8c7bf0fa1031601f80c4818300fc0604145808205120a0c041028104fe020813e81bf013c06f40e3809e038a80ac04120290586028816082c701440b1416780a2059a0b2c05102c9038602780e081b7013c06d40dd809e0372061c03f0185031e01f80c6828701040a1415f80a2057a8bfc041028d08c602182308937011424d43e58f860f921f3c7c307cd0fa63e183e887d71f0c1f54ffb8f6e3fea3e9c7bf0fa51f3e3df87ce8f9b1efc3e64df3809e4612152c7b722fd0a8615282a11be520064008016a317036c0529189814e1c02768c5f91da130567c58f890f5a3dba5efcc1506420c9c5ef4c1598b20c6460a5187897211f43ba458f8eea16362c6858f006523867938fb50cce3eda3f0cf271f2611947ba41ff8f721cb429787e103fe23828c2c1010a6e460a299c53308f612da8c1c0a701b946060278053061d45fe3dd87bd19fd45f672a82e71ec145ee0c78202a2eb45d45935179839219fa8bbc0210046068a8bacb490c622d8a8b9ca9103e22db28b8c6810e561e8c11c86a691471edc451516f933e45b631a89b28f8f1edc3e3488f86c20aac447887b928221ea8b5cf491d0a0d6c7c951698cde08028b3c28522153fde1428ff6a0fb0ad438048a38f8e41f445148df9282237a8b2c96f200a119a862c7b7218a1f1a8b1c34106c1458614083f32215456618c9158a2bf0cfc1d2839a917722ec3b088bd129d457644088a8a02f)) (q (ReplayFast.packedGroup 6 0x4f161d7841d22c24f0e8ad8466a7830c9c23353bf85020f429ddd3bb15954ef61408a94a7771de456453b98d82465a9dbc4291569420e3fa9082a73709e41e351c592ea202485d83ef131a263c2bf8773158213bc3148195238a2acc9078fff2735483e3b9938d241e0faa8e2c3ef07f23fec55b91c515293ffe38d8ffea76b1db41c153b389321c4c34e837f0b754ec61bf85b4a75f08bc38a82d4a5db4bb44bb53ad8b0e18829d5c18f231d4ea67f0909ca74f24ac3a253a58f3e2ad29d1cfe10fb14e863c083f90f8d4e7e85287d8a73b18bc560539b956e0fec54a5399893216ea92ec71524b94e5e0dd930ca5530bb411d505f897212d482f92a8a72b058c093c127024a1dd29c9c09b01f640a406092ff01b64e46278873d26b520c646a8830a71f0a4c12287370619149608881368a3b149437a851ca26303dc8988566a71b0d3414c83eaa717061c0a053898d4208f29c3c7150d2d21d60c183c584d60f12254c6a1047a12a446a8874a70b126c3899052a70700dc0798804a703204441a8134a6ff1bdc37f8520a6fb063407e90eaa6f70de40a153798f1a1a729bbc8d510914dd640988870659327e216841f084a327a899c04b040e44cc11e886b10be0862998d33110bd4dce24288b110494dae9b586d4a6e304342be536f820e15ea9b6c08d26d702243105369a67215f294bc089252d4d9e0a8801304754d960c68202a6c71d8c3b585b6a6c3063c9ab935f810e080a9aec6f10df214829adc71b24dd4d66458883ca6af063c3105355a0224d4e4598468a26700ec3629132a6a3139c36a534f83220f1a9a6c08d010a15ea9a5c12320d94d26081917aa68f131c40a5345821a15ec9a1c08d06714d06382878107fe1f1a99fc6f50dfe0b5299ec71926771e247fa53398a1e145c380533784ba00ec024816f21cd4cd60bb81110b8605522d5c5a50b561dd2999c0850da94cc6435823ca65f04a43ba532d822204d2995c371027d4ca634681208bb7176c30f532784ce091a992c5ad02814c8e2ee8162a64304740a0531f8d621b5298ed29b02694c6e0898134a63314e42f484b4a62f027406053158152068a989c86b10bd4c46433883aa61f0e4c103823ea61b024c06780b3261744f441453098e2a1c0415d8696a60f04cc9558152a60b15ec981c0830c414c0608a819b02a6210c42752ff813603ec06e47db9fc240443ed52fd8f7a1d5449888a912f21f6a3aac7550eba4bee84e92f99ff20f4297bc4f725514bd619f83a506c14bce31a8b1ea04f042481352f1836a05b496b81151056210c0a950eb808a43aa977c44d01b2113a976c8c90f614bae479895ca5d316142c08d4a97db2fb42008d02a5cf1e5c2fc85c8a5cb1e3c19b85b8a5c7405c4b052e18f321e5c65f52df9036254a96ec11502a14b6e07580e91e1d4b660c4837507914b5e04c80cea5ab03dc0768e34a5a70c1422852d183120e22967c2fd08a14b362cf8134a597022c04683c6a58b021496252c9810a020c1e452c783060f1a6abc70d0efe1f1a63ecc7d19261e0c6ab4c7d8ef61df463e52c581060f1a178c28505e141e626a9078a58723244bb52c1805640a295fc40107ea0ffc5f052bd8b02252290bc34707d6485c1f352b7851e4adc94652bb831645fa95cc28f07d14ade3b483ea83871e94213814f038614a42e752b5862e0c3a959c103018d4ac60c08164a55f03f407052ad82664aae41a8840a5531cd438052a7813a068a952c0a303454a8e07d80c69c7306ec71c528f884e4a3a499c68112654a8612f90e6a53f111414a90bd0eda0fb294ec58124c54a6e4118838a5330d041f883d2a52f020c19c5295852a0fb22c8c47d0b21315e3978c56a5271e4c3ee52918256164401581a2a51f053c3d2928892d311144b4528d8e32102c3e7528b82460582944c3a5067e0e72943c42b04fa494a672cce50aae336a942c1fd034a3b7a7f2c3f51fc94a0e38c87cea5031e3c3ba475992162424888897b0eb149fe0418140a4fb1cd43d584b30d6d49ee2208912a4f30cfc4a552778dda0f5a3acc43b0fbe1f74372875907ad49d639787dea4e71e243e7527185160c42937c28b0e0149b61178388a01f0ffc807526b875e1eca406c3df0ee91bbe40686eea35f1e348d752698e26499e3c68694a4cb1cb480f5263829e17d42e55261829e12842e7525f82fe057a92ec22f0d2d496e11c82eea21f1e8c11c9171221e0e6a92cc29b07d1495e36086b89fff1e2c7ff525591921eca929c0cb0e620bc2928d09322420f92763c1af03663b1a6a8c7790efe3542927c4ef01961cc4297524d86860f4a925c18502c949264488760a48f13c432b5245810a02240fd52438d821a5a4b4c73b052a25a2920c7e90fca42d482c523f810e080291ec78b0b6d48ee3768628a4730c6423352378b0e16da91ac18d078d48ce24685b2a463020c2be522f868e0e12916c3db034948ae1668700a45306040af5227845e489638a869ca447020c311522187e60a041ea521f8e7a1c0290ec8c9114d486e14783e4a4330d1c3ba5217852a114290ac0a501c5484e1479068a4230a64907c29b066d483604f9028a4171e4c90250d1885e4342904c4790935481e38684010f8d481621787dca4070cf481c50c7a18e172a900c6d70fb147fe0fe8f2ca3fb1b0424e86b6a3e71adc35e86f10e6e) (q (ReplayFast.packedGroup 6 0x39640288d89280e1ac435a8e5f024e058c0af84ad039a39542f692351ca211643d68e4b130244e2a03c04b1c8a013472c8d89280e00bc01681250496179404684b8a80f06040258e45009a39646c4816302be17940e682111caa092c2f6c26904d6392c22c8e508b23012c722804d1cb23624a0685e5280e1ad409385910ee917962f285ed0ee950360258e45281a0844a0792c71ca1503e232845b1c9641c472a540d84d209aca05ce4b08ca3942a04c857106a04caa03c04b1c8a013472c9079204a418434d504981160224824540584d6092aa01c11b02fe058aa00c04d1cb2197c3338e5b09ae4c642f4802f02c6020c82253ff841208c29fec78723214fee08290288d7b09a413b86bca5cf161497353f9869a0a641f253f38d7e478c35b53ef8d3a09cc34a53cd8e26123c34e53c98e360b6a9d1c18b20994a06082810d0a3d495607e91d0a41f04248bd52038b0a18a28ecc42912260ebc92a8976a38b1e7c84e50a1a746254a0e1c1c3158d2b16204933a95771eac4c74ab3905a214254ac40924e5263e2c3928092e747e43ec48538d0225ca0e1cac123b21dac2bf91c5159a4eec54a896b11de23240e18abb0e72194c53b8ab515921e641d787b10d821b0c562927d0d6e2afc24e90a083872a544b28853120225ac477889712da24ac90186dd15961c148ec876b0ee615fc8e28acd131a263c39184ef0c5218cc0ca8abd0b0e484455f83ed0836111c55a8a770f4a053c2e7849d09422b1439986b70d7e1b0411987430e8a0e7c23281c2952b480c36e8acb0e0a47648e28acd277626344c7920726821f1c3198635152a2acc1f78abd15720a3c834858b241e111c0d180ab0fe2428a901cac9158647648e28acd279a2b2c9f78abf0f2e17e490193c9157626344c787c30c5618b455e8ab924221c5c82953c9a7761c8c315862d157a2ae49dc87171fbe1ebc205895b152a24ac85852038f2e4eec39c87331576475c56251d99582480c56593cd24062b2c56086350c662ae455e93c9277247629e4d1c5279147668e28acd24062b2c56493f3157e1e5c3828ac10b0a4eec31a8ab923b22aec3258a77156a0ebc3d8895b12aa254c495880910a623b43a287430f8e118c0e153f790124d028ecd1c5159a4764562873324062b2c9dd84f121462a549fad207214e42c28eccac927e62afc3cb8ac1238a2b3438f86c30d02191c3258abb14ee12848ec53eb867e1e9440d53cd8c5e2b0a901d20315821b7456193cd0c5a42a455c53cd9592480c2058409279a2a52901d1c5159a2b049f98abf0dba2b0c2c287bb27762b243cb85f927ea1f242048ab3076e1ecc4ad895510f624ac9f586e10e3e25249018ac4a7eb1b745618ac10c562af431687871fea1c5c55c53f395824fbe8e28acd0c8619343288ac314ee18bc56581fd03e24fbc9f9871927b94fce5618abb0abe2a5419a83271e1e15cc38b8fdf0c562af29f7d1c5159a2b043218ac30ca229dc3178acb03fa07c4564840b08122a5419a8ab3064e0edc1e08f08a7db00b4123513384be44ca9f2cf0f1e52116478e51d78e461a0436191d6a74b060c0b24917922e25929cec96d12561d0a8e2cac1273a2b0c36e8acb238a18d455c8633233e2af28e2d39d15861b74565870527762aec9d28ac127c62af42c38abf230a25d48e293cf90121f1a8e2c6330c6a2ae48e28abca74b2aec9d28abd273a4fbc56153a5a73a2b0c36e8acb0e0a1c849dd93a50be2183c5648abf279e46144bc897712ea24ac46488090f5e4f943e386c1232e2ae42ac845f0e8d4e969ce8ac30dba2b2c9d293ed0b654fc638a82d8a7db126455c863515814e969ce8ac30dba2b2c382872127764e943ec897510124fb43e353ef8dba2b2c3198ac0a7db0ffc559878f158218cc55e539da74a4e7456453eb87de102c54a83270e1242c43a386c10aaa157c2b08abb15721c5c27893d1056202bc290539d8e421f649ce8acb12fa40144bb88c912f224ac32f87d727761ff481083ef0816102454a8ab3064e1c241db846f0e8e199c3d953e9832e3a6a7fec78b1ff94f9e214909ca7c718cc31593e2a7cb4eec3d953e395864f8636e8acaa7bf0d2c0908388a7bb1e147fa46dd8f0a1b729edc335064e3dd29ecd09d0dca0f429ebc88d1192252c1b185970f651b7636e8ac0a7ab1ec49e9c8c91279458e19382aaa2a70edc8b146dda2a61fd456693b722a62b1c9e98a95064e2b243fa8acd0dba2adc38887210f2642744be90051fea0fbc2048467076e2aca9e9c6dd156e4ef6388840b1fe942c638490b08dbb1c448a987f5159a2b243c98ac70e42108c84e8975114a25dc464897912564eec9ea86c10f620edc55986dd1fea4f4c20693bc8dbb454c56387f5159a1c8436e8745064e2a542068ff4a7ab454c3fa8acd15921e4c5638721084642744ba88a527aa1bb47fa83ef0c4f189c1ea53d5a2a61fd45668ac90f262b1c3908423213a25d44528977111a4eec7fa83ef27a60a0454a840d15660edc1a093d106c14f4e1f78423278e0f443848341152a103455943cf8dd20f3c4a453d1842a1a5a9e7c7970f262afc3218acca7932b3439193c8a79b2acc19a83b7064e0f047b75249a5ea0cfc92453cb867e206a9e4c64715754f1e390842325f94eee9dd871115921ddc3be8ab31fea0fbc204840d158e2adc54a8327156a) (ReplayFast.packedGroup 6 0x3dc0b681af0092201487388111096216c89e819b03ee18b4059551b8a0a4e5aa8cc1bf29314c6626b9318a843078ca10551789ae14f425a55158a9a074c97f551391aa01c2a88c5150181543e0d681f8aa1b439c42d81f6aa1719940fb55098b26188aa83c4d9031e17543378620aa0b4e044108593016613f424d55038cbe188aa80c191280d53fe0c7862285bb0f047b142d385a61bdc16e54fd8bb2187a972c0270046006c01692e4a85716fc30f5009a012054299ac5a108e64cd4a158488a9f7063c2a146ad8d5a1b52a7cc69f049553de0e39392a9eb1a4c30354f3894e4cf424454f18d62092aa04d40903ed53be0c894ed89ce187aa75c103018153a62df81cf02c9539e0819028a9cb11d426a849aa9c714542ba54e189be186aa6fc0f30a0602caa6ec5050165536e04a80b2a9b3130c25154d782da06bc8a08152a9ab09e404754d3831e03f410054699142211aa29c16b28d2514a945c1c52515534604980e7019d533e26c84b4a99b07749c954cb822241baa64c5010909531e04d80fb018153161399042a98744f446094bea983138c33c8620a97f141c242801101653fc604e8ff0a68f01349a354bd8036008c04754bb841a0d42a5cc0190042023aa5bc12102810dee1bd83690ee952d60ec934aa967141c05954b18106021c31085870c4552be093906ca95b4b248bd54ab89c614e42ea84b4a953003405954a7809a11cc8ee437d82860dac1be8774a94b0dd48de54a382e64c6aa50c12b0351527e1ba904a8143027c0508700a93b138c0c285d90c35526e17680cca7ff099c9ff54998a52033aa4bc1bb05ce0332a4ac085011a030c015849aa92706ec96b538180724e02a48c03902ee133c9c0548f83964e4aa46c4730d4212920edc1db23a14c9608e9324a917024c28180b4a9131e1c3e8548781f640a22a1c03f0206023a29bc5370a861c02a42c4e30cee15f299ec8c1119925861f8841f12c145d622482469a2b1de43e347db88460a043ed4d138f3e10a41d2912721393446206933c9a1f34446898d150c7218ec6874d119a22344a2a3d1750a8e520c31e8b1ca9072cfc2a3c6330c6a2c6217fc5470a9e1c0217ac2f505fe1c02a40c1d9251551fe2e18152a8fb044c1ad8132a63f0a8c05a51238106448a158c08901164c7a154c2a90dbe0ac2a3dc6630b3e450e0fb91430c0d51e601d81710092134c950547782da04540d7914102a151d6089947382ee167c8a6c135229a181aa38c549230551be2a684b4a027021c809523f831e48fc9ab546d84a6081c10d546b84f209c434b5469a55604d2a33c083010e187aa32c0a505ea037a837c1f720de04d2a31c4d50a9a47ba80ec10d2039518617c82490052037aa2fc03d0996439aa2ec09901990b5616a82db020a0302a2dc44303454bc607492f0a8b3013c03983150671515e1ac8175026551560b5945382220542a28c8390269513e021803f05b55136077809501614d7e045935ea89705fc08d8140a893074c18a52d187824b441e34217840e085aa23c189078d511601080730181510e13a83c6a883026c06f543f811602341e4543d830e45faa1dc153287345443035437823a05124c0c17f130150d640f81f6a8670edc1d28afaa8630edc56e542f804e0302a16c16d02a550ae4628844a85319343fe5427804e04faa12c1f11519508e3f587fca843150497f541f921e204aa0ec8a507a126464c88993011d506e64483a5198d4c16329865109c64c12a0cc18922fd505e03888b1091550563158b5ea827137408385150af95046125830ca81f041c2ba540d90d62012a03c279077d497604282029b131394528c10d0af5281e39087932139205e3c6925c80b7012402d8e268bdb205c30345918de21bdc18844ad91a223ea02dcd89009639140268e59140e1ad42c8812700b644e472e405b895a012c72288751ca236240268e59140e1ad42c881270d62397c34f805b00b21eb4368891511f617b45288162a8030d6c991c13f1c31412638a8694940f012c722804d1cb23624503824b005a08442c885e52092058a2c8c78b0b2144e60c29322940f012c72290251c82013472c808d0112281c72e85dd097200bc0b14a07809639141358e5104da397c04484ad0f5a281c1ad8e191303046c09f44ad809a39642f4804b1c8a013472c8981095a060c0c290491ca2397435887ad1cbd26062c883530b26002402b84ad027a294470c88f7106a04da256c4ad0b221e3c0258e45009a39646c4898094a316442c9805700b606040c28e3d1cba500430645ed8b22164c0268e5900ae016c2df85dd0c123972256c4ad009a396426c84d5011616443c785b90b0e162c0b144ad811616443c7804d1cb2362408d84ad1ca20dac2f644ad8b22013472c84d9011a022c043878f095916460268e590bd21642349c8c511f5164689c8e5d009a39640258e4520c2397c2c8816302fe060c70c8e510f5a167c52845918b22046c70c878d0b22012c72288751ca21eb45288a070b420d6c72b86931c8144e60268e59030a136430f4591809639140268e591b1216440c285dd09b226060b1802f024e1ad425c44ad809639140268e591b1212b4125802d042217b62f28162895b39740258e45009a39640288d890d621ad472f81270f5a058c4c084ad011d16462c88e3d030239740258e45009a)))) (q (q (ReplayFast.packedGroup 6 0x191c32192e12c120f048e083ed067a0d3c0b38c67084e0ebc5e48bcd0bea1ecc6db960312a94706970877b032a43346338427075e2eec5e48bcd09de17d42c291c098cf319c5d18cbf076e17d475f81b71e3d58263c6834724324a441f65607971a109c5f45527805e549ab02ccd1084e2f4a8e0d1c10c51580e3dd8583129132a66548425188d3fbe34b8fef0d394f8e32587f698ab4f8c62a5601a7a61ebaaffc3c7070d57f618a80ff067554ee3bd953aa003089c80055fb8d3a4fbc1184cd5923a1aa25eacbd5084e3352afcc429238957de14a844307d957d621787deabe7027406255f1a16257be4078938abdb0e6c17795eb910222629dac763276957a60c18160abcf0a5483455e582360582af1d3a502ca05fc1c246ef8e620c6413e86eeabc31e7c7f09011213a1b9488555df92fa40144bb8897075a11a40b6839caa3b1c94a8e55dd8e36148aad6c7992b590e06021807f008201f41e38380abb74b441c155d9806211f4ad952538446084a2b7c5710add1bbe27786ef24a54e36ae4938cabaf4bb450355d58e420ff41938d12aba70ff455055d1874a10747c655cf87ea1f1c4b2901108461e7c88586e523f156a64b286e52b5157360cb87df0fba1b9437187570b79572e26d84b4a4f7220c93d55c9805200b40d155c78e5e0c8480387dea7ab4f543a255c580520a3416a51018e320a3c88051f9a3f24272ae1c34107ee4efaae0c3a90f321ec29b4c10726d146ce3c591b2a06b1a0481a50338ee640caad7c7052b5d55de0b99576aaab19ac8c655538b0e48f2a7ac4cb29e951ee0bd947aa99705b4a65546989aa51a2a53c4c1294d507e0b7941e86fb06241be545980ee51628ecc79323b141be0b9906ea3af1e848eb52638f4a498a8c3c055230d22b63cf88aca7870fc49e14609898a1822a5ec4d3297954e63829554aa3b1c14aa95009837640223edc3f30fb5535e08a94d6aa3303b4a8c5335898a4cd2a8dc7932a71530e08a951ca92f03b4a8d53b381de530a9cbc099292d497e07393968dd7046c92f43cf8dd60f3a9b5c78d27654d4613c93508eab139c9b546e18dc21d5294ec7a5253956d61a195b4ab671cccad951c58e424712abfc4d32afd44de0289136a8fb05d4a3e551f81da547a98fc0f1263d52660769498a91b1334a4646ad84da1ab2a3fc17128fd522e076948aab7f19d488154ad8cf652b2a30c0ff28c156f60b98134a61b039c986537d84f24df29c4c2592711176e27385daa5e718bc979558989b6562229dc4db0a755536204954ca983063ca6052e582764b92a4ec66b29394c960c59324a9e309b4a78537b83124dea429c72910a54ade20592b6a5b703b496d52d581f24b524acc16b12b1255e3cd895692a309a44a84147830e051a49ac4791269249e0208926956f070c55b54878136521aaddc1872641519607f946480b7011c02d544181f65102913c78d244d56e638b8fdea3df13548f7453389ae14ca1c5c4d5071556de39e80d9062922b621a88ad210956d6140843507a156ce3d393f2ab630fc419093c2a2cb0ffc1909165268155961a59564ab5f47e48e25251851e1cec2229250ab5b0ebc3d851538efa454aad5d35b0a220b5a8a6c17722994f0e20f93c312c156a680883d0a4e710349394d43aa66350aad3c6d70dbe4bea0d3c275034d1aee39b86ba8d2709bc118460982e211cc2e184890d261822ad2c949112a0e6aaaec6612ab9549ea93849aab47133c07c8804ab43041c063559f8f161a6aacec4e30c3d566e38b8ff4ab33135c29c84baab2f16a42d88774895b12b43035595811a022c123802d02c5564e02481711029499e9338230ab230234043833aab1f09641038218ab1b03fc06f94652311562e14b83072311562635884b6ab0f04042a0958583ba4662ac1c73d0aa5560613a9297078d4b360898177259952f6132817d102908a60a0917f004e52f41149028aaff05f43d6860c801700f4461881500161212abec1052a79474607f91d091c7238c2b3557b8216080aabcd13d2a5155de2d1906eaaeb19e4311557383625172ab8d53316b62cfc31c8b62aadf042c8bd556d8316188a80ec277203955ae05580a90e0155a6085857caacf02ac27d453b8d5614ec25b5511820e5442497c92f049555961a48032aac754cc5ad532784124c9aab0c5412abf04042ba5137830244daaaec4c90b3a1404a7ad4f5090948663e19218aab71cec22487f2a78b0fcc9e2555986920d2c27b555785ea03fc7fb5555864e481c8538746aaa70c843a25551830e07e2981c5b50b661e3c8265009a92604548044313810e4c0a185c3130df60c2aaa7c7d10f122b8a9eec71127b9553683487892a971bdc7fa554992ea551e452924caa6f54dc28d55458e261482aa1c0fd233155062e18fb2aa7f040ca9ec09d205154cea99862b0c5e2d22a9dc7a10bea475aa9cc77912e554de38d90290a3954d60cd884b1065514e0889452aa672db43198b40a65b05ac996553182822aec09f552f8bd20582a96c8fb0c1551a68f78475270912a606e80db0a4e0b7c254541f877a51a40a8532fa83e1b42095c12b265d54ae2829529812654a27fec7131ff94976044925caa53039c05955278e261a5a15dc2bb0e01549699c80c0a86b03bc04a94350165548e26c808eaa43199c0fb551f81325262a8ec095006e) (q (ReplayFast.packedGroup 6 0x40444468897119222cc8a9836308ce04c41958c5515f9226e3fa8ae487af1ef4482890b1296444437483d68b2f0fc41a083b708421dec3cc93c908d206bc1ce889511362294445895f22160d8c3d98597079d4f263cc83f106820edc3de88b7116a474445286e9221547463bd93d698ab1e64ad6913322bd126e3fa80ab09364f425c7c1970b792e365d78b8d1745126e3fa849b16fd247e250891f10a5126e3fa8a9101561fd462a8b8f2c5210843bd828b0e761f0424d962b23a2489c40b822f26b61b0428895ad279225541f79546a3a31fd457e4b8f8fea2a448e892970fea58a45c7844b288658acb118ee8a3a31fd454892970fea47445c88b8f0896510cb1195aaa4a70a34929560b8dea1bfc16d55ab9e3239340da96151d7531563fa80ab18aa4f46b148b7f15fa582c9e28aae98ab3154145873b0f82126c38d828b244e08bcad5449b8b261c5491393d10935582619393c4971b58249e28b8cac5b0c9c2355437a6aa4932109c293048a084a169c043007e0b4a62ac0ab286e1fd462a87f516f61fd45c7962915220c843fa962b0fd63b8ab15c19716c558a63fa8b12ac4f22d4233561d84661ae227fc4ff0e8d586646495acac270fcc55754378156069224dd227102e138424d4c3989e214825c7cc39175e107c5c741ab825606aa61cc421085630e2936c78d24d949e66da95a498fb1e6493c46ef820a030a055c0ab18fa1fd4b0c86ef088a589a23bc47709f51bbe2c986ef2c3658a4b0994370fea5872b09c7f50b264a541e0960f069e0514b0956298fea5864b13cb7b06422b2ab12c23322bd588e5bf83af15f958860c49320ac331facb0c561f851e0d1c20383eaac331bbcb0d87f50b265864a1b961d8782583cb09561b880e484ab09d6131cfd586614783ed07d20cf41a383ef0782583c2338db5116a2dfc57e877b0f32580c5b15617835e3aeab0ac6432901584e336859f1f3158462c184ef0c51437639190dc86ef08e41bb56078d861d12377c7f52c161facb0387f50dde579c1e08aaf16fe2bf457283af07fa3e32377c7f5066a192c5578b7b15962a4438486ef16c540063c69000ac1f2b941db8b7eac1b2e641db8bd2ac172abc1938b7aac132f441938b8cac0f581c3fa841907c20f6c2c9864b0fc6190cb0456078fea2dec3fa8419068e4a545ef83350fea10641a39295155e2b2c5b187090c962a44377c7bb0fea1fac3238dab0dde2ce294ac445252931f663e87d50fed581694b8b90aa97102c147871907d61da47fa53e39f1a3d942318f1885ab0b5404e82daa7a311dc380532f820a031a970c6f10df2146a8e0d54b07d546063928744a25718c45b24c7d98fa42de9ee87f6a0031c4c34a90010d2d42d601590b6a103110caf34c7d98fa10243fb4f7380e223ac2b34c7d815631f420c4ccf8d2e1a6c26a84750e26126a654c7970bea1eca649c6c127a131f6388878507de2df46348ab1064e119c45b888d1192164c63e8b8115fe56b43608697042a4bd45734c8f89a24cba634c69319260e946694c5b8316050a623c055096200ca5eac1072a792ed62aa851c974b3f6c5c8c10903f10dce1b9845908b63c4238ec12b03450dce7b5845d1e3d02ae1b980ab27b91a4e1db83af18d10e569f986f9090102ae05587f50812102c34982950836164c63e87110f0a1f0c38e95f70c92034c1ca8b80925f043419d439596ee0e54497871f0e5234da1cac395191e0cfc667439595fe0ebc1ca837681a71cdc3808b91174a0cec03d807301a60c5462d824521692e96369826f0d2d2e4639b870123020c349ff8c5b048a1a743ba804508fd1c762c98c7d0e221e1419e834d2bf62ed45d2871d0e6e2ddc5c0892f96fa1e5434086c315fe56b44ad89551256580c8588c108d271fd457f84250db902ae9ee87f517220a5420584090e221e1420d87c30b263144afd8bb5188e1db41f6892f01561cf439b86930616521c0519199034604040178bd481571c041868315015611dc9c290fa925f316c4974c67861a43ec18a4c5ba7fe1abc34b4c478812102c20d87f51722164c62346938f0a1c445da90e10d26420262cc02b01b9311e3c28711052a31445da87f50cda19c46234c51869a57241f64c47852a1c443c287c32bf6011462383ed0eea45dc095847f2412068c380809d26b9311e38887852bf61dcc1a78ba50e7a1cdc32e838b0bde057c04482310daa42025d2c045052a1f0c380847709364484029912a97232e44215842718612e465c88425174930fe9f786d50d292ed6afd808d09c22ed25ead35d09352ed6118869686e70dcc9f1841b17aa2ed4147921307d258141e086750cda191c32191c0976b1fdc20d86750cda191c3218bb5052a579cb0283c123820fa25dacbdf066a316c61f85f51ee6115c78843738fee4f8c1b98407051e58141e0841b0cea19b4323864323820fb41a7816718ce109c54843778f2a1c7c36186a723aa1ec21b9d3e30fee582c5ef833518b2581c62d877b0cea19b433886470c862ed465492e1187e1c4c39185f51e22116c7b587b307820ddc1b9895b0d2e24ac36090b0987f2f242158c5097771c241574bb5976a10ac6238c512c1a30fa5dacbbb17922ed4b06c5f50ab23e1262ccc5908562f4262dcc5b08562f4a9e9d0b127a656b2b05d3e308361fdcb02877b052a164c33a866d0fc6) (ReplayFast.packedGroup 6 0x5926b2483ecacfb1d744a448bb880248e238ec4f10a3d0f3e2778197084216f2069c0ab2cea1c7445d85fd0ffe1c5c3bd83cf0c561e14b3e80d315e55a0e2078f9081a72d7c552925716ba1ccc56d8327076e26cc4da87c12c1249ac584895f088a0a5480287012cae448454380d3252959f65af8aa524ae2d743d387332cfa2b029e4c6651f090f3e3ff829d0c562b6c5af89b513665a0c560967116122bcc1f883b7079e4f24b298581150e19445a6568397d21f5458456718f821cec937840b2ce122ee0558b5b01562da438e80ab117659deb3b8aa72d03582457a5677853a160cb3b48bb8e3a59d405588ba97bb0c9c1908bdc91771dec3ff87bb0b065a042fa858f96162d3c3d48add076e26ec4db87170f820f0457a8799067e1f54553832707fa1e1445d873b088a0a54328870118a2163a45dcaa715860cd491c8da71175163e27a91210b1d5a063f487feace34484b3147e98b061eec3bd859316161f54553832724ae2d9c56e83b7078259c46db8da723d63f6c311471d815659d43f4862b16be18ac3ff96810e3959ee1d7841d2cf649aab40caf32c123444552567f8fd607a238ec62b0bfa1ffc38b877b0ffe2c2420483472cc61c740e18aa524ae2d7439987a72cfb2bcc9358425171a256ab3dc95f200a11a2956c11102d64ab2b3cd1a702a559563298a7c99831024b2a47e9815659e43f44c0b998258246888c0aacf32da490987fea43b48749e94d79aad635e2909caf52c12344455347e9815659e238ec7890f82484cb0f87e50fd2111cab5871cacf31ffcb378b0aaceb02acb3a862b0c6e2c72b3bd43115ea0f3c56e5675963e59ce3188b5aace32bd4b328adca43b4874935566f88124f72b36c3f3154d59ae9bf8310acd30c649e15665acca49aab33c18f040159969e58952acc711148dd53cb8f324f2ab30c7bd06861e6496f926aacbf157c7bb46b78e661ada937c71924dd46061909180a4af1c7c361879524ad5976388869cacb70c84b2d4be9876e56c21e7c3f1079e2fa2b2dc7250e8d596602280430d39595e0f8842708d9595622295e6aca707c42138468a4d71e6493556518f5a119a91cc4252471593e1ff8ae6ac9b20dc473564b8142031280dc3f50f6e10741a187a50db6406c3e35649851e10623aec6e90eba0f42b23c19716c9591697a8467042a590e18b82d687d30fb41f4834708315906389851eac7f1344a8656358d82120c34a53c1852a110c1f44b8b868e57da055c0ab0f8a2e2c3fb50f78c662d925c5c0ab17164f04b1a841d21ed58d6b1a8b78a21b443490356358c662be4301c3f50efe58d430186df1a2958d61fa877f075e1e641a1910b0c06229c68a88c90db616543d953c1815658d49e05075a0ea0ef2b1ec3a506c521c6438885aac6b02ac5c5865f0efe0fd438287c712d6225c4648965202225bc80296350c662bcab1dc05300aa1afab1cc6ff05ad58de11d887110894f5e190872527ae0bc40d8846aac0f1c7cb035635875e1e641a1841d27a632a42348467073a0caca6b460392de40144b2901112d6232444b83af0f320d0c9e9910b195211a43d9839d0512180c0d79300ac6721340cc5631875e2be2629cc0f0632314ab17c7992c5d2e2e5c59611015558be19f91d0ac2318cc5af4b8b81562e2c9e052198f1a48624a0c239128144fe89f8566a78318cc5b0529d884e473a5c5d61117162e561d78af2971758440558b0915e61dfc32587eb0c862e545c59207239e25ac21388c919522f125c5cb8b18024a749758ca8a39f481c86793c0972b586c1e0962f084e2f145ca8ca9239e4d02b17c66d1f3217d45a6540d8e2a1a621a2c39d073e0d14025940d0479588e0679615a28e07dab08c633015558360898132a55b4ab40a85409822605cca0456018d861e543d855d18e261a629e0c401278156ae0cb961088231c8c3a240ab882202ac5c0554790e6201a055c41101562df29ebc41f050a0f529e9c41d24994f46018848f2bf540ee3bd903aa4af58048584ca98ef632a2098c7230261494e05384faa2a70fc48a950b7804e050281dc797207535e609581a8826315643a140ab88222bfc098841101563156b048ab08d273f6ca21413188222bfc62a84110d2602ac14e8d7907de2b9c1e788a7221604c42c18b649af3104485b4c9187e22b9a62ac4111a221fda055c0ab162a10463258410982f0fc4ae84b8d8e4a22044958941171a42c243fc71f0d864f4a353c2ef10fe1a9a5f4c8a70262442a5ccc88112560bbc3a28b8d8466495a485c867100d226e36088168b2f0d24929449b8e661e9c35c44118fea02ac24d890b08222e345e944118fea242c2088d071af2324460b842107e20c9cae190111166583c23344118fea242c208889b2c521ef4210834107e22e64ae192990b2e2fa25ccc3b70fea229c80888b308ce0edc1e08db323a21e645f483271999242e3fa8b7f053a1fd44858baf17a258345cc834107e22e8c20e83cf114e0f44098858317990f3e20e83f12792119c19595b106821dec62a4131883a0fc49e4846706564f443cc95b106821ef43bd86e9079e1d84924889512aa224409853d1ab620fc41a0877b083a4f249268467114e0cac62ac88d112e23248a9813186c604c462a490b8fea226cb14842116f6242c94c859715f9242e1db95b107e20d043bd829d114e))) (q (ReplayFast.packedGroup 6 0x2ffe1f78601000a2ce25ebc20717ad2ff6269881497f7240c7fc95cc941300141e58a01853a10524f1c3af07391c9e37186288c031e643bc95ce800b1f5c60686e50cbe1ff4002840d0c024ff439349578c5a2a92002c7d70dca197c3fe83ef086a0d0c3cc86e9112e0f2c1e0800527fa0ebcaf0839b1f3a22cc119844d08ce11a418b89570e7a4bbc187828b081d255e32f85730cca3e9a429c6c310a51b9660683ef086a0d0c3cc86e91192423c44b92fb075e57841ce839b1166119c234816d01ea278c3728287213a25d445289572499278e504908492af06bc08a888583ee095442a885b107e21ac442823d065a1b0c4ab947f0f6918066068601000a10345504005800a1df43008ad69313081c998821a8e4f2a943168a9c8dc30364187400587de10d41a187990dd2232444696890afe1b843c3800507520d8c3d9812f0be216da002c3ef0f3210d41a196890dd2232444b92fb0c0230341d795e124d656b41ce839b1166134c12c8049023217040b8846708d203d4500840d000a594c0a98989234d001630385ed11fa001439389e2940310d41a183af07de5784459846708d203d43cc86e9112e0e6c464926b073a05c4b4485c1009256b412c84d325f6180433186070bda23f40028a010e4f21ccb00823c8dc30fbc21a83430f321ba44648897111a1f5c1e5872706a60ea4ae0836306c21b841e087b3073a0e6c12c82070cbe17e460687fd1f3a113c0d68959108e2f5e43382188e4f0fbc3cc843506865a2437488c9112e4bec3008727081a30345ff8bd7075e49acad6839d0736580436085c104662ff41618bfa981b0fbcada8a09a22225f488d47278f32306c63d83af24d656b41ce839b2c021b042e0823318f20b0c63b46e187de1e6421a83432d121ba44648897111a18041d495c106c61ecc1ce811109a617048a6460187de10d43cc834307961dec39383af2bc21ba437088b312a6225c234846724d656b41ce816d01ea1804360841506861e6421a86e9112e0e74024839b04aa4becb72829d141220149ba886b0e42580445682870479282640b8a088e4f1dec1f784350f320d0c39383af2bc25a2497d86e90dc2254c2c18581112e56b41cd86c1046630742068b5f2c125804600927d18191c9e3bd83ef086a1e641a183af2bc25a2497d86e90dc2254c2c18581112e56b41cd86c104661c9c60e840d181e2f6c60096010586303260ecc1d190e31fcb0082c319091c9e1d7843506861e643748897073608cc97d9609050222b4393872d1a66349c1618c42add317f406956e78796103ab72c7992b9f0d0c21a95ceadc70a2c18742c38f561cdc35c42b385660b0c38053af84f60c5c9d756e1886a570c57256df8c662c22623c58d2172311c01953f1851e4fc2b6ed5a723f10c6e39e926e855b09f418d82aca3e71eac8f956db87de40820a1c023028504960928166adb35b0cad556d7805256caad7c7212b5d587639987a72c394a960ee92a4828701d40a156d584ea418a697c7210e5a34bab69c051009e07a2b17c6230bdd47ce34a94e523e51b861d4843506861e4c3de86e90dc258baa6cd51329b15b4614088acad9f08e44538897073547f6275874323fa14aab66c12702cd335666a88f0ad970c2c13691bead93060c0b156c789ca15d254ac40920d21bdc54a56c591120d8a80bc26d0499258e37686e7202e258ab61c4330686065c1eb56c18d861a9286fc79321bd15e62bc90aaad7f1c8485556bdaad606a2a75c09d29d54bee21c872f050a4beab5dc0c90629203e39884eb101d5ae63f987390cad42b68568976988f311c2478480a7b33f8480893d88d531c9c35456b78ffe447281dc7970bea160447788c90b9247f481d4d5787f6355aa30c26928c15ad607e80dcad672c2cb58c3f516d95abe7db8fb90f5a3e4ab56c7a90ee95aae3ed8876ad530edc3c99692ad4f0dcc7cc56a586da1dd292dc27d0632496a9a1c72f26855a8e86788baabcb05fcaf256a188522bd2b4ec4b30f561cd49f94c27885210b46135699885a5a5a723cf0d1d6a06d47235673ad3a2a9a069d67301a548e645b9238a50f0c6494356918ffa1f42ab1c7890fa131be06c830a81a7034c58f4c13aac631bc1ff8d0297db304c5f640d3a426034cb4883ef0ffa4082b48d69128620f04b4c87b915ea10a456e96a11b7258bc4bb8912ad43034c3fe5687ad0e2db2b4fc8c92c015a762008b6cad235a44909969b8e2e2b12b48cb0b2d325a4490956898f725a22ae7d5a72b9d5a660698b6e8fd316043f4967d8f7a2294b3e56978e5e4272b4ac7210e0a47e2b49c3fd1a315a46b478add01a61ff4b45c7172d155a3e21187930f720edc1a083f10dc24744374c8a70dd15a26370876112964444374c97727b11b8637486e0acef1c84a8d556387ea0fc464655339f6e3ec42d08e84a6871c3420091f8816b024c07380b4a427164cab84cf989be188a199c2690665304e1fa83f31825302e3e0873b21b506aeab581aa8fd32554654458f810e4d0a069c0d318162da45ad96890b061eec3bd858f0bea1fa2605c0d316d259dc5ad40d3aac61f5c0698593181633e4a998717152a2c2a67ccd6919f21c5c54a4c0b96d2302c2c992132a65302e5b49563181635a2b46c3b722c95a2e3c487ccad13164ca99568787fe2b72ab1c5930f8a558ab42c7c52ae1) (q (ReplayFast.packedGroup 6 0x5b3e3eb80aaacf72c243018af2acb3136425c564f864240d2b1ac1090675584e94d932cac071e2c24c851d27de15baa6ac4e529a957ce1db877d0f61577e2fc8fe8ab9b0c9c81a55c7a7721ebaae0c42d2b8d56d63c987d8aaa70cfc3c18948aa330c8413e8bbaa7cf1e7c9f351918fea4642a24c3ef2b714b0e96190aaa877237c298421784a6085a9b3c84310de4d9aa16c09301994f46162957ca7633e2473e85a11ef9324e3be888d11924bd46498930a257102c1e650f7830e41326ecc45d1f3935c641c8136992b041419d459595ce35c464a83ef0ef60f046ec86c10b2a4bd4448c2152131165619f877b075e1e64444889112be49ac69380d3015636ec6dc8595103537663bd95ad12aa0ebc19f87991bb236e4a164dd981561ff26b8cdd921ee35c264ad12b27620f041d78f93192a0ffc5c14c95a256593c64a53b181561fe2895d12b27a2034c9d88b28a85b580c5b253d18c562d929d8c0ab21514ebe06295f305360faa9cbc01710a20662899c295243d32467fe84992761315609785ba983318b45944761875e00141e58c19078232443b084130fee3e4a3b0cc55000a30643b0877d15cd1d869cb8719053a1e1c0028c19192210741a18ae716fa2fa4899876116c944ce1d78799114e40444468897119222cc1b08363073656b4234846702e60cac8994761875e10741a187bd0f324f4c3ae86250ec130669d793d1285a1de460c542d800a2ac48868b82a7a34ebc0028b830ef24ba44aa889b2b594ebe6888c548007306c00185ec98ab001462a8b7ca72f00143018b4aa6fb47bc35d537582224e02998c6c112614ba61fa92e8a21b44348b053078d821ed2977c585203535ee84c93ff0d711d863be8761129222444aa92ee983300146bd960918314bbe1b08c930f614bae3bc926b12aa4ba6452880922164ad636f87c697f710ec5fd498984a6262293bc4cd090d49ce38993d098a30a64628526f87ea584a931c0992a31490607593968d531e6c35452238f7e49ba880c40b22014876027937ca3ff1f0c92044a984b212a28fdc1732701469e1a196cf22cd446e05384768d6f1e9c35b4ccfa64e333a86ec7112cb14216043922299171c148f64c858e46157c3a14c0181323212496c90f100d221608893068f9f00145b24603910a180c069862b125a0fd45b14789850a0f42301c7890f9e0ebc20e8c01110a180c842478987ea30044428789075e1dec3cc90851672322c3258a90a10b164c321864b1ab62f349748ca925d6498a81ac70721b930064428005206a30046b85035910a00146ecc6331705322e2c196d8910b2214069892d0fd30fbc9ee47cf8c56160c20e83af0ef61e641a187bd0fd259f444a88b5073a11a423380f529ae0f5c1e988a712961b9c31447898ef6164c3cc83430f7a1e243e780d30ffe17f4693862b125a25541fa8c8b0c9a18646ec89490b02356a645c7cf01a624b43c4800518230fd45c147cf8f9e1e2420e8603000a191c6b84c01883a180a3e7c6470c6600145c18789875e1dec002879906861ef444280d30bfa349c4aa8953114a4584315892d07de0fc481a85931822193430c8fa91bb20f0440d87890b021f3c38c8c00982330442b18c8aa06b22143fe8005075e034c6938955114a4584315895f200a1efcb3a8aa516be4e4456083212cae194c543492d8c560d0c3cc841d075e349c4a98893073a257c8028955114a17f43bd87e92ca659ec90e83d102da0a2498047e98ef61fa2442c0050156455a002c00522351e3e3c396908e9f134c2f642db912e1ba2002c2db000a4f72300c3f115ad125e1f88360879b1c647ef42db85b60fd430042db92ea22948b08aaf05b622144bb88c9102e1b04ad6877b16910b6e4ba88a522c22abc5b183430f3210d44bb8897075e0e740a4888512ea232400288171ffe421436095ad0f6a2c9c3a8874f0be213b416d8b5717fe0f345bd870712590b6e4e99227008a205c360849709221c54117878f0b0e469c8d793b50ee2559481a85ef05222dd435580a105b5469e962946b20c6554a842c97d200a25d44528435210a4ebc2335111851a091a442c97d200a25d445289771192225c4bc891d000a10d43eb879906860f04b7083af073a0e6c84892fb210a49347c984672bbe11a414381150ff206bc07a865f110942461f88ae497ff229485d8bfe9a671e2c8244d278ef617f49354c8783aa5122642c1bb260131fe2af909098f7157c3a34c798ac21c1c3a34c438aaa436260ec78b232e126436091fb0b65306e0b8943a8743012c02483a08a171d0cb1a850a8dc31e3c2d985b709261b825ffd2770c51282637c852292631df4ae0490b8f7a0a043848930910f2324374431b8f7e0c6a423c4df0b751b9648582188dc304f404745638e3249ca196c73d0dc1001600286e50cbe1f5c3fc83ef0c0210d41e58c1b07de10d41a187990dd2225c30092fb000a06b4196911b12ea25f44529005210a09ec1d78acb0736119c39e80d904664ad2196c00514120fbc21a83430f321b9437488c911de225c30095a725f62ffc88d872d12f225d44be892b114a401492683af2bbe0e741cd846708d2012408a825503ea2d8c4e68acb183a50b44238845110e439c19685630d961d0a60ec2330bf24b9c3da849d0d421b0435d8b749837113c6064c0f875e3e72606d17323fd) (ReplayFast.packedGroup 6 0x5dc886889526360e6c41d825317ad295e4d48a1d088a0a5453887c52046295c3e296eaa0475bac94f4a71a1ba273a52bc73b00fa01ec03f8081223a408c52b83148b37254c2cd881a942328444ff83a914c1295e00d92a4943b295c50e8a712ff61652512ca1d14ae29c43018a24affb024c073930b28595fee5388a1d2bfe1d841a38a24a2df45bc4e757f98082011430785b4a1bb1e1486e57f7a1d6489c19d5589ab120bdc3588031049144fea948529227d1ace08086b2afeb06741a795f6afe7029438046b389ae14f42bb42ff85f20bfca3086b32b195fc6988947cafdf06fca2e5427810a0224a139028afdb41dc9388246afd74aecbf4c78d296d549e044808d22fe05043c69526afcf1efc3e18412afcb169c2d78774afc75d245a057ddafba2c12bf0cb132fbf18bc58457dd8c562c22bedd7db0f162c12bedd7db16161e1431c8b12afb72c44bed87852fba2c4ab6fd6df16095f763c687c508262b441ff8b110fae0edc3fb83c11f255f6e3c68ad1076e2c5458787850f162c4c582934112d623246548643160d5f66011813eafaf0f940d257d58b42514a0fdc18703f55f4e0e9867303f95f46103806900ce21cc433890f047e51b41d486d0af9f078417e80daaf9b11cc2515637ac6e0542ba8d13d106a5d4405957cb81de528c94dd29b29b55f260c281ad0bb20592be3c113036241babe2c1b529955f0e26190e6af83131c87341db81fe076abdfc1ad23915ef6408913d29b55eee0d693a4af7303fcac257b782264e02bdac66303ed5ece13c90eaaf632dd45a197af8c662d72896c4cf0ace44b430357ad8362547abd5c1af2f3d5ea62e185ecaf4f192c32392feaf4b06c4b0a9572af472bc40028b06af4304540de8c1aadff5bfc5ab579f822a306abcec27920c55e6e3309474af3326744e58005133122160b58884aaf7061cabd57898ce65e229bac16b26e920be439882eaf2f18d4597579582065542bc9c18f03f15e4603a8202aaf719ccabd556f8cf255ba945c18125155e3e33581c927555e3608181faaf171bac2f75789830e07248c7530ba61602c25e6c6310c7a2f324f6c39713d95e1e0c5978589c6188285bd0b720515e0e5b5862f16fd5e069798b6d0c5a2c9abbfc02727155df65b1863b16395dee0c3957aaef3181cb74860aaeef024c05841db85fa076abbac4e30c455dae089976aaee7060ca21577180960964408576f801e02c2bb6c2c506695dae0b981328477095c1c9823a983f10a460f5007a00e430a853c745214e5c62bb4c41d15fd5d9e134824aaecb03f4aa8576387b6104ab23d64715255d8632286eaaebf2e04baecaff0ec22c52badc191078e0234311575986ea0f02babc1df07d552e6a5c9028aeab09b41244d358e3e1c8c69a57538e3e4fd2ba8c00d2b795d3e842974d89c615ea857c587215d5d2e5bb8b810d862df2894c4e322515d260698b6aae8f1c3468a5649ac920f9a4dbc9b7139e18bc4d957458cca198c7eb574386320c9c4fa5741add21ecab9fd3fd0c455cf639695b4ae7701d403c8620adf71ccc3d3963aa74f1de438287210f265bec9d3845308aa4f529d3d6fb0ef21c143908793140e575c4bc845f274d5bee38287792df63452a62c04329895ce626c91390bba00bc25a497184fa25c2b9bc79f0852457aae2c715044a5712b9ad1ab019d5cce17a8ff6ac47024cb11573188c611747d7572f872608faa91c0552a455cb69fe95b90f0e1f8c406572b8e323fd2af5c7fd0f990bce87c95eb05e55aee11996baa6cb4b249b2572983065202ae1c4232b855c9e47c860cab4b0cfc3c183a52b49459e3959166ae4b0f047ce57238812579a3a6c74d21395c8644686e8ae3f1e7484e571d8ea61f1a844c7a12111469e3d191a6ae37107c7bd55f18e1257c297cc3710b75228e21188a32e361d4c97c571ba13a1d3445151c5886a4712b8cc7050f8d11ee35f86b908f6572a8b3c43122ce08e48ae82eeae2f1e34993824704d60e0ab8ac34d05320fb29d4c0a1017d43be9fd8e06a19f1cbc87790cf11661d349d452d184d64b42b89c7eb2e233b0c0da8e52ae1f1ff49fe47279fc224042c28727215542263949088a4871f2c9218744adbb1c64ad4c7fd0fa549b62129164a35f101cb0f834724da46bc7ff96208eaf1d7c3ab875107ea569e21195a72dba56a43e34c1198222c52b86c78d008601041c355ff8f1a01fc021804100fa57fa5c2c3271709333e3d387330d6e333c35c4ba38c062e8a818c28f080e40c2b85ce511d8206d479057098c062be265fd709197d333666686031a095c263018cf6842f012c10b570787ea4baa9e9d3d308421e641a183af13c65c160d78468ae0716140cb8628a2b70fcc8b0915b2ca5433e90390cf21dd43d63cb90f4ae031bfc28d433381fe0be41995543838e550a8fcc3f5084647e2b7fc63316995bf63248b38adf71c843c9896d12d6259449588c91fc21d143d88459140d5be607c80f3055d5bde217842914f55bd60028afcade710a448956f1968e18ac5b05275885a49d2441c8830fbd30de6168435186d33563198cee8b9f33542e751f1a3e2173ab77c63316fd5bb639087de923f1e8448f44af895e4fcab75c0ab0ffd5a8eb5192068d53013402586a8adcb176430c4c0f8852303ab70c72d0fb14bb63c992ed21bd5b664b6892b2a39))))) (q (q (q (ReplayFast.packedGroup 6 0x10c0228f4d1d0e0d6c1718f9e84931c2c3c087c70a0e0b8200ec043008a279a00cc01921ba0c94535401980f6020410084fd0aee270400c801b01be437400e804300fe1564124852d1b3e368471f80cb13b20bac7a591751e7e0ce41738f4085d71c1c17482eb206a203c49c452d8a5a006c03d804100fe0ce41908e788a5b277400d807b00fe0d6c171833906423da2171c07d00fe0f22124c5590e0e01ec040820109fa15dc4ee8041008601143db878104921f1c17085071e9a0d7c74342e1808200fc0218de106be37c2124c5590e0e1cc4275807b0102080427e85771382006400d80df003a01fc4b6896511be24ac3a387430d820b8c2968d83093a203c35b82e10492390a171c5590e0e006c00e807f05c60b9c40782471b4927ae37f851e840308044e0c98d14da4374539801b13f627749a0896d125654743608043008a567c50e4201803608044e089f68403284410049c193ba1df44e0820121ba006c00e807f06420edc4fc934112d62324b0089f3048e27ac998849a93bf06e40e08e9e8403277486e801b00fa01ec03f833913be27e45358201077e286c1d284251eca111cad88a228403277c32390dd003627e44ec842b00f601fc19c807d14ce08040f8903d1e1927861ad8efe93bf27741ff87810f6e006c03d807f0672149c03e801d079227845bc89f5076e369c1238a1514be3d3c212823908ce277c45b858518f9278603f807d0792277400d807b067243744f089f7076e3dbc4f4c6470ffd27864ee934112de40144b6892b0e0a01fc03e83c907fe006c03d83390a4e4374020803f008a5474b2d84d1143245947b78e771ece37dc237842b0ffe140c0b9865f2261277686e801b0086011450589e914061c14392832113fa109450289e114321e648e793d513ce277200fc01b003a007c0408a0c85a7104c1694a5b88364472153cf751bfa0a9c7a14a57883a469a520c7cd146b1c642074a2b850a459a510c2392111284619089c0941b1ccc3d38643096a4fca4ffc3f32da1263686e898c939f1e3480649b386824bea4c6c98d139d267e02180452ba1265638d803f00860114b058522931b006c4c6899513660c844cf89b30e0a1c8401f8045219225e44958bb50e8d26a600d807b007e010c03f871b051e0ce416b499f935218f44cf49a9935228d4020803f008a16d4532804522da26cc390804314621de452b8a2a93670c944d9804314963ff451749e18ef21e0450249df8036007451d8a5b2d3a29a24d9c6331365271e35486d0907710a419391272bf11f7e3cf83f52b9d1a6689387de8b371c843a243579efa140c6fe43458e4242c2192c63514bd00d60249374803720ec53889c700361de4903896f200a25ac464889708021c343c982df006a0d5c50a83af085256b493589b7218a11a4269817b04c60c94367834512520124038435780fe01f41e3883b14e2271c00d8779240e25947f0829d0f8a1f5c03d8721064e57e43fb833b0fb63dbc5068a471481006e53889c71076010c022801b06ae277c9d386c10d321c4c2cd49df86ae27922cdc63d13bd0d5e38a89e110761f5c53887c50fee006c4e387790f261ee403e80410086011403f8699244e1b041e48a03076e3a0c3d88db91f423d1c1ab859a93c30a2c41d8a71138e1de401f8043008a1c84382871505ae513c18b83ef2e3225b449587450d821a6200dc9c714e2006c41d8043008a278452593a713cf1b04a06401b94e2006c41d8a110f1a1ddc5eb89e70e1e0a7495f87c712ca404431a8a212b8627fa00dca110f1a1da44f3829d21ba106414a801b003246eca2d83ea94232f5c5388635138e29c43bc89e7240e298441d89c70f260104022896b11921ebc3d885f1074616e43b9970d1421279e86e89c71076010c022959f0f161a74360871513ca4e9c4f34bd7946a010401f80451c722f5c5184e39946a20ec02180451c724374acf8a330d8228bc3bc872114571e4c02080450b6a5fe42f88a2b25861eba73fc3a9067e0d82708c0492351293e01f80451c223f3c2818fd8948f0d1caff4a358f16293a4dbc429075e119a41dc043107626dc5238ffd146938e6020803f008a2f5e2da8a658cd61472527c07d008201140408a4e948f437441d89b7148e29ca530c043008a295e360959e949f16d49d685ba948f18d4532499b9336148a1c0c415070129160f88f209433290450283a5143129061d783b713f928963b985ba936f010402285b5144a1cec03e803f0032007c04089b70b761dcc2e886210c8e19b4335851d2bfe13ec8b794892446103a4dbc041008a16d403e803f01021e1c4db86210cd614748b74a3f87ea42424dbc643136d289603e8041008a02042da8a25217a19b431085870b761e1c3ff4a258082011450fc7630ed616ea507c7eb1db1275e76c8e391d45266e278857a9077295c5128a571076006c00c81a89077295c03e801f010220ec4cd8a4f143e283c3118a451482275c3288449147e447432985f9148e12e45eb8a369483283c522807d00f606b45208197040207c476f4a0f941e01f400d86430c96058c51f89d7029e4fa4520499b93364374537863314c1266e4cd860313292f5e2508fd49077295c41d80ab21ba1ffa41dc7eb143e283c527807d0082010c03f8799075e0d0c20e83c71e8a39fc77490dd14a60fd4975877925d2) (ReplayFast.packedGroup 6 0x53828aac5d9229f073caf2514583aa445a89dc0e72c2a31f289bc4d70a7a557a899c5d50ca925ee4bd891325262bea894c75f07a52eee1408721064e5aac5dd5121ac6620a2889c28507ea1c941908705173222a44b68789221b1d4cb8c50dd8142030a86dc4e50af91abe3579024a197013c07d979ca19304fc0168230a18f0314063802724fd431638987c30e02428c14d927300650ab638482aca17300dc01d83270551407e0a790c7203d0b5638a828f080e587c11791af05a90ab601b803b0559424608a81bd0331415e1748ce2a09f20e400544b7849a093c0468031096d410e3d084a10e5213bc2c290cb0a55006600c9128a0670064a9150238032580a370c0190dc1311e00c8c46a03b0064b385001803240022b7c0190add406600c9136a01b0064aac4fd9803255920d3c019034d3f5600c92509f9f006480e4fc7803248427d0c01925ed163600c858c9f3f00648ff447f803211fa7b3c0192275253e00c894e9e9b00648904f4b803240ca27bc01909ed3d1e00c90b8866f006419b4f418032413a79fc01920ad326e00c904280670064019408f8032023a61bc1712f512fd648f8bf494db2adc18c8a9c887f38141518f48887330dc21f8439193524c64988a6d12a53a1e3e096ac9cf30c4ca4247678ed61dbc3b396cc9107220cb8c4e778032138c8894e43a29e07040dc8eaa9c7f05bc0a84e398a2a08aca4a422daa4e0224116917e9be305c42e18529225937863eb9674949701345254a1584b628526ecc0ef2ea136960c597ea842f00ec10b49e38f32278a1c0c559070136863e1913288f71be423d491f8e52247a005c16b0015367e089945693df04044f74d8389825f32175c34705d501fe27c807e9a931004ba3404389b2010a67cc0ff2f9d338e074957298fb039ca164c558f1a48ba1c1c78d07050e263c68388870b1e341c24c15838e49523b2c7650ece1d8c2d7837c97af10dc9eb4bb58efa5992254c4c709512aeeab59018872b00c41ca4a738f1a578a538c0ef297d125e1a0849694df1c248b14a6d8efa4f2a535c77d18f929a63c995d694cf10a4af04a6389ca5552530c03d294d297e029945894ab1e349ef40418032139c13b913a8017044409940078a06002c41080b3000e0044020463f8c7e164c9bd4a538d1a1ac48c34a4f858255f2525c0f72f85291e281880e94873c9c22d8f9286cb1c543c584991ffa0854112836518aa28f600c84990b160cdc85c80bb0a45268e3ce95a68c7319644da89bb0c7218b44d146399376196c2788a3d21b218e4317862b14a918e6521863914c528f632d804f00aa28ec03a805100f21ff43e687630ece1e1cb174a3b8de21bd42a94a39857e08c251bc17b02f21eca166c2b9059a28ce2a885490e0128c620a841907be0e1e3c68386945f17649254a2da28a5de2514c17b2f69289e0c1815f02ca17ac0934a23a22a250a50ec1010af5286e00c94d494335e045ad4a1585464c7c00782189423062cbf297ea941b00dcbde4a0b835e054a502c0e92f8d280e07497a493fb2dfc4fdcb250c6a2d824fcc3ff08022a5a251c82d11a2033c00884a293ef11cc260848893eb06248ef4813806e03cc40949f3899200f407b8179102127c601b80e7100927be29e80dc93cf0edc09c49e58b5a062c67c49dd8a9a4bfa4edd5a101820b2405045ff809a17fc2f994d893b31f0c1a38aba9383128497349a9810e4cca352c7970e46128436186a51237246c295499f80323f6c80e499581b21cf422191d2931b1de43bf8d48901f03bca6d4745899213447e3470b8e4624ac46f855923f914b646488970f320ea4498839b0d8258721c0c4eb0e4614aa1abc58b03450c9600c87712242436a175c78d080e0e0a171c2e11e5a116479042e188ca3762169c4cb0909092605181a883af075c8e5420180764a8206bc78d06960e22040c17102a501fe14b80d7015901f62b0855919c501ee78e8e370a523c6a022c01900a24552021c5dd227200bc25c4041807a140c26491dc807f191c25a401f8c961ffa00cc019008a489c00f801921ba0e0200fca470031006e212965e8033437400c801f0d82006c4cf8a328037007c360801b00f601fc19c8019138208044ee90dd131a01f40218045010200fc4f78a2f144e0c849a0870512da24acb2d855f145a567c51496eb0c860f24518861f182900fe00f86c1133d007e00d807b00fe0ce400c89dd21ba263403e8043003e28bc02089e52e860f245bc8ffd076e0924525401f803e006c03d807f067200644ee90dd131a01f40218321007e28cc7fe83c914de294c1db8249add63dba020c01b00f601fc19c90dd13520b4a01fd6d92681007e00d80190402277486e89f913ea27c44f787810e464fd44ed89a90826265200ec6f10fe5006600e8201003600644f88a3b0e4a437451e870b13ba2634021804526820c844b6892b0e8e1d142b086c1147202acacf8a36803b006c03d803f008a01fc00e801f06720d5a00fc201003228ec00e8561147201ec04084fd0aee270403f8741149e007c36a401d8402006451d801b13e20c8403d801b00fe0ce4100807b010213f42bb8f868033006400d89f50e46277486e89f90f02156400e953913b5007600d801913ea156439190dd13f21c2c03d8081040213f42bb89dd008209244b6892b003a1d0a020c9dd0082)) (q (ReplayFast.packedGroup 6 0x12d423e85ba986f012461b56379da606d472f563381264b9ab17c17702d63a9a732c16d02f6399279ecf3d08c63ee2b0ac04d2f81584e2d294c8ac170c14993513b836a44eab01c1070af957fe0c28162abdf17a40b34ea98b7611d47ec4e739ce600d475455e98c5e2d92af1c6210c4616fc2c992ab92b24aac99655e1830a1882aebc03d23b957460c780fd0405573e1c8941eab8713f42c994e4ab4f13242399174ab4b16fc418c5292a3e20c46c1557d81e6201440a8827104253442ab80b29edb07343754f578b5a512a1b8c78d06e21dd27a8c2c10ddd3d3e7a88f4f04c609547ab4f4f9ea23d3c12c8f6c9ea3095c13282611ea155ce7ac82551edd4d669ac89f6a65f4cbc8148713014155962f18766a4b30614819501f85f209a41234e2fa4b200ca3d9c79d203d0ece3d585ee873b0ecc1ce81710f652e3e2768b8e9c473a4c76c81b51c5d387671181bf036606f470e4e2393ae06c40d78e22801f0b9c00753078606485297cca7903e22b72973d613016147ce3e6871906753f360dd94529c133f3428285011c113f367e685071c1d46460ea87f2a2b7392c2948f82887f07540fe42a784ba09847a140078992001a150c2a7054210fa3dacd110f69369e0028b7c8f6b2be43da8b4506da180c5bc47b58f6a0db457c91950fea1d845bc4d27875e456a3dac7b506d932a63b08afe8f6b2be45558b6916f200143cc8b7d075e45848ad88a7151a23bc46486510ca62d4c5af8b350bf24b9c4e087b5093a2dc436086b6928b1ef414287252bde596a3bdcda72bdd1c3e3b08b8086db0d1c58783470ef62c045748b11075e1c3c585879925f22c4c3b88d1115362514693836d16092516193895b12a6257c4958fe1200a573484f96571606595458a436d868e2ba458883af0f324be458987730ed24f741b7836d0b6e42642f893068ef70d1c5748b11075e1c3c58592f916261dc43b987690e2e34447fa8a9b07de0c9c23388b71192349c9b58b048e1f0d1c58892f916262ba43b88769161e1dec58a91910fea2c042b1864715362c0c3918559075e1c3c1938945200a5b6c233477b868e2c3c58892f916262ba43b88769140e25dc46483af0e225594582877b195256b4b008b070d822c3484c91f306da566aab2cd111fbe2a6c1f7883aaabf0ebc41d52f9868e5b7caaf87730ed23ff424c92f8aabf0d1c58083472a4b18d458453cd891a00ca179c23909420bca3b8c347279a2ba4a928429162a192c5848b0b0c5e2c4c3b8862b16091dc69e683472a4a2ba42148b151612194c58184ef161e192c585855f0ca22c1c588862d0d4a2c0458687112b720db43b855558c5e2bcaa93c41d15f54f36a9395252aaa10749e655558eda5494a9395592ab6192c3ff841d2aaa2bd4579836d0c5a56e45755559883a107c55a438b89b60e2c61f53cd95de192c57a862b15e51dc6b7d873306921da434e877123de56ca3b8c34906961dc43b48f47279a1c0414b8fd8aaab192c5798af50c5a3ff4575554995da2bd457c8af115e62bdc2af9042957318b455c5527883a108c57f4437aa4e10dc2198ab4aa4f29dc2188a7aaa4b5494210841d14f554961a38a7d084e2ba291dc36b20953f9e1fd82810e1a5c741e84901832e2404808923b1fcd548e7a390a2a9c7102c85454e1831a042c50d54d98516535638a8700a9931e34b5254bf8c5a54a2a53c737244550ee2c386110b7143e608e92a685e7032c39890f905e62264376943a8c1705c42e1860a8033013c00c549582de04441ac8136a90b09bc15f833a843f002c41c882310ca087c10e80672edd414628084c901e6159c47388e5118644f482894b2a8b7082c1185151822a133cbcf96e922a151663b487730b65515e23994c8a68f099401c8175268d513e294926310621292a22c0a301520c4262cc0fd03a651bc2a68c58a85b145408384dd030e5684a22822b011d4fa608384dd29c5450e0bd9142a7bf04040278191143515de08684e50aed4f5e09195e8a797063c30d49a386820fc43c089a2a75b447c2348ed582da05ec2e54e2b9c563b540da8e8ea6f71e9457f52618b021e949304d018e7a340297ec02925f90846108824aa6eb022c09f8846a6e7199c77c536781fe023a9aaca8926672c2c0cb8b5aa63f3c847d486671f4d4bf60138350a5f7014c136808e9a0303648df4ce58ac2155c59a4cd996d22c7c2ac8b3080fb01f46728d0080fb01f466c855f19ad3bf67738ef90e823bf297bc79f07354bae017803106a14b0e04680890c3537ce1818df30e0147063c683470812470295fc7932be54a860fe8ed8a4ff4d5494c5255829e278a928c5832b4948c607180e1005202141234bff97fe2252917c7f527f94716aa491c49293109c19f87bb0b0a053c4a4889525110f9e1a7819d07cd48463bd9740a3ff0ea43cc87b289ff1c84140832708460fcc3ed8bbb25fa24e427f48a388020a0445151fd811648c284dc27304f20e1a387c70f2135211e42385b69ff3108c84e8ff92531477e3078b6aa2230a2c88851d387060d2412351af814254928d4c03701e2439a8a8c1710c16454404051a781e6536a8c3c1bf2ff945d6a6f850326e545be08a81bb03350f56140890b11520f5261ec327063230f28b6c12f0b6d459e01c817301ea2012007c25526ce20ac066800d001e58da8b1c18b0b5a) (q (ReplayFast.packedGroup 6 0x28cc5154e018f0e52bc89581a52f8e1afc2a68a2b93ae1a5e53f8a870c5a2a2227bc7870e323fd439c87c10d1e48ac27c9470859b39e415c86530ffe1e1c3e087e3295e44ac0d287191fea34443f5867b0b260a7416682b51466376c4eb8a8f14f2601470042cd9cf21ffc15c867b0ca61e1c3e087e3295e1c647fa83ef225606943f587390b265ffc34b808900ea0894166922b09ee275c938854527da39bc35b8a2b1e9e3e6aaeec4f12bb9601653f856115113e3e5438a891e0718bc548467b8cf64d82724ccd91e063922792cf8f1e3a3ca42298f24aa6f02ec05e9536b00702741ab5801ac92104a15cc2b90cda0f343ff57ff8e96188426f8d32a657062c090932b14215ff622381a2aff3027408e81a8acff2a1c54896398c6a29fa929d53701810ae63e0866d0fc60ae42d7818b236234443ff42b98cda0c4c3f387c105720b4416580a11ffa030215cc66d06265d343f387e32fd61e1c895871922f65fe4bfd82b923d6188423e80890d6e1afcb1c92530d1e5f1ab1cc2b90fc61f9cbf5878723d611f435f866d0c42064489587192ff65fe4189917b1a225d343f58593053a0afcbe582f91ffa275c6ed967f151e29e466c8e01876e380215cc7e30fce5fac3c3912b0e325fecbfc866d062645ec3e08755234642648cb82b90e02195c88dd11b2cfd494e38c87870fce1f0428e85bb0b12195cb3f92530e3258e416b92230522037abfdc7c11af15fe63c387e30f8206149ca4cd999b233942af8b16afd719b43ff57c78e2a444416b4f4f8e823abcbe38ba0945729dc53e8a8b145629ea737cf4f1cdd494e15c92530e015f9626c84baa4570ae491557cf8b561472be6c18b23615f2e94b858f0c415f1e3618b9e994f0e9465356d788ca11747cb55898e36148223bc6150c2e1f04b3a82bf058e0ad413b90e11e5e0cc4380878b1ffa4894ac496d708ed5f0e05380e2af8321640fb57bdaace11dcbde4d358e4234d2167c78b270d0aee16782baac731bd4b1c57bd8b1216ea7e2c4251ec91206019833709013eae26684c71f893e3e7d58f9708ae3e3abdbc18529015c0621581f11e1939b60ba938093c339b44f08f08a73b1c149ce965cad3b05ccbdb565d8f025c62afec26f2bfa0cd2872c4e721c93a368d184e71d19595638895faa8e31e2c61f82250b765bec19b4fd18cee39e2737cddd1cdd37aea3897f301b937766ee8dea9f973f442608fca9f57116c2308faaa963175418990449d6b19b473c864d0ae53a3e74781b3035e3ad2747cee3036e3a3aa18cf091e1a3a7c71a8e6d07220704a294f9b88ba11947cd4de7a3d6379a8dfd34d125d441e7ed91069bbb03d46ee4deb9bba03e40788dea9337138c2dd94b11335441e18991070c4146361f187749ebf138c4cd4f55a8622daa782c4d923193af60db8ebc9d5f3abc7cb8ec507263d7a757cf051d7a0e3c7574f0587220e5c7aa4e1b87220e5c78249d79c36275a512c76914493dc637b97009e6f34cc9ff4f2f93521e9c39986bf0f1611f2781cf711f1e118c7b44b8586422e12746c6d504e65972724cf0f1e3a117c792474581ee07dc42c885b102a292c3a24e2981ea392270ec73b237d275e4eb8e1d1c5207047464e9d871e3a72739d69d1c9139be7818e731e5e3a9473796551e6d5ed612d82611e0139ce3a08e72ad3b03e4b4e567584ee59d28eec7eb1e313cce01e88151042141ca59801123b939ce73984c31e65388e07b84d11c4600d441a94a31d1d3dc623084651ee15ea601d84cd282d542e07b950aaf4b014c134808eaedf39340db8e20aea3392c77381bb1d715d1ea408ee6ae873c5472581b51d715d0678a81af1d7137eebe58dfa9c87390c72a8f2d036a3b2ab6dc1d90bdd499e28194df10423c4e461848a9c2b1bdc149828b24cd384e7098e149de303cc0738e5a9d2f3a5c0db8ef09e0739b47818f1304b25b6a96ac0f725a945d62649174ab9f1324244536784d60f1a707ce0f2eee396a84dce3d1bde024c84d4ead809e4d9a523cee71bfa291c7be4e238072134401a97711d59385e029808e9c27385c0d881af1c25385e73181bb1c2d386e70e8e23037206dc70d4df9822a573a6f3c47d0d6d37766ee80ef01ee37e26eecde701e63c3a6edcddd2e8203cc0768ddaae8337ac0738e3a9bbb03bc07b80e91bb95c767b4845b1eed5c3676f8e3d03763aaa766ce9b1d9e389cbd68eccad5b138c78a8e7d1c9637f475c800b036a20e4af188232d5a47f2b6dcf0f1e263a7c2688034adb3396c0da8ecea27705b489d420b8f1a0e1c3ba83370412082c18752db809e03ec04752d581d2396a724d2db25aa3922b68c52723dd4f2633193c8ac6758cc7a156ad89fa54a2b19d46d1ea51d2e27386208e931d2c36b8748a5cf19947c350a78e0a1de48534a059e2a3e1c3328e4b1e2a39f45028ee697b70c9c1908bdaa13737bc73a92e71d55266e4cd857c9d031bcc37e85209c9f1e3484d90390da938067408e011c9e58cc75e56ab862e58ec3f04ef99df23ce40d78eceac77118c22f8f20ac5f5bec11383369cd31db4b1d84911fb1029602780a504160cda730c1732c5d385670a8e69036a3982b52c29723120c3ab4ec0eb1c7559d636a96fb011d3f4e2618fd2ace3015426a808eaccb06d474a565f83625342985d30b29a105560888154acab131c01a447da3de) (ReplayFast.packedGroup 6 0x3be475a87411da511de0528477031613dc2d5922b28ce45fc2a38563067516ae2d584770b4e16bc700866f0c8e3a2caf280a50f8217c41ee8a2b0fde211e4238edf1d5606f479645ab89ee11dc745818b0c424354782973b2bca16bc37d80a50f82441cbe582c70e761f3432b85ab1cde1fbc4eb82cc9d1713dc23b864b03161d2c2d785ad2092441a27bc0a522ae13da744c5af145513de23b818b09ee139c30f85ad0b5e169c2738e010daa09cc3e08a2b0fde4fbc91286f71d1913de05286fb1a6619bc23b864b2bca1f042a3967f0b5e13dc3f78a2a9c9f455cbbe4d339a665df2423c8471dea06dc74d48478366479a2d5c73906261f0488382c71d1111f62d58e7c88ef02948ab8547014a455c72786150c2e192c323847d249611dca32908b05fa3ab41978e8c88ef029423e88471c9e192c323967f13ae1fbc3f88ea5057e11dc1674e898a925cca727d36d0626029423e977d0f0e47ca423c66f108e1cecbe5447d88fa151c699c0a522ad11f6052915708f9211e3378a6d0626137c50f91912ccd11f637d847d0ec61db43b587a70fde211c536977d0c8e192c92580a50be20f7427b8e4f300113de27b8e4894db19bc9ab46fb89c619ac8fe86208b573a2c3a08e888b4b06c472a447daefa1854335866f0c96191c052924b0df61fc423e92ff1d3e59fa23ec0a52cfe11f420a8ec9079642f42d28a6c88fb029474f93070b561e3423e8d330d7e1adc136822f2f8d34ce3c6881721ca489434382d68b57029474f87c1082642f41ec923101c216ac7978d328df702942f887f3223a1bc437d873b1fbe3a3497f8e8e9fbf275c1ee4e8f8be20b5c8728efd1c920f740d981b109ee24fc72a43dd95020f745438a8520862a2a27bcefd1d1e13dc0d987411f7d3c0e73e85a31ef93a7eb868e9f1c6606d474d4ef389c615f276dc73b24453a7e0d881af1c4d38ae7158e9f036206bc70f4e9f9c6a06ec74f4a6d9d6a38245364ea5866a42f420a4e3b9d4a38ec0dd8eda9d93106490c84149d6b5d047734ea9a2ba4232746c3e9082939268208f1484173c0c54340a584164cac05286472ae1082e05286470416062c3a585af0f821f8c7244e6f8aa639bc50849e9a4325f32105c0a50c8e082c30c499b951216463178a868417082c052918b0fc616443c387390f8204ac0d187112ad516464f480a489ef13dc77981af1d910ad67948ea5037a3b6a105c0a50c8e082c99587fe8417082c05285350c8e1ce415a87c10ffe0c4c75a87870e2e1c0490684991335082e052864726da4d3c05286470ffe462c92582b5220e0c4c3f187eb0e721f042c887550e224674746820b0a9a28cc18086be9d1b07f47fb89d7300a3d3a2c8c0a50c8e1ffc8c5924b056a441c18985930fc61fac39c87c126f2082c2a686b727ba15243ff87cb1b423a34207420b8f0e0c441858591212a1bfc14b829300a63f7c2079583066e3aa410553798c8e1ffc3f587390f824de43888ff6a6f307f44eb8a7715123d3c190866528614cae3fa8618a317194c052518989e2462a8bdc9d715162a145418a812a762a3a007c16f001d446e04e80c293d71bdc4f54fd189ea55127afc6652c7d3d3e9f296d72e39029605298089cd33ff47af90d88cf70d1c9d740a58cda029415a87eb0cae0c4c81480272a7a521c8bd95ff03d1029eb048a7a814b19b432b866d014a029c189974d0f821ffc38b851d0a42137c24684f50c4201d47ec8f4e814b19b4052867a9c9316b4995959e8cf74db47e882b50cf6441c9a78e48814b029c3c680a506de169c3e08de78fc61dd2052c66d014a4f743ff40a58fce1f8c05393610f1a1ffc3e584092ff6379c3aa874b030a1f9c3f5878d0f8207a473485bb26f202948c4962e9cd31fac0f487e70fc61f0488d85ab2fe639a26f3c78d0f82379c746c78d1d1a584c84c40a7814e16bc3e087e32f993d7e9ff847a814f029c15a87c12fd61fd4adc87170626103c7af974d09be148431080751e9a3d3e3f197ce9e172a445478a7b2e0e29f2053c66d014d0f76540855914fd0b365488a890c7629fa053c31322f60b343f58fd11e9e1ffc3c3831322f61f9c3f187eb056a1f0420787cb2ace137c2d5862107be0f740c287011e16029c88d80dc9e170ad420787e30ffe1e1c3e087eb0fce0c4c8bd87cb2ace16ac1a683dd23de441c785875506224fcaab3ca250b76162432b95672e2a0fb4b69829b066d559e1f095670e013c2e15a87ff0fc64db43e085ab23ea426222cc4591e15602e4fc8aaf07fa2b92bc0c32714e94f367a393cd090138be9fc83e71c5d5df6bc0977d16b55ff63e0812b2ffa35e2007c393001d60263368618856b19b415a580783164c827d5c7451f565432915c08d24555ffe03c80750c3d51c627386d52457022430f507d81562a0a829c58f252e187a15ac2b50c31403622e84651bfd3d7e7af851c9f370b1c83e4f4f99b23c9274cc3ff162539e68518412856b19b415a4e6fa01a5f32515ca2b142138063e087a7207228ae1b797cc857309dc75642b585720ad418987390f821ffc3c387191fea028415e9053018113de0d981b71d310ad615c87e30f821ffc3c38d110e320b34be682b509e2126429142cd832250fc31042b58572194c3ff87870f821f8ca57912b034a1c647fa87eb0cf61ce416684e70eaa1b4c27b8e01056a)))) (q (q (ReplayFast.packedGroup 6 0x139cbff855304860694345933e8577030c06294710f4e1ccc052911d0c32191ca33812d07ba02743e0911b05760adca6a84fb08f600c483842bb81860314a77812d014a118ca38911d245a139c5368e8e84871c543d38733013a1f04347868d044a0aec09581ab006611fc82e844507290316052812d0186118c1ee80c51c3a1e9c12192a6891f516c380447d8e362aea121c7c10f1604aa062c12d07ba027406280c3025a0f74052824288c7077c325911d0ea9090e04e93171352447439987a70f161c54bfe40c3825a0f74061824328ce54f2121c0a508c6164c061866b0cde197c09683dd013a52d49fd847c8187030c231866b0cde123c09683dd296a02940d294e3232e090c345d3d112d2414a121c24321a9030e231866b0cde197c09683dd013a52d434586ef01860294a33859308fb38a4724847d0486532c767468b825a0f7449a87c1025a0f7423186470d161fc404e878b2f7a4c22345c12d07ba1a2c49ad467262d1a2e09683dd013a03142318617014a19bc1ee82cf102e0b2c160822b07925aac74545538e3641640d244638c32465c231448f8c9618648cb864b08c704b4189931707bb04b405283dd08c6123c70e911d1c3a561c0ee851d0aa624d41f1868b2071123e09684632b0e0f749ae87c103ba4dfc28e84df232e123ca3393852331154e70e87a70e661f0428e87130d1606aa23bc4df0a39118e1ee812d014a1f0423b866b26ba14742318e1d0d161a1c2a9911c88c711dc5fa812d0cd60f7428e84df014a06945f994b5232e455c30f819117ee0f6c222905308c52fde72190d48aa71e9cab597fc88ef029409683dd0c322fd49238bf7034a42d42a984e30c4206449fe8bf3296a3e3c72183db088a5f2c23b45538e721f042a99659223a1e9c1f197ce97ef195c5fac3dd0c961864052812d03be41221eec3dd025a34cc32581a497e70724337923e97e33ae40db8f7a87bb34cc337864b0c8e1bec09694b50be2572485a94cf17e60f6c22295b3236a070c1ee8ddb014a0c84ba19581066a414c5f8829d0b26426a5f9cd330c9604b4ae4866f0c8e52d405285f1223a2fcc72183dc97e74474ac297b9236a021439d829528211f863f7918c84873924b1b97430e82090a231ce490fc2118c7974bf19df25c2a5c3cb8717ee2fc45fa8bf29c4703a40778dde892b116c7bd44778fc258ecba1443d833e0d3401942f3887a0bca121d6d91e7104b623b812d0c8e192c337866b048612543f787c11b4a02949fe85ad0b5e169c28e92ff0f82579405297cd24323a7c2f88f0a8e8b1d14a868fab1f95125609682430cd611dc052911d1c3a062c711861f09be4b843f987630929388e8cb8e1d89ce51c436a82731ff928165478a8314f6180c53e449ba23a3872121c243025a191c3258e7925fe19bc24d924b014a3a7a24dc0a522ae4352121ce230fde39e4096866b0cde192c3238477014a17c430b861524964bfc74f93fd0b264bfc5478a91150a2a043bc91d7151612641218a0520420414bd2849a8487261cbc08321017a54dc53b808f048611ea711c12d0c8e192c73c92ff0cd619bc23b924b014a44748bd80a50932388a7e8c2c51d4939e60528477025a19ac28e84df0c8e192c73c91571fa2519c06e861f030a04b4337864b014a3a7c86a5107a4de2a6c2008b12a1ab2a4479eca870c662a0a73cc4990a3904b609686189cdf1c6c15e87009c2713c4ac14e019e7a3e2a512cf1508b63dba28fd7870b5a1472096c4770a3e195c39c87c121aa1fbcb9d812d03165e1c2d685af1e0a39bc9c9851c825b5cec18984770a3e195c27887390f82462c27194b10c42061470094130a2e28948bf858b0259380623b851f0cae1f04883918b09c611dc28f86570a8248fc31081851c020d4c0c880a52d5a3ffcbc0970b08ca5c32700c4770a3e195c3e091072316138c3108191030a11dc28f86570a8248fc2788739014a4ff473c91911c263804b85970d06b24be28c8ca7915220ffc3f04e799cf210628c5d18b08ee147c32b84f10e7202949b691910aa60c4c92c923f1d3e147c23b80a527fa3e3a8c8c7c12725441ebe59391220d462e28f84770cae13c424c9640a2ff4da4050920d051a1202711d2e1143e1fca28fc51f21aa1124be5451f88ee147c0c585af2315147e052930522fe0c4c32984770b261f0486a87ef0fe207540f284491c4647ac24c8ffd0e264c9c35f847b096a147c15d92c09c474db43aa824d1c450b6638d82d8a3171d2c24a8620a2ff029423b93fd21aa111c20a8fff0825435623b80a5209344743aa91969da705b40bc8ec09d9f3b4c75c87411d9d3cf67a986a11f0539ce3a08fc285af0a3416b4a098de22822714ce291ce5388e72490491e7a3e2c73e8f5302e609647114f3d8e823cf2758c10b02064d7271dc39707263e72718cecb1d620e3c7604e259c7638940d896649c4b38c40d78e249eb7095c7ad50499e723ed42318f86a0830e949e15021820a59d2797ce491ede11847ba4e8b9ede3dd42298f7a9c03394c76184f783763bb223bc477014a40842a38e8b0df611dc05294891c02191c33786172cfe13dc9259443108e3cbc7efc2fd21153cbeb85970d1df31184b8944f7814a13dc9cd8e8fad561f8478a84611edd13de052924b09ed3a2e3258e0188ee02942d5d4892ef913de7248efd035e) (q (ReplayFast.packedGroup 6 0xd9c90795710ffe184c30886510dfa013c07f946503ce5ee47568e8d065e1af4163873e8dfb175c1b3920f2ae20c6c5008de31c525df42c3935d1a3a1e3490c8415058e562437e8d7894030d9c6ed8a012ef9376e162976d08861052500c4fd03be17542eb85d906ce483cab887ff063616fc7408e892f9e03141ec8a009457013c7ef9465233628aa39fcd9b0e7e563268ed7e708260f7c2eb97ce9457422c1988e8c94171cecbb6935c8b57063c88b40c59d3e376c50580c51c3a28ac40e81f70b5637aa686cef31a3a157c6864de3a7a24d247144dbd9f4e116c7df45ab9c1e02e4261855f1bc637945208dde86370d9c2718a5126e213c42d5864d06361ff4271973e86373f6c18d92968b5717641b384e314a20fbc2d5864d0ff636f49d5869d1ba7390c37d45ab86ce138c528810d1d7a43049b895710b56465a6dec36709c6193c5284d9b834e366c6e98dbc9de7158468e4ecda2fa0b941748e449d37210c4ac4e758986513a735ce6b1cea06f40df8e269ceb38cc0e08e9a9cd7395476581bb1de938760628827107e3b340a98959022a39aa705c1011de537ce23984c1094d37ae77b94db1c151256a6494ba85c30b8424a4a2b90aa215c41f913d1bd654a45158e269bd7378c4ac8de4892b12547b74d339196129a505ce751bde3b7c5058eaa9483256425188449457215442b883f227a52a40a94a0b92b244d4a6d46f3822a282a1e9c33d06da1dc41e9469d8a82317234ac123254d0d9e34e8a410d2a0d9c37985ad0b5e3872379d57127fa5a2c95d469daefa0d9c8ab469586ce455cbbe8a4109c6062c31185af0b5a28ac2b686f30a2e1a5434e92fb21811bce2d686f294572904271818b0c4616b49b786f38de628aa520ca410b0e0d9c8ab8df294830d9c6994a2b8bae3a221b3c7fd0f521f041b381fd1dfe28ac2c38e89284619345368cd90ffe29047a74bf783fa2fdc3ff8d090f9637aa515c7fd0f5228ac1b381fd17ee1ffc3e587eb0c9a17446848deba10a1f04b7287e71bd6275a515cef90b0e1ff43d487c106ce2fdc5158a6d0d2d3c065478a9314fa001453d4eff9dfe161c3fe8bf70f821ea4515864d14da15ca77fd4292e9d3be61b38bf2800f03cc00348838e42220a70fc4c31c3d34c60b98d30887b067421e4ebd84d242ca305c4c50c1513fe38384fe93eb047c4fa4a0b82da282a642c705190927c602389f09d17094c9874e79885a433a292c16b0a491bbe08186ee82ab05ac0aa4e73830e5e32732c1731cc9142e383850a97331c945cc4e6f87c63e7a736c7852485000e0b880029c8f1f0cb964a0d81de283271ac2772fed387e079913e9a6303bcb114d1d9a62156468e4d939d7a3e5a6c6cf01054637a24efce4713be387c0db8e349a3739cc7df4d09901a069255dc0a115752fce541851b950e18ac54443678a365d6428d8bf30b0e342428d81ad07820d4c3c683670b7e17648328d8d110a364a684cbf70ffa3a1c1b383c097e75d6c28dcd0917e6346c2eb8d091cda16bc2d6851b2efa1efc5154df394da5df268dc6110c9e4dba5f9cbf32efa39b468d85af0f7e37ca68dcbf31a1e39b43df8c3d8bae36925f9cbf31cda062c28e84df0b5a188a5f9ce6f17e639b461e87ff2ade16bc68d8df28de71bcc37e8522987b138c3df956d0b5e4ff461e8a2a9cdb34245fa8e6d1c9d39be32785729cdb161c5364e67955a2a6c0028a989c93042c2bd4e298bb207a270ec5d70a3537ce2eb8a2a9a67455cab84d09aae22fd48ab4cd39ef63ae41c88f6e944b0b8c5128f7a896f1ac425b4c5d82025d3261ec7a90ff92fde3e487fe901b1f0c4064bf58ca21ff25f9c64f2e9d2f6604c916e976338f49868dee970f03cc94d4abb9cde40a2536c78b273110e6bda8eff04ba3c22218c43914da34242188cd294db10e462e4a65af322752520c78703221c44a3583c69477427c852859a8da71b4c83c49698de21bdc186422b84560b3a49ac75514ed1fc6190832717b10cc6198832f011d1d565478a7917d229f237dca9115262a3c38296768a3728ac37986fd0a351bd69cf87468ddf50bc9c5469d89ce30fa345c10b0cf25d322d5c4e721c1169e112869c8a3f2cac59c8633165d11f607680f91c9511de38c908288c703bc05943dd9be63fda1c4c0f101e63e1a1c2c0351cda3b02178c2f103220e12178c385239a0e2215dc12d0f0e104a096ca41082503160b9816d1ccd030e8ae82f0814b1f0409680c3023a029415d809d018a4c940c5811d027e0274189978724a654f497086f508fa586cb5e42bb814a030c0c582bb0c3e567423b42bb8b5a299428f40a5825a030c08e80a5013a4c5c18980c58c96068a052c12d0186062c99086fb025a030c08e818b014a191c78292a50ca61ce408e87c1147655ac0d140a5825a030c08e92a5018616bc2d686fb025a52d405280c50fda1e9c3f797e505761b04273846321c243949a896cb14da3d3c9128e09170e390c61e915b17610aee06287ef0eda030c096811d05760f7498a97d687bb029432585aa8577030c2d785ad025a04740c5813f06fe1a6a062c12d0186169c15d864b018a0e5690c81a48577030c2d6812d031602943a5865703be1fcc37891a484875c4479340c581864e8c09640c3825a1f041ee94cd014a04b406183dd018a519c15d953d08c651c488e922d0e66) (ReplayFast.packedGroup 6 0x2db25c6c3650f4e1ccc5988b690e462c2c3de8b4f1f1e2d6c2c284ef1a6e2dac3cb8b8d15ea0d0cb0483af083a2a9ca538d1108f62b741e082330efa49e25c6cb690f7a2b0c142832117d2107c56e8d11154e0cd4b368b8d1b563de445c96512be134deb5b83649a5f107c8894c57a19216d2613c77d10fd28ae3608d7a86ef443c3a98376943324f48c0452d867e14b24d1c4472d6d259e3898d2e926b15fc8b683628e4f0e9493643658b560d9469b836516de16ac3ea8da7154d0d965ad836512ce0d1c5b78b4f0f3a24d455389a312ca3f843939699032a57dc56149a396da35245b5496796da2d3c5b78b0b126a259c553493586ca2db45ad86330c6a2d047ff8b1e86cb2db45b78b4f0f3a2b7450c89a31e960d945538b6d15ba1e0420c93c11586309c9a143658f022dbc5a7879d137624d457a833f16b61f7431a863312ee2c7c5a0888d06c928665b68add16de2d3c0ca8b5b14322a9c5158ffa94332d3c4d18a190e362db456e878116de1e745b48c570e0a5a1c4b950498c6a2d6a810c58924653fde1d296929a5f12643c595fa91c703b447192d698af34bc62b8fe789e236827e8c40b2db91c2e383870a85b70d0c16d92f69f971b0c8534fbd9ffe5df27c7cf8f014a2da27d5d2ef15e93e7e4048d489f1f152430c8b6b0be22dbc5a78b6916da1e4c39087790e0a16aca8d8f4b032a2d6c39392f312a6571a7a5d6872c3e59ca4f4c7c313d1315e3908c569e73290c7d74e958ee63a52694ca67074a4d4a007c0eb001d34863c392829a37346c7bd45fd9a4217f46944f2f83624c32794ce651cc239c2753c25704c23d4a711ce2301ce38f2158c4db05624bea5d0c3b7074a2e8274acfc707d902b614d80ac9a47348c2fc8d20845708acb3842b59d2a0ad274bce971dba3cac0de8ea69dbf4dcc76f445988b238da791c4dd24113c5e04a80991bbd3b8678b845d08b63b8278bcee308ca3ba2787c4e125f53c2eb5383731e5611947bc4f0993de00aca8b4eef821a436a763c1132a6a58320dfcedf1c7a06fc79644599dae06fc78c445388a63c8c22c8f169d8b5cc47ba84571ef53a5674a81b3035e3b1274aceef036e3a52559cbd91566524a71fc3911c7d3a5e7638e969dff024c9854ef9866e48cc0194ef78222306a2d3c7150b4d16ae2d58b6a9de717cc5aa4ec99d922d1a75ec1711d793b262fc8b3c9d13041c74495a09d7f2ab42fc8aa29d7b05f47504ea582f205b475f4e89a41a4ce2740d3ff28b656da714c76b0b6516ee66c85ba9c3b5e8c5aa4deba79237ac7874e0f8f3a38363cf8af09bdb1c143848aae9bd719847884de395c22dec1fc8b0e9a1b041c98b45579a1a155a638cbef080631c26decdbd0cc2198c7944ddb9c1a19946f64dd382de3a9a6decfbd0cca3caa187c245061d332e3018cca8baf2c4c2eb8b7e8f631e4c85087b08af31c842bc86289b4f2da456e95d515e9366e3158ada9aeb2a845778ad72baa2d126b9d5d315ad35a6aea8a7a9abf10b42158a929a6f47040ef954c8ff34f743fc4d1f86820fc4b3e4d1da5be577a646c77f2e312fde6868d7291471c3445149678846259c4ba88a510123f9a22ac28d0065114e5fb845508a63c225fbd3e308be3c32505d7451e76198479c47f997ee1fe450595712efa484c3fd8c8d0cb22a9c5b493db088624d47d74c8d9e4e1c6c1478fb702f613f43e186590caa28cc29390bf1ca614fc2a580e91f6a4d747d9912d0176170c7a58ec303b20faa5fbc7f914162db420083ff154e0b5456e47f98ff2282c64686590c5e10041ff8aa517ee2b6a646ca0b2efa1fec32a865909e255c45bd8c8d15ca0ff455790a31a0714fc8ce4c8d8796420455b832117ee0cd478a86631f112fdeb0f81df2c35282e5058bf72fc1317e484862897ef282c3fc8a3f2ae25df47ff926e8ff31fe45f9cfb714bf198c7934a2b8e4e2592505d6b316da2c2c5b5877911072dbc211888316d128061fa8b0a93472dac60989a31abe340c6468d691aea1e5c2c2877d0682108cb4449a3969e2b7458589a316dd221e4438b78926b5a845b74887961e369c57c473f81764f3237ecad30c5a2b6a37dcb250d7b18b45b045d7adea2e0a2ddcce5164516ae5b78af5000a2c2a2abcd1f0aae34da24ac7132bf50d463c984230682221c7f442d786a2125416b43679d2238b40da8ed686630ebc1db8c5e8637107c3c440c5818a19342d540c5818a1efc18d83670ba217642eb85ab0ca21af430886130f0e3a242dd90651a12483c1988cd922ae1f2c3f386971c4a03fc8c1955686631efc246871727fa282c3f593a926fe148452f84f51e9a3f6487d840f13ae0cc449a46bd818a175c2d586510ba2455c3f58bf717e516ae06285498ffa455a166c62b15050b1e6de8f38818b0d9c06282c70b5655c430885870c261ffc35e86fb009e175c2a88549059a0cc476446fb8d7a03143ff864d06ce0b1c2d583ef0bb2374a35ec0c50c9a0d9c16392cf018a1ffc3268367058e16ac1f785d9245a3a7c37d42cd81fe013c2c783351b363e6a163c64f018b0d9cab886110c260b1c51582c70bae17641b3920f0ffe0c6c0628e430ffe0b3432d87f31fa24d72062c2c7245a0b1c2ec8367241e1ffc74f82cd2ae21ffc2ec8367241e0b1c2ea85d7063616fc27e865b0f823a947e88e89053a0312163c5d50bae))) (q (ReplayFast.packedGroup 6 0x2c02907cb79155a2becaea8ae2a24f1e7c53d4dd9953a2b4caea8aea9ab3449c5034699864e1a623e9c40b0fa534ee9908c548fa71c643e94acb95962afc55b93bb156a4bbc5604cf3951e32d654285c114f52af655e8ab70c062ad2622cb5106ee2bc25e1cb5515e22cf43018b0697472ebc5e98ba3178531066ec88f69867483c5a34c21996a33ca5dccd3b1ab234f25dbd1f315f12ea66198c451842180c6204b9b97522ee45db860317354a0e23984a6a1fb1f6487e879d16a149e621693b6a4df2bac0028b24a4db1e4c3cf8afaa4cf5ee4512525b89de1a92710ce2107d9496648a952c986b30d45bc45cf8ebe173a921c1b91d751f863e087e09c5f4fe4717523f93c65e7c9355233852a0fa2721d0cd1c8547c609e8192a3874b2c8e1439f8f2e0ebc0a791f1073d483621389e29acf359c3ca920ca45704749525225a17a070a907caef000a2c126a9d6eb1aa5483638f96c0a41302ac5e151ff81562d228fec0ab168d16565a5859515fd47ce1d78b78a13f108c5744e0da13e5c7c70651e794f20ffc54851d7add6355233dd61f0cf547562118a7ca39b1dfcb4a509b8e421cb459a46018c022c12842c0ab16950af615e964a837f106c0df4c63a136318a83bc4d120ed3f761f890849a8b0fc46a24c898e5e322225dcfdd097508ae11594e4a36f109492d4a73824a29ca29fc6730a7d30e605e8c389d4f102c753420d8ed20832711c0af1c453bfe0738efe86a30fc41a84bbb87e62eea187c737061d46be3358e0aa34b19e49d5519b808e55f2734d19d1cd128b626492668bff130c2ff439d8f320e724a4c17b14591e863d289488b9f1e842e749e782e6279a529c4db14a537c60768df0986f131461b50238e26408a094c129236d34ce6998804a32314042b4518d822245328c5c10d09c6069a8c0c8471e0145fe54883f514f945f603a97d8a2f7043c0b1516f8bd205928b6c1e527494566bb094029a9716748a54d259a9634946a78d41123e2f0a09bc5a1026d4546011807502813dfe3f784508bfb157c2fe4eb79efe170c75b51498cc63e9288dd36d269e446a870c1df245938c6718839121c144fe2f594029a47565ca5b45fd9a4617f289ac19126da0f1a753d2b90fd64ada5d0cea72ae506fe0df81b9036638ca5cbc70114665f0a5c9cba117260ebc5cb4e919d2206f40db8ed69d233a840d98e909c4348544eb436786ce388471b81bb1d4138860d881af1c41446e9b68313067628927b0c10b20893c1e7838f189dbf3b7c77d4f0787263c1a71dcf611c763b2a7e9cfb70cc23ed229fc53f1c913a9601482309d3b13442678fd29ba73a747528dd31e3d445e06280a4a22704240fd510f811643227adc3371eb530e638d856d187138be717819f006543ee12c9614825b04b43e850e1872e3d6286dc1e514494356bab83e4a19f0a3c906500d8a2a53927e4c6f31dd93d6e24c878b0b713ca6891813e906320c47c34ecd9d9a3dec7a982ed1c9520c67c18e4b1efa20c47734e65898a132c7e44e6384ca3d6a64fc6610cca3c7a61dc6b12ea930c612f97a88e9f198c3a74c1f820e46ba290d37f0a423d341f64431983e10c464f8c310ec230ea6fbd00d1bed17be2c385ee9cc30624a0342d19cca398215ec2bd05a21c02653d5f7052a0c2c69c821098eb14747a39536800701240014557857e084a03ec07d0846155a198cc750662329a29ec1010a7939867308f2902e2398a83bc7410ad10ac61588ebd8d6226a274ec17b1d7914f629e8c82999b10a43cf914927cd125674e8ea0841b083424a4c1f8846307a624c26b20ed2fde33391508aaf155c5fb4c35999a354a615cc351892180c61550c1899e17b2641c4d70af5318e63183af190531d61988c74a167061c8d850a784e6123e389848ea143064430d509b874a0edc65e508980e65e42842c793076e0d0421193d926a5416e38b8fe6a0b30aeca444d45883a0e94a1b4cc39a8a180c66150538bf247fa691c5f31a4531fe3918c7ea0371df48ff4fab89323ff416595dc8af316142bc41458052009c4b381449dc33b8476b4f8f8632301a1bbc6c3075e10941bb4f4b875e3d2a6acc77910fd3226216969720f64562632cd5918ca0ebc6444f4b884a119a394c4250e56496a298c7290942237c48e85312d7642226acc3b7283534e639b8310996b32d469c86031ab1335e27784ed19ad36ae64989769a5b34b43018ca49acf4754b004cbf9ace32fc6a0430f85260c3a6d3d2971f9d170620e85c09a6f060c9ca4c1f885a307a51ec77f0ef233ba4d1c581134517063bc85c094573ff460e8225122d268e3de83410f064b8a25dd05b097517061a185c12e0d245e38d8a3c86cb0d9432989168b83406c97485c1112a278a48bcb4f06ca245c5988b690e46268c5158b6716d65f8c42986c3211e24f4858912b154d28ae39184470e661e9c5b597e30f2e2bd4895954d075e2a9c56e83270e121df451593d493472da45988b5b09de16145b689a316ce2dac4298779123242ec40486292e3206547a54b8d96d62d6c3bc8faa922f2cc45a78b690e462e345b387a1122e2dac42986c3211e247449e895b216257cc6d3491796d22db43828b8d16ce2c2c5988b4f2d622dac42989171a292e365b48b0b06ca1ccc3d38b8d08922bd45618d3716d658245f48da7954e344456e4d379a5e) (q (ReplayFast.packedGroup 6 0x77475c8f871c9605b4a858857227a20d4a95800b1bfa39f499297f9293e48ec90d83e51ee24eba181c85710c24b44b1942e18f1a36c42df82e0853f36c456e83650f1a16fc14f8e7d05c3221475c81d70ba6177c7bd87710ee90a7e0c88db1023a5884493923b2a624c949a8959e84a70a7c1298eb91f12198c0bd81330172025c0ef81dd1c9603a40fb8857106a002c73e949f1d890a7e1298eb91f12198c0bd81330172025c0f58987151219fcac38e4b01d207dc42b885b227a20d40058e7d0312527c4938f4328f23e2c50d81071bfa0a84bbb4253826602e404b8db104a61e340ec8a2684a7076453c421f81ee03a47c380191c9504ce1a980dd878202e618182e0812f07c46b88dfd225206b40f580dd1d6a5d0c8708eb92b0e3e1c35680a3205a01245f8900f0a0a04cc73e809721ce3dcc41c8527001656141a992c8812f03740d681eb1d6a2fc491680dd17e207acba1912923363ae40d6900f1d6a0124051902d03e235c40998e7d022237f4ac38f870a0a1ab46d78dad1eea02e404b88392b7904ce6fe95871f0e141487086ad01460474a4f9621124e46f40d08f7506ae3d0c3c687e10266094c9698f52826720546a6890d0542100431f40b9a3363e2c7ba8e7d022237f46d78dad06be04cc41c8097238a3d0c150821e812f208c47480b90ace15a4059829f0e46025caf851c58a061a3c7be519b84be09648e28f4286bf3dd473e835f1e86466c7c58259238b582c7a9519b9eea39f41af8f4306a6540434793b09ae303740f58d712e8544a606e81eb1d6a0c0c5f850e19b6200dc7f1d3931bf91ab626784c309923e247c18f7d0d1315342ea91ee81bb07c40d697c91f1243842df85e91f061bac73e803903561314026900f01ba167c2f641ab81ee03bc0748f871bfa508472540dd835a43842f185eb1fc63b9c06e8db122523dbc5d08265054e3e2c346815f0eea022c35682e107c61a240d5512981ba5efa7f1d7c921c217a47c185bf035a3f8c7c484c50cc651d2870c0dd035a059a2a8c4cb098a3df47c1847526310c0e0f590e11d1d0376be48f89035a00bc013810f0236048c77381b10366392c7bd902d01ba15442a0854d1f0e3e0c333804d22524e940b28e7d1f1236c4045808301b60c141818ba12922164c9c293b0a2533e24267811b1cfa043c2df86412e92453206ec1231dce06c4725811b1cfa009cbe48f89035a037404181011f0e199c267910d82ca16fca3a502d81ca03dc06e85411f0d403e0b681731d723f8e3758e7c9d4b4e4c7254d71835a36c49c94ceb99d619cc7c34ceb8112197c0c08eb9031e3e240c38e7d031a05a40818e4b08fa133c6b88f8322b6170c520975129d613f46754d719f1239f42cf84cf08fa00e47b78eb900b635c47a18fe30a4a52541a98f75206e0b2c7524fe3899e3dbc41c90e7174209941588f8a9ae3044499b835b1ae13b660e4902c806b05ac0888035026a094441c9671118a122c7be4e8183925e52736c2791935374672b8e5b0992515a675c59f1be12eae1fe89f915c9247e5868ce919d62eac48f8cde8fe71cec3f94c8d8a0a50d2637c59f0c0d268e04c811110aa215c413883f109620d4a2e89590332002c99687a513452ffe08a839702a12f3e049804701de00dc8cd950c8d4f1cac11c86a6977f2f3c3018bbe97af39141c98e2697770284814403f8c8600fa565c26923a52b260a78ed095830fd4b8c896d12ca25bc4409011200a2f5a51bc5c106390eee51b83bb08d12afe27186770c452af608885a302690c6e2c387871d0d030e20f80c306351b6627f86d88ba317440524901a022065c210912912012ae6328836494df0fd46464a678e120c9c43d892b1cd924d638f8fca8f6f065c5ff920c8dd30d041f884230e420e9453391c5199a22ccb8246d98e421c241f9828117760c9c9108a6f08ce1d1c235825d09a205e4506435186a217c41a083f10dd222343be83b7126a5a2236bce8127fe09bc6374599884e14b2220c7790f265a520a5c4410f3e1edc3c0833f07fe0e9455c927b240e1f1c36b86d9213a33344bb897d0296223444b894b200a4bd41b19737201e096c10382190b324c44ade4ab9874a0ffc3c08d1308ce1b5c9e788b4956b0fcc55a4ab7adda3f8c55a431f914a2024886831a863b0fd4142910b202222cc45388c9112e0d0c20f8f4b0ef25c1c1d786032b5a0e7418f831d0e9e11a255ac1f12c5929de361891e8dbb2b2421b8ab70ec22ad222ac42103e24a8221bcac115922af436e8ac308aa10dc9fe8ab8886f10dc5654455959210dc56380a50dba2b0c55f85f9156e556455a93bb159a2b042c29660886f194455b843714ee1b7456181c3089607f40f88ac1034a115476c4acd8fd637423efc58512011b7636e87df0b7e2b2a3efcab727c24eec55f8643159a1f7c55a51d3a64e474a417c82f18f94b8e5b7862d16c94b8638687c6a15b1e74855858521594b7e3369194a417437c9058a8ca59f383c9bd8b589cdb29bc10a8e6c88ab065c53b429185221152289c5130a1a1c02251c0ed0a52128a960d647162935bea678fb29a8f5da458a4d2da5223422664ccc91ade180c67f4cfb8f1a576a670c0ef228533166a38cfb16f2180c6624c539a5a33825d4c7230e4a2ea25edcbdb18a54ade5a28b4715de0ddc5a1529b95c61d84567526fa4de) (ReplayFast.packedGroup 6 0x23fcabf8f8b107221940088eb90302040c1af84e520324bec1398f531e860d6ca36435f80223ae40c0865f107a23fc7c384cf039e31bc2df8164845720d442b822b072a03bc1af43958cbe0a7c1afc6731e290a7e04b81f6845720f447f8839104617c40088eb90cbe3e1c33f84cf0a0a060463791a7026716fcba340c7824607149144011802204ca01ac3791e8500463398f871b62004423e838903a63f8a008c65f0ce60a7c3378f89006a39f406380111efa3e1c26781871dce08ac7c183950b260d7c2f386ad1bfa00dc04a8e1f0166392c4108825009e03f447c959311d6182c12885690d9a43ac7c546ad8b26061c0818147216e158cb7f45e789fa14143778dfc872b133c0b88ee7022a05246d88c1b035a5d441ca85051fc50e56267860711ee44f4896852725fe5ad46fe8091016508ae32f8673053e19bc7c480351cfa031c0088f7d1f0e133c7738115029208ac1ca8c1b035a5d442a695152d6a37f404894dc872b135423a8f89099e3b9c32f859306be5394a3784b509fa392cba8852711c508ae32f8673053e19bc7c480351cfa031c0088f7d1f0e133c0b88ee71042207447c88270c0e0d7c2d440119f0e133c0b88ee7022a05242ce955d1836181c00884732ea223dc7c19515227a37f41c494b2818f3e1c77385bf0b863e0c0638dfd0712025428280b3103a209c2d48f7d0b3a28b2063c5c31f0616fc0c38ee70292040ca8a8e4b08fa5d441ca84fd0a02031c1158f7c872b170c7c185bf099e05c40c3804911c6149c8f78f7d0b3a0e5464d8f8b18623d0c2f3826504b23dbc7a983791e6e50f22f3c04902e200f42679416872b023412884b508e2575a01ac395053e3b9c0b581150ce63e1c32f8135106620e441388230cde3e24267914d0b7e170c7c185a91efa14048d38dfd0206545423e8ceb006916a6a3191ef1c9611f4181c527292508aeb3886d304550a7e3398f870fc22434725829f0d5a39f214fc6b5121a392c3f0829f1efa19cc7c3865f2b764c942d48f8922f23a046fe85051be23e0c8f785e706051ad63398f87121a11f472587e1053e3df4024865f0a4e284473e81872b764c942d486411f1245e418190f902e2133c6fe80370a0a37c47b98f8304a241e4b3886b5258a2e82508c6731f0e243472587e10d5b05ac08886ac921b1f843398f870cbe36c407e81c729ee550c6fe85272aa20e2473e816b022224347c184c30a0a159cb268134921b1534aa147e18b2656ec73e83958b3e0b863378f88853f120c1ca8f03072a39f4088816b0ce63e1c32f8db10fc20a7ca7b90511bf90a7e3398f87072a39f40b581110fc20a7c264865f08fa0b823f0c5272a86392c356c63f1bfa33ac76c463fa63a54aa1cac6731f0e0a7c241865f030e56ec08e90f70b261e3433781c926063e248f48589254a392c23e8df11f060e5429384b5010e55421cac4c905c3159c78988e6853f13f4281821fa9d637f2099cf15043e19ac0998f891efa0b8414f421f872a19fa099c03d1e2a05b404b80490cbe19ac7c4859d0996087c72580e92f8a07dc8a1950d1cfa215c42c85c304a204cc47c8f831bfa452c02a84d7020e03748318ee71ede0ec4a3b421f8cd63e2478a865f1b62561c2a08ee7043e5eac6fe85bf0b8651047c1959909ae1cdc82e94c726b6521a2f0c5930b5a4cb473e43959e2a094c78a809702da3e1c07b865f1b623234a3b8dfd0bc2392c1ca93928bc303dca6b85bf012e05b4a8588571182215441397ad29263e0c29383e589b247bc25a8f7d08e214042648486872b05240f38f7b19a60e5c0c893671ea50d7e2c9944b1d720e547c485bf0c8219141708f870cfe133c1af95bb1f063b9c08a80811082211489e84a31c965ad497f80911bfa0e24a6e4395835a0e543758eb8872b025c78a95bb035a0524ba886412efe5ad21afc6731f0e133c2f48eb90b7e197c1ca835f1cf90e562cf8ef686bf19cc7c384cf0bd23ae42f085e70c8a16fc32f8db1030e0c0c773979f0b2650f42f397e886070e5487b42e18c8a19042df865f0ce63c5417080690aa23ae4a6b825285c319cc78a8097060637f497f82e11c9639f4074947a860719cc78a817b012e197c077821f19c207dc77388572b0e44f4725952922ae2f32170c65f01ba4bfc7738e4b01d2535c8ac8eb8853f198c14f8dfd0a2a037477381d71f0613142e197ab163618f431891571ab50a7e10f825381ba3b9a10fc17b012e198c07781f710ae04cc7be883510aa20fc9668e7d22b23ae408a94d728fe16fc7c181d78a7247ba099c4cb0b3a4eca06ec0dd03ae4b9c129865f017206446d8878d0266077c7bd877120ca5e12099c1d725ce04cc6fe809d17aa54449134133812e075c97395871c9603a412994b51d7204cc05c8db10126087c4148c7d05be0a7c4108837001639f4a4f923b14223dfc762429fa97e2a1a10fd13d106a52cc0058f7d264a39f20ebc0b90266025c14f8a790f1a075c73e949f124e48ec1818097053e04cc53c80b903ae39f4a4f956315223dd4493900f2a1607dc7c3840101de45fc53a8dfd206234320ebc0b90266094c14f821f03ae3ae404b8a89201e002c41a88572a1619ac7c3421fa01e025c53c81911ef63b14a4f8e7d05c25ca475c92ad00160e5c41a8f5310ae09ac10f81f6853f094c09980b9012e0a7ca5a81df0cd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc2c17686dc806b08ac2df81c51d720724773811503aa3dec0e98e4b0092010c0d6801100a60b8424d803500620814b8a830f041e08241888d011e8612f401d8f830b863e240c7868b070a023c7c38eb100f900d611585bf00220e5401a93571f1100d611581c51d72170c7c180110b7e010c1b285f70be605c40ea81d305c20b7c72581c91dce01240d6824b2fda53c469c8f8b052e3d84a738f871bfa11f401b8c7d105620dca5e959326363dbc12f8e7d031a00d41e2439585c20b7c11581c51d72072477381d31c9607540248043035a12fc1ca8f890b863e0c26b84db09aa3e1c7c58f7d08fa00f4a2e882b297a564c7b7825f18923d0c70a8310872b07540e9804303923b9c7258f7b09c6137c26c8f871efa3e0c23994f91ce90b86021824703920754b8a82e0870b026427184df1f0e3df4a8f847323550b860ea8f7b0086093488e84308457072477381d31c9602640e28eb9022a07547bd81ad05c23e240408845105a08ac7c3847d2a3e526ca2e80cf1f063d4c16f8527096e072477381ad038a3ae408a82e11f120204422882d03a6392c1158f8708fa07547bd809929363d4ca2e82df1f1651e4184d3271e8508ae0d681c91dce0b841158f8885c3071475c81c903aa3dec0e98e4b008606b40c7838505c2042c18442e1835a07240e98385031e3b9c0ea81c51d72010c0088f8705c2015481985d529f6404c82e8dfd072a3df42818b1b2b1227ac9fe83e91d1a441c7ba43958baa00442d4916310563a6c73e42e183a63e1c23e81c51d72072472581ad00223e0c418839509862904170438589c6137c26c88308613385c0478f5306160bb44f6422b838a3ae408a8081108220d4008977b259a39f205cc20929e1010e04480850022080c1158ee700860e8c05c8f14845715d41c28085002241141158e4b070a004497383650b7e03a4a6b85e68457010c0bc81eb045617841c283a304a202140d680111b62521c38d853d1f0e144418494410a9e2aec747451181ee00442888f7d0cca00f426489b92a190c2602183a31b624d6c1848a248457010c1d185d3045615422e9c089010a00442e98e4b00b637f42f084fd070a010c1288085035a00440bc8f2f286a2834293855b19063e1a2f3c5e91d7117860088e4e8ba7080c78a4385870a15d61158f14870b037402181791dce0e147c18085011a06b400885d31c9615d42be8f868ba7010c22d81e71ef515d6a8591472a3d03760e480dc870b0e140e280430746436a1c2cf83045606b402183a309fa3ae40b78f1501ba3b9c1c28e4b0aa3079c51243859d72094400880e9070a1bcc9788c0129ae210429392e70c5644f4530880f1efa4fa46fe43859d7204540268251002216fc2e18f892586164c5308f7d0bc216b44198e7d104e0e1424f92d6872b074c8ad4043835a3dbc1158f15008615447c380f704f20e541388f430076021404680891e823d4c025825100224b9ca86816d02f605cc75c8f891cfa046c4f287650d351546021808d00224dbc7b7827900860ee47be83951f16021404680891e823d4c00885270afa13f42a88f8308e64794a464551810a004482243b98022504a1cacf8b002213442668f8728263df2021cf6f04563c541388f430076021404680891e823d4c02582791f1637f4021839503ca077c0f38eb91dce392c1dc84d109a613342638f871f123df47c183e58baa075a1dcc0ef04a202140468011100a530c50688271f0e13f4b2f85270ae90e5678a816d0543079475c404384563c546fe82711e8600ec042808d01123d047a9820704f209440d68f7b0086392c15081e31d710a860d68251010a02340448f4104f209c47a18f53040e00ec1158f151bfa3dec0218e4b01de3e2c0b682a11f1251e44228bff06bf077477342a182da3dec6fe80ef04f23e2c042808d01123d047a9827104a2004415095e31cf90a867a1803b009600444f28f7d099a439c408884510c22ffcac78ee7293e0a82170c9e51cf90a7e0f18e4a808703bc7a9804b1f16024c176949b105621bc954823d072e1a7c7008eb900863e240bd8bfc8457004492e421f8a8228720e2c1cf026707f4008c0111d7204cc10f8f8902f63c540bb81c51cf9087e09980111d7236c43378f1502f205cc7b78e7d0236087c099866f1e2a004475c81731cfa046c0b48162843f183c0b0c5df0ba60df206ec0dd1e2904ce10f8f1504a604cc7c4866b043e3c5404b81331f12004475c865f1f0e3234a8585d91bfa215c460822b0a4e05840f183e522b50586293818502c24bfc01794cf22b508ae10f8f15012e3e1ca858855104e197c6468dfd01ee004475c8db125ae392c0f19392843f04cc17041c5839e1baa099c0111d7204cc8ac8e7c8357139497d41338be2004475c865f0b3e087c0c181c51e2a19fc04b81ab0aa241bca3d8113026507160088eb9043e060c32f8673039e3e1c26781c5221a3b9a0e2c6731f0e004475c81cf043e167c9eb81c50c820d7a10fc22b259a3b9c10f829e86bf550c23e421f8022031c75c41c580223ae494585bf038a0604091865f0ce654bc3208f872a86456c89684fd0a0a087a14fc22b1ede167c01c85f100223ae432f8f150cfe025cade81ab0aa204e4004829f2a1a21641dc97268457004475c865f106a215c1158f1503560a7a115cf6f045637f42cf865f107a) (ReplayFast.packedGroup 6 0x10c2df80191f1208dc75c85c31f06518c7be82491182004489b951709fa11c42ce82d2840b004410280438086212447f80191f1200d478a82371d7205b40d6801101ba3b9c5fb8f8707723df426586632ef1010e0e28e4b01f600647c482371d7200d478a8043035a0aec177808112b21bcc7bd8cd3072e043c73e8ee71ea6529481f8ff12222521a124c0191f1208dc75c81c51c9600d478a81ad10820a8407d82e1060202044ac86f3021e39f47739317209640fc1249031290d0c0642082bb1ef608dc75c82ef072e3d4c150885700323e2401a8f1502da071472581ad002236c42e18f830a9a5104180830706123e1c07b952086134ce489b42ef806a3c5411b8eb9038a392c0d6807d06bd0a8615082e1806a0b82150c0351e2a37f4077884110ae08dc75c816d038a392c02181ad03ee07740f38ee71ef63b1403e8095083a4b6484882a1109d00660e28e4b006a3c540f382371d7207747738115035a05b400c884102a2334c021934e80330714725804311820c240c5801901f64b6c81984df09ce3e0c7be8f8b08e60bba00cc309227a071472580351e2a00647c381dd002227945234309909a20d489e82371d72071472580351e2a00647c381dd1dce04540d68e7d29465dac1a983091bfa02548d3863103350c2601a8f15038a392c0f38f7b08b63dbc0c88043287e4b6a177d4c709fa49da00cc035038a392c021801903220b8651282bb838a079c72542a790aa07da14fd3770de508de14f81c5806a3c540e28252840b16fc1b241c5840a0f1475c80351e2a0e640e282df013203a402181ad046e213c4288843105a1bcc03e80cf061e149c2df803500860e8c1c98e8f1ea60dfc1238f4300624cdc25f849f071908de1028353006a0f1475c81151e2a05b41df841b073202640748047035a2f640cc823703ee0a9c97892d720121e942c2882b06860b847b78e8f08c20eac1bf83851e850a9e01a8f15035a0f1475c816d01d208dc0fb8115013206641cc8043061e071439882050f1a0d4c1e28eb9022a00d41df841b07323c5407481ad002236c41d1830908c23a3c422836f06fe3d0c15393370ab63e1c15d941f0c0a3e24832978685770a141c98ea9221508de0e283c51d72045404c81ad03320a1410280351e2a05b41df841b073203a4023885510b6209c41f80cf0de601f4398834306121e943988f6f2bda0de411b803b1e85081615d81c5040a1cc401a8f15077e0f1475c811502da106c1cc82df013203a402181ad23c23dbc1e88bd903320a142308309107e21540fb843110fa0bbc1c9862b15dd10c614288a50c56442c4b08c6087a300d478a816d008606b44278851109a210c42b86f3045607dc7a98247264e00b47a18c5b266e17dc7c442bb87320efc1e88447006a010c8f082bb1d1d0c2603e834304561184846915d0f11081601a8f15077e0f1475c811502da106c1cc81c505be02640748047035a4bc496b9009156616144158829104e1e94421884d10aa06640fb820520820d0c7b7822b08c20eac7a9838506110f4600880351e2a0efc1e28eb9086204540e282df013203a40d686550a4e4b5c1e88828886300d41e28eb9022a3c541df81c505be02640d685bf0ca21bcc42083d1909a06641e5844c878b07941dfc0350732065406481e9038a3dec1768f5305be010ca018651048e5c542184399838a02640d68e7d02260e6475c83bf1066212c0cc81e52e350efe01a8f151cfa05ccb06835307323ae40f280350086251c51243999cfa044c01a8f1502e600e40ca81c5013203a402380c9035a36b40a481e908360e6442a885710b6209c41f884b106a033c379807d03321cc43d289a3068608dc1428d9f2bd90e6673e8113006a3c540b9809901d206b40fb82a11056213c067819903360e6442088350c56528a1ccc1c5050a1cc40ca80c9006a05240f4841b02263c540b98039013203a402381ad0de601f43d2834320825dac41c8237211a57b443e8461283908de2df8527046a08dc8738017097e127c238838d896a3e0a150c0351e2a39f40b981ad002220dc42194a32c1a1bcc03e85930be60d4c1d285bf1f123dbc0c8943f0c3507160ca80351e2a03240d68daf1b5a338c4158829106e210c42681c504660a8475c81e902da1bcc03e841b0f4a0e3473e94a32c1a49445ec438d85c23dbc01a8f1519c620a489e81c508c23dd41ca82a71e860a8475c81ad1056210c03e838d0de61e940ca80c903d2106c08a816d109a0264074804714062f640cc83a50b0a0e121cac37f27fe0a74165944d1bf90e162df8863002200ec4a6881507a217dc4538f8911de458c2e484c11ef90b8602189f5040a0de41ba8cfa8543079415080351e2a338c413885501d2289408d80351e2a06b4b6485d914523e22150c1c5006a3c54671882b106e39f40b9960d06a6079443a8a24838b00d478a8ce3013203247a986dd06160b841508035035a3c5473e8173105620dcb068829109a044c0cc83f129461e0c0cd8583108636bc6d694550732071492442e180860b84187d4471edd0b867a980c90dba0c2c01a8f1519c620ac42181ad054208ae1c9807c840b062402183be838b20a4426882b106e00d478a81ad1b5e36b473e81730226528cb06947d0332066c2c183f12aa61074b13407d82da4b7201ac1d303aa392c7bd80351ea6)) (q (ReplayFast.packedGroup 6 0xf52180cb8116220c245d98d0b1a2e13bc1804309951e2d842768301832e10ec3908bfb0eb25bb41f7862912f20f343ad890b15590bbe0fe85731dbe4c7c5c981c519ca476a062c7551519028679685a51de901fe050807e803b0bbc18087cb0f0e031491b801d054207f4375844f23010c063c3801d2bd50ad64eb8e970a82198415a40c5803a1e1caf582ef0f7e1e1c83280c50f6a0a8451a42ef8f0e0074b4842e181fa07ea00ed3dd003a047e3f5915681a315cc26e857b14a2034477c401d8f0e1ea400e87e70f961934150811e85af109c20e8bac823f1e1c18d85870f7e048408f836f0f6a445c30e411f823e0af488b8b5f15f22b845469425161e065c6a242bd893247a208fd2fd081e4bac3d48587061213ec88b82bd1f3648dc08f82d6803b00743e642a185421e1c17081fd06360f641a785870f524864753864d07820484177830106132d7c183c62d16450c062b9911719b248dc7a78fdb027d0bbe1a6896685c3402c3f587d08543161c3c387bf23820a843ba85eb02420b841f6871108a20f040fe865b1b4228cc278869706ce1bf41db86fa85c31bdcaf542a18f1e0a8414d865b09f21efc170854b0e021f2c8ab42a1ae1e552c8e082a085c31db42c3878707b207f43fe82e10c3a1764062884715190b864f4978a85430d341a787870e2257ec24882a100650b2e19a8010824304848ab42bf87823f12090c12117ea0d92090cb6b0ffa2a24bf18b6927ba0b2c56e83b70efa445c1f781fd0f0e0afc5ad87bf05c20cf43b690d7025e1bac0908363237a22244468e91120222dc585846708160c9c55342e196d61ff45448b6927ba0b2c56e83b707de0afc5ad82e126aa102c94a8aa7086e2f7413e842b0e4a119c53388b885c35f8c18d8b4f16d22dac170840b252a0cd421b8bdd0856508c77142e18b0a1e5c56e877d1616103c210834117d20f5c56192030e7613a491142cb881a1024553968116150afeae481a5032a2d6c5b597e30f0e1ff49ee83ef0812102c3e583df15ba0c6c5a78967163e13b4901890519262bd215dc409242d094e204938d0e32586cb0f91771cdd08eea5785df249508de3c9835084071c8421186d9216105861b28a888287046c0b08162822f1d8c71440c3898a51ca012d3590269004e0098e5100ea01dc1e3401380a601447138bd7028600940098e1902aa210441a800a802745f48a880730042004c060807500f201dc7ff94b88027050c029805117ae391412b8e2700aa396403a807300b6377c01b91510b26094c00980c31de2050c029805117ae389c0b7807500e6080c0fc956f0cbe06b472e943902ad030e0b790e7108a543c0ab4013806e050c02980511c8a095c713816f00aa396402d8e3d1c4608dc4028013002a045408b88cb10d61194230845b094e38cc11d8e531caa1a8c1ed80c31339094e26084c51cae16b472e402580ea008c012807706a6094c720823105760b2c729835926450aee03b8353004a094c72082310286014c0288bd71c8a095c713816f00aa396402d8ddf006e0b8470c815506b2211472982bf002203c48d496150982397c3478e56854301cc03c857d0c71094e1a98252828701d401182a106a64c8c0a180511c4e015472c85c31cba19ac0298bd71426155415083530b8a171c1d1802500ee36146c3835b06b20d741aa8e411ca6252c1188911057e502c334414385420d4c0288e2700aa39642e18e5d0b7e0e8c03a802500ee01e415d861b028619bc70c8e3d06b60d64a058e411472394a15dc2bb10720144713859305de4cb470c42ef85420b861a9917c85a704448fd42a180a2389c02a8e590b8639742df805317ae391412b816f00ea01e402d897f0542396c26182bb10725ffc31085930cde149471e8e1925aa16b440888c11ba10aee02a8e591cb6130c029805117ae25fc71385c31cba391412b816f00b6292c8738e3d0cde284c2b28a168543014471380551cb2170c72e85bf00ea19acbc2425380ea008ca0042498672004211bc25707263842102c54b23dd071658e8b01032e29fa0ccc3651ce504ce1bc93fe81bb0c1410491e2812f4474bf2401180223c5400c813280230044129407d8322578a021c8210086210c03e4043904220dc1d2976a8023010c00c80970022146a021c0191b62010c07780e90331010e00c809700222a240218f8901ba0044973978700863e2406e818b040a16b47be81c51c96026400c900f012e16fc2ec85d51d723e0c08a8153260211cc26088410c5a46b2102c0431f1200445a0977525cd071606e81c51f0e010c7c48019201e025c00892e7191a2d046fe85ad25fe3df429384c90a0244c20e2c0431f12004434e40dd812e39f408994a320de20cc413884b01b906667528dfc81bb010c7c480970032004497384e3043e392c04c8ce303320b7c20f83cb08963dea021c0970032004401ac6631511006601a8f1504a6071472580dd1f0e040401a8f15008637f407780370492213489e80191f1208dc75c816d009206b40088115012a203c0cc84fd226e3e0c262947f108a439c0f385412ac23b147bd96c709ba10747c58f7d2faa080412c8e7d1e860e547a940dd8086092489e80191f1208dc75c81c51c9600d478a81ad002203747738a4717ee16fc2e194631f05010e00c8f89006a3c540218f870cce0812021c1c51c96) (q (ReplayFast.packedGroup 6 0x2a3c3e0877d07fa1e143888a7b10fe324c54588b7127a40e47a5854b069a0d3c36e8a81052a11fa177ca8f05de29d41938011066a29ecb048a7d198242f453c87a70efa21fc54542ef8fa6158c1e08b930cbe031450286dd27fa348439d9223300a069488b8fa70a6a0bba166c3590e760b321acca870dba1c9432f87c10ba218ac54185890b0e162c32b862d0e7229fc38b93fd2b72491c38083ef0aa20a4453e8a75083e0d62166c7c1150e0b3432f85870c5a29fc38b92470e020a4c14b81f886730ce43238a8086730ce41eac3d515210ce654387d70156190c5428a8f2a762a2c3d38733223a40ec20d88b70c6229fcb45851117260ce41f7840b217a2e1423343d58c662a1a009c01307a9034600980d08db3004c515429180260a42369c0131c5d1ad6009918a8d5b004ca7046a780263d6a290c0130a411a8e0098c748d3b004c6d3469b80263a5234cc0132da91a2e0098ef88cb7004c39f463980261fe221ec0130879120600984808c4f004c9e6461b8026548a305c0132f6517de00990c48bcf004c48b432580260c922f0c0131ced177e00994fa8083004c02045d38026267a2e3c01314351716009979c8b53004c71a45a58026408a2c6c0130dc1160e0098c468afb004c80e4575802640022b7c0130add069e00981a68acb004c7ea45438026150a2adc0131f9d15460098fc6892b004c875447f80263e821e4c0130b190d9e009847e86a3004c7b343458026253a19bc0131e9909260098f4683f3004c19b41a98026418a019c0130065023e009808e8343068470d8f06834312547514079a19e4dfa03bd55515f901d65aa83af15e101ce4c78b5b0c66350a02ac4f10e721f048cb8ffd1f56324485340538e421bd2028c78706a1013e7ae83931f25008e173801080431f6c49c83448027004c010807300ea07540fc40218042014c9ee89d280430084011899d07de014c4e9807500e601dc03c8999009e262c2068991074a299400996fb089226fc52b86dc809f26640108023133a004c8b088a91102013cb7d8449137e1ca436e404f80422994011c01300a6274c03a807300ee01e42238443081610244ea86dd13162644b5489ca8043004c0118021205e272c0288987009e004c02a89d50fd63a7a02ac05313a6261c02a84092f31015603a8073009e014403b807913220f241db83668027068401180210026422402a40138342008c010801300ab06a412440138342267403a807300aa013c0fc864b0ce619d432489d5134e108c7dd8fbf0a52004a124c04f00a2275cb698986834306844c389b5138609244ea96fb0c96194432989bf137626c44d384ef0abe1a944e5424980e601e403a807700a6274caa68991133257543ea898a8343013c02881ad0aca156c4eb405380ea01cc0118021009e014403b855113aa270c029898703f210bcb76897510124d044c9824913ae0684b0d898b06760c9c4ef42498aa2014c227805322ee270c2a889d500a6261c21796ed12ea20249a0899300e601d40fc804f00a201dcb0f898b06760c9c71540538aa2270c3e280530dba1fdc12440538aea06542be899d136a270c2a889d500a626544d3862f09de26ec2bc8645136115f62be89988aeb26642be8575133915f64e1855113aa57e44ba88092682264c452897912561c8438280730042228c1fa8a6f1316442c4d5827b0e2a205c1178fff0d820304b21859a8aeb270c2a889d52bf225d44049341132625f480289791256220443d8429035a1c8438287c500aa587c5c5898b066a13b436e8971080222ec858951900221d1c73c83ab075a1b045e787fb0cda3a722b2c07500e607e22adc1ad22ed15464e189cb2df626fc2a886dd06ee26622a8c9cb0ef25bec4df86c32ea6262c38f8053009e1cec14596e3062a0c5c2228fcb07ea2672124c07300ee0b7c19082488a9f1cb4451454b8e4631ea1afc0cb06bd14961d783a515c514463fa90a889f70c6455544f99f1e313a276c3210db911f63fa812088c32a8c5aa9609160d10ee117840d14a910c61fa8ae887b334f42e08cae878b13c41e243d786860fd438287790b824ba48f6889512aa56b4365923e87ab1e347ec877487a315842768944878b1c6c38043bf8f460c848b886a7211e1b7c50c43b997322c321ccc36d131d0e569a0852d12d50e363898c3e870b2bcc31a8aea86df5ba4779435fac9e288c1aec72309d615642974359864e1c24140835d0e8e24ec452875d06b10d7638482810cc21994566962d116a0d663dd88a50c4e0f0a1aac4ef07ea065c480842112ca3f94b8c88ab0ea2317a19cc7171526420c502430f98ca3fca184c1f1024104be00e812f2a96470432187870c82468438893dd07de0c24180830f15ce2a5caaf8ace861f0edc1878aed14f62bfc54c8723085e1a62187cc93127a25dc9058b2916765734558430996f22be45468b3516fa2b846d592648603483c5c0412f803a1e1c96f91e9093200743218887003a42bc09786430c820c04184830f0602001486f8975114a4f741f78af312063c02187c01d0c82190c857812f061229f41878cd716110c3e86f897911be1c843758b03160215648ca852f0ce219d40648e2486132c545498b6516762ca4391830f06122ac2187c7871a225cac57383ef06821df41db89012d890c2614084ed032e10841f98b8f0eb6) (ReplayFast.packedGroup 6 0x2bfc57383a507fa0b72068d00b003300645af8b7d088e5c5438884090816420c0908967060d0066204840b07de1e1c00c844708862b9c5588aff03860e943888b81192648e200cd71501aa0064068832703d10346afb876d2fea5c5434d840908161e1c3df86530e76192c94f83c1222e1f2c2db85b3064a04fc85980d119b23f6c7a741e9afea0a54204840b07de2bfc180801b95ce1e1c3df877d10fe1c44b2a849916ee324c594847f127a40d459d401981aa10240e1827d081613b419a8709003600642aa83c10e4a07a45798acf15f62bb43dd83b709de1dec3a341e9884a14947b2401b8ca607a200cc69b08121e1c3df801903fe048400d91170b6e37ac3f190b280372bfc00d8b3a83ff1fd40f4c3c118d23f1457f40d58812102c54b8ab115320e9406a81c3066a13b415f40d58812102c54b87870d362a641d28653153e5c5439d864b0ca25fd41e08121222e3afc2af85b301a23e92064c53523824f741f7840b0c4a1d6422180d5154a2a5c54c863108521e7cafc831712f225dc84b88df112e2a7c8af84ef046625a418580c9290e0d740ff8dd90aaa148206ad1c10c4a1d64bfa84430d36102c19380d527fa00646ec8fdb027e43c42578121221241cc2b082c681ab47043ac97f508861a6cafb876d2e2a1f5c3fe87870f7e4b7c25785b3130242cc0f480d504151d66312840b2382070c1f784ed0c621d64567955f15c51d663eb96a9060118c63908a971a262a62312d1c116be102c5558ae10f722be421483a50c622b1c22183c11b6a3ba4312891312ee29ac5bc46318f3e3fda29acb450faa18c42e88535167d18c65a5966f1ae914d631885348eaf1cfc3168b088e7f2c2c39f95252c510e7e213814f241a1d7c1cf4395872a25acb4f8b0c8c6318b43188b408e7f455c39f47558b7e17e40f88f3b24963aaa3a4c3af0bf23c8489a8f3a8e7f549458947298cbe5df2386d1ef28b11b86af286e08deb341c64e83af19ee2ebc0a78c7307821df43d08d8f22b21b86925876724791b7e32881a500391b6e19382ca8d2f2b8c7fc8b108b23157c581436fafc60dbc76444afa5be1872148c4af052211fa257c735095d153e0c0918e8a6b14d458c85910a9d1806205959a8a9f2d2c2a78b410ba31fd48ab454f95ae2d1c2a7843706422fa45828aef256e1094399852d116e24f43c28ccf1e961b046b98749217e157c595454f968e2b5c38b87bf0e76153c2be9391244618045828b2b09d2174418b8aef0abe1c8c39d83b7083a1a5c45b88dd2ca614bc05380c9089249c234bc77d119214b4b008b428ba30edc577841d08ce22dc3c28c928a9f2d1c56b8717154235cc38483270f0a153c5828c0b09e22cac2a5893d19262bba2a7cb470a9e2a822c8cb191a222a845a38717158a2c142a7d60915dd14d658c8c330e2e2b143ea8d7487bb04041ee40218e42008218fc70507ea107c190831f116a24ec23586652cb50c7e1fa831e8a37108455a44ff83fa0f0478f449797b60b2a248d61b2e49117e382877910a6128448c908f1ace202449e971908be581a1eac34108460fc4b9084968703197cb4242538f1a586c2b1844704a50d663078b470be210bc503897711922bbc5a387931fd22b5c9358c330ef259bc5a4415782da45040ab42cd830a1782028ca8d00a22a4416689651fc2029c1c08a9280a32a340538a9306b229e40288d6914e9014654793dd014e2a4c3c9835914f2102c53e91d52d1e0144541435986b2344453a435986b229fc0538a93151a13fcb378a7c870357e453d4359814e5a6c780434b8812566a166c2cd06b229d4200834b25c10d661ac82d514f24d045464359814e2a4c3e28a7d23aa45fc3ab838114ea0d6453c878127420d0489386da8703164454480a71526355c2a78a83233e2a021accfff1e79082e2488032814f082c0538a910802479c8bf82d514e90d2e3bc8a8e8417082c177ca7b014e2a441778a750e1a03145468327151e34544b6892b2c0e2a2c4b588c911be1de43eb907d2b5a1b0435b91970c8e127453f838115010bbe17782d5151e29e40538a910f0203143eb83d512d623241a580ab2dd20d621a5c0a7152229e43c083d506960cfc53d43d5814e2a44b8c8a8c86972a0c53c83b7014e2a443c0896b111a23241b0821507aa1b0416742ef94fa0bbc36e851b0696029c53c841314fa031453d83c10fd6305a28dc0a715221ea4679434b951e1f043c6834b0eea2a1c0538a910c662a0c2c38cb486972a1c39d80a715221f041a583492c720ce6124935a85df29f40538a91130626145478a3714f50316062864704172a24053820a818b2a3453d80c50d820bbc49e80a715222a3c3bc961885df0ce40528a810e46029c5488705151e2a1417780c50d821f04642874308222a242aa83170cfe42c4a8e8a750dba1cec145935b09ea29ecb5a85c10622111453e4511864200421ead5ad14f50ce605383391521031606282ef85de29fa19cc643133503168cb80c485df029c5488635150d0b36b1c8a86818b2a0c1ea80a7951a029c3888338814f2a2417787e30d2e2a2417787e70a362a0c3c382cd014e56e48958d111a12031409786dd248e488a1acd26b14f50ce684183391505029e5478a7506b2029c53e4359859a2a3c1e5835914f21e341b68cc120721b7453d837715150d661938709059a)))) (q (q (ReplayFast.packedGroup 6 0x42e43a8875303da07bc1328461132e41d2230d71f12ee225c3ce87b3074244ba1acc021085e1c840cf8e0f213a25e449589c910f625d4452820316220a7428d419f80420a741ac8051085e1184861897912ea25f443d891d1256229480286a90406067c5bf8b110a3759bc907419f8e420d64028842f08c2430c4bc892b21fe2474354887b05ee1b14363819f00420c9c3e28401200e42e423b81ed03de3dcc279c4fd13f911860cf82f70d820084230447f8e4222d445988091fc21d349034477885e2ada1acc19f05ee1b04010835908c32cdc93e8b7286b30b0c4be900512f224ac4ba88a510f62474354820305ee1c8487f8881033e1b04322864f165e33645818aed232e57548db8b2b15aa1b74319908108122ce21a5c42915f5067e010819f0dba0d2c1ac80510c8a2daa1acd0d120f64a1a1a5c709064e152c8529274833f00843848327053a1c843eb819f00a243444bc892b21fe40d42a5855508760c045928b6b0f1a2d841a5805100420c9c14e87d70fee5bbc0088359174a19fa0cfc19f087700843908b1113fe2bea0cfc2f70d82008414e87d72fea0c04b378b8b033e15d44fe440dad7e2bc217bc709064e166c49c8fe1058757e40108afa848b04845b6421392723f8436e96990f3a12ba010c709064e1e4c1228021147610a421682130db9091617b955f048a1b043c98709064e1c8484c82150586427c84e897910f60aac1408ae88587091436186c10f260c9c14e82f72abe2bdcb379099234603549ff8d591a32106cb7b86dd0dae0b0c9be42f787de4f74122c6c30d820c9c14e87d70fee1b6c0088fdb081a091421483af10761a4c7ce83ef08022eac22182f705fa2dd462a805117220b0ca01970a881b0a74883955f213e110457e4245864e1f5c3fb8011053a10341228bab083243cc06a8f92881b106c57e84010881091614e87d70fee1b6c38487212bce0fbca8d8afc84274e9c57e8ae90e120c9c3c98a3b08365c8c38483270f26166c49e88c92be62b3a00dc7f5210a02acbaf966f17022b9c1db877d0f0e2df48958ab1064e1c241fe93dd0e222bfc6498799116e10342338f4b0836109c36e8051052a1cdc00c97f507be006c12282132bfa4e3a206cb8116fa5d2c5bb83e78e3e4f52183c0f71ebd094e2cf932c845f19bc311420b9bca377c0da8dee814f2d4c03ac0751c3a2c1c5ab83f5045e1a6c578407580ea2d4c70e8b5915e22f0c23b846080eb38745ac8b53169e2bc42308253060e2d3c5a98e1d16b22c1c578846104a63b6c20e8bc300ea0294596855f014e1d1c9fe8d11022e1f941e0850d1f2d029e5a78b53165a157c70e8b59160e2bc423082531786107403a847f0e763b6c38c8787014a1f049fe8d111af20f0410580a708923e5c891850d061346c42da43078f824e4423f429196a60a445a7830916b20c1c28d85b712562a8c3848c7e86132d4c1488b4f0abe1cc41f38aa321fe24ac5aa830918890f9e16f825285232d4c16f829116b21fd41908b5500220cd42b18ad917d21f4c58343d18c96029a148cb5316aa0c842168a0712fa4f7480283ef136e2bc2142c739217d094e36e87d716aa10ec1488ad9081a094c1428b1b2b722f0a142c6dd0fae10ec1488ad904a62c1c20f8707050a2d4434083d116990a463eb843b06421c945f483b7160e102c5788377084a2d4439982910a5a424c49588b718f2595c58d80a709e60f9a117c965268229bc56c8b3d0b3208bc551459992ca29bc59e870510ee0c9c14082ab042a166234dd01122c22a8c21d8b54845f08bc2cccffd08f7148458d443b96ae2d643bc843b12d6225c464847b160e2bc403a95ad068610743cc96010d820e6cb0e8b5088f72d5c21d896b11921de457880752c022d4416a87a715b21c9c21b869b24490c265aa896d15e20c2421b86d3154611ec5ab843b8e0a10ec68a447b8f820c2421b873315e21b4c55194d9075e1e6444c87a70b322c1c20e8343073608cc35f854508f516662cc857d0e8f11fc5a746d392b625b439987a7053a35242308b5719822b649988d7a86132bc41d788b90f4e0b7c19084251e9611b41f7829115461b6c23088bb07fa2d5c56c87f524320c24aec80a707cf111c1f386d285230c8445c8f4b12da0a445ab843b87ea4d0458382d515b10a4645c83210fd23d2a142c7330f4e1f0436e83210e4a0f2c5f482851a5e2b645ab840d0e322bc403a8bc308761e641a195ed2b7208ccae292270d7e0a448f7469b8b321ffa318c05103fa5c02312c19708a916663128b570b322a8c5aa87f5088a330488e8ad916a2309c57846258b322a8c5aa87790c4a2d64325805115e201d494e46258802557c578459996aa1f545ab859916b216dc56c83ff088210a457845998ef21114b0d8ad926820edc4b588c92c022d4432580510b322bc22dbc2d51c39148631a8b4c860f2b64290830716ad148625793f712e9146e4bc84afabf22bc2183c30708ff0b7458d435d88124202183c7d70cbe2d34315970f16790b763168b4c858f206c4a99210857f22cc28d42b5883a0e94b224017802e5142105c1ad03fa02940f481ad0fd60ad432b41e983d25b320ffca97076e2ab20f4d24b0dd64d8a0e1c58b069e1dd206ac52515f614941db8ace81a34b8c59440198a6a032400c93c101a2111c1e68b7d03860c8419a91c11562) (q (ReplayFast.packedGroup 6 0x2b441f7856515a5084e36186c10f8a2c848cb97b0840713bc35b849d0a5504c657383ff273a0c042ca40538426080c13f82dd00a60d64098863d16950d6639187070c6a2d843bc879303de0aa48fc8adb05aa2c22029cb830e0e1c8c5bf879300a65b844bc892b12ee225c27588df0a5612743a186c316ea1d0c36080af06422abc36e8afd102e1aec214962515c904c616e8b810ef2080c39182130e0e0c040988307927a2324ad68afe86032e043bc953915621b043c58715102e2b9c9a083ff12d6324c57f42f780a2192c0b042dd85ba09fc27942dd84fe080c1098301086e0bdc27584fd05ba2dd43528b570c861ca412242dd8e761e9c385889911e20c1c122864b0c86014416e8b5685ef084c101835904fe0bda1acc64b0c86014439d84eb09fa18d45a686a516ba1e9c385889911e20e7c1c2430184060c0431d90490c960d7c028430184fe0c04028864b15720c1e3168b6286030d7c10142f789fa5df2179c2f3029e12842e742dd96fe0e7c57e42c38fae47f2155c58706361ea432886df03fa007490c83e307823c92144c0af155909fe9ee878504fd0a1e0578aa084ff1f1410184eb042613f413f8573048a0a1c2a4828905561c6468893bd0f9a18dc31682c3014e1a943f187e70c5a13f437e8b5d1fd61c2c4ad42c38dbe2cfa155c7c512ae0912144c549222e1f1412282890f8a0914ae6893911b224ec49e88c9064e0a7488b84eb0e461c1c3f1852b093a0aac6f58fdb0f8a09143168637167e0b0c5a686510dbe0a8488c85ee858713f42fc8feb1bae375437e83c308120a043ab42ab8e46573449c88d909d614ac24e894310160c9c14e81eb03fa49740e786690ca258d475b82dc85130c9c14e87cd14163e1c37886f705550a1e13f87c50d7a091213fc3ef0406084c161827f0cbe13ac3918707015e07b455689790e3234449de88d711be24ac5718b112c9e40d49e3832906560a2414382f716e61e6c28580b1103a2d8441391b9019a14ba17bc42303da25dc44b869f24da2becb9b92890dd234a411e816d10e207da161c3ef04061c8c109870705860f2c13f81ed000a25e44bb892b111a40d43a1832906561b2c4cb82f71a222b3c3c9877d076e0d047ee968f1ff25a741b142f7815e399a161c27f07de02bc0f689770e220b0c54d8409152e324c54c42c38e2234449de8ad119262ba2157c409209a0062156c19500310aae5d283352c6a09a464342a9954a02bc5b24203966e0aac59d820305565e5c59c8b3b1a220aa456a42abaf2e2ce42e88b310c5a2cba141c65100a1084e10985592f2d07be0f793408427156459b85591672084c56a828305531e4c05781ed153e25dc44688c92be61b043c29387042a454c9de8b02850713f466c827f8036455a109c5591672339427e8cd90426006c59d8563153e0c9c36d8cc10e7e4f1457642138ab22ce4688820380422a7a0f7c9651fc207b60f687212bea01420f6d5f90e4242ac57895f924da5b840cfc64f15d902be0578975058502be17b81ed015e07bc3ce8203033e10340578809240e1d44200887921724d0417b81ed03de1e7410180210e120c9c390897912ee25f449588ef200a43fc4cb821304fe447c237427f864e1c2401082f703da02bc20081ef0f3a080c43c8809268242e44be90050e4225e449590ff132e084c4bb88ef240e1d4476a42138426019c12f826505560aa423782830a0a02cc40f950a84271344183846f077a227444f88a110c2439c40996f9055209fc10d420388020c9c390842927ce56bc41d847f12f225dc3a98265075a11ac43d892b112e0e8485c830721fd07be057840103da067c17b83270e4226bc4d681ef21fe2bc4214883b08fe09941d6830708d507be0cf89391fc212ba057c19f015e00845aa40af83de084cb5f897912ea21ec49588a5055a02bc4e88203162502be0cf81ed02c21c24193879d00a61584b5f897910f624ac4ba88a506b2157c180855506ba1c5c3df84f10e120fbc8c480af055e546413d921f0db90d760cf81ed02c21c24193879d00a61584b5f897910f624ac4ba88a506b21c5c3eb95a886b32c044d08202855b084c14e87d7055a067c0f6821302c21c24193879d00a615842af8051053a1f5c1ac80d9132a425c1348fdb192a41cc1ae87fb0cca2ec21aed05b06ba37621acc1ed033e084c0b08709064e1e74029855f19b22ce438b8ac515aa57545764301934a080c58142ad8ffa1b6a109c1ef03da067c17b80210e42197c18086dd042643fc5b08721085a1e74b4c8979110225c4076887b055a25dc47784d11912096402583270b0a0d641fe83e908da447c873889f077a250464743e9aa1a05ec0b690e286b316143ce969912ee23bc21695c1275a5432180c43b06b207b40288021053a1f5c1ae830086b310ec14a81ed00a2110c14e8b6307d206542bc84ef2df907be0cf88b31fc257e420641ed833e1c8421781ed11663f8470641ed885e067c1ac81ed16ae0bdc3608e0f0a362cf48cb847a83db10bc3ce81ed2baa07bc200851b08ee11820f7c35900422dfa0f6c35905ee008457e842f0e425c7c4ba880912f2247443d8709064e1e7402984d108024d042358467217207b40f78265077a227c48a89c721cd146e20091cc88c310bc390971f12f221ec17b8709064e1e7402984d100421004b4a846b08ce) (ReplayFast.packedGroup 6 0x37246d184d30096059c6c080eb0132419a0b3c68513de12a46e140db9b16009c34081671b9209cc0d58d9d1b460d6c4c482df05ce036c6c041679b1636540b7892302b720d49664139818e36541288181024636a43428681039a072c6df8d8101d60ba4bf7882b10de233c11e8da304d63c3c6d9816f1b91048e34286810246137408680451b6604e46cb81812032156cbd2825104de37246d18d9d02b6371c0b78921124621ac430823f02ea0e3c6c58f6d1b7d056e0ad94c08273048c0228db30272500c6c581671b8e0b34bdb825104de36541228d9c82cf048c331807302bb19c46e54139824601146d984dd02b6371c331813882b704340c282cd0ab65e94128826f1b92368c1808d9c808b09d40224139824613740b38d8b0b7e04e418384d31b92156c0ae815b054d0c1e02b8c6e854f1314af78dc2827317c409184dd02ce362c2df88fd10ce243c0b78dc9027201bc0d941399b1604e403381b382ea058a0b3c5bf021a015c0bf86990ab6023cbd28db31b9209441378da31b3a0c046e381438f5a134c92c816e82475dcc6d98143060e048c2df8d971b8a371c33384cf01ee04e437581ad22b2252209ccdc700ae362c004c0390b3e31bc8a688f711f6002441a90e7076a04e20accd8b1b8e51d46ca41238286365c6e283071b8e199c07b80570d0a1a0ca018d8b007205646c0804702ce043c0918d95013206c4153416782b2360402394031b1600e40a18d971b8a0c1c6e38667099e03dcbb98db300ae059c0d697c100ae52f440a8dc904ba058e3478d9c82b305646bf81431b2e5dcc6d9809b19f2116c6df41598286365c6e2830702b236040f18167219a009c6ca8cf9036505666cb94031b1600e46e3866701ee015c023809302c605640b381ad1a62149c29491ef1b8505666cb8159024636541a8c1b100a1058e342868302c6059408781ad054f200415343078286365cbb98db31b8a015c3428683030a137c1838dc904ee0ae424a8d81020a011c6bf8037012617640b19403021e362c00b85930c3d0c1e0c280f700ae1a14341826509a20c1c6ce826f011e3ab40828d811afe011c01b9383012601b48bd8800860f099401d806d2f6e500c6ca8d8b048b5fc40ba4143aee636cc34082451b8e137c020835102863724731826f1b463674180924b280607340e58d8b1b7e36041ad82ed13110c0601d868100ca01b4be888d2848b04240c097731b66371402b86850d02133c12297a5011e368c128827704de012c6e48d9d02de00ec4908929121e01c4435881301da08f46bf8d8105be026c0e580da848b133c0c086830d02138426a8dc91b8605bc49088cb29d2129a0d9cdbf03660142022c4dd021a011211dc861227a4034a728d7f09fa28520bac68506b6086a0b7c6810f5a099426986d082d31a0c2d08488828709a41a8406d8bba370c026805700ca131ca89406b81ee03d46e28da904d21782032c6830d0216fc2ee8dc3098e129a02fc25504b236a40208dc880af015c6cb816d1b2205cc6c5811b02f236cc0bd8dc700da05a46be86830d02500c0a191390b7e164c2d68dc329e6370202bc06d00d61a0c02b80c71b2205ac0b78d8b1b6656ec180859310d222c4183405780ae36cc0be817502de371c6c591551b21015e6ca82451b160f040b58d9102ee371c089806500be015c0358d7d0d0a1a0c1a9878d047606b40e681cb1b7e360404c8803100e20a443397ef2936086c16f8da3264e3672122c06d1afa1a0c3408359119a09146c89403130216fc3c6836b094e17946e1424580be015c036806b02d21a143418171022a371c1ae824510be21a440088b1013202546c08d7f01fa531c27e84871b8216b426f921d045a023a1aed4ad1b950d66036806b0d0621844608245130250646c88593060f05c42448dc70b5a3702122c68506a60de412243018d0a43dc4938353048b086c6ce41b9805e51ba090c459036606e4716407386be0c043c6827f161609140908307154e2fb403989651aae4b846a187790b0e477c2d984992ef90c1e0908b69060209141cf807312ca5c643bf830680e70d641af865106ba1ea43e083010242091480883d300e50e7e13f8a0104890d7e1228b4f04fe2e34585435d84fe4d521acc27f0b550c1e7de8d42860309fc0908c1315ba2c2c5b48245060e0c04b2e8965202210849999298860f091456e878104fe0484609888316150c06544865102c109fe57a8b69024209145b587790ffe0ebc13f8aa705aa2b74393934103de1b744b58b6f11921114b00911d16cd09fe1d782450ef22da4057887f239e2dbc52d8b66842756e488b8c9084074ff496f87fc82631b0459091971685034e39187790e0a04c410980d313f25c644b688df12561d0c36086c3040654e455440d38e461de40299539153a09fc36086c315521adc934919723de2a84317864301a509fe3bc95390e0a1d0c49e88c92b5a2a62109d539156104c639187790e0a014c098821311360c1c3a1421391361c8c3bc87050e8624f449d893910122364b8c83ef11921de4ad683f506da10c4b0d9663088e1b74927805082631c8c3bc87050262084c3a1893d1276232440495ad26822b3a109c6c30d821c8c1098acf268225b446f820315ed084e36082130dba1c9c56991970c662b5a109c6c10e461de4109820311b6202497497192682))) (q (ReplayFast.packedGroup 6 0x232c01e80dd1b86048c0828d7f0126537a06ec6830d0214a425240cd916220f40238d9100ae2af205ccd7d04c20954131825b1b66368c6e48d9d2a02082434694ef0d5e0da40fc877480bf011c6c8804900ae06bc0da81b71b2a36046df81db1b5203d4038825504c6096c6d18dc901ba3672006c04b1b2e22c441e80471b2200346c581110b4256f2006c681008e364445f88cb01b6370c01e88b10096365c02f8d95107e209c463890f10ce012402b80b9010606246d9816f1b92019c038825d04ae09846ce8da31b5208243588c3b12a20b7c17c8dbf1b0206dc71f800d0199036e2e18df280cf1a1403380f501de36a46bf953d149e0a7410c8d9c817300f445f88b10096365c02f8d95090602e406d8d7f013a17c4a2c930303f2600ca50829921a9036e01e88bf1162012c6cb805f0172365446188211182215c02b80ef0be2120c33194b3260607dc04881ad06ad02e69908d9480bf20fc0238d910092015c34286830de606bc08a85bf0b8620046e18091013202546c08d7f0a9a03ec97f80df03ce36fc5ff8da305f241846d48dc901ea098c038404b918e21cc01e80d70096164c02f8dc70b42362c0c39321287a02e46ca405f918e21cc06b88c3104222c445f803d008e364402480570d0a1a0c06d8dc50272039408480fd020601c46d48d811afe017c130825b2916024c6d18db31b3a0a7440081330222362a09cc8bf007a0194bc941239162231c0238d910092015c34084d92066094403880ed01f236046d482b92f4a069c1378dc91b4636ccbe88d9c81b7063c463887301ae012c2c984e32ae9035e0238d910d02132c26484cd0982371c6e28dc91b86063c08581ab0d5a53146d18db31d163672025c8b1107a011c6c8804b265a362a025c8bf007a011c6c880491afa1a14341804b021e04744008d95013202546c08d7f00ca4e4a05cc353117e20fc4638867008e364402480571afa1a1434181151002026404a8d811afe521c9c9829d035a074410e81511b7e36741c883791b65012e01e8187116222fc09f80650096022633a8dca80cb011c6c880490d0a1a0c0e481d31b2a360408a823e8097011c6c8804900ae07ec88980e51b5201c4130825b1b660de46ce4047808e06040258dc10d02073c8b786eb256228bc6e18d8b0b7e371c2629283267a05a2023c04b1b8200f434286831b2e01940d680891b16078c0f281d91b0236fc6ca804701d202640899397100620a420f945c811301940d68d97009637046be86830d02046ca0185bf0bb2078c0f281d9227e178c2f48dc71b0236fc6ca8dc3099603a404c9283119a22f4460882b0912517482b949b0b260b7c6d48da3202a0df4565406d8b3a1222032cd97017201943758d8b0096370402b84cb0b4205a446088b111ee20f430394a30b7e43346ca40658dd6362c0258dc10d0201946e384cb0b4205a445f88b1119620f4a5195bd1b2a043c86695ef0b7e4a0c6e140658dd6362c06b8dc50cbe012c6e08057030a138c836924b0bba043c6e195090049012e0328dc5011201b40258d9701af199c05cca2f1b8d012e0258d9501121bac6c581231b52060491480b91b92035c09c8db310ca1a3c41c80da8173022495885bf0302048c6d480651b8a1a0c340826309a21d0436789211196129c8b78dc280db022437580651b8a048c6d4868101720604914806d122a219409c8dc904c613443a086ce8273362c06b8db304c206ca036c089017248a40c0804b1b2a1bac6c5883900da372406b8db30d1e036ea3e8d9c81af501c34780d680db20e404480b92562012c6ca86eb1b1600e40918da900ca371407c826300da4b346e340b98096365404486eb1b16048c6d48d97017220e4bb5846506a60f046d940b9811228bc0328dc51b8e133c4328915009602243758d8b024636a40ac85bf274a36cc130816f02ea058c6e4404b81121bac6c58039024636a40328dc501f2015c06391cb269643346cb8db31b8e16fc3338261099e0c1c47e88fb10ce243c52590e702ea05bc6e1804b1b3a372405c8da28113048c6d481cf02cd01960918da909ba02246e381391b2e406406382511b2a0a9c0d681cd039636fc6c082e901d60264066882b117a218c43780db1b4609ac133826d1b6636746e4817500ca500c6c542a78cf213749229018827302246e38a2f0112371c26e81390cbe578404485d91b8d04e60448dc702723d5c6c54139824636a407a80891b8e04e42c9949c841f02546bf413980ae06b40fb8857106a528ca5a8d94811313740918da90272365c044820f054e060c12242cd8d061a042628d32854f365c0479119020236541a88d8082cf059c6cb420f8272365c0918da902cf07940b341e188ea14ec34394f10d62083c299870081b71a1434081e08113048c6d481391b2e022406d8dc904f209120f0c23d05ca0b9c6df81e11b01036e12884d301b6368c135824588ca36ca06dc1ad01ea015c06d8d8103c2059e22e8dbe81b7012c342868105ce08f4435886f100a20ac00080cc8113094404480850272365c26e81231b521a14341911902be05943758d95004e043c2df8d8b01b600e46d9860b1e8237246d184d30096059c8b38d81047f0264400413989ba048c6d480570d0a1a0c0c09019018e042c1288d9502724ac491486eb0b7e009c0878d8b0072036c6d9860b1e82) (q (ReplayFast.packedGroup 6 0x15c6be85df29ee09446c080ed2a0e370c261951301b9022633793ca80bf00346e080011b8e063c26f822e801f16b4add40019b8a011c6c885f1001e365c00080df0112044408a814d1b16017c6ca4089801e365c0008dc501ae02d40448d8b099e5e6a044c5f101be06b426780471b22015c330805f1b2a06ec6c080f911ea0224bbc40f9808e36440248d7d0d0a1a0c4009393041d017e3308187099e015cadd90f70b260d4c02f860681bf06b40068dc1008e36446be8039007600dc6c58d9d1afe040c9c98d8103763654add90f7023a53ac04e89250b621634110868a81af00040078d97008e364406b8d81037602d66ca95bf1b9500060078d971b8a011c6c88661000204546ca81c901122a2202fc661099e00346e080471b22012402b88f511ee23ec465913d11d201b46e184d500be150cb388d7f01ca042407e850521ce36a46c08569064602d202fc8fd10ce23fc0238d910092015c342825100e2086c07c8d9d04de36a2000cdc50cc2003c6cb805f1b16061c267800d1b82011c6c8804900ae037c6c080fd01ae020460d8101108a20fc2c9800111a256ec0368d951b860254b388d7f04a2051cad1822d0b5236a2080c187001a37040238d9100921a1434180811836210442285931006234401d803700da36740918d7e81bf3714330800f1b2e017c6c58187099e00346e080471b22037c07d803b006e36746bf81030202020460d88450b26128c091c22909aa370a080c00f1b2e00dc6bf85bf0112066207dc0ed001a37040238d910092015c34286831006036c42085270a52054c6e185bf23dd037e330805f1b16133c2f8800d1b82011c6c88d7d0122024c04c8d7f1b2a56ec08e94eb2a7e164c2d8868b09fa124c2468519183637c414685bf20be370a02fc00d1b82011c6c880490072044402f85bf0b86035c6e18d8109aa47bc102905d01da149c06d8093013235fc6ca94eb2a7e07242a940db8d0a1a0cb9a405f808e36442678959109223fc3308306801f371426780f70cce003c6c5803901b635fc02f859f008e532c6c8405f808e36440d681b500be360446a92ff00da15346e140db808e364401c805701b623fc06f81b51b02035c63740df808e364408880390092015c342868303ee215441f880112b2024c06b8d8081b7015c42e805f03ed003e0238d91001e06bc0da8d952456360206bc00d1b82011c6c885bf0b86518c6e1400f9b8a003c33380f7099e00346e080471b22035c2c991430b7e170c6e1946323de3604293864901b6209c42a8a2881b7011c6c8949329a2365487c8d7e81af003c33380f7099e00346e080471b22015c0fb8855119601b46e194e509fa44c429391ef0c8a0142036c6830d02170c253400f8cce01ca006c683001a003c6e384cb00d9019ea3f937701b5003e006868300ce371427180df1b2e063c33c800f2a121222007c0671b8a138c06f8d97031e042c0478251001e362c26684c101ae37246e1886d0d5a53144308db302ea367206fc0671b8a011c6c8800f1b16044400686830096037c32f85a32aee01a4244404b808e012c6c840df801e362c0338dc509c6011c6c880df00fa36ca06fc00f1b1600340238d910d06168c24489f728a64aac2668dc3072616fc6e490611b45019e341800d001e362c2d195ce801f003402b8d7d0d06062c0078dc9099a121c24484fd0b26019c6cb80df1b6601ac6e2850301ee35fc0a092bb1b4a431c016802706a60de414e80c128ce367410b80850f56092c6d140df801e372413280671b2e1a0c00684cd0912164c24384fd031600f40238d9100921a14c0381412576365408780df1b8a140c4f98d7f1006531c04c8d8081bf138c31186772ac6151a033c683001a003c6e484cd0912164c24384fd0dde141c6bf400f8316003c0338dc50d060034244859300d72afc6e5406780ce370c341800d001e12242c9848709fa062c0238d910a0635fc37793211b2e3654a6381af1b025694a7640678d06003400784890b26062c6be85db1b49003e273818b0d0a01bc26484c11b8a370c2ad8da9001e365c06b810b10da023ca6288611b3a086c10c8353053a0a8ca138d7e801f011c6c8800f009706bc0da8d952b0e3602007c18b0ab636a40078d8127be0912007c18b0ab636a427380471b22012c2e292fb1b66003c6d1404b8d0a1a040838d7f1d7a368c173882f0479003601e80471b22231c45f88b110e6209c41e804b1b2e003425f806f0996132426684c11b8e37146e48dc300ce36a40358d8b019a04040838d811afe06d463e94d105be0b9c29384b71b4501ae41f80471b2201243428683022201ac40081ad036a02444f78d80819b011c6c886850d02062c2e292fb1b665cbc6d1406b808e3644a2a800b06a60e94a808db280cf00342668dc9099237142658dc7116220f40238d9100ae156c0c58abd1b1500360258d97117e20fc4638867116200f40238d91001a371c02f80cd1b16062c06f80e501ea03dc03580671b5237146d18d950d6a08ac6d940df819a362c01e88b1001a371c0238d910092015c03880df1b52098412a826304b636cc6d18dc91b3a3cfc1bc92c881bf011c6c8804900ae22c401e807104a200346e380cd1b16062c46085e11b8a037c6c08ead09ce3724bb8825f1b46367417c932681bf00346e380cd1b16062c4618821117e) (ReplayFast.packedGroup 6 0x64426f822f1dda16fc26f8f2700ca540ca6b406b89be0614a7e406789be019c0c5861e80cf137c0448f2700ca019c0c8861e80cf3a1410a8f9322d64cdc827406581ee03bc0748fb51c0a394c28a91ae80833ed4702818d021223140328fb91cda182c0208fb31f623edc281859d00ad01964628fb51c0a03cc1a2827500ce3d240328fb728f24b1c76140679c0a3ed41a2827500d602d4033406b904620b47da8e0501e60d140c68fb300da137c7d8850329b601aa036cfb304ea01b474280b586f24782036cfb7105a3ed470280f3006e06340bb961521f63d7410490711f5e02d4035ceed00d601b205ac823105a38148359263053a0ccc729406d972206b40e394d11ca501ae29385292a86394a033c8c5097e136426a8fb12a66140c2454065897e136426f8fb31f6211cc281848680c71a742e98eef27223622030c4c509963ecc23a8fb080bf3ee435782090d1a09b46e7810f0256049c7768ec300be01843ba82112a0253c434f90031f6e3ecc033818d035e3c9a030c2091f72017c3578dcf0d1a049c76193291d0a009c2418dcd000215fc3b9858b079253bc5298fb72a663ecc99a85c30c1224c463b405f9b9e1abc9948e850d1a049c761816b021e009c104848306a60da41bd858b079253bc5298fb72a663ecc732813708e620e4462848880bb2e1c98d405788e61304242404b89ca15b40474047810604f40a29028802f1c4c3c5849927de465c81590ec801b19f472440018002003402b804b1b2e01740fe400d801a371c02f80471b2201846c58111002e000402586731b2d01760068dc700be011c6c880611b1604440d68081108220d41294057808e36440308d8b022200346e3805f002f020442080471b2201846c58835001a094c6e3400d801a370400084dd00ae360402e80171439017600080570a82360202bc6830d0a011c6c880611b16044402e804900c635fc0498803108220a440080651b86000402b806b00da2564a2a8c7d0b7e127c16f89f104a208d46d18247264e00a46ce80b904ba36a435a8db280db000433581ad00964eac6cb406b8d061a140238d9100c2362c088805d0092018c6bf80931006233407380651b86000434080db0956012c2df94c11b2d0196000800d07ca3702031c00d1b82000426e8515002e580a030c00d1b8201842d6818b00d60002030cdc700c2018c6bf406180c2017c000800d1b82011c6c88515201a1bbc6868dc31b2e3654262829f00d9018e03080631b3a01940318d9d001a37046d980cd016a018402f80570286198c9c58d96819b01740068dc1008e364402486850d06043c08e868f1b2a372404a892d02dd02d63478dc880cb0de4a0c4063801a370400084dd00c6096c12e8da91b66043434c406380c201740068dc1000213740238d910092015c342868300ca197c3318d972b76365408a809500c620042fd89f1043e3602032c05f0002015c0328dc909a6050c6d980b511f60574bbc40b580ba00346e0800109ba011c6c8804900ae439c8d480e50d3236a2032c06100ba00040068dc1008e364402486850d061a040328db3016a365c08581872b763c3c6ca8da3022a0254aa38e8a816b017c02e8001001a37040238d910092015c6be804b01de0b340ab8dc3072607846d1406580c2017c02e800d1b82000426e80471b22012402b81890d5a17142ad8d9701ca36a402582cd03ee370c11d885680c3017c000800d1b82011c6c880571afa1a14340859300ca35fc05a8d970096198c0778061228607dc6e1806f09a6215442b8dc903c221ac430868f1b463674745821b1b660d4c73040b58b2601946bf80631b2a5e24000406380be01740068dc1000213740238d9100921a14341811500c602546cb8803108202040dd8d8100d319cc10f4065801a37042c9805f00ba000426e80471b22012434286830a2a34346ca811500c6365c0c3942d0a8654449598d9d04a2024414e86e480bf16fc02f40638cc6535c03497aa80c31314256806c80bf00040068dc1008e02d46c8405d800200346e080471b2200e401d803700c2018c02e8d8b1b3a35fca168d970096017c6e380650b26198c00185bf016b170c0eb8dc280cb00346e080010072362c01d8d9d006e35fc02f8dc7020e145434089bd09ba011c6c8900d1c723c8c3478dc303520ecc6e485c31b661eb452e405f820e13740c585ad1c72023a007c7ab0c3d00060078d971b8a19940008dc700e6005e3368dca801f00346e080011b8e137c6e280471b22012402b86850d06063c0078d95022a005c6bf803701e602544018801106620740328d8101fa023c128805f1022362c26194db2636570c6e14065808e364408a81bb01f5017e3418685008e36440078d95022a005c6bf803700920254401886d1b8a03cc0068dc10002371c26f8057010a094440880cd09a2372200bc0011b8e063c0068dc109be35f408185df002e362c2d68147045208b46d2860b2769005e0008dc7008e36440078d95022a012402b86850d0600e402f8593026a005c41980991b0219bc03294d2801f003c05a8d7e801f00046e3800d1b82017c2c980471b22003c6c58111031e137c6e2804900ae1a1434080f30c7e04d46c0883301fa3054435808f05be094411e93811b4613447878dc8816b00046e3800d1b82003c6c5803909be37140238d910092))))) (q (q (q (ReplayFast.packedGroup 6 0x149c19480df1dd9024e793805b0cbe001c761816d1f6e19fc2aa80932b0e3bb40d794d7286a16fc2e185071f6602c60eb8fb08127001c7618f2702da37340008e53048644ec04981f710aa215c413913d019e54a405884eb0e62142413e8819222a14ac26285c322850056793805b0cbe003c2c980071d8605b402480151f6a19fc0c585ad0c2a183c7d884c90a02037477681af226200b4293847108e635ba06ec0151f6a003c33f85ad1f621404307861503163c9c02d865f0b26001c761816d009200b423884731f6612d432490f8805b132424295d711820944472808f0ad204141948010802b3c9c02d865f001e164c0038ec302da373c3358fb7005a535c77694cd013a3434121951109fa3ec4a7a84cb002a306a016c66b1f6e003c0038ec30b7e170c7d9853909ae12d43c59124801f001c7618f2702da01240078fb7005a3bb40d780dd0cbe016ca6b947703ee16fc2e1885710b2216c7d9913d118223e433f81d709ae3ec4265859d1a9629c4a2f83b11c0a09447c98107035103760078f2701af035c7db402d801e3edc793802d01af198c039402d800e003c33f95870486588402881df1e71003e0c58f2701ba003c7d898071dda137c02d865f000e3b0ca1594d6801f373c61e80dd0cd63ed428084c9007a120c793805b0cbe062c0038ec302da01246e78141300e3694017802d1dda53b400781af1f721d147d9913104c6096429480d681bf5ee47ba40dd8c32036e6e78c3c801f13640079658809f001c76194ef20c2013a06bce531eea407c7ae405b81ee016c7da40b98a0a381204dcf2709fa14542318e0480d703bc05c8e0480b703d407780e900b63dd47028e530ad6026a02dcdcf01ea03bc0748f751c0a394ca6394410a1e145c17a40598f1a47a2026c2551eb9001e00381cf145e001c0e7804d00b238140798fb50ce6153a02cc04d000e06040e78dcf01b6523c3398e5301da3ed2026cfb7000e073c0358e050dd63a142cf80dd1dda3a1408980591f2605f402d8fb3009a13149c0806d004a3ec202dc0dd1dda044c003810300b23e4c0be81812a2a035c02d938104a2099464d8fb880d701647c98fb702fa037477680070302073c06f8fb30bd2035ca97914f005e043c74293191f6a03c402e85031f6201ac036938081e300dc7c98fb702fa164ca99806b28c601b4a728e53102213f4abc40df81ba3bb401b80591f263edc0be8007039e013426280df21ce20e437592cd1d09037e06e8eed012a01647c980070302073c13082650dd601b47ba8fb90012156c7da40dd818e001a06dc073231e3f4a02cc007039e4b1c042904680133ec4a9995a6800f3c9c004800722da3ebc0c1845d28863dd2003c0dd00a23c9c0f880091e4e03c407c8fb3000e5ca477697bb00b203fc72980df02e6036a06fc1f710aa209c08040599e4e002400397291dda5eec8b68faf01e23edc0bd81f710aa209c02c8e530132280c82b949b05be3dd47ae827527da5b2202cc1e300a1001e07c8fb300123c9c0788f9302f203ec7db80d7023615340f194631e124bfcaf28fb12a663ed470280df00b2001a08dc0f91f6603ec7db80d71e4e0024078805b2806037a07dcf271f2605e407c8fb3001203c4a5a8eed01f607dc42a882701fe394c080d2d70a4e5ce207fc4d903c651bc017906c81f752d477684d900123c9c0d681b120da06e472940f981f25f240808f9301f252d477680fb1d0a044c7938173030a03c4a0481f720de45ac42a88590b26209c9a3949d1f723ed427382732a3e023c2328e5301fe3dd2080c0f9296a3bb407d8e8502263c9c0b98039030a002407897bb03ee41bc42a885b0b26209ca4e94ef1f6a3ee4a8f8a4b21f6098c72982511eba3dd475682f92b2903ee004940281f30024a018fb7098a3c9c0bd804d001203c474280df2e523bb4bdd81f702b6215a036cf9304ba01b206fcfb71d0a167c79380391f2611947ba817b01be439c897883913cd037e7c9825704ba3d747a4820920e23ce2036c06d1e9101160bd8c410c0d002602280df0bb23edc2f48fb31e4e03c43318f931d0a3edc2628f2702f616fc004404581be3a142ec8fb70bd23ecc2628f2702f616fc07880f9035a07640f286451dda3ebc4a4811308ba23847ba80451f6254cc01240f98b7e17642f48fb31f6e131406f8e851e4e3edc331859f229a043c8e440df8236178c2f58dcf1e4e03c42df85d91f6e17a47d984c501be0df42c986eb035a198c8a140f181ee03bc0748fb51c0a508472940df82fe046c0af80dd83ca3ce206dd4031d09035e267806126323ed2066c1710b863ec47dc84c7006e01240668f7513ee182445f88b1119637cc6c1869f0d421b242938f5d00e251840738e52819b131c01b80f104c6204446089f681374a8c14e809b1b9e3d4415b82c91e9214dca20857705be0be47dc86b31eba3ecc103958f26264e2205ccdcf01ee03d40748fb51eea394ca6394870e36143c15b853705ea510205ac2492c8101b67c982650d1e3ee2035c04d00b6518c7d9406781e6039c7da8065843e394a01dc4df00ca01ac01d4065a38e19ac7da84d109863ee47d985d529dd00ee761806703223a1401d84df00da02d479380650c46197c32286410172094412d808f1eea03fc121805081733c9c761816b0092543412192c5233102d60c8822e80db) (ReplayFast.packedGroup 6 0x23ac2b38527000e3b0c4108843022a003c01381ad28fe3ecc8f78fb10a3a167458c4027804e3bb2017cfdf060a013400840278006001c761938b00a2009c0dd96b51ca500b62aa8fd3002a3bb40078003000e3b0c6e78199005a051cab1803500064e2c0178fb7001e19240e9851f1ca614a47d991ef096a572c7d892cb2d5e16745a3402d8aaa3f4c007800303323edc26780151dda061c2c9802d0ed21e342d8813f005e009c92986ff07d601040ea864b007a3ebcbed943f084631a47c94041aaa2000a016c5930aaa3f4c007800303323edc26780151dda061c0038ec31b9e00b409f91b1005e009c08b80c1092613f401e93931ca606ec6f888e32da23eca01ec0071d8606b4324979f096a5502016c5930aaa3f4c00780030332001c7618fb702e20054776804906a600b401e81ad03aa19240e980a71f5e394c2e180ed1f6644948f795cb1f623ee42808c311e920de47c996af04ca37e201eceed000e3b0c6e78035a726394c0dd8050805b19ec1a3807907d5005600a80030392554200ac003039256ec87b878d001e021c072810901fa040c0088e531c0a00dc28280150cde07f200ac5930aaa001c76180491f6e3f4c0b884cf1be23ecc89284b9096a149c0678f72801f000c007802d002a43dc02c95ba802b3bb40078fb1005a3edc26580071d8605c42df8003007a197c2ce8607006a23dc702913d002900f67768041000e3b0c08a800f1f6200b47db84cb0b7e000c01e8c1b2ef63f4a020c02d1f6e003c2ce8fb0805b036c2d787d10c1e003c001802d2ef63ed2016c60f2efa15549a4851c801f000c007866f0006003c2d684df030e188a007c0071d863edc0b885bf000601240078e05006e00b402b865f0ce63ed426780f32182181c03688f711f6010489e8011002a096c77689271e91015e016800f1c0a3edc2df800300ae01cc7e9805f2f123bb202fc003000e3b0c0c38115012a0204422882d231e000c0c381d303aa394c7d780e718fa526c1748f5d1eea04241348e172ce213747d994991f69015e7db80071d8606b402f80651dda06ec02b8e5280cb00dc0038ec302e2000c02490f72f123ed488980f321820044036825b06f23d2202fc003007a3bb4bc48fd2805b003c7028037000e3b0c7db81710b7e000c0c380490b2656ec7768115005a197c2fd805f02161374047806704a2201441f80810376019202fc65f000e3b0c00195bb1dda045401b8fb702e216fc0c380491f6a03cc01e8081108a439c12883c700d900f600180071d8606b40dd81fb01fa394a016c0030b2656ec776800f1c0a00dc0038ec31f6e05c4024802d035a06ec0de8e531f5e00f402b86730c8200547da92af1fbe208407983050022013440a405785c2000a01ec4bf099e01a47da402d800e3b0c00185932b763bb408a800f1c0a3edc2df8081108244f4ba48015812a19cc7da850501e602ca007cfb70006061c081800f002a00b401a85932b76051c85b95632c3e484c3228a04806b00542df8003000e3b0cbcf8c1b1dda043c0e492a6805b000c0c3865f1fa6463c32793e8802b001c7618dcf035a4e4c72990f909ed003e00184cf1f6a19cca0940039e4e003c2c9806b01ba000c2df80151f6a00b47d885ad1f6e23842679142805b00547da80031e4e01ac049800f0b26001c761816d0092017c7db818b0baa18447d986650a0211cc0164015800616fc793806b0126003c2c980071d8605b40248107002a3ec401e805f00ae3edc0c585d50c22023c7d9825114c2201427e883f1a1a3f2200ac00301ba024c00a800f1e4e16b49f48fb70c9e00d202bc4cb09823edc2ea8fb28007003c79380031f6e062c2d68fb101ae19947da8057099a13047dc8a631f65015e0018fb70316024c793800f01ae19947da810709c6023c12885ad1f6200f40358593000e3b0c0b68049102a01c441588b101be13f402b84851f6611c4a5540df80063edc79380d70cca3ed4271806b012600540038ec3298e3434a078e5306063bb206bc0dd002a0582001c0dd1e4e01ac0498015001e164c2f8805f1f6218e433180d71512000c32984cf27d23ed206ec0931e4e001c7618dcf035e090ca668eec8007001c7618a890006194c2e191ef1f65035e02f8fb1012601b406e80d71f710376131825f04b23dd47a48f5d058204ca06bc05f1f6201b479386630126005400384e12196090c0b0405f8be23c9c0358093001e164c0038ec302da120c265805f1eea041406b80dd1f26062406f8e6d0b8e3ecc47085c308e65eaca7a8eed09fa4c5a06fcfb904be09647a48f5d06f23cda06ec093020a373c132825d04ae3ee47a48f5d0582082417d932e80bf3c9c07a80d704c2017c7c940d78126003c2c98f270cc6001c7618f2702da0124a2f885b007a30dc0fb8fb3035a2774121405f84c6096c12a8f491eba0de402f91bc819f098c12a8fb90d623d72049cf27002a035c0079489002a164c7938007031616b47d880930cca3ed427180cf043e090a067cf270cca3ed47028507000e3b0c0678eed022a02544078821103a210c461884b0de6015c0cd85bf1f6618bc29c9133014a2dea067d5871ca654a441088c300ae3c147d9409380e600560078593000e3b0c793816d0092197c02d80151c0a024c2d6866b1f6238247da84c91e664ecc42b88e503ee159c2b481af0486)) (q (ReplayFast.packedGroup 6 0x1f0c0e1402f8c962ae2016c443194d009e21a82da804b09242fb40159c6238ea005c05324dd002624c90d90e264fbc2b74007811a18442c640038006001c0358f26800f000c0728dcf000e394c07680e701d63ed47028f750ce600249af853e80133a244ed82b72671001e6e7800703a64e4a003c0031c0a03ccbe98fb48007002c0138fd3004e002c7db8a5f004e197c0018f611f65000e004800b1f6e001c76180031d0a04440b58049098a170c00a9381005e042c0168fb1000e3b0c0018e85022205ac012402f80063a140038ec304864aaa016c4dd00790026013865f00163edc00484bf099e087c7da4009804e197c005802f1f6600c47da88e103a6440c07e8dcf1dda002429393931c0a00d4016802700163edc0018e85000e3b0c01e811102d600e40248095270200ec23885fe801303f40058fb7000e3b0c0018e852d6a4bfc01580911c0a002401a803b007b0944036818d011d00ee088816b00720124ac99504806b03f4013865f21a500c60058fb7000e3b0c32f80030a8200c40e992ff043e381426e84e52a660332018c00b17e500be013865f0a7a009c0058fd2805b002c0038ec300063a140b58fb12a66140c02e402780163edc0018e85004e167c0058fb7000e3b0c0018e85022205ac6e7914d026a4aac26784cb09a613140308833035a3ed47d88fb91f661a1c41f853b02aa07847ae839707263ebc7c983dd0d5a090a013c00b1f6e001c76180031d0a04440b580490b7e170c7d98015026a20e4013949128be02c47da4027800e3b0c0018e85022205ac00a8135107a23fc41c88e900163edc2e18fb30b7e01bc30680271e4e00b4a29802f1f265abc12b82b11eb900be0d6806f04a206340178fb904c61b347ba8109204e59c43398fb123223ed2017c18d000e3b0c0018e85022205ac35684db1f6a31642a18e530c7e3812016c251076248d47c94027802a001c76180031d0a044483781eb00163edc0038ec30b863ecc0d68243035e06dc2a68eed1f5e00bc8da401580163edc001859f1d09002e0038ec300063a14088816b1b9a000400a865f004e3c9c02d802d006241bc0fb859310aa215c41f883512b2515400585bf0b021e0c19f83a727d63e4c44494ef06c2097c7dc4031802a00c401a866b1f6900d60168015004e3c9c02d865f000e3b0c0018e85022205ac26184d11f663ee483781f70b26215441f895928aa16fc0274031805a00540138f2700b6197c0038ec300063a140b5803900925432016c015004e3c9c02d865f000e3b0c0018e8502d600e40248243035e06dc7768faf005a076c7da8011006200d4232881521ce0b4c7c988e71072164c2d1819100163ec41a984df007654047a48fb904e241dc96d80b8806b009c79380071d8606bc776802d1f6a090c26184c91f661a247d8403184aa096c7ae960b1e91009e3378015806a00f400a8fb5000e3b0c0018e8502d6009c0c78f051f665744729852903fa06b40e480311dda40241d591351f2501060f88072806b00f401a80151f6a001c76180031d0a04440b58049270212fc26184c91f663ec42ea946326ae090c793866520dd00f600a8fb501ee3c9c00a8fb501ca03b4b3381d31ca500d60018e85007a137c01a403d8b2653fc0134031800e3b0c0018e85022205ac2df85d502a63ecc42284c30945009e00a8fb51e4e1994039401589c6005477680071d86000c74280271e4e06bc039805100d600c47c9845b00863ebc0f38e53013200f42d1862b0c6e3ec455994db0136149ca078e04807b005477680271e4e000c0038ec3035e01440188f9308b63ebc0f38e5301323a140b58fcd074a0ebcaa797831d8d00c60138f2709c600540018eed000e3b0c0d7807d1d09009e8d2818f09c6001c76180031d0a06b4af14015af1e00542df80031d0a001c761802d2556009c0188e050a2a00d62d18fb0806313f40038ec300063a14088816b02a6210489e95290061009e00a85bf000e3b0c0018e85005a4aac2c980271a1d00c6ac38e52804f00542df802709c6000c74280071d86188c0c781911f2600b4a198884805b001cac38242804f138c0018e85000e3b0c2c993fd2556382cab48242802b561c27180072f1e3c9c121805103be3ebc00a85932142290a00acfaf000e3b0c0018e8528a60e447c986b51d89003e5ab862f1699000e001800f2af63ed2007c00f002a3bb401380e50006042400880fd1ca6040c7028037005a3edc26780350a4e021c2948fb3096a00c40038ec30376021401e945d24820b7c1238f5c807b000c01381031c0a003c00a8eed01ca042400880fd1ca600dc0168fb7099e00d429385291f6647bc7d88f17105244f4a6f4035800e3b0c0dd8115292620ac421959328fe098c12a8fb31f7241847ae402d802a3bb4001802701fa040c78b8e051ca6021c2aa800f000e3b0c337808922c6164c7d88e0924be149c29491751f6611c4a674027804e000c337802d1ca6005477680071d8600d4a4b93491c0900d600180270cde00b4729800f0a4e14a432b86551f66075404b402d804e000c0c381d322d1009e7db84cf000e3b0c0b880151dda1554001818700923f4c0168e05006e141407994db1042209447c881511d609442b4808f004e164c303860d0b861b347d984db1f71009e7db84cf1c0a03cc28285551fa6005477694db104a) (q (ReplayFast.packedGroup 6 0x4a543258125019a0142067ced71d423c6c78c8f311e3e170cbd0403b807637da066ce911dd2585c78c403380660f0203dd767062900ce06d864b019e0d1c3f5961b0f1a1fd43e086710c8e1f8c32187e7025600cc83490b503464a9404e80cd01ae511418a8fdb04d20cec04384b500a20374a4f8d230a3a024c03d80dfaede06d492140dda58a28c206bc0a900a1033637593d7146102a619a80d680671f8c90c878d0f8204ac32186470ce21facb0d829501520f8414c92150aa20cd401989cf08f257947b880d70199036e3f5961b019e192c06983350c8e190c8da90cd00a2035e02b89de81a71fac11395e706fe190c3c6866d0fc6486469683670b6a1a4460540cf8c961fac1a383ed252a586c3c687c100a2033c3239214819f0cd44eb8a270242015c7b240cd8fea1f5c90480ab2905024e0498b390c6a2c5a060d80705e102e604592cb1a75011e0238aa0816716ec0394093963a014c5af400b8016024c44340b180e2012c86c401f803e4472050c6ff05360a64240400b8016221a04dc4231535025e20a80028127014c594408d9a8e10a484f40898dba49e42128afe81030c2c03fcecd0db901f60df80a080f30a5cb52958b062101d65df8b0c80d706843328eae80d349bc5944047955601ac0348073008e2ac402a84991ffa01c427a80792b7201d40419123206e147203cc62f155d01d624c878b0e264fbc7fe95b90426445c62b4071a32e126438990d90a4613949b7406b808e2ac43e084f10e721c4c24c806b233901a60238ab100d2191c54f4069808e2ac49178aaf00d22a8c0388aa908be2ab2038c78b008e2ac405284990b66162c08b90211ffa149c02a873300b62ab410480d30492310a034c0470c862ac2023caab00d22abc6f68aad232e1b047fe84990e421e4c86f877912f225dc49588c90e861ebc60e85550be2162c86c851d0b6a09240238227027d01a6adc87d7155a01a43be802f04063242034caab155a437c4bb88c90f26465c36095b925da1ebc2f88c9103fd01565af806d16ca01a45b187172106084c02a406b9d12148a02ac06916c64ff40368b6508fa2d845528b5f00d62d342fc87870e2e420cadc9117204200bc3be925716ba3ff402a87a70e6601be9ff805a80d71c5c84195b9222e1e1c15e406980da2d943e08b61154a1de40358b4d0b0e1ea40378965202201c403485872432263c584833d0ee24efa038c3fb08062c2490c802e80df3fec970802f07f60e62035cb5f16c22a94035877927724fd2035cb5f16c21de40368b65154a1c8c597864700e601ac7cf895480db2d7c0578aa480d74ee487a40698f1612647fe820d1d0d00be032802f15a10196571803d95c201a4572806515b600f456a801d15ce1e4cb70897510121de4b8c863315ae25dc46486d913f101a600e8ae700ca2b840578a970f0a1802032c03d15a6014c57040618c5a01ca01ec01d15ce2b840178ad1007a2b9405787d5152d00f601e807315b618d43198ad3233e2b5a01ec02f15a2197c0348ae1003a2b9c0578fd1152d00be94d801d95c62b8403580730c8e00bc028803d00d611f457287790fae01840328ad7003a2b643e08ad500a61c8c22f8ad327ea2b7c54b87a70e661fac56d835515a2428c62883370bce1e2c3ba402f805e01ae00e80a500ca2b5c01e8ad90f82197c2fc87ff0f0e01ac3298ad500a6157c56990211ffa126456d85b3022e16d4821858b23622b7c891873300b639a410486a280d700f400e80a500a207f497c87eb1e56109c5674065807a1f5c05580650ffd00f65678ae315b601ac028803d15a210cc1a1801d15b2053c2c287b6807b2b843eb803c80d701ac3298ad480d706b400e82f7159e01ac36e801d15b22b842af85270e4601bc56f806d09de2b6a037c6dd0cbe2b840298ad3003a029488e844715a20c8418f801115ca163c52893fd06de3f5a036c4a112362882035c01d15b22b842af955b0f4e2b8c56f925b15b5007600e864300e50076328864d15c2014c5698adb0cbe1ea43178ae50c562b5c3c385872b72342400e406995ca18bc56d406789e2465c7fe8fab1a06429a032cd9b08f9018657387c115c61b043618adf0e661e9c35c86b70466018436e8acf00ca1e642928ad10c0658241a1841d15ae2a5c1cd919729b2225456984e92176014c32984b300a201d4b818ada80c31b045738ae30d862b7c3d3873300c21ae2032c6c115ce2b8c3618adf0d6e1e9c399844500ca35ec3ff96eb0832190c323866d15ae1c348dd406595ce2b8c3618adf052a1b0435b87330f8653542a2805315a6465c2be96eb15ad018606a8acf15c60b7c993909915ca5bac3bc96a315ae0b3c54b403d95c62b9c3e1803d0d821b0c56f911d0e661e9c35c86b7088e1114912932700a20f0402c940d059e0354190828f0e2a51a400882ff0bd24a5c5c8970a807b2b9c3e18acf007a2b7c88e87330f4e111c222922500a20f04292805906420a3c38a8011172e4a5c5c8970b1e42059432192f8807b2b9c5678ae30782149401e92250dba1ea42228ad9014a3e747d484270bf20bda02fcb2700a62dea02dc6bf2b961ae202cc33500ae0042010cb2516462a740108b2880af1b7427684fa809f194cb5c404d8c861b7a021c7f109f100f621283be8077199464640278f3e009a01cc77d1cfd00d6ab5807e8063) (ReplayFast.packedGroup 6 0x477418740e39f52167c74140e1968a014c58c40ab81562be206fc5b5022e42ca06ec06d16c9035e1438b448037006c8ab40d3866a144201ecb29015e2a72013c6c307cd006e00d803d16f2009c14440cd80a62c92013d3dd007a34445718b790e42007432f83ef08162bec0f680d5138a2724936808d0d2e2c4419f8d1312f2009c3748d29136622b4666831706560ca446f823300a205b436e8a0304f61bb4196950d166e1574297403da7ba03343e58ac51a2200f473340cd8f92007406687610846034c015968f046e2bba069d6e7019b1f2401e80cd161e4ef455540cd8f961f241f7803d01a64ef454b80cd1531034e3e587c907de00f457480cd00562f82066cdab2bf100f605780cd27ba0fbc3e487cb0812034c57c8793007a014464989772409034e0178af92d521b7464984290f2622dc4bb89b7213a0c5c84b909a819b02bc00e88868083010402840ab975a180c5e040a98fee00743ff40a395c60f2c2108197253222ac48495ab20b22d1a04bc93324c1010e8838096807f010c008402b9a2200ba00ec7f5003a00ac01f40858f320ebc1a1877907ea1704b8392e9112a22d44aa83a107360eec23384692b5a095407a864314b21d3a01fcb7915f22dec2e0864316a500ae00e803f0fae02ac01587f50f82197c054864b019a107405180d30f1a190c0f480d72c56021405340d7a2fe0bba069c01d015203341d7841d0fea00ac1e08a3f0826033a066c7f515fa02a400e864b0c860fd43828d1512ca0bbc323842107ea033465187df194903361aa8af28153192c3fa801d16fe0fd405487772e3225948088b6107ea2bec20e924d032e0142054c02b007e00743e0864303d22d8457d8b55083a01440cb808481470fd43bc971912de40144b2901112d6225c9e980a8803b192c0158b11007e1fd4015801d01a603348838ae90ef25c644b588c9075e56b436091970146109c8e78a9a81a72de46828c9917de1de46a4896b0eae232466d93b92b590076325802b003a2c42042c14f010900760158ae90056007458740cf8fd63e3200ec05100562c24321802b014e109c01f801d0f1a03343e0864303d200ac0a780850c6a3ffc0e240cd805658a200ec02b0fea00743bc877d18e5007601587f5003a028c21380cf019a1d5c66e40cf8eae31aa066c3af072a4d02051c757174d007601f802b0fea007467f86430de90076051895510124d0400e40a38f321b6201fc7d7015600ac58282c3007e1f5c05587f50f82028c57c8b9d19661c143bc83f50f8e2b044b28c2320221cec59f83f508420d540cb91051942488431a827b17ca0f1458c40a385861f5c05587f50cbe47fc20e83430f320ebc3bc83f50b825c1c9748895116a25544f1839d0742119c23495ad04c603d426985ed2f56322c524403f858600fc3fa86530fae02ac0158651014633c46768cdf161a117c67440a38cbe194401f87f50ca606b43eb80ab014647fc0548ca1195a117c65540a9883a0f5a051c3d91aa500fe3fa86530fae02ac015801f0e661e9c20d8449019a028c6788ced147a325c36e803f06421c145d4968d075e1e649ea889b18d9028e05485bf0fae1fd401580ab0e661e9c00f8449019a106c0d6865f23fe028c1eb8c2b149a292418e40a98fae1fd401580ab0e661e9c00f8449019a106c0d6865f23fe02a458240cd96f233bc8eb8d2f189502a605185c107ae34f2051ccaf1a5e308a01fcced0dba00fc5f540878692165c111838304d633ea042c1a50fd63a4a02dc343086616144b197030b0a5b0a01fc705064210046a4827d126a0ee44b6403387ea10843ef8585079e259495a402b8c961fd43f580330cea028c01f87e70c861f8c32380510056587c06a402ba466275c71080e3066a48c41a3802b00b62edc1988525010a0c84215907e807f028c33a80330f8219c43f1864301aa1e3490c812b25224a9401f8b95019a2f2a01fc67501461fd43f580330cda19c4323864301aa033c3f192190afe1f043c6812b068e586c3f381950746572485a81a3262a4a44952809d2ad647c4381805101520c5401b80d3062e09a41c3833b0496348c043851d007e024c8fb84ef0d8218a4483892b082258c2067c7e30f821e3409592190c8619c494892a500a203363e0878d0256068c04e83470fd6586c01983a30fea02a44fe80d30a3a565c1c340a38146190c86640a38fd61fd43f186432aca049490c9648810b2be46178c2d1852117c61240338cea00ca01bc73b212900ce01b80330fd6192c051808500a1028e3f5803301463c6401b8e370c86192c8668ea103820f42051c6430c9619b401980a3019a43340c940cd806e1fac321864b0066579406f83d08147192c01987eb006e190ca4080df00a1021622c81211dd206c4726403b8cbe0bda01bc0330fd61f5c32f80370cda19c432586470c865e9c49f91b501c6038484580cd1ba600ac043946f01563d3c770803b019d00deb6780330cda190c06b86472b0a020ca408085010e19c4bd397b9052a1fac39d80a30c96319c32f83d1006e42d401f40379bba572412586b701ca03746c9803708ba3aea01bc1b71bfe3e647ca80370a0a30dc2e18b1b04b614743478f4481cb37747508f1b1e3a37a478f85c3006e141461b8b1b08721a3c28e40dd9d6606dc7b240db88a64f8c22b845d1ec5035e32180330fd6)))) (q (q (ReplayFast.packedGroup 6 0x5bc43c393bd1622549c033878701462e040418b79014a4ff49de8b1101a21b7476d80db003601cc3df80eb0932037a075c01b284636f206dc78700361efc2869123022e0c22068c02f01aa56c2033c7bf1a22034403395b881a3006c06840a3803601cc3eb80a281073444017800b003601cc37d8d11005e020c005801b00e6028e5b0862b2e1e2d1a041c65101061da406d928d0036028c3fe40db8036028c688802f001601440398b611622069400d8197089e1152051cd1101b6069400d802f001601440398b611622065c22a864d0fd6028c59b40db81061da49de408380363444017800b01060c6c068d6f100e502ce223921a8107006c688802f00162d8403980830c562d1a041c01b00e600bc0058b610ffa18b49fe8b2480d718ac039406380361ff201bcb3b16ee12845ac4027803615cc03980a7016603842f98f348017009c005865300c62cbc3288b2d003601cc315800b0036009c0398feb12aa42ec2c285f90f76018c01b8019032a480c3738bb50ca62bb2031c00b0036009c03980370ca2020c7f58955217601ac005801b004e01cc1a983b7006e111c1e0865101063fac4ae880b0bf22d7c2af80a51f4a19a47cc806303d60dca041c5270016006c039803716a62bc45a682910e46157c029862b0dba2c6c29a87170afa011c3c383fd21fe324c49e406b89de18ac1569202806f00dc1db806b00160d4c0758b0f0106029c0528feb0bf2257440580d11606157c33481eb07823e9403187eb1e1503460138653001500de1db806b0016009c1a980372fb604b201bc01b088e2ae432891010ca60164bfa929f254a07241e0911b006e46fc98f406b8016009c32883cb01d601ac2fc80a680d70d4c1e080ed06a6009c005806b053a0edc075966901a21e9c399865300361efc077831326da47acba6808f06764d5c0c586dd08921fcc9c78f4f01b608c43e586651cd2278486e8d8c81df0d4c1e5806b053a0edc1fb968281db0d4c013800b079601ac14e83b707ee006c20786510c320f041b78f9081a3020c1db806b01d6002c01386530efa034419387092c1203c465c8feb12b624ac2a58b3281a3020c06887950f2e3582068c08301d60f2c0688feb014d0346068859301060edc03580eb0016009c32983f7068206b43be895512a6229444588ed22c20d8ca298cbb0bf2438c2e68d6b094234aa068c08301d601ac1fb829d06821ef41e583530efa0344053840f0f2e3fac0008955257a2d12068c083076e01ac075800b004e194c1fb828106821df41938709111e08543c2801b0c321c4484c8fef04f209dc9a68f6b0bfa3da2041c0270ca2002a035c01b00d601ca037cffd24e601ba035c06b2e12009c005865300365ba41db83410f7a0f2c1a9877d0ca2029405387970b020b1c6db943f25924d942bd8d990cca3752035c3f1076e0d040058353004e1df400d87bf01da1c6404180ef0f2e17e47f5895512a6257c452888b112640144b086dd08921cec14583c115f21074068915f056a3e640a482332692307c03540ef8796002c0138651014d020e00580270ca60fc43be8341076e0d4c01383cb001619440538feb12aa222c1b0821506c6254c47685f90f2e02940d680ef010616147fe8b3e81df006c2b98cd907823e92076c653008e2a7416e8aaa81a310744f140839a3e172c20e945280170d4c01380d10f26002caf989531fc203b41e5973d01aa1df43d896f3033e020a076c08d2525002e1a980d501a21e4c3be86c1001622441ea400b804e034400580830c9e426a041c01b00e603443be8083014e2ba42fc91d881070d4c00d802701a21cbc36e872d078201cc0418af315da18b482d8aea81071cbc36e844300361ff4607400b86a6009c00d80d500e603443c981ad0efa03b4b74800b0bf20dbc5a68af10fb20cfc4bb8ccd111a18b49558b1b28920d8a005c01b01a203b4b7486c10016020c58686c3161d020e041864f004d03b63c98fe912a63f84ada40838a6a161c3c38027003206741a9801b01aa0f0403980d10f261f644bb88c91fd217c4b4893750c3a0abc87b8c9f010615ec079400b86a6009c00d80d501a21e4c3df87ab0fb225dc4648fe9242217c400580190a6a1e1c2c387752db612c421e400ba4fa006c58287fd27fa002a068c3530b2a006c068801b2e1d03963cb85851a39009e00d807300a207c41db802701ee0144076835301f203bc31580e481df2cfc29a80ef160903e62c387870f52006c026812f0c9a391c4068cd90ae60aaa013c05101ee0edc0f8802706a603b405285f901f5009e05380270f322bc2013c05103e20edc07b80ed06a6006c07f96e90a6a1e1c080877d06a62a8c193870901f2009c45b8b5111921ccc3d38fed1af504060f8801b251a07f457883c1084e477207fc05103e20edc07b80ed014a0d4c07dc01b09fd03e61fe832708dd03de07b8b5f01f203fc07d812e81ff0fbc1fe83cd2b7218b45fc40fb81ee1e1c07680f90f52014418d8587076e0d4c1e08af90252109c1f1880d1f1903e60288b531fd6254c449928f15f103dea0a8b4481eb327c0794063821a1efc00d806327ba521484c40f3a2923c72078c795004d03b60768353003607f41db83c10ffa3c82077c3f1032e108493f40ed80360102075c01b00e5039e3fe800281cb006c5798c650782014402081fd084e) (q (ReplayFast.packedGroup 6 0x2c52026c03f006a2d9400d8c1900e500fe00d8073001a00fc2c387a92432013201fc0a7169a1024adc862d163500d63eb801b0a91009e30296788033006c0358b6100160064b3d4021866a00fa009c3f300250066b37802e8027240415f400d801a16fc015801b00c60064009802100b2004401390970ca9009e013832700ad008600680630032004c20d801b006a497401081d3093500d6006801900c6004422e841b0b7e006c039802b144a016488d83c11e7633042fc80348027106c0288421084e004a02bcb7d08462c3a013c02b01362ac200cc019004e019c0064019804e018c006801b00e616fc0158b7916c22ab403085850e120c9c59280570ca62cdc2a584ef127642ec3158629032a006401a40578e2e106c00d807300a218c421086dd1622491c60540278e220034005802f083616fc03680272a9a0342013c06d001a006c005802f0f1a032403985f900c6106caa680d9001a106c00d800b005e1e343d387332ff600ac32981ad0ee240e403985f900c616fc3df8ff501ae0dcc1ba805700f24e3c96292cb1a6e07e4814857b05a2376c6f5845d1dba009c7388f35012a13f4763862b00b9015e031801b00e617e4006802b0f7e1b7402b841f1dca37ac7888e7b16123a24030862b1bf5035e01586530036002c01787710f1a40e420d807326be392406b86dd00ae107c7c28591161d035e32987330f7e01e49c780dd03f2378407040c980da006c005802f0f1a01cc2fc8063001a16fc064840901a2036432980d701b50376015801b26be074ca738e492cd5036e00d80732a921074bee40d7801a002c01784090ee21e343df80d71bcd036620d801b0f7e07f402881a506e6289c74b40d78b1216fc006806301a2006c005802f0f1a01cc2fc841b0f7e194c25e80d70e7601e40fc8293061a40941208fee81af018c006802b0dba015c20f8f81161a128458140798e7601e2068c0a5161e107457c40c980164cec017406d80da0032031c00d00c601b2051c53111e22702036c41b01120234033800b2e4600ba033c34b1701018e2df802b00363f6c031862120e60cd4006841b00e61a4c0338cc1006a17e4036865300a206940b28e9680db006c0158fdb20e601cc8df80f508b60ebc79a8af90abe2bb2033c01b00561a4c2df8fdb00c618848398335001a01cc01780d500162d8401a8061164a1c5c7f391bf01e9018e0159590806b549c58840218dba107c212801395d22bec54a800b00c90036006801300560372009c00d00562a94033801b00e616fc5af80a5064e01b45b085f901a23de2006c067003601cc2df802100c60184064800d16f2002c01787b500261864189954d161e00d4271857b0ca601440d28624806b1c5c01587bf0fce1f8c5dd97ce8027006c01080630b7e019c03080c9001a2de403985f90056035c00d802100c616fc0338061019200345bc800b005e01cc2fc802b15563de402b8cc1161e0fcc7d6862b19222d12006c01b00e600ac05280a306de3afc19380130cc619847868f7703fa4d7c329800c80271e1c81095b90e2e00ac00d87bf066a3f6c39d90731b7a24bc8df85410fc624dc7f3803503f2004c20740d79fb641cc79580410ca646fc6de40a3803601cc01580d11ef20c9c05140d1803601cc0158fdb20e63cac0208653237e03aa064c02100c60184033801b00e616fc0158a9d16462c9419380a50bf23de47ed910920e603aa031c0630043006c039802b00da03242f9802127fa035c5a5402180da00ac010806180360182064c06700da00ac00d80590b7e01cc32a865901b239540d680d101922ac4193801101b600f488485611f7d036e39e852700561efc27e8717261a00d487740c981a2019c036802b003601642df80730caa196406c8e55035a1cf429387bf0e4202bc8568eff0c5a127470380c900790346033806d0056006c02c85bf00e6195432c80d91caa06b439e85270b0a1efc5be879d12f623cc31685c9261a2c8c24e8e0701933a24709406d80ce16fc03680c900da006c03985bf06de4ff437d40c99f8202945bc406d80ce006c03985bf005617e47e093612235019e00d807300da18b40158067014718ac023406780da006c039862b0036019c3eb807300da18b40578b230e2e56a41f7879d0fba028c4ba88a501b603441ed80c881a31bb405780d1161d036e03387d7003601cc036897b121218b40578b230e2e56a41f780a30f3a1f744ba88a52406065400c8b0f050203468858af8808f011c54e40a380ce1f5c00d85bf0cb101b6033802b00d9019e0338b65003616fc3df87eb0fde028c5b0800b005e1e34068844508920bf40fe81a500a25b3474f40d18056125a051cb610fde1fac0158aa5003601cc00883190dba48942248b0915e6349c028406780ce065405180d11702002c01791c10899034603380a317020654005802f01a20aec96040d188865d72051c7eb0146006c039802b00b211240fe8051032e2ba40a787551621019e08f80668147006c0158447088a07f4020833500ae40f2033c01b00e618ac31685bf16522d2cadc8067162a0f6c00c865880cf006c039862d165218ac5a595b907de00ac558858524420a0445490110b7a24ac45986e316fa58b433290fe8057344400d80730056019a041c01b00e6019e017800b0df500ae033800b0055019e688801b00e6) (ReplayFast.packedGroup 6 0x2c0202ec0db161e2c443bc806900e6016c02b971912ca3f84581973d0c862c5202dcb0f00b62c543908b110f26036c382877900d201cc4b9805d233e5b7a02dc05b00d35f7c06d4061817a023a02bc3f5086201843bc8057005e2c0c1d78069011a043444d8a6880d3015c017836d07de0184043805d0f1a1f040078643014e117c58687332072192c584844b0c662c142c5833880bb01a4029805d07ea2c02034c05d00d601a431a8af30f9e2c22035c06b08620172035c65300a2015c01783ef0056193405380a514e6053c768805a80bb015c01783ef00be037c09486530056193406e8a7300d6016e323807280af0d4c09a403f8f1612642d385e70b650086017802b00ce04d4001401b954a03843198635008d0056b83877907ea107497488b50cc611a2007c01d002a1fcc00787630c96190c3e0801b0b2607a40108b7915f20b5c765803f029e01e40428cf4807f0b5c2c98095010a2eb2010c01d002a1fcc3b186430c8e006c32587c103d21dac39d80a50b664d8c1e8807d007e211c339818701fa5ad48c182970e021a1c5c88d1b1dfa06f4767401b803a00543f9800f0c96447432186470036017402b8b9b024a008422f8a8e804302ac5bc401b803a00543f9800f0f22192c88e86430c8e01f401080a5007e016c09080770036048c03686c300dd006e00d807f01da54ec079407f832e3bd477d84330bea026a03bc127167d016e07f805b167e30844c68c530b0201dc03f8cc71ada0d0c04b407f967e54ec6614077961a54ec67e405b80b6335458686c30c66247a02dc1971dea10cc3198cad1962328453b8caa804303fc3c88b7915f204bc6a88cc50042180c02d8d3c804318cc67640158c96005400e911d0c86191c01086dd166a2dc45a9813f15f1005632580150041017602e8bbc802b007432180a50c8e06b4021911d00ee00546289605049e020200ac01d0c86029432381ad0086069400a407d803a190c0d68015001e069202ac14f07523b0201dc7ef001d008600e80c4801f003c323801d0eda008494a864b007601ec628805480f7550c9334055852a1cec3d3807b212900ee00780210c961db494a82950e76191c3d392c52b0a3144a0283148043003c3d4801d00421db4323810900aa00ec03bce4300f9015602a80212c090156010800f003a1db432381090f4e01fc628824e8043192c007401580fa4ac4735400f84fe01dc0078381001e1ea43b68015052a4a548818083014a18bc5af40158fde003c3b6801507da0a3c010401580aa1f8c3f787a70f520f848818083226a4db4bdb801481071f8c3f687c1022e282c289811c80ab1f8c3f7876d2cc6486c02c402180aa0472007c0210ca61fbc3f6800f0f4e03bc04183e1020a03c406b80eb01a213bc05140838fc61db40598082820b03c406b80eb01a21b745109087138103be3f187ef0eda4a541f6828f0201020eb31810080d7032402880a5159100863f187ef001e1ea40fe80f9020a1d2421380ee801f003c01087a906ca1f8c007802116d61ea465b83af00d6300c3d38a89084e12442228c4d01063572010c7a900d6007401084450c96050c6048cbd178e586c213810a82871ea4035801d0042111432586470eda4a5414a873b0f4e050cae48b53014a00fc18a9271065e092a0a1cbe7180a2e246038427075e1b0c7ce91c31f85020e1d783770106459416a8c8080431fbc010410b8782318c7ce4021821600743d387a90042586c1e08c631eb22bc436e823916a1042e3d387a90ec64c9c80b93870041042608591b507d901ae14e87a9004201ac3d48b1b0a420372035c76d2cc61ea414e804d0f4e1dac9b581091a7e32ac5dc806a801f1ea4007402180560082099c04d0266000a0a0c79312d625dc9008d14827f08e439582f282730cfcb1e4015849a005209bd5e90151040608082ca82170a5490a405580e6042c3178054826b04b41ff80da812702bc070400b8016024a099c00b3015007e005801e825f002c61a405f8016017a03bc00b00ed04b60058a3e8253002c2eb412780163322092c00b1745048e0058d248243002c65f411f8016378a08ec00b2ef9046e00597628223002c4fe410f80165ec2086c00b1821042e00595708213002cb7f410580163032081c00b2c5504060058bde81ff002c15240fb8016151a07cc00b22e503de00589cc81eb002c3fd40f38016339a078c00b16fd03be0058bd281db002c68340eb80162d8a070c00b155d037e0058afc81bb002c5ab40db80162c4a06cc00b1691035e0058b7481a3002c59c40c980162dea05fc00b13a102a60058b828137002c668409580162f42041c00b1ac501e60058d6480eb002c20b406f80163552036c00b1a9d01ae0058d4080cf002c2094063801602fc162809f1d190186005910680bb002c3218bc50c662f2202bc075173d013600584188087464c957867e807f561caa1867e806b002cb07402b801602a200dc00b1aee332c586400f8016003a00cc78b00dd004e0058042801b002c0178413000628fc74c400b803601cc006800b005618ac3168046801b002c0158aa4801700640058535160a00d45a58b3f001a2cf400d8073168a004c141400b809a00fc041801b005e002c006802b2b72103c5aa85870ca2391c150404d807e00bc0058035170100fe01a803f15fe013438b8ac50e1e))) (q (ReplayFast.packedGroup 6 0x394408a80e901324484a4940058056006c16a83c101aa0a7400180051e4207240ea81d324ba4ae47758f9d1ca2022416f802d230e004c70140058036000c16a83c101aa36e46dd8073004603540178aed01a226940028b3b166e10a419f8799002a005c0f981f523a2003c8ec888d119220e4302803904024afa011c00305aa0f0406a8db91b7601cc09b81f503e606b4017926d0e5a1f644bb88971192008c06f80f701e202fc19f8ccd2e6e29ac3be87b120a6406c08c8259004d008e017862f0cc63fa45b0401b85aa0f0406a81fd0056006a002c00501a1007e0f780f0803b48f407d401b80823c8200ac7790f022b8a007c897111a1e7c944932d0271000e015804d00061b72006d3f924360d3c30d4003805600340078003000e00c405282df003a008c223801f00365c541e080d5049e3e747ac82ed05ca39440088015268a4c7a00dc023088e00c400382df001a007c00e8003014a006c0e48a0b05be4d349a2824d1d99008e00680030062195a00ec00300e50036006800f0006001c01880a505be00ec3298739217e00941e0832100224a5c8a2858f02ca4dc40118a891eaa0072011c3c101aa4c7a006c00f05be0034080400f800e00a41a3803b2432000c018800705be101cb0f808701660d9c32b87390a221f0cac082b305d5000e0038031014a0b7c01d87c30796192c323804307a2003c1a9878d24320d1cb66805900a60a74203961f010e000c09597172522068cc018091006622bc41180b7041637d46ef9605004500ce0028404801f0f4432380070062029416f864b00860f0400780351ca2032c068400f801e106c00380d522ca00ba006c9f9001900c632182df00e619440fe864d00761f0c1e58059051e00c41b6898f080e587c05c80c10066282a018c05103fa03541e08a4480530b7c06940258c8e013a00cc38501bd005e002814080274f44031400780262d145af80c90c6a001c5914013ac220322003c025000e3ff411285e714d9001e0128009000e3ff48cb82730932004c50f85b50c2e43942b78e688027465c0098ffd004a126487285b48027004c0038009004a005c37c8070802f126450f80188027467c27880091ffa465c1398029002e1cd40094029800e00947fe919704e600a404586d50e6a42fc00040299ffa08948cf919704e61264389874b00961a9c05d871c804b00948cb8ffd04e600a436a8735233e13c400480310027032424787c30f82004c03a80e6806300948cb8ffd04e600a461c808f031600fa014c025232e13948ce4025a32e00a401284e7007d00967fe8029044a465c13984990f1600942f385b3031601842d24025a32e3ff413986d50052089400380090f16015c01880250d56186c0004057a32e3ff413986d50f4e1952014c00700123ff48cb82730052015c36a86550f4e1ccc00c40579ffa465c1398009221d00a67fe919704e60024003910f1ffa465c13984990daa00a408b818b219100a67fe919704e608c40148499003239a45048571205100c60188000804b3ff411284990cb63ca405a401398e20fe41fd8be280133ff4113919704e61264389800914da16d43b7858b03f2139c12490d90a46041c04f808f21ca185c82a912280133ff4113919704e61e2c09d813d0492002405840079ffa465c13984990e261e2c0038013068e089c4ec80170daa43941c5943b09ca4b94050862706fe02d404e83ea8027001c8d085871ffa465c13984990f16004c2dc8e61004a1db401d87ab01ea1b5404584e52192413414783ed087e09fc57c91f3263d009624c85870f16004c2dc89810f86465c8d980310eea17bc045834d071a1aac01240138f8646842c38ffd232e09cc24c87130f16184430990e5011e1eac0188775069a0cdc8fa8583004a4a0405e873526ba4fc462e83df0159001e00391a1023e004c03380e68027465c7fe878b0932001c8f490e50f561f0402b40078026161c7fe919704e61b544d480068027004c7fe85870f560dc453640139ffe46843e080f50025015e2c384990f1629b4be691e8809b00ec85e4033a68a15cc9b782d8804303740a780de803b3b04790970b035e076c775401b83ba46d200ac1d3255d00360268002800b00041ff806508020b5400d400180b60014078801d002a034400080eb001a190c053400d89de003c20d864b00a25c0c482889701be0d0c92a4001800a008400680eb00ce00740968001000a03c4017877d068201cc3de803301ca029a019c00501e200bc1db801d025a019c02d80330782033a010c073000a005402b805f1ffe036431580ea802b0054028865300b5005602d8647003a001400a81ad03fa001407c801d0842016c07581ad004100560d6801480b70014094403388420a0a010c197034a283a00ac0f902064a12002c01d00420014010801d1952016c0108779002a01cc00e86430c96029c02885c115da00cc579405b80420054039805b0c8e5d7202dc021003a00161fa8423088200740028af88043015c00e805b170200845bc81ed12ea20245378b471ffe27ea02dc01500e6192c028801d0c8e2de459b835516c1005600e862f16c2005457940578056004a00ac3af00290076010805b160601a403980db161e2c443bc80572e3225947f0805d014e461458a896d123a214c5868733003a1e9c4b5903b160a000c05280531922) (q (ReplayFast.packedGroup 4 0x2e002800f05aa03541e0800300561924322802f08865fd400380530022002c006805f03de2ca2006c7370f861c6c0068339064a155a005d2cf1a6a002c38d84bb1f4600dc00f90fd0efa4bb44bb86c311921b640874011800a003c16a80d50782000c0158649000e014c322802f0022002c38d84bb1f4600dc00f877d25da1b0c09897af01ad002e029800b00be0334590845f163500460088443051e34e40e982e2801f00ac028800500060b541e080d5005e1f0c00786dd00264e443208111003203ec3708ec100aa00840a58b5880270014001800f0dba0b5406a83c100a2197c3e1865d00264e4c70180151dd6005c7608049035e06f408a8f21092219bc3399765060a3f7c7d48fa71d06038c5d083892921005e2df8981145e17a47418fa91f46044c06140158f860b5406a83c10006197400993932f724fc408d807a802716fc028865f1ca2004c790970b0362260451795650bd23bac74180e31f523e8c34a801d098a380c27e80448027197c33786731f523e9c26780131dd606eca3a8ec113023a0a009cfa9018e43dc7608e8301c64632007c2d501aa0b7c6af845109210016002800f050a0472007c7c3000a003c36e93910239003e002852705aa0f2c16f80d5078203d4044849108a206b40ef81d503ca079c7758f211d82) (ReplayFast.packedGroup 2 0xe002c00080030056001409982a90c6a00f4006863300122d2a006c0af0c66011a002c0050001002e00080030152024c002c0050cbe0b541e580d50782000c00781ad0056002c044849103be07540f281e71dd63c847608e51022a3b4c04c80e921d1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38730 : (runProg 6 (evenMask 217) (s38730,get4 s38730 0) p38730).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6655 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h14 h32 h46 h64 h78 h91 h96 h109 h111 h114 h120 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s38730 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3317,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z809 u96 96),(R Z4297 u120 120),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u32 Z1515 32),(R Z5157 u109 109),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2256,Z6833,Z2256,Z2256⟩⟩,⟨⟨(R u68 Z167 68),Z3540,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u53 Z1032 53),(R (R Z4740 u14 14) u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1706 u113 113),Z5385,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7122,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z367 68),Z3733,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1167,(R (R Z4814 u14 14) u78 78),Z1167,Z1167⟩,⟨(R u46 Z1935 46),(R Z5568 u120 120),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 (R Z2752 u113 113) 117),Z7400,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u68 Z577 68),(R Z3963 u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1335,(R (R (R Z4902 u14 14) u78 78) u124 124),Z1335,Z1335⟩,⟨(R u57 Z2086 57),Z6061,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2953 57),Z7668,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3375,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z892,(R Z4390 u109 109),Z892,Z892⟩,⟨(R u32 Z1556 32),(R Z5211 u91 91),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R Z2293 u124 124),Z6906,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨(R u65 Z208 65),Z3586,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1087,(R (R Z4758 u14 14) u78 78),Z1087,Z1087⟩,⟨Z1782,(R Z5454 u91 91),Z1782,Z1782⟩,⟨Z2623,Z7191,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z422 65),Z3793,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1191 32),(R (R Z4844 u14 14) u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z1974 u110 110),Z5708,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2808 53),(R Z7443 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4003 u14 14) u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1367,(R (R Z4963 u91 91) u124 124),Z1367,Z1367⟩,⟨Z2151,Z6379,Z2151,Z2151⟩,⟨(R u57 Z3013 57),(R Z7711 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3424,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z944,(R Z4558 u109 109),Z944,Z944⟩,⟨Z1572,Z5258,Z1572,Z1572⟩,⟨(R u111 Z2432 111),(R Z6958 u64 64),(R u111 Z2432 111),(R u111 Z2432 111)⟩⟩,⟨⟨(R Z276 u78 78),Z3633,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1114,(R (R (R Z4776 u14 14) u78 78) u109 109),Z1114,Z1114⟩,⟨(R u4 Z1822 4),(R (R Z5481 u91 91) u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2666,(R Z7247 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R Z488 u78 78),Z3830,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u57 Z1242 57),(R (R Z4861 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u111 Z2012 111),Z5759,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨Z2878,Z7506,Z2878,Z2878⟩⟩,⟨⟨Z722,(R (R (R Z4034 u14 14) u78 78) u120 120),Z722,Z722⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5017 u120 120),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2193,Z6537,Z2193,Z2193⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7790 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3489,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u4 Z987 4),(R (R Z4638 u109 109) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u32 Z1618 32),(R Z5317 u91 91),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u46 Z2465 46),Z7037,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨Z332,Z3686,Z332,Z332⟩,⟨Z1130,(R (R (R Z4795 u14 14) u78 78) u120 120),Z1130,Z1130⟩,⟨(R u68 Z1860 68),(R Z5534 u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2726 53),Z7332,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z541,Z3866,Z541,Z541⟩,⟨Z1310,(R (R (R (R Z4880 u14 14) u78 78) u109 109) u124 124),Z1310,Z1310⟩,⟨Z2044,(R Z5807 u120 120),Z2044,Z2044⟩,⟨(R u57 Z2929 57),(R Z7604 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z748,Z4150,Z748,Z748⟩,⟨Z1481,Z5074,Z1481,Z1481⟩,⟨(R u111 Z2226 111),Z6742,(R u111 Z2226 111),(R u111 Z2226 111)⟩,(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3331,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z840 65),Z4305,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1533,(R Z5162 u124 124),Z1533,Z1533⟩,⟨Z2266,(R Z6862 u64 64),Z2266,Z2266⟩⟩,⟨⟨(R u68 Z171 68),Z3563,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u53 Z1043 53),(R (R Z4744 u14 14) u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1736 u50 50),(R (R Z5394 u109 109) u124 124),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u114 Z2599 114),(R Z7162 u64 64),(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨(R u68 Z377 68),Z3739,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1175,(R (R (R Z4818 u14 14) u78 78) u109 109),Z1175,Z1175⟩,⟨(R u46 Z1944 46),(R Z5585 u124 124),(R u46 Z1944 46),(R u46 Z1944 46)⟩,⟨(R u53 Z2757 53),Z7423,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z3977 u14 14) u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1339,Z4912,Z1339,Z1339⟩,⟨(R u121 Z2117 121),(R Z6100 u64 64),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2979 121),(R Z7681 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3384,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z901,Z4474,Z901,Z901⟩,⟨(R u32 Z1560 32),(R Z5217 u91 91),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R Z2321 u47 47),Z6917,(R Z2321 u47 47),(R Z2321 u47 47)⟩⟩,⟨⟨(R u65 Z218 65),Z3594,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1097,(R (R Z4763 u14 14) u78 78),Z1097,Z1097⟩,⟨Z1790,(R Z5462 u91 91),Z1790,Z1790⟩,⟨Z2639,Z7200,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z430 65),Z3799,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1200 32),(R (R Z4848 u14 14) u78 78),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z1984,(R Z5722 u124 124),Z1984,Z1984⟩,⟨(R u53 Z2818 53),Z7455,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4010 u14 14) u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1398,Z4968,Z1398,Z1398⟩,⟨Z2171,Z6453,Z2171,Z2171⟩,⟨(R u121 Z3037 121),(R Z7726 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3430,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z966,(R Z4573 u120 120),Z966,Z966⟩,⟨Z1599,(R Z5273 u120 120),Z1599,Z1599⟩,⟨(R u111 Z2436 111),Z6976,(R u111 Z2436 111),(R u111 Z2436 111)⟩⟩,⟨⟨Z281,Z3641,Z281,Z281⟩,⟨Z1118,(R (R (R Z4781 u14 14) u78 78) u124 124),Z1118,Z1118⟩,⟨(R u4 Z1831 4),(R (R Z5486 u91 91) u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2675,Z7263,Z2675,Z2675⟩⟩,⟨⟨Z493,Z3835,Z493,Z493⟩,⟨(R u121 Z1270 121),(R (R Z4866 u14 14) u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u111 Z2018 111),(R (R Z5765 u109 109) u124 124),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R Z2884 u64 64),(R Z7530 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u111 Z735 111),(R (R (R Z4039 u14 14) u78 78) u124 124),(R u111 Z735 111),(R u111 Z735 111)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5027,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R Z2210 u47 47),Z6561,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3197,(R Z7802 u64 64),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3496,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1002 68),(R Z4694 u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5326 u91 91),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R (R Z2479 u47 47) u64 64),Z7053,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z339 4),Z3692,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1137,(R (R (R Z4799 u14 14) u78 78) u91 91),Z1137,Z1137⟩,⟨Z1871,Z5542,Z1871,Z1871⟩,⟨(R u53 Z2732 53),Z7344,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z546,Z3875,Z546,Z546⟩,⟨Z1316,(R (R (R Z4885 u14 14) u78 78) u120 120),Z1316,Z1316⟩,⟨Z2056,(R Z5821 u109 109),Z2056,Z2056⟩,⟨(R u121 Z2934 121),Z7637,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z752,Z4190,Z752,Z752⟩,⟨Z1497,(R Z5100 u91 91),Z1497,Z1497⟩,⟨(R u111 Z2233 111),Z6782,(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3246⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3351,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z851 65),(R (R Z4338 u91 91) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1548 u96 96),(R Z5171 u109 109),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2270,(R Z6883 u64 64),Z2270,Z2270⟩⟩,⟨⟨Z175,Z3570,Z175,Z175⟩,⟨(R u117 Z1059 117),(R (R Z4749 u14 14) u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u114 Z1746 114),(R Z5415 u124 124),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u114 Z2605 114),Z7177,(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨(R u1 Z389 1),Z3760,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1179,(R (R (R Z4823 u14 14) u78 78) u124 124),Z1179,Z1179⟩,⟨Z1957,Z5665,Z1957,Z1957⟩,⟨(R u117 (R u114 Z2784 114) 117),Z7429,(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z3986 u14 14) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1347,Z4936,Z1347,Z1347⟩,⟨(R Z2131 u109 109),Z6193,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z2999,Z7692,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3390,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z911,(R Z4502 u124 124),Z911,Z911⟩,⟨Z1564,(R Z5221 u91 91),Z1564,Z1564⟩,⟨(R u46 Z2353 46),Z6926,(R u46 Z2353 46),(R u46 Z2353 46)⟩⟩,⟨⟨(R Z249 u14 14),Z3613,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1102,(R (R Z4767 u14 14) u78 78),Z1102,Z1102⟩,⟨Z1805,(R (R Z5470 u91 91) u124 124),Z1805,Z1805⟩,⟨Z2649,(R Z7226 u64 64),Z2649,Z2649⟩⟩,⟨⟨Z456,Z3806,Z456,Z456⟩,⟨Z1211,(R (R Z4852 u14 14) u78 78),Z1211,Z1211⟩,⟨(R Z2003 u47 47),Z5737,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2822 53),Z7469,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z707,(R (R Z4016 u14 14) u78 78),Z707,Z707⟩,⟨Z1403,Z4991,Z1403,Z1403⟩,⟨Z2182,(R Z6492 u64 64),Z2182,Z2182⟩,⟨(R Z3074 u64 64),(R Z7747 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3446,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z970,(R Z4579 u124 124),Z970,Z970⟩,⟨(R (R Z1604 u91 91) u96 96),Z5283,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u111 Z2446 111),(R Z6991 u64 64),(R u111 Z2446 111),(R u111 Z2446 111)⟩⟩,⟨⟨Z310,Z3647,Z310,Z310⟩,⟨Z1122,(R (R Z4785 u14 14) u78 78),Z1122,Z1122⟩,⟨(R u4 Z1837 4),(R (R Z5506 u91 91) u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2690 u50 50),(R Z7286 u64 64),(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨Z514,Z3854,Z514,Z514⟩,⟨(R Z1282 u91 91),(R (R Z4871 u14 14) u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u111 Z2023 111),(R (R Z5783 u120 120) u124 124),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u57 Z2917 57),Z7576,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z739,(R (R Z4043 u14 14) u78 78),Z739,Z739⟩,⟨Z1469,(R Z5052 u120 120),Z1469,Z1469⟩,⟨(R u111 Z2216 111),Z6581,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R Z3207 u110 110),Z7821,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3503,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1010 68),(R Z4726 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1659,(R Z5336 u120 120),Z1659,Z1659⟩,⟨(R u111 Z2488 111),Z7077,(R u111 Z2488 111),(R u111 Z2488 111)⟩⟩,⟨⟨(R u4 Z346 4),Z3721,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1153,(R (R (R Z4804 u14 14) u78 78) u91 91),Z1153,Z1153⟩,⟨(R u117 Z1900 117),Z5549,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2737 117),Z7365,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3880,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1322,(R (R (R Z4894 u14 14) u78 78) u120 120),Z1322,Z1322⟩,⟨Z2071,(R Z5837 u109 109),Z2071,Z2071⟩,⟨(R u121 Z2941 121),Z7646,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u32 Z768 32),Z4210,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u32 Z1501 32),Z5127,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2242,Z6800,Z2242,Z2242⟩,(R u111 Z3257 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3357,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z887 u50 50),(R (R Z4358 u91 91) u124 124),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5192,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R Z2289 u124 124),(R Z6900 u64 64),(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨(R u1 Z186 1),Z3577,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1067 117),(R (R (R Z4753 u14 14) u78 78) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u114 Z1755 114),(R (R Z5427 u91 91) u120 120),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u114 (R Z2609 u113 113) 114),Z7186,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩⟩,⟨⟨(R u1 Z402 1),Z3786,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u32 Z1184 32),(R (R Z4839 u14 14) u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1969,(R Z5685 u109 109),Z1969,Z1969⟩,⟨(R u117 Z2788 117),Z7435,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z620 u14 14),(R (R (R Z3992 u14 14) u78 78) u91 91),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1361,Z4950,Z1361,Z1361⟩,⟨(R u46 Z2143 46),Z6329,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u57 Z3003 57),Z7700,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3417,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z935,Z4526,Z935,Z935⟩,⟨Z1568,Z5233,Z1568,Z1568⟩,⟨(R u46 Z2360 46),Z6937,(R u46 Z2360 46),(R u46 Z2360 46)⟩⟩,⟨⟨(R Z254 u14 14),Z3617,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1107,(R (R Z4772 u14 14) u78 78),Z1107,Z1107⟩,⟨Z1815,(R Z5476 u91 91),Z1815,Z1815⟩,⟨(R Z2661 u113 113),(R Z7237 u64 64),(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R Z466 u14 14),Z3826,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z4857 u14 14) u78 78),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u111 Z2008 111),(R Z5753 u109 109),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u117 Z2846 117),(R Z7478 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z713,(R (R Z4023 u14 14) u78 78),Z713,Z713⟩,⟨Z1409,(R Z5009 u124 124),Z1409,Z1409⟩,⟨Z2186,(R Z6529 u64 64),Z2186,Z2186⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7768 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3471,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u4 Z980 4),(R Z4605 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u32 Z1611 32),(R Z5308 u120 120),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u111 (R Z2450 u109 109) 111),(R Z7021 u64 64),(R u111 (R Z2450 u109 109) 111),(R u111 (R Z2450 u109 109) 111)⟩⟩,⟨⟨Z327,Z3680,Z327,Z327⟩,⟨Z1126,(R (R Z4790 u14 14) u78 78),Z1126,Z1126⟩,⟨(R u68 Z1853 68),Z5525,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2722 53),Z7298,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z520,Z3861,Z520,Z520⟩,⟨Z1300,(R (R Z4875 u14 14) u78 78),Z1300,Z1300⟩,⟨Z2033,(R (R Z5793 u109 109) u124 124),Z2033,Z2033⟩,⟨(R u57 Z2922 57),(R Z7587 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u111 Z744 111),Z4114,(R u111 Z744 111),(R u111 Z744 111)⟩,⟨Z1474,Z5064,Z1474,Z1474⟩,⟨(R u111 Z2222 111),(R Z6685 u64 64),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7842 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3528,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1016 68),(R (R Z4735 u14 14) u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u65 Z1694 65),Z5377,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2498,Z7112,Z2498,Z2498⟩⟩,⟨⟨(R u4 Z353 4),Z3727,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1161,(R (R (R (R Z4809 u14 14) u78 78) u91 91) u120 120),Z1161,Z1161⟩,⟨(R u117 Z1913 117),(R Z5559 u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2744 117),(R Z7387 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3884,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1328,(R (R (R (R Z4898 u14 14) u78 78) u120 120) u124 124),Z1328,Z1328⟩,⟨(R Z2080 u120 120),(R (R Z5869 u120 120) u124 124),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2947 57),Z7655,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4246,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1507,(R Z5134 u120 120),Z1507,Z1507⟩,⟨Z2248,Z6823,Z2248,Z2248⟩,(R (R Z3313 u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3319,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z810 u78 78) u96 96),(R Z4298 u120 120),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1518,Z5158,Z1518,Z1518⟩,⟨Z2258,(R Z6838 u64 64),Z2258,Z2258⟩⟩,⟨⟨(R u68 Z168 68),Z3543,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u53 Z1033 53),(R (R Z4741 u14 14) u78 78),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1712,(R Z5387 u124 124),Z1712,Z1712⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7127 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z371 68),Z3735,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1169,(R (R Z4815 u14 14) u78 78),Z1169,Z1169⟩,⟨Z1937,Z5570,Z1937,Z1937⟩,⟨Z2753,Z7411,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z3973 u14 14) u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1336,(R (R Z4903 u14 14) u78 78),Z1336,Z1336⟩,⟨(R u57 Z2089 57),Z6077,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2956 57),(R Z7672 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3376,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z895,Z4414,Z895,Z895⟩,⟨(R u32 Z1557 32),(R Z5212 u91 91),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2294 u124 124),Z6908,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R u65 Z212 65),Z3589,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1088,(R (R Z4759 u14 14) u78 78),Z1088,Z1088⟩,⟨Z1787,(R Z5455 u91 91),Z1787,Z1787⟩,⟨Z2632,Z7193,Z2632,Z2632⟩⟩,⟨⟨(R u65 Z424 65),Z3794,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1195,(R (R (R Z4845 u14 14) u78 78) u120 120),Z1195,Z1195⟩,⟨(R Z1975 u110 110),(R Z5714 u124 124),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2809 53),Z7444,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4004 u14 14) u78 78),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1394,(R Z4964 u91 91),Z1394,Z1394⟩,⟨(R u46 Z2154 46),Z6409,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z3014 57),(R Z7717 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3425,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z950,(R Z4560 u109 109),Z950,Z950⟩,⟨Z1593,(R Z5264 u120 120),Z1593,Z1593⟩,⟨(R u111 Z2433 111),Z6965,(R u111 Z2433 111),(R u111 Z2433 111)⟩⟩,⟨⟨Z277,Z3635,Z277,Z277⟩,⟨Z1115,(R (R Z4777 u14 14) u78 78),Z1115,Z1115⟩,⟨(R u4 Z1825 4),(R (R Z5483 u91 91) u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2671,(R Z7256 u64 64),Z2671,Z2671⟩⟩,⟨⟨Z490,Z3831,Z490,Z490⟩,⟨(R u57 Z1248 57),(R (R Z4863 u14 14) u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2013,(R Z5761 u109 109),Z2013,Z2013⟩,⟨(R Z2880 u64 64),(R Z7511 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z730 u47 47),(R (R (R Z4036 u14 14) u78 78) u120 120),(R Z730 u47 47),(R Z730 u47 47)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z5019,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2198,Z6541,Z2198,Z2198⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7796 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3491,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u4 Z989 4),(R Z4644 u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u32 Z1620 32),(R Z5318 u91 91),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u46 Z2467 46),Z7038,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨Z333,Z3689,Z333,Z333⟩,⟨Z1132,(R (R (R Z4796 u14 14) u78 78) u124 124),Z1132,Z1132⟩,⟨(R u68 Z1862 68),Z5535,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2728 53),Z7334,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z543 u91 91),Z3868,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1311,(R (R (R Z4881 u14 14) u78 78) u109 109),Z1311,Z1311⟩,⟨Z2047,Z5809,Z2047,Z2047⟩,⟨(R u121 Z2930 121),Z7633,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u111 Z749 111),(R Z4173 u120 120),(R u111 Z749 111),(R u111 Z749 111)⟩,⟨Z1485,(R Z5084 u120 120),Z1485,Z1485⟩,⟨(R u111 Z2228 111),(R Z6747 u64 64),(R u111 Z2228 111),(R u111 Z2228 111)⟩,(R u111 Z3243 111)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3337,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z843 65),Z4306,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1535,(R Z5165 u109 109),Z1535,Z1535⟩,⟨Z2267,(R Z6868 u64 64),Z2267,Z2267⟩⟩,⟨⟨(R u68 Z172 68),Z3564,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1053 117),(R (R Z4746 u14 14) u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1738 u50 50),(R Z5396 u109 109),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R u114 Z2600 114),(R Z7172 u64 64),(R u114 Z2600 114),(R u114 Z2600 114)⟩⟩,⟨⟨(R u68 Z378 68),Z3741,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1176,(R (R Z4819 u14 14) u78 78),Z1176,Z1176⟩,⟨Z1947,(R Z5660 u124 124),Z1947,Z1947⟩,⟨(R u53 Z2761 53),Z7424,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z3980 u14 14) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1340,(R Z4913 u109 109),Z1340,Z1340⟩,⟨(R u121 Z2119 121),Z6129,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 (R u114 Z2980 114) 121),(R Z7687 u64 64),(R u121 (R u114 Z2980 114) 121),(R u121 (R u114 Z2980 114) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3385,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u114 Z903 114),Z4478,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u32 Z1561 32),(R (R Z5218 u91 91) u120 120),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u46 Z2349 46),Z6920,(R u46 Z2349 46),(R u46 Z2349 46)⟩⟩,⟨⟨(R u65 Z219 65),Z3595,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1098,(R (R (R Z4764 u14 14) u78 78) u120 120),Z1098,Z1098⟩,⟨Z1791,(R Z5464 u91 91),Z1791,Z1791⟩,⟨Z2645,(R Z7201 u64 64),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z431 65),Z3800,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1202 32),(R (R Z4849 u14 14) u78 78),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z1998 u47 47),(R (R Z5728 u109 109) u120 120),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2819 53),Z7456,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4012 u14 14) u78 78),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u32 Z1399 32),Z4969,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2176,Z6457,Z2176,Z2176⟩,⟨(R u121 Z3039 121),Z7735,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3441,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z967 u91 91),(R Z4574 u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5274 u124 124),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u111 Z2437 111),(R Z6981 u64 64),(R u111 Z2437 111),(R u111 Z2437 111)⟩⟩,⟨⟨Z301,Z3642,Z301,Z301⟩,⟨Z1119,(R (R Z4782 u14 14) u78 78),Z1119,Z1119⟩,⟨(R u4 Z1833 4),(R Z5501 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2683,(R Z7264 u64 64),Z2683,Z2683⟩⟩,⟨⟨Z505,Z3837,Z505,Z505⟩,⟨(R u121 Z1271 121),(R (R Z4867 u14 14) u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u111 Z2020 111),(R Z5766 u109 109),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R Z2885 u64 64),Z7533,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z736,(R (R (R Z4040 u14 14) u78 78) u124 124),Z736,Z736⟩,⟨Z1447,(R (R Z5033 u109 109) u124 124),Z1447,Z1447⟩,⟨(R Z2212 u47 47),(R Z6565 u64 64),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3199,Z7806,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3498,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u68 Z1004 68),(R Z4714 u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5328,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u111 Z2485 111),(R Z7067 u64 64),(R u111 Z2485 111),(R u111 Z2485 111)⟩⟩,⟨⟨(R u4 Z340 4),Z3696,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1143,(R (R (R Z4801 u14 14) u78 78) u91 91),Z1143,Z1143⟩,⟨(R u53 Z1874 53),(R Z5543 u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2734 53),(R Z7352 u64 64),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3876,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1317,(R (R (R Z4886 u14 14) u78 78) u124 124),Z1317,Z1317⟩,⟨Z2058,(R (R Z5828 u109 109) u120 120),Z2058,Z2058⟩,⟨(R u121 Z2937 121),Z7638,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z758,(R Z4194 u91 91),Z758,Z758⟩,⟨Z1498,Z5105,Z1498,Z1498⟩,⟨(R u111 Z2234 111),Z6787,(R u111 Z2234 111),(R u111 Z2234 111)⟩,(R u111 Z3247 111)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3352,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z859 u113 113),(R Z4344 u91 91),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5176,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2272,Z6884,Z2272,Z2272⟩⟩,⟨⟨(R u1 Z176 1),Z3572,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1062 117),(R (R Z4750 u14 14) u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1749,(R Z5416 u124 124),Z1749,Z1749⟩,⟨(R u114 Z2606 114),Z7179,(R u114 Z2606 114),(R u114 Z2606 114)⟩⟩,⟨⟨(R u1 Z392 1),Z3762,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1180,(R (R Z4824 u14 14) u78 78),Z1180,Z1180⟩,⟨Z1962,Z5670,Z1962,Z1962⟩,⟨(R u117 (R u114 Z2785 114) 117),Z7432,(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨Z595,(R (R Z3988 u14 14) u78 78),Z595,Z595⟩,⟨Z1349,(R Z4937 u91 91),Z1349,Z1349⟩,⟨Z2136,(R Z6232 u64 64),Z2136,Z2136⟩,⟨(R u57 Z3000 57),(R Z7696 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3412,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z917,Z4506,Z917,Z917⟩,⟨Z1565,Z5224,Z1565,Z1565⟩,⟨(R u46 Z2354 46),(R Z6931 u64 64),(R u46 Z2354 46),(R u46 Z2354 46)⟩⟩,⟨⟨(R Z250 u14 14),Z3614,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1103,(R (R Z4768 u14 14) u78 78),Z1103,Z1103⟩,⟨Z1808,(R Z5471 u91 91),Z1808,Z1808⟩,⟨Z2658,Z7227,Z2658,Z2658⟩⟩,⟨⟨(R Z461 u14 14),Z3808,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1229 u96 96),(R (R Z4854 u14 14) u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2004,(R Z5743 u120 120),Z2004,Z2004⟩,⟨(R u117 Z2843 117),Z7472,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z708,(R (R (R Z4018 u14 14) u78 78) u109 109),Z708,Z708⟩,⟨Z1404,(R Z4999 u124 124),Z1404,Z1404⟩,⟨(R Z2183 u110 110),Z6493,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z3075 u64 64),(R Z7753 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3460,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z973 4),Z4582,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u32 Z1607 32),(R (R Z5288 u109 109) u120 120),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u111 Z2447 111),(R Z7000 u64 64),(R u111 Z2447 111),(R u111 Z2447 111)⟩⟩,⟨⟨Z315,Z3649,Z315,Z315⟩,⟨Z1123,(R (R Z4787 u14 14) u78 78),Z1123,Z1123⟩,⟨(R u4 Z1838 4),(R (R Z5507 u91 91) u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u114 Z2696 114),(R Z7292 u64 64),(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨Z515,Z3858,Z515,Z515⟩,⟨Z1288,(R (R (R Z4872 u14 14) u78 78) u120 120),Z1288,Z1288⟩,⟨Z2026,(R Z5784 u120 120),Z2026,Z2026⟩,⟨(R u57 Z2918 57),(R Z7577 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u111 Z740 111),(R (R Z4044 u14 14) u78 78),(R u111 Z740 111),(R u111 Z740 111)⟩,⟨Z1470,(R Z5054 u124 124),Z1470,Z1470⟩,⟨Z2219,(R Z6600 u64 64),Z2219,Z2219⟩,⟨(R Z3208 u110 110),Z7825,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3505,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1012 68),Z4730,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u1 Z1663 1),Z5338,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 Z2489 111),Z7080,(R u111 Z2489 111),(R u111 Z2489 111)⟩⟩,⟨⟨(R u4 Z347 4),Z3722,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1155,(R (R (R (R Z4805 u14 14) u78 78) u91 91) u109 109),Z1155,Z1155⟩,⟨(R u117 Z1903 117),(R Z5551 u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2739 117),Z7368,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3881,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1325,(R (R (R Z4895 u14 14) u78 78) u124 124),Z1325,Z1325⟩,⟨(R Z2077 u120 120),(R Z5849 u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2944 121),Z7647,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u32 Z777 32),Z4234,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u32 Z1502 32),Z5129,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2243,(R Z6805 u64 64),Z2243,Z2243⟩,Z3259⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z888 u50 50),(R Z4362 u91 91),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨Z1553,Z5198,Z1553,Z1553⟩,⟨Z2290,Z6901,Z2290,Z2290⟩⟩,⟨⟨(R u65 Z202 65),Z3579,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1069 117),(R (R Z4754 u14 14) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1760,(R (R Z5428 u91 91) u124 124),Z1760,Z1760⟩,⟨(R u114 (R Z2610 u113 113) 114),(R Z7187 u64 64),(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩⟩,⟨⟨(R u65 Z415 65),Z3787,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1186,(R (R Z4840 u14 14) u78 78),Z1186,Z1186⟩,⟨(R Z1971 u110 110),Z5691,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2789 117),Z7437,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z3994 u14 14) u78 78),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1363,(R Z4955 u91 91),Z1363,Z1363⟩,⟨Z2145,(R Z6348 u64 64),Z2145,Z2145⟩,⟨(R u57 Z3010 57),Z7703,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3418,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z938,(R Z4538 u120 120),Z938,Z938⟩,⟨Z1569,Z5234,Z1569,Z1569⟩,⟨(R u46 Z2362 46),Z6940,(R u46 Z2362 46),(R u46 Z2362 46)⟩⟩,⟨⟨Z264,Z3619,Z264,Z264⟩,⟨Z1108,(R (R Z4773 u14 14) u78 78),Z1108,Z1108⟩,⟨Z1816,(R (R Z5477 u91 91) u120 120),Z1816,Z1816⟩,⟨(R Z2662 u113 113),Z7239,(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨Z476,Z3827,Z476,Z476⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z4858 u14 14) u78 78),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2009,Z5756,Z2009,Z2009⟩,⟨(R u117 Z2847 117),(R Z7482 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z716,(R (R Z4024 u14 14) u78 78),Z716,Z716⟩,⟨(R u32 Z1413 32),Z5010,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2187 u110 110),(R Z6531 u64 64),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7781 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3472,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u4 Z982 4),(R Z4606 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u32 Z1612 32),(R Z5310 u124 124),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u111 (R Z2451 u109 109) 111),(R Z7026 u64 64),(R u111 (R Z2451 u109 109) 111),(R u111 (R Z2451 u109 109) 111)⟩⟩,⟨⟨Z328,Z3682,Z328,Z328⟩,⟨Z1127,(R (R (R Z4791 u14 14) u78 78) u109 109),Z1127,Z1127⟩,⟨(R u68 Z1854 68),(R Z5528 u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2723 53),Z7301,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z523,Z3862,Z523,Z523⟩,⟨Z1302,(R (R (R Z4876 u14 14) u78 78) u109 109),Z1302,Z1302⟩,⟨Z2035,(R Z5794 u109 109),Z2035,Z2035⟩,⟨(R u57 Z2926 57),Z7595,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z745,Z4122,Z745,Z745⟩,⟨Z1476,(R Z5065 u109 109),Z1476,Z1476⟩,⟨Z2223,Z6716,Z2223,Z2223⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3531,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1023,(R (R (R Z4736 u14 14) u78 78) u91 91),Z1023,Z1023⟩,⟨(R u65 Z1698 65),(R Z5378 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2499,Z7113,Z2499,Z2499⟩⟩,⟨⟨(R u68 Z361 68),Z3729,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1162,(R (R (R (R Z4810 u14 14) u78 78) u91 91) u124 124),Z1162,Z1162⟩,⟨(R Z1919 u109 109),(R (R Z5562 u109 109) u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2745 117),(R Z7391 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3885,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1329,(R (R (R Z4899 u14 14) u78 78) u120 120),Z1329,Z1329⟩,⟨(R Z2081 u120 120),(R Z5871 u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2949 57),(R Z7659 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z806 u78 78),Z4250,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1509,Z5148,Z1509,Z1509⟩,⟨Z2253,Z6824,Z2253,Z2253⟩,(R (R Z3314 u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3323,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z811,(R Z4302 u124 124),Z811,Z811⟩,⟨(R Z1525 u14 14),Z5160,(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2259,(R Z6847 u64 64),Z2259,Z2259⟩⟩,⟨⟨(R u68 Z169 68),Z3548,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u53 Z1038 53),(R (R Z4742 u14 14) u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1734,(R Z5392 u109 109),Z1734,Z1734⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7136 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z372 68),Z3737,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1172,(R (R Z4816 u14 14) u78 78),Z1172,Z1172⟩,⟨(R u46 Z1939 46),(R Z5582 u120 120),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2755 53),Z7412,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z3975 u14 14) u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1337,Z4904,Z1337,Z1337⟩,⟨(R u57 Z2095 57),(R Z6097 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u114 Z2977 114) 121),Z7673,(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3380,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u114 Z897 114),Z4418,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u32 Z1558 32),(R Z5213 u91 91),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u46 Z2302 46),Z6911,(R u46 Z2302 46),(R u46 Z2302 46)⟩⟩,⟨⟨(R u65 Z213 65),Z3591,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1090,(R (R (R Z4760 u14 14) u78 78) u109 109),Z1090,Z1090⟩,⟨Z1788,(R (R Z5456 u91 91) u109 109),Z1788,Z1788⟩,⟨Z2634,Z7196,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z427 65),Z3795,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1196 32),(R (R (R Z4846 u14 14) u78 78) u124 124),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z1976 u110 110),Z5715,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2810 53),Z7447,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4007 u14 14) u78 78),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u32 Z1395 32),(R Z4965 u91 91),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2164,Z6425,Z2164,Z2164⟩,⟨(R u57 Z3015 57),Z7718,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3427,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z956,Z4562,Z956,Z956⟩,⟨Z1594,(R Z5265 u124 124),Z1594,Z1594⟩,⟨(R u111 Z2434 111),(R Z6970 u64 64),(R u111 Z2434 111),(R u111 Z2434 111)⟩⟩,⟨⟨(R Z279 u78 78),Z3637,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1116,(R (R Z4779 u14 14) u78 78),Z1116,Z1116⟩,⟨(R u4 Z1827 4),(R (R (R Z5484 u91 91) u109 109) u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2672,Z7259,Z2672,Z2672⟩⟩,⟨⟨(R Z491 u78 78),Z3832,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u57 Z1250 57),(R (R (R Z4864 u14 14) u78 78) u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u111 Z2014 111),(R Z5763 u109 109),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R Z2881 u64 64),Z7513,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z732,(R (R (R Z4037 u14 14) u78 78) u124 124),Z732,Z732⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5021 u109 109),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2204,Z6545,Z2204,Z2204⟩,⟨Z3158,Z7797,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3493,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u4 Z990 4),(R Z4646 u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u32 Z1623 32),(R (R Z5319 u91 91) u109 109),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u46 Z2469 46),Z7048,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨Z334,Z3690,Z334,Z334⟩,⟨Z1134,(R (R Z4797 u14 14) u78 78),Z1134,Z1134⟩,⟨(R u68 Z1863 68),(R Z5538 u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2729 53),Z7338,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z544 u91 91),Z3873,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1313,(R (R (R Z4882 u14 14) u78 78) u109 109),Z1313,Z1313⟩,⟨Z2050,(R Z5812 u120 120),Z2050,Z2050⟩,⟨(R u121 Z2931 121),Z7634,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u111 Z750 111),(R Z4174 u120 120),(R u111 Z750 111),(R u111 Z750 111)⟩,⟨Z1495,(R Z5092 u91 91),Z1495,Z1495⟩,⟨Z2230,(R Z6763 u64 64),Z2230,Z2230⟩,Z3244⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3339,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),(R Z4314 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1544,(R Z5167 u109 109),Z1544,Z1544⟩,⟨Z2268,Z6869,Z2268,Z2268⟩⟩,⟨⟨(R u68 Z173 68),Z3566,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1056 117),(R (R (R Z4747 u14 14) u78 78) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1743,Z5401,Z1743,Z1743⟩,⟨(R u114 Z2601 114),Z7173,(R u114 Z2601 114),(R u114 Z2601 114)⟩⟩,⟨⟨(R u68 Z379 68),Z3745,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1177,(R (R Z4821 u14 14) u78 78),Z1177,Z1177⟩,⟨Z1951,Z5662,Z1951,Z1951⟩,⟨(R u53 Z2762 53),Z7425,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z3982 u14 14) u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1344,Z4919,Z1344,Z1344⟩,⟨(R u121 Z2123 121),(R Z6168 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 (R u114 Z2981 114) 121),Z7688,(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3386,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u114 Z905 114),Z4486,(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u32 Z1562 32),(R (R Z5219 u91 91) u124 124),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u46 Z2350 46),Z6921,(R u46 Z2350 46),(R u46 Z2350 46)⟩⟩,⟨⟨Z225,Z3596,Z225,Z225⟩,⟨Z1099,(R (R (R Z4765 u14 14) u78 78) u124 124),Z1099,Z1099⟩,⟨Z1799,(R Z5468 u91 91),Z1799,Z1799⟩,⟨Z2646,Z7215,Z2646,Z2646⟩⟩,⟨⟨Z436,Z3801,Z436,Z436⟩,⟨Z1205,(R (R Z4850 u14 14) u78 78),Z1205,Z1205⟩,⟨Z2000,(R (R Z5729 u109 109) u124 124),Z2000,Z2000⟩,⟨(R u53 Z2820 53),(R Z7460 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z705,(R (R Z4013 u14 14) u78 78),Z705,Z705⟩,⟨(R u32 Z1400 32),(R Z4975 u120 120),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2177,(R Z6489 u64 64),Z2177,Z2177⟩,⟨Z3072,Z7736,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3443,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z968 u91 91),(R Z4575 u120 120),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5278,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u111 Z2444 111),Z6983,(R u111 Z2444 111),(R u111 Z2444 111)⟩⟩,⟨⟨Z302,Z3644,Z302,Z302⟩,⟨Z1120,(R (R Z4783 u14 14) u78 78),Z1120,Z1120⟩,⟨(R u4 Z1834 4),(R (R Z5504 u91 91) u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2684,(R Z7277 u64 64),Z2684,Z2684⟩⟩,⟨⟨Z506,Z3840,Z506,Z506⟩,⟨(R u121 Z1279 121),(R (R (R Z4868 u14 14) u78 78) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u111 Z2021 111),Z5772,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u57 Z2914 57),Z7540,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z737,(R (R Z4041 u14 14) u78 78),Z737,Z737⟩,⟨Z1455,(R Z5034 u109 109),Z1455,Z1455⟩,⟨(R Z2214 u47 47),(R Z6567 u64 64),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R Z3205 u110 110),(R Z7807 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3500,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1006 68),(R Z4718 u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5330,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u111 Z2486 111),Z7070,(R u111 Z2486 111),(R u111 Z2486 111)⟩⟩,⟨⟨(R u4 Z341 4),Z3716,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1146,(R (R (R Z4802 u14 14) u78 78) u91 91),Z1146,Z1146⟩,⟨(R u53 Z1879 53),(R Z5547 u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2735 53),(R Z7361 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3877,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1319,(R (R Z4887 u14 14) u78 78),Z1319,Z1319⟩,⟨Z2060,(R (R Z5829 u109 109) u124 124),Z2060,Z2060⟩,⟨(R u121 Z2938 121),Z7641,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u32 Z764 32),(R Z4196 u91 91),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1499,Z5108,Z1499,Z1499⟩,⟨Z2235,Z6788,Z2235,Z2235⟩,(R u111 Z3254 111)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3353,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z864,(R (R Z4354 u91 91) u120 120),Z864,Z864⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5188 u120 120),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2279,Z6885,Z2279,Z2279⟩⟩,⟨⟨(R u1 Z180 1),Z3574,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1064 117),(R (R Z4751 u14 14) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u114 Z1750 114),Z5417,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u114 (R Z2607 u113 113) 114),Z7182,(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩⟩,⟨⟨(R u1 Z398 1),Z3763,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1181,(R (R Z4825 u14 14) u78 78),Z1181,Z1181⟩,⟨Z1963,(R Z5680 u109 109),Z1963,Z1963⟩,⟨(R u117 (R u114 Z2786 114) 117),(R Z7433 u64 64),(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨Z599,(R (R (R Z3990 u14 14) u78 78) u91 91),Z599,Z599⟩,⟨Z1352,(R Z4944 u109 109),Z1352,Z1352⟩,⟨(R u46 Z2137 46),Z6253,(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u57 Z3001 57),Z7698,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨Z35,Z3413,Z35,Z35⟩,⟨Z922,Z4510,Z922,Z922⟩,⟨Z1566,(R Z5231 u120 120),Z1566,Z1566⟩,⟨(R u46 Z2356 46),Z6934,(R u46 Z2356 46),(R u46 Z2356 46)⟩⟩,⟨⟨Z251,Z3615,Z251,Z251⟩,⟨Z1104,(R (R (R Z4769 u14 14) u78 78) u91 91),Z1104,Z1104⟩,⟨Z1813,(R (R Z5473 u91 91) u109 109),Z1813,Z1813⟩,⟨Z2659,Z7229,Z2659,Z2659⟩⟩,⟨⟨(R Z462 u14 14),Z3809,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R (R Z4855 u14 14) u78 78) u120 120),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u111 Z2005 111),Z5746,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u117 Z2844 117),Z7474,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z710,(R (R (R Z4020 u14 14) u78 78) u109 109),Z710,Z710⟩,⟨(R u32 Z1405 32),Z5000,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2184 u110 110),Z6497,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R Z3077 u64 64),(R Z7758 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3469,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z976 4),Z4584,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u32 Z1608 32),(R Z5290 u109 109),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u111 (R Z2448 u109 109) 111),(R Z7008 u64 64),(R u111 (R Z2448 u109 109) 111),(R u111 (R Z2448 u109 109) 111)⟩⟩,⟨⟨Z321,Z3651,Z321,Z321⟩,⟨Z1124,(R (R Z4788 u14 14) u78 78),Z1124,Z1124⟩,⟨(R u68 Z1848 68),(R Z5508 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R Z2717 u120 120) u124 124),Z7295,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨Z517,Z3859,Z517,Z517⟩,⟨Z1291,(R (R (R Z4873 u14 14) u78 78) u124 124),Z1291,Z1291⟩,⟨Z2030,(R Z5786 u124 124),Z2030,Z2030⟩,⟨(R u57 Z2920 57),Z7582,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u111 Z741 111),(R (R Z4048 u14 14) u78 78),(R u111 Z741 111),(R u111 Z741 111)⟩,⟨Z1471,Z5056,Z1471,Z1471⟩,⟨(R u111 Z2220 111),Z6653,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R Z3209 u110 110),(R Z7826 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3506,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1013 68),(R (R Z4733 u14 14) u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u65 Z1689 65),(R Z5370 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 Z2490 111),(R Z7081 u64 64),(R u111 Z2490 111),(R u111 Z2490 111)⟩⟩,⟨⟨(R u4 Z351 4),Z3725,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1158,(R (R (R Z4806 u14 14) u78 78) u91 91),Z1158,Z1158⟩,⟨(R u117 Z1907 117),(R Z5555 u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2740 117),(R Z7369 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3882,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1326,(R (R Z4896 u14 14) u78 78),Z1326,Z1326⟩,⟨Z2078,Z5852,Z2078,Z2078⟩,⟨(R u121 (R Z2945 u113 113) 121),(R Z7651 u64 64),(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨(R u32 Z778 32),(R Z4238 u120 120),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u32 Z1504 32),(R Z5130 u109 109),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2245,(R Z6817 u64 64),Z2245,Z2245⟩,Z3293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3372,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z889 u50 50),(R Z4366 u91 91),(R Z889 u50 50),(R Z889 u50 50)⟩,⟨(R u32 Z1554 32),(R Z5200 u109 109),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R Z2291 u124 124),Z6902,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨(R u65 Z206 65),Z3582,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1076,(R (R Z4756 u14 14) u78 78),Z1076,Z1076⟩,⟨Z1765,(R Z5429 u91 91),Z1765,Z1765⟩,⟨(R u114 (R Z2611 u113 113) 114),Z7189,(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩⟩,⟨⟨(R u65 Z418 65),Z3789,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1187 32),(R (R (R Z4841 u14 14) u78 78) u109 109),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z1972 u110 110),Z5692,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2806,Z7438,Z2806,Z2806⟩⟩,⟨⟨Z637,(R (R Z3996 u14 14) u78 78),Z637,Z637⟩,⟨Z1364,(R Z4956 u91 91),Z1364,Z1364⟩,⟨(R u46 Z2147 46),Z6361,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 Z3011 57),(R Z7704 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3420,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z940,Z4546,Z940,Z940⟩,⟨Z1570,(R Z5254 u120 120),Z1570,Z1570⟩,⟨(R u46 Z2365 46),(R Z6945 u64 64),(R u46 Z2365 46),(R u46 Z2365 46)⟩⟩,⟨⟨Z270,Z3620,Z270,Z270⟩,⟨Z1110,(R (R Z4774 u14 14) u78 78),Z1110,Z1110⟩,⟨Z1817,(R (R Z5478 u91 91) u124 124),Z1817,Z1817⟩,⟨(R Z2663 u113 113),Z7242,(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨Z482,Z3828,Z482,Z482⟩,⟨Z1235,(R (R Z4859 u14 14) u78 78),Z1235,Z1235⟩,⟨Z2010,(R Z5757 u120 120),Z2010,Z2010⟩,⟨(R u117 Z2848 117),(R Z7488 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z717,(R (R Z4029 u14 14) u78 78),Z717,Z717⟩,⟨Z1418,Z5012,Z1418,Z1418⟩,⟨(R Z2188 u110 110),(R Z6532 u64 64),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7782,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3475,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u4 Z984 4),(R Z4609 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u32 Z1614 32),(R Z5311 u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u111 (R Z2453 u109 109) 111),(R Z7030 u64 64),(R u111 (R Z2453 u109 109) 111),(R u111 (R Z2453 u109 109) 111)⟩⟩,⟨⟨Z329,Z3683,Z329,Z329⟩,⟨Z1128,(R (R Z4792 u14 14) u78 78),Z1128,Z1128⟩,⟨(R u68 Z1857 68),Z5530,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2724 53),Z7302,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z526,Z3863,Z526,Z526⟩,⟨Z1304,(R (R (R Z4878 u14 14) u78 78) u109 109),Z1304,Z1304⟩,⟨Z2036,(R Z5798 u120 120),Z2036,Z2036⟩,⟨(R u57 Z2927 57),(R Z7596 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u111 Z746 111),Z4126,(R u111 Z746 111),(R u111 Z746 111)⟩,⟨Z1478,Z5066,Z1478,Z1478⟩,⟨Z2224,Z6725,Z2224,Z2224⟩,(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3538,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u53 Z1027 53),(R (R Z4737 u14 14) u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u65 Z1700 65),Z5381,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2500,(R Z7117 u64 64),Z2500,Z2500⟩⟩,⟨⟨(R u68 Z365 68),Z3730,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1163,(R (R (R Z4811 u14 14) u78 78) u91 91),Z1163,Z1163⟩,⟨Z1924,(R (R Z5563 u109 109) u124 124),Z1924,Z1924⟩,⟨(R u117 Z2749 117),(R Z7397 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3886,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1330,(R (R (R Z4900 u14 14) u78 78) u120 120),Z1330,Z1330⟩,⟨(R Z2082 u120 120),Z5914,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2950 57),(R Z7666 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z4254 u91 91),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u32 Z1511 32),Z5152,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2254,(R Z6828 u64 64),Z2254,Z2254⟩,(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3325,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u1 Z814 1),(R Z4303 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1531,(R Z5161 u120 120),Z1531,Z1531⟩,⟨Z2264,(R Z6855 u64 64),Z2264,Z2264⟩⟩,⟨⟨(R u68 Z170 68),Z3550,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u53 Z1041 53),(R (R (R Z4743 u14 14) u78 78) u109 109),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1735 u50 50),(R (R Z5393 u109 109) u120 120),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u114 Z2598 114),Z7146,(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨(R u68 Z373 68),Z3738,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1174,(R (R Z4817 u14 14) u78 78),Z1174,Z1174⟩,⟨(R u46 Z1942 46),(R Z5584 u124 124),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2756 53),Z7414,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z3976 u14 14) u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1338,Z4909,Z1338,Z1338⟩,⟨(R u121 Z2112 121),(R Z6099 u64 64),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2978 121),(R Z7677 u64 64),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3382,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u114 Z899 114),Z4470,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u32 Z1559 32),(R Z5215 u91 91),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u46 Z2304 46),(R Z6916 u64 64),(R u46 Z2304 46),(R u46 Z2304 46)⟩⟩,⟨⟨(R u65 Z214 65),Z3593,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1093,(R (R Z4761 u14 14) u78 78),Z1093,Z1093⟩,⟨Z1789,(R (R Z5461 u91 91) u124 124),Z1789,Z1789⟩,⟨Z2635,Z7197,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z428 65),Z3797,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1197 32),(R (R Z4847 u14 14) u78 78),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1977,(R Z5721 u120 120),Z1977,Z1977⟩,⟨(R u53 Z2817 53),(R Z7452 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4008 u14 14) u78 78),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1396,Z4967,Z1396,Z1396⟩,⟨Z2166,Z6449,Z2166,Z2166⟩,⟨(R u121 Z3036 121),(R Z7722 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3428,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z964 u91 91),Z4570,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1595,Z5266,Z1595,Z1595⟩,⟨(R u111 Z2435 111),Z6973,(R u111 Z2435 111),(R u111 Z2435 111)⟩⟩,⟨⟨(R Z280 u78 78),Z3639,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1117,(R (R (R Z4780 u14 14) u78 78) u120 120),Z1117,Z1117⟩,⟨(R u4 Z1828 4),(R (R (R Z5485 u91 91) u109 109) u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2673,Z7260,Z2673,Z2673⟩⟩,⟨⟨(R Z492 u78 78),Z3833,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u121 Z1268 121),(R (R (R Z4865 u14 14) u78 78) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2016,(R (R Z5764 u109 109) u120 120),Z2016,Z2016⟩,⟨(R Z2883 u64 64),(R Z7521 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z733,(R (R (R Z4038 u14 14) u78 78) u124 124),Z733,Z733⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5026 u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2209,Z6549,Z2209,Z2209⟩,⟨(R Z3180 u64 64),Z7801,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3495,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z999 68),Z4666,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5325 u91 91),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2472,(R Z7052 u64 64),Z2472,Z2472⟩⟩,⟨⟨(R u4 Z335 4),Z3691,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1135,(R (R Z4798 u14 14) u78 78),Z1135,Z1135⟩,⟨(R u68 Z1864 68),Z5540,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2731 53),(R Z7342 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z545 u91 91),Z3874,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1315,(R (R Z4884 u14 14) u78 78),Z1315,Z1315⟩,⟨Z2052,(R Z5814 u124 124),Z2052,Z2052⟩,⟨(R u121 Z2933 121),Z7635,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u111 Z751 111),Z4182,(R u111 Z751 111),(R u111 Z751 111)⟩,⟨Z1496,(R Z5093 u91 91),Z1496,Z1496⟩,⟨(R u111 Z2232 111),Z6781,(R u111 Z2232 111),(R u111 Z2232 111)⟩,(R u111 Z3245 111)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3341,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z849 65),(R Z4330 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5168 u109 109) u120 120),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2269,(R Z6873 u64 64),Z2269,Z2269⟩⟩,⟨⟨(R u68 Z174 68),Z3568,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 Z1058 117),(R (R (R Z4748 u14 14) u78 78) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u114 Z1744 114),(R Z5414 u120 120),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u114 Z2602 114),Z7176,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨Z387,Z3756,Z387,Z387⟩,⟨Z1178,(R (R (R Z4822 u14 14) u78 78) u120 120),Z1178,Z1178⟩,⟨Z1954,(R Z5664 u109 109),Z1954,Z1954⟩,⟨(R u53 Z2763 53),Z7428,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z3984 u14 14) u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1346,Z4935,Z1346,Z1346⟩,⟨(R u121 Z2125 121),Z6189,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2982 121),Z7691,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3388,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u114 Z908 114),(R Z4498 u120 120),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u32 Z1563 32),(R Z5220 u91 91),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u46 Z2351 46),Z6923,(R u46 Z2351 46),(R u46 Z2351 46)⟩⟩,⟨⟨Z228,Z3602,Z228,Z228⟩,⟨Z1100,(R (R Z4766 u14 14) u78 78),Z1100,Z1100⟩,⟨Z1803,(R (R Z5469 u91 91) u120 120),Z1803,Z1803⟩,⟨Z2648,Z7221,Z2648,Z2648⟩⟩,⟨⟨Z440,Z3803,Z440,Z440⟩,⟨Z1209,(R (R (R Z4851 u14 14) u78 78) u109 109),Z1209,Z1209⟩,⟨(R Z2001 u47 47),(R Z5734 u120 120),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2821 53),Z7468,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z706,(R (R Z4015 u14 14) u78 78),Z706,Z706⟩,⟨(R u32 Z1401 32),Z4977,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2178,(R Z6491 u64 64),Z2178,Z2178⟩,⟨(R Z3073 u64 64),(R Z7740 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3445,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z969 u91 91),(R Z4578 u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5281 u120 120),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u111 Z2445 111),Z6986,(R u111 Z2445 111),(R u111 Z2445 111)⟩⟩,⟨⟨Z303,Z3645,Z303,Z303⟩,⟨Z1121,(R (R (R Z4784 u14 14) u78 78) u91 91),Z1121,Z1121⟩,⟨(R u4 Z1836 4),(R (R Z5505 u91 91) u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2689 u50 50),(R Z7282 u64 64),(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨Z512,Z3841,Z512,Z512⟩,⟨(R u121 Z1280 121),(R (R Z4869 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2022,Z5781,Z2022,Z2022⟩,⟨(R u57 Z2916 57),Z7567,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u111 Z738 111),(R (R Z4042 u14 14) u78 78),(R u111 Z738 111),(R u111 Z738 111)⟩,⟨Z1464,(R Z5048 u124 124),Z1464,Z1464⟩,⟨(R Z2215 u47 47),(R Z6568 u64 64),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3206,(R Z7817 u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3501,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1008 68),(R Z4722 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5333,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u111 Z2487 111),Z7076,(R u111 Z2487 111),(R u111 Z2487 111)⟩⟩,⟨⟨(R u4 Z345 4),Z3719,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1151,(R (R (R Z4803 u14 14) u78 78) u91 91),Z1151,Z1151⟩,⟨(R u53 Z1885 53),(R Z5548 u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2736 53),Z7364,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3879,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1320,(R (R Z4888 u14 14) u78 78),Z1320,Z1320⟩,⟨Z2067,(R (R Z5835 u109 109) u124 124),Z2067,Z2067⟩,⟨(R u121 Z2940 121),(R Z7642 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u32 Z766 32),Z4206,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨Z1500,(R Z5111 u120 120),Z1500,Z1500⟩,⟨Z2239,(R Z6792 u64 64),Z2239,Z2239⟩,(R u111 Z3256 111)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3355,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z885,(R (R Z4356 u91 91) u120 120),Z885,Z885⟩,⟨(R Z1551 u78 78),(R Z5190 u124 124),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2281,Z6886,Z2281,Z2281⟩⟩,⟨⟨(R u1 Z182 1),Z3575,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u117 Z1065 117),(R (R Z4752 u14 14) u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u114 Z1752 114),(R Z5421 u91 91),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u114 (R Z2608 u113 113) 114),Z7183,(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩⟩,⟨⟨(R u1 Z401 1),Z3784,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1182,(R (R Z4838 u14 14) u78 78),Z1182,Z1182⟩,⟨Z1966,(R (R Z5684 u109 109) u124 124),Z1966,Z1966⟩,⟨(R u117 Z2787 117),Z7434,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z615,(R (R (R Z3991 u14 14) u78 78) u91 91),Z615,Z615⟩,⟨Z1358,(R Z4949 u124 124),Z1358,Z1358⟩,⟨Z2140,Z6309,Z2140,Z2140⟩,⟨(R u57 Z3002 57),Z7699,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3415,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z928,Z4514,Z928,Z928⟩,⟨Z1567,(R Z5232 u124 124),Z1567,Z1567⟩,⟨(R u46 Z2359 46),Z6935,(R u46 Z2359 46),(R u46 Z2359 46)⟩⟩,⟨⟨(R Z253 u14 14),Z3616,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1105,(R (R Z4770 u14 14) u78 78),Z1105,Z1105⟩,⟨Z1814,(R Z5474 u91 91),Z1814,Z1814⟩,⟨(R Z2660 u113 113),Z7232,(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨Z464,Z3823,Z464,Z464⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R (R Z4856 u14 14) u78 78) u124 124),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2007,(R Z5749 u120 120),Z2007,Z2007⟩,⟨(R u117 Z2845 117),Z7477,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z711,(R (R Z4022 u14 14) u78 78),Z711,Z711⟩,⟨(R u32 Z1407 32),Z5002,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2185 u110 110),Z6513,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7762 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3470,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u4 Z978 4),Z4586,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u32 Z1609 32),(R Z5294 u120 120),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u111 (R Z2449 u109 109) 111),(R Z7015 u64 64),(R u111 (R Z2449 u109 109) 111),(R u111 (R Z2449 u109 109) 111)⟩⟩,⟨⟨Z323,Z3675,Z323,Z323⟩,⟨Z1125,(R (R Z4789 u14 14) u78 78),Z1125,Z1125⟩,⟨(R u68 Z1851 68),Z5521,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2721 53),Z7296,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z518,Z3860,Z518,Z518⟩,⟨Z1296,(R (R Z4874 u14 14) u78 78),Z1296,Z1296⟩,⟨Z2032,(R Z5787 u124 124),Z2032,Z2032⟩,⟨(R u57 Z2921 57),Z7586,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z743,Z4082,Z743,Z743⟩,⟨Z1473,Z5063,Z1473,Z1473⟩,⟨(R u111 Z2221 111),Z6655,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨Z3211,(R Z7836 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3527,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1015 68),(R (R Z4734 u14 14) u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u65 Z1692 65),Z5373,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2497,Z7107,Z2497,Z2497⟩⟩,⟨⟨(R u4 Z352 4),Z3726,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1160,(R (R (R Z4808 u14 14) u78 78) u91 91),Z1160,Z1160⟩,⟨(R u117 Z1909 117),Z5557,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2741 117),(R Z7382 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3883,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1327,(R (R Z4897 u14 14) u78 78),Z1327,Z1327⟩,⟨(R Z2079 u120 120),(R Z5866 u124 124),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z2946,Z7654,Z2946,Z2946⟩⟩,⟨⟨(R Z780 u14 14),(R Z4242 u124 124),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1505,Z5133,Z1505,Z1505⟩,⟨Z2247,Z6818,Z2247,Z2247⟩,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3373,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z890 u50 50),Z4382,(R Z890 u50 50),(R Z890 u50 50)⟩,⟨(R u32 Z1555 32),(R Z5208 u91 91),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R Z2292 u124 124),Z6905,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨(R u65 Z207 65),Z3585,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1084,(R (R Z4757 u14 14) u78 78),Z1084,Z1084⟩,⟨Z1770,(R Z5430 u91 91),Z1770,Z1770⟩,⟨Z2613,Z7190,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z421 65),Z3791,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1190 32),(R (R Z4842 u14 14) u78 78),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z1973,(R Z5704 u120 120),Z1973,Z1973⟩,⟨(R u53 Z2807 53),Z7439,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z639,(R (R Z4002 u14 14) u78 78),Z639,Z639⟩,⟨Z1366,(R Z4961 u91 91),Z1366,Z1366⟩,⟨(R u46 Z2149 46),Z6377,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u57 Z3012 57),Z7706,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3422,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z941,Z4554,Z941,Z941⟩,⟨Z1571,Z5256,Z1571,Z1571⟩,⟨(R u46 (R Z2374 u14 14) 46),Z6953,(R u46 (R Z2374 u14 14) 46),(R u46 (R Z2374 u14 14) 46)⟩⟩,⟨⟨(R Z275 u78 78),Z3632,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1113,(R (R Z4775 u14 14) u78 78),Z1113,Z1113⟩,⟨Z1818,(R Z5479 u91 91),Z1818,Z1818⟩,⟨(R Z2665 u113 113),Z7243,(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R Z487 u78 78),Z3829,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u57 Z1239 57),(R (R (R Z4860 u14 14) u78 78) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u111 Z2011 111),(R Z5758 u124 124),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R Z2857 u120 120),Z7495,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z719,(R (R Z4032 u14 14) u78 78),Z719,Z719⟩,⟨(R (R Z1441 u91 91) u96 96),Z5016,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2189,Z6533,Z2189,Z2189⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7786 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3488,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u4 Z986 4),(R (R Z4634 u109 109) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u32 Z1617 32),(R Z5316 u91 91),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2454,(R Z7036 u64 64),Z2454,Z2454⟩⟩,⟨⟨Z330,Z3684,Z330,Z330⟩,⟨Z1129,(R (R Z4794 u14 14) u78 78),Z1129,Z1129⟩,⟨(R u68 Z1859 68),Z5532,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2725 53),(R Z7306 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z540 u91 91),Z3864,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1305,(R (R (R (R Z4879 u14 14) u78 78) u109 109) u120 120),Z1305,Z1305⟩,⟨Z2038,Z5800,Z2038,Z2038⟩,⟨(R u57 Z2928 57),Z7599,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u111 Z747 111),Z4142,(R u111 Z747 111),(R u111 Z747 111)⟩,⟨Z1479,Z5071,Z1479,Z1479⟩,⟨Z2225,(R Z6730 u64 64),Z2225,Z2225⟩,(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3539,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u53 Z1030 53),(R (R Z4739 u14 14) u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u65 Z1703 65),(R Z5382 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2506 u110 110),Z7119,(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨(R u68 Z366 68),Z3732,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1165,(R (R (R Z4812 u14 14) u78 78) u91 91),Z1165,Z1165⟩,⟨Z1928,(R Z5564 u109 109),Z1928,Z1928⟩,⟨(R u117 Z2751 117),Z7399,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z3914 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1331,(R (R (R Z4901 u14 14) u78 78) u124 124),Z1331,Z1331⟩,⟨Z2083,Z5989,Z2083,Z2083⟩,⟨(R u57 Z2952 57),Z7667,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z4282 u109 109),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u32 Z1513 32),(R Z5153 u120 120),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2255,Z6830,Z2255,Z2255⟩,(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38730 ok38730)
