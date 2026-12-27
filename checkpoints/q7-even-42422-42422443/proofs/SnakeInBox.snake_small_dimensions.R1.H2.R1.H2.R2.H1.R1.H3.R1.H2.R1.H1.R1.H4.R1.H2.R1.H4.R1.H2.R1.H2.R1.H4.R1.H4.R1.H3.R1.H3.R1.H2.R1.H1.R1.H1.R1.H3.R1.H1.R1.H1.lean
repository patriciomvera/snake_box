import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s35808 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260685) (lf 1153022669609173012) (lf 90117)) (node (lf 11476967587) (lf 16912523388) (lf 1153049061244076102) (lf 11476967587)) (node (lf 1423205656064114740) (lf 102262098214970) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 69825498701903) (lf 140754333909014) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 7379454317793767374980) (lf 3522875) (lf 8560226081394077073430) (lf 7379454317793767374980)) (node (lf 3959808043) (lf 1135033558256893959) (lf 3959808043) (lf 3959808043)) (node (lf 1035945575395639430) (lf 15435874404) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108541313192) (lf 972878681226281016) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 5570256915) (lf 3424615) (lf 96768029491236) (lf 5570256915)) (node (lf 62125695688721) (lf 11677925422) (lf 62125695688721) (lf 62125695688721)) (node (lf 53331750412361) (lf 138546787516494) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577312605488510795824) (lf 8559955859918876213260) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1269899) (lf 837768495663366196) (lf 7674737344151785357360) (lf 1269899)) (node (lf 31339772698647) (lf 1144013269855141940) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151174) (lf 138546787582064) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13872496543863466164280) (lf 7674584203072756809742) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1597575) (lf 3227927) (lf 122055723565076) (lf 1597575)) (node (lf 99517413531813) (lf 116553870327813) (lf 99517413531813) (lf 99517413531813)) (node (lf 69823216705583) (lf 119860458373196) (lf 69823216705583) (lf 69823216705583)) (node (lf 1585320401457315872) (lf 1022424878290599968) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 11476885643) (lf 3342663) (lf 1153030366593335322) (lf 11476885643)) (node (lf 33538124849165) (lf 837764093925867564) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027399365) (lf 963882476215320652) (lf 14027399365) (lf 14027399365)) (node (lf 1941731) (lf 1022425979815510078) (lf 1941731) (lf 1941731))) (node (node (lf 83418980840614172431630340) (lf 3391859) (lf 114360215797796) (lf 83418980840614172431630340)) (node (lf 3557187619) (lf 963865985285799982) (lf 3557187619) (lf 3557187619)) (node (lf 14027391120) (lf 116556286427220) (lf 14027391120) (lf 14027391120)) (node (lf 2007251) (lf 7674584201973245181964) (lf 2007251) (lf 2007251))) (node (node (lf 12684845197) (lf 12214919222) (lf 7674701319752812838968) (lf 12684845197)) (node (lf 9076653869361651925142) (lf 8486421108292781178934) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571270) (lf 1022435872064864268) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1711436586065690684) (lf 104463134605326) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 1105927) (lf 3309861) (lf 1153009475603660822) (lf 1105927)) (node (lf 8486285992611741450374) (lf 139646433083399) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13624713411) (lf 16912449614) (lf 13624713411) (lf 13624713411)) (node (lf 107598678058756990325784612) (lf 1022431475628900388) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 9961593089371192508422) (lf 3473749) (lf 7231916398394055458848) (lf 9961593089371192508422)) (node (lf 8707709974640019669132) (lf 954857684640317484) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698504331) (lf 1144026463994675276) (lf 14698504331) (lf 14698504331)) (node (lf 7584194637) (lf 140752723689542) (lf 7584194637) (lf 7584194637))) (node (node (lf 14429642899) (lf 3416479) (lf 104464745218086) (lf 14429642899)) (node (lf 31339638579221) (lf 116560312827956) (lf 31339638579221) (lf 31339638579221)) (node (lf 14698569923) (lf 117655261151318) (lf 14698569923) (lf 14698569923)) (node (lf 8389566565) (lf 7674692288364302270476) (lf 8389566565) (lf 8389566565))) (node (node (lf 12819112087) (lf 13691297868) (lf 118759872987196) (lf 12819112087)) (node (lf 101717040857256) (lf 963870383332311094) (lf 101717040857256) (lf 101717040857256)) (node (lf 103972048106303450790821912) (lf 1022435872199081998) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 141304358953151) (lf 1153003977911222292) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 598057) (lf 3375413) (lf 1153018271696814102) (lf 598057)) (node (lf 11879653543) (lf 1144031962157006934) (lf 11879653543) (lf 11879653543)) (node (lf 954873085387358340) (lf 14362280022) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 66528037642343) (lf 140752723427366) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9731956877) (lf 3539291) (lf 7674737335355692335136) (lf 9731956877)) (node (lf 97318524477583) (lf 9372080991117006307372) (lf 97318524477583) (lf 97318524477583)) (node (lf 1062963875027697804) (lf 1135024762163740750) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7584210991) (lf 14898978910) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805780631) (lf 11543830572) (lf 101166881374256) (lf 10805780631)) (node (lf 103916265447573) (lf 963869282075787316) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704738771093) (lf 1135026961187209306) (lf 134704738771093) (lf 134704738771093)) (node (lf 8523800631) (lf 7231790287708884205582) (lf 8523800631) (lf 8523800631))) (node (node (lf 999887088542466190) (lf 14630838362) (lf 8560181070686570725444) (lf 999887088542466190)) (node (lf 103916399648939) (lf 116560715481146) (lf 103916399648939) (lf 103916399648939)) (node (lf 12765696389844703002650) (lf 15234924564) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3162371) (lf 7674593213570546450452) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 155659) (lf 3211535) (lf 7674728321559367811092) (lf 155659)) (node (lf 12013887651) (lf 17046741118) (lf 127557308317776) (lf 12013887651)) (node (lf 139100906021045) (lf 963872582355566650) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825364418639) (lf 1022420479841370138) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 2885787659) (lf 3359043) (lf 127553416003606) (lf 2885787659)) (node (lf 11611234443) (lf 138547391594616) (lf 11611234443) (lf 11611234443)) (node (lf 5973286983) (lf 17046683748) (lf 5973286983) (lf 5973286983)) (node (lf 1007725) (lf 12349038648) (lf 1007725) (lf 1007725))) (node (node (lf 14161191059) (lf 3359083) (lf 7674674287159932289060) (lf 14161191059)) (node (lf 11216124826914795094032) (lf 7822338317239982850094) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62127843418185) (lf 8043744303011894837332) (lf 62127843418185) (lf 62127843418185)) (node (lf 958563) (lf 7969669056758351577100) (lf 958563) (lf 958563))) (node (node (lf 14698111123) (lf 12080701492) (lf 8560226095687728234544) (lf 14698111123)) (node (lf 93696104703966975552176150) (lf 12214452278) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122610110882003) (lf 1022395190134030348) (lf 122610110882003) (lf 122610110882003)) (node (lf 1024123) (lf 91268994875406) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1335443) (lf 3162395) (lf 1153049057888632852) (lf 1335443)) (node (lf 810742502000967812) (lf 117656804573262) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 140200551866551) (lf 13691125836) (lf 140200551866551) (lf 140200551866551)) (node (lf 827491) (lf 15235022880) (lf 827491) (lf 827491))) (node (node (lf 9887652990688889487364) (lf 3359055) (lf 1153035864151556122) (lf 9887652990688889487364)) (node (lf 90673421238059478307602444) (lf 116559775957036) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15638077641) (lf 112158239735884) (lf 15638077641) (lf 15638077641)) (node (lf 1958115) (lf 1044959920871243838) (lf 1958115) (lf 1958115))) (node (node (lf 12147925139) (lf 3539315) (lf 17181212708) (lf 12147925139)) (node (lf 12550840499) (lf 1035923579323858990) (lf 12550840499) (lf 12550840499)) (node (lf 6107603027) (lf 116556286525524) (lf 6107603027) (lf 6107603027)) (node (lf 2023603) (lf 6494001588452941152268) (lf 2023603) (lf 2023603))) (node (node (lf 12684796045) (lf 100064484425782) (lf 8191246182614638837816) (lf 12684796045)) (node (lf 1515577) (lf 981884780365332534) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061472918) (lf 140754333827084) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445872513900345131196) (lf 1153030365788028942) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 581639) (lf 3260711) (lf 90170020102166) (lf 581639)) (node (lf 1384489) (lf 116554675683333) (lf 1384489) (lf 1384489)) (node (lf 8338874188302428700867) (lf 14227865684) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 1044959919126413348) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 783705509597364358) (lf 3408215) (lf 8560081971703559094304) (lf 783705509597364358)) (node (lf 34637904994347) (lf 1144008871808450604) (lf 34637904994347) (lf 34637904994347)) (node (lf 12249124497688531386436) (lf 1144026463994773580) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7315693613) (lf 999913473130086480) (lf 7315693613) (lf 7315693613))) (node (node (lf 1253401) (lf 3539325) (lf 8560181054193896308774) (lf 1253401)) (node (lf 31339638464533) (lf 12080414772) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972369477) (lf 117655261184086) (lf 48933972369477) (lf 48933972369477)) (node (lf 7852564533) (lf 1153025967607234572) (lf 7852564533) (lf 7852564533))) (node (node (lf 14966841505) (lf 1089614) (lf 1153049060572987452) (lf 14966841505)) (node (lf 101716906541208) (lf 981884782378696758) (lf 101716906541208) (lf 101716906541208)) (node (lf 119311441764505) (lf 140754333843470) (lf 119311441764505) (lf 119311441764505)) (node (lf 140204310257855) (lf 6493974571253223391252) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1384583) (lf 3522869) (lf 1153022669743390742) (lf 1384583)) (node (lf 12416524453) (lf 8926298208) (lf 12416524453) (lf 12416524453)) (node (lf 47834058006599) (lf 14630551642) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454227529) (lf 936845487771353136) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10805715085) (lf 3408225) (lf 7969930276531855818784) (lf 10805715085)) (node (lf 96218744414351) (lf 810743598491795502) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523106831) (lf 1144034160575987790) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735119) (lf 2097379) (lf 8523735119) (lf 8523735119))) (node (node (lf 14563877013) (lf 1135001673023848492) (lf 103365904662576) (lf 14563877013)) (node (lf 6936804533563976614036) (lf 1135006070466002996) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9002984002601856041108) (lf 126451354222688) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114783975) (lf 6124994650483552600078) (lf 17114783975) (lf 17114783975))) (node (node (lf 999903581216882830) (lf 819207) (lf 118760409858116) (lf 999903581216882830)) (node (lf 105015911211163) (lf 12483067962) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066907) (lf 1022401787874983958) (lf 122610245066907) (lf 122610245066907)) (node (lf 3416479) (lf 6789194534027151147028) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178773) (lf 8560181044298291658772) (lf 77978150488493595035746308)) (node (lf 55528894275619) (lf 963882479369502796) (lf 122060286967896) (lf 55528894275619)) (node (lf 12685058221) (lf 9298140900131284402234) (lf 12685058221) (lf 12685058221)) (node (lf 17114587355) (lf 15234973722) (lf 17114587355) (lf 17114587355))) (node (node (lf 5033385995) (lf 3260741) (lf 8560009910810986151962) (lf 5033385995)) (node (lf 12550758563) (lf 7822203208151649861676) (lf 12550758563) (lf 12550758563)) (node (lf 7047028805) (lf 139653412798566) (lf 7047028805) (lf 7047028805)) (node (lf 1007727) (lf 140754334187576) (lf 1007727) (lf 1007727))) (node (node (lf 12013756563) (lf 3506539) (lf 7674692301558441803812) (lf 12013756563)) (node (lf 97318457409704) (lf 95663954706478) (lf 97318457409704) (lf 97318457409704)) (node (lf 62128917192721) (lf 9371909876321398472788) (lf 62128917192721) (lf 62128917192721)) (node (lf 974931) (lf 1153003977374351372) (lf 974931) (lf 974931))) (node (node (lf 14698111123) (lf 98964972798004) (lf 1153040263674527792) (lf 14698111123)) (node (lf 105015777091735) (lf 12214599734) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804653084887) (lf 1022405085738827788) (lf 135804653084887) (lf 135804653084887)) (node (lf 2072827) (lf 7674638246268285353998) (lf 2072827) (lf 2072827)))) (node (node (node (lf 106501) (lf 3178785) (lf 1153006177068728342) (lf 106501)) (node (lf 56628540203047) (lf 8926298190) (lf 56628540203047) (lf 56628540203047)) (node (lf 12819292335) (lf 14227767374) (lf 12819292335) (lf 12819292335)) (node (lf 1892579) (lf 140754333990944) (lf 1892579) (lf 1892579))) (node (node (lf 11610988683) (lf 3490127) (lf 7674584212968361459744) (lf 11610988683)) (node (lf 97318390243469) (lf 11543543852) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107537483) (lf 8486457149184428113996) (lf 6107537483) (lf 6107537483)) (node (lf 1859755) (lf 15235317828) (lf 1859755) (lf 1859755))) (node (node (lf 14295670933) (lf 3424633) (lf 96768163708966) (lf 14295670933)) (node (lf 12282388643) (lf 819754093462863924) (lf 12282388643) (lf 12282388643)) (node (lf 6107586579) (lf 9372081013107238862932) (lf 6107586579) (lf 6107586579)) (node (lf 1859763) (lf 96766418878476) (lf 1859763) (lf 1859763))) (node (node (lf 103364831690892) (lf 12483338298) (lf 118759604551736) (lf 103364831690892)) (node (lf 66524279136281) (lf 100063611830326) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526426882133) (lf 1022405085873045518) (lf 66526426882133) (lf 66526426882133)) (node (lf 2089087) (lf 127552879132686) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1630343) (lf 3457325) (lf 8560036930209727168534) (lf 1630343)) (node (lf 7046766631) (lf 116557159006292) (lf 7046766631) (lf 7046766631)) (node (lf 55531042086981) (lf 14228062292) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143297191) (lf 1022424878693253158) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288473615) (lf 3178841) (lf 1153022670414479392) (lf 3288473615)) (node (lf 34637904994319) (lf 9298113870836938735660) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912724082885) (lf 1035944469373550670) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980484301) (lf 140752723771472) (lf 16980484301) (lf 16980484301))) (node (node (lf 5972893719) (lf 3441023) (lf 1153035864956862502) (lf 5972893719)) (node (lf 93091568025198314593337364) (lf 138550545711156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308436063486623812) (lf 1135024762163953750) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16443416757) (lf 1153030365653811212) (lf 16443416757) (lf 16443416757))) (node (node (lf 12819062927) (lf 14228168788) (lf 1153035866567475262) (lf 12819062927)) (node (lf 33539064422427) (lf 100063612010550) (lf 33539064422427) (lf 33539064422427)) (node (lf 977398781112287384) (lf 1022407285298987028) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 9445881521099197104318) (lf 8560009907512451268628) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1384581) (lf 3277113) (lf 8560145016600784257046) (lf 1384581)) (node (lf 15637881001) (lf 139646903238752) (lf 15637881001) (lf 15637881001)) (node (lf 98531217821732469624815622) (lf 138553095848026) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642313) (lf 140754334122032) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14027071633) (lf 3375461) (lf 1153035864554209312) (lf 14027071633)) (node (lf 8781505959783715651750) (lf 11677581358) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364644900102929465414) (lf 139646433230926) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040911023) (lf 5903597691702104670220) (lf 16040911023) (lf 16040911023))) (node (node (lf 1269787) (lf 11678048302) (lf 7674701315354766327856) (lf 1269787)) (node (lf 9002857884217955877012) (lf 9371900851529957670964) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106587207) (lf 139646433427552) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781943) (lf 82472901722126) (lf 16577781943) (lf 16577781943))) (node (node (lf 158336117121048) (lf 15436144742) (lf 1153049061109858372) (lf 158336117121048)) (node (lf 9224218816401005428890) (lf 138550948364346) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1126020317460381850) (lf 1022418280549646358) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3211529) (lf 7674638249566820237332) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597573) (lf 3293461) (lf 8191291198819703324692) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 1035940073407561804) (lf 127558247841886) (lf 88255274378863047984037892)) (node (lf 1135011022429913260) (lf 9372080998813587701818) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 53332690018337) (lf 1022413883174158368) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 13624254603) (lf 3211591) (lf 1153018271965249562) (lf 13624254603)) (node (lf 26941055131661) (lf 810742498980167724) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490512069) (lf 16912449656) (lf 13490512069) (lf 13490512069)) (node (lf 811051) (lf 12617277500) (lf 811051) (lf 811051))) (node (node (lf 46732801122323) (lf 3441009) (lf 7674701308757696561188) (lf 46732801122323)) (node (lf 97318323159184) (lf 1144009971320078382) (lf 97318323159184) (lf 97318323159184)) (node (lf 14027423944) (lf 1135023662652194900) (lf 14027423944) (lf 14027423944)) (node (lf 679987) (lf 8560009903114404757516) (lf 679987) (lf 679987))) (node (node (lf 10805797005) (lf 1135006071070359604) (lf 1153043562209460272) (lf 10805797005)) (node (lf 105015642841239) (lf 12214796342) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804250415255) (lf 1022420478901846028) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072701) (lf 7674674275065304383502) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1155205) (lf 3326241) (lf 7674566193072293806102) (lf 1155205)) (node (lf 100617059360931) (lf 9060614222) (lf 100617059360931) (lf 100617059360931)) (node (lf 1144019321196298414) (lf 819278) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 59930430971941) (lf 1022421580024102948) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 13758734477) (lf 3342673) (lf 6494001599448057430048) (lf 13758734477)) (node (lf 6936768500368374268044) (lf 138550008840236) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13758980291) (lf 112158239883340) (lf 13758980291) (lf 13758980291)) (node (lf 9224444023323630321834) (lf 1022435875957178438) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10256777027746147745798) (lf 3187075) (lf 8560118003799113007142) (lf 10256777027746147745798)) (node (lf 6863008549520194945170) (lf 102266661453876) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14295916691) (lf 9298140915524447191126) (lf 14295916691) (lf 14295916691)) (node (lf 8389599349) (lf 7674674273965792755724) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805797007) (lf 954865384510095418) (lf 1153043562746331192) (lf 10805797007)) (node (lf 94300641405253634983526424) (lf 8486457137089800208438) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 53332287332377) (lf 1022418280012775438) (lf 53332287332377) (lf 53332287332377)) (node (lf 14093884496544365527102) (lf 5903633724897170210836) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 335889) (lf 3178801) (lf 7674638250666331865110) (lf 335889)) (node (lf 3825606697) (lf 1035945570965700694) (lf 3825606697) (lf 3825606697)) (node (lf 117111747289283) (lf 14362083414) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870067985174806694) (lf 1022435873809694758) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5435957261) (lf 3391835) (lf 7305793446681575456800) (lf 5435957261)) (node (lf 91277957880799342247591950) (lf 9298140892434703007788) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 130305886822541) (lf 117654455763022) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 1022439175700070488) (lf 1957999) (lf 1957999))) (node (node (lf 3825475609) (lf 783720902088310828) (lf 1153049059096592422) (lf 3825475609)) (node (lf 103915996995749) (lf 8486421107193269551156) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311307530437) (lf 119854284406874) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147479) (lf 17181016076) (lf 8121147479) (lf 8121147479))) (node (node (lf 14966513807) (lf 14362001415) (lf 8560289153779092930622) (lf 14966513807)) (node (lf 94905178115550791936065562) (lf 1144014369366933558) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52232909905947) (lf 1022425976996937748) (lf 52232909905947) (lf 52232909905947)) (node (lf 17249059068) (lf 7674584206371291693076) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 1646737) (lf 3391803) (lf 8560181045397803286550) (lf 1646737)) (node (lf 3020251171) (lf 126452897726564) (lf 3020251171) (lf 3020251171)) (node (lf 963880284776317062) (lf 917600) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638249672) (lf 1022424879901212728) (lf 15638249672) (lf 15638249672))) (node (node (lf 1543675923) (lf 3506533) (lf 1153049058693939232) (lf 1543675923)) (node (lf 8781505959233624260750) (lf 11677728814) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712209) (lf 138546787418190) (lf 1712209) (lf 1712209)) (node (lf 62129722499121) (lf 6051198665889813790732) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1270064574753816586) (lf 981880385204600878) (lf 7674728336952530599984) (lf 1270064574753816586)) (node (lf 31339772796951) (lf 1135006070466150452) (lf 31339772796951) (lf 31339772796951)) (node (lf 52232775720983) (lf 138546787582052) (lf 52232775720983) (lf 52232775720983)) (node (lf 66528440164409) (lf 6493974567954688507918) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 1319065) (lf 1089656) (lf 1153035867104346182) (lf 1319065)) (node (lf 68723570860085) (lf 918836586081779770) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690034767) (lf 15234940950) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326217) (lf 1153018271562596372) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 90119) (lf 3293453) (lf 8560136008302017871892) (lf 90119)) (node (lf 12013838499) (lf 16912449543) (lf 8191327260602071187536) (lf 12013838499)) (node (lf 1423205656064065580) (lf 102262635085882) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 52232909938767) (lf 1022407285701640218) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1138699) (lf 3309885) (lf 1153035863883120662) (lf 1138699)) (node (lf 11745468587) (lf 138547391594608) (lf 11745468587) (lf 11745468587)) (node (lf 1646665) (lf 917604) (lf 1646665) (lf 1646665)) (node (lf 15638003880) (lf 1022435875017654328) (lf 15638003880) (lf 15638003880))) (node (node (lf 10134659219) (lf 3457383) (lf 8560081973902582349860) (lf 10134659219)) (node (lf 62125695672361) (lf 138550143057966) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843434569) (lf 139646433361998) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312605488242360368) (lf 1153002877862707212) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1532059) (lf 12080021509) (lf 1153030368069730352) (lf 1532059)) (node (lf 34638307581975) (lf 1144013269855240244) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151126) (lf 139646433427568) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13872496543863466033208) (lf 8560027918612425900046) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1204363) (lf 3277079) (lf 127553281785876) (lf 1204363)) (node (lf 6641602578041397330052) (lf 116557158711374) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 69823216672815) (lf 13690994764) (lf 69823216672815) (lf 69823216672815)) (node (lf 1585320401457250336) (lf 1022425977802244128) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 13624369291) (lf 3375437) (lf 114359544709146) (lf 13624369291)) (node (lf 90671650296583557193433100) (lf 7822257251347178405932) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14564270277) (lf 981896874993238092) (lf 14564270277) (lf 14564270277)) (node (lf 2056429) (lf 936853182742134846) (lf 2056429) (lf 2056429))) (node (node (lf 10182981059645083369476) (lf 3424627) (lf 8560226089090658467876) (lf 10182981059645083369476)) (node (lf 3959873587) (lf 9298122879135705120814) (lf 3959873587) (lf 3959873587)) (node (lf 114912656949392) (lf 1035944470044786772) (lf 114912656949392) (lf 114912656949392)) (node (lf 2007219) (lf 90169349013516) (lf 2007219) (lf 2007219))) (node (node (lf 10805747853) (lf 918834388467810358) (lf 8560145035292481929272) (lf 10805747853)) (node (lf 9076626847213796245654) (lf 918834387595395126) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8191327264458147414166) (lf 15234859020) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141304224719037) (lf 8560145012202737745934) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 122887) (lf 3162407) (lf 6493992586751244533782) (lf 122887)) (node (lf 8486322021408760414342) (lf 139647037456462) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14161584323) (lf 17046683726) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076771388835266596) (lf 972867686110003236) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 81605370723237347941498886) (lf 3490133) (lf 7674638256163890004000) (lf 81605370723237347941498886)) (node (lf 8707709976289488437388) (lf 94564711514156) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 981896882577490058) (lf 1035940071998275660) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7584194605) (lf 972891875365814352) (lf 7584194605) (lf 7584194605))) (node (node (lf 118209782145171) (lf 3441021) (lf 8191210143922015158310) (lf 118209782145171)) (node (lf 33538661834773) (lf 117659824472116) (lf 33538661834773) (lf 33538661834773)) (node (lf 14698569875) (lf 1135024762163822678) (lf 14698569875) (lf 14698569875)) (node (lf 8389566549) (lf 1153024868095590412) (lf 8389566549) (lf 8389566549))) (node (node (lf 14966595735) (lf 13690830855) (lf 122058407919676) (lf 14966595735)) (node (lf 101717040857240) (lf 963870383869182006) (lf 101717040857240) (lf 101717040857240)) (node (lf 103972048137830297584074776) (lf 15234875406) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 141304358887647) (lf 7674539170375017906196) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 79791760605869320014184452) (lf 3424565) (lf 7674674279463350894614) (lf 79791760605869320014184452)) (node (lf 12416524455) (lf 119855693693018) (lf 12416524455) (lf 12416524455)) (node (lf 954875284410613892) (lf 138552827412566) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129454243913) (lf 1022425978875985968) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10805715087) (lf 3162463) (lf 7969885240535582031904) (lf 10805715087)) (node (lf 105015240155279) (lf 6715425586424339398702) (lf 105015240155279) (lf 105015240155279)) (node (lf 1062962225558880396) (lf 1144031961552699470) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523735143) (lf 15235530846) (lf 8523735143) (lf 8523735143))) (node (node (lf 12416393367) (lf 1035922481221517356) (lf 8560118009296671146032) (lf 12416393367)) (node (lf 134702859493557) (lf 98962758025268) (lf 134702859493557) (lf 134702859493557)) (node (lf 1098997070630109380) (lf 1135026961187274842) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 7986798679) (lf 7674512145478718750734) (lf 7986798679) (lf 7986798679))) (node (node (lf 999903581619568790) (lf 1089632) (lf 114362363281476) (lf 999903581619568790)) (node (lf 103916399648923) (lf 117660227125306) (lf 103916399648923) (lf 103916399648923)) (node (lf 12765696389844702937114) (lf 1022439171136667668) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3195139) (lf 91269397528596) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 286731) (lf 3244303) (lf 8560172037099036901396) (lf 286731)) (node (lf 8338730055520019054755) (lf 17046683655) (lf 17181573200) (lf 8338730055520019054755)) (node (lf 12685107373) (lf 963872582892437562) (lf 12685107373) (lf 12685107373)) (node (lf 12913288357932668993614) (lf 1022425977399590938) (lf 12913288357932668993614) (lf 12913288357932668993614))) (node (node (lf 5033271307) (lf 3490115) (lf 17181098006) (lf 5033271307)) (node (lf 11745452195) (lf 139646433427463) (lf 11745452195) (lf 11745452195)) (node (lf 7047028807) (lf 15435956326) (lf 7047028807) (lf 7047028807)) (node (lf 893003) (lf 1044959920468590648) (lf 893003) (lf 893003))) (node (node (lf 10403111059) (lf 3391851) (lf 7969822192339821985828) (lf 10403111059)) (node (lf 97318524526761) (lf 918829987938271278) (lf 97318524526761) (lf 97318524526761)) (node (lf 62128917192781) (lf 963886875201421396) (lf 62128917192781) (lf 62128917192781)) (node (lf 958547) (lf 82472767504396) (lf 958547) (lf 958547))) (node (node (lf 12550627467) (lf 918833288956182580) (lf 1153035865627951152) (lf 12550627467)) (node (lf 93696104730988573316399126) (lf 116560447045686) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441748167) (lf 1022398488668962828) (lf 119311441748167) (lf 119311441748167)) (node (lf 1040507) (lf 8560036925811680657422) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1597587) (lf 3195163) (lf 6493947550754970746902) (lf 1597587)) (node (lf 810742502202318980) (lf 119855693643854) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12819325103) (lf 13691191372) (lf 12819325103) (lf 12819325103)) (node (lf 843875) (lf 1022439171941974048) (lf 843875) (lf 843875))) (node (node (lf 9887797105876965343236) (lf 3408207) (lf 17181130778) (lf 9887797105876965343236)) (node (lf 97318390292645) (lf 117659287601196) (lf 97318390292645) (lf 97318390292645)) (node (lf 15638143177) (lf 1144026463994495052) (lf 15638143177) (lf 15638143177)) (node (lf 1958091) (lf 140750239850558) (lf 1958091) (lf 1958091))) (node (node (lf 14295408787) (lf 3252619) (lf 1153049058962374692) (lf 14295408787)) (node (lf 12148170915) (lf 6863008549512073887796) (lf 12148170915) (lf 12148170915)) (node (lf 6107619411) (lf 1144030862041284692) (lf 6107619411) (lf 6107619411)) (node (lf 2056419) (lf 7674593209172499939340) (lf 2056419) (lf 2056419))) (node (node (lf 846764701211852940) (lf 100064484524086) (lf 114361557975096) (lf 846764701211852940)) (node (lf 31339772813353) (lf 100062269653046) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798001593970114710) (lf 1022398488803180558) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609606975676) (lf 114358739402766) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1171591) (lf 3309863) (lf 8560027923010472411158) (lf 1171591)) (node (lf 2751782949) (lf 116557158809684) (lf 2751782949) (lf 2751782949)) (node (lf 1613893) (lf 14227898452) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 140752723410980) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1187857) (lf 3424599) (lf 1153018272367902752) (lf 1187857)) (node (lf 26941189349391) (lf 7896161321232462676012) (lf 26941189349391) (lf 26941189349391)) (node (lf 100344827885064449117683724) (lf 9372081008709192351820) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8389501005) (lf 1022439175163199568) (lf 8389501005) (lf 8389501005))) (node (node (lf 1677910037) (lf 3359103) (lf 1153030367398641702) (lf 1677910037)) (node (lf 33538661720085) (lf 126455917625396) (lf 33538661720085) (lf 33538661720085)) (node (lf 48933972369429) (lf 117655798054998) (lf 48933972369429) (lf 48933972369429)) (node (lf 7852433461) (lf 7674728317161321299980) (lf 7852433461) (lf 7852433461))) (node (node (lf 10403111055) (lf 638983) (lf 1153030369009254462) (lf 10403111055)) (node (lf 1531963) (lf 9298140897932261146678) (lf 1531963) (lf 1531963)) (node (lf 119311374647496) (lf 1022399588717477908) (lf 119311374647496) (lf 119311374647496)) (node (lf 9445881521099734106334) (lf 6789122476433113088020) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1646727) (lf 3424567) (lf 7674692293861860409366) (lf 1646727)) (node (lf 15637749925) (lf 9060515936) (lf 15637749925) (lf 15637749925)) (node (lf 56630687948871) (lf 126458467762266) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454227497) (lf 1022435874480783408) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11879456909) (lf 3440993) (lf 114359947362336) (lf 11879456909)) (node (lf 105015105904783) (lf 100067235512366) (lf 105015105904783) (lf 105015105904783)) (node (lf 61029271347279) (lf 126450683084878) (lf 61029271347279) (lf 61029271347279)) (node (lf 8523735087) (lf 2097403) (lf 8523735087) (lf 8523735087))) (node (node (lf 12416458905) (lf 819750798618968110) (lf 8191201142220318539824) (lf 12416458905)) (node (lf 9002857885867424759972) (lf 1144013269854961716) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098995421161226388) (lf 8053981280) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17114783959) (lf 6493929531958414721038) (lf 17114783959) (lf 17114783959))) (node (node (lf 1318945) (lf 1106020) (lf 8560262135479863541828) (lf 1318945)) (node (lf 9224227824150620029098) (lf 126456320278586) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1126021967331868874) (lf 1022405086409916438) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3514795) (lf 6936768486617095995412) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3195157) (lf 1153030366190682132) (lf 1138821)) (node (lf 55528894308389) (lf 981896878013235276) (lf 127557845188696) (lf 55528894308389)) (node (lf 139100905971885) (lf 102262098362426) (lf 139100905971885) (lf 139100905971885)) (node (lf 17114587351) (lf 1044959918455324698) (lf 17114587351) (lf 17114587351))) (node (node (lf 9597722763) (lf 3293509) (lf 1153011674895384602) (lf 9597722763)) (node (lf 12550758539) (lf 98967589650476) (lf 12550758539) (lf 12550758539)) (node (lf 5973352521) (lf 983152) (lf 5973352521) (lf 5973352521)) (node (lf 909387) (lf 1022425979681292348) (lf 909387) (lf 909387))) (node (node (lf 14161240211) (lf 3285391) (lf 7969840206738331500580) (lf 14161240211)) (node (lf 797232803100295312) (lf 1035923578652573742) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 101553310987325458780586000) (lf 981901273442500692) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974899) (lf 6493974566855176880140) (lf 974899) (lf 974899))) (node (node (lf 14698111115) (lf 1035926879268028468) (lf 122057602613296) (lf 14698111115)) (node (lf 135802505339063) (lf 12214632502) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610110881943) (lf 1022407284762116108) (lf 122610110881943) (lf 122610110881943)) (node (lf 2089211) (lf 96766553096206) (lf 2089211) (lf 2089211)))) (node (node (node (lf 172037) (lf 3211553) (lf 6493974572352735019030) (lf 172037)) (node (lf 88858040197222780681601030) (lf 126452763508814) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 140200551833775) (lf 14362001486) (lf 140200551833775) (lf 140200551833775)) (node (lf 1859779) (lf 1022408385884373028) (lf 1859779) (lf 1859779))) (node (node (lf 13758472331) (lf 3178833) (lf 90170691190816) (lf 13758472331)) (node (lf 103915728511117) (lf 126455380754476) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107553867) (lf 954875279242330188) (lf 6107553867) (lf 6107553867)) (node (lf 2056395) (lf 1044959921273897028) (lf 2056395) (lf 2056395))) (node (node (lf 7822230218758660702340) (lf 3449251) (lf 8560081975002093977638) (lf 7822230218758660702340)) (node (lf 12282388627) (lf 7822239241346715402292) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 8486484176279750525014) (lf 14430150867) (lf 14430150867)) (node (lf 1728691) (lf 8560081960708442816524) (lf 1728691) (lf 1728691))) (node (node (lf 103364428988556) (lf 12482723847) (lf 1153040264211398712) (lf 103364428988556)) (node (lf 66524279119913) (lf 1144014369366589494) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526963769431) (lf 1022407284896333838) (lf 66526963769431) (lf 66526963769431)) (node (lf 14093884496544902529118) (lf 17181032462) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 139271) (lf 3522861) (lf 1153012774138593302) (lf 139271)) (node (lf 3288670245) (lf 981902375437156438) (lf 3288670245) (lf 3288670245)) (node (lf 97926090784102505085681668) (lf 138552693194836) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870068535266394310) (lf 1022425978204897318) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5435957263) (lf 3211609) (lf 103364830920736) (lf 5435957263)) (node (lf 34637770743823) (lf 963864886311043116) (lf 34637770743823) (lf 34637770743823)) (node (lf 112713566560397) (lf 116556286296142) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484269) (lf 14496325720) (lf 16980484269) (lf 16980484269))) (node (node (lf 2214797333) (lf 3473791) (lf 17181229094) (lf 2214797333)) (node (lf 93091568007182266614972436) (lf 139650057355316) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12544308436063486623764) (lf 1144031961552912470) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023543) (lf 1153035863212032012) (lf 2023543) (lf 2023543))) (node (node (lf 14966546575) (lf 14227767303) (lf 8191327250706466537534) (lf 14966546575)) (node (lf 94905178124558541550665770) (lf 1035927977907241014) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 119311374549144) (lf 1022408384810631188) (lf 119311374549144) (lf 119311374549144)) (node (lf 9408965512754617893054) (lf 1153009475469443092) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1646725) (lf 3309881) (lf 1153025968278323222) (lf 1646725)) (node (lf 8560118009301034123428) (lf 139646433230855) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 98531217821735768226848774) (lf 139652607492186) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66528037642281) (lf 1022420481854636088) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14027202705) (lf 3391845) (lf 8560262115688654241824) (lf 14027202705)) (node (lf 8781442908838841073806) (lf 116559910174766) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364581849158054887438) (lf 126450683117646) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 17114718383) (lf 6493893502061884063756) (lf 17114718383) (lf 17114718383))) (node (node (lf 50031738707987) (lf 95666571952174) (lf 104465416306736) (lf 50031738707987)) (node (lf 9002857885867424645268) (lf 963869282746941492) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106587159) (lf 126451891093604) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577650871) (lf 8559964868217642598414) (lf 16577650871) (lf 16577650871))) (node (node (lf 158336117121040) (lf 1089648) (lf 7969930297422576746566) (lf 158336117121040)) (node (lf 9224227823600260169882) (lf 139650460008506) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956382669815962) (lf 1022425977131155478) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227913) (lf 96766955749396) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1138823) (lf 3326229) (lf 8560226080294565445652) (lf 1138823)) (node (lf 88255274414891845003001860) (lf 112159112429644) (lf 17181687902) (lf 88255274414891845003001860)) (node (lf 1564735) (lf 13690847308) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 1022418281220735008) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 10403045515) (lf 3227975) (lf 8560117997202043240474) (lf 10403045515)) (node (lf 33538393350181) (lf 6863008545114027376684) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027399367) (lf 17046683768) (lf 14027399367) (lf 14027399367)) (node (lf 614443) (lf 15235252284) (lf 614443) (lf 614443))) (node (node (lf 46732801155093) (lf 3457393) (lf 104464611000356) (lf 46732801155093)) (node (lf 1466419) (lf 7896161322331974303790) (lf 1466419) (lf 1466419)) (node (lf 114912656949392) (lf 1144030862041153620) (lf 114912656949392) (lf 114912656949392)) (node (lf 111830139851395718072385586) (lf 1153009474932572172) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12684894363) (lf 837769595174993974) (lf 1153049059767681072) (lf 12684894363)) (node (lf 100617327796375) (lf 138550679928886) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976631495) (lf 1022421578413490188) (lf 122609976631495) (lf 122609976631495)) (node (lf 1711436586065756268) (lf 8560117990604973473806) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1220741) (lf 3178789) (lf 7969714098252183502870) (lf 1220741)) (node (lf 127005338427555) (lf 8926462030) (lf 127005338427555) (lf 127005338427555)) (node (lf 4765294659) (lf 15435874382) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 1022424878559035428) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7527046280383705464964) (lf 3375445) (lf 7674593220167616217120) (lf 7527046280383705464964)) (node (lf 8707709976289488486564) (lf 139649520484396) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698520779) (lf 1144026463994642508) (lf 14698520779) (lf 14698520779)) (node (lf 1941613) (lf 15235334214) (lf 1941613) (lf 1941613))) (node (node (lf 84023517546404981246148614) (lf 3219847) (lf 1153022670817132582) (lf 84023517546404981246148614)) (node (lf 1482805) (lf 837768491972378676) (lf 1482805) (lf 1482805)) (node (lf 14698602707) (lf 9371927891819419615318) (lf 14698602707) (lf 14698602707)) (node (lf 8121131109) (lf 101164465455116) (lf 8121131109) (lf 8121131109))) (node (node (lf 12819112091) (lf 102263507681338) (lf 1153049060304551992) (lf 12819112091)) (node (lf 11511308765289750265880) (lf 9298113876334496874550) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 66526426865689) (lf 1022425976594284558) (lf 66526426865689) (lf 66526426865689)) (node (lf 115457101795695841518534718) (lf 6789077440436839301140) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 598033) (lf 3211569) (lf 7969786155846221561878) (lf 598033)) (node (lf 7046832169) (lf 117656670568534) (lf 7046832169) (lf 7046832169)) (node (lf 117111747322053) (lf 14362116182) (lf 117111747322053) (lf 117111747322053)) (node (lf 1908841) (lf 15235072038) (lf 1908841) (lf 1908841))) (node (node (lf 3288604689) (lf 3440987) (lf 7674728328156437577760) (lf 3288604689)) (node (lf 105015240155307) (lf 1135001672419639340) (lf 105015240155307) (lf 105015240155307)) (node (lf 1062963875027697860) (lf 1035945568885194830) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7584211047) (lf 1044959922616074328) (lf 7584211047) (lf 7584211047))) (node (node (lf 5972959257) (lf 11543085061) (lf 6936804530807277813808) (lf 5972959257)) (node (lf 103915996995733) (lf 918833288083767348) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311307530389) (lf 1144034160576036954) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121147447) (lf 1153043559793541132) (lf 8121147447) (lf 8121147447))) (node (node (lf 14966841495) (lf 14630469637) (lf 1153043563148984382) (lf 14966841495)) (node (lf 94905178124557991190806554) (lf 9372080996614564446262) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52232909840411) (lf 936830092997951508) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249059068) (lf 7969732111551181389844) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 1384601) (lf 3440955) (lf 1153030366324899862) (lf 1384601)) (node (lf 3959791659) (lf 7517011973) (lf 3959791659) (lf 3959791659)) (node (lf 1035937878814244998) (lf 983136) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638249640) (lf 1022425979412856888) (lf 15638249640) (lf 15638249640))) (node (node (lf 1812111379) (lf 3539301) (lf 6789194542823244169252) (lf 1812111379)) (node (lf 1450033) (lf 11677761582) (lf 1450033) (lf 1450033)) (node (lf 53331750412365) (lf 139646433263694) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129454063665) (lf 6493920523659648335884) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1270064576834265106) (lf 1035923580867362862) (lf 107763951239216) (lf 1270064576834265106)) (node (lf 34638441930791) (lf 1144013269855109172) (lf 34638441930791) (lf 34638441930791)) (node (lf 48934106488855) (lf 1135033558256975974) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528306077753) (lf 7674566188674247294990) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1319057) (lf 983047) (lf 122059079008326) (lf 1319057)) (node (lf 68723570860077) (lf 954865381221711930) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825498701915) (lf 1022439171270885398) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178765) (lf 7674674278363839266836) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 155655) (lf 3326221) (lf 8560145015501272629268) (lf 155655)) (node (lf 11476983971) (lf 16912539772) (lf 1153040265822011472) (lf 11476983971)) (node (lf 103916399665325) (lf 7896161328929044070458) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825364451415) (lf 1022408385213284378) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 1006739467) (lf 3350935) (lf 1153040261929697302) (lf 1006739467)) (node (lf 11611234467) (lf 139646903238768) (lf 11611234467) (lf 11611234467)) (node (lf 4899528773) (lf 983140) (lf 4899528773) (lf 4899528773)) (node (lf 909421) (lf 12348842040) (lf 909421) (lf 909421))) (node (node (lf 10403094675) (lf 3309929) (lf 1153018272636338212) (lf 10403094675)) (node (lf 62125695672337) (lf 139649654702126) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192783) (lf 138546787582030) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312604388730732592) (lf 6493929530858903093260) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1794203) (lf 12080685108) (lf 114361021104176) (lf 1794203)) (node (lf 93696104730989123407855654) (lf 102266795671606) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511405016791359471638) (lf 1144052852273938544) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 13872496543862660726840) (lf 7305658328797149446158) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1335435) (lf 3293463) (lf 17181081620) (lf 1335435)) (node (lf 774711505958748292) (lf 117656670355534) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 105015911309487) (lf 13691027532) (lf 105015911309487) (lf 105015911309487)) (node (lf 12986944728738332016672) (lf 1022431475360464928) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 7453250302387237781643) (lf 3457357) (lf 8191291202118238208026) (lf 7453250302387237781643)) (node (lf 90673421238059478307651620) (lf 112161729380396) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638012101) (lf 112156629123148) (lf 15638012101) (lf 15638012101)) (node (lf 1941707) (lf 1022431477373730878) (lf 1941707) (lf 1941707))) (node (node (lf 10182981059645284720644) (lf 3473779) (lf 1153035864822644772) (lf 10182981059645284720644)) (node (lf 3959840787) (lf 95665028595758) (lf 3959840787) (lf 3959840787)) (node (lf 1728595) (lf 1035944470581657684) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 8560027917512914272268) (lf 2023651) (lf 2023651))) (node (node (lf 12684894357) (lf 100064484245558) (lf 1153025970560024632) (lf 12684894357)) (node (lf 9076653869361651826838) (lf 954863182198456374) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571222) (lf 1022439170599796748) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304224653501) (lf 107761669537806) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 188423) (lf 3211559) (lf 6789140491931134230550) (lf 188423)) (node (lf 8486322024707362447494) (lf 963886874261880837) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 13624729795) (lf 117661971955796) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 1022435873675477028) (lf 1892455) (lf 1892455))) (node (node (lf 9961593105863934074886) (lf 3539285) (lf 96767761055776) (lf 9961593105863934074886)) (node (lf 1433647) (lf 94566053691436) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 1035940072535146572) (lf 1679437) (lf 1679437)) (node (lf 8389501029) (lf 1022435876628267088) (lf 8389501029) (lf 8389501029))) (node (node (lf 14429905047) (lf 3473789) (lf 8560145025396877279270) (lf 14429905047)) (node (lf 33538930286629) (lf 119858847760436) (lf 33538930286629) (lf 33538930286629)) (node (lf 8043744303020015894674) (lf 1144031961552781398) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389566517) (lf 7674701295563557027852) (lf 8389566517) (lf 8389566517))) (node (node (lf 12819112079) (lf 13691314252) (lf 127555966140476) (lf 12819112079)) (node (lf 833265998702641304) (lf 9298122883533751631926) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 103972048137830297449857048) (lf 1044959917650018318) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 141304358887615) (lf 8559982885914686996500) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1187975) (lf 3473717) (lf 101165136543766) (lf 1187975)) (node (lf 15637749927) (lf 119854821228551) (lf 15637749927) (lf 15637749927)) (node (lf 954875284611965060) (lf 139652339056726) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 62129454243881) (lf 936845486160740400) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11879456911) (lf 3318163) (lf 108862389141536) (lf 11879456911)) (node (lf 131403519221903) (lf 98967723868206) (lf 131403519221903) (lf 131403519221903)) (node (lf 1062963875027648652) (lf 119854284357710) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7449927759) (lf 15571116136) (lf 7449927759) (lf 7449927759))) (node (node (lf 14563877015) (lf 94566926385196) (lf 1153022671488221232) (lf 14563877015)) (node (lf 101716973625493) (lf 1035926877187457076) (lf 101716973625493) (lf 101716973625493)) (node (lf 972894631594852500) (lf 126450683117664) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 7986798647) (lf 8559955861018387841038) (lf 7986798647) (lf 7986798647))) (node (node (lf 999903581619568782) (lf 1106016) (lf 8560226106682844512324) (lf 999903581619568782)) (node (lf 105015911276715) (lf 119859250413626) (lf 105015911276715) (lf 105015911276715)) (node (lf 12765696388194831515674) (lf 1044959918052671508) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3227907) (lf 8560036929110215540756) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 548875) (lf 3260687) (lf 7674737328758622568468) (lf 548875)) (node (lf 1351717) (lf 17046757502) (lf 1153043564356943952) (lf 1351717)) (node (lf 139100906021037) (lf 9298122885732774887482) (lf 139100906021037) (lf 139100906021037)) (node (lf 140202699612375) (lf 1022431474957811738) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1812062219) (lf 3195205) (lf 1153043560464629782) (lf 1812062219)) (node (lf 12550791339) (lf 1144052852273938439) (lf 12550791339) (lf 12550791339)) (node (lf 5436416069) (lf 15436021862) (lf 5436416069) (lf 5436416069)) (node (lf 892971) (lf 140749837197368) (lf 892971) (lf 892971))) (node (node (lf 12013723795) (lf 3441003) (lf 101166076067876) (lf 12013723795)) (node (lf 97318524526737) (lf 954858784151945262) (lf 97318524526737) (lf 97318524526737)) (node (lf 62127843418129) (lf 8486466160781729382484) (lf 62127843418129) (lf 62127843418129)) (node (lf 958515) (lf 8191029985643268849676) (lf 958515) (lf 958515))) (node (node (lf 14698373275) (lf 98964972617780) (lf 118759067680816) (lf 14698373275)) (node (lf 105015777091763) (lf 117659958689846) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311441748119) (lf 1022399588180606988) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007707) (lf 6789194530728616263694) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1597603) (lf 3244315) (lf 7674539171474529533974) (lf 1597603)) (node (lf 1368103) (lf 119855827861582) (lf 1368103) (lf 1368103)) (node (lf 140200551866543) (lf 138552156323916) (lf 140200551866543) (lf 140200551866543)) (node (lf 811075) (lf 1044959918857977888) (lf 811075) (lf 811075))) (node (node (lf 9887797121270128132100) (lf 3440975) (lf 1153049058291286042) (lf 9887797121270128132100)) (node (lf 103915728511147) (lf 119858310889516) (lf 103915728511147) (lf 103915728511147)) (node (lf 1663051) (lf 7896161338824648720460) (lf 1663051) (lf 1663051)) (node (lf 1958059) (lf 1022425980218163268) (lf 1958059) (lf 1958059))) (node (node (lf 117110136283283) (lf 3375481) (lf 6789194543922755797030) (lf 117110136283283)) (node (lf 12148170899) (lf 100067638165556) (lf 12148170899) (lf 12148170899)) (node (lf 5839151123) (lf 1135023662652391508) (lf 5839151123) (lf 5839151123)) (node (lf 2056371) (lf 7231916387398939181068) (lf 2056371) (lf 2056371))) (node (node (lf 87971266199692) (lf 1135007170581987382) (lf 8560226100085774745656) (lf 87971266199692)) (node (lf 66524279136309) (lf 1035927976699084854) (lf 66524279136309) (lf 66524279136309)) (node (lf 1777753) (lf 1022399588314824718) (lf 1777753) (lf 1777753)) (node (lf 1153060609606910140) (lf 1153035863346249742) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 1237127) (lf 3375405) (lf 7305658333195195957270) (lf 1237127)) (node (lf 3288670247) (lf 116557158842452) (lf 3288670247) (lf 3288670247)) (node (lf 55530505183301) (lf 126458065109076) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563847118798886) (lf 1022418281623388198) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1140973581) (lf 3473751) (lf 7674674284960909033504) (lf 1140973581)) (node (lf 34637904994343) (lf 954857685445673004) (lf 34637904994343) (lf 34637904994343)) (node (lf 12249124497688531386380) (lf 963886874261880910) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8389500973) (lf 1044959922079203408) (lf 8389500973) (lf 8389500973))) (node (node (lf 2214797335) (lf 3383707) (lf 114360350015526) (lf 2214797335)) (node (lf 64324987297813) (lf 12080513076) (lf 64324987297813) (lf 64324987297813)) (node (lf 46734814781461) (lf 1035945569556414550) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549845) (lf 107761535320076) (lf 16980549845) (lf 16980549845))) (node (node (lf 12819062935) (lf 1105998) (lf 114361960628286) (lf 12819062935)) (node (lf 34638710399027) (lf 100063075106870) (lf 34638710399027) (lf 34638710399027)) (node (lf 977398781112287384) (lf 1022401787740766228) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 9445881521099734106302) (lf 7674566191972782178324) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1187973) (lf 3178809) (lf 8560136009401529499670) (lf 1187973)) (node (lf 12416589993) (lf 8926396512) (lf 12416589993) (lf 12416589993)) (node (lf 98530627489893313900199942) (lf 14630649946) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738633) (lf 15235153968) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14026940557) (lf 3490145) (lf 8191291205416773091360) (lf 14026940557)) (node (lf 105015105872015) (lf 102266258800686) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232238784527) (lf 7516979278) (lf 52232238784527) (lf 52232238784527)) (node (lf 7449731119) (lf 140752723886174) (lf 7449731119) (lf 7449731119))) (node (node (lf 14563942553) (lf 837765197128482862) (lf 8560136023695180660784) (lf 14563942553)) (node (lf 9002857885867424759956) (lf 954862083760619572) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098997070629994644) (lf 139646433362016) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 17114783927) (lf 7305586271203111387150) (lf 17114783927) (lf 17114783927))) (node (node (lf 158331889188880) (lf 15435874309) (lf 17181474884) (lf 158331889188880)) (node (lf 9224227824150620029082) (lf 12483166266) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1126021967331868826) (lf 1022407285433204758) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3383707) (lf 7231916391796985692180) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 3227925) (lf 7969930269934786052116) (lf 1204357)) (node (lf 55528894341157) (lf 112159112298572) (lf 17181638744) (lf 55528894341157)) (node (lf 16980091061) (lf 1135009369001066554) (lf 16980091061) (lf 16980091061)) (node (lf 139652943790294) (lf 1022407286104293408) (lf 139652943790294) (lf 139652943790294))) (node (node (lf 10403029131) (lf 3342661) (lf 8560036932408750424090) (lf 10403029131)) (node (lf 6862972516324592599178) (lf 810742496161595436) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7047094345) (lf 16912449648) (lf 7047094345) (lf 7047094345)) (node (lf 909355) (lf 1022431477239513148) (lf 909355) (lf 909355))) (node (node (lf 7748434236364146507923) (lf 3375473) (lf 103365099356196) (lf 7748434236364146507923)) (node (lf 97318457409680) (lf 95665028448302) (lf 97318457409680) (lf 97318457409680)) (node (lf 101553901283135817486237712) (lf 116554944217172) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 811091) (lf 7674566187574735667212) (lf 811091) (lf 811091))) (node (node (lf 14698373275) (lf 1035926879402246196) (lf 127555160834096) (lf 14698373275)) (node (lf 101717107859607) (lf 126456051843126) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415303) (lf 1022408384273760268) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056411) (lf 8560081961807954444302) (lf 2056411) (lf 2056411)))) (node (node (node (lf 303109) (lf 3244321) (lf 6789122477532624715798) (lf 303109)) (node (lf 88859811084653856798556166) (lf 126452897726542) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 17114325175) (lf 14630469710) (lf 17114325175) (lf 17114325175)) (node (lf 1859747) (lf 1022418281489170468) (lf 1859747) (lf 1859747))) (node (node (lf 11611021453) (lf 3244369) (lf 8560027928508030550048) (lf 11611021453)) (node (lf 130304812916909) (lf 11543642156) (lf 130304812916909) (lf 130304812916909)) (node (lf 6107521091) (lf 981896875395989580) (lf 6107521091) (lf 6107521091)) (node (lf 2056363) (lf 140752723673156) (lf 2056363) (lf 2056363))) (node (node (lf 1237015) (lf 3473785) (lf 1153018272770555942) (lf 1237015)) (node (lf 12550824099) (lf 819754094939258932) (lf 12550824099) (lf 12550824099)) (node (lf 14698586323) (lf 981902374027870294) (lf 14698586323) (lf 14698586323)) (node (lf 9224480056518695862450) (lf 1153018271025725452) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 103364831641740) (lf 918836587491065914) (lf 127555697705016) (lf 103364831641740)) (node (lf 66524279119897) (lf 954863183003811894) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332287348761) (lf 1022408384407977998) (lf 53332287348761) (lf 53332287348761)) (node (lf 14093884496544902529086) (lf 1153043559927758862) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 335879) (lf 3359023) (lf 6789194535126662774806) (lf 335879)) (node (lf 3825541157) (lf 117656804655190) (lf 3825541157) (lf 3825541157)) (node (lf 97926681079912863791333380) (lf 139652204838996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394278) (lf 936839988602601510) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 2214731789) (lf 3277145) (lf 8560145022098342395936) (lf 2214731789)) (node (lf 34637770711055) (lf 9298122878036193493036) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306155323589) (lf 1135023662652096590) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906480301) (lf 15235481688) (lf 15906480301) (lf 15906480301))) (node (node (lf 3825410069) (lf 3506559) (lf 8560289140584953397286) (lf 3825410069)) (node (lf 93091568025196665124454420) (lf 918833285265195060) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12544308434414017740820) (lf 1135024762164019286) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8523817079) (lf 1153040261258608652) (lf 8523817079) (lf 8523817079))) (node (node (lf 14966841499) (lf 14228185172) (lf 1153040264614051902) (lf 14966841499)) (node (lf 94905178124558541550665754) (lf 1144014369366868022) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311240331416) (lf 1022418280415428628) (lf 119311240331416) (lf 119311240331416)) (node (lf 17249059068) (lf 6493992585651732906004) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 1253521) (lf 3326265) (lf 107762206408726) (lf 1253521)) (node (lf 1400875) (lf 139647037456480) (lf 1400875) (lf 1400875)) (node (lf 127008023060679) (lf 819296) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807456308923179341512744) (lf 1022421581366280248) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7674638256168252850316) (lf 3424613) (lf 127554087092256) (lf 7674638256168252850316)) (node (lf 8781505959783715651726) (lf 117659421818926) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364644900102929465358) (lf 7517012046) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856913489) (lf 7674485122781442850828) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 50031738707979) (lf 954858787440328750) (lf 8560145030894435418160) (lf 50031738707979)) (node (lf 1499191) (lf 981883681256456244) (lf 1499191) (lf 1499191)) (node (lf 52232775721031) (lf 1135033558256894052) (lf 52232775721031) (lf 52232775721031)) (node (lf 66528440295513) (lf 7674539167076483022862) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1297089471455625232) (lf 1106032) (lf 114362497499206) (lf 1297089471455625232)) (node (lf 1548349) (lf 918836583800078394) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 1022431474689376278) (lf 1826911) (lf 1826911)) (node (lf 3260681) (lf 8191147083631627206676) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1204359) (lf 3162391) (lf 1153035863748902932) (lf 1204359)) (node (lf 95119098552483) (lf 112159112495180) (lf 17181769832) (lf 95119098552483)) (node (lf 34638576148527) (lf 116561923440716) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332287299617) (lf 1022420480244023328) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 11476787339) (lf 3260743) (lf 1153022670011826202) (lf 11476787339)) (node (lf 26941055082509) (lf 100067101294636) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564270279) (lf 139654889193596) (lf 14564270279) (lf 14564270279)) (node (lf 109412288176133264657432618) (lf 1022439173821022268) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10182836929063844724740) (lf 3482023) (lf 8560145024297365651492) (lf 10182836929063844724740)) (node (lf 3691421747) (lf 954858784957300782) (lf 3691421747) (lf 3691421747)) (node (lf 114912656949392) (lf 1035944469373681748) (lf 114912656949392) (lf 114912656949392)) (node (lf 2023669) (lf 6493992581253686394892) (lf 2023669) (lf 2023669))) (node (node (lf 10403094669) (lf 12214255621) (lf 103366441533496) (lf 10403094669)) (node (lf 7010591510958326464662) (lf 139650191573046) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068487) (lf 1022425976460066828) (lf 135804653068487) (lf 135804653068487)) (node (lf 14020088513050675347516) (lf 1153022669206519822) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1351813) (lf 3227941) (lf 87970996813846) (lf 1351813)) (node (lf 127005875364007) (lf 138547391594574) (lf 127005875364007) (lf 127005875364007)) (node (lf 97322144410151951708749891) (lf 917582) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 107598678076773038304280644) (lf 1022425978070679588) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1171471) (lf 3391829) (lf 8560036935707285307424) (lf 1171471)) (node (lf 8707655931444491223180) (lf 8043699245025388494892) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980235) (lf 1035940071327170636) (lf 13758980235) (lf 13758980235)) (node (lf 7584194661) (lf 1022439174492110918) (lf 7584194661) (lf 7584194661))) (node (node (lf 14429659287) (lf 3375485) (lf 8560136018197622521894) (lf 14429659287)) (node (lf 33538930286643) (lf 112162266251316) (lf 33538930286643) (lf 33538930286643)) (node (lf 14430134467) (lf 117654455844950) (lf 14430134467) (lf 14430134467)) (node (lf 8121131093) (lf 8560117989505461846028) (lf 8121131093) (lf 8121131093))) (node (node (lf 14966595739) (lf 102263507779642) (lf 114361826410556) (lf 14966595739)) (node (lf 11511308765289616048152) (lf 8043744286519220420662) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526963769369) (lf 936826794463068174) (lf 66526963769369) (lf 66526963769369)) (node (lf 141304358953199) (lf 7674521155976508391444) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 335897) (lf 3244337) (lf 96767089967126) (lf 335897)) (node (lf 7046897705) (lf 117656670634070) (lf 7046897705) (lf 7046897705)) (node (lf 7822338331541218279556) (lf 126458199326806) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129454243941) (lf 1022439172344627238) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5436088337) (lf 3473755) (lf 107762877497376) (lf 5436088337)) (node (lf 97318524510351) (lf 1035922479141126188) (lf 97318524510351) (lf 97318524510351)) (node (lf 936861435992506508) (lf 117655261069390) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523751535) (lf 140751984681048) (lf 8523751535) (lf 8523751535))) (node (node (lf 5973155865) (lf 11543814188) (lf 7231952435987167510576) (lf 5973155865)) (node (lf 99517816152213) (lf 9298077846437966217268) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704738771141) (lf 1035947767908565082) (lf 134704738771141) (lf 134704738771141)) (node (lf 8523800679) (lf 1153049057351761932) (lf 8523800679) (lf 8523800679))) (node (node (lf 14966841487) (lf 14630821978) (lf 1153049060707205182) (lf 14966841487)) (node (lf 105016045559987) (lf 112162668904506) (lf 105016045559987) (lf 105016045559987)) (node (lf 50033349713947) (lf 1022431474555158548) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105598) (lf 90169885884436) (lf 2105598) (lf 2105598)))) (node (node (node (lf 1646745) (lf 3473723) (lf 114359276273686) (lf 1646745)) (node (lf 3020251147) (lf 8926462052) (lf 3020251147) (lf 3020251147)) (node (lf 8486466154191170060422) (lf 16912449632) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108541313192) (lf 936849884207251512) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 3422724115) (lf 3359079) (lf 6936768495413189017636) (lf 3422724115)) (node (lf 62125695688749) (lf 126455514972206) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843434573) (lf 1135033558256894030) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510992464) (lf 7674512144379207122956) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1270064576834265098) (lf 95666572230702) (lf 8560172052492199690288) (lf 1270064576834265098)) (node (lf 34638441930775) (lf 98963563511860) (lf 34638441930775) (lf 34638441930775)) (node (lf 65427317907527) (lf 1135033558257041510) (lf 65427317907527) (lf 65427317907527)) (node (lf 66527500640313) (lf 1153009475066789902) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2617548835) (lf 1106040) (lf 17181491270) (lf 2617548835)) (node (lf 68723570810925) (lf 102261024473146) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690001999) (lf 1044959918186889238) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195149) (lf 101165002326036) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 548871) (lf 3162383) (lf 1153025968144105492) (lf 548871)) (node (lf 12013854883) (lf 17046683653) (lf 122059750096976) (lf 12013854883)) (node (lf 12685107381) (lf 954865382027067450) (lf 12685107381) (lf 12685107381)) (node (lf 69825364451407) (lf 1022418280818081818) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 1812045835) (lf 3547567) (lf 122055857782806) (lf 1812045835)) (node (lf 12550774955) (lf 139647037456496) (lf 12550774955) (lf 12550774955)) (node (lf 5436416071) (lf 16912449636) (lf 5436416071) (lf 5436416071)) (node (lf 893027) (lf 15235219512) (lf 893027) (lf 893027))) (node (node (lf 12013707411) (lf 3342697) (lf 7231952429390097743908) (lf 12013707411)) (node (lf 11215841098488869093392) (lf 918829986730311726) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 62127843434513) (lf 1144052852273938510) (lf 62127843434513) (lf 62127843434513)) (node (lf 974965) (lf 7674521151578461880332) (lf 974965) (lf 974965))) (node (node (lf 12550627475) (lf 12080021511) (lf 8191291214212866113584) (lf 12550627475)) (node (lf 93696104730989123407855638) (lf 112162400469046) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038389123694614) (lf 1144052852273938552) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13872496542763149099064) (lf 7674593210272011567118) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1597579) (lf 3326231) (lf 1153043560330412052) (lf 1597579)) (node (lf 810740302977712260) (lf 117653516173319) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12819325111) (lf 126457528238156) (lf 12819325111) (lf 12819325111)) (node (lf 1585320401054597152) (lf 1022435873407041568) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1155085) (lf 3490125) (lf 8560226083593100328986) (lf 1155085)) (node (lf 90673421238057828838834188) (lf 11543363628) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564335817) (lf 112156897558604) (lf 14564335817) (lf 14564335817)) (node (lf 1941675) (lf 15235268670) (lf 1941675) (lf 1941675))) (node (node (lf 10268876947) (lf 3506547) (lf 127554355527716) (lf 10268876947)) (node (lf 12282405043) (lf 95665028628526) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 9298194957620464107604) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 1153011673955860492) (lf 2023635) (lf 2023635))) (node (node (lf 12684894349) (lf 954863182198259717) (lf 107764488110136) (lf 12684894349)) (node (lf 9076653868811560468630) (lf 963870381587415094) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076770979996205891734) (lf 1044959917515800588) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153060609606975724) (lf 108861181181966) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 319495) (lf 3227943) (lf 7674584207470803320854) (lf 319495)) (node (lf 8486322024707295297670) (lf 963886877416013908) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14161600707) (lf 119860995244116) (lf 14161600707) (lf 14161600707)) (node (lf 65427989127239) (lf 15235055652) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 11745222795) (lf 3359063) (lf 8191147090228696973344) (lf 11745222795)) (node (lf 26941189349415) (lf 1135001672419491884) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535388872717) (lf 112158240014412) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693645) (lf 15235416144) (lf 7315693645) (lf 7315693645))) (node (node (lf 7896026202252887867526) (lf 3506557) (lf 1153025969352065062) (lf 7896026202252887867526)) (node (lf 33538930286613) (lf 12080382004) (lf 33538930286613) (lf 33538930286613)) (node (lf 1744981) (lf 1035945568885309526) (lf 1744981) (lf 1744981)) (node (lf 7852564565) (lf 8560145011103226118156) (lf 7852564565) (lf 7852564565))) (node (node (lf 14966595727) (lf 638981) (lf 17181409340) (lf 14966595727)) (node (lf 101717040758936) (lf 8486484158687564480566) (lf 101717040758936) (lf 101717040758936)) (node (lf 119311441764553) (lf 140752723230734) (lf 119311441764553) (lf 119311441764553)) (node (lf 141304358756543) (lf 1153006176934510612) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1253511) (lf 3506485) (lf 8560117995003019984918) (lf 1253511)) (node (lf 11879653541) (lf 1144034161046044762) (lf 11879653541) (lf 11879653541)) (node (lf 1630279) (lf 14630518874) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 1022431476434206768) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14026940559) (lf 3375457) (lf 8560181050895361425440) (lf 14026940559)) (node (lf 105015105904807) (lf 810743597149618222) (lf 105015105904807) (lf 105015105904807)) (node (lf 52232238784583) (lf 119854821228622) (lf 52232238784583) (lf 52232238784583)) (node (lf 7449927727) (lf 2097251) (lf 7449927727) (lf 7449927727))) (node (node (lf 12416393365) (lf 94566926450732) (lf 7010609521500759752752) (lf 12416393365)) (node (lf 103915996881045) (lf 98964100202548) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098997070630109332) (lf 7517012064) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 7986667575) (lf 1153002877996924942) (lf 7986667575) (lf 7986667575))) (node (node (lf 999903581619536014) (lf 1089636) (lf 1153035866970128452) (lf 999903581619536014)) (node (lf 105015911276699) (lf 12483035194) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825607806998102042) (lf 140754333892628) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260675) (lf 1153012774004375572) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 286739) (lf 3326223) (lf 108861583835156) (lf 286739)) (node (lf 29140078338083) (lf 112159112151116) (lf 1153049061915164752) (lf 29140078338083)) (node (lf 16980091067) (lf 981886981401952314) (lf 16980091067) (lf 16980091067)) (node (lf 14967070935) (lf 1022435873004388378) (lf 14967070935) (lf 14967070935))) (node (node (lf 2885804043) (lf 3227973) (lf 1153049058022850582) (lf 2885804043)) (node (lf 11745452171) (lf 95669054717996) (lf 11745452171) (lf 11745452171)) (node (lf 5973286981) (lf 138553901154406) (lf 5973286981) (lf 5973286981)) (node (lf 909411) (lf 140752723574840) (lf 909411) (lf 909411))) (node (node (lf 14161207443) (lf 3457387) (lf 8560118002699601379364) (lf 14161207443)) (node (lf 797232803100295312) (lf 963865983540903982) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 62128917192777) (lf 9298122900026426048596) (lf 62128917192777) (lf 62128917192777)) (node (lf 974947) (lf 8559964867118130970636) (lf 974947) (lf 974947))) (node (node (lf 12550627475) (lf 98965106835508) (lf 8191327243009885143088) (lf 12550627475)) (node (lf 105015777091751) (lf 119858981978166) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610110881991) (lf 1022401787203895308) (lf 122610110881991) (lf 122610110881991)) (node (lf 1007675) (lf 7010555459613533536270) (lf 1007675) (lf 1007675)))) (node (node (node (lf 7158066364012550996100) (lf 3277083) (lf 8559982887014198624278) (lf 7158066364012550996100)) (node (lf 30239724199971) (lf 8926265422) (lf 30239724199971) (lf 30239724199971)) (node (lf 17114325179) (lf 139651667968076) (lf 17114325179) (lf 17114325179)) (node (lf 811043) (lf 140752723378208) (lf 811043) (lf 811043))) (node (node (lf 9887797121270329483268) (lf 3457359) (lf 6493992592248802672672) (lf 9887797121270329483268)) (node (lf 103915728511141) (lf 11543511084) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302231115) (lf 954875277631717452) (lf 5302231115) (lf 5302231115)) (node (lf 1859787) (lf 1022431477776384068) (lf 1859787) (lf 1859787))) (node (node (lf 14295441557) (lf 3408249) (lf 7674638259462424887334) (lf 14295441557)) (node (lf 12550856883) (lf 7527091336166825705524) (lf 12550856883) (lf 12550856883)) (node (lf 6107586627) (lf 1144030862041350228) (lf 6107586627) (lf 6107586627)) (node (lf 1859795) (lf 7674638245168773726220) (lf 1859795) (lf 1859795))) (node (node (lf 103364831690900) (lf 12482723845) (lf 1153035866164822072) (lf 103364831690900)) (node (lf 66524279136297) (lf 100063074959414) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332287348821) (lf 1022401787338113038) (lf 53332287348821) (lf 53332287348821)) (node (lf 1139548161054703804) (lf 122055320911886) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1368199) (lf 3440941) (lf 7674593214670058078230) (lf 1368199)) (node (lf 3825541159) (lf 116556286296069) (lf 3825541159) (lf 3825541159)) (node (lf 55531042054213) (lf 14227996756) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563297027211302) (lf 1022420480646676518) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 2214731791) (lf 3490135) (lf 8560118000500578123808) (lf 2214731791)) (node (lf 26941189316623) (lf 954857687056285740) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249124496039062568972) (lf 116554675683406) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315497005) (lf 140751447810128) (lf 7315497005) (lf 7315497005))) (node (node (lf 3825410071) (lf 3408255) (lf 8560226090190170095654) (lf 3825410071)) (node (lf 93091568025198314593337380) (lf 12080578612) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972254741) (lf 9298194958719975735382) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980549813) (lf 8560172032700990390284) (lf 16980549813) (lf 16980549813))) (node (node (lf 14966546583) (lf 14227767301) (lf 8560226103384309628990) (lf 14966546583)) (node (lf 34638710399003) (lf 1035927976699265078) (lf 34638710399003) (lf 34638710399003)) (node (lf 119311374647448) (lf 1022405086275698708) (lf 119311374647448) (lf 119311374647448)) (node (lf 9445881521099733975230) (lf 87970862596116) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1253509) (lf 3227961) (lf 7674701301061115166742) (lf 1253509)) (node (lf 15637815465) (lf 9060614240) (lf 15637815465) (lf 15637815465)) (node (lf 98531217785703672605851654) (lf 14630715482) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738601) (lf 140752723509296) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11879587985) (lf 3514795) (lf 8560226086891635212320) (lf 11879587985)) (node (lf 7010555477762724118670) (lf 112161863598126) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232104501263) (lf 138546787385422) (lf 52232104501263) (lf 52232104501263)) (node (lf 17114718439) (lf 140753059471464) (lf 17114718439) (lf 17114718439))) (node (node (lf 14564139161) (lf 11678031918) (lf 1153024870511509552) (lf 14564139161)) (node (lf 9002839869819446395028) (lf 954862085102796852) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 138546787582048) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 7674521152677973508110) (lf 16577781975) (lf 16577781975))) (node (node (lf 1297089471455625232) (lf 15436128358) (lf 1153043563551637572) (lf 1297089471455625232)) (node (lf 9224227824150619963546) (lf 12483231802) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1126021967331803290) (lf 1022408384944848918) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3178761) (lf 7305703368091958116372) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335429) (lf 3277077) (lf 114359142055956) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 112159112331340) (lf 1153043564893814872) (lf 88253503491431971867082756)) (node (lf 16980091053) (lf 1144016568390123578) (lf 16980091053) (lf 16980091053)) (node (lf 53332690018385) (lf 1022408385615937568) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 11476770955) (lf 3162439) (lf 8560081968405024210970) (lf 11476770955)) (node (lf 1417261) (lf 810742497369554988) (lf 1417261) (lf 1417261)) (node (lf 7047159881) (lf 17046683760) (lf 7047159881) (lf 7047159881)) (node (lf 811083) (lf 1022435875286089788) (lf 811083) (lf 811083))) (node (node (lf 1220629) (lf 3408241) (lf 1153024869706203172) (lf 1220629)) (node (lf 97318457376912) (lf 1135002771931119662) (lf 97318457376912) (lf 97318457376912)) (node (lf 101553901350691461298454544) (lf 1035944469373648980) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 811059) (lf 87970325725196) (lf 811059) (lf 811059))) (node (node (lf 10805797013) (lf 98964972961844) (lf 17181311024) (lf 10805797013)) (node (lf 105015642841255) (lf 12214730806) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441649815) (lf 1022413881831981068) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056379) (lf 1153018271159943182) (lf 2056379) (lf 2056379)))) (node (node (node (lf 565253) (lf 3277089) (lf 7305631311597431685142) (lf 565253)) (node (lf 88859811120682653817520134) (lf 8926396494) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 17114325167) (lf 786510) (lf 17114325167) (lf 17114325167)) (node (lf 59930430971973) (lf 1022420480512458788) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 13758505101) (lf 3260753) (lf 1153011675298037792) (lf 13758505101)) (node (lf 103915460010125) (lf 11543707692) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107521035) (lf 981896877006602316) (lf 6107521035) (lf 6107521035)) (node (lf 1663147) (lf 1022431477910601798) (lf 1663147) (lf 1663147))) (node (node (lf 10256632912558071889926) (lf 3506553) (lf 7674674288259443916838) (lf 10256632912558071889926)) (node (lf 12550824083) (lf 819754096281436212) (lf 12550824083) (lf 12550824083)) (node (lf 14295916739) (lf 981902374564741206) (lf 14295916739) (lf 14295916739)) (node (lf 2007157) (lf 7231952416195958210572) (lf 2007157) (lf 2007157))) (node (node (lf 10805797015) (lf 102259816349703) (lf 17181376568) (lf 10805797015)) (node (lf 11511025036863824265240) (lf 954863183272247350) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 66526963769429) (lf 1022413881966198798) (lf 66526963769429) (lf 66526963769429)) (node (lf 14093884496544902398014) (lf 1153049057485979662) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 204817) (lf 3457327) (lf 7231916392896497319958) (lf 204817)) (node (lf 7046766629) (lf 117656670470230) (lf 7046766629) (lf 7046766629)) (node (lf 97926681115941660810297348) (lf 119861129461846) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076843046387410583718) (lf 1022431475763118118) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 3288473613) (lf 3359067) (lf 1153025968949411872) (lf 3288473613)) (node (lf 91277957943850287122169894) (lf 981879284820557868) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724033677) (lf 981902372551442510) (lf 114912724033677) (lf 114912724033677)) (node (lf 138554371571884) (lf 999917871176597592) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 5972893717) (lf 3539327) (lf 1153043561538371622) (lf 5972893717)) (node (lf 103916265447603) (lf 918833286473154612) (lf 103916265447603) (lf 103916265447603)) (node (lf 12544308436063486509076) (lf 1144031961552978006) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8121147495) (lf 127552744914956) (lf 8121147495) (lf 8121147495))) (node (node (lf 12819030159) (lf 14362386518) (lf 17181425726) (lf 12819030159)) (node (lf 94905178124558541550600218) (lf 1135007169977974838) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1794139) (lf 1022420479438716948) (lf 1794139) (lf 1794139)) (node (lf 17249059068) (lf 7231862348601457147924) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 1384593) (lf 3359035) (lf 7674737329858134196246) (lf 1384593)) (node (lf 3154485291) (lf 126452763508836) (lf 3154485291) (lf 3154485291)) (node (lf 127008023044291) (lf 15435874400) (lf 127008023044291) (lf 127008023044291)) (node (lf 108807751456828358694338600) (lf 882806688678707256) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1204243) (lf 3457381) (lf 17181179936) (lf 1204243)) (node (lf 8781505959783715618958) (lf 119858445107246) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100949364644899552838074382) (lf 8053882958) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129722695729) (lf 1152999579327774732) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1270046982567772170) (lf 963865986829303854) (lf 1153025970023153712) (lf 1270046982567772170)) (node (lf 34638441930803) (lf 98963563479092) (lf 34638441930803) (lf 34638441930803)) (node (lf 65427317923927) (lf 139646433362020) (lf 65427317923927) (lf 65427317923927)) (node (lf 66528440295481) (lf 6125039686479826386958) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1297089471455625232) (lf 983045) (lf 8560226107782356140102) (lf 1297089471455625232)) (node (lf 33539064504365) (lf 918836585008037946) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690034775) (lf 1022435872735952918) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293449) (lf 8560081965106489327636) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335431) (lf 3211543) (lf 1153040261795479572) (lf 1335431)) (node (lf 99517413499043) (lf 1135019265209892940) (lf 1153049062854688862) (lf 99517413499043)) (node (lf 69823216705591) (lf 117661435084876) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401457315920) (lf 1022421579755667488) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 13624270987) (lf 3293511) (lf 8560145018799807512602) (lf 13624270987)) (node (lf 33538393350157) (lf 102266124582956) (lf 33538393350157) (lf 33538393350157)) (node (lf 15638012103) (lf 954875276826361932) (lf 15638012103) (lf 15638012103)) (node (lf 1958125) (lf 1044959920737026108) (lf 1958125) (lf 1958125))) (node (node (lf 10182981044251920580612) (lf 3359091) (lf 107763145932836) (lf 10182981044251920580612)) (node (lf 3959857203) (lf 8486457132691753697326) (lf 3959857203) (lf 3959857203)) (node (lf 14027423888) (lf 116555749556308) (lf 14027423888) (lf 14027423888)) (node (lf 2007267) (lf 7231862344203410636812) (lf 2007267) (lf 2007267))) (node (node (lf 12684845205) (lf 12214902838) (lf 1153024871048380472) (lf 12684845205)) (node (lf 9076653869361651925158) (lf 918834384776822838) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976533143) (lf 1022431474018287628) (lf 122609976533143) (lf 122609976533143)) (node (lf 1711436586065756220) (lf 7674701296663068655630) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 1613957) (lf 3260709) (lf 8560009908611962896406) (lf 1613957)) (node (lf 6715398561535624495238) (lf 139646903238734) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13356277955) (lf 983118) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280612) (lf 936838889090973732) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 9961448974183116652550) (lf 3424597) (lf 6789194540624220913696) (lf 9961448974183116652550)) (node (lf 8707709976289488486540) (lf 918828888426643500) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698504387) (lf 112158239916108) (lf 14698504387) (lf 14698504387)) (node (lf 8389533805) (lf 1044959921408114758) (lf 8389533805) (lf 8389533805))) (node (node (lf 12282159251) (lf 3391869) (lf 7674701309857208188966) (lf 12282159251)) (node (lf 31339638579237) (lf 12080234548) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134419) (lf 1035945568885276758) (lf 14430134419) (lf 14430134419)) (node (lf 8121131061) (lf 1153022669072302092) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805764239) (lf 13690830853) (lf 1153035866433257532) (lf 10805764239)) (node (lf 833265998702641304) (lf 8486466144289054965814) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 103971162662587912732344344) (lf 1022431474152505358) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 141304358953183) (lf 8559964871516177481748) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 598041) (lf 3260721) (lf 8560081966206000955414) (lf 598041)) (node (lf 11342766245) (lf 1144031962022789206) (lf 11342766245) (lf 11342766245)) (node (lf 918844288368394372) (lf 14362214486) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66527500755045) (lf 1044959919260631078) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5436219409) (lf 3490139) (lf 8560172043696106668064) (lf 5436219409)) (node (lf 105015240155303) (lf 1135001672419835948) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707800064226900869260) (lf 117655797940302) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584211023) (lf 140752723837016) (lf 7584211023) (lf 7584211023))) (node (node (lf 10268893333) (lf 11543085063) (lf 7674674293757002055728) (lf 10268893333)) (node (lf 103916265447589) (lf 9371864822732938641460) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307415701) (lf 119854821310554) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523800663) (lf 6493920524759159963662) (lf 8523800663) (lf 8523800663))) (node (node (lf 855771900466610318) (lf 14630469639) (lf 7674737355146901635140) (lf 855771900466610318)) (node (lf 105016045559963) (lf 12482887738) (lf 105016045559963) (lf 105016045559963)) (node (lf 12765696389844703002698) (lf 1022435872601735188) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2105596) (lf 8560027921910960783380) (lf 2105596) (lf 2105596)))) (node (node (node (lf 1646761) (lf 3506491) (lf 8191291199919214952470) (lf 1646761)) (node (lf 3154468899) (lf 1135033558861054054) (lf 3154468899) (lf 3154468899)) (node (lf 1035945575462789254) (lf 17046683744) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 128108541313192) (lf 1022431476971077688) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 1812127763) (lf 3408231) (lf 7674638258362913259556) (lf 1812127763)) (node (lf 62125695688745) (lf 11677859886) (lf 62125695688745) (lf 62125695688745)) (node (lf 44535523155985) (lf 8053981262) (lf 44535523155985) (lf 44535523155985)) (node (lf 13577312605488510992432) (lf 81373255860236) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1269907) (lf 819754097153851444) (lf 1153029268558086192) (lf 1269907)) (node (lf 65425170178103) (lf 1135006070466183220) (lf 65425170178103) (lf 65425170178103)) (node (lf 52232641372183) (lf 9372081023002843512934) (lf 52232641372183) (lf 52232641372183)) (node (lf 13872496543863466164312) (lf 6789140487533087719438) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11208532131) (lf 16912449541) (lf 1153043563685855302) (lf 11208532131)) (node (lf 1423171021246464044) (lf 102261292908602) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 69825498701911) (lf 140752723296278) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244301) (lf 8560117993903508357140) (lf 3244301) (lf 3244301)))))))
set_option maxRecDepth 524288 in
private def p35808 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2023fac7f5023e244c40b52a580c64a9446a53778fe624ac45a5375901620f6495883ca6e7039c040537182de02029b7c6cd15614db60a7815d0b054dae91a87430d161e6a918c791246115b629d844708f115962b287210ad94d5e3ca85ef0bda1aac9ab5369888e10fc2b15367830648ee205923aa60b1e4c37993049103220444388e0a6cb1e4c3b486ef0f994d8e3c7841f11d9499693288d6a56b1e5495a53618f224ad2465c93311954b5e29a85ea92131a7437e92d712114d7e8f3863b224922c647788b0a46f1b74302875f246d4af6443888092072474481494b8f1e107c95e47b5929621dc3c587b50e260f4a9aec8e90c414d6e934893ca6b31bfc17d82f0a6af1c9c3e953558d461a7c21a9224a6a714ac2fb85dea6a303cc291934f80fe0c629a6c94111d122a64a688a8a6971d7437187b2a6931abc39785f0a68f11ac325534588b200ba9a1c67b268309b41e4533f897614d42f8533d8f2e48b41f8922f066a0cdc979533b839206c299cc40f0f2e1d343ee87aa905324e44145337906e4cd69528062a45b1e5c35b8291052648b2437c92b10dd242e4858941115521ce4728872a66714ac2c153318dba1eca487c90f0d394cbe3b587caa5e31e5c3998335066e4bc42f9532b8f2e4cac2f6532d8f2e06342f785ed0d6e4cae39983f296df1d0c5b747e98fd224fa994c4fd0e014c9e19792cca5a71e3425886cb25a51fb63f69325927a1e72991c28d0d714c8697786b8a63f060c983531b8daa4c6a98ec5ad0acd4c6e05c82bea633253446b47b98f161ee298bc8e90c454c563a687aaa6271ba43dc525b8f2e496a476c7610f6d23663c4894b129e1fb43f4893d11b24c4a3f5c7eb11d94c4e2f185e10d161c2c3cd53118dba1d843d9530f88160c42960c797065e4b02986c5af0b054c1e3cb832f084e0fb22e7c6cd260e1eca2e5c5cb00fa173a985c5370a7200ba18ac797085e1f4a188c31500ee0c42973c797032a4b9a2d4c773028a0e9a2d1c5a90e4e168a984c6eb0f161d8421187b48c9f18ac3275307a5961e82982c42d0f994c0e21987cca60318c431a8240a46f48dc3d952ff8fda242434e52fd8d3a24f44a6890891bf1fac46f52fb8d964be6303878b25ee1e6c49e87ed11ae252c92952f78c0e12cc374878b0e0e1c2c3d9851f0bbd4bd64a088d8a5e71304978c4bf005d4bbe25e84b9005d4bb63d9851f8a3e2362975c40d0da60aea974c6330c6a00ba973c53b0c1e17ca972c75f0c121eca971c945114b247445252e192a61eca96fc6d10f594b7637f92db927e250448b52d9a466245242ac6c3258a1bfc42a92d7929a245296ac4b10f164b4e4a787e911b2252c3f6893d0f361c2c2ef52d18dba4b3e3c587b4a59b1dcc0a283a0a5974ab44a552c98e6616aa963c93312014b1613b82fd05ad0f0e1e1869ca5871a7446e891d121d4b0621383eaa57f02e416052bd86460f4a95dc68d0d361c0416584f4a573149c2c052b78a761dcc30781450b551ece3c587b2a56b1d343d352b391ae253445152b182de0f22957c8d7255b253449e4857923a215a955c23f0de2090a954c10302654a9e027823f0de249ca1ddc3bb00c621c4952c9130fe94a8e1998735021e0e82950c43f08f54a7e01f809909a602ea1b9c03d04be07fc113436986d21c8c1b9529d82a603ec08e81f12537204c49d883282fb14ec2f6417b82fa00240bd529981aa07b294bc109020e1cd294ac32907d54a4e19383a0a4531dc491445898b12164439a5291a52242fc12e90c8a523096412d90cea51f4a3c879849521d14a3e24b849321dd194631886510d714a360ff8224888b0144222528b84c2097c15d5287a50e437c24690eea1b34364243848521b54366870848d21b111162228478a5130b9c1f4820505294a1e24a849121b5489e913847f0932126c26d5285849a096c85e5283809e098c040528184b20eda2cec2830daa12ec35c459b8b3a166c39a527f80a2127c040527da1f249ee37d90f0a4f30acc18c52778c621e4c3b48734a4eb068c0d38370a4e7097c02781ff0485225e49c8896a4e31a1c346871b07a6248c499887aa4df01d42e6526d914e1a743f589108327149c2d78580832306440c9802ea4d714ec3ca85f3097e11ea934c94d10ed499e927861ea4cb2534473451f8fd2253a28cc51900f2147a931c4fb095e1332915d22b0be50f5e3c584210dd60a043dc924b07ad490e31487490d92490a930c32906e1497e0f182e303c149762d7861ea4b70fb41f787230d4e1eba92cc8211256202a92bc7730e6949563ca84bb0be1494e3c586e909661ecc38885dea4a31e4436884bb0f5e1c842f8524fa466239a926c7450d9a0ff43ce52478976138a91fc78b249921e63c592470fda24f491f88790fd2253c926c7b70f721c1c342879ca47f0f54386923ea497253c924c94110f1491e3c5887712960f5438987b6a48b0c7c1e95243842a190a920c4fb0c3d48fe1eb868d0f3948f63c588d711b21fb43f4893d129e1e6c34287b2a4770a1c1f75239875a1e0a91bc69d129e0f0e4a0890a87830f0c03d83c0a46b1e3429485dea46725344a552318e9a1eba917c5f10e660fc2916c5f1245715042a1802ea45318c4378823d0cb1489e2228480a44b1db43e952238bfa12bc910c46b09e119ee03a807b063119e633c807f0cf5) (ReplayFast.packedGroup 6 0x22b495dc8cb0b0149e613b890ea42f46e43be9216a4e310fc23e526b8cbe1dfa929c5b10efd49162589234a46f00c49c4522f8f1648da915c6ed2575173e3c485cea44f1e249b5485585fa2152911c79524551a2634492709a771d8c9a3494d8d7e4b524a0c051244d24ee028926a92731e5c91749338c0e494a498c6e5244524ae31593c692531e4c98149278f2e4e7a492c78f2489247e0228d3a923b18ac9cb42df809e0b7a48dc78d26a5244e37092c492231b5495f48ed8f1623b247ec4a70a3523ce07592788c7b18a431e411d80660472325c62b0c95086601a8218843700d410d4217806a085a22ac03708a9114e01b845288af00dc22b40ad806202b2054c031015102ae01880aa815f00c4057413b808a04ea09cc045027104de0228136824300cc09040bf808602fa061c0430185030602180c0818b010c0624235808e08d211bc047046d08ce0238232824b00cc09241238066048a08fc033023d11be024846e88e30124238446d809211b2239c04908e51ede3c587b68c9b18ac32648bd928222f2477c94111e522264a688888fef25343fb48c7929a23f245bc94d118d004648980109123244c44848499226212241fc913107d2006489880090bf244c42f480d9226203244ec913116d226e489889c8fcb24ac3f2488f9256223a423c92b108d20864958820902b24ac40a48879256226a434c88710d1214e4438852887b23bc21e48cf91de233a461c8ef1185229e47788a6921f24744874907923a246a47ac9331261218e4998862917f24cc45f4895926623d2442c8851129241644289069173221445c48a1910a2282472c8e51209220e472888290972394425484191ca21023f1c93b0fc5223649d888c905724ec41547e192721f82471c93911c5210e49c88428e3724a438d490d924e1c6a445c9250e35222648f871a8d3b244434e47f9921a1a7221ec88b08791fde444843c80c71fe403147f18fee018a3f7c7f100c51f9e3f7806280231f9c00847e58fca00423f1c7e300214c4e3c5931287a71e3c1e943db8f1e0f6a1eac78f07a90f663c783d88f371e243cd47a18f121e823ddc78b0f75178e3c685e28bcf1e342f345df8f1a177a2f0c78d0bc117963c685e48c7f18a431f46418c521902321c6290c8515b6028856ca4771e5c91d53678f2e4d9a997c793265d4a9e12f92a6a557013c95553158f224c52954c03b25514a8602892a0a5d70a1c97552df8f224b7a972c6e925c905f63ca817ca52b1e5c94a528d84be4a32944c0a1251108fe027823e8483013c1204243809e090a123c04f048d11f6028847c89030144240447b80a211ea23cc05108f111fe028847e8f9f1e4c3e747cd8f261f323e8c7930fa11f2e3c987ca8fa71e4c3e952258f264892122c04f0489089601e82248bdf1e542f745ed8f2a17b21f9c79707e517ce3ca85f28bd71e542f545f18f2a17c296bc79525ad1eae3c887aa841718d410544498c661122064c04b019119663188658828f01340a340bb807202ea099c03b0265195e31886568cab18c432a46538c62194a111c03d044508ae01e822a844f00f41134229807a08a222fc03f08bd117601f845c88c700fc2314461807e1182232c03f08c90fae3cb83ea87db1e5c1f643ef8f2e0fba1f8c79707e149363c4924c8f5f1e443d747ad8f221eb23d4c7910f511e9e3c887a6a67f1e5499f53b9807a4ee29a4c79526914c0602793009217242c34e53d9853e0a6c79347e18fc2004204fc09f0d714f5e8ac86fb22a14f5664a8b0305fa2ae29e9c735022a4f329e8c6b105260a4439a93cf8a7a14fc01753cd8d621abc05292e8a7970e7c0ed83a2a79306d40d7809501754f1e371864ca78b012c02782f2a7871b2410a82a4a7830cbc21385a8a77f12bc27d84f49a871d743af8d4e99df33bc30085ff19c133be67786091a8542ce86e863b21654ef60b783bea777323c2358c62a77301a400f8226a76f013402783a68fdb1e243f653b5a46623c29d9c62b0dce1d949da534d88424eca49fd34d127d4ed6118864ca7671bac3dac7890f690eee0aa83baa64b1d04362878926494ec63a086c50f3b1e243ce486590ca214648e8850a75f12cc91a53ad87520da2956c82902ed1e7e3c4879ea48b0a0492247b58f3a4ab43da48af923a22ba43bc6050f651fb63f68876a7570ce439a53a98f1e0a0420e83d2a74f00ec01e8329080e0dc29d2c34f11ef23dc48e8864a74723d4499884e924724cc2928922a743092c72f539f85ba0b8c1f9538980c64e24057539d807600fc2b548d791ae2534473861ea7374acc2644901920224cc4565399923a23da9cbc6e30c951fce49587f300c520e645c81ef110a20e29bbd37700c54e5647a893312850b7e16f8240a727163c2cb81e6a723234440ec939103924864a089210e354e3e9c78a9f07f22a4a9c7c3fb07fa2ce23fac7f500c54dfe0f7937f104125de167857b12ed4e3646988139276204a9c4c7fd0fe1351641a81f69a7703e409c4ce39a7617dc2fc85fb19c534ee9c48cf10c063512674cd3b0bfa33a266bc5ff0c02335a9c5cc672713181462c53878eba1d945ed486b926621aa9c2c749270724cc491c9230e354e0641888079272201a9bfc92b10694df6481887c8ffb24ec3fe537b82da03bc04053798c0a181c66c4a6b9176154a534ca6914d6)) (q (ReplayFast.packedGroup 6 0x139435284dc9073037441c8512ab1b0cd414883f0ab170474ac4c3b72b0f21cc40c481b890a10ec08f881b08a556163248234ab07135c28d558181ba3512abfc81d026d55f606a8031008a03e43fa557b8d4e1adc270557989561a02413c8a1104d221637787d2900b114c4428804aaef1a04abac07b0ba555ce8c184ef1f2d55c60798522aadf01d42e9556d81da1482a71c07b29c555ae09b800f046555a629a9567830a17b2ab2c71d0e4e159aab1c6f3086e1f42569c69f0d561382567cacf0b6e16cc5654acf959e16bc569481b910a206aab0c16d0ba5557e03f80770a414b7635f92dcaabb122c3f9555b81e61484aacc07f062d4b263b98145259216a2aabc7710de208f432a55558da60e963a787ae873b0e94394839caaa709c4a66555182ae03e42bd813a877307f402b8059109621cc42082370772197c10d554f8ab2157439a554d809a012c0f3554b9206222aa90c0e12a41552640a880a8223044439a554781f2047a401c203044d085e02f805b00c2085c42088191006047400480a8aa8b017c02d800b001e02a4a72811eaa8703ec08f5541903e54fe409811eaa7b03e408f8811103a247aa9dc05f00c2086c0928841103154d6042953490131ff440454f3823a53cc09c5539810a030aa9bc05b00c20a7c1835535818254d4404482d81fe05e409c8821105954d63fe80aaaa671cc439283a2aa631c3c38b952fa59e54b692583d2aa57099c11352dda5ba1e6aa94c7510262549e1b683712a4b09a411248d98bf62362a91d38f16a22ae41fb8bf0aa43024c05d4937919e24daa8fc7590b6617dc2c0551d8d0a4b3aa8dc889125954669ca863caa2f1c4c1e9551581fe04daa89c0d1019e430a0b3c16706c20f22a88c08d0181543e06e80d31ef13f5e0198037006a3f5aa86c4931d99542e0b38370aa133ae472c86491db5541e36687430f395416862918d0c3a4612a81c7330b4949c624c9270aa0323d44a854ff83fa085aa7ec2b1044953ee01f803909bd53e639183f0a9c30cbca7054f78a4e154aa7ac11d29e7204c40f54f18dd61eea3d4c74f08120ca43d494ef8d4e0fc2a5bc28d296d53b612b9334a9d710b414693050e520fcaa74c7390f3d534e197842929a2534aa73c3ed07de1ca435687cca9731b1ca5c54e59002205aa71c075062d538621294df851a0fcaa6ec4b1099d536699a94d8a9b71d543db54d991aa1702a6bc23d074d5356143840b07d52fe660084fb17f1534e3b684290f99534635683f2a99f1d4439a54cd89561a0aa65c2150e9218faa64c31d2705531e1fc8924a98b1d0c3cf49298eda1bcc49454c38eae4e0aa60c33104815286a5083d8a97f0a0c35c54bd842a0d3aa5dc5290bc152e62288642a96f101c94a54a3880e528aa5ac32927a24a52a43c131290d13de25986ed09ed52ce28f85e2a9631e6c96587b6a95f4f441f854ad8d2e177aa55c093005d52a6366879a9b071d843ad8d82a94f16c42c154a58d964fda3b2c62b0eca4e0aa51c32907d9236646c87b6a9431a6c2f152798dda49e2a4fc751026215a2a4ec65b0ca9526e47a8782a933222449e549781ba4cde99b81eca92b1fcc405549380fe01ec2ea530d8a4e4c32a48c73927d1523e1318244a91b01e422f548b8ea204c42b35489a55e178aa43c75106d952160b583c6a9070ca41b6540d88165032a40c8130fdd51fe03a85d4a8fb1d0c9f492af248951ee20487aea8f3063499e54778976514aa3ac6d328e7105c3d754718ebe16bc3db924f0c4151be2b5816d0946174aa36c28707d551ae1948734a8d31d0c2d7879f127e1882a33c8bf11ea4e0c2a983410f05519624a825d26ef4ddc28a5463929e1fa43cd54618d8a1d043cd545f881e496aa2ec2872529516e2949448a8b31d0c3af85af28af513c31054558ed21bbc3e554538daa02e4270523da47a177c34586930f364b2c3d954518e964e0aa24c743244e48f42ef894f2891513e47488e70fd248cca26c79b0d0a1ecaa25d2330bbe512634987b2a88f196c2338652a88b4b2c3ce54438de2194aa20c8c3128d50fe21f8478a87b4fa427d93dda7ba251a9a2c13106564d142b543d58f3a4d6c1ea543b8d8e16bc3a38527287311442a884c9286f2294460541d919e2432a00c7390eb250042d8923508ce236ca0e8652a86b1bbc3b4849d0956194aa19c6ef0ed21964329943184ca1a0aa17c44b285b14cc2b1542b84ca08faa14d2f50bbd509e229888500c5509639d863ca84734eca10c77f283f231c496541d91ea196c3bf541b9242253aa0cc3a906d5505e46f890ca6d711449b554158fd224baa09c16f0ba550460b785d4a81f1cec32f8780a81b0a1c1f8540b8b5e4d76913935ca8131464905540791ea236aa02c40707e1500e17a82f70516090aa00c52b0b6248d49ffc5811196236a9fec28d07d54fee9fb85e2a7f3197c96ac6c725a94dae9b59244a43f253c97a9244a42f485c90f53f7a55e1e72913d2f50fd2489a9fac13b27e720743f353f18962246a9f7c63d27db15449f5c8c311f14fa6365879a926313ec49853e78e724f9636593c727c74abc3cd53e18b6e187a9efc58f0ba54f763f5861ea7b71b443d353c78a564e7e25885dea72f099c11553898966177a9b5c55126a722fc46d53478e7a16dc3bf53038a7617aa96ac4510c794b162d9877ea57f) (q (ReplayFast.packedGroup 6 0x3e4aa055478296551ab75d33511aa170ab74c0dd1a89044e40596928223044c08856e7810a033405556e583fa08cab71c49d01015aa604696a8adc300c406e96df829a5acaa4ad4952a215b762489336ad4721cc1de42c382da175215cc2b90d4e0b0a09dc13b2aa3209c2384891a4b204da22bc54f087655444488456aa7f05b4b5145c18b8254fc46956db82de0f1ab6cc49f08f1593eb2781ecadaf5b1c08e56d5887e126422e56d381b2131c05556d1810e02aab67c1532d854dfe0a6937f02715b3629a85f0ad0321cc412554182965504b4056cb810a033406056c9823e5b1e409883303d95b1641981f6ad8703e4b4a439387260e3439a527f84d649fab60c76d0f9d5afe29a85ecad7b15fca9e56bb84e20f22b5cc4a70ba55576024955cad6f080c19c5587ab0e0492b5ac07500f2174c29985d4ad67011499b56b18882117a327c92111fe193ab57c0490876509a41ec67b0506538a030c061053a551410c883d107e1ffc40b80a90012047ab56c1532a85025e04b80990d71088e12f8222ad5720d40f656a989d203023fac0330fe95a9e019815709261fd2b52c5330b555a8e01c80e901012236242843b08da114c4468898ad431d64293873d0f0624b445b8584ad3f1ce43ce55558826555216ec2dd05ca1ae2b3ec57b02710aa6127967c85470a8c34682a8ad3b129434147f18fe221cc1db569b909608dab4cc14d01fe4dfc09b538d823e4e342df526f80f249bab4bc24b03fa086aa9ec14b2a79027604e82dd01915a560f7929b023d50fe24c943ead27023405f56918e9e089ab47c57b1bf923be47788fead1b026c97455f98a5257e2b45c04b00ca0be418b568997ce107c5c8566d809a042c739c18125d138d6b368e351ce60d2c6ea5687819e36fab42c6fb1c4951ce369871f28e534763308d1c96cb19245b2568382965a0607c8136acff1c9439881c5037e0e9ab3ec37b076d59663308c809d67241c46e4cc78c623accb2c8451198e59ae32e8cc49d67199c32f8cc308a2348a757ceaf1d66123476653a1acd64e84724567b869653fa6efc15b02a6377ab3cc03d00720b02b3bc087015159d631a952aace7037c0688dbeace3071c17c566f86962db2b36d66d1bae0d146e8566d868e0d2471b550b8782542c1e3566b84ae09447194eaf892a12447575629ac521fba6cfc0d501ba367ab14c81302490d961b29628acd3011c0218db4accf024c0645665abaa1bfab1ec49d2c793b6676c8ec50c323b2a76cc61d0c363b62b31c16f093a1752b30c8230271372e6ec857b1b95597e487887d07b1597603b80750791596e03e807f079159663188d292caf348432e8d24a72304e49c885beacab19746465653819a4cd2b28c807017d593eabf8830ac5318d4b144d69ac9a35943338d68ac9b197c3308d66ac9749a443056499c0e380c1a48dcc9c4318ec7105647829a04e2448c8911045591602480451be53b7e392872f0c6218cc23d85a69d1f3bbc76f877d1d1d590e71496419d8e187476a53ef8d8e11449f7563f8a561782b1ec6310c66163c23e563b8ffa02a2b1cc3811bd5589e01d9626ac6f39246f283491d1558d630984a72c6755bc2905583894203b4ac156318c6201ac034867c9cf338d431d8e78ac5f05bc040826d04d20af2b16c0ed0a3558ae42187e6ac5309a41134dfb9d7a3b642bd8dfaac4f041404a92e8ac4b12a4b11c0f30a41588636e8755259d4a9695285beac3f1a7c35382f4ac3b05942cb8146ac3710fc230561990260472b0bc26304854aa60af92a893d3261c4af821513d1088e0ff8222ac2b1d349ed551f8a56547aa15c6592856194ab09c50b0a0a2c1ab08c6d5058156ae39d95aaac1f013402581e8ac170654978960aac1b12ec2f7560b832a488c1f952f18e664bc2911c6b705220a4c911560988a2571aa24c5290c0e5122b03c761259d5816318876f299d580e406882ea6bb16dc9ae54cf8a66533ab00c92d0f0552963af852b24794f1ea5293c6abff51143d955fd8a5657ea69dc62b1a7546ce1d691b28bd31ccc2f4922d07e557ee3cd92af271157e646b9388abef49949f055f58eb216ccaf9c79b282a1dfaaf8c60d0fa557beaea86fca8471b7c3158661284557b631586610f02507c69d55eb928a241c37e52f18be6130497855e98a76168243bc75f10ed35163f98d44abcf12bc27855e5a5ce065435b83f2abc7199c3bf55e1a57a255c96755dfab5218fa42dc0d7060e02a43fe885aabbb56a43bf55db8efe507c32555d9a59e1a541e9454b90c623d49c183510a961e0aaebc7812bab23d448c55d38ede194aae8c32f07d5573e10a888b273218faae6c90f1115572ea8092ceab934e6446e55c78c7a1324ae2c8a711f1570e135822aab834e24adfc8df128e1e82adec3270e6956ee36e86c12b73142c37e55b784f60f4aadac1ff047d56ce25d84bf08bd50664a98951273223d431f8781041a5062ad8c8ef122d56be333863f2b521e02ad6c5330ba556ae333863cab5323bc49755a7a4664b3a4a6c6dd0bf625343d955a5865a04a41b6428985860afc10f8289005d568e29a948aab43197431e559fa4661ecaacec7452b370fe43ce5599831a4cfaacbc53b24a952d63cb94b4ab2b1d0c3cd5593886a051a086c10f021a1cd2ac8c6f105e1563eabf87e689cb1a7c35584de89bb) (ReplayFast.packedGroup 6 0x1524ad5580f8cb6555ac06c04f00a21962c05c6b70579212611988491045602640f882b02ed5ec629497b0b0071d6cc0158078d96601625884ccb0070c742a55801881651e2bffc6db0cc21d5c32657fd880e51e2af4c76b2bd15fee2148404aff3112cbbf57f7831a5e7a742c31d1d095fd60609381a70207baa7ad4f5026d5fce07d811cafe34a6c0f757ef806600dc2aa488f916a223c22a57ed8cc21d5c3c048b38c16238c45957bd8dbe1bfabb3c62b2f794eae1989766805700ac01693aaafd713f4b8453eba7d6190abf4c43129ad5f9e08b8552afcb1b2431e57e3882202e4abd931aafc3004441155c5ab8a5372befc55111862432742ce850a955f7629d8734afb71b9497f57d9866600ba929c73d24a55e2639e9788af6f1cf4bdb57d78dbe5f1abeac4512b555f4e23084dcafa308f41cf57cf8da20e92929c75924a54dfe06e937ead330374b4c57cd80f61a0abe5c6c3042a199cad7863f0e264e92be4c6bd0cce1bf2be3c4fd0df95f1636f86670d7a114427e97c3ab5656c6ad886fcaf830614b06488191025e62bdfd52103595ef63b19382accb1af433396652c21527642b890705ae1bfc116949caf7708b41d4839eaf7322543fc57b78c561d5cbba575b86565d6abdac6ef0ed21952a0fc22d0752507abd9c5b10aa5152e39e854a88bb128c22e55818fe65602bd8c4b30bc95d6e142975aaf5f1a9435b82c0af5b00f401c82b8af571bcc2199224af5308b432a54a78eb2529abd3c42b296d53263ad94c8af4b03ac05d545d8d9e243a202c40528b94ca636f9328af4708c4a0f57a180ee01d41e35223a4464bc41f8579f8bda17bc39986b707e135f63338d7caf3b0fcc35686b70fa61c9c2f9579b89a6136435c54df885a537abcac74708a25e54bccc5292f3156be35e95aeaf3312c42f257978d7a199cad595b10dfd5e56ae48642af271a7c35584daaf2309b41e3578f89461182b7fd6ff07e15e3637086feadf71094b7d578b88564a52bc4c7590b621e0abc3c16902655e160288477005d5e0e35585f2af0356c4a65577f89f21372463c8c71229535e3b894d69d133a247428888aefb14a42f2577b81e60c62995d32b0d6e17babbcc18307dd507e3ab86db0cc21934a0f8780aeef1e0c740ce81125e5dd63c6852912415dce1e3836eaee3039418c576f83065382bb6c32f084e0fcabb5c28d08560fcaa14c8770a561814a14894eaed308f43b89557073e196c1d48780a52b0a3494a5767851608e4105456daaae48a424f856d088a17c2bb2c695259d5d8e36287410c7d4bce399832d25e617cabb0c541097e17aabafc4bb01721b54271575d807a01c401d806f078e0da2a44c4b129125182b9ec02d088e5cf2badc21f04155d660c1975786525032b2fc78f2cbd5d561388682a6b31bc4aab823d0cb64d62ba9d2292db2555ab08c7490cce5d22a95c6d52c2254ac15f53fb89624feaaebd5d70dfd5d461fe827705fa49349e1974f90a62522a22d445259d5d36ace935b298d5d2e32e93b2ab6f0c7c1fb95b69a3b199c68e5749875a1d6c3c0464f8c56193aa57c797295d518e35f9462ae771afcb9d45c182ae1702b57c4852d5d5a2e034968aad2b054cb4a55c18bf25702ac5c1552b15508e3b19422a8e317fca3853d18f2e4f42af0c7612bc14dfe07f937e88af122422b56f18eaa5bc2b50c5b12d4155f60a6957cae8f09c4abc5577895655daa98c68f2a61502e2fb940aa6d71d1c9b548558dc2215294ec03325395cfe191973eae7b1bbcb9e56078dba581ab93c1652e4d114e24b8452ae3b0554b8e56a981a65aa2b3ec1512cf959ee125967aae8b054c08f5535819a54d2ac2c2512b09503e3ab940e8fef18b43fb443d8c5a10f2b99c7692e655cb6075972cae530594b9443a5882a0e92b80c4092e015a760b696b8aca309acb4e54ff849653faad5c6bd2b5534ee3728d3aaa730334a9c54fd84ce53f2a89c0d32a25543e06f950e92571d74495491f8296247a48ec75d12390b7e13082de91e709b4479485981a20c24b288858ab6b097cada409d81ca0272ba1c0431f65586e24c961aaccf0384b3348858ed22212ba0c6d124614a9e0ff92a6a5431264950528d807a4a32af0c41f2bc2252ab9fc27b083e0f4ab9ec7692855574621495d0a8c7518cb03570f865a5c3ab9dd4452c0d4e360ab938cae73105c3d6573783f607e4040488191020f62b9ac6850d1a54bab99c61311095cc625585d4a6e309b49b8572f88be009c05d572d84ce0ac418c572b84de1a0ab94c599028d5c9e1ca858d028d5c9625385d0ae471b443d757218ede195ab8fc029028d551602281510fe5171607280c9013a027a061c00d0185114e0ae877d0b89001e01b888f0fe6001c2294217aa8a085ab8ec34902495c6e1679692ae3350cc33c406180be016c03057178042117ab8ac85f106d5c4e05180a10d715c460788522ae1f0cac017546b8f2e51aab86c6f3086e1f32b85c18b030e4ba2b84c4af09915c1e96d8700ae0b18cc318872f0e4a1684ab7c49b08f52246a8880ff11210bde03c956e85df0bdc35682eeae07109ca515701a52a1d3cb7fc6a70f5d5bf64ab87b8adf70cbc9fe56f98c661182ad0c6bd2b415bde29d860d0bd55bd63b185b128455bce35f959cade31ce4aff56ef8d3e1f4a981c60f26055bb630887ceaa83)))) (q (q (ReplayFast.packedGroup 6 0x1d6c39e85470f7e184c3e185cb18b216c4bb388db248a308c36883a5168e0f041d697769daf1e3c2a385cb1dae3162755ceab23a61f64a8ec88b1722060ca518b4707820eb48db52f1832a183c97895e4a3ab0eb48d24eab98fa474c63f87d911162e443ad873d17ce0c8c20f8eab23aa62d46338529294f1e244909383129e250ca8e51d3b17e633276bc88b17220c8c2d885270eb61cf43088ed723a6243444488cf125a529c1be8782b17f1dacc5f5449828a1dcc3908723289163c63aa9330a96b1d3c20494b4b1df1b7443b58978f1a1ecc4a89897129d63b620d9620b0a31cf42939850b1d318c433c8eeeb14b1af417e94cb27474e8c9e15663842a532c47b8354ac970c7c13d821507b2592c1aa552f88421bac140952e94d71cf429385b1111229aaa24d66325990cfe31f833f0f01222e4459449263e2f9a49bcc6717ce103cc524871913a21c2445c88b126e31e4a24873d31c231d4c758415082e2d1c557831f2b9e149cc7458eb8f621f7463a86dd0eaa627c3d687210e9e1a945a385eb063e17d4c7187b2b1d362d462c58e7830a494255fc6c30d822afac72d38311b6177a9a9c55326a6177ac71c6670c521d543c5873d12a625449cc88f530224e0a445cc670a5224dc3aa87b10f16512439e8c790dba63843ee98e3168e0c7c4458417155e31d4ae7c7550f1618a433395ce9117638439e8c750c52199c490888b125e4e643c0863f068a471ac71d7cf18464bb4c6ec607186d5e0637086672f021bfac0ac3d9283f49a4478493798fe10d449b8c671d871844c0a4937a89231e4c70931f17ce24dc57c8281186e1b7c3c7873d0a8e14a4259941f0b9631642d887590c063b0cbe78b47063e5734c6cc62918e93b0e63c8c371846146427e92451d866362a0fcc370dbe1e3c21a876d028a5ccc63b862b0eae507cc6e95ccb1c31af463a541f864e4a4ca0f83a6926f5eacc1d85f5126d637e61197cf168d637618f8b46926f316429385b10eb25bd4914955708ce24dabb3c5270e7a1604bb38c76b1b71bb425792feb1b32374c0bc4b3302d5126a248c7ca5774aec4a858d781ba635612e9336b1831ab415f54498a8e51242e598c118b216c43ec9214aa3b54743cd51d58a8e172c3ec8c590b624752a24d8b5289124ae32f892ab1a749241ec57db8c565f6a9a6c3fb04f61b349a65449b182319c63f8755289230dac68c58111b54f8e9f193aeacc71694b3185aab19f0a041ec4d658cce3592c66d8c32de916063ac85b10a4e232c47a8581288e494a49bc65b126e1602c65c3fb2a0d630621a98c0b1930c7ca4c959cb183630cc6052afa55e52ea49bc93724a56306c6096f58e7a31e462c8c772dea30dac63c76d314d631635e890eb1871f7c9b258c18eda62fe3ef987ab17b23fcbff58bb831a5032c1cc2310dce60e2c5cc7730a76051430785a4b16f1834bd5571b81a25c6abecc3312fb162cec5995f0b16b0614c5658b3830a62cac38d6f70d5661c2c59c6ab315162c60ca98acb15f1dac39a58ad8c1e05f21acc3590e69629e3ef87ceb14b629c391989ea4b7063492d979f0f8e1eac3908723314962ae2fa94b0b15314ec30685f2b14f6294390989eb14b06341f886b70be1628e01e803b06e1628637995f18ed657c290fd21f0f6d627e3ee87aaa5db4bb4922589d91be4912c4dc6cb2e9962660ca976ab12f4e0c97a94ac8e371e2c38d531f881e4c7ac13c78f2492609ac4ac60528b5624e37592ceb12310c4bb4560d831a5832ad3d5a71279623e2189292b11b147c9c455d990f6576238dd5310e364e0c95e95d992a25762a98c6992a61622e0f381e301360322b81c1832e05622625185d4b10f16942d1853d08f5621605c81b0861f098418758838c5612ccbed53238f261bcc9915881831a528ac3fc4bb2ded61f63089864aab301e4aac56ed8eda10d4b76587b8c261f3ac3cc54b128561d63689874b0ef1d3c9ed5875881e1eb2c39c18d245961c6306932eb0df10d43b687ccaf3b184421781952f39609ec138920b0db1dac3098314b0d71844be054fb80e601b429094fab0d30ca4203842cb0cf0a0c98d5861826a6182c32c4352449618e21a8613244961861d49292b0bf077c3e381e0a9eb03e40a594f4b06316c4c18542baf0a50aac2ec4352599616e28285f92bee60fac2cc40f2df5615e17d820d05716156106891185062442be6d73109565f32216c42d27f9614e3778652b0a31d64a8d9252a97f1b4ca3994be88cb128c232526da4da5c22bf0d7e1027160ee3b586f33075613e2fa8884b09b184c3e958438b6e1cf4bea866730864e6438889350efd60ee309983ab09713ec2fc88d724896126217982eb08f05c408b81eb035561163b585a0b0871cf422893ed2fa949969329244b08310bc9b3583f8bf24ebac1ec6f3307710dc3e9536b8a524daac1cc46b0c9d60de21a81450c26079aa08d65b282160d605a81b4af67149cbd95833841a0da2c18c46b0b0114fe29394a68287050c29f8114a98718aca6148b5823a205445a582f8306528ac16d2f330571abc39a535988624d62979c32b25e560a62939766b04f1a6438b83d28fc31f843fd58258c761152a02c3292809608e39085f0b0430a34c0fc42b07dd60760aa8552b03712bc4875819908e08dac0bc6ed121d60560c29356b027139c32558118efe) (ReplayFast.packedGroup 6 0x559ac7bc8f531ed640e35584e2b2031d6c39e951cb1ef18a439d892331ed5f8639f9748845f1d6c1c283870f0608bc0a897e0875f0ec41d793368bbb1c542ee98fd8f1e09ec361890eb1f71414278551d86461e3c2fd85292a3948e62d99238b1ef56acaf1844b31d716b42b155e38e76578a653c5050a16329ac6ec0db266d623644585b70e7a1d6c191878f0ade17fc29385cb31ee4d8ac1cc4a30ad55f7ec1c8607311954c6225856a8e370fd438d956731ba54c4aecd7df16a14a7e17b929eaa630fd420f83230eb6576447a886b10c654bca9883ad0e7e5d241a8834f070e0e1412882351032551a11ac1fd046963862d9861eb1bb0fd4ab3871b31b960c62d2876f25415f7e2088ab8aacf1d6cab34121a9020482ab3c7392e69255e2fd939e8e3710544ab871b0e7e559a4abc71b0e7e0fd413d95e10dd2105459f471b87ea107c191875b2bb223d4431871b0a4a5f7c3a68957075a60c41a8495792ae1054ab3c4171525255e1fa827b2e7e578495e86e912ae559c9b198df986e17ec61a556787ea5cfc95e895726c617d43ad841f06461c6c2929566afbf0fd420f83230eb6576447a886b10c654bcc6f83ad2e920d441a797df0f060e1c1c2825103fa16ccc70891f104a08d64258841046a503c10c58e187ea54c413d95e10dba313ac6fc4152a622d02c18c783022e4c72befc3f50eb6107c191871b2bb223d443588632a620eb4ba483510f060e1c07c84970ae64e32a98d53107ea1cf4bef841f06463254c188c86b1bb09ecaf098d98dd23102c59c81d2c8d54c620a9530a4831804920553187ea54c420b83f5152609ecaf086e9167d628630085050c3d60e637486070f755f7e3ad9734af8b1ba430487ba962f1bac58b57358646107cb9a879d31fa6402bb2c76f0de2195258bc6e9162d552ebb283daa76718acaa593b2a99318a422897dea43f060406381e49d0b02cc0c081b0926f02cc25e84e082bf057c0a3488b91161ea45c848ff88963a023d4c8ff1d0a10bc49b8c670a5231fc3c597c5243e3a143ad88ff0e7a31d4314842b15f262cc4a894c9168e060c3d44937af8a24dc74257c59d0a23fcc7d842f18fd487e742921f081e60e290fce8511fe10bcc1c97c518ce31fc3ad88ff1d0a10ac57c98b312a214a43c6841b0e7a628461198dd243d6286be78b4731b25322c1cc7d91d0a10bc47f57c59d0a24dc74289e513c623fc3ec87c7031a488a742ce8507ea60e45f3832311fe106c39e8417082a2abc5a383ad2b6e21ec431834f042a31d2742ce85307231d431498eb17ce0c8c3c7875b0e7a4b7c61197c518ce14a49c1888911b623c492291430bea515463b57c59d0a60e463a92df184663ac3ad987118b216c4c7c8c789d0b63ac47f843715f231d4c1c8c790dc22f9c1408e8518ce14a4c7083230f1e1d6c39e86292eea573449784b12c22637a742d83931d631e447f87c717ce1e3c20d888b2f8a0fd420b8415155e2d1c1e08e852b6d5f16c508c2318ea5f1461b58398fbe63ac3ad88ff0e7a10dc57c983918ce31d463e852917ce0c8c3c7875b0e7a5262c1ccbe706461e3cc38861118b251542938c77307230da742ce8510f563ae5f38c7f320663ac1fa9531082a2d1ac75d90318fe31d431483230eb623fc20d873d31d6319cbba894f2c4231e2c75d8eb18f1640e63f98fb91fe1cf4c7d8c7cb2035cd4a2258ff8a52529ac7ec93d0d2a49a44a558fb88365ddc63c55d3a4d22492ad3c6f12ba55176a2e8952a94f529c343868f2b4e1e6ac7cc73d08a23a02c7bc9511dba4e0a92dc6bf0f121cf43cd9499128a250c9cc88f524b55f0e33397c2b1eb1b74b9d57a98dde1da4bd458f386463aaac36c3ef0d5a61b2bd9c73d2f653a163ad83ad1d09633634f98ccb1c71afc3cd58cd95a6138cc5fc4a10a4162f610a95aea93318a4a4c9460b167108cc4958a189765c8c39085eaaa630eb420f83230eaa1e3caec953130053b5e20f83230bd617c42fa81711dae1edac18d8e32c41604632f86c92cc55ede13d95e0a95b12bc37e944709e107ce4a1893d27064c64a5641f183e2015c0f957798c565de2bd1d3e925964b92bbcc66130a1058e0b18146aeef1b74a3157678502636aaf4c60d2bd154769b1989712a21a3c9c1525b8e7a199cc084eab84f60fecc65935b07a53a0633395dd2b5523fe75588ff1d0224de2eb83cb126e103c92d4e819d02547447f56f5851a52d620797789d03319c3ee88ff1d5652d4740840f2c993a0662c85b10a8e172c4458b910eb61cf418d8329168e0f041d68e812f1159360c183eca96b31e447f8eab11162e444f289e30e7a1daca5a8b47075a5cccc1d8c772f462be247fc88b17222f9c19188ff18fe107c63c962131c631d2a2ec78f04f647629fcc4bb26054766257945ca2871cf49fc4ed7a4960f6a47fc88b17222f9c19188ff0bea221463b8ed718b260ecc598af918ce31e411897b731793b5e47f85f5110a31dc315888b17220c8c3c7964d30a123fe4458b9111fe319c76b861131425ccc57c8c7718f21074118866123b2450c1328244a3a708c4bff48ff8a52222c5c8832311fe4d9463b97b71192474c3e7876b2de9474e4458b910eb6184c62c9831186d23fe4458b9106461e3c7558c7923a6221463b862b2f6e198447f985127663164c1d8af8a3a7222c5c883230f1e)) (q (ReplayFast.packedGroup 6 0x1a1cace45ef8d4a06142f7454d8a9a29ac2a387a90b9616dc90a4a6b94d646c63cc87de94d7552c3d485b70a9a151c2e58a6b0a4e0dd41e08b43075a46c2102c205048d552e3d485b70a9a29ac293875b18c65f3c62f8c1f31f2316a535d4370a9a151c2e58ed30e7a29ac3ad878f064652649c189432acd4ece2e58ed294d750dc2a6873d0a8e1d6c191878f31ee172c5358c95294e321a535ca6b1da61cf43ad83230f1e248449793b294d71d6c191878f0e9e1054be7873d074a5554769869f12426144535892f0cb6552c08b978919060ea4bbc836906da623464058f7a86e153439e875b06461e3c62f94a718b550de2db888a899f50dc26758aba5ea246ac46d28d0e521952c42c049008a16123b2c76528c160ce3338cc0ae131144b8457c98cbe450cad493468ecb197c3b2547f80f251fa936c4af24d95c2627d9708abab1a943d755b98d7a505633395e32baa330292dc6db0cc256e22a6d8b50a993ff6474861e99f74d6c9d44cc18dbe141437e49db8db61bf23b2d415268d189e05c82b88a9b33043b2873d0eb60c8c4ef89db18da33ec3d485b70a9a31c435f925b2ace25144a18947186a241c47a87eb0dbe14149a387830c4e1c043398671076263722a6ccc10eca31a43d485b70e7a151c3ad83750cce63e47408c210a9a5f3c5a283c1075a3ff48d891b52eeb05a4b984cfb99821d943ad83230f521e3c39e8c6d0b6e529c63447658e7a1d6c294878f064633eca4c87992ace250c0f987650bea1ea43ef85f928aa30eaab3c79b1d131afc6414cfb8f521d6c39e852906461e3c7448c950fbe184cc1d9455160633ec6474e898b6e1d6c191878f1d12559aaf7caef05fa2a92ab3c5b72ace18a4612984b187156e6af79346aacf16dc294873d2eea4e0c49788db268e60fc61c954b8e7a53243338c289d130c8cbe78e88aa372d3457282fd152553ce1d68ae49d130dd41e085290e7a1d6c9d9892f125a5dd47448629075a2d229d9c75b0f060eb45a695e3169133ee33093b2998308bc6398cc119f54ea619193a89aef1f5c8e34cfb8f1e0c8c3ad822f0e7a14a464e9499191133061178c730f5214a42db873d045e1d6c191878f06ea3304a7983ad0f0624b41e08e8899831cf41d297cf0d7633ec9a38935125e241cbba86290d1e35dcadc8cc099f714a42db951b1982612c67d551b8e7a199ca648cc8a9e72e0c5c094a78c52546caf153ad8f0232243338c96a65303e4a79531d85020f4a928c6c1265148e60c2988491b31b7c28297c88e3731e42fd8c6c87b71a9491843538e9a627a117c22f083e1d6c96786e92c4230f2117c3db0e761c2439b8353045e254c38d878f2e462ac4612827b104a30e21edc3db045e1d3c38d87b1313d0f6e20f894f24920d4c191875b0e3625444a99399045e48e446c89550fd623d43d499010b6e1e0c1d68a93168a09ec1ed817124a22cf49208b3ea4731d343c7923931ee2ad4adb8b4ca4732ac4adb8b4891b32aa4adb8b40875f344c2d98d0886a708bc369871b0f5a1ec43ee422f929e1fa438d841f0eb60c8c1e5822f0e72559cc828353271e0ebc55498ff27d22ab446c8aa4875f1e3c1d78ab086a70d4c117873906461d6c20f923931fe312c3629907189148e64a787e92472518463452398e721d6c46c894f0fd24754a308c24a3ab1ce468cc94f0fd24fa246cc4bb294d0d4e11787390e36107c3ad83230f1e0d4caa58d1902620ebc61280b9036605c446c8c749a331d6c20f87392ace0fe45a486c5320e2d1a1a9c22f0e361d6c191878f06a61d4409883af18d214d4ad1856b094656cc0c285f0875f1ce436293ac86a708bcab383f9129e1fa4a308b48845f0d4c117988c871710fc22f435398fa0ebc1178c6313fe0e2c3a881310e361d6c2d991d507520db4643873306a50e2e117895111ea2d4439f923918f908be1178d19045e0ebcc808c52845f31f42a3822f075e14cc4ff931d190e0d4e2fd83230eb6107c4a8886b071625543f588f512a64e6438d873b06a54c762a3822f02621d44299875b263a47564a888f50f061cec643422f8f621f641d785fb0ade107c1ba83c123aa2d444a7924912a223d44358863083e1d6c191878f075a1cfcadb91b91d1a4e0c0ea852f0a6242740ba822e875f0ebc63e4d198f5234621d7d83318e2321c1d7988caec316cc68743af8f1e0c8c4a8873b0eb618a49c1852511ea1c6c91c83af2ec212ecc5552398eb6318c91c8b50b11b1ec43ec8c63311a314ab38c1c92ce147561ba83c123aa2d42c19d8b518e15d8639d93acae931b8c487539f8e2a4e7aaf3c5050e014d8e28586c10e013b5e36e86fc904b1ba48ec46418f2a18c4378859c875f1c6c3ad83230f1e14d4ad181310ea215ac251845f2d625d8476b85f50d1a4eb49b1438789f6579a1a9c131075260ccc8483af0b5a1904225949e845f1d6c1c583ad2e920e1c1c2878302a204e41288825103e204c08f8353006a08bc11a59098eb61dfc1d78782a94f107c19194a6b1571a3476b53ad8ea204c4314895312a24e6447a93830a4a522c2b585ad08964eb21d7c77d0c42187c06e8495075d529ea5385251dae17ac34698aaae2b5c540f653ad8c861e0c10693acb20f17eca58539182a24e421c5c047008a0e2ac0dc6cb3035552e36594b127d2529c2ec893d246649a4aa5590587f6) (q (ReplayFast.packedGroup 6 0x5d2c58049058bf257ea447c0fb10eb054cb6b44b5990a1d4425a8c4a8ceb250c47a894512061d5c39b87230e3a1934bdd8780896b595c3919927096a1d5444585b72ace320c35f95951286251c47a87eb268e628432d86752aae2eaa33acafb2cae12d437587550cea4b3c4a787e91d12565233ac4b50dd6222c2db96570eaa649c322833b0e6e106c2108423111e515c3d9944f12a2253c30f88f50fd24d1c3c1959504ba12540ac86bf0cea0edc4828874911f12d43aa96571116559c2fa8c6917d227ac4f3960a884b1094b7d836386c65f4224fc49f04d61a0a2c0c7370e3a50042c0868b12861e6a25ac88b19b212d44478c88b2431afcaca4cd9b24e336464444b59912649c25a8cd9b2521bbcc329920896b595cc938c890bea1bbc38e8613096a5654345940118b512d69ae85b7244e23a430f80dd28fa1cdc38e8943096a16042828cd8b253612464457d18e461c74be84557806600dc2ab488f8c2231a23f8c6210c3e056406e87f0896b14a44a1893d117e4c642a89389246a123428a84b5111d4ab69568810b24f649c4455921b2422fa2c93cc810e6e595c2db95f319052eae5d5854d17d2626463459258a9a2faac91c5930b9564862a68b92abe71d5c35f86612be5647e2539622b0c31cdc38e88cb11ea160cc308782b23b1ba430387b2b21712ccc8556578e9e321a58cc6df0dc22c62691cc6f0cce31a268fcd1f1a52197c6914d1d9a3a595ac8dcc4f1896199c62859198ea22f82c8bc6610cba35e2a1dc4fb095e50eac8ad2452b9252e2a2bc7430b6e1d54a2b52d7ad7e4b5c0cf83dab2271d3436897410ad606a427158ebb1d6187ac2bc6bf0cce5d8cc2b8704b22303bc18c54e5a9ca551ac87c4e92105643612e8d44b2171ba4a14590189f617f492e526f89f617f426285470b5e4844903926f11f9631e2ff875f266149560c29254a67f061499f58bd8bfa61ce28286bf0c3e24fc3cd57fd886a631ab60c4352d8155ae3aa87b2aacf17eca2d5417863a1d2c49053fb8f72489c4a753c78e161e6a423c821108e55aa99dc085017d3a36251803f009603949b8412182ae03ec0904a0b81d60c6249cd2d508a2571213fc0dd26ed09f63c693f10a56505a047c23517e6060c11a8bf3011e3274207958d0eb6322439d827d280a0fc4ab38b530e461ebc3698c97317a2aea13ec08f193a08d45f98c8906ea1a9c14383a5157608a41e0956716a60854886420fb0e624e2047ca0d141208d45f98375011e31cc10797fd0781083e11a8bf3011e31cc5068a092ffa559c3cc87d9236d023e621820f160a1bb49e38b53063a559c1ba83c1267630bc39c87890f32282c503823517e61d6c0c1827d18fe1f64a488e8d213a25140f988af303614c4297827f277e023cc84427da7f6310a107d3c716a60c74ab3933b185e1b2c6218739046a2fcc3ad990107ea102c3ce8abb1286218c1a7820f04fa4fee2fc8c7e84fb1b2c3ce89450f12282c50393fb03e6040438a852f321209f48ec86df192d6426008882f02ed640611a8bf3303f0a340c1981ea78f4cec6178c43046a2fcc20393c72f160ca425786cb0f122c14c808abb24f2600e3148c88a78f4cec6178739128a4fa299dd33b15761ce43c48799141a282411a8bf30fb252a44a193c718e651e4acc97fd07ea3b9c62a956730062d4a9e3d33b15761ce411a8bf318fe52a449e9319128a1e643ec86cd18861e241ba84b3307e246c62a8c65321246dc9e383c0a6772834504823517e6102ca3c8c730172310c3cc8c7f0fb217e490d818326764d9ac84c3a92906559ac80c1832819620e06c96a6a907101c09887512905614e29586032711527ebb1939528c14f1e19487972c0a324431593c7095a12ec93c8c73160a17e42f181712ed54f1e9738c730bf212cc2f1927902e25dac58253ad8896045c2b5519f8c064f1a67dd29b024923fe20a9314846b08bc11a99010e722c148cf88ff15761b341fd8cfb0f39467e20e822f16a65d343628c888ae703e43fa43898962243a11ac2c5045e0c8c2a6878f07961d6c1ba93ad32021e6439c87d7293e0f04ab399051d1a467c20c829716a6319464b96f31286218c43588f527060d3c1a897e10f0614b42b98157023e19cc1c482351031527ec808739045e0c8c2a6878f0eb6315464b86bf11fe2aec1fd879d128a250c9cc8c8911ea18a4ad595e32706112c2d68525293d23fec80822f192e153462a81310ea210446449853075223fc1b6585382621d4439c875b2b5e08341b888ff8e6623fa9d6d90130a6620c11799052ace1ce43ad93b1128623d49d6590587f22d4ac41c22f1911614e1178c893202614c29988ff845e1d6c3a8873911fe325ac3dc78d3105609624898248b3b1e542ce54a58bf65292be2c75f2f8952e63a394b8ae4f1dacc3d55d58e864fa2a5fc791297d4b563a392d4a9971b24a65410f821e5c9a49cc40f031a0fc439195d51271506639d9418a8cf1cfca3353458e464d12c80c22f193a08bc1ba87dd30a64c5420a9567078246da9d2c6c9299608549d258f9882e63de3699230b11b04ac19c58538a9a08bc62a48ff8262522c2b585ad11fd56a6364865f299656a4a0757798d8e5c229bed3a926fa474ab9cc6ab0bd5559e1d68b52aa971b4cb9c4a6b8ed2614a3d4c6672cb11a6646d88e127064af434c83d88d0f) (ReplayFast.packedGroup 6 0x1adc26d4c19983212d449d86c50f122eac32d83630c521d446508c55011e31cc5ce94612aae251449e8b052632310cbd88d6f19fe05c45f982752ed9328625a8bab0cbe0d8c6484c198e4249525edcc190a9a2f6a187c0e505c20c3a49dc3630e9e32722c0c751183a12d499e86c50dde2eac39b944b12766194c3185f527c61604650493b92764ddc5d5544b92762eac3778bdd184215343089865170d4ff62db95c5128622fc2ab89470fd623d44a293990d8a4d1c31e97630f0e1c443ad844f04aa154c3f880052b154dde5c3854d17b94cf63a78c2c92771d3c49d8c2ca5bb199c37082fd25b924ee1b18c2f096a4cf49bb842f110a17d4a30893d263224eca5d5377885e4dda2c2c585272b196c2338a6aa6ef6204610533d8ea2307249dc171294521c68a188ef10e12476c5c92b7093a24ea438c65f12390d8e438836317561d5425a874f111650dc3008c410d8a56544a188f52bc630f297dc42108462e12976c65f2bb54b4ebea93952ba92ed6211977690e30d8c4db860110e12c8e603822f1769276633397c68b530ea4a4d4363975616a425a875506c61ba4bdd87b2936f1d44624436386c621c63a88c308a7f0a9c06b82a4876319b43be861f0c42037428a4363975616a425a86c506c613143aa833b0e6e0ec429f98f10f661ba444594372b2a515c4a1944f0c3e23d406e87830efe0564336866f076e21c428a453f896a16a4362894f0fd256521d8c9b7175616a43aa84b50d8a0d8c2628737111650dcaca94572e6a250c49e94b1289e187c45f88cb11ea48cc06e8557268e1e0c3d9866d0cde0ec41be86e90a7e27649bb49b7975608bc2d4875528b61cdc25a86c506c61314391888b286e5654a2b9735128624f4a58944f0c3e22fc47a9233083603742ab93470f061ecc336866f07621ba49bb89df2bca26da212c7370e46109258bc7370e46624256ad319289526863148ad531422c8a2d4c74f17561d4462989a118c616a425a49a186c64fe43a78c710ea2314c5d5875518fa3104495d83f0a3f147cc8e4363975612d43a7875106c630b4629892b18e250dc9b5492b8e9e0d8c3a88c53096a2eacc5a8c630b5316c4b9a8c94884b4b341d494370f050d8e1b18bab096a1b1458b8755084a06542d496f10f660fd44a793070fd2268499e45a98dd21bacc95442597562c5c3aa84250b522e1caea893d24661ecc3748b888b531cdc25a8bab084a604c3aa8723125610c42d495d5128624f447a92332ed21ecc3748c3a8b5310c43918c272fa208f4a6b9229075216a409a84672d42307a495c425175612d436287550e6e4b4c577892b17b94b4e5d587552baa24f491993fd0f6510965d584b50d8a2c5c3aa87510e6e2e2c5f0842515e624ae21094b0884b2eac3aa87510e6e1c8c218892b189a5da411e892d0b5248cc62292e518610d8e3a88363183a311c97d8c3086c70d8c5d584b50d8a2c5c3aa87370e46604ca2d8b8f184231ac5f295d52962250c20d842111ea5da457b436397562c5c3aa84b507960d8cc09945b171e308463595d5084a24f4375959e86c72eac58b87550ea22e2c60e8c47084e4b4c49583630f661bac5794b1797561d441178b1717c252dc9768b17096a1d443918c1d188e5224969817126125dac57954b797564bb425a8b17045e1d443918be113aa0dd4c4c8195267a24f4919930915e54cf69d883f52eba4cf2976d6ed162f2eac3aa874f296e2c5c6168c7131b24bb258bd4b7175608bc3a78bf1296e2eac3aa84b50c521d3c3919899032a5d5c58b992d0f76254c3c58c2d16062ae4c948c40b25b108c58154b7975608bc3aa84b50e6e1c8c36294b7325a64bcc4c94b108462bbac97c22f17b964b636287372baa52c449e842324661ecc3748bdf32571c8cc4c8af0a96f1d54a2d86c5045e52c420d842317ca52dc57b592984ee2092c93d491193d62863649278b12b1d3c6205813a6965eee4a7974b8fd25182495d34b12562542212cbe5084a2bda9fec6e90dd62bc2495c8f5258e2eac25a87230e3a24acbdd940e86c71d4439193fd17160d8c62657358eaa63c4a8095e2addb1d443a78c52978b2c8caab8bc48f734b2c3dc55c58d8a5652a7bc5af29ed545e1fd9734a80310843dc46958f721edc34a9516a4db11449364d818c2260f26b7c281302d34162938d049ad714a422885549a0b16bc2a84cb988a25714a5c4bab8ea23144a008c6f187e5bb42fa87210bd62eacb768601097632e4b768bab0c0212d46828d811ad53416b76874f1ade1d3c5d586011a095bb63a796ed193135562d78d54addb12d464986bd2b2a2eac64986dd127a48cc3d9875f18c22eac64986dd127a48cc3d987610f725bb420d860f173251263a89448addb50046374d818d7a11446c095d4a7371af422884b1248a142c9cd551d8ec25472b6bc75f3129595e31483fb31fa25149d85401a80212d43628bab25f230fab05c6dd0f7134ee32e8d3aaacf1414aca893f24b950063a78c98a55f19748f24d81a5c65faa694d2af2b292eae5d58c9a93b719744ed4cff8f1218a4c0b894528c13366c0986fc975712d43a787510e6e1c743ef970d1756336467f8d291b0235ac2fc8e898a521b14afd4cd9896a1d3c3a887370d7a314464c8c7b187e2416294890497571f7c64c8c9328c225144818c6f0c225bb4a2a8b99191a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d643c1877f06f2161207ec2d70cda03f413f8bab096a0cec39b888b076217dc2fe8c348e9f17dc2fe8ba885af2eac13f888b0cda2eac07e875904fe16c416b84b50e9e1cdc38e87f11a021d446b087650bf21bbcc6847f18d7a505462047659a0260fc6b043b18a4e1d642d887890d8a5714a4c89451286251c9cc88bf119623d43f583b10aae62142c192532f1219bc1bc87f08ea335ec6958d008cdb0b5c30887212e720b5c308874f0e3a1f7c3e545158a9a2f7a07ec27f05ae2eac25a874f0e3a1454445866d0eca03f42a6875113422faa07ec4b5175609fc336851501fa0b5c3a7888b0eca2e544d0c613116b1f7ca2a47518c261d42336c51505ae1d3c38e86130cda1d4621798a68ceb4a2c122466d81fa09fc5d5874f06c518de333865f1915160621784048a2b0b5cc2480fd04fe10945d5444f889e2e5a212c42517c5113e2a68bec884b15345c6436397e215345cd40fd975609fc445842501fa2eac13f82d7096a0d8c22786c52b8a1d944a289070a2a184462b4515910a336cc198d4c889f10941b180fd05ae1d3c38e8d390c22629a1b1c36305ad0ec6227866d0c7903f613f82d7175612d407e85f50bf2109444283b128921d9466d4425886a0b5a07ec2d7086a2eac13f82d7096a1d3c39b842501fa1d5c28a8e8918c65ccc6474515884a09fc5d584b506761cdcc4a85b70a5222fc2a8844f0aa64daca30935d244e24f40a988e926324f84a5d80dd01f6047440b889d0a2a199c9fe442584fe12d446d8943307e57141d8c2d70e9e33841b1c613289103f613f878d17560b5c25a874f0e6e23d49a3865f06c603f4744983f096623742128d4f181a2c5cbfd89a081fb2eac39b827f0b6e23d43c184b5268e1e343148529270622fc2a980fd2bc60cec1d8827f17561d3c2128ce086c72eac39b827f0b6e23d43c184b5268e19bc32f865b0f1a18a42949383117e154c07e85510c6e113caf197ef0e9e0cec1b18c41076316dc294855302aa4dac91388e9116a0ec21b1c71d0e460ea41d0827f0f1a2eac2db837505ae12d4314874f06761cdc744983f11ba4c646b788e706c61604535859f1109160654087f086c72f146a7427f85ae2eac25a86290e9e1d4439b871d19fe5bb43c486c50b0251844a28943127a23d498c827f086a629c2fa861306c6269c6668d6f2bf62c6c3888b170ce9269e3a782d70e3a09fc21a98a70bea5bb425a8bab136e1604a3089430eb216cc295986086c72fecc298c0484ff33fc3a88be12dda12d45d5858128c22514362878905ae18a43a8827f0eb22c2213fd6ed096a2eac4db858128c2251c3f5893d2632250c47a88cb06c61b143c487510e6e2c742fb85b30a564fc4c2995f51596187c3108783310a4db4336866f134e09fa58ed6ed096a1604a3089450d8a1e2416b86290ea22c26622983b15e635bc6184acb928623d4465875b0b6614ac999878306f207ca33acd0d0cbe1b9433a458199fe1d445f08bab2dda12d436282d70c521d442c08c31188e61ac60e949110aa24f249dd7830fa5160616b87510e3a2bcc6c08c4686c75bb45d589b7096a199c3629461128a241c66087372bea0b5c1b18751307633321b1c75118921cdc3a884b5175633fcb768acb06c6199c36282d7163a51844a289432732240c48388f52b56276460386fd0a162c242c08cb1111a24ea58ecc19096a2eac58e96ec98331cdc3a884b5175633fcb768acb06c630645864c078dc22c3258ec6670daa104405c9461128a4e6448395ab2ec6615c225820d09f25ebc26f43638cce1b141b18cc1159b5d2c48b43638dbe199c36287890c52344c6038b1d09660d8c140965707861fe46578acd122e225405c86fd2ff256aa565d6ed175612d433386c50ea24b7464f86df195a2b2c4a2890719821bfc37e8b1d05fa13e4a3b8acc959712ecb768bab096a1b1416b87510e6e4ec41fd96f71892199c6608919112a23d4ad589d908965d7c5654cad8ea212d45d596ed25ba327c1b186670d8a1e2416b8caf161216046588cc105021d5c48a97db2b7212b42d996f719590d8e3628363122e1fa4a484c9fadda2eac25a86670d8a1d4464f84c5199e2c34c93850b0dc257aa64fc751193e2eac25a866705ae1d4439b84bb199e4bb448c88f513b25bdc66652ed975612d433396ed0d8a1d4458686e10dfe1bf417e84f928ee2b0296eccff32314b169ad93b0a52718a442a891506c534ae3ac846b0dca4bb267fd84905ad306696e8aa893b31d6496243638dbe276216bc75106c60b5c62a4bb387f62aea49dc7570dce192a42ac78f2ecd16ee2dd981d0f0d1d963ab87648c4f4b549cc89350b6e4d1c38893ee85af0d8c64b82d7096a24ec3628c1906c62eac44594372b2a25144a1890711ea3304af1875b17650b5e67f836318ca0d8c64b8145175650dc60c83630e6e1c74695894311ea1e1c1d4929305ae10c458242d79a56250c0a283630e3a4a4c2138bf3050230640a2871d2526106c39183a3045a215437084b5175624ec96994370d8a0d8c39b889511ea18fc3bf820d0e2630bc55d8d2b128a24f442b926905ae0f4c17d83f50c4d34ae25a95c5127533fe1b1874f193a1d3c25a8bab06c63064929892f0fd233fc35e959499ff51846c24c19975612d433383631276306466487511a561b14aea8945114a340cb84888a9943) (ReplayFast.packedGroup 6 0x2a8259dc6af0d621cc431a871f033254940d381a307e23a6c6f0992b28a6549c31a82291c8e0d2c54acb3b16d20fec54a592b8e5e18cc38f846308be128c2b341978d5e1a8431984e108c6117c03594570256065ac94c8072d513bbe31892a09cdf3bbc7378ed0b24f18ccb00c4a12c016496a5d87250e5e18c495085ab19c6335e66b938a9d7b3b2c2748ebc9bf737ecc9285750af237cac92ceb90afe37da4dbc04d021626dac8cc4ed09de3adac6cc8090151634624e847cb18b03fc09c4d699ad231eaa55c04b2955593e0a680ff2c9d62e63248beaad7305a4b5c4d698c6235a2c58c10325d10416025810499d318c43198ce8b1531ff4b3b45bf8b7e50dc2e158a581a20b44b4949b78c6a18cc01c89b6b14309841709300b133036c0f65895810e035c0545881925e1dfaae3c6c72b8d4cf60b7933cb0c3096caae585786960472bfcc6af0d420accbfc5833819a4ceaab7c6310c6655bac16c04704a21fbac15c1312ce96076398871f055e0db4b3a57fb85660c42bfcc4db2a4108ce127838104655fd60ac971581b65c541834e8b9d1639241a28e9ead431ac435096a0832f00ec0cb575780765d5abeec65f0cba324abedc04b009e0be2beac6ff25b62ea2be8c3831be15f26745837b1cbd5f1e318863504c2090a698cd311c355206092804909165202082c03b0c6a18cc04d8105005d5eee06797b1af3a02fabcfc08510b55e76403883103d958e66f78dfd0c9237ca698d6391c2d2f6e5ed8d30af0753e464b5773a8e61cc431a8633082a5f3ca948462aecf5d9c75b5763aec6388aa86d50d092e1254762550daa1a3b6abb6c48b09123b6abb3cecd0c92395abb1ce170c9238b2760cec11ddd5d5ea6b92a8ac2f18c431a96169d5b3ab431d8e3cae9739142a78dd0ae8b01fc2ea4ec19cc219247604eb584da5dea725ceef1d6a18ec72557399c4238b2b84c4b51935576e35887312bb5507ea65941f2b6d189e3a38626adef09bc60254b18c6a52c271dce411b26131c71d56f5993a5bb6c828bf2adc7532c44a894324995a8605882c0ad1b12ac602568583ae0e7ab2bce6d1c8e0a746d1560189ae117a23ec6310c66165c23e4e519c6618ec72855f1a6020e7aaf2c55f29f5576eb8583f0aa671c9439886310c6a0e8416f95329c43388470a41978346065c9e6559f8692562a606c6af0d4230320c8c6350c660642ab5c31f07f20d3aa96c31f11115496350871f034e1ebaa5dcc970fba52ea0c8c191269153ee25196f8a9f32c1417e8abaa9af067c09581a9279939be37d8e6ea993075c9e654bb8c623224648865d31d152de0c093cc855f18d415794b184ce0892a4cce2d2d0a3862a44ce470c763ac2a2bc6af0e5e1a84319871f0942128c270856708c551460049744a843042cb46464d8eae1cec32f94210c99512e3188678a8930d1c1a49114a80b51fc9fec4a70a41346e68d8c7aa78309dcc52537781aa4dce0a981ec9a37222c68d536d91163122930d27f24c1401e8038ff905a23d9a9aec4b10966306a99ec4a70ba94cce2539372a64f1afc97c50b7a16e3c6c14e90caa5fb222c63d52ed95ee0bf455652dda1ee482c30d921aa53f43dc90a861d24154a2e8c59125053a3d4a525c88b149549fe03793c1084e4c9c1319703079149ae3aa85fb0e7a50dc56a9600a4c34f04213932704c61dcc19793b7028a5c0c0c1965b2cba5dac1f99737052603240ef5257afb2495a8fdc6cb0e721984af593e89f5f481c7d784e923f5494e7d684ef23f1488e39c95f29e8b48348ff84e91f6914ee3b5853b14dd3ce61ce83389e571d5c9354d518dd255aa680c6ef0ed2603260bcb9b083a2c0a5e6c03d24fd2a167958f451e720e3c131823e9473494c60b8a3931622a145e68d510c1234025e6c40f031a17d4bcf4a85950a3612543c7572f912a165438a85041d29be02680510b5528e69298c97182e17d49968c170856109c0ca85f5179a253c3f48a3914da29bc9114a39832a17d43008a39146e488e91183f524c12f365e68601175e4c2458a4bcd964a4c245e65261a4c233b430498b11a8149869d8860119e9305e9298c1718021824c5a8c08a4a7494c2178beca4a72fb42fa932c92770654bce87290e6624ea4e8c9d113aa0202901c0852fe93a2627695349af70144b714d718d6e1a9ca7d4d618da61eba6abc7472991353e2fe84fb0a32480a6a6d8a90d5657c269cc4fb2415252e4a7924912a2218c4a9885127321b2413d831f07ee1d2410a94cb12960a941a7853f06aa190c248825b077522869b49752818705646a2406380c61fcc450880b018611ba695c6eb0f69344e21596f49a1b060c67fc6d3081a0a1ca7c87ae99d3126c23e4ccf8e1a1e722f9c795305617ca658c0fd0f2a14ec306876b305a62a2656d29f0359327e2949450983318a4c624c0d8166138a603c6290d8a4bf49d847ed8fda0f62602c6310cfd2fee20a989e978b4e64a6547b58f6a2f14386952c978b4b3c38387b49757107cb034ba98d7e1e7258ed8f90fbd2c5e35f974c96130cd414883f29597098ca854a81a60a0c424dbc095005d269e3ca97dc8fe350dc6b885af1aad1d9607e803d00760dba3a8c183280919b607e95a502525494930458599c633a225ac08f1739127e07e8071007a00ec037977287634a3432c849f0ca90b5ec928b9484ff)) (q (ReplayFast.packedGroup 6 0x1684026802f08be522c0cb81eb017a5d5c74245a19d62031425096f90e5e1c7c2b3948b0c66117cc93803f0d6218d42d080bd152a08a49dc94d72a552a560cb86311d62128476f927108c6114cb2299271b463ac4c938e7b032e033c31984a108be131404296e70ffe1fec3f988071c0e0b1405f45a19d62031425096f90e5e1c7c2b3812b025e3ac4c9384a10c623b7c93884631b46370c0cb80d5006218c475884a11dbe49c4b22863308be1314c93803f0c6a012c073802f0102020c12485a0926f036c06a8d968b43114c3f787fd0156368a231d76d1d72125c75f445382b605346fb40c5832e3ac4b20950d1c12345c2d08dd7018a114c6e08db31a2a38da229c1971d62382468b85a11d42114c01f872f0d4218d43198e030292056c6ef814d1c5e3b147228df7020601340178b3b126e12642318eb92916535c2748e972bb62b0c54a82151541380e06281971d62382468b85a11bae5434b20803f1cea487c9d08257009e2ffc701521f9d62382468b921f0086065cb208d44a43f00d45a58e7b033a380a062c1970b42375c7588e091a2e5434b208dc51db63924021815b006a07bc4188835100e1fcc9d08e07009e0b1459d80c50932551271bc15b006a38da750c03f0d5e18cca29846308be64ac035812b29ae5a8497445a1832e59042d08c7a9d1701240238e528b43065c2298eb100962cecb2085a126d938bebb983c89c1f4bf462445a18e5e522cb2d44539d62382468b85a108a5382603f80691675345e357872f0c6a18cc112822728a6522c2314453832e375c69f950d2c823ac42298dc51b7236cc12e80351a8a345602480411b76126459d44539a2a065c6eb8d3f2a1a590475886af0d4218cc0218e751a2e3a1c7458e0f1c26380c12e8035068a4cd470488d50352114c2708e2e9d1754340cb8d3f1bae3454b208e871a2e010c0cf819d1d1639ecc864d3f82b605647414d17808634540cb8dd70e3e5434b208eb1007e1abc35886a10c6639d469f819f033a1ebc160945709c2117c03584992e1639ec68b8a952a8a38de12b8d44952b1a8438f87af152a3a6a68bce411c7a345c71b4e7b806a00c46c94e758086065c75886311cea07bc1628831106e201c9508e07266a00d472096a91c79381e1249301274134fe0218e131c0e380c12e80351a8934560cb8dd72c823ac4357872f0d4218d438f992b0ace377c27094532df2586c035807f044a34541628dc31cea39ec70887310e3e0dbc3508eb1325624dc01f92e901ee1abca2984e1032e375cb8581a10f5e5b14b0c8d3e9cf738d40d096489ceb4e04b494dd781ba5a1a68ac6af1d6264aca29872f0e3e159cb7c807f1a2a065a69fcdab1bb2375c6ee8d1789d22a5268ac635044a4c049d08b4b2cd2377ca8696412dd23b1a41cc4e910712d2e01980351ba116860cb85a11dca1c7c39785672c8218c45a58c7b198b345c32f8d149697590497e45a19d623bbc0cb96410d5e1a8431981050b42118c27094530352515c9548d691c263b346fe8d3d26fd16860828eb100962cec03f8eef032e1c9439787310c6218d42a3948b0b422d2c120824305da0e82661cbd30cba2f425a5d641198637ec69e8cc503ba2d2a69ecedb2d1e3afa5a5c6311c9a34f469f83ad1695393672697d11ce934fe3188c8d1a7b5424b1c857b06fa3a82662c7250e620e8c5cc93b7198a1df473d857b1be1331676296991bed330e392872f0b4e54349a4863118f634f432f8d3e8b43065c0f5804b0c6618d4758803f025600bc59d807f00fa3bbc0ec85a0980b3014bee8c24980b18c46618cc50cce32f22d0c7250e5e1cc42d0814703ae487caf84b3b807e1cbc35086330e3e5be422f8567126e04ac97441979d622cec7148197180a069438f86a10f5e1f7aa2bc72f0e6218d438f948b06d65be403f8224980b585c01f872f0e3e159cb7c8c0528ad5f0e049809b0365585e01f80e309465794c9586af0d42301429084e0a76f383c709877d1c0d4d2676d8e13269237f20cbc1971b854e461be9540a69303fc9c84eed8942039c2904ebd85c6599a717c54708c52cee0cb8b3b1c5d301631a86331809364695085aa980b012c049802f0e5e1cc40df81b902292cee7588dc700961aa401f872517fe071c0df93490f96649477641979d622cec6028eb11b225be425086312542646475e863300d6118c05e8eb1032e00fc9db53d38d7a5f0a9dbc7250e5e1cc4395871f17fe070c9e9811501664ba26c8ceb1017a36440cb872f0e3e159c31892a132323af401f86af0d4218cc251845f09c206649db55459d9a13a475f53b78e5e1cc435781c3022a1a84270816d0c6a18cc49b9453034e00bca94863500d2089c392873103924edc1df8e35131152de2d585d2a7170e04aa04e7382964ca2715c6012715364675884a119f303c42904c058c624a8471184e909de389471586330942117c26299271b225b9c3ff88152df2151c6028dcf035a551c0e78dea980b649c6c880cd00621284b7c803f0c6a57940988e27091233e46f595450492089c70a8c0504ae38b267cc12b017a0134a5b92e897ff05fc7394ac399f22b0c1fd8bfeaa4f2004b734b3b9d622ceca9341978346065aa93cec70c66128422f84c52a6a549a2b9c14b0ae5549ec938da296d30e54b0b4b3b9c523ac405e84f91676065a550cac707f2) (q (ReplayFast.packedGroup 6 0xb7c1ba845716d236e422a877d19ee11ac0a28d4a88af37046dd81eb008236b422b8dab2c4e077a219c0cf00a6065cab78dbb0082017423e8dc50c6a53f46d9863b019636d4324845504da18d4a7e86a90d621cc438f8dc711e63ad418b950b28e60be421987d688ab37046e286311b7208de3be8d72832f033c029956f1b76010402e847d1b8a18d4a7e8db30c7600e40658631094e08dc6d681971b6a192453c93712a6636e41c08bce846f129c02080cf00a655bc6dd843b00ba11f46e2863529fa36cc31d8039019601340b29371010236e41308db50c9208dc4499825098a58b211bc1fd00b60164425884111ca08dcb4b83ad0ced065e02797c726e254ca029c19700a5086e1a59328832f012c01c809302fe4ba209fc04108963ab43248e5080a7012c01c809325d20174c50847d0c6a53f402980cb0e4a1cc4318819701920b1417189270b4255bc22a81d9027e086cc1e8e331c7a38e4a5d864917d6107c5ca445581ee0104357872f0c6237a46f68def1be658e40fe843b2b0a2fac2f885131089086e02085a10c76024c06580c900ba012c01c92e931421c9439787310c621c7c06281d9028217ccc1e8ce92976086c6f18dd3101e376210dc0930e4a032c064983d29761cc438f872f0be6010431d82c5009600e497480f7314218c410d834b08aa3a747278e93101f4de43248d5c88ab010431d80933142016c06582b30176131422a88931096396c75d81fd2b091156020845508763aea10dc05700b204744088817105220fcb4b821b1c0a3974005937902f1168602e80930196032417182c5032e012c01c92e901ee628423e863529fa015c02c8dfd1cbe392475480c51bca168408e8811102e210c41f96e529fe5f2414b8eb48b43379431a94fd1c920d2cb1b88f31d3d144e02080370c6207f431d87e302ea357223ec4a92ded092e21d846c832f18d402e94fd0126012c01c92e901ee0174c50805700b2032c7238e5b03fa032416282e31d4e0e0c079c849026d017606d8e6c80833ac40cb804100ba24dcc9380f280bb065c2d0815303da20cc758805d29f6151c2d0819710265ab4af2992b098a07dcaa38da31c2226dc6fc41f78ffa204ca2880aa81e701040cb80dd01b6399a02fc0db03ed01063508eb100ba5794c9586af0082138407984a30a410106758805d2bca378402f804103423ac402e94fb0a8e065c1258d3f0c36370c7088ee32d5a58f440899291d75092e0cb8153008206840758eb1324e0174a7d85470946579401f872f0e62012c04998a125d203dc08a816508fa02047458ebb049209bc12587f5090e122c766424b832e054c758805d29f6151c025803f01264ba407b811f103221cc746863529fa649c06e8d151c820d2473f405f9d62649c0cb805f01ba3b1a02fc04103423ac4c93805d2bca64ac2628197107237746e6824b1b5626544078807117220c40f7805f0a263bbc2748dd8932b3ac402e95e50c625aa49508dd8849718d4a7e8eb100ba579441c8dd1324e377402081a11696128c0cb803f0e5e1cc4025809331423a349748dd31baa0454023824b02b211f46ec84872b0120e6758805d29f6151c0cb803f1072012c04992e901ee5a5241cc041034203ac31a94fd1d62649c02e94fb0a8e128c0cb803f10724dc46ef8995154237a431a94fd1d620174af280eb007e128c9b8804103425924c938e0d0e621c7c1b7863102ca11f4040826f04c238147058e1309d22d92550c0fb2d2926560cb81531d620174a7d8547094636e46d78dbf1b6636b412a847d1b76012424384629073065c0a98eb100ba53ec2a3804d00a22654b678eb100ba5794c9584c5032e37cc6d6848710710106075863529fa3ac4c93805d094600fc2d08aa11d1a01049b84ddf832e054c758805d29f6151cb614995832e375c758805d29f6151cb678df4808301440278041009a065c6eb81531d620174af2871f0e620dc43188ebb1bbe390474a8df506964ca44ca846b131d377e758805d29f6151c2438e471bf2396c12585729543065c2d081531d620174af2863529fa2d2ca7d85471c6a049440b881910e62a8468a8d3f0c36391c7438ee304aa58f475d80491b2f121c99a4d3f9d62649c7634d1789164cd268aceb1324e065c02c80dd1bae39fcc5083b71cae0dec59dcebd1d492a86758805d29f6151c2d0819702a618d4a7e95e51c6a0494409883303e12a56bf881248b433ac402e95e51bc1118e07d87f4818b0134c5840bd8e92598a02ed44b032e3ac401f87250e5e1cc438f80c50942649cb7c8567025e04ac2d0804d017a2a8402e80cb01b603540408d891b2e6284136968480bb3ac401f80c5324e1cbc38f84a12df2159c097812b0b422a841ba86330c6a0134017808308be13140cb863108c601740ad8d3f1b420d941ca92a10156391472c95090ffe07f4c0c44639d6200fc06299270e5e1c7c25096f90ace04bc09585a115420134a458a9517fe18cc31a8eb1007e013401780830942117c262872f0e3e5be42b39927032e18c49e680e725420204231824903b234541b98e7b1676012475d4d158e4a1cc41cf83651cf63a2c59dc7ef0fe61ff441a80ab03de368430c8da495430134b368147279a0764b824a95809a3ac425096f90256649c01f966d299102f675880c509425be4397871f0ace04ac3198635007e) (ReplayFast.packedGroup 6 0x583c10c8a290c0a061451642198c02182452a41f180a2013c02685f50ee616ac3998431074d06ae24c838a8313063c19b976a827700c40219652824f4aa42ad85610e690416bdc94ca80b71b1cb0440579bf204ec0298057034638a202bc13b00a6015c0cc8e2880af015c0298e2880af1cbc398811500b604ec02b8041089618d438f816d034e15ac08280d301a23b1c25385cd0ade39b4a7e8de11d36086c7234105827e370a02dc1891b861cc409d8127031206ac0f881a70e5e1abc2f8871f0c6a53f493a952501a63b1c76a8635027653f4397804108961c7c2b480a7020a33a423e8de10082112c2a7805b1d7e3a4c71e8ead2cdd016e07c857b00b507c602980570082389c6e78db10a9e03e4069811f1c4a20440828ce9103a59f471141ab8c6a53f4397804108961c7c2b480530e6206640d08e271b9e38546d88e1d06e2153c1a580d316da389423e9738831304ec01c872f0e62012c09f8bff0229049e397804108961c7c2b4813b014e014c39886a1024e38647138dcf01a2037c07c8db11c4a55bc09f81051c4604540c4857b03421ebc02d412782761abc3978731033254942f88115027e06ac0f88dc10af6049a0f8c56f01a603447338e6b19d215ec73141ab8356049c0688e6c824f36dc6dd81272ce506ae397804108961c7c2b4813b014e1c9423385a71cda03446d580f91b82037c02d413f807218d431994aa80b7015c02d80410a9e206c68585c11a1e3424363873b0f364b8cc03413b9b46035c73682a9043204146748da3019a014c0658041089618c423e813f02760dd4be382371bd636c47138e2d1c2e5d8c71183830af6387c6a38e2103a20abc1b281aa8277368c066813b3142370a09dc13f055211f410c810519d2368c066805300ae016c02c80cb008207c411b8e271c2e5d8c711843b0af611c409d889f001e5a6a11bc16b046e5e44b3f8dc6846f09b439286a90d623ad418b94732ce260f43ed41f1855211f410c810519d2368c06680530e4a1cc43188deb1b5a58e40e283a7038e37ec5df413f855211f410c810519d2368c06680530c6254ccbe381f1046e04fc6fb8dfd1be258e41f842378866386a09fd5332f8e11f438f810519d21a8411b83eb027e3a3c3ef81a50f5d04fe3188bd117a62f0c09f8d3c886718c47138e2d2ec60fc63be8bd2846f52c4a3995332f8e11f40828ce90c621f7c7478bd3178654242bd8dfb038e36ea0f8d5332f8e11f40828ce91a6211540f894b128e61f7c6ff83811cc107c631883f11bee37f4b1c81f1046d0fc621983f088ab54ccbe38db9038a3932219c04108960e047298e5f1ca215ec3be8d4a820b1c9439781050b4d0fc674183811cb10fae397804108961c7c2b4863108665d2c1f8950907d63b6a219c7310e3e0dbc3188bb717722ccc09f963687e301042a794371b962f0a154c2191b46035c06680d900a638946df8e673142395c7628df50e4a1cbc39881c51d4a0e9c0e383831d9616942bc8b8c843308646d180d901ae399c0668dbf3142014c71280cb0e4a1cc4154807f09561274766976707e207141d396da87e3368c06c80d71cce03346df98a11cae37d4020844b0d5e1a8426f86311cfe54cc1c08bcf174218ec2288e3b177259d4098981c8553628472b804b02da37d402086310c6611ec1549371010239fca99826704de0e047208ecd2ece0fae31d8bce85533adc6fa87250d521cbc35887310e3e004c0649671307a06e476585ab297617cc2bf8e2b1449086606593fc83e30104225863b1ca239e41c08dec832f1abc35084e2824f33a4082c49b1dbd017624e847a80a7016c065804101aa033c02e80531b3e362423e98a11b4e3654ab78d9d087619240938d8d020a363c07f819708e2209cb234197aade36742bd93fd1b410416020956f1b3a10ec08281d31b1636942bf9551123d049e06a805300ba367c23e8da7019e3624c508d952ade36743248197009650840934197808218c401e819714ed049e02980d500ba033c6c498a11b2a367c23e8da72ade367432486b10e6218c46c781271b320fc45f583cf03ae366a0cbc63b1b25049e02980d500ba033c6c498a11b2a367c23e8da72ade367432480410c620abc6c9863b1901014e02e80dd00ae032c020844b0c6218d401c94fd00a6375cbfc8e410096024cc508e9525d2395c07b81970c763b341f581f11c1a049c06281d7043237747528819069621cc94e82a903b239fcba38ed883e318d4a7e8e410082112c35786a12c4e3774b3d829709b602ea093c0dd00a637d402e80410c6a53f472081970c763b341378dd7009600e404992e901961cbc39881150866207441881f1024e0204255964088670374029805d1bae012c01c809325d203dcc508e5700ae04dc1c18b3a87d7037402980410c6a0174a7e8e411bae628472b804b0072024c97480f708965fe402b80cb107620fc40b82191bea10cc75282e30191086674a803908a9065e06e863500ba53f40298e411bae628472b804b0072024c97480f70082112cbfc8e9500ae1ac439881971d4a0fac10c883b107e205c2198df508ab0314c2b8ddc8867015c1c1957e843307f402c80cb0e3e5a5c10c829707fa0fdc05d97231829065e02e80531d7a375a029c63500ba53f406780410c6211f40298dc51b6618ecab78dbb032e3704219804f2f8e)))) (q (q (ReplayFast.packedGroup 6 0x5e2493f89d692c71084a63493783e225ba493c0fd274d224e9988871a596638a2b9c4ef2a6915a60a2839c8a97254c4838ed68a9308542fd9914893f1d84a8b447d8dba1bfa1f8c9072efe1c021e2c7e9124d0abe022857284371d049f441f191260f142b4821b13f201bc036807100e60fc40f88871302624f49198d51055e196caab8a32855f15a410d89f900e201bc036807307e207c43aa8871127a48cc3db841b128623d44a29399078a1ce4c098629055e0a5c3cc878b2fca1e043bf83a90a924e0c18d97690eca258a1f8c21b055e15a44fc83f108fa127c4cd98cb127a48cc4d288b91495127e23e83c5055e086c4fc899312fe49344a293992996199c4d5447d8ad227e41178937043627e42b48755078a18a43c582af130a49341fe83ad063a61e21e2c2af0ad2086c4fc87390eaa0fc43c5806f007e01c424f8967128623d423e83c5149a26a44c883ad07fa1e0c43183ad063a152c1a8854f1ced11f624f89f907e2264c23e8a4c92cf086c15786cd13f21ce43ce83f51036086c1578927a49a261224fc871127a48cc24f487184360abc36689f90e721e741fa96fb046e21c224fc07100de01b403981f10ad2249c4fc42af92ba27cc1418569043627e439c8039007a1b7435f82af057a59e417d83f51752251448386ff0cce279a157c893043627e436a89e725a62702154c6dd0d7e57fa10dca0104360aa44ae421b9402086c4e0896713ba1b442b4821b13ce27e43aa849f0e921b2431483f1007200fc157827b063e138c256878b00de01b4038807313a2272429486e92b990abe10d89e713f2127c4c0807100de0cec1e4821507e201b403982af13a126064ca89b0893f127c50e97cf132d259e3688039007e491a24fc49f1036261224fc9c1093e5f3c2078980893f0fc4037806d00e201cc4c289d10ad2263424f87650752259a4c6c22f064e267a4b3c73b0ad21d54037806d00e201cc0f894370f0624b491989279aa22722157c06f007600f403985d5286e3f6c88983472215086e50089e713f2224c228807100de0abc1e3806d133e153410d82970632249c1d68985126f264c4d84927807200f401f91071e6e0a748ae421b8ad2114401c803d0a9a086c36e979712ba0bec14186d30579086e4de821b12c9224e1f8840c855f0fc420683f100de00fc03982a9055e1754449943723d211444f34893807a00fc53e8967132e114410a911e90e349343ce83fb1301212e258942887e315a428989e7124e1d541f88a151096196c44988b9141d212e28983f113ce249c2b4875500de01b40388073109607c4aab8a190cbe26b2425c51307e2249c4f38569134608bc4da89931316212c50f86c50e761e6c4a188f52c22286a1f8c84b07e1146e02293f487e3279c49389bb0cce278c289806d00e6146c43883f1133224da1f8c65f0cb615a4037803d00e226344cc896914fe28f410a955709f60f141f891089333199c2b49491127a48cc45c8a36931b26344cc91d5117126ee28985690f6201b403880730d06148c3ee89b7807200fc7ae91f1098e483a4c9c329093d258e53f89632dc6264a4d6d34b11271cec01d803f12a223d444949a7a482493c6a84995881e280249bc2a91505249e2b487b10a26279c63d884b143a01b401e803f00e201cc64986830a461f54285935f241d1c46388933091e7142caf548e58bf663c245cc6011aa1227e30086e92bfd224e3bf85ad0ac9144e039806d0a2521c607e883a909701bc01d803f00e61d342b295ad0ad520ee037803b007e01cc41d939c90931d342b548418c524e122b4c5691082282241dc533107521162d987590f052106037803b007e01ccc1d883b8ba6159241cc52b2b81209e35f87a0903708dcbae480f8e6615aa33fc71d0e4e15aa33bd0b121de18ec86d45a18d7e16822f9c6d50579173685990f48ad315a44fc45a18bfa559a2b4c9f3081a222c03880730d06103403780730baa16dc4f38667242511f64d4854d1375115e3ab8661268d1036039806f00e201b44e8421b881a086a219c7392be90fc64d68999075a2a221f5c085019a636499d41f183e20204219847d0bea07c4040801908620fac0a28569256e11ec318955706ca5aea1f5c43307d607c404085f52f560fc422b85f50b4255a451145a18bea1824ab48a46886707c404085f52f5628fc2d0843314bd16860f880810bea5eac51f8a710bf262d4533447d88fa298c3008a2a8af31d1c9f745698ee60e841ce8733047a115623d85aa87d7151c1f585f508a9144e290803f0072137223ec5fb0c0e28ba22ac5d50ee605142d298870e665fa21f5c1f1010217d4bd583eb08aa17d4bd5847d1421126ea6583f7274511f62fa83f12f82294a238c2830631115622a86091391115e529860914550fc622b860507e1115e52f860714490fae0f8808107d6115c52b845114b2295c51284c5007e147433e8a5b09fa4aba22bc5f52f5607c404083eb08ae182451884511466151c01f84710aea174451d867f0cbe47aa238c8711475115e52f8455947e10ce2fe8a7087e3180c51f43eb80325d4a1c5d4372be50d963b980fd064e269a157c415046d0aa620b821a846f03f419398a284370a0c369967883e317d4bd581f1148601442fa97ab03e2013c21892c914c217f453a4219809e012c35b86ab05f107c62fa81f10862) (ReplayFast.packedGroup 6 0x55c23eac0d52da11d96246849523c1166e0b2858d0ba513ce35e87590b665052231c7590b66578a214c6df120e22bc27e94ac870b23d4435875b075a5f841c2865b2f51103616882cf22810efe7c98f89059a3e821c7c50b27e217dc98c88e731c10d361fb827b063e08543a486c9128a250c49e939910a2218c9349243054a14fcab5835507b2124412c82c982aa118a15fd4ff26ea5c6a11fc03529d908de07e832d06e107c6a1b92fd0b5e302a09cc151027101ce28584fd17f901c6369806f85720afc100822680db06940cf81de807f0df4b41403d8e864fdcbbe4039802604c407e836d2b4a1ccc9a24015806e131c24694268027005400981f112de26c401e876506360c9c01c841d133d00f611b8a090f2627e4009881b01fa01bc0388073078e0d5c01e87130eae1d6401c89ef13ae106c31894330dde166c912403d8026206c1fa803f13ce1d04362879d128623d4009881b06ae0ea44fc8237141200fc4f3874101fa01bc036807100e6278ca07878313de50dc2d9927713a214cc4eb40398026206c1fa8015136207c44b78281007e279c96283d2802b249c009c0151402004c4e0803912ba07c44b78985132227ca01cc1f100da01c418b8039007a1b546b882bc80773e548ba82d52265005e7db91dd05aa4562009c9c9126e08fc00984fd13e5004e03681f100e20b241898073098a147400980c9130a00e401d82fd09e60a7400b8ef480771b3c13b806d03e201c416483130dda12bc03984c50a3a261400a803b007a39a47f890ff1cca0d341a583c323b2245c4a287010f3a2a0a11fc2c9002a259411f8968802f07c401d8039002e00f477e8f211e5e0d2416882cf15090b261c782c909f629b2164c015071e2a0c36589850e8a1e24376806d00e6131428e840d002607c4064806f007601c427987d51ec636f41a493e91f32251449e981b10aa0c5c1df89bd1f2210a41648f9e8fab0e3c00a8a830d9626143a2878900da01cc262851d0faa0b44169883b31b624f49f4483b83e201b403883171cc91f5600a8a830d9610344c2974d308226f2279c01515061b2c4c287450f121bb40368073098a1474206801303e2032401e8e3f1f024fa44a2893d3036215416989bd085e44621c7c23f007d0b1e36082d105a64944c6d8914847f1b044c287890e8a1e6c27e86c10dda12bc0368073098a1474206801303e203244c2801700e2251449e88af120e1c0437e865b047e13cc6de846731b629ac16382411f0d08fe27e86c103e200ec00b803d00e20b4416582cf31b639547518ddb1c7e08fc1c783491cf9104e3a298e285430d24857403f802a280200cd16f1e6a0a848824015802a07c40368039007a01c440d8317057201c4039868303e225bc4f3898512ba27e44f986670825005620a803f002e01c40f8801904821f54206801510761e9c34f986290771034038806f07921c8cc2e4015881a1db4038806f0792005441d87a70e460e8cac9839e907710343b6869f086a1f3201fc0730f4620ec00c806d007200fc29084dd12b100663ea840d003201cca198479081a259e377986292c71af494947d5881a07c400b807100e608fc3ea86832f691f561fa84170fa92566037806d00e201cc4fc89e713de278c4e88a8713811f564fc89e70c6e07c44b789e7130a25749e089f28a271d24a5e441383e201b401e8071052e0bf410a83132205103611b8a08880b5de4959983e878b12cc961983e846f27e43aa840512a6241c0f8806d00e20c5c11b89370dd600f44f989e70d7a199c37f82fd12ba0f14bd692eb130a26c41fa83f0880b24dc9849893133e27cc21089b124fe275cc6389e287e30c7ca974237846e28021e2c1f100da01c420983172f5908de49b83f10a260f142038236878b10144f986dd081a0bf435f8039007e137427c8701078a245a206c4050a2610344ae451387e2144c4c6897e893f0fe44c543f18a2626344f987d512b2127c9a682fd07e2266a24fc9590faa144c4c681f112da127c4b549598faa144c202898d03e200fc4b1897512da25ac4ac83230ec2107cc7f975f12f1258e4cf8513131a27cc36e8039007a108c1f8973b05f60fd415c895c8fab1014206895d13e624dc17e899f07e310144f986bf0dba00e401f930907e2254a206c1f100da00e401e80710daa0a1c18b82bc880b24dc4b18423133e264c3ea832f0a26258c206841b046e1d942028966932727cc3ea893712c60cbc20d94d5130a25744c8d75113cd258e28989f3131a27044b18a511a3258824b1c9c112c61f544f995d5127a48ccb1092d10ebe49fc52e498d8e721d0c52847d583e225bc28989f30faa26344dc899b0e862ed24c6c42112c7144c037806d00e201cc4e889f30dba1d0ca31899e8fab27cc35f898d0faa10844c847d58faa144c4dc95d5127a49a44b1898d93e61afc11b83f51362262e210898c8fab27cc35f89b508422634ba683f5046e262a289c9f30f321ec4037806d00e201cc28984c50a461f5434189b7132a264c63d49958a16482a289c513142a00ec01f85650b5a27cc50e8755142e56e450749938cce29a24c0c75f13012646ba68984931b0a0469547b587f61ed24c0c5ff0f65258e4d88963130925fe0f889f912de26c43aa934d08422574c49894f2492531c4c28411046d259e1fa83a913f22574a83894311ea)) (q (ReplayFast.packedGroup 6 0x2fd60398bf9182501ce0398bf70a0a2fd26d2d09921521bec8564da1a2220a747a0484b8dba212a6cfcfad30663d4a6cec6a70d3e5f6a6cdc037006a00c478f4d9985a20faa6cbc65d283d356e1c093f48b0b338c66b85851ab52a6e18e8a9a9b2b03f419484092dfd364e345870b0bbd363e306894e9b1b12fc260802e9b170cac1124d8984121ae26bdc5f713b21becc704d718c2255a26b7c6a5030a5b3256ec65b0cc2555c56e493f8c4624fc3d04d6b8e6a158c22580409a9f1974a6545718eb24b1c47a94c30c9615c43bf418f866e063c1f647818e76225447a863f0f0208341d4836a9a7f49949f04d3d875a1d6c3c14d318dc24bfa695c52909621144a5c99151a3223e430b88a70991346622893ed29711eae3d587ad0e4653ba68ad7dd2b625682135c26b04e20dba685c6cb2b7e4fc2438c871318d33de18f8840998f331c6748a51030202c40d94ce9b072159a663ca85306a0202658c29b068a2a4a221c44308c1327e06a964e959b03ecacf497f92fe5aaa4d3c0cd2ced268e01880d7266922a63aa85fb0f65189e30089a68c1b0fe44d1410595e2041457b8af909e662d457a4105820a327c57c410595f204145818af1159a2362082caf915e223640828915160a48ccc78410595f2199c2798af5020a2bcc3138cb115de61fc57b410595f21b7c28293d3089613cc57a874d0a66158c2b585ad020a2bdc30692d6820b32c45798af9020a1f7c3a68af109661b7c28288d909e656e49e9891515ea1d5c22588a90a662bf42788563286a119ca1941058e760414581987315e132c66588af8820b331c57786670d7a1e3457884b30dbe61dc57292df0c5261d420b8aed151e09ec0824cc795f2142c2629408997313f45784cb1993e2bc4c1f85052bed327e2fc8af0932703743c1877f1326519260ac6930d1e6392423d2fb15d6107c5764805ada6131c402417981fe05e2079cc2905fa2bba05fcc070bf66272005c24d108e202c05f8009001603ca605c42129e11eee3b08c0711be17ec3c585290bbe1a4c34b87bb282e253a603c5fb12aa536c9898c3e97ff10545a64bfd97a231dc2fa8bfe97a317d45e88bfd17ff1bbcc324bfd8bf230ea5e8c5f90bf6310a5e7d2592d95025e04b80ba977f0bf4bc643898f1a0e225dcc0b92f5e514a5dbd0e50c3a47d25dac3812c9d2e867f18649201d2d2e01a80370d8a2d2a5b2c74316ca5104c71451d894214725b7d74f054d133e018803709621b042678b64899700c401b84af0d8213f42654b6d8836531a5b4d2972f0d190e01a80370e92190a5b2c5292fdd21961aa8865054d2d2e3a08642805b00b4100979b08bd257601a80472c56257259dc14f06fa04dcb40928096672f741fc8b3c96470e04a7a4b198ec611ac3728603096614ac95f84f08027004c5ff40c580260312550c01326652a2600995da8323004c0c84a87802632c2542c0132e6d2a0e0098d7a94ff004c92b420f8026083a53ec013285529e600997d894ef004c9784a7580266002538c0132f0929b600992f294d3004cb874a67802651e2531c0132c5d17a600985e88513004c1444a61802652ba52fc013279d2976009934494b7004c9e84a5980264f2252bc01327992956009922c94a7004c9774a5180264c2a526c01325d1292e0099282805f004c017408180260202523cf31230a131c8bd4a43853e0a6c7904a3f9e860a7488b40a38146130a51ec72f2a62010251dc793315d28de0c1842f30d928ce17b88fc946318a43a4831d12411ee63dc8ba8945f1ba43af85fd0f66493cc804a2d8de61bbc1204137829e04da515c4c51a9d28a62fb95fc93c71b244f149a580922692512c78d193d25fe1c1897e83ef03540fb4a238f12301a336c0290cd9287e4458b22943b15bc9374a1b8f1a35ba50cc74327c524163a18904817b1b2405e4969809225a224dc27b0935285e0269756923b183c48e4a158e8e35aa49cc6c7127128463638cb893730fdc4dc4a0f8d8e5e52504c5ff28b100360a5800c92f31bcc4bc424b890a092a500c0cf2d2524ee217893a93f31b7458c41438666050a4f9c0fd28d527be07e95a486d703f41b5437181fa0dc21b6c0fd06d914ee306853a93cf03f4a0c49e38e7e573a4eec75724b5275e39f981093a31aacc6641f38f1a07ca4e4c73f2f950ebea1b83ae93831e24c0d48258f1620924dec749274926ee39d8e8093731d24b2549b78f1a605a4dac73b2b5d26c601b96ae935b013cb4549ab998e01024d4c5fb2479047636097ea802b004c255826f26f5003607c811c8007131c00387ff0156000c0068014934b03746cb446d829603e42bf846d2cc1268e3f49249063e567434683d292f30cc421a828b047225e417c499f833e15aa4cdd8f1276a56aa4ccc45123c5265e26390dc9327056c0ac878293234914ae492d4931b250c45f8d049317648496598c6930b0e6439a497f859a0934423436f81fa0dba4bcd7ab0eda07641d3497580264a8c990496f89c63bb4270496b864e25aa4b6c29f312925ae3b994ce92d3122c11f4965a03e40a43be900091373cfc7ae877d1ea911b6406889b01820034236495d84a60b34b7249598abe24de0b498888f2f1e5c1949604924f1dcc0a285a6920311aca8f486b8eb21b7c23586610c9624042784855873a53041d0483b8e721d145b7481b894e) (q (ReplayFast.packedGroup 6 0x3814aa38381102e42f48a489a5229d00e60078131035e003c09881b506760964007816104be05542a38125103221cc1de88171c0a00cca4383270e661ca4a41813101fa02542b580a1059e01340e78039039a061417688ff0f9e04da176c7df0fba5bbc91842cfa07e41e44d295832101028602880a084bf521c19381311f7e3f9417d81cd039640141668e0882c3003ca4383270e5204c41b4804f254e49cc32980a1826206d405081ae826f1d6c11a84b517e22f945f3894d17b90286399813101fa02542b5843f14d1003e8da81310676151c0b0800f06ea0c9ca43819b029e096470283b71f8a21b407f881d026d003e2a381610262520c00780a1082a069c0cd833b059e408caa3881910e6205c400841b08220fd40a782591c0a0ef41bc825f153e576435f873907aa6254176425f84b205842a38131001e028420a9023009e0c1415784830fbe0bb414e912b04be2a12176c1a7082a1f7c7ae42cf8f32551c40c8873102e20044088829029e0964702837d1e8e0b3c14e911d080249ca050c161001e013c098948713de0da4394873306564a9c12f92732b6a194c20180a10a8e04c4ada82c5009e1ccc12f840305da210caa3881710be4a9c39492730ca6096412f8733291605b454180cb060e0a5c946484384b2400c7808f65053e5e7a050c2fb026202840d944019c0a0ef4c618400880704c407e8ce908051e668028fc501fe2cea050c13101fa02842b5843f005d058612c833b0a8e05841ba8e0504650b3e7a39895213d08ce098902282c3003c1198161082a1f7c0e0908e82c3151c09882cf02aa0cec092881710be00cc12c804f290e0da40b0873304be56d483682c505da3dcc02180d1266a120ca9b8f0f080754fca4542cf83823efa119c259001e08cc2a381550676049440c888310e6204441481311c0a0ef41678415034e066c20087df26ca49cc1b7872906561f343798246880308d43eb8f5d215a021c07d8176859f04c419d836902c249cc83682cf26ca1f7cc7c928c859f08d420087990fae423a119c1311f7e40140df8f6505a2058420881a71e020fac14e928d1fbd05860b0804f13de0da40a3825f24e656d40fd95a708ea0202007c2cf001e44e42a381311ffe551c4088807067608cc8d181bb038a426cb8d8f9a801f151c167800f2a8e206443980f9029e0bec12694830676562c1de837d0702451442191590a8e0b3caa3881911060cec703913d14da0bf48d884029c0f10543ef4a6d8f8e455416794870f8e0cec21b81bb1ce62be44b8810514da17dc634484386ea08d425a81c917ce39cc2ff9154801f04c47f282cf05f6093419d800f200a0e040a7833b076e21b440e8131026e03fc0dd8fc4801f0e040a7800f076d08ce1c194f4801f21b442182cd0466003c59d42cf8262381c7ff8fbf059e04c47038fbf0382382c3ee9028859f04c47f282fb037e3d941678e0903824012704c41b06f60bbc5754e078676151c70390672272382416681bf1f3603440db909b01f65a4caa481229c0f381c19d854702aa049440888071c1a384c828907103760714817971b1ee5384e0e09145037e06dc7d1971b213d38361bd9051037e06dc7c598a52129381e17d824d0676151c7038e051c13468c0e090669c0f0bec126833b0a8e106c702906722720b347038e091c171db4193839e9c132bac0df82ee9c0f03f45fd87db237538160aa95890249380e7e882af207d37fe2e985d50ade151ca9e4dfd893a165c6fdc1650ba537de01b94269beb06942b54df38f261e443ec4df18bf218046394def9eb247b48558087087620121c8c04700863dda126c3911bde096c12691389bdf0e44896825122c50e46127825d04b244ca0b1c39102c537b62468085100937a60b28a829bcb2a0c255944287ff5fcc1e7881911060ffa5d2c52924d52c366688ba519a6474c5864de39926142c2828ca89bbf17eca5988a880170b3c00549858b1a26126eec6ab014911b624384e708d9376e2858aa49bb353940544dd782aa1fd215fcfe11fe23f6477e8f631f860a7415f4dd5a4163d6426391ec9ba73e5c2749182947f3d1427684e71f511f2e3e581c90f99006600c93d9147d22467b39013204e13bc8008f671f8e3f047f3814f1121374630996c09b9f17e42d988d730a534c61408d309b9b14a42fd8c15312d209622c802e8e131b3413b878909661bb4384890f11ba25149c4870b29511c2638a87092bf5173e30086e90d960fec13d85cf0f421c3c41289449b97121401b80432929371e29593ff30a5333e1fd827b0d9a333c1e94dc581fa18c43b895bc8f6b09ec3da4a2389661b7c5114dc18dba36fa1acc0fd06b136fe13d83fb2bc136f63c6850b09621c0448b92f5273e0f0a550c04b154136ee39187330ac5028604d80a105e936e60b28263072a2a0c12192ab2e52194a254c4a90a41171617085c48b8315ec07c85c09b6f1e24c644db581fa51ea6d9c5f9241936c62d798c70bfe499a464c46b1242232495c4bf9804a2fe26d7cf7b21760b3c8614dada56a1a94b664a9b863e2a6a6d5c0e50101369e6d38efd01ae3fc26d3c0d901be3bea448c38111213686104829517f3008c19c4bf7809e09940404b81840608a2521ca431b412c4e37086df0db62c4a592c7470e962e02588c2812cbd23de59284fd1621144e28988f72485) (ReplayFast.packedGroup 6 0x41f259dc25b0df6290c59d928d055e5ed4331c6710cc632325b7c0d101ae06e477a4b3b9e0e0a7c8354aa184661bec1bc8131202d08ce02f81b706f2151c11992090fbe5f3cc7c908901be142415783031347376c55745098a12143c611405f86f2017c90e86fb2415058e7de9009008a05344d1405f80be058a54ac7932b261f04086488f9f7e3c04805814d098e1ea4939895e80bf017c437c1310a3915ee1348370812b25a4806405f81fa04c451e809500be003c3ef8df32f9e63e405d82f712d65e8202fc05f026206d420a948b0a6615941bc833b0a8e1f7c2bd927c80bf0de417d81310676017c437927d1b4a036c54a80db0df6223c80e4a95911e40a22bdd43f152a1bec2bd4a9581b640a459d83b690df017c0b1c1311c0e06ba02fc37902620cec2a381a1012a522c2b285370a7214cc441943f00be1bec0b1927d0af740745b791f882c7017c37d948b0a6604c4ab28565287e195c29c8379001e0cec2a3816315422a544378b6f207242ec2bd90e896df00cc12d80db02a65202437cbb723e5017e1bc81310676151c437902900be49f2437c37912fe522c29981312aca1594a1f8539001e0cec2a3816310de408c02fc05f1677482430e921282c7058c0e782ec952b017c54a4aa19fc240547de900d0af715ec3248c5c952b40e4870928f21d203e42bd938c9107013c441497f81b6037c87747a9a0363f447df8fe5200a037c4bf437986f203c49fe87a906f129b6092800d02ae42124afc0db1f7e3f7c8059011029a094c4d8487380863db210bcf1901ae085a1cac0d101ae3bc21bcc00f06f20d7c20a82fb0262151caaf8873094e05bc5508521019603b40d687df072a257c5369041216e3c6c4a68f7c94db151c19d8153024a204c41980cb03d90e560b781cd039e0f1c1ca85d31bfa4b224afc16f01fa28f43ef85d32f42379c4b54873801e0de41af841502620cec2a395a32916159429c85330942560ca1f8521035a01d40658a6d152a097c4398217024a257c40b4a95826210543ef902494db051c0e787df2ffa161490d4217a16a40fc78c8253053a085c157495f90e600cc12d82cf21c6257c81b4a0389160aba23cd43f08f2111c2b549ffb07a03224f7cab105fa2bea4d1c0372db9257e24b82ae929b02146ec488394d200bc0ff837090e7055c0a5903a81835e74060486fa50a43cc87384891c0521b6bad80b114a10de61bc885f8a461ea2421d0291bfe423a291c0f127f90586078813101fa058425385232b0602e42b5873306e254a4134801f2a7d0586098816086f3003c09881b501da210c253816f06f2148c39980b906e254a4134801f0101210e09881b502c3522c2b285372c0100e60a98cfb26ed003e0b08039001e1bec8d542cf8092345a0b0c039236e0b3c07893fd02c10c1e55782fd15f10b3e01c83070a8e04c4800833b059e434202fc153024a4a6c02f43b782a62a52050c6fb05f63d4c8df896d1b4900e601c8547076e055419d8125103221cc007825b0df602843ef920a81430cec09898f9082a48c4a4383690d3e028439483b0807300e407893fd00721ea60788131027762fc2b240a18f520ef201cc3b70072003c098813b24f6028428ece070369028637d927b0a8e055419d8125102600cc703825b026203f4a438733014215ac674804909161fbc065882882c3522c39987df082a521a09dc3b70072003c0988161082a14740d6813b01ae1f7c78d479989220aba09dc5470676096c3ef8f1b02aa049440c8873102e0ef43cc8671208204ec0e58f7c8a3b04c4ac180ed27fa1592200c10b028d0ede00786fb05f604c41db840101ae147426a901d1086369a28ec131034e3bfa200c131001e1bec42f841508021f7c80e4401876e217c0cd81a70822003c09880f110da3c0c7e38031010e1004399853306de5a742b2901f0a3a057424b84c501564a343fe982d1fcd21b6703885f876e003c37d813109aa405a421c131290e1ccc07e8ce90ad603a4414c7df0ef75f3c37bd8f92e5d1356a438733080303f40988ce919f10ede01c800f0df604c47e68fd3060f381c0b041eb865a04c407e856b147a1354b898a5c82c3521c39983788143028487040398676151c06d815902c20c1c007825b01b600e4208841507ea1bdc0ac81eb290604c419d81ad014e0edc02281ed106a20dc43783bd0ef619c411f8828876f029c0ac81ed106a20dc43783bd0efa1dec33887df203e20a47e08dfd12d2404a183c33b01b605642a38161007205c419d800f04b6036ca418411082a0fd40ac86f7080226cc501895f04f60c1c1db83bd06461dec3f64401826200e40d0833b001e036c20a8159080207b2414c8430fe626cc501882912bd210e4d789ff12b620a63ce827b16dd1e6609282af103219c4b51440182b2096c41a883710de0ef433887df13463c0a01cc15901b60cec2a38161001e1bec01c4379826203f40da95830ad500e6a43873303d604c407e81b50ad6560c80b400f801e00e486780db0a8e04c47ff81530676058201cc039082a003c19d854706f20554092881310661f7cc4c90f887ab14cca4543798072105409887df20510c1e43796aa8073003c098833b0a8e00e48678fff059f036c12fc15302c35b1c0924039a90e003c0b08039029e0964399813101fa0cec2a381b50ad60284ac190230066)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3247fd77b232d0b3e8c482cf2301226e09881ff001e226c47f919706220c6406590f7204a0b1419d854702a604944088807076e367c2828f592a723eca4b4c67b1bfe422a4b2c131035a43dc0e7833b0a8e409496e83b691ff226c0ff977b001e23fc865800f0676151c0a98125102e20047cb8f352dce131428c48ff8262003c7fc489b826207fc28e4829a18643248198705892a0aba381cefd010a5ec21afc81702a6462c8cd8f3520c21254022957d047e0974882835f22c919f60ac814d1f7515ee21b81e683ff003c03a81ff1416465a0ffce0703fd12668c9861b230907fe07e8131147a07fcb6d87df1be65f3c4b582f714b10f1e0678fac86df544ca878f90847319846b242379bc6199c65341ff82620da46c5948680eb522c399800f026201d403c8415093203ae133826d06dd01e6098857b290d01d60078075232e01d400a867d046e522c29981312aca1594ad183112ef60c64072807900ca032c07581ad2e1a07fc30a92dc83ff31ec38185370e6604c419d85470302294414581ff04160d7c44d896508be29b41db84c5102e549c7be41ff83fe08e41e3836e8e0714cc29c95a3028e073c0c08a510b0a4eac1af9216846f522c39981310aca08dc0da467d80ea003c33d919680eb381c03a4657824a25a440b457381aa033c779445b9fea3bec7af85731fdd00e68648ff700723cca03ad48b0e6604c42b281b500ea08de32b823700f2116c52c4657803e54a211bc537010202dc22f4075826206d42b2807d00ea20a2030cff920c23cd46ec80851f2d005600a8411046e554c03042718956174a00ac0150622003c8cb8e0704e1170638286850e0509c632b85330b8209c411b46578b82554ca4545c1802a0c4403084a5882a003c24cc7df232d028635f87392fa9005609885c1095600543998498802b17042559755026203f42b596510b8212ac1b484a5003602840b68015034e066c33e4137a3063fe483096bd2331028609880fd0ad659441b78369082a12942e084ab001e028403d826504de04dc37987d7232d04de394872d082a04c407e8a3d013e04dc36b40a1a99a170202fcf1b1fa63764820400f801e017c05085330cae09c625594128143003ca45805f02de5d1c13880a1078e3bac6e2426b94e2112202fc13100be1ccc007826b299a195a47bc32b065a2974529957b0149211e35186b309c102669d887412a31017e09880fd00be02642b5865708220fd400784ab2906028447f965106de0c9c4d19561108e268433c4847a7aa1afcbc188f70dba1ce43aa88472889268e09880fd00be02642b5800f0336195c0b681a709560bec252867d851e07ec0638bf71bba0bca04cc05f0132003c32b84ab026203f42b5965106de104418380a1001e19f428c899501e703cc552467d82622a844d18181035907ae17e8b00826f0cb4098867d026e06b400d828f013607ac17980f517ed23deb848c99156e2fbc6e08b988133003c09880fd0ad602640d68181094904de09b8a5c894b5944252836e8cfb043c09bc06911ee19f204cc13101fa15acac1805f0342003c32b84ab2906028447f965106de1ca419384a515425c3404c96cd15ba04dc5c88995170d2b7663d8de32415129633c86f10949268e19689a314b92a8608789a380d21a0a4b8c97105fa25824a6d00120d23cfc4a68f9c92db47bc8ff8fb5241a3d6c21d8dec91ef1bc4c06405f801e04c402f8368907f17e461f44a58e521294c068a69087e50c432c43bd82aa561c1de409f851e027c1794657801e1706098948b0aca1ccc252849984d61a0a14ec50b09fa30da050ce07001e0a7405043ffac2623dc585437981a23dea14ed553046f04c4a4585650e6659441b8412193460bf465c80f2821f0cb439980b314b90286703800f00c304c4a4383690e6604c402fc0fd2ca215aa007c2fb02620cec2a3800f06f2018424c8da500be043c37d901d1ea603ec06b8123102e2004050967706be4a2a087c33b1eba40a406b80fb0246205c400967712da0a74895835f2391017e1bc806105f612646d2800f00be05ac098833b0a8e069c0748aa10df6096c80e91bf006603ec0918817107e043c841814b024208dc1348a8323f20b3c068830507fe3eb40e291d0846f46fc80e80fd06e22dbc892412195421bec098849906f240740879083008a00cc02f81a704b603a403082fb1b4a003c0b5833b0a8e522c2b292050e66125c090837101a20c0418282691f5a08cc02597c323f229442e0821f290a2a3c3338adc821f0cec2a38aa10df604c424c8379203a018417d8da501f6048c40b883f00be069c8df80e9001e01345db823704d207046f48403294647448fc8727021e0f3c9eb8657317108de8df901d06e208dc59d9124976f05acad1948b0a7214cc0e181472d8216149064b6f8e660a6cb3d8ce914964f5a59dc32b053659ec6dc93d69543126490e477baf9e63e405d80250449126624c80610262381c0d9449980be04c407e81a701d21f7cbe798f901760094a9487330ad633a43bd423380a212640404061801e017c0b583790262151c0cd81990466487437d825b203a3d4c8df80d7053e06dc84182af1bb2120c2458669010a47e40308fad00a244940718269010108ce02f819903360de42a381b704661bec55087df0fba63e45b7825b0df62cec5588669055e) (ReplayFast.packedGroup 6 0x95412e91268187151c061906501ba05348d3848d00063cea061cd9b01ba151c0ac80c320ea12340018f0a81870114061848d02b2525a061c04502b213e426e80dd0a121fcc06187ff0a163d34b738fa4846f095412e90b48467013c1308080819b13e49438495090e50fc873405580aa143c24a8503019a0d2479e92031f35033679292031f0501560668055046608dc8338257208908deaa38817046e3e6c11f8f7e846f043c79d423384aa09741d595412095033615780cd06924192066c2af2091016602c80cd046508865fa8199215a47741e791c8843f010c7b741ff806658a20ddcfc92172432412888288373144406e816b2191066611b816b847231ea09dc0dd078d04de2468804824b05540a9814b206900567f8918922f2457c00a9058824704947f840d5829e000a05ac6730cd619946b9405f9efa3c6c042805e80f3012c6d5400f9fe23fdc77d8fe9001e3fb201fc0752186430494390bf1f924a4478981550005005612e8798801f056412e84910005003601f885f02620034208800f29161ccc1b880790aca00fca43816b016a14dc10f8411026203f400a97e308be01ac6634015843e04c420881b301fa0aac0dd8cc7135a01ac569845e801f003c06a91970246035401f816d001a104409880fd0a8e03bc18b8a83050604dc0d981b9037a06ec0c29563002a087c663806b004226b4569845f0ad637544b6853319c6284a00ac41102622ee400a4137882204c405c82b10029048e06a803f02da0034208829701fa04c4007833b00fe01dc110807904da2ee415c83690e6644147fc8199149615ac47f9099226a06ac0df94ff26ea07fa06acb1d001900fe0068411026206d401f80b5816202e420881312916159429b85391106117c035886c807f00342088131036a02d405c800f163a00fc00a82b1232d005607e837106d21ccc0b7856b19d2005201fc26d232d0056b8b8080801b04c406a800d007e038c09d801481ab0054006803f01c64ff200ac00f0246465c09880152aca003401f81c5038e035200ac123001a00fc071804b001e04c407e854702da0054541808119d21c9c0e381c5037e04dc06ace0705d9005606a8249001a048c01f8015001e04c42a381b9037e06cc7038ff91e6a462c8cd906101b21c12092d15f20b22c8c8974123801a00fc071813106220c641368415018e0eda075c0eb241e122c8fc40eb892a121c90040e99f223e543828f6a807f003442f800d01d66444074800f02620cb40d9803f1e623fcc00781b70676151c0928811102e201c4008f932dce06ec08796cb306639a473282c722e100fe006813101d20cb40d981b7001e0034075991102620054074832d03660d7c0b680fd0676151c0fd81bd03762a0c7f9803f0806465a066c0cd01b23e4201fc2c9024620447b58f8d1f1e207401f4403adb61f7c9189355313d048e164810f0246462412e915e86bf151c79981b70466094412b8f29251a3c72196c00d01d664442524125aa8e04940ab905a81d7557c07542cf9f2e54d479a40eb81d2003407e813101d606cc03c8733036e522c167856a84db099c1368368859f1ccc39481b300f601a403f81bd030229a421f94b68247205c01880cd021e048a164d547024a055482a410f9022205c40388012d9613f4b7340eb81d200340cd810f01d508ce2018efa81d704c4a45873301d6092400a800f0a8e381c6d28ff91e6a5d0c8c8918b01f6620a091d05902960b3a087c00d0336003c703919700f601a403f80e9002a04c419d85470622099c136826101d60b14399832d064e23dc2e99765059258740878fc71ece407478180cd06bd043e283810f01f6048c408880730663eca087d093213a4284856810f0465141e7a98f5d1e4e3cfc7a8816104650b2603d807f0ba615bcba1824910860b247e08fc71ece407478190011fce03fc06684950062053c6ad42c9849201ec03f8dff21063c44834903101b2125416444d588f229aa201cef31e663cbc78280d30e090d7eb4988092dce142c27e9023174233aa119c1550cad0586288850d0a0e3292087c0cd01b23dd2074c00d034e03a40b084d481d3003407481a70262035408797cf0ef602ec1b8801b0e66100a087c00d01aa64440748199034e005400781310676151c3ef8da51ff203ec0918811100e0d7ca4585650e66521c0b5918b1f2e08cc087435f82da2a0c0ffd18b1f2e043eb54918281ab003407481a7026203f403f8069021e01e2006c1ff2abe003203ac07501aa037479740759e260364861400d802a07fc098835f036a105403a81ad01360edc0e5800f0a8e381c00643b780d203f40988a3d062203ac3968733065a2974534856b08821b5c16e407583fe557c1af89a3026201d40da8e0712c907f61db90c9206642e485782af03fa19a4a9d451d8ae63de40668f1280eb04c40ff8075001e14744b449a393462a84536496980fe465c4b490248af715ec188451d82620d7c28e4aa181b2034c7784a6d9e2a03347bd49a381aa03740678ef491ff01ec03f8dff20c121be528856b022a20921afc1ff06be21bc252489baa82457c1be917090df07fc03b806900fe04c407e80eb021f1ccc087972f0ad50d7e03b8069026201e40878a5883ff0054098800f0a8e07fc0da81ad113621bc47f81cb2ee200367fc833b2316432c83080dd06be)) (q (ReplayFast.packedGroup 6 0xc1c1d586fb01450eae06d83aa872f1374523849918450bae2a380e105921bec33b89ee85934a4403a8403217d0986bda927703fb081c1cb833881c34a1c86490df1e3240fc4bf80028183497c18840a38c36486200ac7df31f21d343e087c5019a1e4c0068547036a28f40d683f50f4a05c42bd82eb0ad614dc29985352d6a0744c1e843527fa13744d180a305925ed453592890ca212b4007830725da27bc06086290d7a1b8417e8a9f15262a6c588400f8cfa0054007826122c1028e3c9854709ba038433e848101461ae494481fd10be048490442eb835a15ec51e8793022200342a385590946553c0e8983d086a368401583390d72117c10384d1049a5ed495089a305d619f40fe885f2046482412fc05504bd07f612682eb0cfa268c7f9849903fa15fc0b58055210117aead985ea8af707442bd486d86de4cda42fc0db106f07b404ac83704b61bec04a8833102620d401995472aba41da286d291078e430c2868f12907b0c1c97680c105fa2a9455b838f15550de61bc830725da030417e8ddb1b5d030657a8aef071e2c02004c1ed1066204c6ff811f001203047b84829a07a37fc7e7481d893a4f7a40cd0812a82406a3b2c4870ec909b6130826c800f07b441a9337000e010c7b0421f8fde0abc10f480f8e3e28f2404c809234241bc1c0913e90132024831837b209d20261be8383226d1e6683a90890c764122391c723101d1c0e253956c87573b1c39a8339040e46ac851907d176a45321c8c6a7194108de33c8237016a433a1b7c14d02b2418a1b4c76d10a90b7604680c0805718cc01540e18a8e0b9c33c82c8819b03343ef874d31f203840ce81a10ad65d0416e40e186de00340708163acb605bc1c840e1b0be03849fe836f0fbe63e4066874d30be5484ba081a90ad614cc381804b0126294440c867d0da2131407087c30f8e00342a384db0d6e0324178822304762504abb83e5101202d41b486fb03da058c41988130f310da600a916106d20eaa404c809232920661b787df31f21d343e187c7019a617c04980e12a425d0436881a90ad614cc38193fd009615ac52885330a8e136c35b80c905e208ecabb82c9037243aa40bc6672ca913663b684d686df0dbc26c81a110235d043ef44d9b0be0dbc06687df0e9a5c8c0d484d89013257c9b988331026551cb56902e8feb0c141808a8e8f335ab4aa3902c8e07282c33d86f780fe174a26cc67f09af038404989fe89a712148fb436f86de2c74a9043bda18a1bec87a4379a17e40cc85c938b1f910b2616483c68557011415542c9a50e4a441de82c886df03343ef874d31f2617c0ce81a10ad60b76b5a8a5885731dac17642b181ba07bc41a88370fe626943b241bb808a0ac2066c1bb0f8e1bdc22c80b3016e128c00682b90dee02e4059844b00821e4c0dd87c32f3615742ac87bf0e6a08240068b810f8e033422c84d909a6135c251855f0a8e0dbc02582dd005e03dc33e8613287e5c641f2837903da20cc41b8813023e408c37d8095812a3f621f2c0db01ba3fcc44d905886f319f4b648ff286df1bdc2ae87df0e065c8a14ac0db06dd06ee37b80b3017215742ac87df2e46068420781e3089601043c987c50f825e6c39a8209307a0a52066c793089601042ae8559019a1efc39a86f70f865e6c10487c708b202cc26b80b70172128c00687df2e460684207829503760ae60b7837883771e4c22580410aba15643df87351702128c2af8547072201ec2e4883d0d064a44c2f943f05d250cc15c81bb0373037c0dc43c7878e3f321c8c6130ba50de61e083c914961db41d3806914f10b7616e831085d70b9c0dd40cd8dee116405980b9089601042ae85590f260034066876b14761dec5378a790f8a5e6c1f2983b1b41033637b855d094615642af85d300f605bc34180b9001a01ec11584590a8e0332173c37906dd03360a48067016602e43ef867b2e46068420780cd03c506ee29c81ba819b4a4422580410f261f143e0979b0e6a082414a82e7005e0bac15c839101ee0f1c066950f0fe90e361c683c08aff551c07c88112d2a207406e891f230215fc8c346f7963a1bda3bdc76b110a364233ec1530cf91bde2ac86f705ee1dec3cc82f70ed6184c17647998ed61f1c0d585aa8ef7548438146f789461bdc3ef472d8f261f041ee87348e0b1bbc33c45398a72438481c8fcd140643ba381c1a130bd14e637d853886f3037c1bc46d784b6094c12c848d221d195e04292992f6220cc17e963a8ae73d3c37d8f4a80074a44001814f076e146486640038a8e000c28c90ea88073c4c8609033250e0354861400f89f2100c00782af0ae63c1212ac48d04a915ce157800320ad14e6701848721cd143627c80d9105114265c082290a0f18d439a4503968e142c59e44a5adbe412a246c3730499100e246849522f9095612a825d22050a6e14d8ab082c7058c80d43c79f921bec7e843bd89f2380c37d882887733fa437d8ffe876f42fc37d90ce865b4a447e6832d21610eae37d849504ba3f54157904286d3037437d849520ba09541578ff286bf00340c18418865b0d241de42db93461c0c7b142c9a50e0abc81c42c78f261cd499186b905b6082479c42b9a87e560c87090391f9a433487790b12176122caa382af06920e041dc881885630124023904c8557011c0218f6884db443412b91b484c3) (q (ReplayFast.packedGroup 6 0x34001809f02de09a41e4409f80061e4c006809f0f7e03342b0855b02c503360068793019a000c04f87c70f7e01ec225855f0ab2157402081b5035a1cd408883e32d6e0e7458e82228187291c5c3409f813e05a40618003001a078c0cf87df05da63e43b586f70455027e04f8003001a01ee3ef874d31f208ac2b5807f00f656b2061c003001a030c2b0855b03ed097e07a90ee83ef1f043c98163963a142206ac2271006141a061c003013e030c066800d0a8e06b43ef874d31f215ac11182c90a6614d426e81d1086e0de441e83968187099c09287df2d6a212204fc003001a1564251809f0ef6174c03d8b1d0455027e066855f035a06d422580410aba15640018793001a1f04396954f022210d4b5b4009894e59742904003801a000c0b1800880eb01d415c40038006027c4088518813f000c00480cd0186157c0b481b1103a035400781d314d608dc0d8809f03ed08de3318765043f47dc24291e483ef366c13681f7029a056483241f7ad66025499b41258fbe63e418c40d5819a0024061855f02d2207426e854721b243ac0078a6b046e0352061c003019a06d204fc1d313450256024887280ab04947dc814f1f95000e1fa80090f861efc3e380cd0fbe1d343d2840f00aa003c00182c90c265ae2007c4ab0d065c6403d881c8007033404f80090f8e1efc3e183f50fbe1e94207805509ba000c03a874d1b3617d4006800f02d22074535836f012a184c06140f5902e596464240c38ba6120c06188172dbe4202061cc39184a321462d8c81095e21aa04ac00d0fbe29ac1b7832d00ea13746cd98f90eca066425289e9266d003e066800909ba000c03a87bf0f8e1e4c0068547101e06b4391856b0b120e8429b81d3001e1b5c04a943509a9025619680751b36120407a81ed018602548f240f5865a01d426e819904be223a04fc0090fbe1e943a680cd0f8e1efc3e183f5081e0154c7c8793001a027c2ad812b033e028c2e381f72e5603d20fbd55f2ef5028e33d80a281eb137433d881d03ee3b1c18887c30f7e1f1c07a830f30bd07de53583110f861efc3e3819930be0c3c77280f58f261cd41ce82c700562fe430884c2813f19ec40787230ad61624b5a809e81ab05840cc90df1e3240fc06a90ce80ab63e4006855f0ab2128c0d6861305ee174c03d8067029219ec29086830e9a1e4c225804102225c4c309943f0e6a07dc2a38a6b01ea01d402a821f08b200bc103824d0376202440c8663266d087e0fb844b0082117cb58802b0d720dd442a839d058a0ba416d821f2a82420210fc0b50cc60abc10f906310260baa02ac54701ea01d422580412e2605c4088873503ee09d4abd845903a60bd40178207049a06ec1f38039060e1ea4287805503fd0f9e24a933684eb112c02087350636117cb58819900e600ac35c8855073a09d411682e907b221f448183e720461414285805516a90f9e63d97ff18ed002600483e708050b3628c90eb03320ffc86a90c9059a42f2201c00d07825974bd5988a87cf0034004843507810dbe33c836e87cb0924122824c8757039403c830b01910dbe36b80b504aa458a196c32d06dd095636b8254865b05340ac90550df6419a155c5731e59030e41a82ab0186134c3f942ebaa8e5c74823407581b601d215cc07501be035c78a40f58a1a4a441e380f50df63c54866903901ae0cb433882ae855701140218f70818702d433187f2801300240f180c30556067c15c96b885571f7c3a680c305560b26253856b2d6a1482155c0090186129c2ac877b2c6500e601c9163042f440c1a48ff683ef00cc01a80311df103d685a90cf21923f441a48216818700240f188850cf203342d687df31f2030406184dd000603d40cf92310d3e1a9c0dc82c505e208b40fb801518f631dc36d864d18e907de26e816b016a066424c91ab14865fd20dcc67901c103d6c7c88850cf219fc3e986f301c30e5c18389ef102e0052001c547250e038416486fb21b63c5481c80d70005030ec7c80c10b5a157c2ac84a30ef60bdc2e981490a8e221493880c30cf2112cc4583e5307a1d4c07a8499106e005207acc7b137631d2060c67b0181030e33c92910a1a14e406b81b91e29030618886f30fa61dac051c2f7013f4d3c2e9401581464822004c0cd0f261f043ef874d31f2030400a84ab0d0619e4b8c807700f6092413782650c6209c4299847724ee148404f80090abe067c6cd84dd03a260f44d182ab01860e5c4f7812106de290c99b8aa5089a478a061c4dd018604846d78a43151d030e52390c31e26431c7448f78801303343e098f90e9a151c2b5845f0bd613140e8983d134620a433e80c325da0c1c07a81ef0bf2002480b41efa03237fc83f40f58c36143c81082af210d030e41489a31fe612646ff81ef1e0a07dc419409f8f2603343e080c10f8a00340d681b12d7e157c09587a509ba027cc2f843517f2032204fc7932f56027c19c84c31b1103063a6840f246206d40d886a10ab60f9c39a40158fbe0054060819f2e8214643c987c1002a156c3ef874d0182067c91886a10e6a5d04006812b019a157c6cd816931f20744c1e843513460c4419c80f5003e081c12682730556020424182eb018621b2175c31105d5030600a812b0abe156c3ef98f90e9a1f04066800d0182617cc1e84350756039e07393fc87571e4c26e82eb072e) (ReplayFast.packedGroup 6 0x60ec18898b500725a942b7874d03f605b4006854707ea069c20781a50ad6112c3bd841b038a4a8413080f70a42010c074c1ef04a60c1c97685f900b32bc417e8aa680870c4402182170df20c1c4f7850515e22f7c59f87490c7a574c47840438df6080c02c8ff3008603a2129d0591bfe3fc210bcff72a7a417a101c6fb092a01647f98dd722c1058e00187df31f200e40b685ad001a09c4ab0969d014601fca1a822b02c6080c0ffc00d237a03d40ff42038fbe48c435382030d3e5d0400698f9012e066428181b917ea1cfc21b983d05e21d4c116877f126a240cbff91c507ee2aca101c42f296907fe89191ad196246220dcc1990a060484881916d068a458a0b1c07f286a043400684a306de63e411584830a8e0fd40d3819b081e069426e867f307a091401f907d0182032c40481c5230a0afc3fa82ae81972cdc59a8b2f16562cc44b18ae2818303d4065403f8a06025c0cc8b1307fe00fc088966501810436bd5843506d103068818ff7212e2b348b140979bc631ea01cc003038607044428679007100fe17e8a9d15664df454f4039800607040e187df00720694095923105da4d54b9440398006070c0e087df31f203043a6800d101e00e401f87d30e4e1daca37403f8e9a070c0e08885009a05b43c986ad0f7a1bcca5a810d028e14cc2e38a3b150a5adc17582728073000c0e181c10fbe63e406081b7110a06fc0fd800d06ea1db4bd59225028a0bb4b4e8039034e274404b80f5007d025e0cc80970a06048410b4005acb6174a001c0050006003404fc1652cb6027c1e0402d805e29442244005801a000c016859300720012092c4910916477a002c00302ca00b42c982710009042e0a98162812f06641ff91a322c60b447cd403fa246406c8d69189214e094c566403b82d609b433386610d7e1ce46a38d5d145233ca002c02d0006164c00281650f7e1f1c095815f03b2158400687c3057201343c9881d0ba60bdc3ef96b914d601fc24198f9024a0dbc01d839b024e1a8450b923080770dd49e58731066200ec1c886d112e900ee003825f052a03d4166400785de06641ff8121007500160068003005a073c3df87c30b260ae47eb81650f26151c40e85d305ee1f7c535807f0906129c3a698f9024a203c0d681af06de04343d281d9028e025c1ba84c502160a54002803f01ea07dc8534005800a001c0b1c159077100160a980050a0a272c99b410b878e097c1db810b0df642d456690908217432415082c680f7054c0ac8ffa807305942e9807f06e6089c01495930052080c0a3876d073d00b601c800302ca1e4c006807b005a15842ad812b0216564a03dc03900061e4c006802d0ac2156c03d810b8b32058a03dc00d007200b41b9812b000605940af876d073e1bdc401402d8072003403d844b00821574251855900721e4c006810b035a06bc15b82290a121ef4016410b889601042ae85590072000c0b2800d0216060c0dc84012d6e28ea0dcc0030946059404fc1450ba5018e02383c721de36bc86690e11ef60b2417390bb00660554245864900c500fe07a901a8073000c0b2803f007212ac04f812b2b26165cb8c4039807e000c0b2809f0256564c2e38dfd14d600e43ef81b9039a07fcba081b12c5a03d490441ff801a000c6fe8a6b0072027c3ef98f9007e1f143e081b903fe10dc3c9842f03ae4b5c0d48a170f4a049c6d086b9095a03d41888b13232a27bc97686290d7a1e3437e891707863d5c7d8829905960faa0ffc1650256564c2ad85610f26261435799130a323b1a0dcd8f91bfa29ac20d800d09f210dc21781b903525d04281819917ea43d400a8c7718ea365c55741b9862213e426e819905d243d204fc003007e00e40b281b90a66027c2b541b9901e2a5404fc74d0fbd00fe44286790072000c01f81ff0b8e16643e9869f0d56027c00188850fa61bcc3c9855b0ac21aa439a82eb0a321f7c17698f9035203040dc42eb8736081c12342e9872e005418341ff800637f401f812b0ab6158401c888502ca01343c985d3028e5ae43b697ab244a4d5435586a909b6112439a8a79073606040f284d903fd0b368d691cf2246453c8c4815912b907fe3ef955931f206e60dc82cc83ef4dcc94d96ac819746b48918349203500fe01c867f0fa61bcc355869f0e46203c442800302ca1e4c2a387df0e9a63e42b5810d018214ccb5a859b028e01fc253839f145a136c01280bb037200fc07a80ca836b06b415981ae800b054cb4a8005056100e60018165001a128c0da88850fbe174c2cc82ed0cf2103c0b284a30ba616643e986f30aba1e4c6fe98f9018222142ac855f007206b426b81e48197048487740398db21aac34f844b001a151c0d082db08be13144e884e112de01dc06584f9028a0914126804705d207dc01c89ef27a62d3a0fbc66303ee116c0ff815302aa42fa174c0f5007227bc35e93d30e92345464642db828a00aa150cfc9054242fa164d0ed1ef613bc87042c782d614145b1866716cd0ae62518dfa84eb3fc48af834921fd09b6c8b8d7d1ae907de0fb82fd1562199c54c41f795ce199c57441b5889601042ae85590abe05943c987c50f822a5439a810d130a073421798b5035a06bc3ef802b17f20ce43d282090d725e6c2614111994e31d2066cc2d0a1631f204fc4e309b602dc29040478092011c0218f848007)))) (q (q (ReplayFast.packedGroup 6 0x3b0465e4005873e003c0518004816b0b2411540a383aa4d94abb4005800a0e7cb1a84a50b960e7c00781d526ca0e44b1a8611000a17d42d681a1262a003495880f50559025e25184dc800b001400781cf073e07540de963526ca172c17b83912aee0b342a389d130de00349de8073016a09d2039d1dd211e40a49c891ba800f12acb8c40058b9600341c88a33001e073c1cf85ad03aa18440e993652aee01ccc7c800501460b1c0ff8245000e085a039c00f037a28cc0e989a3073e07549b286110b9600342a38391043e073c2fa85ad000a0b1c04b8297014610640ff8072812f2534042809703720eb406542759eb243dc845902501d655f2126c0eb049901ce0398245042d081e356869f057a0d64b5b4121ae7a1512039c073040e04848b3421f8306003a039c07306620ffa088c1610222140c3cc85cd029a4cdc3358213224d02167d68f53010a09d2092c2b11a8a049410f41ffa6ca24a40ff434589ba1b4427084b908c1003e00785ca85930edc7f483451fa9093eb5c81fd8abe137206fc0db0729003e007839f2c2a151c2628793072258d4006824f0f9207240ed81dd085e10dc95882c9077e0a541bd81690abe15842ad812b0ba609c440e8735286a369420181fd06de0ef406f86fb09310dee1bd81ae849f00340079635073e4d94abb824f0abe1374252c0b901461032127d615094a128cab085d3035e06b40b280b903be093cb3344a5af2619fc3e640dfa376466c907920123e2423c0a780df13611266830918b1f2e460c6e9917f029a372a23fd0610df6420a05bc0b703f606c21f1c55f07c50dee0d680b908310da6b5b8419050b1b5414282bc85cf1a7cc814295852a0b9a005d185001603447d5434787060e048d24339a0e6414c1bd9068855b483c8e4902923760d1c0dc4221955e0ff45a3400f801e0ab40d781690ba650d41388a33073e088421b9559081908861cf94e704410ab6519800f073e07241564221844203d490742ada9ce0ab215ad5351eb108260fe833904120bca156d1d7238e42ac90583cf00e5002e0059184801f003c2e5424fa9d6106201dcdef23f9003e0078369146618440b485d3286a120c13883910ac20e7c3c980a30592059c15982b52e1a24a437984370f4e1c940af81a5055a171401d9159211e3d7490791bb21f2093cb70445b88b637543ea445b9e6a3d7437d8f5286d30e7c519800f02d209c420642c792520da2156c39101460b2415a82ad12521bcc21b82f9058e077c12181652e3d11362268ff8801f172c1cf800f08b60e440d681b51415116e22d86f30591003e1cf8a33001e103222dd561094619fc3e5444da0521bec80e4449829a3d6432b8fb2881b10349054445882a2da2206d1970df648721dfc6312af239ba1ded083215245445da91ae84eb420c80e8dd91ea5048e13a8122853b0a7460d850518450d261a483bf077a45ca201d27d21950b2e40782ca854b09ec152429187c20a4c148886e88030d6c39a43e796722d04596854d169d002e83e91ab229a3eac0a7800a87c706a426e40a5897a02921e3c6a10d5e136a016ca53104a00b21dec2d522610d8e1b18c5285af0b5c626415f8206057a1dcc7590eae31721dbc22b06960d1c87d400b8702002a04ac0450129049615881251a89093612681bb0fe50aae01b803105550e7e00185ca87374ff426e425584aa1b5c87d825722c50e5e1de90ea872301fcaba43598d3e1ab43548359057909be137807886f331842fb8c6e869310341df400582de0012198c41d019500ee01d81991012330a178c69f31810bb639f892131010ba6333866119790b1ea1a82c680ab19f402a42cd893a11fa165d54f09b90b26a7195590ba50b1e3c997b514d6111432842bf8daa138215cc28114450ade3c287070f0d0a8613d965e83d707ac55b4201840208a2139c6bd0e76577caf1426d820a2bea0f5ca9d046a2a7a01cc1eb156d000e00680030072596c1e087df013e55843b684350e9a14cc309877b1bea0bb204cc6fb27aa02644f7425f87fa2a92115d0fd22b60d247f541b9837231ec2858b5a83ff1bcca0141b983722d742858b78837306e49118b588373142c63d8b7527ce2dca065cb870a162e42021ca5328a500e600180430c2600e4a1a9560807f273428289e480732c74001816d0086184c13887c30f7e1f1c0e381bd007200343ef96352ac2028c03f84a3045600fcba092312c3e06e40ff403f801a08ac1b783f5034e103c0d284dd0e460e84a01803f048a030606088090195094e1199670842f20245ca8b8f171a2c645c44207a71e0332101c6a5301507beabd85f282c71564015845e821f2cfc2828b4681d31afc35e8c868087000c0fd803902da00343ef874d31f2058c299876b2d4a60ec1888043179a03a4ba09231146e06ac47e93550ad6068c061918513de290c5528a9f151e2adc4b18aa681870c4404b850307fe1b8408881212cca030a074c00303f600e40b1876b02da010c2e387df31f260ec18898b50a8e069c0cd81a50e0a1f4c0e284a901d20c4408783070a0a0162087cff322c237fc0aa8f051ed640ac08795428087000c3ef98f902c660ec18885330ed629bc2e38a8500725a943a68793001a010cba09231146e14240d586a126aa09cc2b58a3b040e6232021c1630a661dac53780030b8e2a1412487df31f2) (ReplayFast.packedGroup 6 0x2bc0618061019502be00581a50016004c06a804d0206295c05740d58026617c3ee40c380c2002c0b484dd0946157c2ea406180c21462057c599255203f420a810b01bd018607381250026002c030855f05ce1f7c0d280c301c6065c02a80af001a04ac0a285990b26049c1ee8209058102be092800b0026018429985610abe065c3ef81a5001a015405781e10b221624aaf83dd083203541b741258016129c01240dfa552163407e835b1dd61cd2057c0df1c023a44738814f015d042e3ed879330be013408192a90b1a295c20040c38d461acc2714061894e00941ca9614804b05a42ea400b8016171c0618061004a5c44065409b83920a7418640998b8e05142cc8162804b0184061800b0b8e17242a38013315a0fd4b0a80252af62b4c07181250132026c02581c5037e0204186832b06261bec42182c90cf20994ac8835c81370fd400585470b92171c06180612c2a14cc01280130132003426e84590aba211cabd880f014a026cb0781e914fe16642cb814105960ac41b4802c81370094abd8013014a0fd400585470b92171c06180612c2a14cc26281250132003456980e309ba1574423880f315a15bc0e0921b0286042c04d835d07ba081c2ca87348217102c085414388560bcc20c837303dd026626e844b15a655ec262858f0b2607240e3820705ea0c3437c86fb037a0262092c077299a1032085c533038210e43b9814314de5a94085821d0101038e309932e81870e5400540c18ed66132005c0250016004c06080972e6207e40d640c189ba06b425182c2804b004c29181ac801701840b680130a46002c0e381c5037e038c3ee876b307a22143e980c915a600943ef973128be105420b85d5045201fc42a8241053a0302005c0610a4637cc03180130016030c02681c3028a16642c6814114ae1cd43ee983d110a1f4c1758ad306920ffc8e691ab1c124532061c00b002607a403dc6130fb9002e3ef806102da148c0e481c10fba1dacc1e84350baa01fc25194351c0e105c26e80c3048a002a030c0130359017e03d8015024901560ef859303c9004e0d0819f00aa004c0e581d300c217242e381d10e9a585402f96a50ede19e407a884283a3018402a81cb002607441af85470b8e172419580e7061a0a7437d81bd8592210a04dc4190676026c1ae921a80c3015400980e7068901560d0819b00a9017e29981ab133d01560cf82610b8e004c02a96150e9a14cc2b5845f035614643c8800d0306017c030817f8b320b6a030c51905ed017e0e7822a80ab067c0cd826100260154006818300be07342cb8419052e018426280e18a32032e14e920a80c3037c0bf405f83060984006801301be151c20c829700be032c03040af9b5238c432b8dc880ab09842e385c90026067c0de81d501be073c2a3805506560cc4006818308320a5c07080af200e13146ff8519053a420a130c1a104c10d16be6840c859f31ec50f8d1a84c3066ca028013059e073c09e85970baa128c13042cf833e004c06f805521ee3d647d98657232d0aae7ac90251f66422c5e7891e84c3375412ac21f056908ae14a822a840f462c6e982ce82ff05fc1a280a3015f07b407088330ffa02bc77b82d11e9105fe8cc9573059d03860f69715106209644038f3f30663e7204dd0611ce63fe2009c3950026026c0e987dd0ed660f4a3f80c88027066c0cf8395002600ae3b587dc8027018c00987df0f4a1f74c1b8437073237cc0e683df03aa05fc0d08e07082e081cbe680e1093a162c015826108f503862d58a6b0a7a11740708396840f51fc1cd84e108825e3a0f3c48d04a9004e00985910b32079a009c01300c71e8c3ef4013a7260e640bf81a10306381c3ee87930c2660f4c1b88852a9a079c3e98013027a163416d8ad314761754b98845d05d6081c24183e50556030c023829500c601ec99b4399a80a0e5600187dc86df1b5410184e286b337c41ac435d860e5e0c2fd92ec86b3637c6214179811a05e21a2cf7d1e36366486b43319fa64344820939121ad0cae8b28ff922ee4e4483041f7a04a43dc0fb90aa862746e48ed902727224232148c29107e50ad615a8fb2861b40748e891af2722420a185c4a3068a119217bd20b204a3ecc8fe91972116486c068846c85d356c431f410b80a200bc528843f0ad501ee085807a85bf1aac35b93c512e107fe17481fe85931b5426e957b2ca20af2163c30d06160202160c1e503c20e6421c42b188b2553c19a833707c2029401741559016205407d811f02aa46aa157d7411ac25482156d5b5048e0cac1b542859b1a5b32088c765022109d64cb8f16849f00cc1dd40f181e223f20ffd66b197d00161cf800528aa19e40ff400f801e47d2115d197019643da10bc0951122085c15780fb2061087e51f92531e89087610e8284842f0abc6eb906883731f3c3e8872929a1037e06f851c8197112484540a382a6056480040978a321032007c4ef1f55001e03b89d0800b003c002819d000e00140b4824f0ba25c9404b4007801e00140ce85cb000a157c519839f014618d431886a90e4a58f400387cd1cde0b7c065982b1cdd028e007839f014606e41cf876903ff03d490e41b9800a156c2b0800f0f261cd40cf80050ab61584519800f02d20e7c3c982f7072209c40ea970d0f9a1a7c35680d505820c4c20640d586ba0352065cdd51c96)) (q (ReplayFast.packedGroup 6 0x2ab204ccbdd26d62fa204ac7a11b261e7a042d34b184d01e63c5875d28364d2a039d3b10d8a286c4a24055a5ee1e7c49e9319246624ca021d319007760fc621402ba496302a014c4230f75009e3628ab0801325141a68bc4800f001c3508009004e51cc04e839526c1009e00386af0d4206ec020844b09b618c43ef98e903323b42012d68918fd001e0038009082e0c4401d85c7072a5cac012830f2eca00ac171874d2c2a10549a1867b081e1e440dd80270b2616441ce81630051009e00482e30b8e5cac2a3802725ba06940df830d0332210a013c16b02050096003803b072a105420b96150376009c01285930b1e171c004972b0622569c04a93970abe06a46cd81a5072a375408881ff241d0096013819f034a00ec1ca81bb0049009e003803b072a1d343d386a70d3e171c004972b2c2a105420b93430a66151c33d8311037615ac0d5845f2b4e009cbd280430b260154077825280ab06b40ea807303320c32021c009000e105c01d83952c2a171c3a685330ad6117c01397a52e560c440d595a7082a4d0c2a382c50cf6103c3c881bb01d6010c077819b322208cc04c80790492058410b4043a5ba05fc0b58842807700240038417013900b602a84e0804b4b740934007804a06ec003858f001200343ef85470086012c0ee81d3038e00b404281a9007502160da97be805b0f8c0da81ad06f60c440598189161200b2021c58f0b261f7c2b780430342067c0f240438b1e164c2e48009001a4d043ef85470ade032c02181a50135010e3ef8009001a151c0ef8043052e0acc4d180850077157c01d4085853a0212065c00d0fbe032c0d381a503c9032e0ef8043056607f40da400780121f7c0dd800701c660ec35583112ff60afc06540078fbe06ec00380ca8087010c1884079a03a42a40aa8d9e808710ac20c4007804a00342e485c70376002400381a10336060c0c081d10832157422c83ab098a1f7c0dd80430b2a166410f814e808706ec42387df0b9214cc2e3800914de06f453f82c702864e4a003c025001a172429985c70376002400380ef034e069411989d109ba55ec2ae84592e5603940258079037e071413381e30e520454148820b0085078e32a845481cb1f7c0dd856f01ca16542cc81e481cb06ec01285c700125cac26e8459098a1f7c32a847b04a9001e3ef85c90b8e4b7463d812701ca09bc03c823303c61dbcbb286552cce001a0f1c2392439049e0f0859703cd027633d947f269e1752005c127001614146554025804a06ec04e983b0fb6032a04ec1ef001100960dd8009004a02740f782e505c20b8cc1d81e32ce2074c0f484dd126e06b20f1c1bb03da1f6c0dd800925ba07a426e8e8d03ee078c1ce8183059d07de25181650ba907bea7195590ba900960dd87df004a07b60b681a73112137202ac4b92fa500960dd856f004a4e4c02a81a1033e07b42c981e483db4b740f3c21f186d00960dd81ed09ba079c25181d5004a06b20f6c00903d302e4505867b2e89079e0dd92dd15a64cbc0f3842b08620b3a0f3c4dd09460024a7185d483cb3ecc8fe920b09d20aaa0e8c1a109b9072e3b587ce837b131412a41bbb23e00220b3c6bf2e0e209a0a7c1e103420ad20a1d30f0871049e285800a824b31ec4458cae8217184ca2a41098bf257e2083c0ff2c8d00ee90591fd090e00ea081c29d241d010e021841881cf1b743dc40df85f60b7a06ac74d055d030ea4782ac815f1b0c5df40a38d7e330204fc4070cd9025e29d8a8680f7184449d40758dc25272031c71904fd018639e85ba80bf1ceca53405d8e7a0e2a011c6db23f5004e3b78a7c801733c427e8cba8013002400581a9034a067c1b0816f02ce596c04f96bb2cba0f04a088069049209a413192610a660e542af85611b36557c03a84031cde369426e845b0ffa004c1c981e30b1e5c840dd82371baa1fbc0ff814d211d004e3c886a30d6a298c20c40098016004c01185c7001205bc073800d013e5aec2268dff08fe210a011c80f0a66018c3ee856b0c2628ec1ab838d013e1dea009c013001605bcb9885d5094e1032009c00b0fbe1054a084009801605bc0098395001a5aec004840c802b379c7398e008013004c00680090015004e005816f0026069cb9885d52822129c2518e0709ba025a009c00b02de004cb9885d500fe10343ee98372db5004e99e800b801606a400581a70046017c2a38015002643dc02e81f680575854015405f801606a400581a700460054009856f21ee4094855840d00ba028c07d973103da059441898b32115011e63f8c370c0e319a00ac395001606a403d800b0fba1dac26b87dd0ed601ecc1e80130016069c011985f306e04f42cb97310baa29ac03f84a307ca091402380f521ea017c00a92fd1491017e14a805f21e9017606d80dd230900ae20b952080471c0c005c0610186002c1ca80ca8017008c030840d2eea002a011c7df00160694030802b0616030c005816900461dbcb9880299baa07fc90e402380c200ac1858013001602bc20a954b2f0e00a41148d9b0212041c01192a900ea05a4a3f85d52e6201fc24e8da5080616ac22d832d03ba1ffc06492cd049a3794121402b801606943d1800b02d25cc4030807500560354a7d841503ce4aa4a4c872f0c6218cc19680df00ba16aa06fc041006e3abc2c79645266d03563c88444815f) (q (ReplayFast.packedGroup 6 0x169a1d5c77310a900e601c8c92874f1c7439085a481a7034c2769510873f2baca798b00873b0e7c185400f873a003a1cfc1270c0e5c221cec4e709da3e9a1cdc0f90a350e663b9839886b32f7c61f82351711011e1ac804687330514a8192cc83df1d84495400b801607ba1cbc3ad17210e562fc870887272fbc1d68b848483090414e8c78871b30ac1d68b86824f049c61f438b8926170a1c2c5350acd01be36a806e86f718443ef956286e717e49034369842a1b24153416b8e9205aa10ec5af04390d8633098e325b6028a1afc9d9086624bc34598aa86b718ac485893086af12cc6ef41118842044498e42f7a6964b9461d42cd859a0bda118cc8b04622bfa0f9c52b0bee07ca1a6c73f1a790d263aa873911250d16a338950867f4bb4636433d884e4cb2174c6bd05d10cc65a08c51075a2e2a196cc3509fa3082186c30d15dd0cae17e8af28627335c303860518650c3e1d383a12cb6292a186cc2f08462e1a185cb45171e0eb463742dd8ebe0b7217bd36909010bd636f866119b10bce39c98e285bb1d8416e42ed988a109463042eb977a34242a68d3685cf2e3c623854d18dd09b61368afe85cb0bf457a426d84da2c02171c41f171109ce333827285c309ec17040798c5601e2170c62924d9032614580c885bf4e1c6a18d7e85bb1d545e142db883e2e3a167c2d509ed0b2e696822f17750b261b18c98858f354496594e885871d54c4942c1856221ea15fc31f05d90ace3a286bf0dba0aca15ac8f50e7e1af4333833f108101ce314807285671824aff42b1863a0e12157c8c70df909be13785e6855b12cc96198528557199ca654295898212fc10c802e852317d420d932c84ff1b04214426f8f1e1a62115c725045509a69d8936f0f39099e3a28db684cb1d9c191938284c70c1c63c402b884200ac4924261a57a252441342558c0633b2129cbe718fe108457c424d999a16dc66f4241853a08ee61e84fb185108e62f485f0846708cc2db8d54846f03d46418637192508cebb08d2c84571c7c398872f1ad5087666985b31999085e6318be307f22d0a052c28f0149081e193836c83ef16cc2d78cb283bf077c63285fd188507c633389e683db1d0cbbb41e78e8a0c7c3f64071aaaa01c20f0d193231a186486241c7902a047a0dac15b266d06c61ed96cc835f12ec28c41998a96582a005c00b0331022e0458089121d035607e95bc804f1b3401340c984760bca05bcbdb1b0d026604c8e0f038e026405b80c924625d04c7b86bb18b2319c63f8c75155e308c63c875f0f1a14ac31484b10dba48bc43b8277129e2be4b7d81e7172228c45a340c99c1e48c4ba098f70d7631646338be718fe31d45578c2318f212c4314827b245d02de5338099038e383c91898f70e9a1a9429a85f102e2159c08b95a317ce31d45a389b9155d026604c81c70362299c06a86d11b6a299c0c1981f1d0a06bc05b92a90c2a03240f041b1838e026453380d514ce060c6ca8cff035e06c495495210369035691886a72582060c0d781b102be03540dac61503c102660e381b5013105563c78cf6813305545f28be317e62fa43c6852b0ebe07b45f085af0e8e02648e086d10f5e03f45f78b391b9a0cf493541edae822f744258bec82ab0d4c0aa86d10f5e1cdc07e81ed18ca31cc0f885f703ed07b63c781ed18ae2d0c6228c61063e1d546e641ed8bfe07b40fbc615242105560aa8c65191231cc6178c550bee16bc9b5415583ee081c0aa8c5718b62aac60f8b430a9231120aad89f0e6e0552103cd612aaa1cdc0aa8c5718b6307c6228c610bf616dc9b541558ebe07b40aa820727e23b4c46f827d180e0f348e042078f1e31a45a28c47063e081a0aac78f184230740aa8b3c83cf522c09885370aca523452c41b5836a31946448bf303ce03f4b918c2f2b463154a1d8c4283cf07fc55d8b5307ee079c62a85af2381079eba081e6836b639c0da420983da31142db8c60836b06d40fbc0fd313d06d60ff81b517c62aac5a183f703cd06d60fb8bef0b6606d20fbc1ff03ee079c6b7875f0f1608245a08b3d169a142c6d84209863e0fdc10441e78a32079a104caa915622a942d782078a4e355a0ffc6d303ed07f62db862683ef1f743d641f18fe234442d985af1a5d07b62d985af18a1071e0e38a6703da071c62c8be718fe31f463c8c3725ca253c3f496f3168e568c62498cb2baa2abc91c8c2283df002c6b641ed838e299c3ed91c7038e07b4a9195a303ee07bc90a8acf07f607c20fbcc63192a310464384f3193107be55483fb17c107b63ed929f038e48e428c41e9a4921fa466741e7a382434c30e91bc83cb5a4c0f1d60302f1077e30085ff1865075687b92150c32486a0e9c0cf05b9071e2c287d9038d07465a283fd1559071e30a921a837b31f45f383f9168d06ee2158a76836b2f7c3138bdc82ff05fc64941ad972208d45f3410d8c26618c0a286ef021906866498b97075a2d320cdd70917ca2e3c1178c6e8333332427d8d028303010422580b9032d05fe2278c4e82d725444318953273208540b1d243275a0d520b0d5b72496536a0aac31f1b99053e3ef8a8082872fb411a8b96824f2e241d68b3e822b1dccc474111a57a5bf2081c52926a503be215831081332f942fd809881d7108457840e58bf6486a065c42f2e4d025e0c28096813b60fc61e409bab6e) (ReplayFast.packedGroup 6 0x2034b49446d89f6008c61643eb97e2008e23683f917da548c1fa802300de2cca011c46d07f22f7c35f83eb2dda11b43a283f92a460fd426281bd27d22514452890724c6494405382fb05e2008c3b4827f0bea22d21f5c46d07f21d14a91829717be11ec59981bd05a71b2c37487890c024fa44a2893d114a22bc9199263277e4c4c3d983eb05a61c3cc6d447baa460fd4037446d88ba2d145a68b5108da06f4a9183f50fb601bc22c8b3288db11b45a1845d316a2d12236d523037a2d3422e8b4507ea2cfc037810f0bfa1464308920688bb2cfc59c8b5108ba64149938b4c88bb2d440de85f908ba2d0c3ef8613243511764c18987037a2d3c259891b2632239c46d88f51196180c29587390eb216cc6e789d90b0618843c180dd0a020534c6a42cf85020b3a22dc529096250e222cc519132901bea3b975f094202e4aaf962300dd11562fd88dd12a61c442ef43a78b460e9c29998312859114e1fa8352879b32145a483ad172502ce29983cc814b02cc052444fa7aa465a226c375086a11340a69514889b207c41586150bae05e2220c5fb17e504a60948c72850f0a1c205844088930cdc0c3940c850f0a1c20580b92a5501d613b82fd00e9111612d93368883060cac642af8dc2198415791d2887f1d84c8344338d9620ec3ce442993d627844ea899113890a160c6828485a30b44bdd41a38a661d340d1442587ee0fc2167c763059d108e3a68bfa881b51746a84365819e037427a40918eb24c343c6873d0a4e4bd445e80910bbe0d9418f86971241024629392f5117a17842ef97b3012203fcc0496828807307c1f2cc2b184617fc2d98c292e6a3092096c31f07ee1cfc36e875f0cce085424d89c913c602f413982e904b20c1409643e18eaa07c4b1043c78a6605b21c0c6eb07c10b3e235862b0f1e14ac25989210c9e573445582cf0d1104563ab811486cf18a4333890886cb17dc295930d0b5e53d42a943618d7e28a217ac6cd0f390b9e3af88770c0a14ac95d42e58dbe4bfa15ecbe507f62ab215dcbb317e50a6e1fe8aba80af11ac02b428987f22d12125cbcb1ac61534608424985ae3232114c2db17c9008e5f78bed17d62f74114802284870b9c5f2423f88422bda11cc603143108ae36e93fa84532f7c27e8bec83cf14ccc2240d58e861d046904037806e03520d4c03712d5068e01b8a3a832f00dc1b24191806e16720c0c03713e505be01b86b882db00dc39a41698eae0bd20b2c6070a3e4eba0a4c361171104fe965960a825b14b4b53412b9166145a094caf708462e3a08ac62b0cc20afa088d55717d5041e1728aaa81ef4b6cbeb40f187f2079a076c6eb0221032611c932a818b051408a40b18de20322031c70d00c5024e3608dbc8107625c040c691182901de3a38d2a80af180c6e340538d9a1ed2020c7471a3100de029944b1dca00dc020844b0d5e1a8402b81a309c6368c0788c05098e3b1a02bcee51ad200dc0b680410896203c2ea84a7078e3b1c60289ab0a1613ec67a4053806e1a8438f82bd034a1ebc3ef8ee8806f00dc3188403006e58c4772403780ae010401b844b1c52014c07b8547101e05a4a258ee5092201dc26283c7032e129cb5c80ed2c4e15bc0408e110492020c6fc8045029a4fcc08340838ade01042c998d1018a3b8c75d8093111a13bc6e1407780ae03dc407944b0c6a18cc041881b00ee04ac09881a9005e08fc058822880ef020c02b80f728963b94094812d00ee23f2096c80f0d4218d43198227044a04b41b382888253010422594890535020e020805701ee203ca258ee50922151c22586a10c6a18cc38f8ec7025604c40178083025210a4b1e8ebb087620146d181a9027e02c43d78e9b1512370c11484e929122b0a094cd691dc903de714805300ae010422586310b9651fca49856f2d1a3b9420680f701022a0c2538ebb1d8e10a4c918df9029a05241e38128829301240208ee5092200dc27d84c70496368c44b87e704b6095c736972d1c8d04a66028ee481ef0104b468ee5092200dc3188635029205a40b781651bc23a1c6fc80f904ba146c1ba83810486396a02bc04108960644318872b045610942069643289618d476a956f1d76012415d854f1bc206046068a4d018a03dc094822900ad0646318872b04561094206964300821c9439786a11daa55bc6028191086616bc2a7943708a237846a583e50b4d10ce395822b05750646318872b045610942068e291daa18640208433286e11446bc947d0322357a219c72b04560aec212d44b1dc90f961d292a8857b18c433c872b0456010476a8ee51bc2153c15dc6311a3a18c468f429b8d621a8415e9657156108fe35886a1057601042258e9b1cda3b9472394890535015e1f2842500ae3b547238ee51bf23aec11f88232cf90f961f28040884b114c21244299dc63b1c30d8e28884b389c0a88dea881b31ec4458cc48133172c04c440393d627f432f89f0870b14d4a3783848707082490a43618a2a30fa19cc73906c1093619c837d0705087610e824c868f451c1a390728803608c3d343e5890a123c75c43e3800e00121f0c7552b961e0a1ddc3bb2e110f7e18583970bf2049a1c1c38322750e361c68b3c87bb32645a883ad17350f6e1de8396879b169c0d58562877f14cc2b543bdae121804093439798f60e5c5a343bb8eaa1d845cc43b78a66))))) (q (q (q (ReplayFast.packedGroup 6 0x4b542bc805b11e223e424986172632230cbcc8a1508c2021c08c8a730022235441785bf0aee54b40bb401181b200c444e88010a2e02a427584e725fe10f413c801088c314a42288a1502ae1542202cb5f16e22dec2028b6a88bf14a413d831f07b221fc46f85e488b7116c207930708f610bcb84445b881e04143d8835286cf459c3e3916a820b313c0168c4b020a3122195c311232e07c61958aa8820b07c46238c55155230c4628873b32361af43c685050dbe12cc1b382e904ee08540829869168107c60f88c470dba1ec462887dd1152199c4a989072b7661d460e41f18d7a311c62887550e76199c0f8847d1232225431f845b16820854554445b88120ca43c041f198a21d5435e89cf13a62aa418182fd060a041422d8b4108120ca494a81f131d9116e333873b0eaa1b7410a94cb136a09cc17488f102ba124c91998ef2549105e2858d3e87571d1439c8b4f001a324a1bbc0fd17f50d0e39e87610f1637341bb8ba4844f142c4ee42198a56181403c41ff8a4e18ac3b188c880ff05141cc9493075501c63a393eb0aa100b636983a51a1a00b2037c52918a900b60ff821931f2383c0378be117d22fbc038984317ba089c016406f882e63e4707821900fe01c46238c4b18a22d040378c31183a13cc46c8963188a246457988f5316e58445c54071882e63e470782190686116c22f850500e1117e20b8c3500de306a038c41731f208646b0834308b61cdc36f807118d2348c61082e930aa00b222dd8f91c1e0864c21807118d10d0e7078c8518de01bc14e8519187e30ac4cc943b2daa1194af48c6080ff63e4707821900fe0d0c22d8c2b005a30fc28281093076082222dcc85080a30fa1a1c07f31f2383c10c854d06861314360850b1a7e12044ee8bd0868701fcc7c8e0f0432089c016844c844f0864c7c84171c1e616ca1b8d610e6e1bcca5f84ad3076172c61991c11da617dc48d8759044e040c46d8b4906862892113c463280e246a03fd8f9082e383c10c86d31896314422d8c1d017200b4488807f044e30c44bc84f330760bb222dc21931f2312c35e8c510f1e383c28584b1071e3114c1d826d0dc20a041b3444db0b6306a214d83f1d66121a201d8a911a50f262fd860719490d7e17d98668633050c6494219843263e47074091916e024201bc773006d0c5e0c298b50ad90bbe375842111522fba142cb8b17c208d4628421f880630ba038d475030a184439085ec805b02e4c7c86d300e25564aad802c843307fc10c98f93082087c0bf8c6d086a3b0a112c61126ad0866c2098f9043205fa10fc21f1852324c61e9437309507fe20b81fe843f63e46274219882e1b4cbe780b900e201fc10c955b050625e4a954219882e5c8c05c86d3177200b4b4889792ab101fe03f955f005901c605c8417263601c4aaf957a841f061448e41bb81fa0ca40268750834f0514bf441998bfe2764a80934a8247109c9b340df8dd65002015c3f70055032639c835e801f003c22640bb801e0a1204cc00f013102d600780c880db003c0dd406b801e083a034c00f14f1019e0078a7480cb003c5334051801e2982027c00f14bd01360078a5a8097003c52a403f801e294a017c00f005d00869f8850b11ad007e03a887c803b1b0c03a401babd65a7a00cc6bd13b5005e363845a801f003c032806b0a41003e00b8a0d001e27d44f289eb0d7a0064502801b003a2784a3b89951389007697c89cc803727ac35e89e500ca013c00f8021009601a40358319044a465c00e897113120bbc00689cd007e106c230860123ce449431d8198803327ac4f280650036007c034804d06322584112801d13121054be780bb0031013620b98f925be27544e2984313f900764b08215007e449200bc9cd001e005c028804b1f66019c4fa804b00a2087c026801d13ca141402891f900963ecc03280690c2610dc0028317232e25dc90240179a020144025806900d601b44fe8681002e25f44bd86611f66480490784e912e5005e0348d0100d627f4340804b13ea005c7d982d50039005e68080170cc228d200bc41b009e012c00b406d88361e4c032804f009601a417782191b3a1bcc238816e809b012c7d98051009a643c83d4067a3a213a48e5401d80963ecc028804f229613a48a8400fa36228140078065009e006c010804b00d201ac4fa801d0fba1f1c03398f9063202ec22f82ef12e2291c4e240678c2234042fa8237085100763ee97cf0da2003c4fa806700ca013c025804d00d21f1c24783c927720074c7c974106320bbc4b8806d007e048a00ed3b900d2019c1e48065003a00840358133005a118405c84db0632037c707804f009a54140d380b5024614144c7440d8dd21032007c9cd00a2012c007448f80ce01ac00185d486af1ba41ab448da7ba1e82243c6df2bcd12162fc9388801f003c7d7448386225e0c8cb41e180060782240cb99170e2e2cc218b9288ff10bc23dc18328bd11b639f873b001a2dfa226c0fd14d205b2130c27b07f609841e944398ece07ca1f5c039042f0c448cb417996862e341d68c6082771d2cc144023837a548c1fa806f0a3204ec30885190276008c0bc8d7118a505e60118c41185a2874c5a82168277008cb7a952307d651dc2eb8c410c0211b40c287db215248341e7860f23a2076c0ee81c921063eb4878844d02f204ec21c882f058a) (ReplayFast.packedGroup 6 0xb5e0b482d6868b31146198a1918ad0cce0068b44842318a410887f880371afc00d419f833e5592192c1f1189d08c61188b96854350dc15042ab890e618466042a18e7a1d542fd815d0a522e9418d8ad507520db445d97e684e7001c2e541658e7e1d543c585fb0a5222a4150834481071b7413d87550bf623940418953129e1774c6941018dba0fdc18f873f0eaa08544e4866702ca278c1748273076602f408085110a1e50dc6eb42a18e2a1c5c0414293896209ec18f86290e7e1d543c582a12b9a243c2ec92e0831f199c39d934700be09cc497831b041a22f4bf3837082cb0c7c155827b07ee60520a3c1650e1e005a019c0330735004e1f7818f0d5a0a4c009814686135d6414342d38b9e0b4a101d4530172080a147cb0505172bc437492cf0eaa2c02105d2490c1a56dc581802d151d062e19480fd06d62b2c105818b009d035e06b8308834f14a42fd815d00f203b43af8c8d16023184057c0af034e48a4145828f066629c212ec5290bf62b5449688bb0e7a50dc2a68ba5268e05742a9825d063e0c94ac543218eba26a2182c7591da6519a181c94312a2513217cc8bb117e48cc4a1944c85cb3c2478386171e190afea24910d0696467215ac2b519ca17dc66e42b58bfa17e469a42ad811a056cbdd42a78b5a249a152c73912a2253c47a87e92922264a14dc8b925b22362148c311089d09e620c9523238d09b60ea8a3325b909963c78264807b1d2c01e424d8f1e34c211ec10718bd02be21880ae81530c9c05442138e763caa03bc6c700ed027e224809e8423225415a41b38f1e0afa0bbc78d055905763c68dcc825709341a340ff829a03fc02280dd2b1d047636e86df1885046e36e86df1a0d04661b29336822f0a0442d410984fe251207bc6c101ee575206cd42d25420eda057c6f1047a48a40d382f908ee031c03440aba59e0a443d940a99b8a555c91481a7088e5b62048c6db2bad02262a1802e80e3199c10a82e880df24bc048892c808700b455d403d823616e42a940178f1a0f12008c043007a005c0088bf30fae0a1c241405b8556225448c80ae808700f45a98c970d7a00b41368c9b2f065e0455d403d807a010cc2c97088087005c5f9403d802e2fcc0088287193a1b145a98c5500b605c401e8043159100f60b886c507fa00f42598c4280b75384b84404389660a6c01e4017802e2d4a01dc78d09660b9200bcc970d7a00ec0218017109a2aec10a83f70549005e00b8c54808731540088c7f00762c9402186bd11e2190c430831f098a2aec10a83f706060c14a65924306aa19a437d854f0236042452080aa80831f6c241403b805a32745a98c55164a1b141fc879d127a005e98c803b18fd004662a805b080a14a4617802d0022010400b979902e250341979708802f114446e8017114a04746c2404180b600440168c2f0a521014b84832f281a05c4bcc80171a0d00460088bf2802f11443a488dd11b6237c9cc88bf128e52e42aa834b0865004602d8011080a1d240208639002e24f4037802d2b36332a037c017127a22ec4518011008218ec20282130c7200d418f805b052e1d24258811918aa14a4a6e8a1508c2154426480d90696125c03787ef0ffa59dc0548089110101be0168a8c802f3154202801100b6010461784b1263218ec1088639006a0c7c14b87490c521e3429492452f3222240b9817500de01c42be85770fee005c2a888c1117e22944a194dd02320364b3b8a8d0fc101c603784050022016c0208c2f26325e640ba8173063e1d24314878d0a52222492284b10c76084431c8035052e01c400b8551092a230445f88a51286537408c80d92cee2a343ff88870fca1fdc273864708e501c62028011063e010431c863b185e4c6492287490c521e34294888900de12c43ba8071099222944a28119193901c60088497080a01041098035063e0f2c3a48071023611840ae88c510d25bd41a840718c2e170c46888e30c1613fc54596ea80df00b402d4041985e045c020869b0d1a101418f805b052e00443a48c550c521e34294845100ee283ca5c8a11322a222403888f90aee1dd445388c30992118406c8403071501060378405063e1d24314878d022e0104444411780b6101447881172972315208cc3f90865045e08b802d1995045e1fc9324808330bc00886290f1a12c436392ff18aa114403b94b91422645402088f9092e15dc45384c901b21bd4275812a815709ec1fb831f042a1b2429487490fe61ffc08c80ab054e213c426886302aa49a41a795b70eee0dfc12740ab822e02aa08cc27b07ee0c7c10a86c90e9226e443281750155045e1fb8087096e117a02dcc2f18aa1b1c2028abb042a01dc63f4011985e004420287490c521e342588c550a52133c228893913224b542bc88f111f24c644619799142a021c08c805b0b6215d42bb843d11120c7c1908a8b3211016e202801118aa24e44c887490962016c06c850b25aa23c498c979909fa045cb3b81770ff5045e62a893925aa23c498c979911f2230c50a811702e2029c13c83f5036509e662a8529080a4b5447c88c30af2004413c88f10f1a285423187490c5226f43bc888888c708543898341136909e629489910af21d24258805b0a16124c96a88f91186118427e85c311a205de471860a802331546178529080a1d24314878d0962114436389391322)) (q (ReplayFast.packedGroup 6 0x16e19d805a8103000419d805b0e9a0fdc18f8011013200c4162873f0102020c64140818bf60fdc18f87550f161cfc04d88e50f66020410a854707ee09ec18f873f0a4a14c429780a7109e21ec475836927860f6404380b32486144c47d83b3076a21a406b8355038e2172059c547089604dcc7540a7842a22544318162813718a44a8892302d5026603c802d002200047078aaf18ce2f9c1fb87dd18f2585436e8abf18460a4c63a403180f200b4008875500622abc5f3842515f100c6018807900221d54000809b01322f941778aec8137624c14540998062004445c80ea806301e401680110002253c9248099006217ec5f28af70842026a04ccaaf17ce094cadb403180f2004400080a7006208fc5f24031814e00444a8802d0eaa040c018831f08422a3c57983f701322bd4295815515f502663a6802d151e14cc0b58afa806300440478079005a1e4454f8aed17c21bac13b874d06a60fd405980310a660262059c07917c20d4c1fa802d153e26cc008894f25ea254447a895310a24e643aa873f17c616cc17393f113b22fa43c1848b0231029e008894f24924bd44a888f512a621449cc8079005a1d54000873f0136040c05380b313662a7c5768be317c21bac13b85b305ce4fc44ec835317d21e0c24583f502330854364866f24860ed429f843b1bed02ce924802d0165026e04d8be4814f00444a79249005a1d5408180a7016756dc1058aa908a60fc2053c0110206023c03c802d0f222a7c5f0874d06a600c429983f501330c6c0b58be8811f01e40d680110132023c2d68079035a0044000819b0bf6040c142874d0b660fb4a16844b005a07ac4a9939924860dc2047c079035a0044000819b0bf600b40f5878b0676023c05383930166253c08c82e3096604d431483cc826b09ec1e186c9079904663748358816701e400880990359029e0088079035a1d5439f8783125a48cc04cc8b906b1023e3aa873f29b605844a88393293501e600880010e7e0cec0c19339081e4c7c22d8e0f303e50dc03c85fb020501e657b812906160e02037c7550dc64d2c4a98951120623d4325877f08ce0a9a034c5f700dd00c63b983c68023000419d8c7300221f740344011805a2aec61786cf18fe00046399709006231943b98145263e2fcc1fb827b063e023c19d873f0f22322400882150e9a0d4c29980b30a1216b42e385c9209237fc1aa89b910ca275c7ee8867014e327c5e88959034a1fac13a8624806300c46214069ac2a0042018c00118e614ac63f87590ade5c2498f8bf3063e1e3439f8615006230bc3689803121a237cc1f8c550fba4d82018c5f71dc209f2000c73f034600b4c5a818500d600045f9970915763194621878f063e09ec2d98759005630bc36780310dda1b94582856d192100c62578c652e121e4401885f1098212fc03480790e9a05b43b8835b192101e66328c550b96149c76995cc8063149429a93b32b9900ae0c286d109761f742004001b16a068c0ef806b030a00b439f878b0eaa0d040008be318662aac18f86e91aa209ec015895315ea15b462e862b00f247642929255183d00061a0875503461e2cc5a81df00d60614016833b0e7e1e442d9813524aa17c42f6821f095a130425f806900620fd400087150a4e02643a6816d0ee20bdc4a9895111ea1e0c1d983b502322f7c5538c3b04f61b3cba44119b16a077c17b89550fd6254c4579255043e1ba449889ed023102666188aa9081a2f82018d89f06a6026438e81fb03f207240e1830e8003061409a85f1095a62d492a821f034616cc1a083750eaa077c035802d0e7e0d343748d5109f6254c4a88955114a214445788cb11ea1fac9df85830f0618941d983b506ca0464b2780350062000426589af12b60f5c42c82a2826b068c2d983410eaa62d40ef806b030a00b439f87210a4a1ccc393989f07ea0d346a881350b5225421a6cbdf063e0fc403c8af10ada30ea09ac7550e7e35444a98951129e215c4658583026a0e8c1d0822d083610c41a68a9f15da244c5f6434d863e609a1a0c75503461e2cc5a81df00d61cfc1ac86e91aa2254c4a88955115e23d43f583ed0b661e0c1a683b3076a0e4c4ce8119063e149429a93830b960d0208cd8b503be061492a85f1043e12b427d8387009211a408c862487db2f8c11a8b8c86831f7476e41a39c1e06143ee8dac80070f8c001931482cb36ec0d1415d953e0bf457640918eae0242081c7550e7e2e94a1b815d068205943498102862b10bc2078183296a0fb435687290629016e02d840287371cfcaee94ca80b731a410a8c6f00b60c2c5c7875b136a31b202dcc6918de0e6c636840500b62bda202cd2318d90e6e3648c67073631b4a6588951232330461a439b8cb6197c1cd4403805a2ab21fecbe917de2ce40388a9e878b00b45554011802232221dbc311067e465a048c6610121031e3b781810762062a052c0c701490e962078bee8737555c635412d98aa31446228b4113a62aa45f0812d18950e2e2f783a486ff5c245f78b9919261b74bdb802d156d0dc65f482351725015e3b1805686db1afc3cd89470fd6251448385050bfa121c66098730c46096c24b85b531b90dae69d88ef1a9d0d460068b4e84ef09dc1408a9e84d700b455b827704f62c046898bee809f00bc027826a869f0524618434b847a465a1a3c33318d9) (q (ReplayFast.packedGroup 6 0x1844008401f867600641ba83c1003a00440168001156e2fbc1d28c85042a007c0149115057e0a7c7ee8f23033a517c3e387aa8053000419d8b81085a00e200fc01d005a0cec00f82232b864e5cbda82372329007e00083a517de01ac637802d156e321410a833b00320dd41e0801d002217d488082bf221a3f7400f8c51255264548248c2b06fa61d43e3911a803f31ecba08c9318564d442859120803300740168001156e0cec5cc801917de0e94c2c95d1190a00e41888201042a440200cc001005a2adc63d8c850d92006432d94cb112a24646498cc1187d00660168001156e321410a86c904f60fdc18f8b9913f631ec00f94cb093602f44de88fb112a096442989190a7e324c01c824f2aae143c00c8c8c803f00b40008ab7190a085400e8b990eda08dc3779557076200e41889100803b000464d80110bea00b455b801d17de0fdc03c8001002217d400f8c8d193600745f7831f005a2adc1fb802918a21d2c63d81a701da31bc18b8b008053326c0168ab70e9a03b45808075173200c4057922900fa04bc23c401f8002326c00885f5005a2adc4fb89fb003a017c5f7401d80020f2c035818318de00a422d401180b600b40008ab718f600740fc8c6f107e007c64d80110e9a4ce41a98bef07ea0c7c0768b0100de32340188079973201d620f973f249623b2037c02d00022adc4fb89fb00bf01bc9a54031815e48a4aab8271114100a60008c7b17de0e940c1931f30422e640148b00803f000400e8c6f005a2adc63d8315187e2fbc259801f18a260fc46e88e1257a56dc20d8885191a18ac37298fd1925007e000831517de00b455b8c930d8600c46468769110a1bbcc1e841b1602007cadb403198f600b461f8c930a0a1b7c55b86c3003a31bc259883f0f1a09ac322862b00621a7463088b12441016e0168001156e016c646805f18c230fc649836b190901be4a58c8480bf000402d8c8d00221d340168c7b003a31bc41f8ab70a6600c499c8c9b06a62fbc9a583f5063e05ac64240318062324a02dc00100221d3402d933906a60fd464d8bef063e31ec00e8c6f107e03b45808c7b0fba0dfc9ed80af04d9016e63d802d0ed25154649983d062200e40f040358c561b8c1c44011800200746378c7b005a20fc008803530760c4401c9192806b1f7490d401198f631842fb8010803b31ecc5a818518c230fcb5f85fd0023172c104921080030cec39f8001002200b423f8be717be2fb436f850507f9004600e8001002209ec18f878f0e7e01bc361803500b6017c7078c3718ee35c436f862b0cc2319c2b884b30ff1017e000801104f6007403786c3006a016c002831f0f1e1cfc2d9805f00ea01e461d8d710c561984c288c3080f318442d99423145661ac613405f8002004413d801d00de1b0c01a805b0b660ee418f878f0a56017c08a8c8080eb30d4a118c6a80b731646198c5d0a0a19844ee8cc1188a24546b8987b18ad00d6008806f003a1cfc01a8c5918661b7c282807118b500d6000801100de016c361827b0f1e1d6401a8c3718ce1b7c259852b042231d202dc7690dde1b0c1fb827b063e1844c3e8d81110a106c1e9887d10f601d41588aea806b016c2d9875900021da43778645003a001400886c3052e0fdc18f878f0e7e0cec2fb852b00fe017c34b862d0c5e1a3c137817502e601e4a8f988508ce29ac32c865b044627647218935006a241c3f18cc10dfa2264287846e80f3233445b88af125a1dfc32d865308ce63ec61c406f803a000418f878f0e7e30f462f8c7900de18446368079191601fc3148c8280ff14ac2d98759063e1e3c39f890d119e547c2338a6b0cb606ca03cc52b0eb218aca0e890080df31e40008011187a007462f85fd0b660cec1fb827b063e1e3c39f8079191607fc235806f189e2bfc3a697ab059a0f040d091a880f30c7c377888530ca106c5cb82c107a501be376878f059e07fc6368d71189d00760008011052e0fdc19d86133076007403c806f07520eb403f81a119162bfc21a85690dce0e6411685ad0c9a320a03fc3a90c2601e4c1d8031316a02045c5843500fd0206c1d8311286e020402c985b067d02061d486130102463c1ef8435073102061d4861329260f8c08683df22d501e6707803118f101be0008011003a60ec03c8aff15e22bf403786c30a0a277457940798002004400e8079191656a464140798e7e00441fb8001003a1b0c4e482fd01223202018c00300610076c1d876b07ee09ec18f86ef2e66618c20d83d310fa21ec1588aeb003a2e5a037c0013076184c0188003165256a4593403182ca4a840f34011802200b45574011802200b45538aab156a13cc55840118002184cc1d873f063e004401698b5154e2a3c55a8aa9155a1b842828003096617e40b283a703ce051423392a1153a13c420e82b1115900463c7854d002200b4c5a8aa7156a616c5564011805a50dc54e8aa7155617f40ff8ab51566616c377987d1559000601680110eaa000403c808f006202640378a9f17ca17ec0818be10e9a020c5f480810735020e2d685b317c61dcc0a280af01b1020632d865f022101be00880990062023c016875500021cfc18f8081155a17ec0818aa9156218a40378aab0b6614ac10c81b3301e2aca037c533015e2acc32f806e8103004404c8081010617ec08189d3189e040462540838002) (ReplayFast.packedGroup 6 0xae18f878912a2253c9c187e90d0d00a670783e707f2149c3a5856f0b5e53142e58943005200ac769826480570fe4a6289430f120c7c09d874b0ade2f4c015875305ba2f643778035005a1b145c9403587f253144a188bf0e96341422589470fd624f49349319063e0f4c755869b153a246c5e4975f174664045d8402d88361f4c3088bb114522f22015c3f9298a250c2d7831f0f12149c3a58ed3270500a61f383f9298a250c29387890ade172c2d78304803f638c4a28907115e1afc2fc85052bf648ac38a89b68033000415d8c9c802f000413c40118002318a001c0010fb60a42000c001000600b455a40018022000400180748003007c00080170ed606ecc1d802d001a383cbe78003003230745608a9103e22a8c2fc86df0502024a00cc001002e60ec016800d1c1e5f3c00180190d8200a45628039085100a60068e0f000600b4c2d8aa68033000c0168aa4802f000c03e83c48003000c01680171c1e31ec2118001152d005e00f8017000600b40088ab71526006420a82a0803f000c016802b15590066001802d00222aa42118a92802f010c001c0110032005c03e80031682311462a97cf183a30c46248c4f0056311c0828be104f600b42fc86df012660ec19240038022006403e874d003e00345a18b4f0052000ca16844b167e043c36f93d31691007e3a6802b00d6325c63c8c9318da317cbe781310a6630a41df8ce9190612c422581ab0e7650cc11b823b2b8d006600b87b1003200446278bff06a5006600b807d00321b74361878b0056007cbe7800d188e3074258850b08aa2294483980526c60a6403c401f80221ec400f8b4316822d242fd874d06a62d3c003942f1335006600b8c49001a017a00bc0172f9e01dc00b92fd003200d4be7985b00d500d600097cf167d006600b97cf003d005e97e801700fa00642a3802b18ae308412186cf005631bc610803518da089c4b38c6a806b00ac6108c6f18e607f461a4019802e4bf40158c6f005630841e5807f0031007e01580111689005e00b931f0099005e97e801f002e004459c8b4f0eaa097200bc01f002e00a200fd2fd002e007c5f9841505422fba00fc04d25fa005c048827b0d9e12c4294802b0f22105400f80a9008e177c46e8099054200d46464099992e4e6c644401f882a00b43ee801f0542120a00bc01725f90146188834a802f02443678051002e089c04c88dd013902660488051002e1b3c11393992286320a00bc62b0d9e324c5f786db04f6005c61f4051809a1db404884b10a522ff42ef88dd00a2324c64686ef04fe30fa03bc011169d01465fe943726d6105c641404d81221b3c2a392fd013e01440268077014e09242a3822702fd01de026854700fa0bb2026c09900a2027c97e80910d9e01f404d876b009a083403b8c851906089c640409b8d9e318462e822718bd014604892fd0132026cb84404d81fa10241948181009a062c028409f81224bf404c809b0a8e01f404f970905da029ca1b984b0291029e0168c930a1660ec309883f062200e428c9186813f151cb8480fd065249dc204842d0ed200ac0538051013e0482053d70108120ca421680fd24ee1bbc016802b030e0fa406381208137026c20a82a11925026e294895711be25542fd939b26222e4a04cc01125fa02640488b4f0bf602fca1b834326d62cd204cc5470052004423f83e68123151c0928c2b089a30a2010c5af0bee0082047c50509ea13c415581128107143c33486fc810303ec956811e80fb01f402f8e0f001a31e203ec07d010200ac0088b4516822d3c5a6985b167d020603e80810a561e34be7856f0412020c04797cf082a30a46158759031e3092047c5f726d632141c78c8281073144627838f18390206be7802b188e3084636802b18de01fec218c6880fb00440158347002201f403f8b4d169e2d242798b3e80ff5f3c0068c29192e320c9f888db1926232c47a85b30426547c39d89d9272a322a03ec07d001a642c61e407d80222cfc03e841b00fe11ec59c407f80222cfc374802d15261ec42b7802b0c2a17dc13d807f043e1b3c770817680ff1ec43ee961480fb1d7c29597de808b0124022858680df232c0c9406b80222d3202dc42f28d900aec5a801100b601f436e802b00de1ec43c58b4318665f3c0068505005a01ac10f8c4515562f8c36082e118b501f601598b518bd01e660c8c4a805701e4016805b0f621f742b7806f005628bc035818506ee36b40968c4e805700ac1f2805a8057016c3d8802a80f3004402d87b106ee2cfa03ac02d152501be0c28e0f0362105402fc011168d016e02d805f1ae2383a02fcc7f00b7016c0148c43082a62d40c297cf043e31940d88c892876315202dcd7100221844c5a986b07162d0c59f8b3d143a2d02018d2070f8e4732014c01116a5007e18880390fba465a00ecbdf15e210745c4401388365c9c0a281b7315a004cc17801d034a070c8e3921b21560f3c2208024803b08a46394013828a06dcc5681a50386050409e8133262a471c00e8013045203940de4013828a0f040db81bf038604f420d9727161260841f78013040a46dc1ed839f1f6a0b548ab401d828a106cb939708803331b40358bec802300046428001005231bc0168ab70d921d24314801f04f61e3c00c831d003a00446498613187e318425986df0a561d9cae64029803a)))) (q (q (ReplayFast.packedGroup 6 0x237c98c88cb11ea251c473946114f6022407cc7390a561d6406485b32a3e2114c4286210c3e122c0ac98d681bf31b40058d71267e040c63c8c3d0a3234e4614409dad9a14d407e81312b4610442b58385195901b619798bb031a5384241405781321b146b3400b989e01b4636805718f202643a1800b192e529462f400b8a5231e402b806d001602643a18c972a3a1c6c1908b97244e322c4a780af01be2bfa02bc09d00ae037462f405798f201b46368c3d013a10d42d7805702c2322a06ec1051ba1027600583cb02fd01b604e8c9700da183c0058c7901321d0cbe08c3d05a630a204ec06d0016026409b8aff030a61ac04b8d4d18522d3420d989a80db026463c874318be16bc0368c97187a17f4a1e986b185101b663c800b013230f42d785ff0a4e1d7c0bb87430606232c2c180f91412513c92e80dd25ca00ac43a400b813231e43a1800b07ea2fb40368c97013a31b4bfb860f187a317cbd181990355027604c806d192e2fb463c87430a5252944d48c5f0ec249845cb406d813231e45f6807b187a31b42fc8a190d9a610455a400b8256002c0ca80990e8604dc03d8aed0f3e251445788a500f6300437686111472175c04c8c790f1205ecc35882f17ba14645fa88010d964efc25784cd1d9249e44d3400b81321d0c3cf893d00164c6463c809d18d9002e0ca817114722fb43ca809918f21d0c3cf89470fd624f49198103238e069ca70828d2ed610ac0c4806d0e660cd414a816f1aa6497492a800a82df026463c87430f3e24f4919934b19161bc40b786bb035e1d8444f8c3c835f06c45e041a78372183c9739597035e09040d041958256069c0818bed032a42aa0dccc79037206ec375898118bd06ee59092e5162906e62058040834f04ac51c809918f21d0c03d879f128e1fac0d38c0924ba61ac5fa41a780f6184451c818527f214645fa90a4825731b4294809918f21d0c3cf893d2632121461e40d3a4c204acb81810301a506661fa809918f21d0c0328bed034e5d7c0cc8c8282ff151c0bf40b5831a02d20dbc025260906ce3a2801e83634b945d740bd98f6318405e8bc910722ec20d6c3b3292d06ae61480ed131630ba0d3c3fb156906960829196834704bc70740318bf200c20d0c1032419025647089490129067e08280510b660faa0cec00d002d00c6018920a827f04fcc904199ab8a112c4c6419389e2119c0f3418f8e722d3a0c5d2f50fd24f1c2424187829e2d120bec73b0cbe06620bbc74305f2154a01dd319096612142fc85e30e2a0f4401d417591e64fa20b6c60d129e0fe434a935b247d034e020808d076e0c448cb8263047a034ca8d416b852e055a0b2d2f50fd2025209dc13b188d057e00b83b700a2023402c800d0d7e08e4192412b820a016a088c221007103ce131823d02220cfc68580f280b7060ca69402580b61db43b48753025631ec0af873930920e5c63b8c37004a31e20afc039025704acc20876d0e5201ec0af818329be0594075415f80b61db403d874e825704ac2178183020a06e20abc10507d504ae3df876b0256172c1c1412b8eda1dac393871d0256057c0ab856682571db40b5840707821efc3e487690ed604ac0b68247048a2c241c8819e82db1ca40c194de82d71f24394964c82af33a46fd405b8eda1da43b5872902ae3174630873900b62aac0b58af5085a0fd417a894311ea101c0bc97ed18bd05ae3b5805b058a014202dc7290816016a0abc76b002101460828050827b1d0c300889282172ccc07640d38e8a5292067c2b51ab209546a0408d8222085a040c6df2732241c31f86fd2f7a083427c82fb0405009636f95ec8027422c0098145242a3b9c01291d70382076c0e681d721ee486c0be90ab1f66056c0678c7b03ea00e45c88c67106231e439c85db100e5ddc35f98e301a6280425a893d055e0934065810b17d5009620d97270026051404090ab03060092040c1452e4e5c240098171315a30dc6338039264e31e2009c145242a04f40e181b7038206fc0e5921b02fa42ac8eb8fb3011a004c81281572e1217ec16d8c6f0b6e020209ed215028a04f494f81d521ee073c0ed81d90b3e056c85591d72e863ecc8fe808d09120b448cb9625243a5e448db816b0efa27da0b5c0cf2f764cdc16282d504ae454cada912882cb2bac5c48b8f0e122a72044d46131c63522007c7950112003a0b1c185005d00060008d7682c30004c61411b8002046a020c00100810556000846c80470004011414f800211720a4c00105bd050600083dc82770004125413780020dea09ac001059504ce00082c8825f000411940b7800202da096c0012a450496000814e81d30004074412180020d8a066c0010199047e0008c1682330004bfe411580022682089c001314d044600093d4821f0004677410d80024eea082c0010fbd040e00087da8203000464340fb80022ae2076c001185903ae0008b9a81cb000458140d98002338206bc00115bd031e0008c8e817b00045eb40b380022fc2053c00119f9027e0008c408137000464e409980023252049c00115c10246000841880ff00045a8407d80022b6203cc001158d01de0008ada80eb0004629406b8002349a02fc0011a1d01360008ad08097000466a402f80962c2405a83f3097e130419b802e8087000403280228073000463e4035800231c2016c0011931) (ReplayFast.packedGroup 6 0x454630802d004a31ec03b8c0f15ae299467383fb0b42311c1d5800d04d22d3c0048d5e80ef045463d837900a231843b4802d0d7e14ac03b80892bf62b1403c816a80ef003c0b04051822a318401686bf017231ec1bc8c6f0a560144208800d00ee57ec6698d292816611c04a4051805a045463d8c6f18c214ac1bc86bf004a02245a780512bf6300c1fc831f087202f403ec43502c101e6082970c80af0fe402b40778e720352028c0890f350136bac9841024600a41e08103236d00de5a48287006e041402b91c6806f1af45a78667006e02e41fa8051284a18fc225820d09ba0dbc27c82fb0b82245c3f4804c80a30fd435e8895128601363ce807e80371b6c330801a801f0144007804d00ee016c082807880b70414213805b06221afc20d8483232e0bf454e9607129e1fa4aca800d065501e6188815d232d01de026800f00a2106c21584310fba06745f98b8503da2f82037cbe717c2262c5f1404d801e013421580b2809b0414046400f80a2106c06f80030862003c02680cf0071013604d804d153a08d406b404d8dba1b0c38089152466581c075400f879601443ee80df033a106c007804d0bae061428c80cd215201bca9081d7038a07747a9908321e20684043814d105a15bc087809a80df01443ee800f01be000c1e5819d083601340c28519019a42a42eb82c500de07047d6908301a20792037c00f00a2037c00183cb0fba067420d804d030a14642eb82c500de076c06690f11f5a420c85481e3140101be1e580510fba037c0ce800f000610c428c83cb25ba02dc97e8134809b00e404d8075006a02fc076400f80a2037c17d800308620f2c3ee819d009a4fe4be09255030a17d40ee87270a82029400780b1029200e404d8075013e004417b810d00de2542026c3cb0fba0674079809300ee013454e807903de01f2079c11b0d8609ec01c809b00ea027c0a3803481bf106c02880df01e61b7402980fd153a581c4a787e9001a648455440fd801a03cc20d843103e21d0c1838871027e041c0cb835c81e7106ca7c8431001a2aec62a98f31739037e02880df1576014406f841b020a120c218826106462e7206fc6dd0836014c028800d01bd039618881a481bf1afc20d87dd232e0c442188a9d2c0e253c3f495951551014621b843500a1033e282809e81971afc24389170fd2062cc908c4681871afc02c81f1120a4bb2028c311004a055c0829197033a023402c832b0e72030cc38936d286e62f402840c382ae041404686bf004a06741958311232e01641db815f1432045417989451206241c16b40958e866484a2094f680f71d7c3028745055100a60148141011201ec1858397012a0e7c093801f001502560a0802900f60c2c0448025012a1e7c49e9319307605e4c29812680535c24014830b0282049c97c86c5079900a6014814101124cfcc5a812702f24b944a787e927d20e3203dcd71005100ae365879c80530cc40a0802b0186061403d83e70046531449e9269072600a40bc983b1a9a2db41cf40c382820224185802b004a02543cf893d24d20f9c061839302f21dacc1d8613073e2db408940c3866205041f38029072500ae06580c306625c240938b4f028262d40bc82dd0a4e4b94015894f0fd249345f78067156d032e061833125fa5c240938141077a0b1c021c3f50085030eb84833102820c2c1dd839d28b502560a0814f07f20e4a044c745031d016e02d982f00b602240b18af681130094582800b01ca2b940c1805b24762a3c926893d246663bc57a926115d61d84c8e8af080b70094005841b01ca0a3c4a787e900b6104c572405b81ca1afc006959515e5009601280c300b5009604a8025001601ecc20851901860ffc044918524160cfc02c82630f860dca044c07b004a0254061800b07fe10bc04483f50a32610406080f32309025604a80c3820a06da04ac07b0129026635f85050bf224fa04ac1050612002c18883b7011a0fac0d2873904c6638c4a1894711ea1fac6bd80cb00a102260c1810529cd016ec208310804f17e40c59316804b0414c2080250016032c00282c502ae009c8cb82fd04c6546c02d819f078246cc54e402581960b1401281810b02002c0ab8051004e02348cb86bf0e72098c02c8a290b420edc29a832480571d140154033829600ca02bc023030d00de39c8154804f0094092400b987a02240058027006e037c04c8c79072a2ad201bd83b15fd009e044800b30762bfc044800b004e0fd406e80df013231e461e9841172e17e45f68095257a4ea2013c115020a009c21a86133076037c071869f0d5a31e461e82310cea17e48ab40278c261dac089400b8016324c01b812b192e026439c805727d21e6c0138143061230a202bc0df127a48ccc8e8ced01be22a434280ce806f00dc64980890132015c07e8b830186253c3f4946116f903f60448c93006e015c64b809901be49842fd80c3129e05941fc8bec8187037c64985fb11524d2c3758c8b015e2bfa02bd26101be026402b8d6d16ee304cace8755127a48ccc8e8cec806f022408180fd006e030c18c412b99261d546c18bd4806f14cc7758036818714cc0c087970b22498408180df0bae101cbc582310186325c38d915681fb0f5404440cf81be026497c8c3c804f009c04c408981be175c0678c791926037c62f8c3d30a6026439c80df11b6)) (q (ReplayFast.packedGroup 6 0x251435f878d0bae1f744fc8f591dce022c05687ff1042011c90d8615000e48542b7801302a204e4c6285310bc100760068003012204b4025801d00020c4435f916900b220e406e810680970c442fc805922d10076001800d025a209c4a28907012200040ce86bf0096007441c8107090d0076188801d00b20d9a025c00d0006024409680010c26470a001c5d7000500d601a8afb169206cc61c40358e82011402b8741008a00d45728073167d0116576801f17bd00d6a30893d128a18a437787690d7e00d41268af10bf2018a01ac31f28c224f4934869b095a1a4c9ae84b307b22bc44e585db006a13e4a2940358d7e020ca30894527322d2c4a387eb0e02123431182ff060206d2018c09b007200d401880050c2235c40978011002a28ac04f4035806a00c40088015005a0e3c01c403181ba011406086ab260660ec059811f0061011628c80cd0072011402840318072027c28c80cd006200d2022c09f0c261aac3e293031b6600d200ac0ed002a01144df89c318462cf43a2800b1836012cc1d836d183d012e00a800b18361afc6118045004a042c59e87450f3a24f49348bdd063e2bbc58b801f319e106c61081710449011600a8045183e025c309800b1842308c28c8c1b053a0dca022c00b001a307461185a1183500566178015001500be02d982e802b0054017841b01da1b749b3982f00d6012c60e8743175224f4919804524c2307c3af96d701563082022c0ed005e106c00a982f26ce01ac0258c1d0e862ea449e9233008a017c5c3404b805e106c00a982f26ce01ac0c18b0900aa012c0c480bb00890156bb795ef01c9012e01787b1061900be0258c1d001a03b435f80150f621f7401780550246308c6108b3d170e1d1421f4055802a30743d887dd005e003402a87b100d6000202ac3f5008900be0c1802f00ce10ac07795ef232d012e02585f501da1d0c00a805518420cf4bfb83f531ea2e1a02ac0ed0e8600543028607183e5ddc9308b9e809703b43a180150456039c1fa8065184100565ee8015084201dc0768c2b18462bbc39c804b00aa0ea402e8c1f294a17fc4228c21125a1e5491980a9010901760258bdd002a308c6158077032e306c6108045079e0d5a025c0ed17ba30ac39c8755002a1084577807700ae012c61180ed0bfe0aa4005405581da1ce45ee842115de01dc0628c1f294a30843ca80a9184e05f4612404b983e02bc107804581da308402a8c1a802b03b45ee8077009605b40228c1f0f62017403e81a90262040c0a2801480fb03b45ee804b02da2d3c1a4800a80bb012c0768c1d027e002a025c045183e012c1e498b51969012e0228c1f00ee17ec300804b041e3082025c07717ba03b40578ca919462c1c0cb82c31b1e2d52022c04b008a17fc652404580961d7c07687b712a2255445f88cb0fd6017460e87430a4e011470781f713164974a388557054a30aa02ec0ed17ba05b40258b5500ee15bc0768bdd0ebe1edc4a781e91846254447a813118561ce442294a50752081c1fa841110f22af40b8809c8097002c0768bdd0c1205b4be2894f0fd21d7c35f804b027a3074006810b00b9012e0258b5680ef2e1c5ee822f185501ae59e825f01d900a61e08029236d000e01287dd009a000c1db804107d617ec1a4406986de588c26e4061b0d6090202fc6dd0ec202aa02ec0890f39012e0068e0e8093017401d80490042383c0d1806100be012c2a6806880bf616c282805f163201aa034ce0f0096029c06c806908ad018601d807d00c1018e28286df115e241c27894471981018601080250241017601a803b809200ec02e8c4700c20bac2d08e0e80c3311c01087390d7e10d470783af0a0a16844ee9873309e34ca02ecc3500770084024803b0e721afc707821d05e6488c4a1893d128e22fc47a93190fd601742a68b650a52154c0318ba7144e336c5fe8d290c3e188491a85110a1e1a4c0308b0f02e6054c43a949707f20bfc33980a080c3289c3c995570152196c5b08061035a0ada031cb6505e6251c3f5893d2632250c46580c90eb217dcb1f930d281619cc33880ff0c3d017617989470fd624f498c894311ea232c91187391442333466880c90eb214ac2fb963f03e6160c33986710c3e188403180fe8077008439c86bf009212cc36f805d058a383c1b080790bf21414065985b0316291417980272bf616f44558917127a036c38c931924d200ec04794a080bb383c39c8361003e616c58d40498092008430981153076383c03b808702320172043c73930b60ce400f8b1e80bb0bcc4a28903161a153402e8bac80ef184c0128119026501260108c470a9a04543098c47004250dc024922302322f1a024c613004a046409d402198de00840168077187e1afc0248a190bf231ea024c0490b5a31ec03cc6bf031617e42828ffc809312ccc1d8b130c261afc63d818b0bf2141402488ab03263492024c4b30ade1afc0c585f90a0a22ac4748917004e13c41b2861f19820124233848902b619940f38a4f29b101de0168c3f18f6318435f823914520eac6284051820a038a010c02d0ed21bbc08a805100ee31ec630837900f232a401093e50756334a03cc52b0d7e08e451484850756237413f8c1c80ef014408a8c610dde1da40168025181e339c63d85a100ee311c1fc835080ef32dc67386bf06f204243d0405180a2) (q (ReplayFast.packedGroup 6 0x194b0680b510760fd42fa841b0856039c02040038002001c0068183004a000c00280110d7e31cc55686dd00122e3c3b081d1168a1d1492695ff288a251420d812927322c240528189007e31a46a7924318d6112c0278312801b003cc1740098002001cbb780d2800f00041848004800300140068001267e51dcbaf84a108864952000c0110002004c006819d002e00240cb800715522aac4c58aae800f00340088013002e00240cb819d000e0fec8e38e0f04e60e0a004c0110002004c0ce86dd000e00245548dbf17150026004894f0fd2648400840098022000436e800d000e2eac54e8053316a2e3497282e280030024b848009000a003464d800128ee5d7c27c844b002a2c1437093d319110056002800d000251dcbaf84a109f202e40048c9b00220644320962305e232441fa801a80030024009800d0032067400b800118aa065c13987f12429004e00487dc801b0414004800318e61b7400380110d7e31bc0cd800d06760fe424f959d002e5bc457b89450506240c4839359002500360018c6f002200344a282f2801b000c1998c470012066c5a2832718e631bc3aa80110e721b7400386bf1206241c0068aad057a0edcc6596f1128623d4c48801398d605a461a400d800631bc00280110d7e10446348d2307c211f41af823e8013004435f8007001a000c00983332b3a25142a389df186a0054556800918d10056008800306661d1400286bf18d2348c0404013801a004401d8006801b61ac0024007800600145f2986b000e0034008806f17e50036002800327f22f92003c00317ca4cfc00240038006001c5f3800d00260414014401380220134bd38025005d0036012800718fe00942eb8585000e004435f8013001a0d14b6b8c48802700141438011000e3164088807b168d001e0038011004a0072003c00700062f7a003c01100061afc36f84b30a0a17e403c8027031600740ad88ab122e009427883650146121c4d789b309121112001c0110d7e00ac01687a1128a24f4457931900061b7c2598505090a17e404c807909ea1c2c2f1801f0559000e01580110d7e00b43d089470fd6250c47a88cb002a175c4e38003307630cc01085f701f1000e00a802d002200ac0118b3f00621d144e589c70d7e1e844a188bf000a001c0018af1002630c414080f10a5200f40198c332e6630ec32e8c3880671afc3d089470fd6250c45f894510ae17dc682946924ba12440e986fb292e094416c40318022106c21b8b1715e100b661b802300560f2c00886bf0dbe12cc016829701223a64c7e89452b3a2d1a016c02d004600ac008803118ea00cc15c8af88067005463a862900221afcc1d8c590a5600cc5c8876704cd00ce379810530dd00c60028037152500b600a802d0021008e00a80110bae008a016c5d7007500ae00a80110bae0f2c02b8023801a00ea00ac011003a30dc0089327004500160198025005a0034008803500ae00c40028015168e30dc3a2802b233e24f462c92693076037457c93a9172100d60188033004a2f9a002c02d001a00cc0128005002a004435f833317ca0a243a28c35065a1b7c63385190f3a05d44a2804502cd00b600a85191c1e04144ca4029a4c200a2011c011003a31fa002c035007200140128c42800b00e401a8c43007200b461880470046018401c802d069e010c0cb8004808f018408291c707c6010e08280390a3230fca1b9204807300d401680150a3200e401287dd00da5c2201cc0471c1e004407b86bf2b2a2514483925104b6229427e84af099a1684021803917c60414c388bf2808713f402140478dbe004435f8c4918aa009402381750e82312a023cbe10022011c4a28907008a4942023c21b1895011612d84fd095e004435f88a5099a00e4021c1051d9d00e625786df0d7e1e24c7e89c10116045a01ac7b100671f74070402db16a00b462c8031820a116400a402d805a005428c80311ae231fa018c9951ae21f72016c00d00861ec43ee875f0022005428c8995168e0acc61b401180661ec4012803130d600cc0128011009202ca008c0330f6200940188105005a00340ce807f0e7e04040748667002203acb0889350102027a008c03302020374008802d007213cc04f4033805a026c01c804712a6241c01a80e9006500d601a856f009600b432d8661008a031a01ac039002200b4025800d00fe1cfc04d98c712a223d401a89d8809701d401694370072026c3aa804712a223d4af18100808f22e404f4045801a01fc0088045020200b4333809f0dbe1cfc01c8505053601c49e982e9013603ec225820d14d602e423a8068808b04140668519241e00d60168667020100ce660809e803b175c023811d0d7e007497c84b30a0a062c0138079140e22ac48b815b06ca13c415596aa803b175c0238c43069230fa001c827128a241c35f893d2632330400986fd0a1e144427c86ff24d2250c45f8007098a000c2eb8bdf15e230c406182fd27520bfc3a1852901721b545c4801d0896139426f9863095a246c619401d9712272c68285510aaa30cc2d685b90066184c0a2923705c9004e3708af0800f000c006801d006e104c4a28907000e00d458980f50d7e330437f86fd18720bec27c949f041a080a003c013001a007401b841301720a5c26280068027003400e80370e8a000c08291c707f20112003c93d2632) (ReplayFast.packedGroup 0 0xb002200140008025000e003400184bb2b32)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35808 : (runProg 6 (evenMask 217) (s35808,get4 s35808 0) p35808).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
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
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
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
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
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
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h96 h103 h110 h112 h114 h120 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35808 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3376,(R Z7127 u64 64),(R u1 Z4 1)⟩,⟨(R u65 Z843 65),(R (R Z4462 u32 32) u96 96),(R Z7832 u64 64),(R u65 Z843 65)⟩,⟨(R (R Z1523 u14 14) u32 32),(R (R Z5538 u103 103) u120 120),(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨Z2409,(R Z6232 u64 64),Z2409,Z2409⟩⟩,⟨⟨(R u68 Z174 68),Z3596,Z7281,(R u68 Z174 68)⟩,⟨(R u53 Z1038 53),Z4703,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1817 u103 103),(R (R (R Z5638 u32 32) u96 96) u114 114),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2717 u120 120) u124 124),Z6513,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z405 1),Z3787,(R (R Z7508 u46 46) u110 110),(R u1 Z405 1)⟩,⟨Z1192,(R (R (R Z5244 u32 32) u96 96) u124 124),Z1192,Z1192⟩,⟨Z2035,(R (R Z5748 u103 103) u120 120),Z2035,Z2035⟩,⟨(R Z2883 u64 64),Z6746,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4258,Z7667,(R u79 (R u78 Z627 78) 79)⟩,⟨Z1349,(R Z5407 u114 114),Z1349,Z1349⟩,⟨Z2210,(R (R Z5869 u120 120) u124 124),Z2210,Z2210⟩,⟨(R Z3074 u64 64),Z6953,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3425,(R (R Z7167 u46 46) u110 110),(R u65 Z27 65)⟩,⟨Z901,(R Z4513 u103 103),Z901,Z901⟩,⟨Z1568,(R (R Z5590 u32 32) u96 96),Z1568,Z1568⟩,⟨(R (R Z2477 u46 46) u64 64),Z6318,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z218 65),Z3651,(R Z7382 u64 64),(R u65 Z218 65)⟩,⟨Z1093,(R Z5104 u103 103),Z1093,Z1093⟩,⟨(R u68 Z1857 68),(R Z5654 u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2738 117),Z6574,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z464,Z3835,(R (R Z7553 u46 46) u110 110),Z464⟩,⟨(R u57 Z1244 57),(R Z5281 u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R Z5776 u114 114) u124 124),(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨(R u121 Z2933 121),Z6800,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4320 u32 32) u96 96),Z7699,(R u78 Z686 78)⟩,⟨Z1390,Z5449,Z1390,Z1390⟩,⟨Z2236,Z6010,Z2236,Z2236⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z7005 u46 46) u110 110),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3495,(R Z7201 u64 64),Z88⟩,⟨Z966,(R Z4551 u103 103),Z966,Z966⟩,⟨(R u65 Z1692 65),(R (R (R Z5606 u32 32) u96 96) u103 103),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2584,Z6378,Z2584,Z2584⟩⟩,⟨⟨(R Z303 u15 15),Z3712,Z7426,(R Z303 u15 15)⟩,⟨Z1127,(R Z5138 u103 103),Z1127,Z1127⟩,⟨(R u117 Z1917 117),(R Z5697 u114 114),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2756 53),(R Z6650 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u79 Z532 79),Z3875,(R (R Z7601 u46 46) u110 110),(R u79 Z532 79)⟩,⟨Z1291,(R (R Z5342 u32 32) u96 96),Z1291,Z1291⟩,⟨(R u121 Z2126 121),(R (R Z5798 u112 112) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2951 57),Z6842,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 Z737 79),(R (R Z4422 u32 32) u96 96),(R (R Z7759 u46 46) u110 110),(R u79 Z737 79)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5477 u120 120),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2266,Z6082,Z2266,Z2266⟩,⟨Z3244,(R Z7052 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3563,(R Z7237 u64 64),(R u4 Z157 4)⟩,⟨(R u68 Z1002 68),Z4620,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1762 u114 114),(R (R (R Z5622 u32 32) u96 96) u124 124),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2671,(R Z6446 u64 64),Z2671,Z2671⟩⟩,⟨⟨(R u68 Z361 68),Z3741,Z7468,(R u68 Z361 68)⟩,⟨Z1161,Z5192,Z1161,Z1161⟩,⟨(R Z1974 u110 110),(R Z5723 u103 103),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2810 53),(R (R Z6689 u46 46) u110 110),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4140 u32 32) u96 96),(R (R Z7639 u46 46) u110 110),(R u68 Z577 68)⟩,⟨Z1326,(R Z5364 u103 103),Z1326,Z1326⟩,⟨Z2178,(R Z5833 u120 120),Z2178,Z2178⟩,⟨(R u57 Z3012 57),Z6893,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4440 u32 32) u96 96),Z7801,(R u79 Z753 79)⟩,⟨Z1478,(R (R Z5511 u32 32) u96 96),Z1478,Z1478⟩,⟨(R Z2318 u46 46),(R (R Z6154 u46 46) u110 110),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3317,Z7101,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3384,Z7146,(R u1 Z12 1)⟩,⟨(R u65 Z854 65),(R (R Z4466 u32 32) u96 96),(R (R Z7838 u46 46) u110 110),(R u65 Z854 65)⟩,⟨Z1533,(R Z5555 u120 120),Z1533,Z1533⟩,⟨Z2418,Z6254,Z2418,Z2418⟩⟩,⟨⟨(R u1 Z181 1),Z3621,(R (R Z7288 u46 46) u110 110),(R u1 Z181 1)⟩,⟨(R u117 Z1059 117),(R Z4722 u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1827 4),(R (R (R Z5642 u32 32) u96 96) u114 114),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2723 53),(R (R Z6519 u46 46) u110 110),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3801,Z7516,(R u65 Z422 65)⟩,⟨(R Z1207 u32 32),Z5248,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2042,Z5753,Z2042,Z2042⟩,⟨(R u57 Z2916 57),Z6759,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4264 u32 32) u96 96),Z7676,(R u78 Z632 78)⟩,⟨Z1365,(R (R (R Z5432 u32 32) u96 96) u103 103),Z1365,Z1365⟩,⟨Z2216,Z5954,Z2216,Z2216⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6967 u46 46) u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3441,(R Z7172 u64 64),(R u65 Z31 65)⟩,⟨(R Z915 u114 114),(R Z4520 u103 103),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1592,(R (R (R Z5594 u32 32) u96 96) u120 120),Z1592,Z1592⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6334 u46 46) u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R Z249 u14 14),Z3680,(R Z7387 u64 64),(R Z249 u14 14)⟩,⟨Z1102,(R (R Z5117 u32 32) u96 96),Z1102,Z1102⟩,⟨(R u68 Z1863 68),(R (R Z5660 u103 103) u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2742 117),Z6594,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3841,(R (R (R Z7563 u46 46) u64 64) u110 110),(R u78 Z472 78)⟩,⟨(R u121 Z1268 121),(R Z5303 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2089 57),(R (R Z5783 u120 120) u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2938 121),Z6806,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4346 u114 114),Z7715,(R u78 Z695 78)⟩,⟨Z1394,(R Z5456 u103 103),Z1394,Z1394⟩,⟨Z2240,(R Z6028 u64 64),Z2240,Z2240⟩,⟨Z3206,(R Z7021 u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3503,(R (R Z7211 u46 46) u110 110),(R u4 (R u1 Z92 1) 4)⟩,⟨Z970,(R Z4561 u112 112),Z970,Z970⟩,⟨Z1706,(R (R (R Z5610 u32 32) u96 96) u112 112),Z1706,Z1706⟩,⟨Z2623,Z6394,Z2623,Z2623⟩⟩,⟨⟨(R Z330 u103 103),Z3718,Z7432,(R Z330 u103 103)⟩,⟨Z1131,(R Z5147 u103 103),Z1131,Z1131⟩,⟨(R Z1945 u46 46),(R Z5704 u120 120),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2760 53),Z6661,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z546,Z3879,Z7616,Z546⟩,⟨Z1302,(R (R (R Z5346 u32 32) u96 96) u114 114),Z1302,Z1302⟩,⟨Z2138,(R (R Z5803 u114 114) u120 120),Z2138,Z2138⟩,⟨(R u57 Z2955 57),(R Z6855 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u79 Z741 79),(R (R (R Z4426 u32 32) u96 96) u103 103),(R Z7768 u64 64),(R u79 Z741 79)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5485 u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2272,(R Z6100 u64 64),Z2272,Z2272⟩,⟨Z3256,Z7070,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3570,(R Z7247 u64 64),(R u68 Z162 68)⟩,⟨(R u68 Z1010 68),(R (R Z4650 u112 112) u114 114),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1770,(R (R (R Z5626 u32 32) u96 96) u114 114),Z1770,Z1770⟩,⟨Z2678,Z6471,Z2678,Z2678⟩⟩,⟨⟨(R u68 Z371 68),Z3759,Z7474,(R u68 Z371 68)⟩,⟨Z1167,(R Z5205 u124 124),Z1167,Z1167⟩,⟨Z1984,(R Z5731 u103 103),Z1984,Z1984⟩,⟨(R u53 Z2820 53),(R (R (R Z6698 u46 46) u64 64) u110 110),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z587 68),Z4182,(R (R Z7648 u46 46) u110 110),(R u68 Z587 68)⟩,⟨Z1335,(R Z5371 u103 103),Z1335,Z1335⟩,⟨Z2186,(R (R Z5843 u112 112) u120 120),Z2186,Z2186⟩,⟨(R u121 Z3036 121),Z6904,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4447 u32 32) u96 96) u114 114),(R (R Z7808 u46 46) u110 110),(R u79 Z757 79)⟩,⟨Z1487,(R (R (R Z5515 u32 32) u96 96) u114 114),Z1487,Z1487⟩,⟨Z2334,Z6170,Z2334,Z2334⟩,⟨Z3331,Z7107,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3412,Z7156,(R u1 Z18 1)⟩,⟨Z873,Z4478,(R (R Z7843 u46 46) u110 110),Z873⟩,⟨(R u78 Z1543 78),Z5564,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u79 Z2443 79),(R (R Z6278 u46 46) u110 110),(R u79 Z2443 79),(R u79 Z2443 79)⟩⟩,⟨⟨(R u1 Z193 1),Z3637,Z7305,(R u1 Z193 1)⟩,⟨(R u117 Z1067 117),Z5063,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1834 4),(R (R Z5646 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2727 53),(R Z6532 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3808,Z7525,(R u65 Z430 65)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z5261 u103 103) u112 112),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2050,Z5760,Z2050,Z2050⟩,⟨(R u57 Z2921 57),(R Z6763 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4290 u114 114),(R Z7681 u64 64),(R u79 Z638 79)⟩,⟨Z1373,(R (R (R Z5436 u32 32) u96 96) u112 112),Z1373,Z1373⟩,⟨Z2221,Z5970,Z2221,Z2221⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6976,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3469,(R Z7187 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z935,(R (R Z4530 u103 103) u114 114),Z935,Z935⟩,⟨(R u79 Z1596 79),(R (R (R Z5598 u32 32) u96 96) u103 103),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6348 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u78 Z262 78),Z3686,Z7405,(R u78 Z262 78)⟩,⟨Z1114,(R (R (R Z5121 u32 32) u96 96) u114 114),Z1114,Z1114⟩,⟨(R u53 Z1879 53),Z5667,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2748 117),(R (R Z6614 u46 46) u110 110),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z485 78),Z3860,(R (R Z7574 u46 46) u110 110),(R u78 Z485 78)⟩,⟨(R u121 Z1276 121),(R Z5316 u103 103),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2102 57),Z5788,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2943 121),(R (R Z6825 u46 46) u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z4370 u32 32) u96 96),(R (R Z7723 u46 46) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1404,(R (R Z5461 u103 103) u124 124),Z1404,Z1404⟩,⟨Z2245,Z6042,Z2245,Z2245⟩,⟨Z3211,(R (R Z7032 u46 46) u110 110),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3531,Z7225,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z980 4),(R Z4578 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1729,(R (R (R Z5614 u32 32) u96 96) u124 124),Z1729,Z1729⟩,⟨Z2658,Z6418,Z2658,Z2658⟩⟩,⟨⟨(R u4 Z340 4),Z3725,(R Z7443 u64 64),(R u4 Z340 4)⟩,⟨Z1137,Z5155,Z1137,Z1137⟩,⟨Z1951,(R Z5712 u103 103),Z1951,Z1951⟩,⟨(R u117 Z2787 117),(R Z6670 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3883,(R Z7622 u64 64),(R u4 Z555 4)⟩,⟨Z1311,(R (R Z5350 u32 32) u96 96),Z1311,Z1311⟩,⟨(R Z2157 u46 46),(R Z5812 u120 120),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2982 121),(R Z6868 u64 64),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4430 u32 32) u96 96),(R Z7786 u64 64),(R u79 Z745 79)⟩,⟨Z1455,(R (R Z5496 u114 114) u124 124),Z1455,Z1455⟩,⟨(R Z2292 u124 124),Z6114,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3261,Z7080,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3585,Z7263,(R u68 Z166 68)⟩,⟨(R u68 Z1016 68),(R Z4670 u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1789,(R (R Z5630 u32 32) u96 96),Z1789,Z1789⟩,⟨Z2683,(R Z6492 u64 64),Z2683,Z2683⟩⟩,⟨⟨(R u68 Z378 68),Z3775,(R Z7478 u64 64),(R u68 Z378 68)⟩,⟨Z1177,(R (R (R Z5236 u32 32) u96 96) u103 103),Z1177,Z1177⟩,⟨Z1998,(R (R Z5737 u103 103) u112 112),Z1998,Z1998⟩,⟨(R u117 Z2845 117),Z6716,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z599,(R (R Z4204 u32 32) u96 96),Z7654,Z599⟩,⟨Z1339,Z5381,Z1339,Z1339⟩,⟨Z2191,(R (R Z5851 u112 112) u124 124),Z2191,Z2191⟩,⟨(R u121 Z3040 121),(R (R Z6913 u46 46) u110 110),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R Z4452 u32 32) u96 96),(R Z7817 u64 64),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1498,(R (R Z5519 u32 32) u96 96),Z1498,Z1498⟩,⟨(R Z2346 u110 110),Z6190,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3352,Z7112,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3418,Z7160,(R u65 Z23 65)⟩,⟨Z887,Z4494,(R (R Z7849 u46 46) u110 110),Z887⟩,⟨(R Z1548 u96 96),Z5586,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2461,Z6302,Z2461,Z2461⟩⟩,⟨⟨(R u65 Z208 65),Z3644,(R Z7342 u64 64),(R u65 Z208 65)⟩,⟨Z1079,(R Z5085 u124 124),Z1079,Z1079⟩,⟨(R u68 Z1848 68),(R (R (R Z5650 u32 32) u96 96) u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2732 53),(R (R Z6553 u46 46) u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z450,Z3828,Z7533,Z450⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5267 u103 103),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R Z5772 u112 112),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨(R u57 Z2928 57),Z6791,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4306,(R Z7686 u64 64),(R u78 Z680 78)⟩,⟨Z1379,(R (R (R Z5440 u32 32) u96 96) u124 124),Z1379,Z1379⟩,⟨Z2225,Z5990,Z2225,Z2225⟩,⟨Z3158,Z6986,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3475,Z7196,(R u68 (R u65 Z62 65) 68)⟩,⟨Z954,(R (R Z4540 u103 103) u120 120),Z954,Z954⟩,⟨(R Z1601 u96 96),(R (R (R (R Z5602 u32 32) u96 96) u103 103) u114 114),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2573,Z6366,Z2573,Z2573⟩⟩,⟨⟨(R u78 Z274 78),Z3696,Z7411,(R u78 Z274 78)⟩,⟨Z1123,(R (R Z5125 u32 32) u96 96),Z1123,Z1123⟩,⟨(R u117 Z1903 117),(R (R Z5690 u112 112) u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2752 117),Z6634,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z515 u15 15),Z3866,Z7586,(R Z515 u15 15)⟩,⟨Z1282,(R (R Z5327 u32 32) u96 96),Z1282,Z1282⟩,⟨(R u121 Z2119 121),Z5794,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2947 57),Z6833,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u79 Z733 79),Z4382,(R Z7731 u64 64),(R u79 Z733 79)⟩,⟨Z1418,Z5468,Z1418,Z1418⟩,⟨Z2255,Z6058,Z2255,Z2255⟩,⟨(R Z3235 u64 64),Z7038,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3545,Z7232,(R u4 Z153 4)⟩,⟨(R u4 Z987 4),Z4602,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1743,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1743,Z1743⟩,⟨Z2665,Z6430,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z347 4),Z3735,Z7461,(R u4 Z347 4)⟩,⟨Z1152,Z5170,Z1152,Z1152⟩,⟨Z1969,(R (R Z5719 u103 103) u114 114),Z1969,Z1969⟩,⟨Z2806,Z6678,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z563 4),Z4122,(R Z7632 u64 64),(R u4 Z563 4)⟩,⟨Z1319,Z5358,Z1319,Z1319⟩,⟨Z2164,(R (R Z5819 u112 112) u120 120),Z2164,Z2164⟩,⟨(R u57 Z3002 57),(R (R (R Z6880 u46 46) u64 64) u110 110),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4435 u32 32) u96 96),Z7794,(R u79 Z749 79)⟩,⟨Z1472,(R Z5507 u124 124),Z1472,Z1472⟩,⟨Z2308,Z6142,Z2308,Z2308⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),Z7089,(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3591,Z7276,(R u68 Z170 68)⟩,⟨(R u53 Z1030 53),(R Z4676 u114 114),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z1813 u103 103),(R (R (R (R Z5634 u32 32) u96 96) u112 112) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R (R Z2713 u114 114) u120 120) u124 124),Z6502,(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z2713 u114 114) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z389 1),Z3782,(R Z7488 u64 64),(R u1 Z389 1)⟩,⟨Z1181,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1181,Z1181⟩,⟨Z2030,(R (R Z5741 u103 103) u114 114),Z2030,Z2030⟩,⟨Z2875,Z6734,Z2875,Z2875⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4222,Z7661,(R (R Z621 u14 14) u15 15)⟩,⟨Z1344,(R Z5401 u112 112),Z1344,Z1344⟩,⟨Z2196,(R (R Z5860 u114 114) u124 124),Z2196,Z2196⟩,⟨Z3062,Z6934,Z3062,Z3062⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R (R (R Z4458 u32 32) u96 96) u124 124),(R Z7822 u64 64),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1507,(R Z5528 u120 120),Z1507,Z1507⟩,⟨Z2403,(R (R Z6218 u46 46) u110 110),Z2403,Z2403⟩,⟨Z3359,(R Z7117 u64 64),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3378,Z7135,(R u1 Z8 1)⟩,⟨(R u65 Z845 65),(R (R Z4463 u32 32) u96 96),Z7834,(R u65 Z845 65)⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z5539 u103 103) u124 124),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2412,Z6238,Z2412,Z2412⟩⟩,⟨⟨Z175,Z3603,(R Z7282 u64 64),Z175⟩,⟨(R u117 Z1053 117),(R Z4714 u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1818,(R (R (R (R Z5639 u32 32) u96 96) u114 114) u120 120),Z1818,Z1818⟩,⟨(R (R (R Z2718 u114 114) u120 120) u124 124),Z6514,(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z2718 u114 114) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z415 65),Z3789,Z7510,(R u65 Z415 65)⟩,⟨Z1195,(R (R Z5245 u32 32) u96 96),Z1195,Z1195⟩,⟨Z2036,(R (R Z5749 u103 103) u120 120),Z2036,Z2036⟩,⟨(R Z2884 u64 64),(R Z6747 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R (R Z4261 u32 32) u96 96),(R Z7672 u64 64),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1358,(R Z5414 u120 120),Z1358,Z1358⟩,⟨Z2212,(R (R Z5870 u120 120) u124 124),Z2212,Z2212⟩,⟨(R Z3075 u64 64),Z6957,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3427,(R (R Z7168 u46 46) u110 110),(R u65 Z28 65)⟩,⟨Z911,(R Z4514 u103 103),Z911,Z911⟩,⟨Z1571,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1571,Z1571⟩,⟨(R (R Z2478 u46 46) u64 64),Z6322,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z219 65),Z3671,(R (R Z7384 u46 46) u110 110),(R u65 Z219 65)⟩,⟨Z1097,Z5105,Z1097,Z1097⟩,⟨(R u68 Z1859 68),(R Z5655 u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2739 117),Z6577,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z465 u14 14),Z3837,Z7555,(R Z465 u14 14)⟩,⟨(R u57 Z1248 57),Z5283,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z5779 u120 120),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u121 Z2934 121),(R (R Z6802 u46 46) u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4322,Z7703,(R u78 Z689 78)⟩,⟨Z1391,(R Z5451 u124 124),Z1391,Z1391⟩,⟨Z2237,(R (R Z6014 u46 46) u110 110),Z2237,Z2237⟩,⟨Z3197,Z7007,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3498,Z7203,(R u4 (R u1 Z89 1) 4)⟩,⟨Z967,(R Z4552 u103 103),Z967,Z967⟩,⟨(R u65 Z1694 65),(R (R (R Z5607 u32 32) u96 96) u103 103),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2585,Z6381,Z2585,Z2585⟩⟩,⟨⟨Z304,Z3713,Z7428,Z304⟩,⟨Z1128,(R (R Z5142 u103 103) u114 114),Z1128,Z1128⟩,⟨(R Z1919 u103 103),(R Z5698 u120 120),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2757 53),Z6653,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z535,Z3876,Z7602,Z535⟩,⟨Z1294,(R (R Z5343 u32 32) u96 96),Z1294,Z1294⟩,⟨(R u121 Z2128 121),(R Z5800 u112 112),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2952 57),(R Z6847 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u79 Z738 79),(R (R Z4423 u32 32) u96 96),(R (R Z7763 u46 46) u110 110),(R u79 Z738 79)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5478 u124 124),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2267,(R (R Z6086 u46 46) u110 110),Z2267,Z2267⟩,⟨Z3245,Z7062,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3566,Z7242,(R u4 Z158 4)⟩,⟨(R u68 Z1004 68),(R Z4622 u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1763 u114 114),(R (R Z5623 u32 32) u96 96),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2672,Z6466,Z2672,Z2672⟩⟩,⟨⟨(R u68 Z365 68),Z3750,Z7469,(R u68 Z365 68)⟩,⟨Z1163,Z5193,Z1163,Z1163⟩,⟨(R Z1975 u110 110),(R Z5724 u103 103),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2817 53),(R (R Z6690 u46 46) u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z580 68),Z4170,Z7641,(R u68 Z580 68)⟩,⟨Z1327,(R (R Z5367 u103 103) u114 114),Z1327,Z1327⟩,⟨(R Z2183 u110 110),(R Z5835 u124 124),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z3013 57),Z6895,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z4442 u32 32) u96 96) u112 112),(R (R Z7804 u46 46) u110 110),(R u79 Z754 79)⟩,⟨Z1479,(R (R Z5512 u32 32) u96 96),Z1479,Z1479⟩,⟨(R Z2319 u46 46),Z6158,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3319,(R (R Z7103 u46 46) u110 110),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3385,Z7150,(R u1 Z13 1)⟩,⟨Z859,(R (R Z4467 u32 32) u96 96),(R (R (R Z7839 u46 46) u64 64) u110 110),Z859⟩,⟨(R u78 Z1534 78),(R Z5556 u124 124),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2426 u15 15),Z6266,(R Z2426 u15 15),(R Z2426 u15 15)⟩⟩,⟨⟨(R u1 Z182 1),Z3629,(R (R (R Z7289 u46 46) u64 64) u110 110),(R u1 Z182 1)⟩,⟨(R u117 Z1062 117),(R Z4727 u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1828 4),(R (R (R Z5643 u32 32) u96 96) u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2724 53),Z6526,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3803,Z7517,(R u65 Z424 65)⟩,⟨Z1209,(R Z5251 u112 112),Z1209,Z1209⟩,⟨Z2044,(R Z5755 u114 114),Z2044,Z2044⟩,⟨(R u57 Z2917 57),(R (R Z6760 u46 46) u110 110),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4266,(R Z7677 u64 64),(R u78 Z633 78)⟩,⟨Z1367,(R (R Z5433 u32 32) u96 96),Z1367,Z1367⟩,⟨Z2217,Z5958,Z2217,Z2217⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6969,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3443,Z7176,(R u65 Z32 65)⟩,⟨(R Z916 u114 114),(R Z4522 u103 103),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u79 Z1593 79),(R (R (R Z5595 u32 32) u96 96) u124 124),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6338,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R Z250 u14 14),Z3682,(R (R (R Z7394 u46 46) u64 64) u110 110),(R Z250 u14 14)⟩,⟨Z1103,(R (R Z5118 u32 32) u96 96),Z1103,Z1103⟩,⟨(R u68 Z1864 68),(R Z5662 u103 103),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2744 117),(R Z6597 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z473 78),Z3854,(R Z7566 u64 64),(R u78 Z473 78)⟩,⟨(R u121 Z1270 121),Z5313,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2095 57),(R Z5785 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2939 121),Z6812,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4354 u120 120),(R (R Z7719 u46 46) u110 110),(R u78 Z699 78)⟩,⟨Z1396,(R (R Z5458 u103 103) u114 114),Z1396,Z1396⟩,⟨Z2241,Z6030,Z2241,Z2241⟩,⟨(R Z3207 u110 110),(R (R Z7023 u46 46) u110 110),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3505,Z7213,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z973 4),(R Z4562 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1712,(R (R (R Z5611 u32 32) u96 96) u114 114),Z1712,Z1712⟩,⟨Z2634,(R Z6398 u64 64),Z2634,Z2634⟩⟩,⟨⟨Z334,Z3719,(R Z7433 u64 64),Z334⟩,⟨Z1132,Z5148,Z1132,Z1132⟩,⟨Z1947,Z5707,Z1947,Z1947⟩,⟨(R u53 Z2761 53),Z6662,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3880,(R Z7617 u64 64),(R u4 Z548 4)⟩,⟨Z1305,(R (R Z5347 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2140,(R (R Z5804 u114 114) u124 124),Z2140,Z2140⟩,⟨(R u57 Z2956 57),Z6857,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4427 u32 32) u96 96) u103 103),(R Z7781 u64 64),(R u79 Z742 79)⟩,⟨Z1447,Z5486,Z1447,Z1447⟩,⟨(R (R Z2289 u112 112) u124 124),Z6102,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3258,Z7071,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3575,Z7251,(R u68 Z163 68)⟩,⟨(R u68 Z1012 68),(R (R Z4652 u112 112) u114 114),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1782,(R (R Z5627 u32 32) u96 96),Z1782,Z1782⟩,⟨Z2679,Z6474,Z2679,Z2679⟩⟩,⟨⟨(R u68 Z372 68),Z3760,(R (R Z7475 u46 46) u110 110),(R u68 Z372 68)⟩,⟨Z1169,(R (R Z5209 u32 32) u96 96),Z1169,Z1169⟩,⟨Z1985,(R (R Z5733 u103 103) u112 112),Z1985,Z1985⟩,⟨(R u53 Z2821 53),(R (R (R Z6700 u46 46) u64 64) u110 110),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z589 68),Z4194,Z7649,(R u68 Z589 68)⟩,⟨Z1336,(R Z5372 u103 103),Z1336,Z1336⟩,⟨(R Z2187 u110 110),(R (R (R Z5847 u112 112) u120 120) u124 124),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u121 Z3037 121),Z6905,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z758,(R (R (R Z4448 u32 32) u96 96) u114 114),Z7810,Z758⟩,⟨Z1495,(R (R Z5516 u32 32) u96 96),Z1495,Z1495⟩,⟨(R Z2342 u110 110),Z6174,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3337,Z7108,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3413,(R Z7157 u64 64),(R u65 Z20 65)⟩,⟨Z879,Z4484,(R (R Z7844 u46 46) u110 110),Z879⟩,⟨Z1544,(R (R Z5568 u112 112) u120 120),Z1544,Z1544⟩,⟨(R u79 Z2446 79),Z6286,(R u79 Z2446 79),(R u79 Z2446 79)⟩⟩,⟨⟨(R u65 Z202 65),Z3639,(R Z7319 u64 64),(R u65 Z202 65)⟩,⟨(R u117 Z1069 117),(R (R Z5075 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1836 4),(R (R (R (R Z5647 u32 32) u96 96) u120 120) u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2728 53),Z6542,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3823,Z7526,(R u65 Z431 65)⟩,⟨(R Z1231 u120 120),(R Z5263 u103 103),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2052,(R Z5761 u112 112),Z2052,Z2052⟩,⟨(R u57 Z2922 57),Z6781,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u79 Z640 79),Z4294,(R (R Z7682 u46 46) u110 110),(R u79 Z640 79)⟩,⟨Z1374,(R (R (R Z5437 u32 32) u96 96) u114 114),Z1374,Z1374⟩,⟨Z2222,Z5974,Z2222,Z2222⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6978 u46 46) u110 110),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3470,Z7190,(R u4 (R u1 Z37 1) 4)⟩,⟨Z938,(R Z4534 u103 103),Z938,Z938⟩,⟨Z1597,(R (R (R Z5599 u32 32) u96 96) u103 103),Z1597,Z1597⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6350,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u78 Z263 78),Z3689,(R (R Z7407 u46 46) u110 110),(R u78 Z263 78)⟩,⟨Z1116,(R (R Z5122 u32 32) u96 96),Z1116,Z1116⟩,⟨(R u53 Z1885 53),(R Z5669 u124 124),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2749 117),Z6622,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z490,Z3861,Z7576,Z490⟩,⟨(R u121 Z1277 121),Z5317,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2112 121),Z5791,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2944 121),Z6827,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z4371 u32 32) u96 96),(R Z7726 u64 64),(R (R u78 Z703 78) u110 110)⟩,⟨Z1409,(R Z5463 u103 103),Z1409,Z1409⟩,⟨Z2248,Z6046,Z2248,Z2248⟩,⟨(R Z3232 u64 64),(R (R (R Z7033 u46 46) u64 64) u110 110),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3534,(R Z7226 u64 64),(R u4 Z144 4)⟩,⟨(R u4 Z982 4),Z4590,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1734,(R (R Z5615 u32 32) u96 96),Z1734,Z1734⟩,⟨Z2660,Z6422,Z2660,Z2660⟩⟩,⟨⟨(R u4 Z341 4),Z3726,(R (R Z7449 u46 46) u110 110),(R u4 Z341 4)⟩,⟨Z1143,(R Z5162 u124 124),Z1143,Z1143⟩,⟨Z1957,(R (R Z5714 u103 103) u124 124),Z1957,Z1957⟩,⟨(R u117 Z2788 117),(R (R Z6673 u46 46) u110 110),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3884,(R (R (R Z7629 u46 46) u64 64) u110 110),(R u4 Z557 4)⟩,⟨Z1312,(R (R Z5351 u32 32) u96 96),Z1312,Z1312⟩,⟨(R Z2159 u46 46),(R Z5813 u120 120),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2999,(R Z6873 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4431 u32 32) u96 96),Z7788,(R u79 Z746 79)⟩,⟨Z1469,(R Z5500 u124 124),Z1469,Z1469⟩,⟨(R (R Z2293 u112 112) u124 124),Z6118,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3263,(R Z7081 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3586,(R Z7264 u64 64),(R u68 Z167 68)⟩,⟨Z1018,(R Z4671 u112 112),Z1018,Z1018⟩,⟨Z1790,(R (R Z5631 u32 32) u96 96),Z1790,Z1790⟩,⟨Z2684,Z6494,Z2684,Z2684⟩⟩,⟨⟨(R u68 Z379 68),Z3776,Z7481,(R u68 Z379 68)⟩,⟨Z1178,(R (R Z5237 u32 32) u96 96),Z1178,Z1178⟩,⟨Z2000,(R (R Z5738 u103 103) u114 114),Z2000,Z2000⟩,⟨(R u117 Z2847 117),Z6719,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z618,(R Z4212 u103 103),(R (R Z7656 u46 46) u110 110),Z618⟩,⟨Z1340,(R Z5383 u112 112),Z1340,Z1340⟩,⟨Z2193,(R (R Z5854 u114 114) u124 124),Z2193,Z2193⟩,⟨(R u121 Z3041 121),Z6915,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z4454 u32 32) u96 96) u120 120),Z7818,(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1499,(R (R Z5520 u32 32) u96 96),Z1499,Z1499⟩,⟨Z2347,Z6206,Z2347,Z2347⟩,⟨Z3353,(R (R Z7114 u46 46) u110 110),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3420,Z7161,(R u65 Z24 65)⟩,⟨Z888,(R Z4498 u120 120),(R (R (R Z7850 u46 46) u64 64) u110 110),Z888⟩,⟨Z1553,(R (R (R Z5587 u32 32) u96 96) u103 103),Z1553,Z1553⟩,⟨Z2463,Z6306,Z2463,Z2463⟩⟩,⟨⟨(R u65 Z212 65),Z3645,Z7351,(R u65 Z212 65)⟩,⟨Z1087,Z5088,Z1087,Z1087⟩,⟨(R u68 Z1851 68),(R (R (R Z5651 u32 32) u96 96) u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2735 53),(R (R Z6554 u46 46) u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z456,Z3829,(R (R Z7535 u46 46) u110 110),Z456⟩,⟨Z1235,Z5268,Z1235,Z1235⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z5773 u112 112),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u57 Z2929 57),(R Z6792 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4314,(R Z7687 u64 64),(R u78 Z681 78)⟩,⟨Z1381,(R (R Z5441 u32 32) u96 96),Z1381,Z1381⟩,⟨Z2226,Z5994,Z2226,Z2226⟩,⟨(R (R Z3179 u46 46) u64 64),Z6990,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3488,Z7197,(R u68 (R u65 Z63 65) 68)⟩,⟨Z956,(R (R Z4542 u103 103) u124 124),Z956,Z956⟩,⟨(R u1 Z1663 1),(R (R (R Z5603 u32 32) u96 96) u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,Z6370,Z2576,Z2576⟩⟩,⟨⟨Z277,Z3707,Z7417,Z277⟩,⟨Z1124,(R (R Z5126 u32 32) u96 96),Z1124,Z1124⟩,⟨(R u117 Z1905 117),(R Z5692 u112 112),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2753,(R (R Z6638 u46 46) u110 110),Z2753,Z2753⟩⟩,⟨⟨Z517,Z3868,(R Z7587 u64 64),Z517⟩,⟨Z1288,(R Z5329 u103 103),Z1288,Z1288⟩,⟨(R u121 Z2121 121),Z5795,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2948 57),(R (R Z6835 u46 46) u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u79 Z734 79),(R Z4398 u114 114),(R Z7732 u64 64),(R u79 Z734 79)⟩,⟨(R Z1419 u32 32),Z5471,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2258,Z6074,Z2258,Z2258⟩,⟨Z3237,Z7042,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3546,Z7233,(R u4 Z154 4)⟩,⟨(R u4 Z989 4),(R Z4606 u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1749,(R (R (R Z5619 u32 32) u96 96) u114 114),Z1749,Z1749⟩,⟨Z2666,(R (R Z6434 u46 46) u110 110),Z2666,Z2666⟩⟩,⟨⟨(R u4 Z351 4),Z3737,Z7462,(R u4 Z351 4)⟩,⟨Z1157,(R Z5176 u112 112),Z1157,Z1157⟩,⟨(R Z1971 u110 110),(R Z5720 u103 103),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2807 53),Z6682,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4137 u32 32) u96 96),Z7633,(R u4 Z564 4)⟩,⟨Z1320,(R Z5360 u124 124),Z1320,Z1320⟩,⟨Z2166,(R Z5822 u112 112),Z2166,Z2166⟩,⟨(R u57 Z3003 57),(R Z6882 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4437 u32 32) u96 96),(R Z7795 u64 64),(R u79 Z750 79)⟩,⟨Z1473,Z5508,Z1473,Z1473⟩,⟨Z2310,Z6145,Z2310,Z2310⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z7090,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3593,(R Z7277 u64 64),(R u68 Z171 68)⟩,⟨(R u53 Z1032 53),(R (R Z4677 u114 114) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1814 u103 103),(R (R (R (R Z5635 u32 32) u96 96) u112 112) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R (R Z2714 u114 114) u120 120) u124 124),Z6506,(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R Z2714 u114 114) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z392 1),Z3783,Z7501,(R u1 Z392 1)⟩,⟨Z1182,(R (R (R Z5241 u32 32) u96 96) u114 114),Z1182,Z1182⟩,⟨Z2032,(R (R Z5742 u103 103) u114 114),Z2032,Z2032⟩,⟨Z2878,Z6736,Z2878,Z2878⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4236,(R (R Z7663 u46 46) u110 110),(R (R Z622 u14 14) u15 15)⟩,⟨Z1346,(R Z5402 u112 112),Z1346,Z1346⟩,⟨Z2198,(R Z5864 u120 120),Z2198,Z2198⟩,⟨Z3067,Z6940,Z3067,Z3067⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R (R (R Z4459 u32 32) u96 96) u124 124),(R (R Z7827 u46 46) u110 110),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1509,(R Z5532 u103 103),Z1509,Z1509⟩,⟨Z2404,Z6222,Z2404,Z2404⟩,⟨Z3372,Z7122,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3380,Z7143,(R u1 Z9 1)⟩,⟨(R u65 Z849 65),(R (R Z4464 u32 32) u96 96),(R Z7836 u64 64),(R u65 Z849 65)⟩,⟨Z1531,Z5542,Z1531,Z1531⟩,⟨Z2413,Z6242,Z2413,Z2413⟩⟩,⟨⟨(R u1 Z176 1),Z3613,(R Z7286 u64 64),(R u1 Z176 1)⟩,⟨(R u117 Z1056 117),(R Z4718 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1822 4),(R (R (R (R Z5640 u32 32) u96 96) u114 114) u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2721 53),(R (R Z6517 u46 46) u110 110),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3799,(R Z7511 u64 64),(R u65 Z418 65)⟩,⟨Z1198,(R (R Z5246 u32 32) u96 96),Z1198,Z1198⟩,⟨Z2038,(R (R Z5750 u103 103) u124 124),Z2038,Z2038⟩,⟨(R Z2885 u64 64),Z6752,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R (R Z4262 u32 32) u96 96),(R (R Z7674 u46 46) u110 110),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1363,(R (R Z5418 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2213,(R Z5871 u120 120),Z2213,Z2213⟩,⟨(R Z3077 u64 64),Z6964,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3428,(R (R (R Z7169 u46 46) u64 64) u110 110),(R u65 Z29 65)⟩,⟨(R Z913 u114 114),(R Z4518 u103 103),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1590,(R (R (R Z5592 u32 32) u96 96) u114 114),Z1590,Z1590⟩,⟨(R Z2479 u64 64),Z6326,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨Z225,Z3675,Z7385,Z225⟩,⟨Z1098,(R (R Z5115 u32 32) u96 96),Z1098,Z1098⟩,⟨(R u68 Z1860 68),(R (R Z5656 u103 103) u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2740 117),Z6578,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z466 u14 14),Z3839,(R Z7556 u64 64),(R Z466 u14 14)⟩,⟨(R u57 Z1254 57),(R (R Z5294 u112 112) u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2083,(R Z5780 u124 124),Z2083,Z2083⟩,⟨(R u121 Z2936 121),Z6804,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4326 u103 103),(R Z7704 u64 64),(R u78 Z690 78)⟩,⟨Z1392,(R Z5454 u103 103),Z1392,Z1392⟩,⟨Z2238,Z6018,Z2238,Z2238⟩,⟨Z3199,(R (R Z7012 u46 46) u110 110),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3500,Z7204,(R u4 (R u1 Z90 1) 4)⟩,⟨Z968,Z4553,Z968,Z968⟩,⟨(R u65 Z1698 65),(R (R Z5608 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,Z6382,Z2613,Z2613⟩⟩,⟨⟨(R Z306 u15 15),Z3715,(R (R Z7430 u46 46) u110 110),(R Z306 u15 15)⟩,⟨Z1129,(R (R Z5145 u103 103) u124 124),Z1129,Z1129⟩,⟨Z1924,(R Z5699 u124 124),Z1924,Z1924⟩,⟨(R u53 Z2758 53),Z6654,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u79 Z538 79),Z3877,Z7603,(R u79 Z538 79)⟩,⟨Z1299,(R (R Z5344 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2131,(R Z5801 u112 112),Z2131,Z2131⟩,⟨(R u57 Z2953 57),Z6850,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u79 Z739 79),(R (R Z4424 u32 32) u96 96),(R (R Z7764 u46 46) u110 110),(R u79 Z739 79)⟩,⟨(R Z1444 u124 124),Z5479,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2268,Z6094,Z2268,Z2268⟩,⟨Z3246,Z7066,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3568,(R (R Z7244 u46 46) u110 110),(R u68 Z160 68)⟩,⟨(R u68 Z1006 68),(R Z4639 u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1764 u114 114),(R (R Z5624 u32 32) u96 96),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2673,Z6469,Z2673,Z2673⟩⟩,⟨⟨(R u68 Z366 68),Z3756,(R (R Z7470 u46 46) u110 110),(R u68 Z366 68)⟩,⟨Z1165,(R (R Z5195 u32 32) u96 96),Z1165,Z1165⟩,⟨(R Z1976 u110 110),(R (R Z5728 u103 103) u120 120),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2818 53),(R (R Z6694 u46 46) u110 110),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4174 u120 120),(R Z7642 u64 64),(R u68 Z581 68)⟩,⟨Z1328,(R Z5368 u103 103),Z1328,Z1328⟩,⟨(R Z2184 u110 110),(R (R Z5838 u112 112) u114 114),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u57 Z3014 57),Z6899,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z4444 u32 32) u96 96) u112 112),Z7806,(R u79 Z755 79)⟩,⟨Z1484,(R (R Z5513 u32 32) u96 96),Z1484,Z1484⟩,⟨(R Z2320 u46 46),Z6162,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3321,Z7105,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3386,Z7152,(R u1 Z14 1)⟩,⟨Z864,(R (R Z4468 u32 32) u96 96),(R Z7841 u64 64),Z864⟩,⟨Z1535,Z5557,Z1535,Z1535⟩,⟨Z2439,Z6270,Z2439,Z2439⟩⟩,⟨⟨(R u1 Z186 1),Z3633,(R Z7291 u64 64),(R u1 Z186 1)⟩,⟨(R u117 Z1064 117),Z4731,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1831 4),(R (R (R Z5644 u32 32) u96 96) u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2725 53),(R Z6529 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3805,(R (R Z7518 u46 46) u110 110),(R u65 Z427 65)⟩,⟨Z1211,(R Z5258 u103 103),Z1211,Z1211⟩,⟨Z2046,Z5756,Z2046,Z2046⟩,⟨(R u57 Z2918 57),Z6761,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4270 u103 103),(R (R Z7678 u46 46) u110 110),(R u78 Z635 78)⟩,⟨Z1368,(R (R Z5434 u32 32) u96 96),Z1368,Z1368⟩,⟨Z2219,Z5962,Z2219,Z2219⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6971,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3445,Z7182,(R u65 Z33 65)⟩,⟨Z917,(R Z4524 u103 103),Z917,Z917⟩,⟨Z1594,(R (R Z5596 u32 32) u96 96),Z1594,Z1594⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6342,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R Z253 u14 14),Z3683,(R Z7397 u64 64),(R Z253 u14 14)⟩,⟨Z1104,(R (R Z5119 u32 32) u96 96),Z1104,Z1104⟩,⟨Z1871,Z5663,Z1871,Z1871⟩,⟨(R u117 Z2745 117),Z6602,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z476,Z3858,Z7567,Z476⟩,⟨(R u121 Z1271 121),(R (R Z5314 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2099 57),(R Z5786 u124 124),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2941 121),Z6821,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4362,Z7721,(R (R u78 Z700 78) u110 110)⟩,⟨Z1398,(R Z5459 u103 103),Z1398,Z1398⟩,⟨Z2242,Z6034,Z2242,Z2242⟩,⟨(R Z3208 u110 110),(R Z7026 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3527,Z7220,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z976 4),(R Z4566 u114 114),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1724,(R (R Z5612 u32 32) u96 96),Z1724,Z1724⟩,⟨Z2635,Z6406,Z2635,Z2635⟩⟩,⟨⟨(R u4 Z335 4),Z3721,Z7438,(R u4 Z335 4)⟩,⟨Z1134,(R Z5150 u112 112),Z1134,Z1134⟩,⟨(R Z1948 u46 46),(R Z5708 u103 103),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2762 53),Z6666,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3881,(R (R Z7619 u46 46) u110 110),(R u4 Z551 4)⟩,⟨Z1308,(R (R (R Z5348 u32 32) u96 96) u120 120),Z1308,Z1308⟩,⟨Z2145,(R Z5807 u120 120),Z2145,Z2145⟩,⟨(R u121 Z2978 121),(R (R Z6859 u46 46) u110 110),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4428 u32 32) u96 96) u103 103),(R (R Z7783 u46 46) u110 110),(R u79 Z743 79)⟩,⟨Z1448,(R (R Z5490 u112 112) u120 120),Z1448,Z1448⟩,⟨(R Z2290 u112 112),Z6106,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3259,Z7076,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3581,Z7255,(R u68 Z164 68)⟩,⟨(R u68 Z1013 68),(R (R Z4658 u112 112) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1787,(R (R (R Z5628 u32 32) u96 96) u120 120),Z1787,Z1787⟩,⟨Z2680,(R (R Z6478 u46 46) u110 110),Z2680,Z2680⟩⟩,⟨⟨(R u68 Z373 68),Z3762,Z7476,(R u68 Z373 68)⟩,⟨Z1172,(R (R Z5222 u32 32) u96 96),Z1172,Z1172⟩,⟨Z1986,(R (R (R Z5734 u103 103) u112 112) u120 120),Z1986,Z1986⟩,⟨(R u53 Z2822 53),(R Z6706 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z590 68),Z4198,Z7650,(R u68 Z590 68)⟩,⟨Z1337,(R Z5376 u114 114),Z1337,Z1337⟩,⟨(R Z2188 u110 110),(R (R Z5849 u112 112) u120 120),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u121 Z3038 121),Z6910,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z4449 u32 32) u96 96),(R (R (R Z7814 u46 46) u64 64) u110 110),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1496,(R (R (R Z5517 u32 32) u96 96) u120 120),Z1496,Z1496⟩,⟨(R Z2344 u110 110),Z6178,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3341,Z7110,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3415,Z7158,(R u65 Z21 65)⟩,⟨Z882,(R Z4486 u112 112),(R (R (R Z7845 u46 46) u64 64) u110 110),Z882⟩,⟨(R u78 Z1545 78),(R Z5575 u114 114),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R (R Z2448 u103 103) u112 112),Z6294,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩⟩,⟨⟨(R u65 Z206 65),Z3641,Z7330,(R u65 Z206 65)⟩,⟨Z1070,(R Z5077 u103 103),Z1070,Z1070⟩,⟨(R u4 Z1837 4),(R (R (R Z5648 u32 32) u96 96) u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2729 53),Z6546,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z436,Z3826,(R (R Z7527 u46 46) u110 110),Z436⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5264 u103 103) u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2053,(R (R Z5768 u112 112) u114 114),Z2053,Z2053⟩,⟨(R u57 Z2926 57),Z6787,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 Z641 79),Z4296,(R (R Z7683 u46 46) u110 110),(R u79 Z641 79)⟩,⟨Z1375,(R (R Z5438 u32 32) u96 96),Z1375,Z1375⟩,⟨Z2223,Z5978,Z2223,Z2223⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6980,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3471,Z7191,(R u4 (R u1 Z38 1) 4)⟩,⟨Z940,(R Z4536 u103 103),Z940,Z940⟩,⟨(R u79 Z1598 79),(R (R (R Z5600 u32 32) u96 96) u103 103),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6358,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u78 Z268 78),Z3691,Z7409,(R u78 Z268 78)⟩,⟨Z1117,(R (R (R Z5123 u32 32) u96 96) u120 120),Z1117,Z1117⟩,⟨(R u53 Z1888 53),(R Z5680 u112 112),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2750 117),(R Z6626 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z493,Z3862,(R Z7577 u64 64),Z493⟩,⟨(R u121 Z1279 121),(R Z5321 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2115 121),(R Z5792 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2945 121),(R Z6828 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4374,(R (R Z7728 u46 46) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1410,(R Z5466 u112 112),Z1410,Z1410⟩,⟨Z2249,Z6050,Z2249,Z2249⟩,⟨(R Z3233 u64 64),(R Z7035 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3536,Z7227,(R u4 Z146 4)⟩,⟨(R u4 Z984 4),(R Z4596 u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1735,(R (R Z5616 u32 32) u96 96),Z1735,Z1735⟩,⟨Z2661,Z6425,Z2661,Z2661⟩⟩,⟨⟨(R u4 Z345 4),Z3729,Z7459,(R u4 Z345 4)⟩,⟨Z1146,Z5163,Z1146,Z1146⟩,⟨Z1962,(R Z5715 u103 103),Z1962,Z1962⟩,⟨(R u117 Z2789 117),(R (R Z6674 u46 46) u110 110),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3885,Z7630,(R u4 Z560 4)⟩,⟨Z1313,(R Z5352 u103 103),Z1313,Z1313⟩,⟨(R Z2161 u46 46),(R Z5814 u124 124),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3000 57),(R Z6877 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4432 u32 32) u96 96),(R Z7790 u64 64),(R u79 Z747 79)⟩,⟨Z1470,(R Z5505 u120 120),Z1470,Z1470⟩,⟨(R (R Z2294 u112 112) u124 124),Z6126,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨(R (R (R Z3311 u112 112) u120 120) u124 124),Z7083,(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3587,(R (R Z7268 u46 46) u110 110),(R u68 Z168 68)⟩,⟨Z1023,(R Z4672 u112 112),Z1023,Z1023⟩,⟨Z1799,(R (R (R (R Z5632 u32 32) u96 96) u112 112) u114 114),Z1799,Z1799⟩,⟨Z2689,Z6498,Z2689,Z2689⟩⟩,⟨⟨Z384,Z3778,(R (R Z7484 u46 46) u110 110),Z384⟩,⟨Z1179,(R (R Z5238 u32 32) u96 96),Z1179,Z1179⟩,⟨Z2001,(R (R (R Z5739 u103 103) u114 114) u120 120),Z2001,Z2001⟩,⟨Z2865,Z6725,Z2865,Z2865⟩⟩,⟨⟨Z619,Z4214,Z7658,Z619⟩,⟨Z1341,(R Z5390 u112 112),Z1341,Z1341⟩,⟨Z2194,(R Z5855 u114 114),Z2194,Z2194⟩,⟨Z3060,Z6926,Z3060,Z3060⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R (R Z4456 u32 32) u96 96) u120 120),(R (R Z7819 u46 46) u110 110),(R (R Z783 u15 15) u32 32)⟩,⟨Z1500,(R Z5521 u103 103),Z1500,Z1500⟩,⟨Z2401,Z6210,Z2401,Z2401⟩,⟨Z3355,Z7115,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3422,(R Z7162 u64 64),(R u65 Z25 65)⟩,⟨Z891,(R Z4502 u124 124),(R (R (R Z7851 u46 46) u64 64) u110 110),Z891⟩,⟨Z1564,(R (R Z5588 u32 32) u96 96),Z1564,Z1564⟩,⟨Z2472,Z6310,Z2472,Z2472⟩⟩,⟨⟨(R u65 Z213 65),Z3647,(R Z7352 u64 64),(R u65 Z213 65)⟩,⟨Z1088,(R (R Z5089 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u68 Z1853 68),(R (R Z5652 u32 32) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2736 53),Z6558,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3830,Z7537,(R Z461 u14 14)⟩,⟨(R u57 Z1239 57),(R Z5270 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z5774 u114 114),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u121 Z2930 121),Z6794,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4317 u32 32) u96 96),(R (R Z7693 u46 46) u110 110),(R u78 Z683 78)⟩,⟨Z1388,(R (R Z5442 u32 32) u96 96),Z1388,Z1388⟩,⟨Z2232,Z6002,Z2232,Z2232⟩,⟨(R Z3180 u64 64),(R Z6991 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3491,(R (R Z7198 u46 46) u110 110),(R u68 (R u65 Z64 65) 68)⟩,⟨Z961,(R Z4546 u103 103),Z961,Z961⟩,⟨Z1680,(R (R (R (R Z5604 u32 32) u96 96) u103 103) u120 120),Z1680,Z1680⟩,⟨Z2581,Z6374,Z2581,Z2581⟩⟩,⟨⟨Z281,Z3708,Z7421,Z281⟩,⟨Z1125,Z5130,Z1125,Z1125⟩,⟨(R u117 Z1907 117),(R Z5693 u114 114),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2754 53),Z6642,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u79 Z526 79),Z3873,Z7595,(R u79 Z526 79)⟩,⟨Z1289,(R (R Z5340 u32 32) u96 96),Z1289,Z1289⟩,⟨(R u121 Z2123 121),(R (R Z5796 u112 112) u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2949 57),Z6837,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u79 Z735 79),(R Z4406 u120 120),(R (R Z7755 u46 46) u110 110),(R u79 Z735 79)⟩,⟨(R Z1420 u32 32),Z5473,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2261,Z6077,Z2261,Z2261⟩,⟨Z3242,Z7047,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3547,(R (R Z7234 u46 46) u110 110),(R u4 Z155 4)⟩,⟨(R u4 Z990 4),(R Z4610 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1760,(R (R Z5620 u32 32) u96 96),Z1760,Z1760⟩,⟨Z2667,Z6438,Z2667,Z2667⟩⟩,⟨⟨(R u4 Z352 4),Z3738,(R (R Z7464 u46 46) u110 110),(R u4 Z352 4)⟩,⟨Z1158,(R Z5178 u114 114),Z1158,Z1158⟩,⟨(R Z1972 u110 110),(R (R Z5721 u103 103) u120 120),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2808 53),(R Z6685 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4138 u32 32) u96 96),Z7635,(R u4 Z566 4)⟩,⟨Z1322,Z5361,Z1322,Z1322⟩,⟨Z2176,(R Z5823 u114 114),Z2176,Z2176⟩,⟨(R u57 Z3010 57),(R Z6883 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4438 u32 32) u96 96),(R Z7796 u64 64),(R u79 Z751 79)⟩,⟨Z1474,(R (R Z5509 u32 32) u96 96),Z1474,Z1474⟩,⟨Z2313,Z6146,Z2313,Z2313⟩,⟨(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R (R Z7091 u46 46) u110 110),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3594,(R (R Z7279 u46 46) u110 110),(R u68 Z172 68)⟩,⟨(R u53 Z1033 53),(R (R Z4682 u114 114) u124 124),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1815,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1815,Z1815⟩,⟨(R (R Z2715 u114 114) u120 120),Z6509,(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩⟩,⟨⟨(R u1 Z395 1),Z3784,Z7502,(R u1 Z395 1)⟩,⟨Z1186,(R (R Z5242 u32 32) u96 96),Z1186,Z1186⟩,⟨Z2033,(R Z5745 u103 103),Z2033,Z2033⟩,⟨(R Z2880 u64 64),Z6742,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4240 u120 120),Z7665,(R (R Z623 u14 14) u15 15)⟩,⟨Z1347,(R (R Z5404 u114 114) u120 120),Z1347,Z1347⟩,⟨Z2206,(R Z5866 u124 124),Z2206,Z2206⟩,⟨Z3072,(R Z6945 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4460 u32 32) u96 96) u124 124),(R (R (R Z7829 u46 46) u64 64) u110 110),(R u1 Z814 1)⟩,⟨Z1518,(R (R Z5535 u103 103) u112 112),Z1518,Z1518⟩,⟨Z2406,Z6226,Z2406,Z2406⟩,⟨Z3373,(R (R Z7124 u46 46) u110 110),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3382,(R Z7144 u64 64),(R u1 Z11 1)⟩,⟨(R u65 Z851 65),(R (R Z4465 u32 32) u96 96),(R (R Z7837 u46 46) u110 110),(R u65 Z851 65)⟩,⟨(R u78 Z1532 78),(R Z5544 u112 112),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2415,Z6250,Z2415,Z2415⟩⟩,⟨⟨(R u1 Z180 1),Z3620,(R (R Z7287 u46 46) u110 110),(R u1 Z180 1)⟩,⟨(R u117 Z1058 117),(R Z4720 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1825 4),(R (R (R Z5641 u32 32) u96 96) u114 114),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2722 53),(R (R Z6518 u46 46) u110 110),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3800,Z7514,(R u65 Z421 65)⟩,⟨(R Z1203 u32 32),(R Z5247 u103 103),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2040,(R Z5752 u103 103),Z2040,Z2040⟩,⟨(R u57 Z2914 57),Z6758,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4263 u32 32) u96 96),Z7675,(R u78 Z631 78)⟩,⟨Z1364,(R (R Z5431 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2215,(R Z5872 u124 124),Z2215,Z2215⟩,⟨(R Z3078 u64 64),Z6965,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3430,(R Z7171 u64 64),(R u65 Z30 65)⟩,⟨(R Z914 u114 114),(R Z4519 u103 103),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u79 Z1591 79),(R (R Z5593 u32 32) u96 96),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6330,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨Z228,Z3677,Z7386,Z228⟩,⟨Z1101,(R (R (R Z5116 u32 32) u96 96) u103 103),Z1101,Z1101⟩,⟨(R u68 Z1862 68),(R (R Z5657 u103 103) u114 114),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2741 117),(R (R Z6586 u46 46) u110 110),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z467 78),Z3840,(R (R Z7562 u46 46) u110 110),(R u78 Z467 78)⟩,⟨(R u121 Z1265 121),(R (R Z5299 u114 114) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2086 57),Z5781,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2937 121),(R Z6805 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4329,(R (R Z7708 u46 46) u110 110),(R u78 Z692 78)⟩,⟨Z1393,(R Z5455 u103 103),Z1393,Z1393⟩,⟨Z2239,Z6022,Z2239,Z2239⟩,⟨(R Z3205 u110 110),(R (R Z7018 u46 46) u110 110),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3501,Z7209,(R u4 (R u1 Z91 1) 4)⟩,⟨Z969,Z4554,Z969,Z969⟩,⟨(R u65 Z1700 65),(R (R Z5609 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2621,(R (R Z6386 u46 46) u110 110),Z2621,Z2621⟩⟩,⟨⟨(R u79 Z321 79),Z3716,Z7431,(R u79 Z321 79)⟩,⟨Z1130,(R Z5146 u103 103),Z1130,Z1130⟩,⟨Z1937,(R (R Z5702 u120 120) u124 124),Z1937,Z1937⟩,⟨(R u53 Z2759 53),(R (R Z6658 u46 46) u110 110),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z543,Z3878,(R Z7604 u64 64),Z543⟩,⟨Z1300,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1300,Z1300⟩,⟨Z2136,(R Z5802 u114 114),Z2136,Z2136⟩,⟨(R u57 Z2954 57),Z6854,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u79 Z740 79),(R (R (R Z4425 u32 32) u96 96) u103 103),(R (R (R Z7765 u46 46) u64 64) u110 110),(R u79 Z740 79)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5483,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2270,(R Z6098 u64 64),Z2270,Z2270⟩,⟨Z3247,(R Z7067 u64 64),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3569,Z7246,(R u68 Z161 68)⟩,⟨(R u68 Z1008 68),Z4646,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1765,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1765,Z1765⟩,⟨Z2677,Z6470,Z2677,Z2677⟩⟩,⟨⟨(R u68 Z367 68),Z3758,Z7472,(R u68 Z367 68)⟩,⟨Z1166,(R Z5202 u114 114),Z1166,Z1166⟩,⟨Z1982,(R (R Z5729 u103 103) u124 124),Z1982,Z1982⟩,⟨(R u53 Z2819 53),(R (R (R Z6697 u46 46) u64 64) u110 110),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4178 u124 124),Z7643,(R u68 Z586 68)⟩,⟨Z1331,(R (R Z5370 u103 103) u124 124),Z1331,Z1331⟩,⟨(R Z2185 u110 110),(R (R (R Z5839 u112 112) u114 114) u120 120),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u57 Z3015 57),(R Z6900 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u79 Z756 79),(R (R (R Z4446 u32 32) u96 96) u114 114),(R Z7807 u64 64),(R u79 Z756 79)⟩,⟨Z1485,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1485,Z1485⟩,⟨Z2321,(R Z6168 u64 64),Z2321,Z2321⟩,⟨Z3323,(R Z7106 u64 64),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3390,(R (R Z7154 u46 46) u110 110),(R u1 Z15 1)⟩,⟨Z869,(R Z4470 u103 103),(R Z7842 u64 64),Z869⟩,⟨(R u78 Z1536 78),(R Z5563 u124 124),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u79 Z2440 79),Z6274,(R u79 Z2440 79),(R u79 Z2440 79)⟩⟩,⟨⟨(R u1 Z187 1),Z3635,(R Z7292 u64 64),(R u1 Z187 1)⟩,⟨(R u117 Z1065 117),(R (R Z5060 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1833 4),(R (R Z5645 u32 32) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2726 53),(R Z6530 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3806,Z7520,(R u65 Z428 65)⟩,⟨(R Z1229 u96 96),(R Z5259 u103 103),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2047,Z5759,Z2047,Z2047⟩,⟨(R u57 Z2920 57),Z6762,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4272 u103 103),Z7679,(R u79 Z637 79)⟩,⟨Z1372,(R (R Z5435 u32 32) u96 96),Z1372,Z1372⟩,⟨Z2220,Z5966,Z2220,Z2220⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6973,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3446,Z7186,(R u65 Z34 65)⟩,⟨Z928,(R (R Z4526 u103 103) u112 112),Z928,Z928⟩,⟨(R u79 Z1595 79),(R (R Z5597 u32 32) u96 96),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6346 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R Z254 u14 14),Z3684,Z7399,(R Z254 u14 14)⟩,⟨Z1113,(R (R (R Z5120 u32 32) u96 96) u112 112),Z1113,Z1113⟩,⟨(R u53 Z1874 53),(R Z5665 u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2747 117),Z6606,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z479 78),Z3859,Z7572,(R u78 Z479 78)⟩,⟨(R u121 Z1274 121),Z5315,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2100 57),(R Z5787 u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2942 121),Z6823,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z4369 u32 32) u96 96),(R Z7722 u64 64),(R (R u78 Z701 78) u110 110)⟩,⟨Z1403,(R (R Z5460 u103 103) u120 120),Z1403,Z1403⟩,⟨Z2243,Z6038,Z2243,Z2243⟩,⟨(R Z3209 u110 110),(R (R Z7031 u46 46) u110 110),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3530,Z7221,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z978 4),(R Z4577 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1726,(R (R (R Z5613 u32 32) u96 96) u120 120),Z1726,Z1726⟩,⟨Z2639,Z6410,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z339 4),Z3722,Z7442,(R u4 Z339 4)⟩,⟨Z1135,(R Z5154 u124 124),Z1135,Z1135⟩,⟨(R Z1949 u46 46),(R (R Z5710 u103 103) u112 112),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2763 53),(R Z6669 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3882,Z7621,(R u4 Z554 4)⟩,⟨Z1310,(R (R (R Z5349 u32 32) u96 96) u124 124),Z1310,Z1310⟩,⟨Z2151,Z5809,Z2151,Z2151⟩,⟨(R u121 Z2979 121),Z6861,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4429 u32 32) u96 96),Z7785,(R u79 Z744 79)⟩,⟨Z1450,(R Z5494 u114 114),Z1450,Z1450⟩,⟨(R (R Z2291 u112 112) u124 124),Z6110,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3260,(R (R Z7078 u46 46) u110 110),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3583,Z7259,(R u68 Z165 68)⟩,⟨(R u68 Z1015 68),(R (R Z4660 u112 112) u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1788,(R (R (R Z5629 u32 32) u96 96) u124 124),Z1788,Z1788⟩,⟨Z2681,(R Z6490 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u68 Z377 68),Z3763,Z7477,(R u68 Z377 68)⟩,⟨Z1176,(R (R Z5235 u32 32) u96 96),Z1176,Z1176⟩,⟨Z1995,(R (R Z5736 u103 103) u112 112),Z1995,Z1995⟩,⟨(R u117 Z2843 117),(R Z6710 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4202 u32 32) u96 96),(R Z7651 u64 64),(R u68 Z592 68)⟩,⟨Z1338,(R Z5379 u124 124),Z1338,Z1338⟩,⟨Z2189,(R (R Z5850 u112 112) u124 124),Z2189,Z2189⟩,⟨(R u121 Z3039 121),Z6911,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z4450 u32 32) u96 96),(R Z7816 u64 64),(R (R Z780 u14 14) u15 15)⟩,⟨Z1497,(R (R (R Z5518 u32 32) u96 96) u124 124),Z1497,Z1497⟩,⟨(R Z2345 u110 110),Z6182,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3351,Z7111,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3417,(R (R Z7159 u46 46) u110 110),(R u65 Z22 65)⟩,⟨Z885,(R Z4490 u114 114),(R Z7847 u64 64),Z885⟩,⟨(R u78 Z1546 78),(R Z5583 u120 120),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2459,Z6298,Z2459,Z2459⟩⟩,⟨⟨(R u65 Z207 65),Z3642,Z7341,(R u65 Z207 65)⟩,⟨Z1076,(R Z5081 u112 112),Z1076,Z1076⟩,⟨(R u4 Z1838 4),(R (R (R Z5649 u32 32) u96 96) u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2731 53),Z6550,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z440,Z3827,(R Z7530 u64 64),Z440⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5266 u103 103),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2055,(R Z5769 u112 112),Z2055,Z2055⟩,⟨(R u57 Z2927 57),(R (R Z6789 u46 46) u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4302 u124 124),(R (R (R Z7684 u46 46) u64 64) u110 110),(R u78 Z679 78)⟩,⟨Z1378,(R (R (R Z5439 u32 32) u96 96) u120 120),Z1378,Z1378⟩,⟨Z2224,Z5982,Z2224,Z2224⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6981 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3472,Z7195,(R u4 (R u1 Z39 1) 4)⟩,⟨Z941,(R (R Z4538 u103 103) u120 120),Z941,Z941⟩,⟨(R u79 Z1599 79),(R (R (R (R Z5601 u32 32) u96 96) u103 103) u112 112),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2572,Z6362,Z2572,Z2572⟩⟩,⟨⟨(R u78 Z269 78),Z3692,(R Z7410 u64 64),(R u78 Z269 78)⟩,⟨Z1119,(R (R (R Z5124 u32 32) u96 96) u124 124),Z1119,Z1119⟩,⟨(R u53 Z1891 53),(R Z5684 u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2751 117),Z6630,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z514 u15 15),Z3863,Z7582,(R Z514 u15 15)⟩,⟨(R u121 Z1280 121),(R Z5324 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2117 121),(R Z5793 u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2946,Z6831,Z2946,Z2946⟩⟩,⟨⟨(R u79 Z732 79),(R Z4379 u103 103),(R (R (R Z7729 u46 46) u64 64) u110 110),(R u79 Z732 79)⟩,⟨(R Z1415 u32 32),(R Z5467 u114 114),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2254,Z6054,Z2254,Z2254⟩,⟨(R Z3234 u64 64),(R Z7036 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3540,Z7230,(R u4 Z152 4)⟩,⟨(R u4 Z986 4),(R Z4598 u114 114),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1736,(R (R Z5617 u32 32) u96 96),Z1736,Z1736⟩,⟨Z2663,Z6426,Z2663,Z2663⟩⟩,⟨⟨(R u4 Z346 4),Z3733,(R Z7460 u64 64),(R u4 Z346 4)⟩,⟨Z1151,(R Z5169 u124 124),Z1151,Z1151⟩,⟨Z1963,(R Z5717 u103 103),Z1963,Z1963⟩,⟨(R (R Z2805 u114 114) u120 120),Z6677,(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩⟩,⟨⟨(R u4 Z561 4),Z3886,(R Z7631 u64 64),(R u4 Z561 4)⟩,⟨Z1315,(R Z5356 u112 112),Z1315,Z1315⟩,⟨(R Z2162 u46 46),(R Z5815 u124 124),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3001 57),(R (R Z6879 u46 46) u110 110),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4434 u32 32) u96 96),(R (R (R Z7793 u46 46) u64 64) u110 110),(R u79 Z748 79)⟩,⟨Z1471,(R Z5506 u124 124),Z1471,Z1471⟩,⟨Z2295,Z6130,Z2295,Z2295⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),Z7087,(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3589,Z7272,(R u68 Z169 68)⟩,⟨(R u53 Z1027 53),(R Z4674 u114 114),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1805,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1805,Z1805⟩,⟨Z2690,Z6501,Z2690,Z2690⟩⟩,⟨⟨Z387,Z3780,(R (R (R Z7485 u46 46) u64 64) u110 110),Z387⟩,⟨Z1180,(R (R Z5239 u32 32) u96 96),Z1180,Z1180⟩,⟨Z2003,(R (R (R Z5740 u103 103) u114 114) u124 124),Z2003,Z2003⟩,⟨Z2872,(R Z6730 u64 64),Z2872,Z2872⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4220,(R Z7659 u64 64),(R (R Z620 u14 14) u15 15)⟩,⟨Z1342,(R (R Z5399 u112 112) u120 120),Z1342,Z1342⟩,⟨Z2195,(R (R Z5859 u114 114) u120 120),Z2195,Z2195⟩,⟨Z3061,Z6933,Z3061,Z3061⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R (R Z4457 u32 32) u96 96) u124 124),Z7821,(R (R Z784 u14 14) u32 32)⟩,⟨Z1505,(R Z5525 u112 112),Z1505,Z1505⟩,⟨Z2402,Z6214,Z2402,Z2402⟩,⟨Z3357,Z7116,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3424,(R Z7166 u64 64),(R u65 Z26 65)⟩,⟨Z895,Z4506,(R Z7852 u64 64),Z895⟩,⟨Z1566,(R (R Z5589 u32 32) u96 96),Z1566,Z1566⟩,⟨(R (R Z2475 u46 46) u64 64),Z6314,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z214 65),Z3649,Z7368,(R u65 Z214 65)⟩,⟨Z1090,(R (R Z5102 u32 32) u96 96),Z1090,Z1090⟩,⟨(R u68 Z1854 68),(R Z5653 u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2737 117),Z6562,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z462 u14 14),Z3833,(R (R Z7542 u46 46) u110 110),(R Z462 u14 14)⟩,⟨(R u57 Z1242 57),Z5272,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R Z5775 u114 114) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨(R u121 Z2932 121),Z6798,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4318 u32 32) u96 96),(R Z7696 u64 64),(R u78 Z684 78)⟩,⟨Z1389,(R Z5443 u103 103),Z1389,Z1389⟩,⟨Z2233,Z6006,Z2233,Z2233⟩,⟨(R (R Z3181 u46 46) u64 64),Z7003,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3493,Z7200,(R u68 (R u65 Z65 65) 68)⟩,⟨Z964,(R Z4550 u103 103),Z964,Z964⟩,⟨(R u65 Z1689 65),(R (R (R (R Z5605 u32 32) u96 96) u103 103) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2582,Z6377,Z2582,Z2582⟩⟩,⟨⟨(R Z302 u15 15),Z3710,Z7423,(R Z302 u15 15)⟩,⟨Z1126,(R Z5131 u112 112),Z1126,Z1126⟩,⟨(R u117 Z1914 117),(R (R Z5695 u114 114) u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2755 53),Z6646,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u79 Z531 79),Z3874,Z7599,(R u79 Z531 79)⟩,⟨Z1290,(R (R (R Z5341 u32 32) u96 96) u103 103),Z1290,Z1290⟩,⟨(R u121 Z2125 121),(R Z5797 u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2950 57),(R Z6838 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u79 Z736 79),(R (R Z4421 u32 32) u96 96),(R Z7758 u64 64),(R u79 Z736 79)⟩,⟨(R Z1441 u96 96),Z5476,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2264,Z6078,Z2264,Z2264⟩,⟨Z3243,Z7051,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3548,Z7236,(R u4 Z156 4)⟩,⟨(R u68 Z999 68),Z4618,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1761 u114 114),(R (R (R Z5621 u32 32) u96 96) u120 120),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2668,Z6442,Z2668,Z2668⟩⟩,⟨⟨(R u4 Z353 4),Z3739,Z7466,(R u4 Z353 4)⟩,⟨Z1160,(R Z5190 u124 124),Z1160,Z1160⟩,⟨Z1973,(R (R Z5722 u103 103) u124 124),Z1973,Z1973⟩,⟨(R u53 Z2809 53),(R Z6686 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4139 u32 32) u96 96),Z7637,(R u68 Z574 68)⟩,⟨Z1325,Z5362,Z1325,Z1325⟩,⟨Z2177,(R (R Z5825 u114 114) u124 124),Z2177,Z2177⟩,⟨(R u57 Z3011 57),Z6889,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4439 u32 32) u96 96),Z7797,(R u79 Z752 79)⟩,⟨Z1476,(R (R (R Z5510 u32 32) u96 96) u103 103),Z1476,Z1476⟩,⟨(R Z2316 u46 46),Z6150,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),Z7093,(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3595,Z7280,(R u68 Z173 68)⟩,⟨(R u53 Z1036 53),Z4702,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z1816 u103 103),(R (R (R Z5637 u32 32) u96 96) u112 112),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R (R Z2716 u114 114) u124 124),Z6510,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩⟩,⟨⟨(R u1 Z398 1),Z3786,Z7506,(R u1 Z398 1)⟩,⟨Z1189,(R (R (R Z5243 u32 32) u96 96) u120 120),Z1189,Z1189⟩,⟨Z2034,(R (R (R Z5747 u103 103) u120 120) u124 124),Z2034,Z2034⟩,⟨(R Z2881 u64 64),(R (R Z6744 u46 46) u110 110),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4254,(R Z7666 u64 64),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1348,(R Z5406 u114 114),Z1348,Z1348⟩,⟨Z2207,Z5868,Z2207,Z2207⟩,⟨(R Z3073 u64 64),Z6948,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4461 u32 32) u96 96),(R Z7831 u64 64),(R u65 Z840 65)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5536 u103 103) u114 114),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2407,(R Z6230 u64 64),Z2407,Z2407⟩,⟨Z3375,Z7126,Z3375,Z3375⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35808 ok35808)
