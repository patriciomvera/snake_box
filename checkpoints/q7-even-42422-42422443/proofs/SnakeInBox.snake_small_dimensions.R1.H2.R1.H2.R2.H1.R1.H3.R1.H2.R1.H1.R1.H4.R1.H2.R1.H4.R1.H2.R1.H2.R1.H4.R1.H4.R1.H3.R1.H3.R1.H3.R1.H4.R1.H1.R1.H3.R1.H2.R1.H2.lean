import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s27942 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 837764092583575557) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 837765192095285294) (lf 1368103) (lf 1368103)) (node (lf 13893214411) (lf 8191075021639542636556) (lf 13893214411) (lf 13893214411)) (node (lf 7584194605) (lf 738675005445144602) (lf 7584194605) (lf 7584194605))) (node (node (lf 1006739467) (lf 112157702848517) (lf 1006739467) (lf 1006739467)) (node (lf 97318390292621) (lf 1135009369000722486) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 8117261024846317568014) (lf 1712209) (lf 1712209)) (node (lf 8523849825) (lf 846764695037116448) (lf 8523849825) (lf 8523849825))) (node (node (lf 84672462880915) (lf 138546921832453) (lf 84672462880915) (lf 84672462880915)) (node (lf 103916265447573) (lf 112157702930508) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332555817037) (lf 6125039689778361270292) (lf 53332555817037) (lf 53332555817037)) (node (lf 3473717) (lf 7305757426680649449520) (lf 3473717) (lf 3473717))) (node (node (lf 51129505521677) (lf 125352782102556) (lf 51129505521677) (lf 51129505521677)) (node (lf 4228309039) (lf 125351842594916) (lf 4228309039) (lf 4228309039)) (node (lf 53332555735073) (lf 8117288050842128351254) (lf 53332555735073) (lf 53332555735073)) (node (lf 3457381) (lf 8560280156475442823248) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1204363) (lf 927837189810274350) (lf 1204363) (lf 1204363)) (node (lf 3288670245) (lf 9298140893534214635566) (lf 3288670245) (lf 3288670245)) (node (lf 100344827939107644646129676) (lf 846753699920838668) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523751535) (lf 846761396502233114) (lf 8523751535) (lf 8523751535))) (node (node (lf 80999653353768227677749252) (lf 113258758389838) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709974640019669132) (lf 119855223881782) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8265082710607389065360) (lf 6936723447322287325198) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3293449) (lf 8191246169420499304480) (lf 3293449) (lf 3293449))) (node (node (lf 10201784454) (lf 1135002771930857500) (lf 10201784454) (lf 10201784454)) (node (lf 1515577) (lf 981897974504931406) (lf 1515577) (lf 1515577)) (node (lf 14832853197) (lf 8560081965106489327636) (lf 14832853197) (lf 14832853197)) (node (lf 3506491) (lf 8560280138883256778800) (lf 3506491) (lf 3506491))) (node (node (lf 6375612439) (lf 810742498443296812) (lf 6375612439) (lf 6375612439)) (node (lf 13356277955) (lf 639588117061419020) (lf 13356277955) (lf 13356277955)) (node (lf 811075) (lf 6936768487716607623190) (lf 811075) (lf 811075)) (lf 3457393))) (node (node (node (lf 188423) (lf 1135006070465789957) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 8043618184630142189620) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 990868890010189836) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584161841) (lf 8191237158922709663770) (lf 7584161841) (lf 7584161841))) (node (node (lf 783705509597364358) (lf 119854284357637) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 96218744414351) (lf 918836587021303866) (lf 96218744414351) (lf 96218744414351)) (node (lf 52232775721043) (lf 936826793187852302) (lf 52232775721043) (lf 52232775721043)) (node (lf 3440925) (lf 828752495550857252) (lf 3440925) (lf 3440925))) (node (node (lf 10805780629) (lf 1008908577555300380) (lf 10805780629) (lf 10805780629)) (node (lf 12617998490) (lf 1008926169741606998) (lf 12617998490) (lf 12617998490)) (node (lf 69825498701903) (lf 7674737328758622568468) (lf 69825498701903) (lf 69825498701903)) (node (lf 3539277) (lf 990895278289043516) (lf 3539277) (lf 3539277))) (node (node (lf 10551960982613844508686) (lf 9297996777246626889772) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 56630687899719) (lf 8559955859918876213260) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208364209916567371846) (lf 8191201127926667378710) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3539325))) (node (node (node (lf 598033) (lf 981886982408585274) (lf 598033) (lf 598033)) (node (lf 6862972516324592599178) (lf 8265123228703135580212) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912858267791) (lf 675618013592076302) (lf 114912858267791) (lf 114912858267791)) (node (lf 1007707) (lf 8560027928508030550048) (lf 1007707) (lf 1007707))) (node (node (lf 10805715087) (lf 123153758814213) (lf 10805715087) (lf 10805715087)) (node (lf 11879686313) (lf 1008908578629353530) (lf 11879686313) (lf 11879686313)) (node (lf 1794139) (lf 6936651393026784149524) (lf 1794139) (lf 1794139)) (node (lf 3391789) (lf 828753595062485030) (lf 3391789) (lf 3391789))) (node (node (lf 119859250946186) (lf 119852807929884) (lf 119859250946186) (lf 119859250946186)) (node (lf 12685107373) (lf 1026940569324912730) (lf 12685107373) (lf 12685107373)) (node (lf 15034212570) (lf 693636810148102166) (lf 15034212570) (lf 15034212570)) (node (lf 3293529) (lf 990900775847247934) (lf 3293529) (lf 3293529))) (node (node (lf 1351717) (lf 1008900882047959084) (lf 1351717) (lf 1351717)) (node (lf 7047028807) (lf 6493947545257412608012) (lf 7047028807) (lf 7047028807)) (node (lf 909355) (lf 999881586957287446) (lf 909355) (lf 909355)) (lf 102258473926661)))) (node (node (node (node (lf 286727) (lf 981879282806915077) (lf 286727) (lf 286727)) (node (lf 56628540137507) (lf 95665028251694) (lf 56628540137507) (lf 56628540137507)) (node (lf 13893198019) (lf 8191093036038052151308) (lf 13893198019) (lf 13893198019)) (node (lf 8389501005) (lf 747682204699901978) (lf 8389501005) (lf 8389501005))) (node (node (lf 11476770955) (lf 112158642372613) (lf 11476770955) (lf 11476770955)) (node (lf 97318390243469) (lf 1135019264605519926) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192781) (lf 6789122473134578204686) (lf 62128917192781) (lf 62128917192781)) (node (lf 211114689167456) (lf 8117414157129253093408) (lf 211114689167456) (lf 211114689167456))) (node (node (lf 10182836929063844724740) (lf 837764092583575580) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103366442524820) (lf 981896876469731404) (lf 103366442524820) (lf 103366442524820)) (node (lf 51133398229021) (lf 7674566191972782178324) (lf 51133398229021) (lf 51133398229021)) (node (lf 3473719) (lf 8191201142220318539824) (lf 3473719) (lf 3473719))) (node (node (lf 51131384569877) (lf 138546787516444) (lf 51131384569877) (lf 51131384569877)) (node (lf 12685090993) (lf 8456634470) (lf 12685090993) (lf 12685090993)) (node (lf 6510288929) (lf 6789140491931134230550) (lf 6510288929) (lf 6510288929)) (lf 3408231))) (node (node (node (lf 1597587) (lf 1135002772669693998) (lf 1597587) (lf 1597587)) (node (lf 7046832169) (lf 1008901982499110958) (lf 7046832169) (lf 7046832169)) (node (lf 121509793849485) (lf 891789696731430924) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449927759) (lf 846761398247063578) (lf 7449927759) (lf 7449927759))) (node (node (lf 112711552868493) (lf 125351037157381) (lf 112711552868493) (lf 112711552868493)) (node (lf 34637904994343) (lf 123153758814262) (lf 34637904994343) (lf 34637904994343)) (node (lf 1008921229187940496) (lf 792711603903922190) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3162383) (lf 8560226086891635212320) (lf 3162383) (lf 3162383))) (node (node (lf 2214797335) (lf 918833285130780700) (lf 2214797335) (lf 2214797335)) (node (lf 1405154423310975000) (lf 113258154082382) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 16980386013) (lf 8191183112428646236180) (lf 16980386013) (lf 16980386013)) (node (lf 3178821) (lf 990893079265787960) (lf 3178821) (lf 3178821))) (node (node (lf 1812127759) (lf 918828887084285996) (lf 1812127759) (lf 1812127759)) (node (lf 1613893) (lf 5534689831825006821388) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280612) (lf 6936804516513626652694) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424627))) (node (node (node (lf 1237127) (lf 7516635141) (lf 1237127) (lf 1237127)) (node (lf 3020251147) (lf 837768495193604148) (lf 3020251147) (lf 3020251147)) (node (lf 1695823) (lf 5534689832924518449166) (lf 1695823) (lf 1695823)) (node (lf 958547) (lf 8117504225823265783834) (lf 958547) (lf 958547))) (node (node (lf 1187857) (lf 119855223881733) (lf 1187857) (lf 1187857)) (node (lf 8781442908838841073806) (lf 1008908577555529786) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232775720983) (lf 1044913185855356942) (lf 52232775720983) (lf 52232775720983)) (node (lf 3359007) (lf 90165859565604) (lf 3359007) (lf 3359007))) (node (node (lf 1269787) (lf 1135009369000722460) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 123152819290198) (lf 1548349) (lf 1548349)) (node (lf 69825364451415) (lf 8191291198819703324692) (lf 69825364451415) (lf 69825364451415)) (node (lf 3457359) (lf 8117459208518689669180) (lf 3457359) (lf 3457359))) (node (node (lf 2214830105) (lf 9298077842039919706156) (lf 2214830105) (lf 2214830105)) (node (lf 98531217785703672605851654) (lf 6493929530858903093260) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243941) (lf 82469278171158) (lf 62129454243941) (lf 62129454243941)) (lf 3441023))) (node (node (node (lf 1187975) (lf 102263641997370) (lf 1187975) (lf 1187975)) (node (lf 26941055082509) (lf 8412724202890844700724) (lf 26941055082509) (lf 26941055082509)) (node (lf 113813078204559) (lf 675618015336906766) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389566525) (lf 8191102054232423186464) (lf 8389566525) (lf 8389566525))) (node (node (lf 11879456909) (lf 125351842578439) (lf 11879456909) (lf 11879456909)) (node (lf 3959857203) (lf 1026922978078392378) (lf 3959857203) (lf 3959857203)) (node (lf 104576584825608357357961242) (lf 8191029990041315360788) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3522861) (lf 8117414160427787976742) (lf 3522861) (lf 3522861))) (node (node (lf 33537319477275) (lf 8456421404) (lf 33537319477275) (lf 33537319477275)) (node (lf 139100906021037) (lf 119855223980122) (lf 139100906021037) (lf 139100906021037)) (node (lf 1843297) (lf 8117261029244364079126) (lf 1843297) (lf 1843297)) (node (lf 3440987) (lf 999913472794427454) (lf 3440987) (lf 3440987))) (node (node (lf 88255274414891845003001860) (lf 9298185928430976794668) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047094345) (lf 7674539165976971395084) (lf 7047094345) (lf 7047094345)) (node (lf 109412288176133264657432618) (lf 6051252716781923729434) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 119852807454725)))) (node (node (node (node (lf 548883) (lf 94564845453317) (lf 548883) (lf 548883)) (node (lf 92370185240710) (lf 9297996778346138517550) (lf 92370185240710) (lf 92370185240710)) (node (lf 14698504331) (lf 792710504392294412) (lf 14698504331) (lf 14698504331)) (node (lf 15906676941) (lf 7674638252865355120666) (lf 15906676941) (lf 15906676941))) (node (node (lf 13624270987) (lf 981897974504865797) (lf 13624270987) (lf 13624270987)) (node (lf 130304007577741) (lf 113258154016822) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553901350691461164236816) (lf 7674566188674247294990) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3416479) (lf 891800691847708704) (lf 3416479) (lf 3416479))) (node (node (lf 12147957909) (lf 94565516541980) (lf 12147957909) (lf 12147957909)) (node (lf 34638441930775) (lf 9298167931624653324364) (lf 34638441930775) (lf 34638441930775)) (node (lf 68725987057693) (lf 8560009907512451268628) (lf 68725987057693) (lf 68725987057693)) (node (lf 3227961) (lf 936845484885524528) (lf 3227961) (lf 3227961))) (node (node (lf 85837127663780156267462668) (lf 8264925065921484406828) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 103366442483872) (lf 999881587292880918) (lf 103366442483872) (lf 103366442483872)) (node (lf 123710025113761) (lf 8191093041535610290198) (lf 123710025113761) (lf 123710025113761)) (lf 3539303))) (node (node (node (lf 172037) (lf 918833285130780677) (lf 172037) (lf 172037)) (node (lf 12416524455) (lf 95665968250926) (lf 12416524455) (lf 12416524455)) (node (lf 130306960662733) (lf 999876089398935564) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449731119) (lf 882790193923866650) (lf 7449731119) (lf 7449731119))) (node (node (lf 918828891447050372) (lf 138546787303429) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 91277957943850287122169894) (lf 7517028406) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107586627) (lf 8191147080333092323342) (lf 6107586627) (lf 6107586627)) (node (lf 3195157) (lf 8560280130087163756576) (lf 3195157) (lf 3195157))) (node (node (lf 3825410069) (lf 98964502642716) (lf 3825410069) (lf 3825410069)) (node (lf 1531963) (lf 981897976920883278) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 8191201126827155750932) (lf 1826911) (lf 1826911)) (node (lf 3162439) (lf 936849883469054008) (lf 3162439) (lf 3162439))) (node (node (lf 6375563279) (lf 1135001672419295276) (lf 6375563279) (lf 6375563279)) (node (lf 13758931139) (lf 6493920523659648335884) (lf 13758931139) (lf 13758931139)) (node (lf 130307766132901) (lf 8117396137233185439766) (lf 130307766132901) (lf 130307766132901)) (lf 3187075))) (node (node (node (lf 139271) (lf 138546787041285) (lf 139271) (lf 139271)) (node (lf 11745468587) (lf 918833288486420532) (lf 11745468587) (lf 11745468587)) (node (lf 52232238784527) (lf 666610814337318926) (lf 52232238784527) (lf 52232238784527)) (node (lf 13651140117477859147826) (lf 999883785980543002) (lf 13651140117477859147826) (lf 13651140117477859147826))) (node (node (lf 5435957263) (lf 1026943869269082208) (lf 5435957263) (lf 5435957263)) (node (lf 1450033) (lf 102263037804602) (lf 1450033) (lf 1450033)) (node (lf 12617996333166656798742) (lf 936826793724870670) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 3522847) (lf 8191246171619522560036) (lf 3522847) (lf 3522847))) (node (node (lf 6107127827) (lf 112157702848540) (lf 6107127827) (lf 6107127827)) (node (lf 33539064438813) (lf 8456552534) (lf 33539064438813) (lf 33539064438813)) (node (lf 8523604059) (lf 8191345242015231868948) (lf 8523604059) (lf 8523604059)) (node (lf 3293521) (lf 990895278289256508) (lf 3293521) (lf 3293521))) (node (node (lf 15100813465) (lf 1008900880974135340) (lf 15100813465) (lf 15100813465)) (node (lf 927851487757353094) (lf 7231799293808627335180) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15638241449) (lf 8191237156723686408214) (lf 15638241449) (lf 15638241449)) (lf 3178881))) (node (node (node (lf 1253521) (lf 102263642112058) (lf 1253521) (lf 1253521)) (node (lf 90671650296583557193433100) (lf 98963563528244) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 131405532684431) (lf 5903651735997144842254) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980476124) (lf 7674638256163890004000) (lf 16980476124) (lf 16980476124))) (node (node (lf 14027202705) (lf 138546787434501) (lf 14027202705) (lf 14027202705)) (node (lf 33538930286613) (lf 1135009369001164858) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610379350171) (lf 6789095454835348815892) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178801) (lf 999890383050096678) (lf 3178801) (lf 3178801))) (node (node (lf 51129237069845) (lf 1135026961187029020) (lf 51129237069845) (lf 51129237069845)) (node (lf 139100905971885) (lf 1026943867859796064) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332690018337) (lf 6125039690877872898070) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195229) (lf 999920069864292414) (lf 3195229) (lf 3195229))) (node (node (lf 125906229436579) (lf 94566456623148) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638012103) (lf 6125039685380314759180) (lf 15638012103) (lf 15638012103)) (node (lf 1958091) (lf 6936696432321592819738) (lf 1958091) (lf 1958091)) (lf 7516422151)))) (node (node (node (node (lf 1138823) (lf 94566456066053) (lf 1138823) (lf 1138823)) (node (lf 2751782949) (lf 95665028513838) (lf 2751782949) (lf 2751782949)) (node (lf 51132727140365) (lf 8560081960708442816524) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906480301) (lf 6936804518712649908250) (lf 15906480301) (lf 15906480301))) (node (node (lf 1155085) (lf 113257214492677) (lf 1155085) (lf 1155085)) (node (lf 6936768500368374268044) (lf 8456421430) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085573265) (lf 8560009904213916385294) (lf 123709085573265) (lf 123709085573265)) (node (lf 3178761) (lf 999887084515213344) (lf 3178761) (lf 3178761))) (node (node (lf 5838675991) (lf 95661135872028) (lf 5838675991) (lf 5838675991)) (node (lf 11437260579666835947558) (lf 112158642585676) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 12839492374438441746460) (lf 6936768486617095995412) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 3359035) (lf 8191246178216592326704) (lf 3359035) (lf 3359035))) (node (node (lf 4228128795) (lf 7527082324569524437036) (lf 4228128795) (lf 4228128795)) (node (lf 12349472928) (lf 5903597691702104670220) (lf 12349472928) (lf 12349472928)) (node (lf 123709957996704) (lf 7305658333195195957270) (lf 123709957996704) (lf 123709957996704)) (lf 3441003))) (node (node (node (lf 1220741) (lf 1008905281637974068) (lf 1220741) (lf 1220741)) (node (lf 15637749925) (lf 1135006070465806388) (lf 15637749925) (lf 15637749925)) (node (lf 121509793800333) (lf 8191246158425383026700) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856913457) (lf 990876586591371290) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5301985295) (lf 9060728918) (lf 5301985295) (lf 5301985295)) (node (lf 97318524510351) (lf 8265060181606887161914) (lf 97318524510351) (lf 97318524510351)) (node (lf 1802388) (lf 8191183109130111352846) (lf 1802388) (lf 1802388)) (node (lf 3162391) (lf 6936768495413189017636) (lf 3162391) (lf 3162391))) (node (node (lf 5973155865) (lf 7516635164) (lf 5973155865) (lf 5973155865)) (node (lf 94905178115550791936065562) (lf 113258154213454) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6510338139) (lf 990873288056487956) (lf 6510338139) (lf 6510338139)) (node (lf 3391821) (lf 882808885621538876) (lf 3391821) (lf 3391821))) (node (node (lf 6375858199) (lf 8264979109117012951084) (lf 6375858199) (lf 6375858199)) (node (lf 15369576645) (lf 7231790286609372577804) (lf 15369576645) (lf 15369576645)) (node (lf 129757943210148) (lf 7305757412386998288406) (lf 129757943210148) (lf 129757943210148)) (lf 3416479))) (node (node (node (lf 139269) (lf 918836583665713157) (lf 139269) (lf 139269)) (node (lf 12550791339) (lf 981883680853770292) (lf 12550791339) (lf 12550791339)) (node (lf 100949364644899552838074382) (lf 5903633721598635327502) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1908921) (lf 6125057710773940551712) (lf 1908921) (lf 1908921))) (node (node (lf 3288604689) (lf 123154362925152) (lf 3288604689) (lf 3288604689)) (node (lf 11216124826914660876304) (lf 9298140900131284402234) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1549291054346977304) (lf 8560289127390813863950) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 3227941) (lf 6936768496512700645414) (lf 3227941) (lf 3227941))) (node (node (lf 120409073868939) (lf 981897974504865820) (lf 120409073868939) (lf 120409073868939)) (node (lf 68723570810925) (lf 8412724223781565628506) (lf 68723570810925) (lf 68723570810925)) (node (lf 8523604047) (lf 6125012669280108625942) (lf 8523604047) (lf 8523604047)) (node (lf 3178841) (lf 891820483057057854) (lf 3178841) (lf 3178841))) (node (node (lf 2617548835) (lf 8265123224305089069100) (lf 2617548835) (lf 2617548835)) (node (lf 1646665) (lf 8117243009348296425484) (lf 1646665) (lf 1646665)) (node (lf 893003) (lf 936831191771381782) (lf 893003) (lf 893003)) (lf 9060139013))) (node (node (node (lf 1646745) (lf 981896874993221637) (lf 1646745) (lf 1646745)) (node (lf 90673421238057828838834188) (lf 1135006070600597556) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8781587041621250719886) (lf 6936669404126758780942) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523735103) (lf 828750296527601696) (lf 8523735103) (lf 8523735103))) (node (node (lf 1812127763) (lf 138546787516421) (lf 1812127763) (lf 1812127763)) (node (lf 93091568025198314593337364) (lf 8265069198701746569292) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 999920078253801626) (lf 8117261028144852451348) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3309873) (lf 828759092620623920) (lf 3309873) (lf 3309873))) (node (node (lf 18143888187405) (lf 1135030259721961500) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823216705591) (lf 123153758863456) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332555800657) (lf 720658407912374294) (lf 53332555800657) (lf 53332555800657)) (node (lf 3514795) (lf 8191345269503022563398) (lf 3514795) (lf 3514795))) (node (node (lf 8412490009117514285188) (lf 8264952088618760306734) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663051) (lf 720652910354235404) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 8117288053041151606810) (lf 1941613) (lf 1941613)) (lf 8455946247))))) (node (node (node (node (node (lf 548869) (lf 918828887084204037) (lf 548869) (lf 548869)) (node (lf 30239724216359) (lf 927837185984872494) (lf 30239724216359) (lf 30239724216359)) (node (lf 13758980291) (lf 8560009903114404757516) (lf 13758980291) (lf 13758980291)) (node (lf 8389501029) (lf 8117306067439661121562) (lf 8389501029) (lf 8389501029))) (node (node (lf 1812045835) (lf 112157702848519) (lf 1812045835) (lf 1812045835)) (node (lf 95119232770189) (lf 102263037575222) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412365) (lf 8191048001141289992206) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523751521) (lf 7231970441589584003104) (lf 8523751521) (lf 8523751521))) (node (node (lf 1220629) (lf 138547525828732) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 1135019264605601868) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725987057755) (lf 6493974571253223391252) (lf 68725987057755) (lf 68725987057755)) (node (lf 3522869) (lf 7674692308155511570480) (lf 3522869) (lf 3522869))) (node (node (lf 51131384602653) (lf 7517028380) (lf 51131384602653) (lf 51131384602653)) (node (lf 69823216672815) (lf 125352782200932) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510321697) (lf 8191075027137100775446) (lf 6510321697) (lf 6510321697)) (node (lf 3506533) (lf 999920069864292440) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1335435) (lf 95665028186117) (lf 1335435) (lf 1335435)) (node (lf 3825541157) (lf 981880384734838830) (lf 3825541157) (lf 3825541157)) (node (lf 100344827939109294114897932) (lf 7674692288364302270476) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584211023) (lf 7231970438291049119770) (lf 7584211023) (lf 7584211023))) (node (node (lf 81000833945388945089052676) (lf 119852807929861) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709976289488437388) (lf 1026943867054456886) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 941365585509941392) (lf 747675607630135310) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3326217) (lf 936836689329520672) (lf 3326217) (lf 3326217))) (node (node (lf 10134634630) (lf 95665967710236) (lf 10134634630) (lf 10134634630)) (node (lf 11511025036863824265240) (lf 1008919572671807566) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 16980353243) (lf 6936804515414115024916) (lf 16980353243) (lf 16980353243)) (node (lf 3522875) (lf 846777889176649784) (lf 3522875) (lf 3522875))) (node (node (lf 4228128783) (lf 9297969755648862617644) (lf 4228128783) (lf 4228128783)) (node (lf 13624713411) (lf 7674485122781442850828) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 792716001950433302) (lf 1876069) (lf 1876069)) (lf 3482023))) (node (node (node (lf 319495) (lf 98964502642693) (lf 319495) (lf 319495)) (node (lf 3154485291) (lf 8264979113515059462196) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132620) (lf 999876089399148556) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129454063665) (lf 8117459189826991996954) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 927820697673220230) (lf 119855828041818) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 131403384938639) (lf 927843785336537146) (lf 131403384938639) (lf 131403384938639)) (node (lf 48934106587207) (lf 78071231660046) (lf 48934106587207) (lf 48934106587207)) (node (lf 3473693) (lf 846766894060372004) (lf 3473693) (lf 3473693))) (node (node (lf 12416393365) (lf 1026922976333217820) (lf 12416393365) (lf 12416393365)) (node (lf 103366643761306) (lf 119854284357718) (lf 103366643761306) (lf 103366643761306)) (node (lf 6510338127) (lf 8117459186528457113620) (lf 6510338127) (lf 6510338127)) (node (lf 3359055) (lf 999902477678002236) (lf 3359055) (lf 3359055))) (node (node (lf 10551960982613844475918) (lf 837764097147093036) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 56630687883331) (lf 5682272791614206427148) (lf 56630687883331) (lf 56630687883331)) (node (lf 13208364209916567371814) (lf 882787994900611094) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3359103))) (node (node (node (lf 335897) (lf 1008908577555300357) (lf 335897) (lf 335897)) (node (lf 1417261) (lf 981883682330198068) (lf 1417261) (lf 1417261)) (node (lf 131406606508239) (lf 7231799294908138962958) (lf 131406606508239) (lf 131406606508239)) (node (lf 1007675) (lf 6789149504627947126816) (lf 1007675) (lf 1007675))) (node (node (lf 11879456911) (lf 123154363039840) (lf 11879456911) (lf 11879456911)) (node (lf 11879686289) (lf 9298167921729048674362) (lf 11879686289) (lf 11879686289)) (node (lf 52233044189211) (lf 675621312126959636) (lf 52233044189211) (lf 52233044189211)) (node (lf 3440941) (lf 7674674288259443916838) (lf 3440941) (lf 3440941))) (node (node (lf 981886983751221386) (lf 123151745466396) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 16980091067) (lf 1026940570264436826) (lf 16980091067) (lf 16980091067)) (node (lf 123160269373646) (lf 7231817313704694988822) (lf 123160269373646) (lf 123160269373646)) (node (lf 3342681) (lf 999907975236206654) (lf 3342681) (lf 3342681))) (node (node (lf 29140078370853) (lf 9298167914032467279916) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436416069) (lf 6789095450437302304780) (lf 5436416069) (lf 5436416069)) (node (lf 811083) (lf 8191345243114743496726) (lf 811083) (lf 811083)) (lf 112155286536197)))) (node (node (node (node (lf 548871) (lf 1008900883591462956) (lf 548871) (lf 548871)) (node (lf 56628540203047) (lf 1135002771930923054) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698537163) (lf 6936723446222775697420) (lf 14698537163) (lf 14698537163)) (node (lf 8389500973) (lf 8117315074638915878938) (lf 8389500973) (lf 8389500973))) (node (node (lf 13624254603) (lf 112159246762060) (lf 13624254603) (lf 13624254603)) (node (lf 130304007577765) (lf 112158642372662) (lf 130304007577765) (lf 130304007577765)) (node (lf 62127843418129) (lf 6936696425724523053070) (lf 62127843418129) (lf 62127843418129)) (node (lf 211114554949728) (lf 8191201133424225517600) (lf 211114554949728) (lf 211114554949728))) (node (node (lf 10182836931263069331460) (lf 918828887084204060) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 101167217803412) (lf 9298140910026889052236) (lf 101167217803412) (lf 101167217803412)) (node (lf 68725718605853) (lf 720657310145576980) (lf 68725718605853) (lf 68725718605853)) (node (lf 3522871) (lf 8560136023695180660784) (lf 3522871) (lf 3522871))) (node (node (lf 51131384569869) (lf 8456634396) (lf 51131384569869) (lf 51131384569869)) (node (lf 12685090977) (lf 138546921832550) (lf 12685090977) (lf 12685090977)) (node (lf 6510223393) (lf 6936714444521079078934) (lf 6510223393) (lf 6510223393)) (lf 3424615))) (node (node (node (lf 1597603) (lf 95665967710213) (lf 1597603) (lf 1597603)) (node (lf 7046897705) (lf 1026916381008625710) (lf 7046897705) (lf 7046897705)) (node (lf 121510062301381) (lf 936825693676224524) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449927727) (lf 8117414153830718210074) (lf 7449927727) (lf 7449927727))) (node (node (lf 774698310208405636) (lf 6845808645) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941189316623) (lf 125351842578486) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107619411) (lf 7305703364793423233038) (lf 6107619411) (lf 6107619411)) (node (lf 3211535) (lf 990879885126467616) (lf 3211535) (lf 3211535))) (node (node (lf 3825410071) (lf 1008905279020367900) (lf 3825410071) (lf 3825410071)) (node (lf 1515701) (lf 8265123242996786741326) (lf 1515701) (lf 1515701)) (node (lf 139103322218701) (lf 846758097967349780) (lf 139103322218701) (lf 139103322218701)) (node (lf 3195205) (lf 999900278654746680) (lf 3195205) (lf 3195205))) (node (node (lf 4228079639) (lf 1008900880973873196) (lf 4228079639) (lf 4228079639)) (node (lf 11953832472922519257092) (lf 5682263784414951669772) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 107598382910851810972958756) (lf 828744798969462806) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3506547))) (node (node (node (lf 1368199) (lf 8926396470) (lf 1368199) (lf 1368199)) (node (lf 3959808043) (lf 8043699249423435006004) (lf 3959808043) (lf 3959808043)) (node (lf 52232238784583) (lf 5682263785514463297550) (lf 52232238784583) (lf 52232238784583)) (node (lf 958515) (lf 8191291202118238208026) (lf 958515) (lf 958515))) (node (node (lf 1140973581) (lf 119855223881735) (lf 1140973581) (lf 1140973581)) (node (lf 1071953480082866318) (lf 102261427191866) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 48934106488855) (lf 8191237152325639897102) (lf 48934106488855) (lf 48934106488855)) (node (lf 3408159) (lf 990882084149510180) (lf 3408159) (lf 3408159))) (node (node (lf 3959660571) (lf 102263037575196) (lf 3959660571) (lf 3959660571)) (node (lf 33539064504365) (lf 1135030259721961558) (lf 33539064504365) (lf 33539064504365)) (node (lf 6376087639) (lf 8560226080294565445652) (lf 6376087639) (lf 6376087639)) (node (lf 3490127) (lf 8191246184813662093372) (lf 3490127) (lf 3490127))) (node (node (lf 2214830097) (lf 918828890439909420) (lf 2214830097) (lf 2214830097)) (node (lf 98531217821732469624815622) (lf 6789077436038792790028) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273498665) (lf 990874387568115734) (lf 57731273498665) (lf 57731273498665)) (lf 3473791))) (node (node (node (lf 1253511) (lf 1135009369000722437) (lf 1253511) (lf 1253511)) (node (lf 59926672416805) (lf 1008905280094470196) (lf 59926672416805) (lf 59926672416805)) (node (lf 122609439694991) (lf 8117243010447808053262) (lf 122609439694991) (lf 122609439694991)) (node (lf 8389369917) (lf 8560036935707285307424) (lf 8389369917) (lf 8389369917))) (node (node (lf 14026940557) (lf 1135032458745249797) (lf 14026940557) (lf 14026940557)) (node (lf 3959873587) (lf 102262098411578) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825608357357895706) (lf 5903651739295679725588) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3408175) (lf 891803990382592038) (lf 3408175) (lf 3408175))) (node (node (lf 51129505521691) (lf 1008926169741606940) (lf 51129505521691) (lf 51129505521691)) (node (lf 12685058221) (lf 1135026961187209306) (lf 12685058221) (lf 12685058221)) (node (lf 6510338141) (lf 8191048005539336503318) (lf 6510338141) (lf 6510338141)) (node (lf 3473755) (lf 1044949469739221054) (lf 3473755) (lf 3473755))) (node (node (lf 88255274414894044227608580) (lf 1026915281496997932) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7047159881) (lf 8117261023746805940236) (lf 7047159881) (lf 7047159881)) (node (lf 1958125) (lf 6125039693076896153626) (lf 1958125) (lf 1958125)) (lf 125351036682245)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94565516541957) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95668787273862) (lf 837765196658720814) (lf 95668787273862) (lf 95668787273862)) (node (lf 1679437) (lf 7674638245168773726220) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 8117360110635189665818) (lf 15906676909) (lf 15906676909))) (node (node (lf 11476885643) (lf 981897977524863054) (lf 11476885643) (lf 11476885643)) (node (lf 103915460010125) (lf 123151745466422) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085573325) (lf 720654011610693646) (lf 123709085573325) (lf 123709085573325)) (node (lf 3514795) (lf 936836688792502304) (lf 3514795) (lf 3514795))) (node (node (lf 810731505810817156) (lf 1135001672419213340) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339772698647) (lf 1008918475173527628) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725718491165) (lf 738671706910261268) (lf 68725718491165) (lf 68725718491165)) (node (lf 3277113) (lf 990888681219276848) (lf 3277113) (lf 3277113))) (node (node (lf 85837127663781805736230924) (lf 783720900679024684) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12617973936) (lf 846761398985261082) (lf 12617973936) (lf 12617973936)) (node (lf 123709890896033) (lf 6936723451720333836310) (lf 123709890896033) (lf 123709890896033)) (lf 3342697))) (node (node (node (lf 303109) (lf 98961818288133) (lf 303109) (lf 303109)) (node (lf 15637749927) (lf 1135002772065714222) (lf 15637749927) (lf 15637749927)) (node (lf 121510062301325) (lf 1044912086343729164) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040714415) (lf 891797393312825370) (lf 16040714415) (lf 16040714415))) (node (node (lf 918828891648401540) (lf 138547525812310) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 91277957943850287122169870) (lf 138546787516470) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6107586579) (lf 6936804512115580141582) (lf 6107586579) (lf 6107586579)) (node (lf 3277077) (lf 6789149506826970382372) (lf 3277077) (lf 3277077))) (node (node (lf 5972893717) (lf 102258474139676) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124558541550665770) (lf 9298167932724164952142) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332690034775) (lf 8560136008302017871892) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260743) (lf 8191291218610912624696) (lf 3260743) (lf 3260743))) (node (node (lf 6375858203) (lf 94566456148012) (lf 6375858203) (lf 6375858203)) (node (lf 15369543875) (lf 6789068428839538032652) (lf 15369543875) (lf 15369543875)) (node (lf 128108474179749) (lf 8191183113528157863958) (lf 128108474179749) (lf 128108474179749)) (lf 3219847))) (node (node (node (lf 204807) (lf 138547525812278) (lf 204807) (lf 204807)) (node (lf 11611234467) (lf 927840486801653812) (lf 11611234467) (lf 11611234467)) (node (lf 100949364644900102929465414) (lf 8117234003248553295886) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389566565) (lf 8191345245313766752282) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214731789) (lf 1026943869403299936) (lf 2214731789) (lf 2214731789)) (node (lf 62125695688749) (lf 8265123232001670463546) (lf 62125695688749) (lf 62125695688749)) (node (lf 12617996332616565440534) (lf 8191291195521168441358) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3211553) (lf 8191291207615796346916) (lf 3211553) (lf 3211553))) (node (node (lf 6107127819) (lf 1135019264605519900) (lf 6107127819) (lf 6107127819)) (node (lf 68723570860077) (lf 138546787516502) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364418639) (lf 8560280123490093989908) (lf 69825364418639) (lf 69825364418639)) (node (lf 3342673) (lf 999902477678215228) (lf 3342673) (lf 3342673))) (node (node (lf 15100813457) (lf 1026915279752052780) (lf 15100813457) (lf 15100813457)) (node (lf 109964519030918) (lf 7305586270103599759372) (lf 109964519030918) (lf 109964519030918)) (node (lf 128108407095464) (lf 7674737329858134196246) (lf 128108407095464) (lf 128108407095464)) (lf 3211649))) (node (node (node (lf 1384593) (lf 927853682484691020) (lf 1384593) (lf 1384593)) (node (lf 90673421238059478307651620) (lf 98964503052340) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 131406606491791) (lf 6125012664882062114830) (lf 131406606491791) (lf 131406606491791)) (node (lf 16980476092) (lf 8117360113933724549152) (lf 16980476092) (lf 16980476092))) (node (node (lf 1204243) (lf 138547525812326) (lf 1204243) (lf 1204243)) (node (lf 31339638464533) (lf 102263038017594) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610245001371) (lf 6936669407425293664276) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211569) (lf 8191291208715307974694) (lf 3211569) (lf 3211569))) (node (node (lf 33537051025421) (lf 119855223881756) (lf 33537051025421) (lf 33537051025421)) (node (lf 1135011022429913260) (lf 1026943868799320160) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6510338129) (lf 6493974572352735019030) (lf 6510338129) (lf 6510338129)) (node (lf 3244381) (lf 1044956066809086014) (lf 3244381) (lf 3244381))) (node (node (lf 125905692598437) (lf 1135001672554086444) (lf 125905692598437) (lf 125905692598437)) (node (lf 14027399365) (lf 6493974566855176880140) (lf 14027399365) (lf 14027399365)) (node (lf 1958059) (lf 720660606935629850) (lf 1958059) (lf 1958059)) (lf 9060614172)))) (node (node (node (node (lf 1204359) (lf 94566456066055) (lf 1204359) (lf 1204359)) (node (lf 3288670247) (lf 1135002771931185198) (lf 3288670247) (lf 3288670247)) (node (lf 100344827939109294114947140) (lf 828739301411323916) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135037413527748780) (lf 828746997992718362) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 24740957921293) (lf 1135020364117164037) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709976289488486564) (lf 1008926169741606966) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123709085556937) (lf 6789140487533087719438) (lf 123709085556937) (lf 123709085556937)) (node (lf 3211529) (lf 1044923081460006944) (lf 3211529) (lf 3211529))) (node (node (lf 5838921751) (lf 1008901980485435420) (lf 5838921751) (lf 5838921751)) (node (lf 11437260579666835947542) (lf 1135019264605814860) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 15101305051) (lf 792714902438805524) (lf 15101305051) (lf 15101305051)) (node (lf 3391803) (lf 8117504237917893689392) (lf 3391803) (lf 3391803))) (node (node (lf 6375612443) (lf 8043591158634331406380) (lf 6375612443) (lf 6375612443)) (node (lf 103366442483872) (lf 6124958620587021942796) (lf 103366442483872) (lf 103366442483872)) (node (lf 123709823778976) (lf 7674593214670058078230) (lf 123709823778976) (lf 123709823778976)) (lf 3457387))) (node (node (node (lf 1351813) (lf 1026919677798285317) (lf 1351813) (lf 1351813)) (node (lf 12416589993) (lf 98964502659124) (lf 12416589993) (lf 12416589993)) (node (lf 130306960629901) (lf 8117504218126684389388) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584211025) (lf 999883785980330010) (lf 7584211025) (lf 7584211025))) (node (node (lf 81605370723237347941498886) (lf 1008926169741606917) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 97318524477583) (lf 918836585410691130) (lf 97318524477583) (lf 97318524477583)) (node (lf 1605780) (lf 846754799432466446) (lf 1605780) (lf 1605780)) (node (lf 3277079) (lf 792723698531827748) (lf 3277079) (lf 3277079))) (node (node (lf 10268893333) (lf 138546787041308) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124557991190806554) (lf 1135020364117442638) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332690001999) (lf 999880487445446676) (lf 53332690001999) (lf 53332690001999)) (node (lf 3440973) (lf 891816085010497596) (lf 3440973) (lf 3440973))) (node (node (lf 6375858191) (lf 8412553061706957799468) (lf 6375858191) (lf 6375858191)) (node (lf 15369609413) (lf 7674512144379207122956) (lf 15369609413) (lf 15369609413)) (node (lf 127558718357668) (lf 7674692293861860409366) (lf 127558718357668) (lf 127558718357668)) (lf 3441021))) (node (node (node (lf 335877) (lf 927843783054671877) (lf 335877) (lf 335877)) (node (lf 11745452171) (lf 1008905279020646452) (lf 11745452171) (lf 11745452171)) (node (lf 122609573945547) (lf 6493929531958414721038) (lf 122609573945547) (lf 122609573945547)) (node (lf 1900728) (lf 738678303980027936) (lf 1900728) (lf 1900728))) (node (node (lf 5436088337) (lf 1135030259721961477) (lf 5436088337) (lf 5436088337)) (node (lf 11879702701) (lf 981886981804605498) (lf 11879702701) (lf 11879702701)) (node (lf 1549287205854838808) (lf 5903633724897170210836) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3260709) (lf 8117360117232259432486) (lf 3260709) (lf 3260709))) (node (node (lf 102264984453258) (lf 113257214492700) (lf 102264984453258) (lf 102264984453258)) (node (lf 68723570810909) (lf 1008926170815397978) (lf 68723570810909) (lf 68723570810909)) (node (lf 123710025195727) (lf 6493947550754970746902) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211609) (lf 107758045659198) (lf 3211609) (lf 3211609))) (node (node (lf 11208532131) (lf 981879284283686956) (lf 11208532131) (lf 11208532131)) (node (lf 4899528773) (lf 8191029985643268849676) (lf 4899528773) (lf 4899528773)) (node (lf 892971) (lf 8117504223624242528278) (lf 892971) (lf 892971)) (lf 138547525812229))) (node (node (node (lf 1646761) (lf 1008918475777507404) (lf 1646761) (lf 1646761)) (node (lf 90673421238059478307602444) (lf 981886979388424246) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8781650092566125297806) (lf 693632412101591054) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523604031) (lf 7674674284960909033504) (lf 8523604031) (lf 8523604031))) (node (node (lf 10134659219) (lf 138547525812336) (lf 10134659219) (lf 10134659219)) (node (lf 93091568007182266614972436) (lf 927853680941187148) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 120960977551514) (lf 8191048004439824875540) (lf 120960977551514) (lf 120960977551514)) (node (lf 3326257) (lf 8191183127821809025072) (lf 3326257) (lf 3326257))) (node (node (lf 33537319477269) (lf 123153758814236) (lf 33537319477269) (lf 33537319477269)) (node (lf 4228341807) (lf 1135030259722092640) (lf 4228341807) (lf 4228341807)) (node (lf 6510321753) (lf 7231844335302459260950) (lf 6510321753) (lf 6510321753)) (node (lf 3375461) (lf 990906273405534288) (lf 3375461) (lf 3375461))) (node (node (lf 8412526037914533249156) (lf 810743597954924590) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5302231115) (lf 7674566187574735667212) (lf 5302231115) (lf 5302231115)) (node (lf 7584194661) (lf 8191075029336124031002) (lf 7584194661) (lf 7584194661)) (lf 9060728860))))) (node (node (node (node (node (lf 90119) (lf 918828887084204039) (lf 90119) (lf 90119)) (node (lf 56628003282983) (lf 95663283421230) (lf 56628003282983) (lf 56628003282983)) (node (lf 14698520779) (lf 6936714439023520940044) (lf 14698520779) (lf 14698520779)) (node (lf 7315693645) (lf 8191093043734633545754) (lf 7315693645) (lf 7315693645))) (node (node (lf 9597722763) (lf 112159246647372) (lf 9597722763) (lf 9597722763)) (node (lf 103915460059277) (lf 1008918473160097846) (lf 103915460059277) (lf 103915460059277)) (node (lf 62127843434573) (lf 6051252710184853962766) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389533793) (lf 7674692299359418548256) (lf 8389533793) (lf 8389533793))) (node (node (lf 83417800140907063963435012) (lf 783720896249823260) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103915996881045) (lf 112158642454604) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332555816989) (lf 6936696429023057936404) (lf 53332555816989) (lf 53332555816989)) (node (lf 3408183) (lf 846773492874969136) (lf 3408183) (lf 3408183))) (node (node (lf 33537050976269) (lf 138546787434524) (lf 33537050976269) (lf 33537050976269)) (node (lf 8523341879) (lf 1135032458879664228) (lf 8523341879) (lf 8523341879)) (node (lf 6510288977) (lf 8560009908611962896406) (lf 6510288977) (lf 6510288977)) (lf 3539301))) (node (node (node (lf 1597579) (lf 95666572230702) (lf 1597579) (lf 1597579)) (node (lf 7046766629) (lf 1008901981559586862) (lf 7046766629) (lf 7046766629)) (node (lf 121510062301387) (lf 8117414146134136815628) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584210991) (lf 7305757414586021543962) (lf 7584210991) (lf 7584210991))) (node (node (lf 81000834017446539126980612) (lf 119855827861590) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 123152819290166) (lf 1433647) (lf 1433647)) (node (lf 1008921229322190992) (lf 8117315068041846112270) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3195149) (lf 8117504229121800667168) (lf 3195149) (lf 3195149))) (node (node (lf 1253401) (lf 98959670804508) (lf 1253401) (lf 1253401)) (node (lf 11511025036863824265240) (lf 113257214558286) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 139103053766861) (lf 828743699457835028) (lf 139103053766861) (lf 139103053766861)) (node (lf 3350935) (lf 8117414170323392626744) (lf 3350935) (lf 3350935))) (node (node (lf 6375612431) (lf 810742499382820908) (lf 6375612431) (lf 6375612431)) (node (lf 13624729795) (lf 8117206980551277395980) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 8117360108436166410262) (lf 57731139018789) (lf 57731139018789)) (lf 3359091))) (node (node (node (lf 581639) (lf 113254932594693) (lf 581639) (lf 581639)) (node (lf 3020251171) (lf 837768494254080052) (lf 3020251171) (lf 3020251171)) (node (lf 8707854107422429315212) (lf 8191345237617185357836) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7583965233) (lf 8191246166121964421146) (lf 7583965233) (lf 7583965233))) (node (node (lf 7600842263877932630150) (lf 1135026961187028997) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 792729753094504590) (lf 9298086856935755857978) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 48934106587159) (lf 990869989521604622) (lf 48934106587159) (lf 48934106587159)) (node (lf 3490077) (lf 8191201135623248773156) (lf 3490077) (lf 3490077))) (node (node (lf 12416458905) (lf 102261426962460) (lf 12416458905) (lf 12416458905)) (node (lf 103366643761306) (lf 1135026961187029078) (lf 103366643761306) (lf 103366643761306)) (node (lf 8523620447) (lf 8191246162823429537812) (lf 8523620447) (lf 8523620447)) (node (lf 3408207) (lf 1044938474622795836) (lf 3408207) (lf 3408207))) (node (node (lf 10551960982613441822734) (lf 8265060173910305767468) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 56630687948871) (lf 5903633720499123699724) (lf 56630687948871) (lf 56630687948871)) (node (lf 13208364209366475784230) (lf 891795194289569814) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 3383707))) (node (node (node (lf 598041) (lf 1026922976333217797) (lf 598041) (lf 598041)) (node (lf 24741897609229) (lf 9298140896832749518900) (lf 24741897609229) (lf 24741897609229)) (node (lf 122609573945487) (lf 7305586271203111387150) (lf 122609573945487) (lf 122609573945487)) (node (lf 2072701) (lf 6936723457217891975200) (lf 2072701) (lf 2072701))) (node (node (lf 14026940559) (lf 125351171489797) (lf 14026940559) (lf 14026940559)) (node (lf 797232803100295312) (lf 1008908579568877626) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 51133398212635) (lf 675621313871790100) (lf 51133398212635) (lf 51133398212635)) (node (lf 3457325) (lf 8117396146029278461990) (lf 3457325) (lf 3457325))) (node (node (lf 18143888236565) (lf 7516897308) (lf 18143888236565) (lf 18143888236565)) (node (lf 103916399665325) (lf 119854284456026) (lf 103916399665325) (lf 103916399665325)) (node (lf 15034212558) (lf 7674539171474529533974) (lf 15034212558) (lf 15034212558)) (node (lf 3359067) (lf 114355115524158) (lf 3359067) (lf 3359067))) (node (node (lf 55528894341157) (lf 1008900882987483180) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286981) (lf 6936669403027247153164) (lf 5973286981) (lf 5973286981)) (node (lf 811051) (lf 8560280124589605617686) (lf 811051) (lf 811051)) (lf 113254932381701)))) (node (node (node (node (lf 155659) (lf 1026915279751708677) (lf 155659) (lf 155659)) (node (lf 88858040197222780681601030) (lf 95665967775790) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893197963) (lf 747674508118507532) (lf 13893197963) (lf 13893197963)) (node (lf 7315497005) (lf 6936768489915630878746) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403045515) (lf 113255469662213) (lf 10403045515) (lf 10403045515)) (node (lf 103915728511117) (lf 113257214492726) (lf 103915728511117) (lf 103915728511117)) (node (lf 101553310987325458780586000) (lf 720654009865863182) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3162371) (lf 8560136014899087638560) (lf 3162371) (lf 3162371))) (node (node (lf 10268876947) (lf 1008900880973791260) (lf 10268876947) (lf 10268876947)) (node (lf 31339772796967) (lf 981896877409255500) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057741) (lf 8117288049742616723476) (lf 68725987057741) (lf 68725987057741)) (node (lf 3178809) (lf 882802288551772208) (lf 3178809) (lf 3178809))) (node (node (lf 85837127537679366701088780) (lf 138546921832476) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12685025441) (lf 138546921832560) (lf 12685025441) (lf 12685025441)) (node (lf 123710025212113) (lf 738672806421889046) (lf 123710025212113) (lf 123710025212113)) (lf 3457383))) (node (node (node (lf 7158066364012550996100) (lf 95666572345390) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 95665968169006) (lf 11342766245) (lf 11342766245)) (node (lf 130306155323589) (lf 76971720032268) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735119) (lf 8191201130125690634266) (lf 8523735119) (lf 8523735119))) (node (node (lf 918813498284261508) (lf 7516897285) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 34637904994319) (lf 1135032458745249846) (lf 34637904994319) (lf 34637904994319)) (node (lf 5839151171) (lf 7674638246268285353998) (lf 5839151171) (lf 5839151171)) (node (lf 3244303) (lf 999887084515426336) (lf 3244303) (lf 3244303))) (node (node (lf 5972893719) (lf 98963563118620) (lf 5972893719) (lf 5972893719)) (node (lf 1515689) (lf 981897975981359182) (lf 1515689) (lf 1515689)) (node (lf 16980353229) (lf 7674692292762348781588) (lf 16980353229) (lf 16980353229)) (node (lf 3260741) (lf 7674737348549831868472) (lf 3260741) (lf 3260741))) (node (node (lf 6375563287) (lf 1026915279751790636) (lf 6375563287) (lf 6375563287)) (node (lf 11953940559313576148996) (lf 5903624713299868942348) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 107598678076771388835266596) (lf 7674674279463350894614) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3252619))) (node (node (node (lf 1630343) (lf 7516635143) (lf 1630343) (lf 1630343)) (node (lf 3959775267) (lf 8265060178308352278580) (lf 3959775267) (lf 3959775267)) (node (lf 44535523106831) (lf 5903624714399380570126) (lf 44535523106831) (lf 44535523106831)) (node (lf 811059) (lf 8560226083593100328986) (lf 811059) (lf 811059))) (node (node (lf 2214731791) (lf 119855828156506) (lf 2214731791) (lf 2214731791)) (node (lf 1071953480082833550) (lf 102262098280506) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 52232641372183) (lf 7674737325460087685134) (lf 52232641372183) (lf 52232641372183)) (node (lf 3440927) (lf 999889283538468900) (lf 3440927) (lf 3440927))) (node (node (lf 6107144219) (lf 981896874993221660) (lf 6107144219) (lf 6107144219)) (node (lf 33539064504349) (lf 123153758814294) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825364451407) (lf 990873288056700948) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211601) (lf 8191291220809935880252) (lf 3211601) (lf 3211601))) (node (node (lf 6509830173) (lf 927836089694666796) (lf 6509830173) (lf 6509830173)) (node (lf 98531217821735768226848774) (lf 6936651388628737638412) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13282160193960214593576) (lf 999881586957074454) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3506559))) (node (node (node (lf 1384583) (lf 102263037575173) (lf 1384583) (lf 1384583)) (node (lf 33538393350157) (lf 9298167918430513791028) (lf 33538393350157) (lf 33538393350157)) (node (lf 131406606491847) (lf 8191029986742780477454) (lf 131406606491847) (lf 131406606491847)) (node (lf 114852565098911132447113276) (lf 6936768493214165762080) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 11879587985) (lf 125352782102533) (lf 11879587985) (lf 11879587985)) (node (lf 1482805) (lf 1135009369001082938) (lf 1482805) (lf 1482805)) (node (lf 104576584816600607743361050) (lf 6125012668180596998164) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3457327) (lf 936839987327385638) (lf 3457327) (lf 3457327))) (node (node (lf 15944730714125) (lf 119853613269020) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980091061) (lf 119855224062042) (lf 16980091061) (lf 16980091061)) (node (lf 53332690018385) (lf 8559982887014198624278) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490139) (lf 120952453791806) (lf 3490139) (lf 3490139))) (node (node (lf 99517413499043) (lf 94565517017132) (lf 99517413499043) (lf 99517413499043)) (node (lf 13490512069) (lf 8191048000041778364428) (lf 13490512069) (lf 13490512069)) (node (lf 1941707) (lf 6493974574551758274586) (lf 1941707) (lf 1941707)) (lf 6845333509)))) (node (node (node (node (lf 1138821) (lf 94565516541959) (lf 1138821) (lf 1138821)) (node (lf 95668720124038) (lf 918829989951537198) (lf 95668720124038) (lf 95668720124038)) (node (lf 51132727140421) (lf 8117360102938608271372) (lf 51132727140421) (lf 51132727140421)) (node (lf 16980484301) (lf 8191147086930162090010) (lf 16980484301) (lf 16980484301))) (node (node (lf 13624369291) (lf 1008919575289135182) (lf 13624369291) (lf 13624369291)) (node (lf 130303739076749) (lf 7516897334) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858316945) (lf 8117288046444081840142) (lf 114912858316945) (lf 114912858316945)) (node (lf 3547567) (lf 87966836310048) (lf 3547567) (lf 3547567))) (node (node (lf 1237015) (lf 94566456066076) (lf 1237015) (lf 1237015)) (node (lf 34638307680295) (lf 1026932873683042380) (lf 34638307680295) (lf 34638307680295)) (node (lf 12839492374438441861196) (lf 6789149498030877360148) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 3309881) (lf 999895880608235568) (lf 3309881) (lf 3309881))) (node (node (lf 2214813719) (lf 783720901618548780) (lf 2214813719) (lf 2214813719)) (node (lf 12617973920) (lf 5460875833932270125068) (lf 12617973920) (lf 12617973920)) (node (lf 123709958095056) (lf 747680005676646422) (lf 123709958095056) (lf 123709958095056)) (lf 3359083))) (node (node (node (lf 565253) (lf 981883680853491717) (lf 565253) (lf 565253)) (node (lf 11879653541) (lf 1008905279020384308) (lf 11879653541) (lf 11879653541)) (node (lf 130306155323533) (lf 8117450174931155845132) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040706222) (lf 936833390257618970) (lf 16040706222) (lf 16040706222))) (node (node (lf 1171471) (lf 8456421381) (lf 1171471) (lf 1171471)) (node (lf 91277957943849737030778894) (lf 8456634422) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14832672917) (lf 828740400922951694) (lf 14832672917) (lf 14832672917)) (node (lf 3293461) (lf 6936723459416915230756) (lf 3293461) (lf 3293461))) (node (node (lf 3825475609) (lf 119852807667740) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124558541550665754) (lf 1008919574685155406) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690034767) (lf 936830091722735636) (lf 53332690034767) (lf 53332690034767)) (node (lf 3342663) (lf 999900278654959672) (lf 3342663) (lf 3342663))) (node (node (lf 4228046863) (lf 7527109346167288709164) (lf 4228046863) (lf 4228046863)) (node (lf 13758963909) (lf 6936642381429482881036) (lf 13758963909) (lf 13758963909)) (node (lf 130307497435301) (lf 846759197478977558) (lf 130307497435301) (lf 130307497435301)) (lf 3375485))) (node (node (node (lf 335879) (lf 8456159237) (lf 335879) (lf 335879)) (node (lf 12550774955) (lf 9298086853637220974644) (lf 12550774955) (lf 12550774955)) (node (lf 100949364644900102929465358) (lf 8191020979543525720078) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389566517) (lf 8560280126788628873242) (lf 8389566517) (lf 8389566517))) (node (node (lf 3288473613) (lf 123152148201477) (lf 3288473613) (lf 3288473613)) (node (lf 11215841098488869093392) (lf 981886980193992762) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1549291054346977352) (lf 999877188910776334) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3244321) (lf 999889283538681892) (lf 3244321) (lf 3244321))) (node (node (lf 6107389979) (lf 112158642372636) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860061) (lf 8456634454) (lf 68723570860061) (lf 68723570860061)) (node (lf 6376054863) (lf 5903651740395191353366) (lf 6376054863) (lf 6376054863)) (node (lf 3424599) (lf 8191345264005464424508) (lf 3424599) (lf 3424599))) (node (node (lf 123156108083344) (lf 94565516886060) (lf 123156108083344) (lf 123156108083344)) (node (lf 113263121064070) (lf 7674521151578461880332) (lf 113263121064070) (lf 113263121064070)) (node (lf 909421) (lf 8117459187627968741398) (lf 909421) (lf 909421)) (lf 3244417))) (node (node (node (lf 1646737) (lf 112155958018053) (lf 1646737) (lf 1646737)) (node (lf 90673421184014633310388236) (lf 1135006070466281524) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8781650092566125297862) (lf 6493947546356924235790) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980345020) (lf 8191147090228696973344) (lf 16980345020) (lf 16980345020))) (node (node (lf 1543675923) (lf 8456552453) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864357) (lf 1135009369135480890) (lf 64325255864357) (lf 64325255864357)) (node (lf 122060556427466) (lf 693635710636474388) (lf 122060556427466) (lf 122060556427466)) (node (lf 3244337) (lf 999890383050309670) (lf 3244337) (lf 3244337))) (node (node (lf 51129237069837) (lf 1026943867054456860) (lf 51129237069837) (lf 51129237069837)) (node (lf 34638576148527) (lf 123152819339360) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332689952801) (lf 6789122477532624715798) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277149) (lf 7674737355146901635140) (lf 3277149) (lf 3277149))) (node (node (lf 125906229502117) (lf 810743594062610478) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638012101) (lf 6789122472035066576908) (lf 15638012101) (lf 15638012101)) (node (lf 1663147) (lf 7674566195271317061658) (lf 1663147) (lf 1663147)) (lf 138547525812252)))) (node (node (node (node (lf 1335431) (lf 94567060717612) (lf 1335431) (lf 1335431)) (node (lf 3825541159) (lf 95665968037934) (lf 3825541159) (lf 3825541159)) (node (lf 100344237589254090412032012) (lf 8117396131735627300876) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1957999) (lf 8117396139432208695322) (lf 1957999) (lf 1957999))) (node (node (lf 42333143965709) (lf 1135020364855738446) (lf 42333143965709) (lf 42333143965709)) (node (lf 8707655931444491223180) (lf 119854284357686) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085556881) (lf 738668408375377934) (lf 123709085556881) (lf 123709085556881)) (node (lf 3227913) (lf 8191237162221244547104) (lf 3227913) (lf 3227913))) (node (node (lf 84023517546404981246148614) (lf 1026916379263352860) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11437260579666835849238) (lf 112158642667596) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 123709890977997) (lf 7674638249566820237332) (lf 123709890977997) (lf 123709890977997)) (node (lf 3440955) (lf 8191291214212866113584) (lf 3440955) (lf 3440955))) (node (node (lf 2214780943) (lf 8264952087519248678956) (lf 2214780943) (lf 2214780943)) (node (lf 1597507) (lf 6493893502061884063756) (lf 1597507) (lf 1597507)) (node (lf 827491) (lf 8117315072439892623382) (lf 827491) (lf 827491)) (lf 3539307))) (node (node (node (lf 1613957) (lf 98962892029957) (lf 1613957) (lf 1613957)) (node (lf 15637815465) (lf 7527109350565335220276) (lf 15637815465) (lf 15637815465)) (node (lf 8707854109071898132676) (lf 8191291194421656813580) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856716849) (lf 1044919782925123610) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 113811198713999) (lf 1026940568519524357) (lf 113811198713999) (lf 113811198713999)) (node (lf 131403519221927) (lf 918836586081779770) (lf 131403519221927) (lf 131403519221927)) (node (lf 14765555860) (lf 8117414147233648443406) (lf 14765555860) (lf 14765555860)) (node (lf 3375389) (lf 7305703376888051138596) (lf 3375389) (lf 3375389))) (node (node (lf 10805780631) (lf 8456159260) (lf 10805780631) (lf 10805780631)) (node (lf 103916399583387) (lf 113258154295374) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825498701911) (lf 1044916484390240276) (lf 69825498701911) (lf 69825498701911)) (node (lf 3457357) (lf 936852081955291196) (lf 3457357) (lf 3457357))) (node (node (lf 10551960966120767406094) (lf 837764095536480300) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 8412634141899923931268) (lf 8117234002149041668108) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 129757741613220) (lf 846759199223808022) (lf 129757741613220) (lf 129757741613220)) (lf 3473789))) (node (node (node (lf 598021) (lf 102260353220613) (lf 598021) (lf 598021)) (node (lf 12550758563) (lf 98963563397172) (lf 12550758563) (lf 12550758563)) (node (lf 114912858300559) (lf 6789077437138304417806) (lf 114912858300559) (lf 114912858300559)) (node (lf 1024123) (lf 8117306070738196004896) (lf 1024123) (lf 1024123))) (node (node (lf 5436219409) (lf 1135030259721961479) (lf 5436219409) (lf 5436219409)) (node (lf 11879702697) (lf 8412724206189379584058) (lf 11879702697) (lf 11879702697)) (node (lf 12691792317210438467608) (lf 6124994653782087483412) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3162407) (lf 8191147093527231856678) (lf 3162407) (lf 3162407))) (node (node (lf 119857170497674) (lf 1135020364117164060) (lf 119857170497674) (lf 119857170497674)) (node (lf 68723570745373) (lf 9298167939321234718810) (lf 68723570745373) (lf 68723570745373)) (node (lf 123160269373646) (lf 6789095455934860443670) (lf 123160269373646) (lf 123160269373646)) (node (lf 3227993) (lf 990899676335603774) (lf 3227993) (lf 3227993))) (node (node (lf 11476967587) (lf 981879285223211052) (lf 11476967587) (lf 11476967587)) (node (lf 5436416071) (lf 5903651734897633214476) (lf 5436416071) (lf 5436416071)) (node (lf 909411) (lf 8191291199919214952470) (lf 909411) (lf 909411)) (lf 94560953008133))) (node (node (node (lf 7379454317793767374980) (lf 1026932871938015237) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318390292645) (lf 1008908577555300406) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781650092566125265038) (lf 7674539167076483022862) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 14093884496544365527102) (lf 828750298272432160) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10403094675) (lf 8456634373) (lf 10403094675) (lf 10403094675)) (node (lf 93091568025196665124454420) (lf 927853681880711244) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122060489179290) (lf 8559982885914686996500) (lf 122060489179290) (lf 122060489179290)) (node (lf 3375413) (lf 846773491130138672) (lf 3375413) (lf 3375413))) (node (node (lf 51129505521685) (lf 125351842578460) (lf 51129505521685) (lf 51129505521685)) (node (lf 69823216705583) (lf 123153758945376) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332555800609) (lf 7674566193072293806102) (lf 53332555800609) (lf 53332555800609)) (node (lf 3391845) (lf 999913472794493008) (lf 3391845) (lf 3391845))) (node (node (lf 8412526040113556504708) (lf 9297969756748374245422) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6107537483) (lf 720652912099065868) (lf 6107537483) (lf 6107537483)) (node (lf 8389533805) (lf 8560009910810986151962) (lf 8389533805) (lf 8389533805)) (lf 810742494416699397))))) (node (node (node (node (node (lf 155655) (lf 927836090298646572) (lf 155655) (lf 155655)) (node (lf 56628540153895) (lf 1008901980485500974) (lf 56628540153895) (lf 56628540153895)) (node (lf 13758980235) (lf 738667308863750156) (lf 13758980235) (lf 13758980235)) (node (lf 7315693613) (lf 6789149501329412243482) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403029131) (lf 1135019264605519877) (lf 10403029131) (lf 10403029131)) (node (lf 103915728511141) (lf 112157702848566) (lf 103915728511141) (lf 103915728511141)) (node (lf 62128917192783) (lf 6493974567954688507918) (lf 62128917192783) (lf 62128917192783)) (node (lf 211114689265760) (lf 846764696781946912) (lf 211114689265760) (lf 211114689265760))) (node (node (lf 10182728842672787832836) (lf 810742494416699420) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 103366442524836) (lf 8265123241897275113548) (lf 103366442524836) (lf 103366442524836)) (node (lf 68725718605901) (lf 720657308400746516) (lf 68725718605901) (lf 68725718605901)) (node (lf 3424567) (lf 8117414165925346115632) (lf 3424567) (lf 3424567))) (node (node (lf 51129237020685) (lf 8456552476) (lf 51129237020685) (lf 51129237020685)) (node (lf 8523341871) (lf 138546787516518) (lf 8523341871) (lf 8523341871)) (node (lf 53332287299617) (lf 6493992586751244533782) (lf 53332287299617) (lf 53332287299617)) (lf 3359079))) (node (node (node (lf 1335443) (lf 1135002771930857477) (lf 1335443) (lf 1335443)) (node (lf 3825606697) (lf 9298167915131978907694) (lf 3825606697) (lf 3825606697)) (node (lf 114912724082829) (lf 8191201122429109239820) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735143) (lf 7674692296060883664922) (lf 8523735143) (lf 8523735143))) (node (node (lf 112711552835723) (lf 123154362794070) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941189349415) (lf 1135030259721961526) (lf 26941189349415) (lf 26941189349415)) (node (lf 1008921229322158224) (lf 6936768483318561112078) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3260685) (lf 8191291205416773091360) (lf 3260685) (lf 3260685))) (node (node (lf 1677910037) (lf 837768490630152220) (lf 1677910037) (lf 1677910037)) (node (lf 1405154423445192728) (lf 1135020364117229646) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 15101305037) (lf 8117396136133673811988) (lf 15101305037) (lf 15101305037)) (node (lf 3547567) (lf 936849882932035640) (lf 3547567) (lf 3547567))) (node (node (lf 6375858209) (lf 837764092583657516) (lf 6375858209) (lf 6375858209)) (node (lf 111063963566275) (lf 8190993956846249820172) (lf 111063963566275) (lf 111063963566275)) (node (lf 107598678076773038304280644) (lf 8191147084731138834454) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3391859))) (node (node (node (lf 1171591) (lf 119852807667717) (lf 1171591) (lf 1171591)) (node (lf 3959791659) (lf 9297996781644673400884) (lf 3959791659) (lf 3959791659)) (node (lf 8707854109071898083468) (lf 8560280119092047478796) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 111225344864161882050265136) (lf 936833390794637338) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 927837190414786694) (lf 1135026961925505114) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1071953480082866342) (lf 927843786276061242) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 52232775721031) (lf 999877188910563342) (lf 52232775721031) (lf 52232775721031)) (node (lf 3522845) (lf 936838887815757860) (lf 3522845) (lf 3522845))) (node (node (lf 828750302635278484) (lf 102262098051100) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12550750362) (lf 119855223881814) (lf 12550750362) (lf 12550750362)) (node (lf 52232909938767) (lf 8117504222524730900500) (lf 52232909938767) (lf 52232909938767)) (node (lf 3440975) (lf 891816086218522684) (lf 3440975) (lf 3440975))) (node (node (lf 1318945) (lf 918828889500385324) (lf 1318945) (lf 1318945)) (node (lf 98530627489893313900199942) (lf 6124994649384040972300) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 936831191234363414) (lf 1908841) (lf 1908841)) (lf 3408255))) (node (node (node (lf 79791760605869320014184452) (lf 102262098051077) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 33538393350181) (lf 981883683269722164) (lf 33538393350181) (lf 33538393350181)) (node (lf 131405666967695) (lf 7674521152677973508110) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389566557) (lf 747685503234785312) (lf 8389566557) (lf 8389566557))) (node (node (lf 10805715085) (lf 125351842578437) (lf 10805715085) (lf 10805715085)) (node (lf 3691421747) (lf 1026922977138868282) (lf 3691421747) (lf 3691421747)) (node (lf 104576584825608357357961290) (lf 8117243013746342936596) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3506477) (lf 846767993571999782) (lf 3506477) (lf 3506477))) (node (node (lf 18143888236557) (lf 138546787303452) (lf 18143888236557) (lf 18143888236557)) (node (lf 139100906021045) (lf 1135026961187127386) (lf 139100906021045) (lf 139100906021045)) (node (lf 14967062734) (lf 693636811892932630) (lf 14967062734) (lf 14967062734)) (node (lf 3391835) (lf 990906273405468734) (lf 3391835) (lf 3391835))) (node (node (lf 88253503491431971867082756) (lf 1026915280557473836) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973352521) (lf 693631312589963276) (lf 5973352521) (lf 5973352521)) (node (lf 614443) (lf 8560289131788860375062) (lf 614443) (lf 614443)) (lf 5771591685)))) (node (node (node (node (lf 286739) (lf 1026915279751708679) (lf 286739) (lf 286739)) (node (lf 783718705347707014) (lf 837765195719196718) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14698504387) (lf 6936768482219049484300) (lf 14698504387) (lf 14698504387)) (node (lf 16980484325) (lf 792718200973688858) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476787339) (lf 113258758062158) (lf 11476787339) (lf 11476787339)) (node (lf 130304812916909) (lf 1135020364117164086) (lf 130304812916909) (lf 130304812916909)) (node (lf 101553901350691461298454544) (lf 7231844330904412749838) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3326211) (lf 882793492458749984) (lf 3326211) (lf 3326211))) (node (node (lf 12147925139) (lf 1026915279751708700) (lf 12147925139) (lf 12147925139)) (node (lf 34638441930791) (lf 1008918474234003532) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332555702301) (lf 8191075026037589147668) (lf 53332555702301) (lf 53332555702301)) (node (lf 3211577) (lf 891809487940730928) (lf 3211577) (lf 3211577))) (node (node (lf 85837127663781805736280076) (lf 783720896786710572) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12416589985) (lf 675616916563476492) (lf 12416589985) (lf 12416589985)) (node (lf 123710025212065) (lf 8117306065240637866006) (lf 123710025212065) (lf 123710025212065)) (lf 3506535))) (node (node (node (lf 106501) (lf 837768490630152197) (lf 106501) (lf 106501)) (node (lf 11879653543) (lf 1135002771931398190) (lf 11879653543) (lf 11879653543)) (node (lf 114912724033677) (lf 990868890009976844) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735087) (lf 8560136011600552755226) (lf 8523735087) (lf 8523735087))) (node (node (lf 7527046280383705464964) (lf 9060614230) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34637770711055) (lf 125352782102582) (lf 34637770711055) (lf 34637770711055)) (node (lf 5839151123) (lf 8117360104038119899150) (lf 5839151123) (lf 5839151123)) (node (lf 3178773) (lf 8191345248612301635616) (lf 3178773) (lf 3178773))) (node (node (lf 2214797333) (lf 1135006070465789980) (lf 2214797333) (lf 2214797333)) (node (lf 1515673) (lf 9298140911126400680014) (lf 1515673) (lf 1515673)) (node (lf 1135030266232520908) (lf 8117414150532183326740) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3342661) (lf 8191246182614638837816) (lf 3342661) (lf 3342661))) (node (node (lf 4228079631) (lf 94565516623916) (lf 4228079631) (lf 4228079631)) (node (lf 11953940561512800755716) (lf 6124985642184786214924) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 130307766132933) (lf 828744800714293270) (lf 130307766132933) (lf 130307766132933)) (lf 3449251))) (node (node (node (lf 57349) (lf 9060614198) (lf 57349) (lf 57349)) (node (lf 3959775243) (lf 918833287546896436) (lf 3959775243) (lf 3959775243)) (node (lf 61029271347279) (lf 6124985643284297842702) (lf 61029271347279) (lf 61029271347279)) (node (lf 679987) (lf 990876586591584282) (lf 679987) (lf 679987))) (node (node (lf 3288473615) (lf 1026943867054456837) (lf 3288473615) (lf 3288473615)) (node (lf 1071952929991475342) (lf 1135009369000951866) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12617996333166656897046) (lf 8191246159524894654478) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3490079) (lf 7674737337554715590692) (lf 3490079) (lf 3490079))) (node (node (lf 50031738724379) (lf 1008918473160097820) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723570860085) (lf 7517028438) (lf 68723570860085) (lf 68723570860085)) (node (lf 6376087631) (lf 999880487445659668) (lf 6376087631) (lf 6376087631)) (node (lf 3244369) (lf 8560226102284798001212) (lf 3244369) (lf 3244369))) (node (node (lf 10625756950164750401552) (lf 981879282807259180) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 927851487757353094) (lf 675616914080448524) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15638241481) (lf 1044917583901868054) (lf 15638241481) (lf 15638241481)) (lf 3539327))) (node (node (node (lf 1646727) (lf 102263037575175) (lf 1646727) (lf 1646727)) (node (lf 33538124849165) (lf 1008905281033994292) (lf 33538124849165) (lf 33538124849165)) (node (lf 122609439662223) (lf 8559964868217642598414) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104127525053) (lf 792721499508572192) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14027071633) (lf 7517028357) (lf 14027071633) (lf 14027071633)) (node (lf 33538930286629) (lf 102263037935674) (lf 33538930286629) (lf 33538930286629)) (node (lf 104576584825607806998102042) (lf 6493947549655459119124) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3522863) (lf 990883183661137958) (lf 3522863) (lf 3522863))) (node (node (lf 33537051025429) (lf 119854284357660) (lf 33537051025429) (lf 33537051025429)) (node (lf 16980091053) (lf 1135026961321525338) (lf 16980091053) (lf 16980091053)) (node (lf 6510338137) (lf 6051252714582900473878) (lf 6510338137) (lf 6510338137)) (node (lf 3539291) (lf 122052099637310) (lf 3539291) (lf 3539291))) (node (node (lf 125905692565667) (lf 1135001672419770412) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027399367) (lf 8559982881516640485388) (lf 14027399367) (lf 14027399367)) (node (lf 1941675) (lf 6789122479731647971354) (lf 1941675) (lf 1941675)) (lf 7516422149)))) (node (node (node (node (lf 1204357) (lf 1135001672419213317) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 927837189206294574) (lf 1384489) (lf 1384489)) (node (lf 44535388872717) (lf 8191147079233580695564) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484269) (lf 8560081968405024210970) (lf 16980484269) (lf 16980484269))) (node (node (lf 7453250302387237781643) (lf 1026933971449659397) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812884109) (lf 138546787303478) (lf 130304812884109) (lf 130304812884109)) (node (lf 123709085573321) (lf 8191075022739054264334) (lf 123709085573321) (lf 123709085573321)) (node (lf 3383707) (lf 990879885126254624) (lf 3383707) (lf 3383707))) (node (node (lf 3691192343) (lf 810743593928343580) (lf 3691192343) (lf 3691192343)) (node (lf 34638307581975) (lf 112157703061580) (lf 34638307581975) (lf 34638307581975)) (node (lf 12839366271999406604316) (lf 747678906165018644) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3326265) (lf 1044931877553029168) (lf 3326265) (lf 3326265))) (node (node (lf 2214813711) (lf 6862999537914772619308) (lf 2214813711) (lf 2214813711)) (node (lf 12617908384) (lf 5534662810227242549260) (lf 12617908384) (lf 12617908384)) (node (lf 123709958095008) (lf 7231871356900223533078) (lf 123709958095008) (lf 123709958095008)) (lf 3391851))) (node (node (node (lf 1155205) (lf 1008905279020367877) (lf 1155205) (lf 1155205)) (node (lf 12416524453) (lf 98963563135028) (lf 12416524453) (lf 12416524453)) (node (lf 130306960629957) (lf 8117459182130410602508) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584211049) (lf 84668301426714) (lf 7584211049) (lf 7584211049))) (node (node (lf 5301739535) (lf 8456421383) (lf 5301739535) (lf 5301739535)) (node (lf 97318524510375) (lf 138546921832502) (lf 97318524510375) (lf 97318524510375)) (node (lf 1802436) (lf 7305739393590442262542) (lf 1802436) (lf 1802436)) (node (lf 3326229) (lf 747687702258040868) (lf 3326229) (lf 3326229))) (node (node (lf 5972959257) (lf 123151745204252) (lf 5972959257) (lf 5972959257)) (node (lf 94905178124558541550600218) (lf 113257214689358) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 69825498701915) (lf 81369766543380) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375437) (lf 8191345261806441168952) (lf 3375437) (lf 3375437))) (node (node (lf 6375530511) (lf 8043618180232095678508) (lf 6375530511) (lf 6375530511)) (node (lf 125907840344261) (lf 666609714825691148) (lf 125907840344261) (lf 125907840344261)) (node (lf 129757943210180) (lf 7231970436092025864214) (lf 129757943210180) (lf 129757943210180)) (lf 3391869))) (node (node (node (lf 598023) (lf 9060728886) (lf 598023) (lf 598023)) (node (lf 11745452195) (lf 927840487741177908) (lf 11745452195) (lf 11745452195)) (node (lf 100949364644900102929432590) (lf 5682272792713718054926) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7852564533) (lf 8560289133987883630618) (lf 7852564533) (lf 7852564533))) (node (node (lf 5435957261) (lf 123152819290117) (lf 5435957261) (lf 5435957261)) (node (lf 11216124826914795094032) (lf 981886980865081402) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12691792317210438467608) (lf 8191345238716696985614) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3195173) (lf 8191345250811324891172) (lf 3195173) (lf 3195173))) (node (node (lf 120409073868947) (lf 113255469662236) (lf 120409073868947) (lf 120409073868947)) (node (lf 33538661785629) (lf 138546921832534) (lf 33538661785629) (lf 33538661785629)) (node (lf 8523604055) (lf 6051225692985136201750) (lf 8523604055) (lf 8523604055)) (node (lf 3490135) (lf 8560289152679581302844) (lf 3490135) (lf 3490135))) (node (node (lf 1335331) (lf 94566456410156) (lf 1335331) (lf 1335331)) (node (lf 113263053914246) (lf 675616915825278988) (lf 113263053914246) (lf 113263053914246)) (node (lf 893027) (lf 8191246163922941165590) (lf 893027) (lf 893027)) (lf 98965106622469))) (node (node (node (lf 1384601) (lf 112159246434380) (lf 1384601) (lf 1384601)) (node (lf 90673421238059478307651596) (lf 98964503134260) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8191291231262545068174) (lf 6789095451536813932558) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104060407996) (lf 8560081971703559094304) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 1812111379) (lf 9060728934) (lf 1812111379) (lf 1812111379)) (node (lf 33538661720085) (lf 927853679196356684) (lf 33538661720085) (lf 33538661720085)) (node (lf 122060556427418) (lf 7674539170375017906196) (lf 122060556427418) (lf 122060556427418)) (node (lf 3260721) (lf 6936804530807277813808) (lf 3260721) (lf 3260721))) (node (node (lf 51131384569883) (lf 123152819290140) (lf 51131384569883) (lf 51131384569883)) (node (lf 4228341815) (lf 1135030259722010720) (lf 4228341815) (lf 4228341815)) (node (lf 6510338081) (lf 6936696430122569564182) (lf 6510338081) (lf 6510338081)) (node (lf 3318163) (lf 999907975236354118) (lf 3318163) (lf 3318163))) (node (node (lf 6641602578041397330052) (lf 6862999539014284247086) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638077641) (lf 6936696424625011425292) (lf 15638077641) (lf 15638077641)) (node (lf 130857723052202) (lf 720660608680460314) (lf 130857723052202) (lf 130857723052202)) (lf 8455946245)))) (node (node (node (node (lf 1597575) (lf 918829986595848197) (lf 1597575) (lf 1597575)) (node (lf 7046766631) (lf 981880383795314734) (lf 7046766631) (lf 7046766631)) (node (lf 100344827939109294114947084) (lf 8191183108030599725068) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584211047) (lf 8191183115727181119514) (lf 7584211047) (lf 7584211047))) (node (node (lf 42334217805837) (lf 113258154016773) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488486540) (lf 1135026961187029046) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1008921229322191048) (lf 8191093037137563779086) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3260681) (lf 8117459193125526880288) (lf 3260681) (lf 3260681))) (node (node (lf 83573018345606) (lf 95665028186140) (lf 83573018345606) (lf 83573018345606)) (node (lf 11437260579116744491030) (lf 1135019264740130892) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 139103322218715) (lf 8117360107336654782484) (lf 139103322218715) (lf 139103322218715)) (node (lf 3473723) (lf 999895880608448560) (lf 3473723) (lf 3473723))) (node (node (lf 4228128791) (lf 8412526040109193527340) (lf 4228128791) (lf 4228128791)) (node (lf 4765294659) (lf 6936615359831718608908) (lf 4765294659) (lf 4765294659)) (node (lf 843875) (lf 8191102048734865047574) (lf 843875) (lf 843875)) (lf 3285391))) (node (node (node (lf 122887) (lf 98963563118597) (lf 122887) (lf 122887)) (node (lf 15637881001) (lf 7600896326860307644468) (lf 15637881001) (lf 15637881001)) (node (lf 8117504253868195217548) (lf 8560226075896518934540) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584161873) (lf 8117450182627737239578) (lf 7584161873) (lf 7584161873))) (node (node (lf 113811198697611) (lf 119853613268997) (lf 113811198697611) (lf 113811198697611)) (node (lf 131403519221903) (lf 9298077849736501100602) (lf 131403519221903) (lf 131403519221903)) (node (lf 14765555860) (lf 8191201123528620867598) (lf 14765555860) (lf 14765555860)) (node (lf 3391773) (lf 8191147092427720228900) (lf 3391773) (lf 3391773))) (node (node (lf 12416393367) (lf 981886979388424220) (lf 12416393367) (lf 12416393367)) (node (lf 12617998506) (lf 1135020364251758670) (lf 12617998506) (lf 12617998506)) (node (lf 6510338135) (lf 8117450179329202356244) (lf 6510338135) (lf 6510338135)) (node (lf 3490125) (lf 103359999098940) (lf 3490125) (lf 3490125))) (node (node (lf 10551960982613844508694) (lf 837764096207568940) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 1630279) (lf 8191020978444014092300) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 8117414151631694954518) (lf 57731273252903) (lf 57731273252903)) (lf 3506557))) (node (node (node (lf 335889) (lf 981886979388424197) (lf 335889) (lf 335889)) (node (lf 12550758539) (lf 98964502921268) (lf 12550758539) (lf 12550758539)) (node (lf 122609573945543) (lf 6936651389728249266190) (lf 122609573945543) (lf 122609573945543)) (node (lf 1040507) (lf 8191093047033168429088) (lf 1040507) (lf 1040507))) (node (node (lf 9731956877) (lf 1135030260460388448) (lf 9731956877) (lf 9731956877)) (node (lf 11879702673) (lf 1008908577958264890) (lf 11879702673) (lf 11879702673)) (node (lf 1549291054346862616) (lf 6789077440436839301140) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 3375405) (lf 6936804525309719674918) (lf 3375405) (lf 3375405))) (node (node (lf 119859250946194) (lf 113258154016796) (lf 119859250946194) (lf 119859250946194)) (node (lf 12685107381) (lf 1008926171754922074) (lf 12685107381) (lf 12685107381)) (node (lf 123160269373646) (lf 6936669408524805292054) (lf 123160269373646) (lf 123160269373646)) (node (lf 3277145) (lf 999906875724562494) (lf 3277145) (lf 3277145))) (node (node (lf 11476983971) (lf 8412724198492798189612) (lf 11476983971) (lf 11476983971)) (node (lf 5973286983) (lf 6125012663782550487052) (lf 5973286983) (lf 5973286983)) (node (lf 909387) (lf 990874387568328726) (lf 909387) (lf 909387)) (lf 98959536390149))) (node (node (node (lf 1138699) (lf 112157031759877) (lf 1138699) (lf 1138699)) (node (lf 103915728511147) (lf 102262098051126) (lf 103915728511147) (lf 103915728511147)) (node (lf 8781650092016033906830) (lf 693632413846421518) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523849841) (lf 8191183119025716002848) (lf 8523849841) (lf 8523849841))) (node (node (lf 10403111059) (lf 9060728944) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447589) (lf 1008918473160179788) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810525) (lf 6051252713483388846100) (lf 1810525) (lf 1810525)) (node (lf 3424565) (lf 7231970450385677025328) (lf 3424565) (lf 3424565))) (node (node (lf 33537319477261) (lf 1135032458745249820) (lf 33537319477261) (lf 33537319477261)) (node (lf 8523341883) (lf 1135030259856408672) (lf 8523341883) (lf 8523341883)) (node (lf 6510321745) (lf 720658409657204758) (lf 6510321745) (lf 6510321745)) (node (lf 3424613) (lf 8191345275000580702288) (lf 3424613) (lf 3424613))) (node (node (lf 8412526040113757855876) (lf 810743598894448686) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 6107553867) (lf 8117288045344570212364) (lf 6107553867) (lf 6107553867)) (node (lf 7584194637) (lf 6936714446720102334490) (lf 7584194637) (lf 7584194637)) (lf 94561624227847))))))
set_option maxRecDepth 524288 in
private def p27942 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4296330865f16dd428e315867ca143166c2788566a13f30bc69c81791d2d42760b2817917d5426e84d817d03022efa84dcd5102f2311284cce5f1a1e0bcc73f509797f2341c0c38e96a12b331c7b4844d1ec5424e7488c8d089a3a4a848cdf91b0206a464a508f8032006c0ae508d8f8a1f0c7df4f938b3e18ac10585c28e3304c47fd46978d2e1c62383c71d0f5e1c1c18d46e58f461b926f5cded1a0605b45f94d0184963e4a5f8cdeb17e205b46804e079c0e34540b28e6284ff09fc2fb4d3d8956152427447498f461d22619cd3d186605e474d508ba1122fdc0b68df0a11305940bc8be4a10f198c125837506653d6e19583988f031e043d187009eb33d6c7ac84cb1b8542163bf87af0dc5420e64482f318993eee7dd8650a1030ae41a3507f8f161ebc3a347ad8f461e023b6c6270b811a763d6869d00cd123e247876d00cd1ae63d886b88f4f1ee43d38650a0fb132c447507ba0ea041c83cc75b0d631ecc3585077934a0d3c4e1507587ca137a595cb2b0a6614d429b8b2896572cac59a854716992cae2a4854d164515065958553168114ee5a3853b166114f629e854116413fce16b83270e221bd2352cff30d4941ce18d87c920e31ebc383506f8cae1ea63d787a90ca11d763d6875c8d531ec435450618eba1eb436a4b2f965e41845a24b2f8a92154c597506d8c4e11ec23c8531077e19f480f85c0a0d7415c38f50698f661a92833c3131ff5234e077807c91a32344469807c8e0b2e04382506589be1a7e033869f0ebd1db63b6869ca0c71d743b6c7ad0e9d1b663d686d882c3152425584e90eda1de439087cd066e178433e415f82c200840af50618a9a2c9a82fc3a1096d417633082eb02aa3e8c27487230e4e1dba82dc7af0ea91d2e3bc874a9f8b198c0a785091f8941663938722a0af1e8c3c6500f8cc60de480750559f5e1ed2829c4ab0a66139a3a1c7c50e85404e2cf9012a0a3038c061504f82360c7a826c3c50b81412e0b5817d19e911161dd8444a09334e40bd8e96a08f100421e504587ea01f2821c4050a4213ea820d03d068940fe34f8066a07b17d427d47118f5a1c4281dc7610e2b1ddc38a50398956133a34bc6970dbd40de29483630ce940d63cd85e88f6f147c33a46918d221eda819c259068540c61dd843ca05740ac3aa47658f8a1d92817c07500f207527fcc0671ff20ca2816c0ff024540ae3d787c888131034204802c8b8b167c2e247958d2e1e542f450298e7e1de43734f898eda3e247df46938d261db2813c7b90ecd101e2038403005912962528766a04b00a40ae502386d2185c14d50218b92170a80fd0170f911cf63d1873ca03b180424283fb013e107a80dd005084139ae30c8e6aa033096416546ef8c2639aa34ac6950ddd405e3d7878a8563092c158501584860b4c15847978f2e17a2809c3c50b8940462f4876b0f461e6a807c2eb0665403612582eb0675402e2918670a01314a4338500789ce107c802c7650f8a1cda801ce6f1b46065470750018eca1f143da4fff8f461bb27fec0e101c60e627fdc32700ce3fe6389869f8f3e1a7a7fbc3a107a10af602582bd041d3fd601d822d03b607ea055c037051a02aa7f9c7b30da5017e02f805b010602827f8c5850c8a123a7f7c039028601f27f0c3f11fc13fb60ed81f884a7012c1288253041d3fae30885d284c3077c1304e6b84aa17da730ce591cd608647304e59843e089472c4fe180963f827f4c04b046201f27f3c0fd02253f9607e814302253f8e03a807300d23f86108802b07a53f7e1f7845f094d3f7602683f100f93aa632086451d513f6e1498fd49fb303f418181129faf3f54056861905353f5601b80aa8daf1ecc36b4fd1845a3f427e9c38f07163bf27e8c04b03b608427e7c04b045e084a398c7b10e613f3624d807c8e371c6c3dc86ca9f9719747e484eb066a1d9432586970f6a19b27e4c65d0e321c8434b86930f6a1db427484eb0c9217643364fc786f602e40e04f8f8cc60ff40a78f8f0d2e1c643b28fc58672193c2764f8f8d7a1cdc7c7818e9f87183c3394fc1865a0cbc03e4fbf8cbe0e1433e4fbd87ee01f27ddc7a90f5e1c727dcc51b0ab63e727dbc65f06fe3e9c7ca867c9f6b1b8c39d8fb39f2e179c2104fb18a4619c42f684fa9f5f1f1438c44a58d221f1a24fc49f00ea12927d6cf391842105c79e4fab84aa0d841a14f978c1a3e5a7c8c59d0cae181c7c84fa986c619cc2f7833e9f1f162c20f4b178c2e0dbc33943718c2a19da0c6cb890a8a0dc43408b870cea19cc30a8b17031a1a5c3b284ff0cbe260c2918b65029a3e3a7d3c65f06fe052c1a88247066d0636339861713da185458b867509fe1af44c181cd013e06340a6852316c906360c7818d06ae040c5388fa586560c227d1c15506753e860a48f9f823606fa7cec40b09e93e6e0fa8f99877616f21b8cb8906e20dfc7cc437197120dc47cccaeb0d020d8c5c3437186e21a045c34f958f8e2e063dc871a86e30d2432f83710e321a5c35e86df06de0db44f68a711306091c0a581cd1f2a19c42fc860f0c2a2e0458b81e51f2f027c13c4f9589fe063c04f852d162d0dc61b8814b13053e4e17483329f2307942d6437186920cdc19a824705d227b41b88a709f1f0ff427547978f721e5a7c6c2eb06713e2e3e287c29f131a4c3e64f87813e063a7c2c52309e9) (q (ReplayFast.packedGroup 6 0xb8617182e100f9414607f811ea01b1a6c37c82d89fdb180c3364205840a2acc5588a091fda2ad21d2d00d15290ace125833a840b2a5480683a5040a2ac454a8a09156a0e1c3d787cb1ffe415c85a8a09156a0e1c2f685eb0c56167c2e0904d077e2a341598478a06b17b42f5859f0b8241341df84751519408e07180c6874b42d45048ab5040a0e1c55887af0f96415c54a862b0b3e413454685c1077e1f1c8138fff0cba213c4258681154a0acc1d2855b153a40b403e82e3204626bc1fc860b04861e4a816c23d0cb5408e32e82e301d226bc30582430f260ff45438443204313fc3d09015829a24e21d2c3a508ef17c423b42b385a2213c42580b501c60acc03e824305c226ba806c53f0aaa152c5528a8d200f3ee454e4ff787420f4a102ca09156a2ac44278fed04093fc609a8ffa9fdb0e1c54a85570f5e1f1c5c087cb0cbe18ac2cf8fe70bda17e430a8617150e26bc121879307fa2a74291867509f60d241b18149066e29fa7f3c67306c60dbc49c8fd994fe3edc4d74fd78cbe41b27c7c5091f1d3f1602290b69f4719848034f8d808e42ba69ec3fd1f8934061bb905c82c3198c0b04cab806e3f5a3e2c3e71fe11ee63318fa28f67197c65547b18b3e42a23d7c65f21451eae0be909c8f4b05ec84447a38cc634023b6c59f0ed91e8632f8d3c8f3f1984829479d8c4a40523ccc37520191e1e0a18fd8866f198c19b45a78b3a169a082c031020917062cf85c083d300cc0f441e78066079a1d5c03507550eb601a83ac814b00bc05240a1805e0282051c02f01450476020811c821300c408440bb807e02ea106c0430419042e018810a875f00d41d741eb806607aa083c031020d1df63318f8c879301141e443cb808a0f2a1e3c045078d0f3602283cc8b87167c2e146e18f721b8235fc7b90d7d1ce63dc87388ef31ee43be46a38f8a1a8a399c7c50f0d1b263e286c88e5b1e7c39646db8f3e1b6a353c79f0d4d1bde3cf86f68e4f1e7c399470b8e4e1c2a381c7270e051ba639386e88da31c9c36846c78e4e1b1a3abc7790ead1cfe3bc873e8d9f1de436746c58ef21b123c9c7a320691dfe3d187a08dff1ebc37f472f8f5e1dfa392c7250e5d1dde39287928ec71c943b147538e4a1d4a39ac7250e691be63bb86f88ee31ecc3b8472b8f661caa346c7b10d191b763d886dc8ca31eac32846a38f4a19422f4c79d0bd11a863cc85e880cf1a8c033469b8d42019a34cc69b00cd1a3e34c806680271a3c00947238e461c9c3e7867c9fcb187c2cf90209fc315441bf8155066a193c32f83370bce178433e87678f8e1ee43b384ee8667198c199433b8cc60cea19ac66306690ce633183388cdb1974336467d8cbe19f2275c66109d513be33084ee89cf198427344e98cc213a2276c66109d916a62ce85a88b5716742d545ad8b3a16b21e8c04d07a1334602390a6996f011c82842bd845e0af2055c0e9015531960268ff6909b095481147c3809240b23cdc22d1fd91e3601c8fe48f1708cc7f0475580723f9a376c0871fb5083e025820e8423012c1084215809608521e9c04d07a50f5e02683d6879f01341e743d5809a0f52109c04b042507e601d81f8816300dc05840ad806e02b2089c0390225031602380c482470124091412180920482063c047018d030602380c08187011c06140af806e02ba059c0370165047e024811e83ef00ec0fb41ff807607fa0fdc03b03f507f601d81fc877b00f41de445d808e117231ac65d2149081655982050bda17ac5588a951412197455a8cab0f9a1de436787cb0f461e341c3862b0d022a941cc81c7127242d4153c5570b3e41342e08a8d077e41b423a80b50ab607040a68a9c840b2acc15385f115622a54504862b0b3e19744258121156a18d41c385570d0232ac55287c30f961f243e687c50f461ebc3bc877b0dda1e343cd87550d9e42d42e090a9077e0f04102865b0732074c03e85d104722aac63286030ca6169c2f483a90f160acc05a84770ab6163c54e843d196d1e2e2248a09109a2124155878b0996070c06c813721663fec6d6478b954a17c442688490f16046481c81c5153a0524666c55b09f91e2e1df84490be242dc3c5847319a11e2e79984771ff6030406a808518790a9e55990b515622a54504862b0b3e197415385c30f161ebc3e48ab519570e1c2ab90a2854f0a9c55a868121610a9e5048ab10c56167c32e8a95109601f41538cab156a0e1c2ab90a30f961e8c376879b0cb6174411c8aab0c06319415985e9016a0fe48364c658482092c1218a7f135e0d8414d42a7909601f45588a09040a2a54315859f0cba048415382a90556196c2e88aab0c06194c6328ab50aae428c34087c30f962a943e287a30ef61e343cd85a70b8217a41d483bf07f241b423a80c10ab6021454e8441196f0ff45434c6595622a54504862b0b3e213442483d5151a32dc06383c5209a3334632878701ba04643e28ffb0ef60f8c2d34cab94122a5455883d5151a031c05c83c519551a363468012a16f03748594cb794122a5455883d5151a031c05c83c5196d42d62e3865aa16342c455250b387ba123a858c1d3073142be060808f012302442fb50ad89e2057a1d2c47d08f60e941e9507b826600d483d50ab9db23bdc1898da0a153189c2e1445d81ca117485343d1874a0f42853c091018509ce30381e504e5) (ReplayFast.packedGroup 6 0xeac3928066a193183c3384fd99f1a11e27a4c3b50a4212da1d2cab1156a189c29882051e9243247ec8a950ab62a7424b86270a62435c1958a370caa43d487590bf07160ff41d2859aa1eb142c49c50eb8b3e189c255832b146e19548798a7f21d61ecc87250eb8f8e409c3d08149068140468088241067d0ede30883b70b6d435e54a855b153a14c432d83f5096e163c29390d7150e1f1c81390a89e932ac455a86270a6215942b390eb15622a3454a83c50ace08142b2851b096e0fcc1fa83ed076a166c32d8a8707160cac49c8a370a260d6c7a450f38cbe0dfc174867d0f4e1f1a878c6930ca143be30785b6909f023406043a58a4e2a1a102c3a50409212e29385948e8f03fc153c13f023d08161538747040a43c4427884b21dd43c65588a95054e1d1c1028a8d07aa0f14427884b065e42740908ea11bae067c7b150ef9f82427424c8598854f2a9485d8747040a2ac4427884b156a189c3408ab306560cbc7e0832d054e28dc3408ab31562189c54a90bb21b23f9c349860f0c2e1f3455589af03fe43bc0f28a8d07aa0f1476842a7953a0a9c7f3509d83a63f023abc3ff09561e243c790270e961d5c27784590352134a7eccab30a523f64804425785960b3412b8210a043416c3b447479562081484e8a950a62213c425832f1f82074c55a87470ab6126454e90ef0f8e409c810859aa1df189c427884b0cfa1ecc1bf8a0914fe18cc86a80bd20311d1e558909d040a2ad43138531151a159c3a390eb9566147c7f38fd98cea24e430b83631fb11d1e5588a95078a212c4278fc1156a189c32f81d3065e14c42cf90eb1412435428d859b0902039424e8a870c120fec22987470e8a405c3cb85c50482080416250ed8df21a6a875c3c50c4e429405c87b309021f2c2cd87490a3a11641fd8a86a1d3050c08950e59412434e12c833ea17f0d243918a7f06c224e44d7850b029a182c857d00109d51c8e1bf87231fc142861748334a13b15945528205213a2acc2b0840b0656148c25c878d09f5401e34d86f905ad081687290d3217e081486990a121ca2a5403b8ab10cb62ad42e990b7156607442cc8493150e401c3e39027215d439e0fa8306a00f074454a90d7200d439610290d321422ac454686290b3e2a541ea865b078a15542e3904d0f1e405c3a587c9156a19f40e885991d4212040d18456a14314c4869820500ee2ac454a865b0ba62ad4850855b153a42dc55981d121ae1f1c81390a9150e438e24985270b35435e31387b30cfa28241bf90db072a29fc16d834904b20d7c4d78347127228dc30581490a16435a800d0010cd9428655890d3040a01dc32d85d3156a189c2e38a950a6201c42cf8a8d0ace413480b87c90f6619f4504837f14fe09641a381d12142128c870c52121bf0eec25b50d98d022acc85d90d11fce185454350d395622a9485d820500ee42745598ab50c4e3f9c30785d30cb540c624984010c22149c81850cd8c2240c280ad015095613bc3d083fd09fe2a1c865c6150ce143060468cb6a16b02340614f2f81fe056a102cab52182081261cc51f0ce20a9e2f68f84840b433415390b5153a048410282a5109e212c86a8fb9152a2ac454683d5078a3c647978dd7044e046419387130dee0b5c06480b701aa333c61c8085018542d65588205054e2ad431390cd02422a5425590d3216a2acc86590d8a16b18cc55a8627109e212c86a90db0cfa1f1c85a9027077e42a454390dd8926100423a50db86fe0e4c53f834906c20d7c49c89af146e142c0a6860b21af195433690010f41434e54a84ab1562189c54683d5078a0ffc6eb90d3216a13bc0d5867c854f14c4866820515622a541538ab321ae156c55a8a9d0c4e432c25590d98cfa1f1c8138fe70c2a2a1c1fe84e70a1224e286bca950a622a3431483c5156a432c85a867c854f2ac454a8531219a081432e90d70c66156c55a8a9d0c4e436433e87cb0f8e1f3482b90270d9e42a454385270926100432d859b0b8e071c1538938a1b3212c42790d506fe0e6453f81d304b2196c03e8233058d435e5588a950a624334102859f109e212c54686290ace2ad486a851b0cb612e42e3904d202e1f2433e837f072629fc1af82590eaa0d1a85ad0b50f95435616f82dd00f9434e3b590b5a0ae42d43b650cd840a432486650d18a020ff43cf50cf8a4213d2866caa521762ac484e8ab3156a189c54a90cb0cfa1f1c8138fe70bda18545438f85153a12ac28090a6a1970dfc53f825906c60cfa7c3c1cd1f0d432655290bb15622ad42b086270d022acc7f38617135e148c33a90c786c624e47db8a7ea18b18441dd85b6a18718542928670840b0e9410250c18aae2a5285fca950a96401a85ec555152942ee2a28ab4a1730d8c7e150b78c1e4022808c6090cba0ff480890a8a167039406350a38c2a19ca102c20509022ac4504862b0b3e428c55990b3156a197c1c387af214a1f1c54684931fce2a1c2fc8617135e090c3cb83fd200d42ce8518ab3040a2ac4504862b156a3f9c30a84a901de03c41cc50b18c2a14b433850a3840a12045588a0921462ad41c387af0f8e409c8528a8d09262a1c54a90afa00e42a62558507214f0ff427350a5870e1ebc3e587490c5602e422b83c51529428e552909d8d022ad2844c51b09e941b61138ffaa0bb08d40ff5053847a174a171c3ff09cd))) (q (q (ReplayFast.packedGroup 6 0x45962f585f10885447630c911ca2c71c9435b43e187c21a728b0c5ed0bea0a6a21ac427086a17da8afc22300660104095903e864b1c54192515d85a20e628adc6b50e2a0ca21c8c30507210036082800d0141456603985d2a2af11841e7515588c20394251515381ee05b4083515188be0f3a8a7c3bb0ba5453604380ac9d1f3a541ef8e9107ca3fdc747514b81260572355d0690d5502ee04080baa293021406f80c2a28f08d40fd494f8a0e142c4a75045807a411239ad03f00ce1aec39a811d00220f1a8a2c0cf019a39c28a1c0db01a2321a7fbc3ed1fed43660ec81e6969f0dec1258fc70e360cda10acb4f0a460852732c255068508565a7851b04291afe04f8192842b2d3c27884ff042a15948a1898916f62d4c0e690d906920d7c1b08a7513de08141c285211636451404f860d05ce046c3e587c90f8e1f3437290710d7e1b3c827831b0326070c1008e6505e602d4517827b04b218cc16882c8a28b08147df8627031943668198205145e0e1489a87cb0f92415c83890d914ea0b9c827820b0319450e10a8b4f09e213fc340897722860d7c1b08a6b13c243d43da8f8b226a44c45125143a066289489a87cb0f8e1b9434884ff0a422c3c30490bb14d60cac1a28307048209540f089e106ba3e5a86cc32b0cb643640c651418d02262210acb4f09e213fc5c6898b042a0d7c1b08a7713e243d43de87bb0f7e1b9483886c506c227c41af8a7706922d544c58b7d039a13fc102811b0a422c7404f81931cca44c4518513f81ce02ca732c2e70702090c18d82f31f2d08565be9033040a2d5408d81cd146208141a2825504ba27c41ae818d042a082c6c98e65227b04f4090513b81c2031a89cc08702b944de046815c969f2d3c2948560a26b0e1c317867ca26706a46464225844a40fa898c259068d44be1fe8420a25740fc895512d8eca1af2895c75f09b50da61b48672a253046c18d45a983ca195c2d451278bce0cea3d1c34f0f4544961b08aa4a2470d541a7892ca243094414f511f84a20b2a88ec2510bed443617583772219445e25284eaa21f082c82751098dea1c44194510586aa053c86150fd8df21d4287cc691217543d632a860b220943662e38f929a03046c1c08dcc969f08145a78b6b171a2d4c68086930f9a3efc846c627170d340627f91170f412d3e2b08205169e2db44b784ff1a02298c2938b090c1242ec5b287b50c4e4232680c38506562d9432d86270b8e3efc3e587c720ae2e047c98a1f21e62b5c175835520292d3e31a85610b1e081487a84ff21f243f486c8d0109562d3c566862706aa1c8a680c4e90d261f347df85e10c4e340457550d9870a43f44b289470956058433490d8a1f344240a684ff223a149c87c86930f7e1f347df85d50c4e42ec538510992ca442488e892ca21312ac1738655221242a42938950a1eb2d5425584ff1316053427487690ede1a4c82c87bf221e43d488ec35f22370cac1ca511985b60e5a85dc6552175445e0a689889f930d547e48fe0a1eb43d4579510f931629dc173865506b6443c3d4511585ce195488151138c5a3efa888c6092001443e2eb866ca21b1dbc34990590f9a1ee42f08fbea21707d42dc51098ed21a4c3d487cd0bba3efa883d01f1f2544161ac866ca207167c3d4510186b629da87fc37715e543f60aa814d128d43ee12f8342a1f313ac27483fd09562c0287bc37705d60d5486150f586ee0bac1aa8334a1e709643e850d982aa0bac86c50eb832a06646e450e58f860d0286dc6a30f69436668084e90bca43c2865c5f5053d18c608d903888ab0ffc05c863108a9431e1758334a1873f2419a50bfa17e29d41a68af0a17f0d6c1aa8a448abf10042af50bd80e601dc0ea50a5a14a0d6c1ab89eea14b29d41ae89a0a06b0ec425b502b80e212a280ac14b066940466f0819d19a93f9e09e811e9f0f091c19b4f858c6617da558c2550fa12a9612a833e952b02247ea4a8d8a1213aa53fc7bf14131b140c747d186be0cfa345cf850bda402a267d02b099d172e280814d1f0d14ae29590ca898b0ef425b43a58a5219d2102caa50b963ee454690bd151a2a5410280790242172c55283a5156a1314559851f0cea16542cb83f70716196a262caa5040a2ac41e286290b960e942cf868b09020fbc1fb90a51bae3ddc32d8a09098a0cac51b865521e629fc7b18259033e0cfc1c58ea08d17146c2ca44e7a04e139a2e5ca9d0b96152c54a45cb840a2a9454e9011092e19842b483a51562167c55a8595152a189c85f86650a564054543876b0d263f9c1fe90570f9a1a2c2f585ed0bf2183c30b90350f661f4423a8793155626bc2e586dd077e091410685c4a17f125c2ca84ff156a189c2cc8a9d156624e40a687a10d261f3433e87b306fe282453f90bf21b60e3486950bf871643aa808ca8d07fe153c5588629154a0e941028a95078a12ac55a9011156640543b587690d261d2482d87cd08b2134c0da867ca02318a42cf854f078a1d5c82685c70cb62ad425583ff065628dc32a90f3217e29fc8088a870936212a85dc35b0cd92a9655883a5156a189c8638aa52176081403c80750d022acc8618fe7150e185c4d7893903aa02cc0e6809f1801431e54e8661154a42ec558859f156a189c3408ab31fce17e430a8617150e26bc1fe90c7152a43643b58793048e090c8728a7ea1af) (ReplayFast.packedGroup 6 0x3bdc73681792432303a91ac0c901b645342198f029def346490e922b1b423bdc9078f0501de3c0c0648127008200c410f802907ce161434f84cb22c70f4c7804ef79a32458c90e922b1b4248d460781871e0e049c0208eb90062087c079802700e205147828ef705e6042435986db248643649105243843e026c81f91f907ce3bfc78182a38856164c2544299853217bc1515235824e3ae410f80f30042006c013803701ce3f540a28cab04c63bdc12882f302121acc36d90d9247948ae00d80ff1c1a05940b68e6d181e04f401b521d80ea0f641f883f707ea3c047818f051dfe04cc90e92351b41487678283f51dfe0fc4780839f07ee3c0c1ec80750042132c9158731243a489e224844d244d48d6018821f004203fc706816d181e45ec0568ca7082649128b1cd190062087c010801b2486368407f8e0d248e4934736813d249e458c0b68171181e3c1c01b80e722f602b4219923507e2329c2098f031dfe3c04922c0d121ad458e68c92431b42493c925924d1cda04f4923821f01e6008400d8017248a47c477f80c900fa3f741fb8f011e06458c06b84132445493e0998f04a497009c925524d9a32490c6d080ff1c1a05940979247043e03cc013924b23e2034c0669217a42e303a925c0432441492606d8165025e087c079802123e2011401f819b1e0248e665392391e11491e9228eff07ca3c12921d2431e020fc401483d2a48b009c2d981fb0cb20c22921cd19024e0104018821f01e6009c01492431e0a02dc77f83f50b66481c0fd82ed021212e48d186b30856303c81f80d71e0502de2658127008200c410f8021004e0e7c922844705da07ec2d183ad0e521cac39880b70d3149162658041043e008435786b30e6240fc05bc3c70192112405b9226a4870f7c782522b824e010410f802107ee0fd47818eff22e6109c607421f843e48ac77b5241804e084210fc6591e16009c10b821f244148fe26584daa38b1adc3b184daa2a3471426b45718b0e15c47818f0907de454291ec20f1db148ee1f883d2a47311bc061523783ee16dc0fd523582da303c0739233887202b2918c01b002e0fcc469522f8756303c209922d81ce02b2915c217004e0874910522981ce3f52913c0c3194d48962098417244702b4607522184223b6290fc0d7082e028a90ec3dd078d486e11f807ca433067490bd17b194d485620a83aaa427021406f80aca42310bc05643e1808a0f82907c017003601f200ac015003201f2006d06900190e8e1d183bca1af01141cf90d6a41b0c043c6520b8112022c2fb40078062073c36986d50d621a740038106a413137c81dd03b0651481e2d983bca37f08b48df51f1806247c2902c03102660f9c8f8447d81be3f5201bc03701ce01f2234c46908e217da15fc2b9057e17da213c3d900ea1ca423e8413015902be0758427011602ba13dc269014909c613885db04f5480e2c781d4864b0c9434d520188d633428ffc46f079d1c9e393903f00060f1a8fec3ed08de31927dec0f11f7947ee15d820f004603128fcc03507ca40fa3d2c7a5175605a45da51f785360a8407480aca3eb1de43c4410585e204c408251f385ee43628f8d03f0d66041a050c0df010a0302041c0d3010602828f7c43301590036358800ca3db006403480aca3d7021406251e98f261c7c19c51e78d8a1c828f2c0cb207d478e09d80fb022547867d786fca3bf008405651dd8042044a8edc33923b3179c27651d788ca45228eac3f30779474e1f980eb085e12a28e8c211058d45a60759168a1db43b416a51cf9fea0b1a591c5591645150659585409f8b11347e251cd80f201dc2e951cb8ede416419a469f8d3e135a8e4c5eb0bde0b2a8e3c7270ebd16de30985b6a38b1cb43af51c3881611ea8e0c231042146fe0ed81f6a37b03a47ea51bb855e3b62605cc0b062e2f328dcc25d067d46de0a08112a36b16f411c85b6a36718641504eb59d863ad418b8d8aa363056487d51af81de03c41cb4ec5984e3b141348f08a35b038442751ab8bea13d28d4c5f509f9469e25584ee923f046c6f14905920a247a8d2c02703f5468e25d843909714446854850722211c963928012a09b167c82651a1836a322a8cfc63f08a5467617386a2a337046c6c1413f827e0482482c9230d06246c482867f124146660438342a32f0ea42d35195823636d28c6c0d505aa02848c4d0690de5247639f8782922f08e40ff49058a52402433a85f90c2e183c1a48905123a464448b81e5096e24748c483a90b5a12e43c281030e060bf41738918a313462448d918d123a194c32b8921122e464e294919186da19d28c7c3f5077946368c689210c1e4624804891aa31b247c33f8922a3134624491518b848e0cca8c4c683123d461e0ed820ea08f124c8234f9b8c323e6a8c2c405081e0ef27cfc3851f3d460e36781bea30316cc25d510b8c26442a5bac18d16e91c2e7c9820b0f221c2c18f517f893e12a4072847ea2fb0bcc0f3517b810a037c7ea80ad2292030488ec4010c6644727f3c0271fcd45e60ad90f30181111e07a8108887f111c2f6843ea2ef10ec21485f6a2eb09741a2516387b60e7c0839163075516e630985b8a2e700bc06b868ea2e317bc2fa8442a2df0fdc254447d873e0eaa23bc47708f945b602280411bad45ae07884a8a2d310cc254516787e20f52867c405219d)) (q (ReplayFast.packedGroup 6 0x4cc0b88106a2b704e426f515781d20f328a9c0e3109d45462f985f508fd1a9635281cea15703ac219914c9b6f42ac6db83e51b7942ae8558db907be36f2895c5eb0be60a6a085d15b02153ef611e8fbca1b7025404985f6a1af03c411e82e4a1570e841ec83d29f3303bc2544f7781d64842782c02b03f13bfe07884a2894303942504ef782ae00b275cc60907fa141c20d48d3827a234a736c2eb063e1c141994b31a2a20eaa4bbc5e70bc21d2482b84530c7e1702394c0e31f191b4685d82e721b50b361668b290a9e2d1a166c5550a962cc2162c2cd0be60b1235cccd50996333a2dfc5bf1f3d1abe1af8fa48b7f1b443e78fbe802f005c21e41c18b7e070234cc0e1216916fe36787cc8ae3009401484dd82b613ea213c0e7079b021c7ea43cb9862061c69d43af8cfe25da151ccd51efa11347bb40178c323f5421f40038726000c03d80730036005c7e0421f8196303a079c6111f3102de359810880c30764106400b886a02b2003c39f07b60eaa001c397000e0504001920f01fa383407d8da101c206a465340039e0a01d400380fb1b4203f4706802100063c040d681a92471000e00380fb1b420f6403a800b1e0603f47068021004e132c0798eff07ea3c2c0308003016e1cc40d48ca70546030c22483cc816f03ec6d0812d07b202da030c00700163c0c0798eff07ea3c2c07d8da1099604b41ec80750082087c01080610eb245cc60792331e0e15e426e40f381f6368426583d900ea00841cf80f30e62489c1e340f3806a03ec6d0812d016f010410f868f22e6485a005c007028203ec6d0801b002e03bc9188f0500fa3bfc1ec83f707de3c2c78084cb073e0184394800a80c3009c39883ca8017001c01383ad0b46169475c810f03f5001e10f80f30042006c00b8d190062018478590ab1e0a0fac05b80ff1c1a109c003813d00163c0c077923100fa3bfc1f78f01008a435c8f8841302da488a005c007084e02dc07f8e0d00c23c2c78283eb21563464018821f01e60084013800b245605b40b88075181e3c1c916917b2466104c6538eff007e40fc34c86b30e560ebc084400b816e001c09e842700c23c2c78283eb2156346410f80f30042006c00b91f1020e011401f800500161acc7808ca70d4e1cb4070807d07da3bfc90f922e800f109c05b80ff1c1a01847858f0507d642ac68c821f1cda05942b88f030b0e001a2b8cd19016e03fc7068e6d02ca109c0308f0b1e0a0fac855821f01e612ec1f991f10052011401f8f0122ae329a213c5711e02032405b80611e163c141f590ab1a3203cc00d8017084e01f4915813d1cda036c06680d307c23c0c6538c0f098e475c7844427884e4874781442780f215c478080b701fe38340308f0b1e0a0fac8558d190042009c1f98eff073e16fc60784270e621abc1e5c2a307951abe0108d1921563c140308f0b07d602dc07f8e0d0ae23c041cf85bf181e03242638f0923ae329c0668e6d0b2207522dfc0c90196454c65386af01861cc42248465078e131c7844571816e03fc70690ab1a3203cc2b8810722a648ac607917b07de47ba2b8c0c9016e01847858f0507d642ac00d801700521adc3b185bf1dfe0fb403e813d1cda15c426f45bf819202dc07f8e0d00c23c2c78283eb1a3200a42df8e6d249203347818ca70d5b0fbc8ab45bf8d6e1d8c01480b70d5a3c240648f05215604f490783ef1e0615b483a40b780c23c2c78283eb2156346410f80f30052368402080b723e216fc26484cb1e123c04356d1f907de3c0c06b80d1181e329c23791488b7f0fac1f0d1c5020d0a8e2df9220816f368402080611e163c141f590ab1a3200c410f8027240a3c0426591d31cda02dc77f82a30192039c07080ef07c21a3c6078ca71e061ab4398844d01760f3415285bf247902de78284cb00c23c2c1f590ab1a320e7c05b8eb90b4a136e1d6872b0eb6136a151cd1900421ae478183f32422303c0c382a31e0d1ae60308f0b1e0a42ac68c80211dee01e48958c0f24661ae4783512b80c23c2c782804107d642ac68c8031043e035c8954ef787d6087c77b51d39e163c141f591d2a40b3684010920500ea0fbc1f68f031dfe489490e8f051a3201040308f0b07d642ac018821f004e40fc34c86b30e56111c1d7c3af05da168c2d281fb1d713bde02080311dee48d47364ef781b63bda91ac0410062487434f856903a9487606b921781a2485a8e9c031043e00840b2817902fa474c7068c0f1e0e3c0c91a8ef78b0e1a7a35cc0611e163c141f590ab1a3203cc00d8027030e303c01b84db0eb21ae408e82111ded48166d08029240a3c248ff8ca7036a3bf2902c1b91df947e61e7845f23fe47be78180d1194d474e0bc817d181e3c1c07591eea347119407280c2a157493c68c40619a32493c0304ef7827a051485540619e0a3bdc0798d19020e1adc3b1802900c2137c1ef923b1e0101868fc8eff00c2492c77b8d19043e03cc2b491a3240a474c78151a3a34601828fccd191dee03cc08386b300c2492c10f91f92347032401091a30159458e179832880c334649278c0f1dee3464079801b002e041c8b180c900c2034c06b80cb1cda3c0c65383f700fa3c1409e923f243a3c0291fcda10d6e1d8c91f521d8042486623080c2a2c73bdc0798d192496087c01491f107b23c141ef91629def346490e922b1b42) (ReplayFast.packedGroup 6 0x1c408952e78cc2434425590f088970f7c2254f8584b23e12171c4ab0a8e0b8a972c3e507ce3ae2971c3fd029e143c97187370e821d9436384eb0aee063a971c3fd029e143c97184eb0ede1b1c82c818f0efa162c2ed92dca5c7053c28785770ae6063c96e86bd0bb63ebc3be52e18a1e053c1fe92dd09d615d40c7512f8a1244ba25ec3a9020612f296fc3fd0f25493e0bc924ea457097491545a98c0e16a2368c6550da14b761fe8501083d4b6e1a683511349426e84d8eaf1a1e061c600431985d60c6484352d98c8a09da7e3c1cd0296150c3cc871b1f8d4b5e1a589f2a02b01e480a49cd813e273296ac6971f2d405603884a28d2b0bac1bb9014856b1a5415a503986ee40e2843c2eb210d4b4e1258332a5a30e841de51279702409c89349c98bfe27228c4d18905a9465e2e391968e5b1cb43ba5127a24e13ba666c40b19994b3e967818b03062fe2967ce9702fe30ba966c11b16894b2e0e9839693434b2c4d0834d12214b2e1a5835112594b26319911ea58f155c5a252c5a0b21f3c39086930956152433e85df09dd4b0e0a7923f8a1248fa960c5490cf94afe316854d0cf94af631685530cf92826504872085170d344fe427d84fa0a2c2fb52bba0ae3e4a95ccd07030634aa95bc35d25654ad605c8559198d4ace12182d304ed41561259054a467090c1698274a0730bac330815524ba48cc81c50558666415433652b180e20b92957c15706814ab60a281d485370b6c14d431984161c748388318a557009c0ad52a98f3241ac7c952a7858a08cc12b51d99fa20b1a81cd1d90675408608d854b029a40e481084e89f7708cc10947b98bce178c7dd87b8a4bb0ddc175815524b919361a882470c021932952c5fb05a616a4951d08504e54a86043922ca53f0fbc254529d83ca16a43c0c78105f94786174824703ca0ce48f082fca3cf479c0c850dba1b6056a94dcfaf0ef54a660d28cbaa52f17cc14f521da42e487427a45c58c4e17128fdc22f23f54a5607080c2a52708bc172529196222ccc2428b7aa43f02c4910808b09f504ee09d921e964739bc6d1819d195114962ab8b4086e314941b840a58aae2c8a040c081019602925a7c14b169d4a3e19e85f6a51b33146e5819d1d2d11062008440a51706145ee528981c23e32741cbf71d0a105c7415287985a3a540bc8d36a50b1014221528387d61a7a326c64d06714a0620584f8a4ff05540a58972a4fb1844220527b82da2ffa93cc63308f5440e8818986a4ef06a466b527580f6083a939c3fd083d49c60c882fd0dfe1b02937c07123bd49b6205855b09f149ae80b8f92a4c710149315269a0ae4132933c14906714996319840b0bed476e3b28faf23b5498e249855b24c318cc23a525f8eca13b2919c71d09da178c3d4429b84a248cc7e8829aa4bb198c3b4876f0f5241642f2833a8eaf0f143ab904ca4b70094014815aa4b31004221464d8c9a1e4a13bc09f0c1a09da92bc3fb0841495668d8e0f02da30426bdcd2f184a05e47444c8f991e06dc6bd52539afe06dc6495251991635dc0db8e8aa49f06140c38e88a49b32546c081b71d5d47be8f78dc1034a317a8f7c1a1033a32fa62ecc5d1cfe35d40db8c8898bb47bc6d981a518b9492e66d8d0f036e3132924c25506ca0d12923c1a518b546a68d48344a48b347c709816d1829490e05c8caca47f0ff427646ab8d5602ea8fbd20b01590a868fb8087054148f608d8b56a13f03a40595025a47a48fc0be909e8ea70094812406780ce1d4c246509fa47e05c46f65097a13e425c0be8181176d48fe677816b1a0548f67398d1f02ca384a693cd271c3a05b460e523981d60f3291ac2c7058a18cc85a4fd98be617d47ec5233853e484c1625231967a2db42a38b54996f0b1c65b82cea45f0094061522ba41e0d1a913c0c3058948968d483469a7b16f48da81f68bd30ff42f4879320b21dac69e44e789ce1f1a911c69309d5488604380b0a43f03ec08f521d882200b290bc40f09e93f3624e8fcca4232e0419d51e9a41e45d28d9c66323d1070631785590172070433e51478c3246cc8a3829ea41f008c013815ca15f0ff428390ae980b027c1ab8c04a33302c40449198a41317247c9520785d20d3480a518b85d20d2c8c551f3827248227ebc59f1fad00061ef800096630f9459843e182660f823abc54f0ead3e8e1fe8fa289ab0f7c26a45bf8aae16fa7cfc5571f3d441628591048e471544391515b87d6456a469c04911a509ee06a827a8ae3103c2b84219843247ca8fdc0e323f548160968446a2fb088c8be42158a6208524a7c503129d44362a8910ca2330d8488c47c581ba1f12859c465216545ce11c9172a3f3043c25d51f187ea481a8f5c2330421436610c90d88107059c041504d8c52413205dc0cb017545160689144a28703748a151138ab2444a3ccc6630f311e1e01c8786a38f037c8e3447d810a11f28c3c22d230d319606f91ea8f370fb4632403b80761e6a8f7c19d034232e222ac54f08a9136e0a784ea89b3094416344a5894a19f226ac12d073e132c26d406589aa019426c51d781d602ca22fc3ef08be0f528e3c08522921cd631980c08e4f18cc427444b898e15b422591c709ad112e263844b078d000602284cb0e6a1c9c00086bb0239024612d82c30121474e0728465216947163198478a2e716cc0fd410781ee)))) (q (q (q (ReplayFast.packedGroup 6 0x3774129888280ab02443098619007e31b48b692d11ba201548aa8ddc80ab45b40218d9f0122184c0298de70c3201445ed8253082e220a028c005012200fc63680431b3e45b463284611bba014430c82950c2636440298de704a6084c474405384660fc42e94051807e11f4636404f87de0fb46ee84171ba1002607e8ad4800b00fc63680431b3e0aec04885ef1fa20f44002829901be0214655400587a2098c0218d9f007e31b46e682bb1b4e0a94048800500aa0a5c5ed800908d2360c0cc8d6b231a02349b4836102b500261e88091052e2f6c30b861904c6010c6cf8fd11b2200fc63682bb1b4e0a942f6804f000a0144029805700aa15a42388d8306d60e2c16a8009231a36cc37982f320d233a413d81410a1e1d546f184fd0a5d11c62b483d101220a5c5ed861904c6010c6cf8fd11b2200fc63682bb1b4e0a94027800500a2014c02b805500124634176816702f235ac674875500f201c46f084a90b0e3772234c3d104c6010c6cf8fd11b2200fc63682bb1b4e0a94027805100a6015c02a836b07160b540048db30dea0bcc3ae8ce90282044c01391eb1bce456c6f043d18086367c7e88d91007e31b415d8da707a209a423e8bda87a337343ff83851035084e2d28dd1018b0fb49684091807e31b40218d9f22da024403a80c505820b0c05e83d10bed031604880730086084c6cf4091807e31b40218d9f22da024406284711f19094e12986431b4d03160628025004649d41e74091807e31b40218d9f22da0b0404884690185094e01f8c6d0086367c8b680e3045e0aec172936d04a647ea9b6c0431b3e00fc63682bb045e038c172916d0c3218fc6ee936b87de118425151fb88d247ea8f2c02f007e47921f4c64307d2401a9b4c17902ce33a407e8d6aa3bb01cc03b91dd1fa94d9e341894685030a0454a536582820752598c4cb16610cee175833aa6c708fc822536185da47ca9afc4cb09ad4a7632b929ca0c70f9c246906309ad4d7611f8feea6b70d84869535988c21e6a9abc67f154d4d5609e81d4a69716449a553538996255a2a0c13300cd14f629e8540a6a304f4828534f81de129a55fcb0b02aa2afa9a6c21d23e54d2e0a09312929f039c0ea45018cd625e2193c94f064e14142848b10864f253c4bc850112a508360958313064e0832219c43323ad25364b8850d12994d26287851116154d1e4e8809f15fd4d1607392ac8dab1b543ae84dea687037432282d6864f1b743868326a1b309bc86c420d843a0c4c1065341808e012c167533f8d0a2aa299ec5fd0c062e0a861c1550a72140c861533ba5ae29e4524835512614b5e96b835b069a2bd296bc98d069e252a83bd07715ea4b5c53c5339a66a245299bc4cb0d3d23de42b88f7041620b28efd0e90a4e477a99ad33515ea0d744a5533586a60d444c6529b8b524a6c8c54015802a3f5283bd07706b20d4c5244ee987fe3ba2999c6a501454a9630f862316712aee27f8abaa2b301d48ac424384864a927bdd3330b1616247bd53339d56161475246e18dc21baa90ec15f02b6008c90e5331a09a15c27bccf7f19ae11347bc532f892611da977c3c50ae107a630592ee801f04c4194870f0d621b5c084800f03d14cae995932f0aae15145a4532fa6563ee4996c5570ab22c92995cb550a7e15545be8fb916794ca604f8b1ca64f146c27b532585b60a72823c619208d4c8e15f8f8c83830e1c0e053219e8230bc0c28d3894130d4404f8a091f0d3fce1138ff28e371c6c0df4f8786a23e1a546c3fd151908ee11d82e4a63f05e461050fb8182213c87d531d832e331a893d13d07310cee2a484ab258a449c19d87c72637178433e523f8f6a1d9491f5279880249e28f3d1e706714c662ab867ca62f171c8264e6d823639b298acf9525793ba62a784ea8847092c774441d8846176420e531381de0752988d187041e08c4183530f84ba0d1a986d20b01554c2e60d81671cf143d607682e494ff29fc87a5309979e368c983c2691b194c1665d8e81033a36d28cfc7651f1613ac2ef867ca02718a480943b3876634f23cbc5130c1242ea1b7c36f0ce91d1631483c50b3e1a843cb90170e8a467c826453b965614ea0f3cc93036a35fa004c22105aa1bd436c869d0012079a277c4ab02aa13ba95dd2bb0ed54c0e202851d08794c062fa843ca5ff3ffc15852fd9f7e3c1e89a8a0a9dd30dec19b4cbd9e0e32f41558ee8a5f713f42c784fa84cb179c13252f981d24532977c2430f2d49a628583551f95486e39e86c28db71b6c3894f2f8b92413261cc54b21512bbe934876a95db102c27e4aeb86be0d02252c549094a1e82132c26508412b7e0468f2e95ab02340ad4acb88c617da55dc3a9096d15c6577857125f22b7a2b8c57115da4bec577494587ee486a2b8c52921622aec2b88c3915aa2bbc2a88ad5128a057c284814d1ca526f628492fc8ae314c48048617137a42c455d85f915d614a42b8855b15962b542559191128a057c04f8509029a3e8c5f5864525dd15c68048529219242c42f691910ace15c427d84b90eaa01e426252fd8c1a027c7d152fb8cfe2baa97cc68315d50ade11781df056e083a97bc287237d4bd61469156a5e70ff4306809f083e0f8c89752f182821d52977c0b10166488484f913f004201c40899024a5d34ba41e652ed85a209c27dac09f0c1a3ed2975c02125d3) (ReplayFast.packedGroup 6 0x3e5c37186df0e5e3ebc3ca83fb0c921af61b48617107d192641d889705d2499c9364617806600d42e485aa8bb720bc432886706d217243bd87331f72413442d4241a13a23c412088bf0fda23d42ed88d50a3e19d433888ef0bda185c3108811211214c47db83630ae1176e47a868311dd13b6244841c8483427447882410fda1424858887e848309043f64369806600d432b85ac84834274478824106920e9447788f50d062352120c02f006209042ed85d906d215c40a781910d7a1d947d784ed0c9e0ce21b4c24106d2204484e88f10c0e42e44724369848217e484e836911e10d9e3258649005e00c40a7819123b61af2120c6ed0c924274478802f006a30d443f83fd08421cdc3a087650dd213b496181490ae2090441e865711ca183c80488d521a222aa120d09d11e200cc1b3924910220d141208f96986b427485888f08ddb4274478802f006600d401891cb03221b0c3d6873d0b5a44bc472887f214614b41dd80f3186a34fc71f83050eaa01c437651cb8292053c2b8909d11e20d8c1a0510f805e00d492b509da13a23ba86ac033006a194c2d650cd805e00cc919509d8cfe23d282ac32711be2d72810c12d0266339a01cc03924393f3601c8fcc91a700e44694fbd80723ef280fc03921a93fb601c909c85c300e4170440980721022203c039080d3fa601c8fe89fbb00e47ee402d807200b203ec03900f93f6631784a49eff082c7bf4fcb8ca63fb27bfd013203e4af27bcc12d099611348314a7f86b629fa77bc14f24d11ebe07e87ae9da30e04887408381a6020a109c6570425375e1238fca996f0ba482a420d843a08320f4c65d03d114ee2b4853a84cb176c132425d8c0e4a72049c09304b932be2428cae80ab091c02a48df8a0a4d223abc6290ead18c62a5863091a31424979431986ea0c6207bc0f7239510360729218812f103404b40578576015a002c0410009050e0a1865a8c9b198c32646d18cba1b42445c4ab204121a62f78fd8904b0e1c95a4001825a000240ec30525ed1ebe0a0875521e6056a33bc235072518561ae83591261108e1aa8694809f011c026804f08ee14c424186150ac2102c8e2881d11b220945ba83870f5e1f1c5c0868111f619dc1a487f308460d8c43444238296108a40ec04f0c2a013402384770ac2120c40e900b109b19fc46f481d8d061852405c19718d5185647f88e309ba011c026804f090619c226ec6851205120e2f585ed08f1013e034804b003201b426e88e31142013c44584830c2a240c47f86710bd617bc30b880b196e0b92405c04b008e17ac2f786170592207441682d32485185626e88e30d0a23fa027c4dd1142238c2a1804f080a13ec30a89031016159477b461580d2006c00c861506e22134942480b91c614443fd44dd90161a04341804f11f6006c00c86710cea17b41b184dc90f7068c0da8d7c909b4bd4376815b109a3f5241cc4052199202e02788950aca156403580691dee202c0ea836e90171564023880b19a6433c43d841923da2e9a405c04d009206742b1cdd7089a377229ac1a3033e31b21b7c04d008e3a9c64b844d1d41013e035806903aa158c29a804f0a6a01ac034801d00da01bc7bc88951efe237c1b7919121923b4440581f9107223440f28ed29eff19fc46c4ed180d601a4026801d008e01b4037836f2322432440581f9107223440f28ed1089a327a7bcc04700923de47bf858b249914d647188cd114214d477b8f798b0615fc7534ef7809a011c7bc425d8072097477b51e188e611ac2fb51cb82de0412394d02308e61ca28cdc08524593f0601c8fc0928b00e44a2518d82620bcc191406184420aa403043db873e0f6c1d6468f805e032c347507f810e13c40ae44538b8241fc2294f619ec233142268f66995f0fec3118452994b0ab41558eee8d4b32bc65282a9198914362868b7f0a1e2632286c50d0a2625ea1d5c2db223e0b147e8912a84b70d94183422587ca0eaa05fc0330449020e0b386a50105025e12d80bf012d45b62e48570a2ab09641634f5d9ece30bc20b8f5ca26744fc84f8396a0d73e4c8359086a0ab19541a79054a15f068c0da8d72a0df41643e08796a0d305e40b28be08bd319842f44fcb86a2079496a918a9f1f346c60881791cdd3e361798c1a9bcf0b9c4074c659e8637040d58e2c97fb084416248838a3613ea40dc5492221205604f82471f1d203e2ce906e807b07946024039807a00e425d480584da3afa3ffcd0b17fa05b46fb46f38c1242ba2d8c1b10352360a2d2cc97035a3162238c15507fa3f2a234cdf3226635e21e8c53f233509ee8e584e884a7343493d8df884270d5c0a791e081bf2ed4682816719e502462ce87950dbe09ca02ac5a906964a8a029c04b008e17d42f882ce80a3155c2ac888e809f15442ac8892800b010c01f916d1b3e31b4048800500a22f6c02a804f0c2200ec0298d911bce015c6d38269102a203c12985a51bba10b46e8405781c64a4a027c03f18da45b40278ddd01ca4daa027c04f1bce094c02b404f809e01540288bdb000a024401f8c6d0086367c11985af0b6237446c88417100a09a46d380e305c9015e02a805117b62054441809f0fe1013e02a805117b6010c6cf916d0076014c6c88de704a623a444185a5009e4b446e8405580a22f6c04880431b3e45b430c861300a6379c02a83ef009e)) (q (ReplayFast.packedGroup 6 0xd9e01a88371f22233a13ac035005e0da202dc85910c6219c02d886484270d2401a802f0a46084c42f88590fc2200443183fd0c1a44bc39b87650f3e2172109c02f006a00c413a8213106a20c43fe814f0c1a064490d912e84eb00bc01980350fd21f8c3ee83fd0c1a091c13c90290841084e174802f006600c410982751011084e0178033006a00c410986c11f6a06440a788788427091c174803300621bfc17e8367117621e47cb86e70e7e115c109405b80b6247422bc02f006a13b21b4c58b08390a86304850683eb07d47cd82550c260a84924431587e60bee07584a283e307c48c242d7810e056a164c3f3094509d60a7836724e1084e017803511021fbc460860d225d016e2fd861680b30904109805900b6240202ec5570236133c2d5405b8482084c02c831511d622c4313805d00b6196a02ec8b10b8e173c2e888f900ba214431387db005e00cc1c285ab0f961b9482b87b1209a3e4c100889b104e0b240e8839905a20b6c40b860104e209d41a490d3048e21aa164c63300fa407c24c80bd059217d47eb405d8c4e016e190832b108221441738385023641cc2d54059862a016447e824100ba23b445a85fd10aa016c862865b11120bec380873d0e920b5c44f83c50aaa32ba02dc05b05ce20ac42183810416442c40c90cd0dc21e7202ec8fd11da017444f85c704820da482688b486d31e3c3a588b5078a1d5c2aa88c9195e4384444405d8b8e17f4120861f00ba20ac16b885524d61cea02ec05d0f121ce416b405d80ba1cdc16b42fb806600c4190832b1086195417d405d8c6609047d7805d0dce1cfc16bcfb920622324283888880bb170c42a820100ba21b421187f680bb00bc019825921a64494163834925da206202dc2e705d60da202cc05b00b2017433f8fb91181016e02d854908ad016e02c805b00bb19fc44c405b862a016c7dc903108ae147c22c8609215240142834059862a016402dc67f11cd016633f824108ae01642e38849209a405c3e4911280b319fc1208457062a212402c8813221620fc32a82e7006600c41c292bd0f921bfc17d83210cb5016633f852b10460f14313805900ba016c01780330d7a0e1495e87cb0dca415c13885c105ae17343bb86fa8b5b195440d452b87063dfa22bc67f11590c5622b860504820c5486a87830e7e141c29588a31f72223488785130fcd14ae30290d50f061cfc3bd8733048214ac8878f2f0a261fba295c60521aa1e0c39f85070a56211c7dc88448a57181486a878304821cfc283877b1f1600bc01a852b1122227c31385ad07f2108428987e48b5b42242988fbe8b57155c7df452b8c0a43543c1873f0a0e3ee4464860521aa1e0c39f85070a3f19fc4604507805e00d41fe850708410c563028213006600d4428851f0cae2104195865b116224042e386270b561dec3c28f8b0e661c0c82685c31f26226c4138fb9062a4b04462451f8c0a00d401985ad0f0a1c0c28f877b0e663e2c32d85c71f26209c48086270eda1ec44588315078a19f444d85491f72231228fc03300620c8419585db1081115e120821308ae221c428851f120223e42e485fb0c2e1dec399876d077e3f943c287031f16189c18a867d116215241e288c524c6226a18ac03300620c541bc830f10d643cc420865705f5147e48088b1104e1ecc3e5905710a2482447c445788ae147c301865321aa1dec29386df0f0a1c0c399852b104619fc41546df876a12da295c033006214ac32d8321065617143eb87d90bb70b9c17d45c5865e0cb47f68fcd0b3514ae12085c71f26212433f88548a3f115c40f860321aa1dec7c5824111121ecc43a445788ae222422cc67f1101115e30190d50e5e1eec3c286e90ef6090428f85c911fa115c460852b0e823f2a22bc5db0e861ccc12084590a56115a22cc51d0e6609041df8ff70b8a080422c88990ab6124c88e927908fa10fa22cc44907aa0f5c03a8025244d115e456851d0c4e15a402c805d00b600bc01992631132404c1e2855304020b1405a845908ae179c240849104f21d4440986f90c320b649428f0105263af228fc60321aa1dec39986df11fa187c28f8781119222d479785c1113e0efc931451f8a3e1fda3c0c60321aa1cbc3dd8fcb0a161fda36fc60321aa1cbc3dd877b0e6619fc3b683bf0a563f2c36f88c10e83142c3f746dfa4c622b482688988a5719ac3f790bb06aa14aa35ec35906a614aa2edc02f00660b4416d881304ea09c412383590a57219c879883e8a3f0d6c1aa8369908643cc43642138a3e084c1b490b711790da61098369162e167c2949009074a40dc86485f90692219440688e70fd6091c30f85e886d314ac85b887c84272c5c29582130c0a181c40142138a3e2c5c017803504260da43ee8809225e1cec39791930d790da6109851f00620e941a4836d06c6176c1b4883510be0ba43a088c086d300cc01a85091f6a1cbc1b485ad06ce20ba2edc5a30dd9084e28f8b170a561f8c43c8803074a00c41b683631062084c42c451f962e14ac018851f2192464433886750bf20d241b186490bb62164418887d0dbe2202324c03300621ff440688010cae0ba43c083688bb700c437687950c92176c42188fd0dbe23b23cac03110ba22a441986df11591d062e4825c8ddb00c43f787e10fbe1fac36fc5c905d20972324c6270cbe167c01985db048e) (ReplayFast.packedGroup 6 0x18e43138982899f091c1fe84cf013e183413b841f0c8a2dc2267c97d0d0625d219bc67509fe00f422c873307fa133c2f48537066e2c5c1d2890d0d06244219bc14f069a488c19b45378a9214dc58b83a513a117a62678b17137e0e9439d44cf962e270c58b86770f3a00f43d98915029e388222cc7330f3a2c5c22c899b1f52265c4d283fd0f3a00f458b83a5133a241c1b485370d26133a22cc79d08b2298c1d2877d14c11166399879d007a19cc2fc867509fe3f0c58b83a50d421d042f48a6f126212241fe809f083e1cdc7d78459149117a6310868314d224ac2f48a428e8329144968a6b13422052350c6770d4219ca399c6770f3a00f48518741074a063439987d71f5228f23ebc929029e0d44710479f83fe245c196865a8e831e7401e90a30e82292a3bec68314cd1d061d2818c8e671e7401e90a3162e06344cc469781c60e5a345c18502fe343a22bcd3b1e8630c40c284568cef19cc2f78657867e057a31bc499092e01f2292c5510a4909be762863704ce09bc60b4637900a302222bcd3b1e863b3422b87d68c0f15442ac89588c0b18145fc8e81030a341a302c60702f61812106c58b0b123df2048cd831cd2083473f403d8cee00f402ac32b060d00f61d28055007a02443418a3506f23ea452140919f521f7a01ec0550cf219d429183a51f862c5c048803d06f218dc3418a9d135e2aac2f489388c6f2a6c49b8aa3135617a62ce85e8807b024402a83a50cee428c58b91331f863ea43a0868315ba250401e89b886630e0c482409180aa0e94851873280ab19d429183a506620b447e190a3162e3ea43f080550d162b045868a8b162a25540a7879f048e09cc34b877c80ab2c5c851867306620e9433a85231f521f841688677226617e47e18055067227744e189e50b3a195c17492e713ad01563f187db12961f644c589810cc6015412383fd0c6e02423f1c357180a027c0f28b7315d22d8c9718aae8fc329bc52889311492299c4d28a3b25b6027c97147df948a0de451b47418e822b9a3eecc271a6205e4745478186fe1e0239cc3850e711f6e4a5879f12291f664b9893f06f224d23ebc2f7120d1ece96d89148f3f0d2c1a8893106f224923a0c947137e291401e8abc8d8301d403d82e486630e4c197874106620e5c3398fa902be1edc360474186620e4c19783970ce617bc1a183a50d811cee34189b88d83075407091c90e761d0a29dc9b7029a2422198c3a5066111fe23f86450c82393223fce110c7e385a198c6750a46428c1c983970cee2c5c33985eb0bda0cc42b0847f01c24ab223fc47b08fe46bc94f433187260e5c899853b0aba4ab419880e106f6472436087411d8919de7e18b170f3a07fc19686768f3b0cac1c9839501da0c240a0919303a917a61a885e88f2b08141c283770f1f3ea457947818f022aa23c4c5450a7e14e45a3478186ee2b923bbc5ef0bd64d0236fc385070e27d2360c6c10dbd1d461bd838715051d0e509838514011d063a08377070a284a3a0c9f5131e0d2c500473b86f60e0439cc20515061a0c53e47338e8214ce0c683790a662a1a345cb170e722c5c4d48379139506360c687c70d162c5c5c0918b240e242a345c7431f522b043418ab88a671a0c542418d831a1cec174818d1632063458e87330d1606343a5834b162a14cc582474b8b924a6a299c60f219213fc4aa900b161a053c29984ab04f51a2e589818d831a2c3c310931915fd06363458683161214dc0c6468b8d061a2c298818c8e831d0434187439f522af23a0cfa915711cee7d48ac08e672c5c39989c48e733ea44da4733962e271c34189ca8c1b1a4c362860c8e4b150c29f8b28814b1514052453b965614ea381c1791f1a301a37dce791cb60bcc68346ed8dda16242c58f648ddb3a542c28e928dcf04c409c8d4e8a7b35ac0ce8c828a7714f429d8b5e8c1b027c30692e08bd3091c30685e88dc72a0c1738a488dc30e1c4fb46df93660dd44ca46c186fa0de44c746bd8b5242147cb46a18bde0d0a338cec31e460bcc6954607a63e34aa19cc9ad13d6279c31086830cfe277c4f483850672155c4e94339921e27ac33e87c7170240dc4dd9193240e267a13ccb730b8e3ea458b8ae513ca091c174834b0c0e07942d4825d0ef61e147d786e9067209e40b6897a87f33ea4572834b05d2091c30f859f0c020fe44bd872f0bd22d7c29190c916e619262e485a887f3198c38e86a106720fe41fe814916be148c27d4617a2d601bc2ed8fbd22d60ee487746059a0e05fc5db43ad8e4a0eb22edc079205517363428a768a3f0dd465b42ff85fe07da283c13d1fce49d403e410581ea0412005d20b001513b601780d5207d136e09683df26bd124632280dd0921133e28284da885317b42f88429241648b21f4c22907d112861f7846109410cde0a7833688b3053c7c34457986209bc76643378f9a1c8419b44038d022d4a1b4c5370f9a1a0c0c6c18d06cb189c33e4337a6360cda0fac36503e90d9e30686e50e7a027c7d942758cc24b7a120c403074d084e089802703ed016e02c805b0481064e017803123cd016e02d819311b623e434189008327064c470868511f9064e340867f11ad016e1a4802f006600c458b836d06c642c41098671219217b42fc86490dda016c12382790dc61b9c39786c50e7e06440c98149029e0d9c13a84fb10f1))) (q (q (ReplayFast.packedGroup 6 0x304a3c7c78f190e032c5f940cd819a1f6c3ec47d78fae32423edc0d701a22e623eccbfb01963242066c0d301b603345d147d790f63a4a3d9c19d034232c23d2d145228632b23cece710c7e39da39bcd210c7e3472374c7370dd231221f5c3eb09bd1e566438d73036e39d23c7c0d3019a2e723c4c5af0c351cee097873a821704c40854785a2120b523c1c0cf19210fb602683ed00f91df663e819d1ac91d2e6f2819f1ee51d162c3805a8e83033c06a8b988e7f06940ce8ce88e7704cc0938d7e8e7304a409b8ce48e6f06740d18ce28e67067c6374707833a068c6e746e9833e3142360c2a9055a313a35ec645187d1a863228d4a8cef0bc417b8ec08ce7088c8b1422f857608bc107466f81be05fc3d2464d991637c40d48d768c7b05bc0b98bac81bf422c06f46399ac237cc0ce8c7a8c2f185c0d781990356316230bc469032e065463045378b4a14dc0ca819b18d9169630b85370b49185e6388d55036e37ea18cc64504d20c62307c00f129118361d8802c8bf3148441c45e986ee24f219dc1550675179e0a280ef128913a6255854b09d116f612886130bed16ce1f9916a85070a0c0eec1dd03ed16c61cf92148747008406042bd8b663c148f8427d81c247fc237922e8077076c15e804b07ea16cc01d827d080e0e8a2d4c42701fa05043aa8ab105ad0f8626580f507c10c6618c89be8a6f065c2d8452380ee4ac2267cc751bda06746ad4459890a26f21fcd2071f2a4c6218cc993135e0c644f6436d99ea37cc0bc8be6832725dc3a240919d2e34e40b28e38807b0dd449e400f807a0db48588091216e14a40c9800f0cb612e41c590e90b3600a48ea4091807a0db404885231f620d8c32d800f096d0d8e3c684b884f326ac08d89d084e704548488195033a32020c6c14f04f5024601e836302be42c42b084890122063471d84cf1b9a44f413c8e98831b122404890b1031a158401e836302be2c5c71d84cf04e61a0c1b4d27f15b605344a54273840a046c4ea8acd04e6259213cc1210bb60832048c03d01220cbc1c4838b0cb204842448561007a0d8c0af82790f2a06ac72b86411c2909e62448561007a0d8c0af8d6b0332360a048c0910cb5076617482eb1475024601e836d001e2c5c048827922b22c5c01e836d001e02440ec82798c1e34f401391b709750766048800f032647340ea40918cb200f41b6800f032642c41b18b17073208f425d84b723c619bc0ec85bd1a7a185c7e882130046009c0eb807102c60b94152856109120fe404841d9a3c608f448b85d3239a1b041fb81130eaa0a9401382110ac2122413c8459041a39a40ec809084f312241b4827887f308341fc45339c8e162c6fb427984f229ba227ce311c6a105c5f341938a5212da007d0b1007a0db4007918f005219640c98529097247340894193801e0fd42e99053217a0e620c6c03d06da06340c9844e801f003c307900b216e1222007c659001d14960b681671a0d0fe61fc83698ac2133c71d87810e71003e00790c9096a183c80590b70b462c5c01e836d066e0d8c0af8561099e0da21fcd0b1216e113c01e836d162e29bc4f28b7907f22df2227c03d06da0d8c5268b130a662ae202dc3e709bd003e864803d216213fc02d8ff7096a183c80590b70b46113c58b836d066e0d8c2b0800e883f038c03e400f801e0e2c0af841f0b1237ec74c850f8356360a20fcf6f1ca20664756400f883e45bc077850f0a4a162476a800f1a9d1496687800f1cbd143e79a85891cfd107e22c841f1e6a161479944599da6161476a444f962e00f41b6833721620d8c8f1913d0f86196422781210b46183c86490b70bb6402c27f8ff70ac2016c2448369099e083422c841f1cbd133e2678941029a2b4a267c14b02aa25aa244c7890a4a2d342a58b5e88b3116473e85851cf511662c585891e61113e8c78029239a047a20fc6e70446003c6a28d491a9e01141ee858520ca032406b80b3177d0da667d8e1f1c0a003e11182f3001d0cde2d9891684ef09dc6228bbf02e22fb213bc2771ca6061c67d427782da05d46a8427585d61c1c86342738a1e052c0e68a088327064c52742718ed61dbc39e86e520b2107c13b863d0c9908ce025823300f900f633a85230079064e3418a50807b064c7e1803d16c63f0c0c9803d16c20e943418b58807b09cc22c81e503261ccc33b803d0ce617bc13a83571bae0d1456b827122da179c35e427584e611640c9803d12de09d47d4893e84eb1d2c4b6427383262c5c13983a513b109ce58b819313b61a0c4ee41938cee19cc2f783430325078e88b8fbe83273f0c139827515d209d413983370e660ff422c8677007a19cc2fc867509fe3f0c174834b048e462c38f87210e7a1b9434986c51302027c0a78a091f2e23443068277083e2e4c27581932366064409781e301ba113c31e88e9091d09d613983370cc21164399803d04ea0ba48c58dd70e3a203c255896884eb09cc4a5873307fa0cdc22c827304e21e3a139c33704e61164399803d0ce617e47e183a504ea2b9c4a18add013e0da4244873f25b909d61fe827506ae09c457083690d8a172a138c09f06ae079433985f90cea13fc8b685a90f061e1439f86e9083e19141384275a6ce2502139c4590e6600f433985f90cea13fc7e1834b048e462c38f87210e7a1b941d284cf0b3a375c94d827304ea) (ReplayFast.packedGroup 6 0x31d2492c9250d064d5a492d33f156d247659190af18b6067c643490fa60e2f3a485c38706fe1d0a411c1b91ac91cce41187070e651eae90587aa91fb23d4513867f145123e66a188f91c8523d634188f491f305b461b48f58d0a28ca478cb110cfe2c4a477c00f110123b65e2818719b523ae5cc8187189923a65e282691add239e5fc82691cb52396188830f1b3923861558c0c89f349b466884f891634c9c446cfb90d311eae3d58fd48fbf27941698a2889bb1f7c26e88e28c0f181c444488191021a14341898c910325ec33f897890bf15842b2840b09f5181e35081870d790b067458eaf0312343a130c2c104c1151e303896912e6151c4af4803a426411c23e46438c8639223d9c5eb0bde0b1a3a0c7410f6637ec0c18e528f6705a40bb8eae8e833a2c716816b1ea91c6638c87410f6634340b48cf88f6722c40bb8cea8e831c64440817b11191c6638c8d05116234ba38cc8811d120594715466f9f562a541a3443d8802120c21e46439c26190c72a460da2ae2132129c2530e8218345ee818719d518360ba8171175916e630687b30c8616e442f817902fa30ea2dcc60d0f66190c3378803030e2fea0f9c1f30b7117ee0188718867317ec300833891bf314c5d2816d19011e0e0b8878283bf008c0ef8caa86873eac54a834291af052c0a68ad890b703f489c403990b600e21cdc32b07351e56333866b0f2a169a420cae3069a29b241fc6a1111205c423f47b390823ac441f8d108f2b1dec7d783348f1f1ecc3ca40d981b21e3a3d9c7b3248e369a44fc8470c8a1e72423c84719ee227c6fa4847908e227c0b38bba908f211c68441dd83ba17da2dac1dd0b6a17da46ac63f0c8a3c2a467c39525ea0e6245fc52307352266007852e90fb21f47494881831222c40b88df08abf10142af47ab8c320a142fb479d910237aa31ec79d08fe22fc0b2863c8e831eac129816b03022eaa06cc0d90e8122462c581ce8f07061c0c48be48c2f185c3c148119022359463e81b51c692046408889918cd20460d781a91b8d202e81286451016204243cc87b10f23a22433c16902ca34ca3ecc18117d11af63ec86410d790c9e448832688d711ac991473790ce1e72350c7370c821a82433c82b0c82219a462c0ad052e482a460c6552221222646a88ce8efb133c46b88c1118a1df2405c80b1112342246dc28d213d235632288d49017202c40848d78c8a133a46ac63f1e41233e78d86411f0123160cb81950c8a319a460c6451181133e26788c5032e065462d48c5990e06a46b948c19afa32440d48df48c7b1cdc32186a084a718f412948119c92351c0b28ea4901705f40b58cf684e72044139880b212122fe23f879d117e05943208d4a913306ac66048658c8a383a352c8650d4a226478948bf9c2234740b28e70917b351c61d816d1c911e76754879c91771ba4302817b116b067c0d18c5e916305f40c1816b19e522b66c081b51929219e4338e3d032a373a455ce931afa06ac6fa487d985605e469a487b90f621f461281671c5522a60bb818b17b921ee0b4818310f5228e66884fc908b3f441854841908a354c0bc8c468c1b2104306818102fa2ec243fc87f114633f2440c88120d2059c5d848a382f22fba44fc16502f22fa2421c84318a5183660a81791a3d0e9e203860d074d226e12f802c864f0c9c4a6896a91330abc76d489789e214ba448c8df20aa144c2858b06911b05bc6fc488982e237d2443d1b9005920461398d6884ff0a3c13f466f90223a9231ec7ab19f2059c5de40df8cde037c31e928b19d522068348cee90ff05940b38bc090fb06040b58be4883f08f420f487b82fe2faa43ccbff02e637e243acbd902f2339a436c92b12f20d3c4a0486b9b023a5c0d58df890cf06640cf8d6c90cb3294352485f977606046a348419ce621046814017814e02a400b485d826a3fe242dc01902b5216669681651c4d21562f690ca90a317ac94b484d90aa21344288bad0316343242ac85502fe05ec0c18bbc90ab35ec0be8181176921460c4924f17fd21365fb924f1a0921266888c0302da37f2423c16d17f5110e30c8442908b05f40c08bc0908705e40be8ba49083061c5f9483f830e300a41ec6212549102620484789077008c04791d0907336a479183171dbd20de71a8f69036233021d3c3a7005920d62fe8601139120ce37d90990376420c6424831806200d40178bb8905f067c0ce8cc0905720ac0cc81951b4520ae707819f1ab5010e02180411ae1209e7378e75037235ca411cc991b0a06d474d481f99b6341c0da8c4c903720647938dc706263bb240cc8191b5a0c3c6cd481986220c5c771481786220c5c772463986220c5c73144698c7211a240ac5ef2601204e0d58df0902339cc3218eb0901f069462b480198ce21ec6e347a58082200230bc0d90f4911a6234861718e206d46aa480390063422406c30f1ae11e0e3c187a4901306540cf81a11c751e0e06e8782900b023420648039a06190c688410b84460bcc085468f8d1e1aa405d4801808a010c6cc47e380821f8a3fec7ed1b120bdc6d447ed85e20bcc6c547eb8c4a4bfa3f4c03f18d51f9e25590388fcb1f9470781b51ab51f960d781a91b4508362bb820c8fc700fc62c47e19ace067c71b47df8d06213220fc047083d18e630b86390346067c62b47db86ee28323eccc190c7e)) (q (ReplayFast.packedGroup 6 0x16241c145018b7a09448e7420d841a1402443c20d1d5a15cc75142c185823222041c0831d2a020c6fb81af19251f8663f8e37036a359a3edc1af0ea1143e0f6850e8ea3331c71d81a91b991d167298de3035624d23a0cf6f1bc206ac728472788ea1c9c23b46ad87ea08ca33ec3810ea119d6096813319c5079e3ed81e6881b103401286ac8b6716cc0cc931c8b6738ec0d18c8283db07b44048d6b034e3582021c04317f23a3c6bc8e791d26399c2d9802f01ae419a2d9ce67043a39e2280c5850ade3a9a272c1ad036635e2222c5851af90e0e2c28df4858337bc0d78e7884b7096c0cc81951b8d096e71a819f1ac907b60cc81951b9907a60cb819518bd058e87587e08107020c71b81971985020e0cc81a318fd017639f8c54802f19d400b8489152a005c2d98f9d0149005e4e88a950b66005c819874112f624dc48283831ee21d044b18979208225ac81989050c5e24dc1c1867d0f8e12ac25c813b0a6e046c02e917b1ad6360c5ed8b9109ca04dc0f48082802f274454a85b3029214047aa81ed0582005c867825a802f03f44868255219e46e42038445010e058c053802d0742005a160cf551aa20b047d2892b05e23cdc3a2893683db3abc7aa8149110e3e940f6825b956222b20f6c0fd1eaa056490b813b005a378c0f69221188a05fc4b1811b126d07b60f6832b04b5221e7578f55110e1d54038914d13b23112443cf55121a3544160897912560bc417b8f371dae08dc8dc8f7103f628d4309829a8e8b258c3a3891e8a03274454a85b3110e46e425c80fd133a021c04687c30e8a14040c581831801267681a802c888b18642229146910f274454a832702b2055c90b8886921b2ae44ce890c944f331c6e6819d1d31274654a85b313a2289c24492810149289e2d989d1152a1d041d749d982fe0eba4e8ca95097203f401c40a5814a2d342aa8b34932311242b2491ba2a60e5a456c91b133a43cc513835d13b227444f289ab115a264248dc97912f6258c4b58937121a43cc456891a933b2ae41ad835d13392a8e09d84b8946b28d45538383154625ea553c91b06b627e251ac93706b628d2513cb5d16962dfc5538a27115b0e0c7ec486d933622b4946484190da2104436835506b6290a54aca9510bd2b165fb81751be12af63aa878d117d2a5688d8a948f031e04572838514f910b62168aca875f25e41d7897a921b24ac1ac890c9573278c4bc835714d92a8e1ad8a6e952b12e43c68394950329b4537867f14d5293e1898ef4947b04b451e443581d610d48eb4a3d827235d2094c135025236ba21aca950869143e2878dfa82c703f40439239224a058a500c977072916ce2bb85b30ac1274e64f8d91033a397a1a5c949125e0d2c4894353928e26241a989108b6715fc2d98a8109f516ce33a85b293930e141bf89328b6715fc1ca85b324722204426897786561e322d9ca81072a27242bb8a4f1cd628f4440884d0f0e12dc2d98298910322044bb49c9872a0cac4e442c1858205ec6a849c99402274c4e44a0194961a0c3428a00934326844a34a9b934226fc1ab8a44950f24141c38a868b0f16042c34a87870224f2542c98d0c2a2452540c4050816127a534c34d1589298696b8a4906aa29e2527c4630ac9293631985bc949742fc4968989069e251a51ec0eb229923fe4d983771385161e87f82048b030e14102437b91fe0dea2bec5810b0e15e42be8e928fb7067c0d18c688e871f6c3a14a37825635fa504cb0502362a2a500d2d714f127d696b89308b03161c7b285811d2927b61bf83851501265e1ae8996924f0d4c1ac89268b0f3db47b385871d2d24861bf838714210a2e490828b142127ae7a089db83023a024eacd811d3e132c755457f8afe3dea2bbc9d513b615bc2bb8eaa93d3217c27b49e78b0615ec74a457f8afe160c2bd8ea293bf03f486d49d58ad627524edcf830b123aba3b3c3ff0ece4afa4eac57b0b063ab24e9c57b0b063a1a4e4cf510b123a224e3cc97036a360a43ace3b1a7605b461843a790ea3602053c0a7074d210e4218c94938b34e471c816d185d26ee288850516d526de589809f13c9226e44d8d0f180205b46fd48ff86fe23fa4dacc3d1a9205b472548e1936a238415482ad173523864708ba0936b1b040b689ad935a0aa41568c72935b31ec1558e088d831b0468b82ab18a1226e44d8cfb02ce2efa44dc17902ca2fb2080c101261e226c1a344bd9f2212f417e49a981ca129a4cfcde324ee394a4ccc1af036a35a2435c99910d5266e4cd819f033a33124cdcdcb034631aa4ccc999033e065471c49999ad206646e5498f808e013423b4977a282262a473c8e71cdd25d601192aa92db3e4c51d49598416170a47fc387141d0dee579837b1461236646c88ff0d0223ea15fccd1057d24a649486850d062cfa494cb350cfe2cca407c1b119191f9671a8c2b02da34d22d2c7e5125114f67968d4105e63b3a29bc5370b4a14f40d0880e929b05b423f494381fe44e2478c8f10d061a1458f494182fa1ba23a2d1ef24a114de0a4853686770de419d4725826e1d12339c1310ce51b8e2a2872483b30764371426184464632047c08f04c1111e0938446927f05044a74739825e1ce215ec23905790bfe11b82fe83e717440f9462984a24c92229c62908a50fa606e83e8926b372c71c81ad1ee124a66548c5b0356) (ReplayFast.packedGroup 6 0x203e61e8c3f101e37ca61fc19b034a31ea61ec5b31d3130ee9249198986f236c90988910ef92f8e90988910a6d255e2ac855712ad2ece5d98c308bd317a44a548bb8c4218b44ad42918522427a448c12124de048a138c35104e116f60a485bc8a0f038428340a981522f8a272c19b09c920ee0e388ba84af20ec12b45078096141a068c0d11ef1036e06d889087c30f7c1f043f986fe0fe214dc3610535248633f8920986b08e41834c2780de01a42544c2581fe0b5a611c12d20192e6662681851731276e4ed886c983f057c8a5833e93b74b3c4ed8c2083f30eec0fc4c1d88ca127a5dcc3e717712e4e5c98f12981f04fc1cc49df8be617bc4ef4135826a303a60cc46513512d666208b591c9d305660a8311061e2f1c6ac81671ae130566058313181a399c0b38e088ddf214414c88550dde07ea609c3e72019303e09581391afd302e6bc8bcf02ce3582603d30b1c3513ce04a84f302b930168699152972b03bc7ef44258862109494748eb9086425c0d181b511da21b2421c843172a23aa409cc05180e204c6bb4533981639e21c1c3830a65302e1898e66898b42c4262470799921c1c74d484d81be13c44264165935a05943604c099abe067463c4c07833e06646af4c059d0236d40ca8e208dc32984370828a98071af40c58888980332ec6da81a91c412ffe0d48ba0976b1e0c5da817519e51b861be892106b61b823cac6030f292fee1fa84be946f4bc41cc44c5a1921312094ca3d025228dc73e4bf781fa0b5a5f9c0ed26c92fc6232846897df16943228810929b25342c34be38c32125492c84b508812d8e28091be91ab23547a786411e051ffe3ff8b62976734ec0bc8e9884eb0de413a48d99c3634940b78f2282e334ac71081711e8120e65d988391b6a0c4c77344dd89ba23625efcfdd0cb52f761dd84ba937722ac089487f93762dec2858b5a909321fc4244bc19d963c4c1348c2e975703a45d54bb390720c441878d92975f2ebc0bf816917852ebe5e281731aa92eae14091f6974741247a048e5830e34aa40bc81711ca36c25cac18102fa2e525c9cc11030239ba005c0eb00152d867928e1d02e63072562c18b02ee2eaa52accdf1a2a0c5c6924997972634a23ffc2a9174515d611389968adb15d42b687fe8e7700fc52a47398e721cea534c17919c5295615690068f531ea45348a54933326645f848a9984a2d84715487b9a4e21ec0ba8171176521ee5f1818719e121e643c887b11522b1259acdf302e2341a4e0c031006633fa48fc0e516691cee39d891f025a336a4ccc999175e059c676499982f205945ef49978436381a42cc99910b11c1638289c1132d28f609b8a3c977b01e408946778cee35da59ac46116692eee71a817318552ee61ef83e51ee92ec61149282975b3a0471081651a55216642c8e84901b20346ba49a7869a0d5c4d3467799c205e45e642ef8cee344c1778d2497470ab46504b9d9c4e34b40b68c2283bf076c0ef4b9b847207da4ccc99902d205ec67b49999bea05bc68448679332219a5c9ce7f02f2307a52ac7a914a92dc67a984cb1b812d8e8dd8ca6850303a4140917696c305b469749179a32303c0b68e0c83bb245c11c861103b92d762b985851e692d660b68d4c831b12ac0c6460d8f1a183259ac3ef094d265e1aa899693ef06147a94403801e100a145c28b06b60d544fb470593821c1452349c186ae0d341ad89c088071a0c2014ae98d0229d230acae913b91806300861506b62692599c68516a90ede2e783b6899b131c2668dbc9657059462945b78b9e0ee42db45cd8b9a29e2591ca2316d2082c55045058a2214145b743cb87963dc258acb150a9a15245924b15965a154c5a14b119be605d45fc4b0f81624bac0594b078046168257fcaff160e06040b58be0960f384c0b38c1495ff37b4739817517e52ba604f8b0c95cf124c4254adda47e1e5a1ebd05f07ad064e1e2819295a7105c0c845d785ce175a328c1030975175e3df86552176175c3284acb8a4e166c24e849b1f820e6432d82dd21be174a55dcc0b18411a4629390de8c0329e41ab89f284e31804123814f0d2214241fe809f04e12ae62e39330954f21f431f8c32952b48ec23b49a395122acc2ff86468e0b0d341a889a2863f0bac8638705063d28fe86b8398946b0dac88d49d99e963d1c2648db893a3461425b47a986b60d5451f477986aa29022d0c6110ef112b62d084ad0f5126763aa86048bc719541ad866d0da21ed42f1925e8de719543794779877634f2229c3c508a51a4625592c28b4f194c3bc86910b4e2aec3364999933205a40b78d10933333f40bd8dfc90cf38bc4338e8c92f7034403347dd85d61ea23c2c67f15c11496113878485c30b847ad436d86da14945fc8165176d1a2e3ee868b180205ec5df408ba19e4534056808b09f91a3e01f868e92f30bac882496b9ed2191478a49639c4234ac0b68c20918b258c46280b292c710ec3d5494d8d42253435e493791c2495249ac5ed0be210148fb450f9be206b46bb41ed8a1e07b474c492b89ca37cc0dc8d54923f1ce439d8d0a915b08dc0fb48ab80f201c4253425b84b622aa443c887198a372c0d48e38910f266464081ab18d51f8681990fa82c7058c6fb8e95035635fa3edc7e10fb637240d48cc28fb706ac0d78c68841b083444345bd8fb61d440d58c6c8707))))) (q (q (q (ReplayFast.packedGroup 6 0x7660dc8676831b219c3024043819a09942cc80430a3612d427f853111ae0af40b0c18d13da07643108b6b15e22d4c85f816083b309c45a28ad907f229920c6cab715ea07645b78a6116ae0ddc0c6404380861662104cc3f0811010e02182150a6212d428d83a909fe3eac245883504120f241b64209963e2dbc4f9820907fa18c2021c51b0ad212d43e1804306920e5c97c8c050c0a20ec5cc81b51879010e25a87c30e72159c3a9920f042a14c41d484ff0c3a0d8419e9221106a010c1df83c9870a2a7c54489b107fa0f24318c09f20350efe55b8b1f16de2d5c34389f30956222c3ea83bf1379010e39c8aa7250e21f432c91f10f1247ac02d91e100861d6c37486b102f21c0c2238bce8c3b0e5c97c8c050cee181441d81b51731178e5b6854b16a9099613285988843102c930426584ca108406642bd86560af432d4421a15a108433f8587040a146c29884ff02a5108625a851b0a6213fc21087b50bc62db42c38b1d15e60ff43048ef68bc713fc2fe863d21760af420d44218eca3ebc1048adb083b108c550441b83b229245338a3b06ee441215ec32b1f4a0dac15e830a84cb0994066436786be0c22132c51b0b32085420d82650cfe2c32132c4b507521abc2f187bd0f7641c4210835b0cfe1b9439e84ff168e2a84173861d144644644ee861506ce107413292d88c3b3b445b445e38bfa13fc85d84218cfe299a20dc2150bfa14c427f814d0cfe082434987bf217619fc25a841b0d5e294220dc5fd096a0ea427f83fd0cfe13ac3b586930e7a415c3df841b08421e5c04f85e30d5e4d6c4d245e38d5e29cc4ff863f12d90b8e57782e289cf32d4651831318c102c691080b08167249c484834f120d02c690980b1016614dc0108071023d122e909909f181e11a2204cb570a962dba1e4c14d07590f0e2ab8b20877f1d7402d43ad89d61e841fe8b0285432244234424982361f0c6c14245829a13a477484eb07fa2bda104c531029a13a427583fd1609080e1fe809f11a219241248245075a108206dc4ab0bc50336066851b01b625bc4a8898b07fa166428d896f0aa213fc10a894702aa13ac886893881b7166428d80db0a3608141018b6b16a6085419d8af084070814298851b09fe08542c0815382a62d9456b83651f2a108a0a9c97902a32b342b8814d0c4e129206dc53116da2e3458e83fd042a182457985871ded033625d851b0ad2166406684ff0a62036c310867f12e2254c4b3893b07fa12ac27385aa81b7159c09d85310c6a26344aa896912e624f425590a902361dac3b4905720b6134c31883bf0406036c0a8815304120cac498865505ce440a104c3df0ff21fdc32d8a3d0b8e137c4c387590c3e170c10483c30d19036e6b28d55026e1c9483080da840703f4279913712ee471432d89050b8e3e4c4c340cd8b3214c425d851b09fe04ec066815f040619fc31089ed04e22a7c56c92cd02963582138c9ed029a2c2c1fe84a509d62a5c8868ace84071664298851b02be15a427f820316de2d5c55b814d0236222c6b28d550d0e1c943ae87d48407146c0af84ff04062d1c5508adb0236052c1bb8d60840705341018a8315322a2c1aa82710de626cc51a8a3a8407053410190f71581080e0a685fd07fa13ac3b5876f0d261cf482b90590f7e0a8421190bb10de2b44524811b11160cac6b28d551aba4b942b8863f0c76122c42e821d0b85033628d85990ace112425d813b0a6215a427f89f510b2052407e914b241e1d4c83f84f3226e25dc066865b0b8e01648f5923b0812471430e820316de2d5c55b8b8b15a628ca101c5fd144228541fe84eb0ed61da4349905720b61efc85d8b1904062d444ac8a1c84071e94255811b1116134c51e8bb909be41943ac873116ce28b41e48203073e365a5b3c2070b852c663e88a3a942b2c145458b19142a2b4e95d84e894432d1c5508b0d1646046c6cd8d97082e2f1a42cc51b09fe288458f8b6f16ae2adc0a684e902361dbc3638858944304ec2cc85310a3613fc2fe8a21029a2d9c1fe84eb0ed61dbc34986e50d8e1efc85d8c0b10b2046c5758a5e90b304ec08184ff10b235946b1834915a5302e51d90f32492283495b89b296cf05345828a8b0956046c2f18a5106be30ec5d78d5e944304ec5a38aa1161a046c42c8361186e18545e28bc30332302a42cc13b10b127d629884ff0c4219fc4fa814901fa1d4c279913712ee196c2e3923b238a288458583fd09d61a4c3e692fc94432a7c5a28b671442441c2d549f58cfe1884298810309fe27d40a68b0b07fa13ac3b786930d8e1f347df819120663c1a0c8c34906c2064404f89b096172c0c5448385094927d609d8a9f259a2c2c1c289f510b321645d78d5f179a059c7414859827621624faca9f259a30dc60548c1931a25544b4897313ea2304498405d80ba492a4b0c96112d2152c4b949618aa2155c4b04c47a0460afe07182be987f1544963492b9256494c0d281a118d124ae8088eac91b702348bc4867987e1a2a228cf3d08a232ea404cbe3113518f631e880910ce236c4244859a42611a2404c63f0c7a216446d88468a1f143c0cd81a11abd13960f684e5125620246b04c459ad62f6c0b38d82988319fc4f64c3f834e06ec5cccb99191530f666d81851789203e0d3892a8b67203c2d981b3034e06ec63845b3901e16cc6fd81af192d) (q (ReplayFast.packedGroup 6 0xcc22c0cdfb1c5a05ec0bf8cfb17da04ec8bd85368ac7433c91585a080ab0d7c02a452b86560d9c5f98392846f43a411b8027246d14761f381390d3514060108bbc88db11b48b344eb8532214442a850089cb29642ab8a6689ab0fdc11944cd81fa0234458815c898f13c407e9136816f03d48af82f3016d12ce0ea851d154a057a258c23f1fb90f8e1f185b08933158c636447183a6074403e4459927626344b3895d0a562612021c0430b351156459882912062274479852b10a5106e93f8ada881316bc867918e87fb377479983131de50f262c58d7e81671c140594291819a165a140cbab05020a421e1c4f10ac10f061e0800f16050f06582867f16010eb6125820b1cd90e6e8c3830686fb283c33f8a128697055496240b381660d2a198c3311a1e31340d88cea86630cc462a819719f50cc60d2819b18950c7e039884e85f74cbc39a90dc859b08c491a42718bc615442ab8b42807b09c4491803d129509c6198893306fa2462122c67d0e8507b60f6880f09c9058616681610aa20b32103c13b027e0c22101cbe7033e2f0a066c5290199036e7228d6b09963942069c9d9099a2dc2066c0d3019a036c28d897081b7010c06680d30406146c1048b450b1a2a7c08d8385040e149c06d420782361f0c6e6420381a6033428d8b6e83b3496c13241618ab20f0a0a9c67f1259034e29380d3019a146c4b7814f8cfe25ca069c04301a6033427f851b0cfe2c245a18a9d16ca18242ab83850c4e054c98c839b0f8e43e453141378c0a076434540d3819a010c069858d0a360b345a38aa10236036c855815f0f8609245ed861502fe0d846e040d3808603342c6851b16da2c3446588c9168e126424b8fc11542196c08d85c716d2187c069815f15b60d54175927f08460ddc06d831f0e3e1c7482c820720ae41c43e085c106361e5c26383c11bee072c42e40db97c6202409d8c4481a7187c2fe84810736299c3cb87bd20ae1dfc7c985c30c8e288c10082d10c664552066c52701b603344c684ff131218844a9896709561524853869312761f347df40cd8a4e053c06d80430b1a13fc2b480d309c225840668161065a0cbc31b88bb0cfe251c8918722819b033433f8a3512a2251c2c0835308e1034e270896102be12044aa8969129618240aa84ab187237ec7288fa30ed604dc069873d039e4b9436a419186be0e5a0b0c395069219fc4a889650b5a24b20a7c0db008613844b0814f0cfe260c4a889651272189c7c48c38829f0e6c1e440db8a4e053c0c880db008613fc0b084e1165e103c13841618932125c24083ac829f036c0c88af5029e1384021858d09fe057c0b08b3f0a9e3ba43b79059156e2f8c4048b5702361a5409d8bae82c3036c270819115ea053c0218499092e057c48084ff1f82102422c81608323036c021858d09fe080c1fe839b048a0fcc2078651032109162708b2f048a1dac39e814d09460bec03880e5024214dc3aa868b06c22ecc33c838516162a3c102901d13610ff624084ff092e12641d6cfc10cb6171c207814d0aa20eb43b586930efe1f347df915d134506460a68551075a1a4c3e6876f0d8e3efc58592fd0322434a101c0db029a2c7c021848109fe2e341fe8b3f1dd21dac39e8749203a115410189f287fb036c02184ff09022c7c24b8499029a0ff42708fc1156e196c1048b570b8e13ac2558b8b0ed626f482b89f31f26080e88c8a3281b7149c06d41518c1618244e540db89c2080c0af80430b1a036c20d84ff029a15440a8441b89c2057c0a684e109fe0b340a8cbe3048a20247288dfb17da1a4c25a813b02fe1efc7208d6b0a6e3f2c26a840d1c89036e10184ff01b6154433f861d0b0e054206dc203029a010c27f84b114c2106c5828b1d14a22a2c2fe80da8837106c2a58ad11532297c837842288371384379841a896313840a6849709323f0402c815f090213fc22c854b15a22a645aa84230e3e1cf451a85fd09651166176858d101239446fd8e1f096a04ec08881cb1c82001431b83e5042e2172101c04309fe080c1cd84590aa2091433f86930f7e1f34102911315f61e5c529445989c20b3424082450d261efc25882450d261efc3b587490bfa42ec52f8a5714a212ac22c84550c610e6e195839b0cb5080e02184ff040512ce4eb8b05013e49ca101c499092e053410185510cfe08141c28fc1233e196c3da839b09662c043cb8a5c896712ac25285d50bba189c3688a7089632c743cb8a768407053424c84970cc212047e0865b0b8e01641cd85d714be2c145aa88b715322d443cb860907fa2b742cf861f0f7a1e4c25984b10f5a1cf482b82031f26275c88c8a1c8baf0534255854b09d21dac34990570f7e175c54587971475175e33085d714a229cc4de8f930c63269488c89fe87371abc1af839b02223ef2021c527008518760a68fc8891718841fc440f8c424232066c5fd0c122542021c40f019a12d428d8043091618744b389490a3625c419d893a8c3b0334021840f0a3612d4245867f127225944b7833b128d122e2cc8531057a2302207c599019a14c428d84b5008613fc15e83c9081e254c4b88967127612ac1c290a70d261f342d583650c42260a207c043019a146c29884b5057a0f2433f8214879318d44b4898d12aa25cc49e8931095642a432a82e7077f440c3b442a1a4260a82132c40f09f9) (ReplayFast.packedGroup 6 0x6b463043c998f606dc6b0417b879205a40bd8cf48c0b0b040cc81a318ed17fe2ff8385070228a22ffca07070e2aa22f3c22709d9178e99088df115206bc5f5818519f115661f3906c875f003c1d7449f8d560202229c6210c462cfa164c5590aaa25a20c9c5e3082623bc0c982c9093e0b8428d80cd0a8e074449e81211bba046c4b442c991de104c1648452899f3ae48028c3888a7165c2ca83fb83a61812164c19311de179c1fd85e3082614c425c84b702761e6c4b485ff127a261c08d8453078a374c32085910592039407884ce8bff261c22985c70cb60cac1b14193801e18c433f89670bce197c1fd85ff1276444c3e58193130918c62f3855309dd181616484b6893f131424f45e78bce173217dc29103a60bea2f3c67f12bd178e242895f0cfe12142e6c00f12b9171619585271f4a196c18384b70222456411c80548b1325a42bcc4ef12c914ce007896689df003c26ec67f12cd13162c980cc894f173453744a38a9613ba241cc4313ee353a238c14d151911560a6850b09d10df6007837d1421111642181bb2135101e1a690a0812302448258b34879337cc0b78d0686df40542cd4345819a166a0fbc6830d0a07da17dd0cf1f72146c25b82c90b29006600c860485c300642f1429180320a42021c01900850abe00c8470819b006406642a38032179a14dc019159507e600c82e0814f006405340178032005a080c019020104d600c863681b700649b140938032171203ec019012501be00c894480db00649ae406b80323f3201bc019006d01a600c8fbc80ab006482240538032407a028c019080d013e00c8fee805b0064016404d803201f2025c0191f81012618983171e55011e02386390a65011e4068d78803f04d451e8e7c803b00742c48444803b0f246ec401980d601a400c81d5008e012400f804f08d20074278908e803f006426e401b88c6002a00cc01f00360064023804900960574234404b803e0074034806f0ab6012c27f859b094607e425c404b803a007c02380490af2007c02380490a3609ca00fc04b003a159c00e858f009a007c25c801d0b1e07e200fc06b096e006c00c815b003e01bc034806d09720ef408987af03ea0d7c172832b0725013600e801f00de163c262804d00961644035801b2086220c25c85f5022601441af834480a318c4029863b08aa144c33f8884809b00742c7806b0036006400f8047009212e425b811303f20cac32d91f100aa056c443404b803a163c00d8019008e01242ad815d110e00742ad8591008e013424190090096230c33488cc809700742c88047009a120c804804b0c62071c0a6850b11f6240c31085bf10a5012e4578677117100763188069009a006c00c8047009200744c7804b01b60bec02888770536164c7dc815d114a14244cf429b803a036c02380490a6e3ee484740db803a263c0358069008e01240ea8c270a6e433c8474051803a3ee400c863100d2013400e82fb015a012c4c7806b0036007c023804902ba14dc2c9827702260cac25b865b23e2015434380da809700740258051117215447dc88a480a3007402585570a963ee4466404b8096155c29f88e28097229c2a288b8803b01ac034806f003a0754253804b00a2083445340518aaa14fc44a404b80d201bc00e84a700d618c40ea836f039a229c1518894803b007403780690946014434682a310e6006431880ad0096006c02380490b7a198434d8d6b18da367c5ed815b055e027c41088070eee0a6a34dc04d008e06d435c46939c96191470a42a3809a011c02482a30932132c66781b50cc11a36028806f00d20074251804d0092011c43b888f115e12642428cd3036a425200ed0cf003a1a342a5855511251a36447854f1149007602480470032006c867815d003a1a1c345cd6b190606d43a846878c6205340a5886083f301ac00d806d00de044c19584b7229e196a00ec63100d6006400d90cf02ba007403686870a4e09dc08984b7249207e402a468780d201ac036806f1f560052028c0511142155445c436f809a01247508d831d5a0dbc83e46798342323233bc67f116519a633f88c68cc3013402486519ec637342658f6e8c93409c8d344dd80d201bc25490b109b9191e3228d5a8af313c443641e78af2079a31ec0b90702139a31dc04d0096011c438882d10ae23dc450837519463bac2268eec8c17182c78c46318c62003c3fa46318ff619fc3f9461d991e06940d08c628c1732c42268f1c8c0b005c13dd2f1097105560aa84ab05d60ddc3f3866904f5178e2c780cc8bbb3a74665819d1ba114ae0d981ad1b690f563eb882f100107de0388b7f03ee177459f852b0a86414455b8b3f01c203bc03a83d48a5707dc2ee8b3f01c203bc03a8b7f0a5604ec2a18ab707ab2d5c1ea811b093114ae0fb85dd167e263407380ef16fe150c4da8487171907de07080ed03ee4064319856483ef263407380e101da01cc519852b0bc63eac98789f303ee2adc302838123c6169491e890e8c0b28cc55b820f070224da2f1c52b1466039c0388755156e4d441c08ab7131a2d5c2b0811b09e2372c5e7818719c514ae1af852a8bbb03840768b5716fe14fc2eb8a3316ae2adc89e8d008baf18cc80c45c3921609122e0c473251116c607093648b5b39bc65481971c1d163670d8dab035232d22c5cdc1032a3a2a198c5370276))) (q (q (ReplayFast.packedGroup 6 0x45c020803b0136046474c8e8f1d2a06dc09684c9191a135c046875f02ba056c0b4869f09da032406b809d104e213c85a8e930572499421883c082d3085c0b48e79241a1e1c32c91b9042239820b4c17b044e08748dc8827045e399a08cc02f039607240bf81a11e86289c7b7920d1e5605a408c8227043a3c54778822b8576454a0b4c3e707be3da44028f62823301042d68ff0813700ec041813b017e045c1d7809b030206847b8409b81060ebc05f8119241a00ec09d8117008200bc07e8e991d1e39e40db812b02f63a5464684c9011a1a7c0ae80c901aa026c42790b5104e18cc205827f04f100ee041813b017e045c020802f075e0f0c08c920d00763a3c73c812b1d2a05a4832817b844619a472d41698196035c64691d31d2500ee08c8099005e060443691d31ece483479480fd1eda0f9c7b681c9039612dc8328227043a08ac1118b931dde1d2c01d8eca8233026496789ea822f0ebc6bc81811b960f0c1d7817f1b6a03f46e681a518c202340ae815b06c2433c9a38557136d031e1af8754817f04ec041902f25e224fc9b28bf305da0cac06480ef01c2031c01780bf022e37340528489238611dc2f983d30fa2076208bc1190256058c11381171ed206dc6604163995206dc78a41199e5606dc65a411780820ca438a851d198606dc7b740c7979e304460d8c2b0256089c19487170ec6016c61640bf810604ec2b284490ac213c4298936501c203bc5f9893f25e2071c0a483af017e368c6e38c61037e372c365818b08322e046da836b060a0d7c48789b91356421c24f40bf81061584278936501de4bc41958bf3075e058c05f80c7022e046454940bf817e3c4c77c818b04463bf41828eba817f02fc113821b1d823f4477041639ece3c440c580bf1e7a0c1476340c7808200bc041856508921584278936501922fcc978902f075e031c789818b08323bf4033835f07ba496c1e98f0e818f010419580bf018e3ca4760818b060a3c8a063c02f06560bb419487150a3a3b241828392817f0784134830706d609e2041c08302c6031c05f863126ca038407788110fb60f9c6b0812d18f624fc5f38bf31c1e03242b2844902d238cc7f18e09135a086c347416987ba2f9c0178041025a136c26587590d3e2ec48318731044238f4209844f078e38041ce91f082c7031c05f8d61010633d40b1917b268a386c3ed81691c66136c265876115261c5418986731c123f44700416981ce45ec3118561268a24d432d846d09f60a04462839282c7031c05f8d6119ea049c018804101060ebc5f38185030e388471c838b071a386c707822701aa058c71b865b02ca38cc3c58e0906263fec1f383e51c6a38c421584a082cb049c018804102c9058e0638be701060ebc67a81851c420e3470780d50716386c11380bf1ac2049c018804102c61f6c32d878b1c6605961ef933682c70b1449b8e090626281a05fd13d0107031c1d78df30396072405f813b19ea0db4048817b006245ec5d68c7b007e0a8409f81210246020c21c8077004e008471880ab07ca0844707857520c902fe1d78df30392072c0f684691ac245ec5f3836d005e05fc0c08e211c7202fc603816902ca0f6460c825b07ce058a0b4c227044608744158e01103a38220b2c0411ff6046c34f8162817f35840208301096a058c32c8e31046e38f41f290751c0202fc3af40c7875e05942fd836d027618c42348169102619846bc8bf9008200bc0ba8e971d1e19bc0638e79060212d40b190e90cb208dc0969065004e3a6c8e08e58818f17ec1d7816506da18c409d84690cc22fe40ba8e970cde3a3c0b48813005e35e40208637029604ac1438e5b0446197c34e875f0e9e0afc80188e7018e0a9487640c79af211a4063846f1d22136c0b142bf88d20afc12d863b20461ca4224846f10d20a3c2468347013e26e231dd081057618ea337c0d501ae39bc74982bf983a42cc2328431057d0a1e6bc812b17f200bc1d7836d02c619a433780d5013639bc40e8287182a26aa337ce8f00824192334c227043a39bc40e8e668cc306540b38bce8cbf35e48af8e5a82d305cc0b48bf88c6f0ebc0b285fb06da18c40a586368c77305453e463786da04ec23480e501c618dc32c885f0e6e18e610a8ae08c6f0db409d8ffd08d117ee0b2913d0abf40bc1d7855f01c24d940ea92ad0c6e049443a8c190fca16340208639176e306c616803102de0f9c4b1838d1822089c06e85ad0bf518e6020802f02e605b406b89631a6e34941c683e71a3641b411385ad82361a7a2c6cce302da2f3a2afc3af0c4610ec017817302da30041c5838d0b1a169406a82270b5a3184671803f26ca03bc3ed881117de04e42af45ad871616341c685a5044e188c02081a9025631449b280ef0fb620445f7855f87ce2644247443b97fe2f3a0b2c3af029645ec31c8165217a40bc0738037027a10ec1a18c01159229f40b7811b19c510ee0b280e722f642f48178037027a188c2b08935268a1634092838d0cb6169433784fb044e2b244318a7d22d2231408d881117de11b46308fc51b8905968bd8639075e16cc234809102f604fc0908123175a0a8403b8071004e00840558fdb0abe10ec3d585ad061617cc1088347058a0df452181650df518e609d893f08d118de0d68ce302da45ec5e74631827607b49b280e10c471d441e4c3c90362) (ReplayFast.packedGroup 6 0x77428d8c1f15d6001c1cd83a505da15a432d8067047a0abc1ec822d046f05ec1bd422d9c1238dc9a68e1a82f72484122406786d2019c46b41678b863002029c0ed03a202740b14007871a0e3c0b381dd000e12d41844007871a434c0ee851b05b6149c89f838f0b260b8400381d1045a0b7407684bb02be04ec0bf933906a6272432d858912c23f747ac8e3b1ed230c420b867f157d001e0e88053045a0e3486983d905b60b742b480ed071e077417085930a4e146c89f815f046e001c130817b04b509860af836913e22c7404f8be4800f057c130836917ca38a47138e19027218fc26f8e2f0eb602747ee872b1c46389420b800684c319fc46b825b9c4219ec716423782be047411b867f11ae31041048e3a846f4cd44e1835513e508d62e7865a845f19fc489422d871a0e920b3c38d074a059a10dca9b1341059e1c6816703964bc48f181dd05c205fa0eec1d101da058c04e84b6839703b40e88163013a12ea0e4cf3f1e7a34ac79d8f3902660e7c225417f98ca14ac71081b91abd059e16d838d21a602ca0b1c38f0cb5047608e835506a227ba08ec9bf06ba2bc2074c47f02ee222204bd0fd268500068bd800080cf19fc0bd406193ca19fc4f1400181d201840b1811d01c24d9408b8e3901ea00040338587012e39242c881611ca5025e3228e1280cf025c2e1400181d20474709806102c605fc7058e39055204ec6b4831704362fac06a80e126ca4a54224800100ce3922064c6450b0d019e09d8d6900ce04b4727406780ce0f9c7274001889211840008e4e80cf03542b48041005e43b404f806703720324724411d81d201840b1817f1c1603840a09365027635a40208beb005e0e341c7811d1c561f840b3812b043a072401092950182014c16d83d9092e269c19280d71c91072610e838d1c5615a40a0811305da0c8c38786d721b2380c11a82af07b247cc727417f81c205fc15d80c1004608ba0bfcbeb1c9e00bc09d8d6901c205049b28e1301aa05fc7248569008204b41f381c904661ab41f88e3f1c86105c1cf8b30839339247098e550c8608a41f4848f054a112489d417f8ad201042c884d51ca6393c72a812d09922ec2000c0011c85019681d806482f705340a58ad682d33bbc0b3c8171b960c4c79440e980c203a4617817302ce3d0474b80e1028205a408980f5004e00841c6838b252a0304319800f01a213641b9416981d2018461781671d2e05cc7a0830501ea045c1c6836b1782052c29d40e981d2058e030813b10d503a60748060823b0e341c78b6081d3045c07a80e906d1045e070936524da334444140f581c205045758113004244c406040e9829a052c1c28a7a80c3094c03089c5035644f4673816d17b1018607a8cf917d6061445480e904a603841c6838b248a21ec4e28061022e2fec72a411784a603845f58cf901d203d40c288a9071a49141c5887b138a018403d811d1ad204c406a86411fe60a9415485071c150186098822701aa01340b18e0304c209a438687130dba1bdc03082d91c16190408b4163845a08e47058e55055219047f9411d938a010408e81b904ed047667c825317d60614454838b10f604c41c6924501aa03a401780bf117a15645ac41198e1e1ac422340f599f22fac0c288a901d2094c092813d028a35a443d804101ea046408e86bb02c60e342f3924482c7058c5ac83e707be392448f88f882c70744129411984a62d6409e8d6900f213242658e5304fa23e208bc2331ca903a6081809904a605b40c288a9071621ec4e2830f0622382c6b48fe701a347ac32d40c98b22394a05fc4650b2240bc4d440518b264c4a027c05124f900565ee801501e643141fb8611077646d424a804d02220504027840103ba18cc51f4015877603cc30891b5088202fc10990c5002a03a40738303072100562e78014817f01c40888b071fa9027611e805480b734ec67d81ab19d1012605a81b7013a016c06480e701de03b47a18c311ed2058c1c5802f12d63cac09582271f8a3d8c795812b00823dbc32d83e70f163fec0248ef0813b06dc02d8f4307163cac1c68163044e033c9b280871ede196c0b28f630f160b1477882ab0092281a02dc623075e02749b281d5255a021c0928f2b1ede06140c482f118623dc48558f6900b641e4902409d875e039c6188185017e34ea043cd3b19c606dc628403b9e8636d40db8cba80674ae40be81891d01007e04183af01fa04ec05f803b013600cc6bc8e8f17f245ec83f8bf710b63a5c2708087156248848ab923904f2104c30b83d50aca1124246874f0e9a1d743b8851506ba3a04906801f00b63a52043cc8d010e35e407e81131d2a12dc03c80711eee02b41ea8413206a0f4c0688e908067020c09d80bf0076003c019819d013a0ebc0e481cb013603f42b084f102b2045c8e9917b18564b3c6178c2106be044c61684b700e247f40618c290892132c83185131695045e07e899b1742060c65d835f06c24ba204ec0fd17ee056c0468ba080670ebc0e481cb013603f45e7917b20fe2fdc42d80871336060c6da92f5241a24746d58227013a00d40198dc31b1a0d7c1b08f77244247742fc81fe813b3724630803f010e41941f383e507aa3ddc6e1409b813602740d081a5179e45ec630409d944e45ec618409b9d3235e45fc81b722f6323201dc0bf0276020c07e83af005e)) (q (ReplayFast.packedGroup 6 0x1bc46f186d90d5212dc9a581eb0176376c2d1844d018a37520e7c0e111b5020606a82ad231202020e0c15f06c2109a0cac0410fd1053e55b8a8f0382282a098c00f041225840a7855702c212240ca8131092613148eb8b0d0c2a144c550811b15462f62098c2710262073c2444131801e08240ca84890a621664003822f038e2584098835d029e155c5868615227e144c13f8149031e29fc36184e50dca43cc9598a2284ff144c29884890b32071c1ae827f036606b415a84e50f2e1efc36286bf020644f42c642b5800e0d7c89e821684ff0d7453f8be506be1392117c531091216644b0814f0aae106c0af81cf0c2a44fc5f0864517d1073e298884a832b0584244853115ce003c1048961029e155c2448195019a131400381cf06c22a8489e811b04e2085c1ad8ab109c9085e6dd86451b41073e0078209029e155c586896115b6106c0af8355039e13941b58e290992081c6af41cf8aae1e5c3da8faf08390656007820912c2053c2ab8b0d0a26065420d815f000232040dd8e38832b003c1048961029e155c586851306c22a8455191e9023636fc1ad84e521e64c445918d9c829f003c1048b470cfe09c2098c1310aa2155c4e7413193ba152c4eb4129a26e03f425c40a3922a2444858822e80ff42c40a782b500fe0d2487082bf06921714059407f829e0ad47dc82b121c2433c298904308260ae4168858909720f5c7a480fd02762fdc0498ad502b6196c03f82890b8e174c8298755042e0bb4051859122ca4a9c482827f08b244d409887c6814715a4021812901b2028c28b89d526660652051c7730eea1dc438886a70da60ca405181cf17e90b4615882bf21c2410c25c835f05121d5215fc2b121c2410c86985c509724bc455e42b9a1c226044be867f12fd0ad61d790b10255053e4b790b1029e25c2158c527075e14b4095415382a6003c497415382a624c2150c95303262622144c07700f2174c0a1419597b206740ca8ba523a62faa143c7810105087e14380cf043d0a1e65380d5173d09fe4a5893d20d6261a13ec27d1ed215bc7b2427d8b0a15cc7b7424b85d6092c315820b1f264aa4385879103520ad2130c6630fb904ae2b48880816f04ac05b421987020eb20ffc601150900ce0198ba283931004216411d823a0d4a08cc473023101ee03d827e82d316445ca400d801a0e4a098c6030b4d0466071846a822b16d40ff400d872a001e0068007021f003c07b410595d229da07bc9250409032e1c38a0b06b61b7a006c0ed000e4d941c6800d000e449486990bd21e9014e9a88340801b003c076800703aa04f400682db022a05a41c6838f039202cc79188391b6a072c1308ec3023219ca006c007021e0454006838f071a3c8c00381c900bd003613e8115000e0e341c782d1001a014c06582eb25a61c7c7ff81050402461c158826101ed041607693551071032e0658261230e3b9c1058570801b05a4003800d03920bc4065ca43148e1a14522400d800e03b49aa8fcf0019017e4208a4b11021a0c530400d84fa0724175816905e204c408a80ed071e0b44006831301961acc35a86a70e2a0ca433982171d6e03dc15886eb17021e640b782e504c60a2402f8c0c81ef18bc3128a7681970bc416880f7020a0acc1aa871f0fd629d2006cd950cb60874178813106521c3c35886d701ee35848d68c61001a363410c90d904c6109c5e7400d847a43d41318289179e0614065800c84fb05a413e828705720724178800705410ae608a8007071a0e3c02982a104c2461c89e8838850f001c087d0bd021d09f608a8169071a0e3c791827d050e24140af818506e24a8460d4287822a0e3c1c68f2303920a2c482427d822a0e3c1c688d9120907261c68fa4822b001c08a81c9070a0e047d488fd14610726143811584fa0e341c782b9022a44f46d44115822a06d441c82bb1965014e1c6838f00a6072441c42b9871a0e3c184827d02d20e1415c82f705b60e341c782bf1f8644f482e87fd062e06d475982bb19350afe16d838d21a641da15cc385000e29dc53786850553003c53c427d82d2001c1c7827d05e20aa41b383851f52129a154c38f071a05a413e82f106120e141bb8a4884fb44f41c6827d05b605a40988311071e20e46db82bb0392317c0e58d8b04460aa42138bcd23ca1c4c33942a9835e357a13ec31102d20e341c782a905e209f43f6918710710aa6003838f050e0d9c7d48381054327f44fc868513f50a1e1bb838106f90a063428683001e2bd20b4c16904fb001c076935482d305a40038245875e003c44041cba30e0b6c8df4169871e0e340b481670392003c15b838d067e1c1416d8fce83930e3c42241699a4634ac1888ce082cf29540b38d170626338a0b3c311061e33720b1c81702d1043e58b90f4807b07247a14007871a0e9401e81cb25e207440898341000e09f48f180ed004203040b1809d00d23f740b38a4b096e05ec170851b048a11dc0b0810e84ff0ee491b85ba84fb0e3c8164279884e0d0a130c2ef0ce108b65da88a883bb178c3c18ac51769021e01d8087030a30c45d081b7179d043e0338e3a80a704ec184403d80a600f417084b6807b014c25b81dd071e0e34184813b021e001c0e880ed0a36307c575803d0c4608b420f8162845b2bac01e822d048b25843288588845b01ec0e88bde83bb0e3c1c68309021e) (ReplayFast.packedGroup 6 0x3cf422b8db50ae60122062c08903a60cb4001838b000e46e445681db001e073c0629351040a032c75a8abb04d227844f8868113dd076e07b808901de074c1968187871601ec00192f1000e003c0e7808526a205c4064c087019218020b8c8fd124a1ffc0b880ca81ef0224077832d00064bc41c5800701d2045c04780f6822f42b432c860681ef02240e980e907160cb4042800f0006001c0e780f7121a003c0e981f681ef0e2c0e99351001e03dc0fb88fd01960b4c03040e980064d441c5832d010a003c03d92f1000e031407481172372073c4568215030d045e4ba90ad041e22b40c340e9801e03141028299230e2aec0478587215a239499040c5a14a292c047d1b90ddd0226196807b00064bc400381d5009a0fb47ee83d907de022490184be811315a4978838b011203141d290a5154a292a044c8310716087c46a8089011e06ec0dc935118bd023e418838b19763f4c79e8f451f5a3cfc6958451007e08a42a04089843e120c7848f431a623d5c65f822902661cea03dc003071645ec08b91ac8007000c8bd8007011e0b14044800301ce01ec25882a3001e0e2c1a180e90166292c370828b2256458423c87a902e23c44787844d195105c63228cc105563bb2074c2a3071608dc7e98f3d024219140ee408f8006039c1c5800703be4702044c00300f60cb401b80890b9e3fd2044c00301ce01ec25880db065a0a8c007803707160d0c9a28007058a02241098237007a0b840b84089858a02cc370828b052a173c0fd8023015a4c0c03389ad1c1d01ee0078003065a00dc9a28007011e022414180e903d63fd40ed807a83d70b148e382c681d3039c1c58343268a03a446a81ea81130e2c0019345065a023c0738343000e003c07488d5011207ae1bd821d1c4102260038003065a0e2c9a2808f0112039c1a1800f01d2104c01b83d90ad20a940f5821d80ce24d444141eb9c4e37fc7068221012e1242074ca4b045a477c07440898006039c9a2800f07160cb40478343000e44fc90980ad2256008404482cb022608b40f5858f043908b652586a102de11fa10ec8d506f6388465d81b11e8507ae41f90bf06f605c2047c03701ce014403583f3015a008408984be8007000c047405f8b0a0a1a001c00f071601940f5800303a6017a0f5c38b065a02141c5800700ca478c00180e101de077432c88d483bb0dec600408f800603bc070832d071602140078007011e2e7448b81eb0c8a45d47328053039e081445688e115763ad41348992811f023c732805317de4292047c0b305160a648c386e1126d000e196838b010a003c00381d5009a000c7e8821303ba023c732828b14961b8449b92552276191409a8bba83bb0cb4026800304260e2c042800703ba08b402881ea842743a410985b72349000e19681d50716021400780070532023c0ee800300a201ac09a83fa80070e2c14c832103d643a4001823718423b0c18c8f3c83d7245c4b18b9d0c8a0dea0eec38b0681023e007838b000e023c059805100ca1f840ee4187840a2aec75a80cb04d2264c36081871979032e77e8da1062e3b62064c3850195023e05990a500a61f845f74085822e40cc00384eb011e021400782c500a202cc0649241236d045e003811704b207ac04781cf058907ae03982cc822f25d40038117255a42f40708bfc822f057c003811704622234162411792ea001c5fe808f800e03840ea808f022e48d434c82591f72057a08bc0e103aa001c275800f2066021405980510b1e0324109821d1162019a064c91712c603245ce408f81c2075408b800709d6003c8df82c3039e023c05981eb010a163c10e806724ca33442fb421d9c1a2f946ff8e2104b609a447f41eb82be499434c4117800e1ecc0e7811712ea084208bc007239203840ea800f09d61ecc0e780b30bda17ac04280510b1e045c12b9294822f073c003847523823f740138113129a258a042c00f022e094416d81eb07560384042829910a24762042c085238e476465541eb8e3221e487484b70042005c7bb8042822f003c08b871910f22c3c25b8017085e010a08bc00f206602cc0038117045a48a423e802317f9045e0039033054a003c87491e3004e00840018211058a038408b929503aa04d402c8595096e019c23780551c5e38a47138d5f0f4a04b41f441cfa37208420cac58516ba293c6f040e3844e087476e40c58d7a061435040bba65609c202ed24b0e7e31240d0805c81032d545a98681169101963c6834080c702046e5806522f62f648208dbf1b4a02ec136806319ce06148698905070e2452031d04100c60e5a05dcab1237213ac18f86ee80cb4104032886c810341040038d811b9621b40d380e3216a378c2ad801680cb12e4031d2f101fa073c0318dbf000e36946358065010236c2032cdcb18d60ab42d48bd900c636fc13680d5044e0b540628ddb269606ec6f1406380c616a45ec4063a5e20c146c783011b62001c6d2826906be00240318c6b055a372a031c0071b4a089c97882ed028231ac06782d50de21aa405d80c51bb64d2c9898de31bbe15a42aa806300c9031637c802f032a14746ef4081a5e20bb40038da5019e1e1c6c78dcb0b52088413382ad01022f62031c0071b4a03540928063027240843aa8db101fa483417683031b7e363c6e5826d039e31ac156808181020b540dd84130dea)))) (q (q (q (ReplayFast.packedGroup 6 0x664007903301660b6c27541998b661a5c2d981ed01820084091418b9e8638b40cc8e8a807b12e46e58dcd1b9215bc01e83af0316026c0c08d788317372c49f9365179e03840c586231b6a089607e92f106be00e201ecdcb0b2e0894266803c844b37346b0932709c604c201ecdcd18c206946bc862309724bc407e8039007a1f42111c5b305ae063210fcc9504e6320409d8b2a843b0004139421b801e2daa109c00f1719083e4d7800f041e26c202cc23500b1083e33f89b283ff003c0ff8b7f0a7e2d5a0ffc00f0a8a155c5a541fb801e046c55b41f79ca2353c0b68c4283cf4ca44f840a58dc60292029d30f00a60d1a095c6850d0215a43328ab505d60dd4095832b001a0d2496980811316077e390811b0a7e052c0e6918283bb0d24006412b8d0a1a0455a866503ba2cf47e3812a83bb1a143408ab506ea1994082834f05d6430c5b687a30e421b3c2b4840b03ba13fc2b5858301023e8427d41dd8d0a1a0455a83750cca04141a782eb21862db428f933d0c12438458e41db85d20dfc19a41cf87aa15f40f3886c81c7079439786ff0979035e32d9197096d01662e882ae8087003c4c640058a521314021913d0a52131402181db05c2146c29381cf233601642b4802312c2001478e8f1f1b4e3bec60b83e7025a035c83280e304463f4475f41db8046196a0e7c4c505c2146c0e7847724761d4c2d241cf8a8e459c78f8da71e32182c9a941978702187c1758ed10496082c384864125fd061e26a82c4830b142c0a6900109d105c6217831482ab0f146e240e98a9619740aa866701d10546011800c828b038434c88a2822f068453441099b5639e40d08f2a81bb1a9406e40f787ee03bc02640e985d60ddc25587b9094612ac92e40e78c0625f206ec1631405036e2de868a81a70b043028e1b032e32d2065c1ad036231aa064c2b10a5d031601b800c81870cac00640bf801e04aa056caab155e19fc0078aac80ef01340368c3480cb08e4026405384be00b201dc13500d6262c0c989548047014c0118027939217a2011c1d30046019402540238046001c01d82c50f66014c03b81d30716452485a80c322420084153817f001e009a01dc145024205140e98fe90462008c003803b0586095c94a8065892e019201dc02300a601dc1c583ab0076188c0af87b7004f0cac059402380a601dc0e980ad0462083c011802712ea03041538622815b241403b838b000e0514007832d00ca13140358135054244ec352913d0cd600ea032c32b001e014c03b838b000e196403280ad11aa262c2ab8578815b4cec525855709dd01967a1896b1495014e1c581d3000e01dc55282792372014c007832b065a073c03288ad015a2a1c87d803b08ae07fc05d855709b902b6062903280ef074c1c5800700ee02b405f867f150e24f41968377129640cc0e780c584b248d205fc07713160e1449c40ad80ee003c4c68385127501de170800f028a03140e980070ad201dc0568f671e2619144c440ad815a3c4405f8f6b0c82262205fc0db096d02b64c486450c7e3c5c11f80db1fba3c34787841507c61cb428c4077828a0314170838b00ee02b433580bf0c8a3f4a056c38b05c2051406280770cca074c0038f411eda3c4c1f3864501ba1fc43f780c9015a036c7b982290656054c525835900a6019433a900c81931fbc3f884b11ee608a4195812102a6372c1ac8c22815b0b84056843f22f63d8421e895a815b0b844a88f5d22f602b48a68021054e221a05fc66b028a0e2c49c898b024246542bc40779e7a19ac7b340458a7211c489685ca806f051401b4011827a2f5c0a28bcb00222f542c28bc901ba0f9c1138141175200c409284bb20ca01147fb8bd28023051409e8bcb1792089c5eb8141171e01dc5e181d1001e00445e784b909fe0f0c5ed856f0cf612241d78781169a2aa45bf8521224a13040a886d08023051409e8bcb02820494194870f0d621cac25c81d1027a2f5c0a08ba9024a042400885db082610ac1128bd080ef01dc0a084b880ef04f403b80b5035e10ea047c3e70d3e15542474077827a01dc0478bdb03662f3a047c13d00ee001c5e481d1172e2f5c03c8c1917aa19142c283af029618e203bc1ad035601dc61881ab185a06ac09e843b035604f40a480bf185616142af407780ee01e41574089939a2bf2043c3c9037206ec0d98c56810b06ec0dc8c6a80f732040db8d6880933dc40db8cc4807b46ac8a540378716000c01e842725420cb401b894f01ce12cc02483b50c324c0c40a86568093000c01e894f25420cb4035403d80f6000c978838b065a003c0429351011200f411b8086807b000c978803d00a212e201ec38b00064bc403d800f065a02149a88089000e2a9406481cf009211dc01e80d30196061c04781d301b5032e50c8b25104a2d5201ec0d3007a1ffc50e83851409023e35086bd030a2352044c32d00064bc41c5800701d2031408b808f011103162c8931281130e2c19681cf01d20214062800325e20222062c00326a2003c03d838b000e4ab498981f7121a05c2044c2e10971012603d80030716001c044807501de03dc024885110aa2a9423d925b079d012604480ef03a60cb403d80030716001c06289750092003c059808526a2083c0b840498716031410d800312ea22b407b808901de074c196807b25e202149a8837b1976) (ReplayFast.packedGroup 6 0xfcc40d804702c62df4030863f02fa0c641a1825d025243845b940d386c20d7c02e8389000e0914087822b01a611a409d83470bde17cc15b930d13320c3c1b6422b8f860f0c97a88eb01fa1d5427982890286148c2b284b70b5e3e120ffc325098e10dc25d417980ba001c122810f070a05e4041801f25ea0f0c84b4179848a01740bc81bf021e0e140038683039a08540e5c9e71d2d06fe1bc86830d02099a08cc119188d05e60bc837f00ba14c40e5824502963e9c3909059021e1b3c3e78fbf0c420c0c04081cd037d072e0bc81ff06d6072a0ffc22f0d0608b20e5c07b06fe01742988245240e41643e7836505921a0c199417986fe1a0402e85610106007c055c4f1097101760bc813b00ba001c3e18123024200842bb820d115602ac57684891136003a0bcc05d000e059e08782df02ce360c1e881ff0d0a02020b3c1cd048901761a98121075e0d4c00381ed25ea059c188805d01362ecc08b8d79045606da02ec353000e07b4188816702f201ec1c4800703961e042ff83610576017441981a70739059e00381ed25ea0ebc1a9838902ce0c4600f875502f30d7c3c04167821e011c1d281671766265c0bc831117b50e960878167008e069c0bc809a873b0aec8df8c5d05e6274a1bcc78505710d4e1c4800706a64bd43e18147021e0ebc00f8781070a0d7c1b08b4d02360a242b189b7178a0dde0d38bda86a701c400381ed0b66048c01080c121020a1a1a8c0ff226d0d2e3c08587021e0ddc140433b89120294205872686672dd41b2821285bf043c08d808108061a1415542dd863e0e54341835284c34494040811b1b9a2f6c1c281e6849f25ac1a18351090a12640da8cd2817f4cb405f424d82c209da03dc07b0739092e134852484530cac01b41e9801a0f741cb41d986561002082c2df017a175a065c2af0521019632d879f046a0192064c64d03d23022024c0491b9502fe5aa8555167901ee08286850d060aa2009c99f019601ea002c589048a004c0648005127a009c89e811b03b202fc2ad803c817f004c02180bf081d07660028027002624f406480230086103c17084c50cb6171c4c3824b120a02fc08ec1d924761082002c0130192262c1148007127a44f408d811d05c2131400286451bb9047600980c91316064c4aa895f008617f4011869107d226044c3904d0ca60472064c013008603344c585fd0192257c0c98955068a1a4424e849b1302261c02586531e5e04768fa80d68193004c207893d00863ee405fc0e912e5004e20780bf075e004c06482e506763ee417840c98cfe24e408e8013017e0ebc4c180c902a60dac195824d0f8e409c7dc896f0a9242a487385c512a1093633f89391306189c2d540c98c4e03243e485aa819303242558fb912dd004e05f83af081e198c199815305d20b7433f91230caa24e43f787f112b610541bc8553257a1794127824d0f961f24130905720e2416c25684af00261d8c4c1811b209a0f1418d915b09a10b7617282d9054217341bc92bd0f96415c16e8f2f0d22066a199c11d06d6030a123c59f05b90476207811d127a0bac48a8247074a09142f483330e3e1c7482b907105d6010c08d80e9063625cc1908fb90cb6257c98b8986823b0914207834b082e19fc4ad8911023a091c20a8938882f103c17785cd0542091c1728415069202cc29390df0b8910561bc9315201d0d2e1a58fb905e2103c19d82e486973ee433f840f023a25bc7f0837f0695039e2fe80e6881f252c4a3867f0c1d06fe08d853f037d067672d8d8d033a3272200c35f00190fee86783c087e7011c2c1816287e344f45f743ef8e8e0d1a124c53f039a09221f6c4ab16b50fa64c085c9130d09ce000827304a507ee0fd82aa866b0cd413f868114610f8e104850b0261027604e86ad05890c06180803687bb00dc01141b7836e19e2044c5430a8a02221ecc03f12f509ce09d827287af099c1758294879318742ee43c7908e15b444d43b58a1e162c71640c98cba4452007c00f0191082600782088103003c040414f801e053a1d6c00f0dc105ee007817a8757003c2294105801e04121d2c00f26710186007806080cf003c033439f801e235a150c00f05410e760078a808167003c059439b801e103a1cac00f26750e4e0078c408723003c4f6428b801e0a2a1c7c00f0f510e36007887e86f7003c5304375801e14121b9c00f0c010dc6007929086a7003c525411d801e04721a8c00f12510d3e00788fc8687003c4784335801e23d2193c00f12490c9600788968647003c193431f801e210218cc00f0a190c5e00790a4862b003c31a4313801e2e12184c00f14350c1e0078b268607003c5bd42f7801e2372178c00f12e10bbe007891285cb003c49d42dd801e261216cc00f13110b460078ad8859b003c53a42cb801e29b2164c00f16ed0b0e0078b7e8583003c50542bf801e2ada15cc00f15c50ad60078b4a8563003c51942ab801e2d5a151c00f17150a660078b52852b003c5594283801e2cea13fc00f145d09e60078b3e84db003c4f94267801e2bc212dc00f16dd095e0078b8684a3003c1b9423f801e28e211bc00f14c908c60078b1a845f003c4f1422d801e27ba103c00f0c35066e007897e833340f41a3418b8316066410381ec8317062c0cd81a7036637c20cdce8103363882114c9570592257a0ccc5b322f6)) (q (ReplayFast.packedGroup 6 0x2e042118004809b015c1028587016a01345aa8b7d000a077c211404d840a0bac05a804d1692046c0028355029609d40bc8321038e012a040c0a315ae08145b6838504e2020482c87cf06ca2d92040c205010202d2051c20516da0e141388b43016a029c054864b0caa298c5b283650f9241c476880a281530c841028b6d070a09c45a1811b016a197432d85c716ca167c1b287cb0f8e415c7c9876d0f62287c18682590f4e0d1c26187c31b91029e1028b6d070a09c45a1811b16ca0d943e4907106360c74173820b14c6028e8798a1e8103108c4b7406d8c5a189c59b404f816a44044c5404d8d0202d200acbdd009e005407990c5047202a41db804d028201b4818804a809f43840278b152461013e862916721c20edc08180e301e608e42e381e101461a440888167009e03ec08680fd009a19642ae8b751fa2167c053810f016a195432e82e707fa0bf437e86a3032a0fb404040a78aba03dc0728536809f03cc0f783bb014e26ec0274167a18a171c07190e10d22044405a835b12de256c5ba875712c9044605a8a5d14c629c45298a6b0a060b8a051c0e3016a044418b80a306b2054a088c0e3218a43842e380b5022229745318a7114a60b8c2858152822303cc86290e103c21a4405a86550206171c32e8b750b3e020408782e705fa1c0437e9057233a41342558b2c81c70eec07980e3060a12ea071c00d0cb2431205ac295042602d407182990222059c13f40e38532155c088827f226a1f1c5c0838504ce0f5c07182b28223068c05a82990aae43cc195826707ae0b640a58179038e0734181851b068a0e6c32d84b907ee3edc08881f9045905e61c28f9f0b7e1b2c2f09210816b0e1414c8557059a0b9c12b839b06ca1f243e690710d9e413c768820104fe068c0e280b504ce0fe416c40b586060e142ab811b05b207347cf81c3029202d4819817905890716173838502363ee414191130f961f2482b907106360c8432d931704ad059e16c81a306be059a0dec557038a3e7a0d1c21b05b2068c0de827e838b16fc36585df0c9106f61c2829905b2053408d81bd073616fa0dec2d9038e073418180cd05362a8c11885091b95068e1c2821b053212ac2ab814d0ece0a0c3178fd90b7e0e3428481c721c608c20b3c1670292410410a91a882cf155c89a87cd0d9e18bc1c2811b0b7e07140e680b906063ee414140e382960b6205dc0e3017632fc0d18f4281c73a0464581bb1d15034e00380cc818314cc08d82e48177069c94c40b1866a02c202bc1bf00ad02c61a78a24813f0d1486b865a80c3410417091a880bb017415a86830555017633f86851699012e08c800c805700440e5810f06960e0402e804b00562ccc5a6402b891215840ec807b0caa043c08d8dc100120d84122922b1b4e00ac1cc81ed05fe09246c88b5f13ca09ac0c2404b821e0d2c0ec807b05ce004432a81cb0702017412280610d0a17f45a6811b013e14c42b2804b0f2e19b458984ff21c2410c88e836316e6279405880e30d99012e12c9265020a07643dd87b50dfe1b240588321006e012c17c91191e92040c25d83b9040d02c612c800d00120e642eb81c7016a0d1c0a481bc813f48940a490cf16260c643cb87bf0d8a027c88c80b113ca26dc1bb8a7e813f071c01b818f001a0d844db4061848a043c5be8b5501760b7c0e6851100c248941e890cf02b248b413040618aca08540828d8126ca12e2022c13f224d00460e5810f06960e0402e82c30022096c29c81d90426091491581cd06ea0534015911904da01141a185a101a607f472e8e5f078637a2015c25903b2001c01b90bd17fa3ff41a382112469004612c81d900f60b0c109810f048a004413c848700c2001c01b902f217a4d3c1a3935125e21a6440d8bfd1fa200ac15183cf0a7a0f1415540618586004413c8543048a073412c81d900c200241cc83ef0aca059a030d119206600341cb8e8b09e21832008c2c3048a07340ec810500224464136809f00c240cc00683cd0f1a2134060409f881618cc12c81d907320b1c2eb83ef16c645ec16f88e91ae5004612c9265020a09140ec82c30426001c01b902f217a07542eb800d0cb645ec1b0826d05be004404f8feb0685072e1c2810e81833a2c2b78e86812f030409d8301033e03d403385b10b2608ac0e581b91aca35746b380971ab5072e2d88593039508ae2d885931ca2392c70a80971c3d07fe6ab8bc304d2356a0e5ce351c1e38dc04b8e1a8183030406181e88183000c09d85b10769000e00183491402000c1a4818a80070d242d884cd001a05041958002812f0f9c2d88569044e025c0109361236d025e11380e1252a030422482a5012e1f120cfc8b10b6105f61c283811329058e48d818a80a737047a1819f1d15009607080c1004a0084029411980120e62069c31304da0794154400980c20d2c004405d866a28a2004c061000e017400480d3023204a43e18286825311a4856886c823305e406982c3000e091402e84ff0632142c589885f16be438497a909705120c42069c17900c2001c02b8245029601740e68df3215a072a02bcae505022bca004c0070712017412280610696043c004828f0231002623e805700120db4603813b182900268568009212d01860bc805d0712001c1a4835f06c2034c03d8057021e04642f7834703fe1f0c8e982e7048a) (ReplayFast.packedGroup 6 0xfc06f8029027e0032014c013017e00a201fc013017e478c4094029a2f60322009c0810052004c02a8005006e001c04391e3027a014401f808f014232a40d98c74811f31f40d98cc0807f00fc0d881bb1c36383c71b827d19ea20dc11380cf027200c4322808e810300a40098055000a00dc05f80811c3e38b46418251007e098c0038e3b1c2a39440da82ad044e033c6b582d523c604f437c8cfb00a200c428e8e4a810300a40098055017e020465f81a91b8204f400380511e1202847a640818052004c02a8005006e094413180070b7a478c09e8051010206bc65880e399a6028632280148103331c4b58f2b1e2a3dbc69d8837007e1b9c11380cf0062304a014c0150026015400280bf014200a471682510102001c3494029800a015401480a18296019c02b8ccd028900a60098005006e0034128808100aa001c04b917b005249543228e348103014426288ab0bb610c4233911d251100a600980bf03720204003859303a204843238d648027004c01485b1097100a6002801300aa00dc2ca80a1092e124c0e882af0972044c014865b0ba2463c25b40a181c2015427c9149252a008402a800503a2044c1264013800e015400280370cb6028400986230fb615ec3c085c30b2a074c0e881868143478c25c405581c61644003801507e2001407180a901ce159c12881d103a6001c1708591006e4804239865b0142110c25c8113096e00a48c781f300a9028614280a110061ab416340e781c600540e980070b2244f45f7920125f5038e0028037001a005407185648103020400840e3800a00dc12880e30cb640bc85e80070ac2217c2e98613008a14847cc85c117dd038e002902f217a00dc05482510cb6038c07092010aca29342e940e3800e4b242b240d780f60bdc83240bf802a00141a480d7017e038c07380e9071e153c2b3858081d3035c1a4800d065a0cbc16e81350689039e0738779046d039e1ad834d05a1038e0a5814d073e0d6c52040d7800a00dc0ee40bf81120d2400280bf10f20b8416e40bf8166001406b838f017e02e414582db05ba45ec0448349000a0b8438c91e30efa05c425b40bfa2f6022400280bf063e0b8410f818302ee31c205fc0bf01af02242ad82dc817f02242b48564816b01ec15c408983160224058d17b0b6502262d984fd08ba0224045d1e303d902261a48aed20864c9c002889b108e022405a83708113022c298800515da13dc05885430a8a02240a58ac6816314c42b48aed0a86151412880b104f1022e29880050116040c19884fd08ba0832045c531017e022c075820c817f14c42d9853109fa11741e34089839a37c4003853120862bb427e85ed0bea10a414f808917c902c60048aed09fa2b1c0a285f1223e04ac50b40a9818a0012040c08100f702a405f8057002a001403d80b105d2052c5a6878115522de420381970e3a41641a790710f8244a43cb8321162600348678251223a159205ac531000a02d427f85130912433c27a83c10816155457c40bf81622d7a05ac0b51592155c57240b5863e02a400280b50aae29bc32a80150bfa19b43da8faf0d2a2aa205ac5311682296c05a90590f821e5c1fd40b58296076c5a640a9815202c633f8014815300141bd80150d0a29bc2fe8655030a2d32053c1fb261209b2051c90505a60bba040c6850029013e51581e513fd01363998706803319cc36d917c802f048409180710745005605a801700320054285804e803302d400c804d06aa013a00cc349016a013c1ae8aa5003101f62a6876680db06e40db404d809a2bca027c04d1315006602689f0802b01344c5804d16aa006400b814d009e013405a8455030a1dbc32a86530d8e29dc5c1818f002a079c10281f501d22bca00cc04f009a005c05a81c7039a2df40668b55030a194c3448019068a1f4c10282911546120422f872b0236133c1ed8dd4809f013405a86090c060062026c04d040a0e1400b8551009e0d944c1404f816a013400b85510f8e409c027801500d9013e3e390270f961eb402780b5009a005c2a8897d01ce194c029806d92a242a44b240538a4e035c011832f065a01ac1a2404f848a01361028385002e154405a850b029a25e4340919f0f6a013c85d804d14d606fc8798b491fb202c2026c017016a142c10283850aa205348cf87b5009e42ec2708053037a071c0668aa3043a057c0ec804c80a7005c05a850b040a0e142a8814d233e1ed402790bb12f229740ec8acc809f15442ea85d903c5013605a8205070a005c285814d14ba12943138a7080332c7400a8b82802f020400b851b09723ee403680190eaa4bc4144801506dd006600b8081009a146c0cc40178102013400b89e9042a489200bc06d002e0d8c13d804a802f013400b836101021f0c290821524420134040932b040a09841224017809a434c10287c3010201b49958019009e085400b404f80a6058c5138385009d0066026912500da46e4040833f00fa17bc1d981fd21a64cac102800725e2109c00c821504de05f422b406d83b2013602680811f720814053804d0b0e020428d84b715461e6c0368b3d023605545c4406d817e0814053811b0b0e01b456191130f961f2482b907120b6028c18d83211572196a051c64f25de134a036c0a7040a02d403680a30b55029e0268081040a02d45668b551f722c9488980a38f8e))) (q (q (ReplayFast.packedGroup 6 0x4ec05980270ad206bc0118005004a4c3c62a8cb900b604cc08386b70216003403783670ec6327c1f58b9b19b1016e0d78cb119ae13140714003801e005c0e88027016a06ac0078097002e008c0028073014a016c6d9800302fe0384037836702a60bcc0328d90814b009c00b819f01ea029420740b5817a025c013807322f602d400780b3002e15a46e68f1501f203540118f2b044e02fc05d805a817f41ec0b28f5f1ec64d644b58014817b001c00b4097804e01cc8bd80b5002e05d40b6874500b6001c04b40b597b606ac6184003802e01cc8bd8027001e02d40b98002816b0d240a8400382de000c5df40b38e8204ec059802703ee45ec66a81af1edd02ce00b80271ede06bc66a80250009009e059807322f6005c00380b501ea002c17680bd1c7638546b58e5117da009c33e812d01aa000c716838b060a387c1258e04817b02d4059807300f2005c00380bb012e0f8c00040bb81ea001205ac0b300e645ec00b8007001e005405a86931ad6394402d84c5081a09dc1f08e44816b003c00b80b300e600548bd8079000e04c410489610a16000426280b50c8a208c71a40b5a4aa06e46ad40b3802e003c058c1d1024100960128259011d02961bf8368802f003c2cb80cd001f005c00280a50b6645ec00b800f027601e412984bb113210ac1e38286802f02942d9800f2262005a052d13d001f07b4039917b0b62003c03c800509120d2c43a400f801e40cc0c5807300be43ea007c07909120d240f680730b62003c3a284bf02020ec4191400f83da01cc2d8917b00f2003c015887480f313f403c840b08224a5489e807280f307b403c9225001647e409d8405057901e61328411005a04ec153811f00f20294912800a814b0c2c0f884ba803714c424480a515da02c432d9351000e40bc00a80b5003602cc02e853f0aae17fc05e8aa8816b14c4052848915da005400393510176170c006806f064e02d429f8557017b046c3ef8da28177122405880a50a6240bc32d811d0a423e6205ac05d002902ce0528489081614c486986330bae45543c580b3017a0cea059c42522fd02c629884891f3a0292054c12f024e35e2036cd3b19f606bc62a4013802601b2050c10309fe12e2043c6e9103d01b60368c61034a35e2039c08701b5017e0708071024203bc40887db00be01c409080e10fb603bc40880ed00e64c3c10882c50b0a17fc04140998912158404ac085144d023e9a8834681171e3451b40898dbe28ec1c089fe80df0dac03740858a6a271a037c361001500e6072806e80674c14014c8b50071006e1b0800c8017002c0af80330a36006c817800b02be00cc278802904a2001c9788005006e496c4ba85212542196c25d83d3081245cc9a880150c520a747cc91ad22a202941274055a5e202aa024c049010a335c0da8de28067006c13d800a805302a400dc01b072e0014005801b006600a41ca80b302be0b6c8a983ad051620941c7840b00aa478c51390890a8a0c7a02ac223031a03fc04c809a8067005400d800b02be00142788055001a1e34306803305b605ea02ac01b072d00e68d08d76805302ec56a8adf22f603f409b401b8072002401480150036001402a8f8f0232190432c8c3280f71d1c1cc405580720d2a028c39103f500e6014801b001600141a284c500720a448e9905111d500e61a284c50b2e01e41a284c50052002c0af855b202a024c3e18146806b23b41d3402980520d14005815f00523ee43aa901521c20a22014c00b02be00a4278875500e201e44ef84b7006a22ac0e484a8806b002c014815f09e212dc00480fd02b602543aa807913be006c128925b08860ef4309829d23e2050a014c00b01fa056c04a8ad50eaa049403880790f1a478c00d815f2112433c01c8c5d1256002425484b501b21e3c1e48227006a0f94495820d01ad007622290968037002c8bd8c2517ee0264002801b128204a404d80130a69006e005917b184a4bd41cc891d04a20a4c5fb826312ea270440f801d019e006c3f18e8f033a35e41108127201a190432c8e9a80374bd41cc82850035007697a8399050a323400dc5c3238207aa009c06d034e06ec62c400b8026002c058801c801700740148251050a0a5c00d8051001617c4231805480a300748bd8015000a006c170802904a2007414680131016478c3be401b803a00a41288285052e014400d856480a300540148251003a0a34009917b181e1df200ec013000a022c06f825300a2007400985b2803b0014009808b003a14c404484890a62094c262859880a314c4170807b00a1022e00991e30116007429881ec8117004c8f1846880f7004c00e846900f6176c09040818472174a03dc0050026094c21584ba803b004c002801d0116226a00ec01d005100860c0816b0405007600e802108ca117402ac8830acd00860098344803b0014009801d04a609cc004803f15fe15fc05a80150042052c32287d88043004c00280b5002a052c3228df4803b004c00282e100aa00748f180511832468c1fb8021054e196a02ac2e1000a073405a807b05960054161848b056900761708009000a004c00e80b5029637b400a86410c8a37f46fa83f71831007617080090026001400e879d00a230641fb80150c822122028c009113e005200ec2e1002600fc1c1801d03561bb201fcc190a02468a014c013000a) (ReplayFast.packedGroup 6 0x46fc37d8328804f0cbc3228641007a00e46194021803a003c004802121e62ac48a9803700a60262010c01d0012003c0088021224a001429191571339008600e800921a5007600e8021001e004400287c3004e001c8a980290a46455c4ed80c711d500a6002806f0065009e0138ab100de07a2013c00f000a1f0c00e8021002200a4965884f079a276c06180268053003c002802100220d7c014807103a61d5484b922103a601d404988ce80530d7c00780050f860074010884f079a009c04588ea804f003c010827a80473d8406e401d803a0084007825921e6434c014802303a600ec1ee92350cb648ac8f54023801e008487990d30052007400287c300da01bc12c85690022008c03881050eaa159c84b921f22f607ac209886d07aa021c48e8fd1128200c40548fe3033a3a3c646909304420f62011c00f21a6001401090f3005201bc00883cd0116425a00ec01d0042165a00ec2fb001e48ac00e800f00424d44024800505f600442ca9125008a48e411283e30795008600782e105f613143a980cd0042005400382fb002225ac011865b152a0582010c00f05c2033417d922b003b016c8d6400f804e003c1708002801f0044015801d001e00148bd80f5043a0084588400f802200140078090805704ec008913d0122001200ec0270022188c23480070b220072013c003004e06642b04027802a009c0048340804f2bac0018fab002200ac01390bd205e4c4c0b48f9911a605042158241020100ae002801101064c3c7d586ed217a0d1c007825904be2fbc1089229027624dc1a7402780060014219836d027600fc2344011802a009c008834f07020c9a013c043006a0054008804507160d7c1a49125000a0bec009865b004e022419c85c70cfe19540158381143a0614511404580460032021c035052100de3a388bf20a100d601a8011006e00341cc806f013d00de01a8011000a04fc1a2806d216611a201ac011000e07440e98591000a0054114865b03b2009c090800d0b8e02241a4806f1f760194009802b070a05f41c08819143a013c322811b1b0d00ae10780ad048619fc5064013800a08a402c865a8023096401a8013000e0044069802908d206640344029800a001c02a80070b2d004600982db002a004487980050cfe0dcc015401d97de0052009c259005200741a48013011e00aa01ac7c3068d007601483490026096402583ef0055004e01b80cd005201bc02182fb006e000c0318005002602341a8815d01fa01ac0d381b90069004e014806f00860bec01b800300c60014009813b0039010e1708037008a0e648798015065e010c0cc875502b21964030804c8087159c00984650b3500de014803705c200ec915805a807701bc7dc81990d32010c00a403780060bec907805a8053001487980c5072d00460088029006e082401d8069011a4d6c23e815d01fa01ac8e982e10b3501ae00280cd213501a6001856708ca0d1201dc259068e004401b87c30076005a02ac06d068900a60348037002200a40cc803b80760d1201bc03700aa01a617d8011800a4d6c03490f300d60d5c0084055806e43cc12c8055068d01ae1548385047d01a6107838504d900de8798005006e48ac006834900b60042031c47d1286004e00985d70ace0212030c00522f6468c2dc4027804e0afc1c082b080a70014004852323624abc8de8053109a07640894053800a005c09d818c80870b840cc803b02b200140e8800703a6109c3d78607058a1ab425f4005800a0052014c2e105f5001600288ef00a63ee417d82e1008619fc4b4893d023601a403090e50076018c3358217000e43040148db480d323bc0298fb90326010c33f895509c201a2021c00511de014c7dc84e10a66010c17282a1075616ac1c287c920e207640a982e722520c84006806980de01fa029c00500e6014c02186210a660b942d587c920e20bc425587c7070a0304034831511de0bb41738de72252066c19082470cb608d43d385d101960abc17a82e1068a003455184b708c6116c03781151b19014e33f893d00d6054c173865512d225cc255831511de014c4c0869112aa0efc61c40538cfe24f4173865512d212ac2fe88ef0b3a379c35187690ef630e4029895480d707640024069800a25842b3800302921f0c035806900e707640a9406b85e214cc02182e50b9a12ac1c2807c80d30c5433f865512e625a449e895f0956046c17383ff172243c48d3405b84b2001c01181d30cb60d1c8f59234807701b42c8801500b60e64197832d007601ac09a867f0541016e036800501e24494039865b00d208f486b865b07ee16443e181470ba603f4348805a80e708ec1c490d280db474c2c882e100da00ce0068747006621b40c4808701861e32036d1d30b220b8403792390f8623ac07e920d0732196c86b829b00b7196c1fb85910732474c77f8fb908c6483c8a580d1059d01363a38659123a190402640238452008a01ecdc703423a4a013c387070a0b02012c86d0142021a00bc0130129003e1a385ef0be609649444003802a005c0038027000606cc0d6800f0162368c01e84c50c8a371a001c05b004e000c03c80668007016c001813b004e005c012808f00da097c12a816d24522e9c0d78c3080b70014001805b002e001c78a808f04b20954482801505a6028c33f891480b7003c00b8003000e)) (q (ReplayFast.packedGroup 4 0xd14001800705c2196c601830111a9000e007800300110036004800d0b22003c001400d8012003409d8010801b0a4403684c50e32094c037800c80230024148800900da00445f885668023002426284fb08ba11a2006c06d098a10d4057846309f6159a004c009001a006481790bd0452004432d805f0ba64d948c0830a8033003c005832b00950026006800902920d24007800b06560c9c02b834b07321a5400c81c700361c6a006c00d0656003c0054019864e046c02e40018002221a00bc9d109f5000e00182fb02bd00460378251001f0044007801d002e001c9a88005045200840ec800d0116196c0378427003e075c00c83370975006625c83c300363cac69d8c311d9a3c541348018803f076400282290cb600340378b9b02ae05640168427000e022c00884bb0156006c1d0801e804348ac0078753002e0014114801d205e4d44003801103b20034045865b00de07045cd84890ac20f4c00fcf151b9a3cac69d8f6f18623b347b180d507be02da00bc021072e01bc010800f00f6003c19e801d004206440088027002e0f0c012801707861d5400f81cf0aca176c0e484b6804f003c0108191011645ec0078015000a0074010819100223e3c84b83c301362ecc01780d5022e3a3c6bc8d07008202a40138109044e41b427680470e26) (ReplayFast.packedGroup 3 0x5002a002400182e109720024001800d068a44f41708141000e004400781d30452004c005865b096e0fd403b8233002e0204037856700ce00045f7917b08e600641c985c311fe0b1c0ff917100a2144c504401990ca38d2008c009001a0d1497880fd000605240a08007227a071c1708531001e057c56a82d712ea3ee425b80110f3619641d485c707ea47ac41e81d3002601dc040834900de02742e18023003219fc0a785bf09ce0c1c05c83088033170c89e81c7014e006400d8b29158e2a4410c8b3880372d3c31e8a8280330df45068a2b05d61e52008c009001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27942 : (runProg 6 (evenMask 217) (s27942,get4 s27942 0) p27942).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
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
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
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
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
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
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h15 h64 h78 h79 h95 h96 h106 h108 h120 h123 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27942 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4133,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z917,(R Z5208 u91 91),Z917,Z917⟩,⟨(R u117 Z1900 117),Z6790,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2757 53),(R Z7311 u95 95),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4497 u120 120),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1105,(R Z5429 u91 91),Z1105,Z1105⟩,⟨Z2030,Z6928,Z2030,Z2030⟩,⟨(R u64 Z3267 64),(R Z7444 u95 95),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4729 u127 127),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨Z1326,(R (R Z5676 u107 107) u120 120),Z1326,Z1326⟩,⟨Z2350,Z7069,Z2350,Z2350⟩,⟨Z3568,Z7645,Z3568,Z3568⟩⟩,⟨⟨Z667,(R (R Z4893 u78 78) u127 127),Z667,Z667⟩,⟨(R u15 Z1570 15),(R (R Z5853 u115 115) u120 120),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2469,Z7198,Z2469,Z2469⟩,⟨Z3780,Z7838,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4212,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z982 4),Z5290,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1949,(R Z6839 u95 95),Z1949,Z1949⟩,⟨(R u53 Z2808 53),(R Z7353 u95 95),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z249,(R Z4552 u127 127),Z249,Z249⟩,⟨Z1127,(R (R Z5487 u91 91) u127 127),Z1127,Z1127⟩,⟨Z2078,Z6961,Z2078,Z2078⟩,⟨Z3357,Z7471,Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z544 u79 79) u91 91) u107 107),(R Z4782 u78 78),(R (R (R Z544 u79 79) u91 91) u107 107),(R (R (R Z544 u79 79) u91 91) u107 107)⟩,⟨Z1394,(R Z5717 u107 107),Z1394,Z1394⟩,⟨(R u106 Z2379 106),Z7116,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3595,Z7683,Z3595,Z3595⟩⟩,⟨⟨(R u15 Z712 15),(R Z5084 u120 120),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u65 Z1689 65),(R Z6722 u95 95),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7228,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4305,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1023,Z5332,Z1023,Z1023⟩,⟨Z1973,(R Z6874 u108 108),Z1973,Z1973⟩,⟨(R u64 Z2877 64),Z7374,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4633 u120 120),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1167,(R Z5531 u127 127),Z1167,Z1167⟩,⟨Z2190,(R Z7003 u95 95),Z2190,Z2190⟩,⟨Z3454,(R Z7513 u95 95),Z3454,Z3454⟩⟩,⟨⟨(R u68 Z583 68),(R Z4819 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R (R Z1496 u89 89) u95 95) u125 125),(R Z5789 u107 107),(R (R (R Z1496 u89 89) u95 95) u125 125),(R (R (R Z1496 u89 89) u95 95) u125 125)⟩,⟨Z2409,Z7152,Z2409,Z2409⟩,⟨Z3679,(R Z7737 u95 95),Z3679,Z3679⟩⟩,⟨⟨(R u15 Z729 15),Z5113,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1773,Z6746,Z1773,Z1773⟩,⟨(R Z2634 u59 59),Z7254,(R Z2634 u59 59),(R Z2634 u59 59)⟩,Z3879⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4392,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1070,Z5390,Z1070,Z1070⟩,⟨Z2010,(R Z6908 u95 95),Z2010,Z2010⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7409,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4669 u127 127),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1219 96),(R Z5568 u120 120),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2295,Z7043,Z2295,Z2295⟩,⟨Z3528,(R Z7579 u95 95),Z3528,Z3528⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z4868 u78 78) u107 107),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u96 Z1528 96),(R Z5824 u120 120),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),(R Z7179 u95 95),(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,⟨Z3730,(R Z7778 u95 95),Z3730,Z3730⟩⟩,⟨⟨Z864,(R Z5174 u120 120),Z864,Z864⟩,⟨(R u4 Z1828 4),Z6767,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2729 53),(R Z7284 u108 108),(R u53 Z2729 53),(R u53 Z2729 53)⟩,(R Z3993 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4157,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z932,(R (R Z5218 u91 91) u120 120),Z932,Z932⟩,⟨(R u117 Z1909 117),Z6803,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2761 53),(R Z7323 u95 95),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4509 u127 127),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1114,(R Z5452 u91 91),Z1114,Z1114⟩,⟨Z2044,Z6935,Z2044,Z2044⟩,⟨(R u64 (R (R Z3289 u32 32) u60 60) 64),Z7449,(R u64 (R (R Z3289 u32 32) u60 60) 64),(R u64 (R (R Z3289 u32 32) u60 60) 64)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4754 u78 78),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R (R Z1337 u89 89) u122 122),(R Z5683 u120 120),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨Z2357,Z7076,Z2357,Z2357⟩,⟨Z3577,Z7649,Z3577,Z3577⟩⟩,⟨⟨Z671,(R (R Z4899 u78 78) u120 120),Z671,Z671⟩,⟨(R u96 Z1643 96),(R (R (R Z5865 u115 115) u120 120) u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u64 Z2473 64),Z7204,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4248,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z989 4),(R Z5297 u127 127),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1959,(R Z6849 u95 95),Z1959,Z1959⟩,⟨(R u53 Z2818 53),(R Z7357 u108 108),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z270,(R Z4597 u107 107),Z270,Z270⟩,⟨Z1134,(R (R Z5493 u91 91) u127 127),Z1134,Z1134⟩,⟨(R Z2082 u120 120),(R Z6973 u95 95),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3382,Z7477,Z3382,Z3382⟩⟩,⟨⟨(R u4 Z551 4),(R Z4787 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1420 u32 32) u60 60),(R (R Z5724 u107 107) u127 127),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R u106 Z2386 106),Z7125,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3632,(R Z7701 u95 95),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z716 15),(R Z5090 u91 91),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1712,Z6731,Z1712,Z1712⟩,⟨Z2582,Z7238,Z2582,Z2582⟩,Z3837⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4353 u91 91) u120 120),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1033 53),(R Z5339 u127 127),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1977,Z6884,Z1977,Z1977⟩,⟨(R u57 Z2917 57),Z7384,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z334,(R Z4645 u127 127),Z334,Z334⟩,⟨Z1178,(R Z5552 u107 107),Z1178,Z1178⟩,⟨Z2196,(R Z7007 u95 95),Z2196,Z2196⟩,⟨Z3460,(R (R Z7534 u95 95) u108 108),Z3460,Z3460⟩⟩,⟨⟨Z599,(R Z4824 u78 78),Z599,Z599⟩,⟨Z1500,(R (R Z5798 u107 107) u120 120),Z1500,Z1500⟩,⟨Z2413,Z7160,Z2413,Z2413⟩,⟨Z3684,Z7750,Z3684,Z3684⟩⟩,⟨⟨(R u15 Z759 15),Z5136,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1788,Z6752,Z1788,Z1788⟩,⟨Z2667,(R (R Z7260 u95 95) u108 108),Z2667,Z2667⟩,Z3883⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4408 u120 120),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1088,Z5397,Z1088,Z1088⟩,⟨Z2016,(R Z6912 u108 108),Z2016,Z2016⟩,⟨(R u64 Z3171 64),Z7420,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4679 u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1242 57),(R Z5576 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2318,Z7050,Z2318,Z2318⟩,⟨Z3534,Z7593,Z3534,Z3534⟩⟩,⟨⟨Z655,(R (R (R Z4875 u78 78) u107 107) u127 127),Z655,Z655⟩,⟨Z1535,(R (R Z5831 u115 115) u127 127),Z1535,Z1535⟩,⟨Z2454,Z7184,Z2454,Z2454⟩,⟨Z3737,(R Z7784 u95 95),Z3737,Z3737⟩⟩,⟨⟨Z888,Z5181,Z888,Z888⟩,⟨(R u4 Z1837 4),Z6773,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2736 53),Z7293,(R u53 Z2736 53),(R u53 Z2736 53)⟩,(R Z4017 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4169 u115 115),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z967 u91 91) u115 115),Z5233,(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,⟨(R u117 Z1917 117),(R Z6820 u95 95),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2785 117),Z7337,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4521,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1118,(R (R Z5463 u91 91) u127 127),Z1118,Z1118⟩,⟨Z2056,Z6940,Z2056,Z2056⟩,⟨Z3331,(R Z7454 u95 95),Z3331,Z3331⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4764 u78 78) u120 120),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1347,Z5691,Z1347,Z1347⟩,⟨Z2364,Z7080,Z2364,Z2364⟩,⟨Z3583,(R Z7654 u95 95),Z3583,Z3583⟩⟩,⟨⟨Z677,Z5066,Z677,Z677⟩,⟨(R u96 (R Z1653 u95 95) 96),Z6221,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2489,Z7212,Z2489,Z2489⟩,Z3792⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4265,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z5309 u120 120) u127 127),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1964,(R Z6853 u95 95),Z1964,Z1964⟩,⟨(R u53 Z2822 53),(R Z7362 u95 95),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4613 u107 107),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1151,(R (R (R Z5499 u91 91) u115 115) u120 120),Z1151,Z1151⟩,⟨(R u57 Z2100 57),Z6979,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3413,Z7484,Z3413,Z3413⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4798 u78 78) u127 127),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1447,(R Z5731 u127 127),Z1447,Z1447⟩,⟨Z2401,Z7134,Z2401,Z2401⟩,⟨Z3642,(R Z7718 u108 108),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z720 15),(R Z5100 u91 91),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u106 Z1743 106),Z6736,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2599,Z7244,Z2599,Z2599⟩,Z3866⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4361 u91 91),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1053 117),(R Z5362 u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1986,(R Z6892 u95 95),Z1986,Z1986⟩,⟨(R (R u57 Z2929 57) u59 59),(R Z7389 u108 108),(R (R u57 Z2929 57) u59 59),(R (R u57 Z2929 57) u59 59)⟩⟩,⟨⟨(R u4 Z341 4),Z4650,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1182,(R (R Z5558 u107 107) u127 127),Z1182,Z1182⟩,⟨(R Z2214 u59 59),(R Z7022 u108 108),(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3467,Z7549,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z612 15),(R (R Z4845 u78 78) u120 120),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1508,(R (R (R Z5810 u107 107) u115 115) u127 127),Z1508,Z1508⟩,⟨(R u15 Z2417 15),Z7167,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3694,(R Z7759 u108 108),Z3694,Z3694⟩⟩,⟨⟨(R u96 Z803 96),(R Z5158 u107 107),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R Z1814 u115 115),Z6756,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u124 Z2707 124),Z7269,(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3887⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4420 u127 127),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1097,(R (R Z5408 u115 115) u120 120),Z1097,Z1097⟩,⟨Z2022,Z6917,Z2022,Z2022⟩,⟨(R (R (R Z3205 u122 122) u125 125) u128 128),Z7428,(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4701 u115 115),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1300,(R Z5582 u120 120),Z1300,Z1300⟩,⟨Z2325,Z7057,Z2325,Z2325⟩,⟨Z3545,(R Z7602 u95 95),Z3545,Z3545⟩⟩,⟨⟨Z659,(R Z4881 u78 78),Z659,Z659⟩,⟨Z1544,(R Z5839 u120 120),Z1544,Z1544⟩,⟨Z2461,Z7189,Z2461,Z2461⟩,⟨Z3743,(R Z7791 u95 95),Z3743,Z3743⟩⟩,⟨⟨Z899,(R (R Z5189 u120 120) u127 127),Z899,Z899⟩,⟨(R u68 Z1854 68),Z6780,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2744 117),Z7297,(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R (R Z4035 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4185 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z973 4),(R (R Z5281 u107 107) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1939,Z6827,Z1939,Z1939⟩,⟨(R u117 Z2789 117),Z7343,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z228,(R Z4537 u120 120),Z228,Z228⟩,⟨Z1123,(R (R (R Z5480 u91 91) u107 107) u127 127),Z1123,Z1123⟩,⟨Z2065,Z6944,Z2065,Z2065⟩,⟨Z3351,(R Z7458 u95 95),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z500 15),(R (R Z4769 u78 78) u91 91),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R Z1363 u59 59),(R (R Z5701 u115 115) u127 127),(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨(R Z2374 u42 42),Z7108,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3589,Z7670,Z3589,Z3589⟩⟩,⟨⟨(R u15 Z708 15),Z5076,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z6716,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨(R (R Z2505 u108 108) u128 128),Z7220,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3805⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4288,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1012 68),(R Z5325 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1968,Z6866,Z1968,Z1968⟩,⟨Z2866,(R Z7366 u95 95),Z2866,Z2866⟩⟩,⟨⟨(R u15 Z301 15),(R (R Z4620 u107 107) u127 127),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1158,Z5525,Z1158,Z1158⟩,⟨(R (R (R u106 (R Z2185 u105 105) 106) u108 108) u122 122),Z6989,(R (R (R u106 (R Z2185 u105 105) 106) u108 108) u122 122),(R (R (R u106 (R Z2185 u105 105) 106) u108 108) u122 122)⟩,⟨Z3422,Z7502,Z3422,Z3422⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4809 u78 78) u91 91) u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1472,(R (R Z5746 u115 115) u127 127),Z1472,Z1472⟩,⟨(R u15 Z2405 15),(R Z7141 u95 95),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3672,(R Z7733 u95 95),Z3672,Z3672⟩⟩,⟨⟨(R u15 Z724 15),Z5108,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u106 Z1752 106),Z6740,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2608 u113 113) u122 122),Z7250,(R (R Z2608 u113 113) u122 122),(R (R Z2608 u113 113) u122 122)⟩,Z3875⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4373,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u117 Z1064 117),(R Z5382 u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2003,Z6902,Z2003,Z2003⟩,⟨(R u124 (R u123 Z3087 123) 124),Z7398,(R u124 (R u123 Z3087 123) 124),(R u124 (R u123 Z3087 123) 124)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4660 u120 120),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1208 u32 32),Z5564,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R Z2265 u42 42) u60 60),Z7034,(R (R Z2265 u42 42) u60 60),(R (R Z2265 u42 42) u60 60)⟩,⟨Z3491,Z7568,Z3491,Z3491⟩⟩,⟨⟨Z645,(R Z4851 u78 78),Z645,Z645⟩,⟨Z1518,Z5817,Z1518,Z1518⟩,⟨(R u15 Z2421 15),Z7175,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3725,(R Z7769 u95 95),Z3725,Z3725⟩⟩,⟨⟨(R u1 Z814 1),Z5165,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1818,Z6760,Z1818,Z1818⟩,⟨(R u53 Z2724 53),(R Z7278 u108 108),(R u53 Z2724 53),(R u53 Z2724 53)⟩,(R Z3914 u91 91)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4481,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1101,(R Z5417 u127 127),Z1101,Z1101⟩,⟨Z2026,Z6922,Z2026,Z2026⟩,⟨(R u64 Z3220 64),(R Z7435 u95 95),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4713 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1311,Z5656,Z1311,Z1311⟩,⟨(R Z2345 u125 125),Z7064,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3550,(R Z7634 u95 95),Z3550,Z3550⟩⟩,⟨⟨Z663,(R Z4887 u78 78),Z663,Z663⟩,⟨Z1566,(R (R Z5846 u115 115) u127 127),Z1566,Z1566⟩,⟨Z2465,(R Z7193 u95 95),Z2465,Z2465⟩,⟨Z3763,Z7827,Z3763,Z3763⟩⟩,⟨⟨Z913,Z5201,Z913,Z913⟩,⟨Z1871,(R Z6784 u95 95),Z1871,Z1871⟩,⟨Z2753,Z7303,Z2753,Z2753⟩,(R (R Z4047 u78 78) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4141,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z922,(R Z5211 u91 91),Z922,Z922⟩,⟨(R u117 Z1903 117),Z6791,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2758 53),Z7316,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4499 u120 120),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1108,(R (R Z5430 u91 91) u127 127),Z1108,Z1108⟩,⟨Z2032,Z6929,Z2032,Z2032⟩,⟨(R u64 Z3272 64),Z7445,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z440,(R Z4732 u127 127),Z440,Z440⟩,⟨Z1328,(R Z5678 u107 107),Z1328,Z1328⟩,⟨Z2351,Z7070,Z2351,Z2351⟩,⟨Z3570,Z7646,Z3570,Z3570⟩⟩,⟨⟨Z668,(R (R (R Z4894 u78 78) u115 115) u120 120),Z668,Z668⟩,⟨Z1571,(R (R Z5859 u120 120) u127 127),Z1571,Z1571⟩,⟨(R u64 Z2470 64),Z7199,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3782,(R Z7843 u108 108),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4237 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z984 4),(R Z5291 u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1950,Z6842,Z1950,Z1950⟩,⟨(R u53 Z2809 53),Z7354,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z250,(R Z4589 u107 107),Z250,Z250⟩,⟨Z1128,(R Z5488 u91 91),Z1128,Z1128⟩,⟨(R Z2079 u120 120),(R Z6962 u95 95),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3359,(R Z7474 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z545 u79 79) u91 91) u107 107),(R (R Z4783 u78 78) u127 127),(R (R (R Z545 u79 79) u91 91) u107 107),(R (R (R Z545 u79 79) u91 91) u107 107)⟩,⟨(R Z1415 u32 32),(R Z5718 u107 107),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u106 Z2380 106),Z7118,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3596,(R Z7688 u95 95),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z713 15),Z5086,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u65 Z1692 65),Z6725,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,(R Z7229 u95 95),Z2560,Z2560⟩,Z3830⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4309 u127 127),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1027 53),Z5333,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1974,(R Z6875 u108 108),Z1974,Z1974⟩,⟨Z2878,Z7379,Z2878,Z2878⟩⟩,⟨⟨(R Z329 u79 79),(R Z4636 u120 120),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1174,(R Z5538 u120 120),Z1174,Z1174⟩,⟨Z2191,(R (R Z7004 u95 95) u108 108),Z2191,Z2191⟩,⟨Z3455,(R Z7522 u95 95),Z3455,Z3455⟩⟩,⟨⟨(R u68 Z586 68),(R Z4820 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z5792 u107 107) u120 120),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R u15 Z2410 15),Z7154,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3680,(R Z7738 u95 95),Z3680,Z3680⟩⟩,⟨⟨(R u15 Z730 15),(R Z5114 u127 127),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1779,Z6748,Z1779,Z1779⟩,⟨(R Z2635 u59 59),(R Z7257 u95 95),(R Z2635 u59 59),(R Z2635 u59 59)⟩,Z3880⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4393,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1076,(R Z5393 u120 120),Z1076,Z1076⟩,⟨Z2011,Z6909,Z2011,Z2011⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7412,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4672 u127 127),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1222 96),Z5570,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2299,(R Z7044 u95 95),Z2299,Z2299⟩,⟨Z3530,Z7582,Z3530,Z3530⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4869 u78 78) u107 107),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u96 Z1530 96),(R Z5827 u127 127),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R Z2451 u79 79) u127 127),Z7180,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3732,(R Z7779 u95 95),Z3732,Z3732⟩⟩,⟨⟨Z875,Z5176,Z875,Z875⟩,⟨(R u4 Z1831 4),Z6768,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2731 53),Z7287,(R u53 Z2731 53),(R u53 Z2731 53)⟩,(R Z4001 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4164,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z935,(R Z5220 u91 91),Z935,Z935⟩,⟨(R u117 Z1911 117),Z6808,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2762 53),Z7328,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4512 u127 127),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1115,(R (R Z5453 u91 91) u127 127),Z1115,Z1115⟩,⟨Z2046,Z6936,Z2046,Z2046⟩,⟨(R u64 (R (R Z3290 u32 32) u60 60) 64),Z7450,(R u64 (R (R Z3290 u32 32) u60 60) 64),(R u64 (R (R Z3290 u32 32) u60 60) 64)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4756 u78 78),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R (R Z1338 u89 89) u122 122),Z5685,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨Z2358,(R Z7077 u108 108),Z2358,Z2358⟩,⟨Z3579,Z7650,Z3579,Z3579⟩⟩,⟨⟨Z672,(R (R (R Z4900 u78 78) u120 120) u127 127),Z672,Z672⟩,⟨(R u96 Z1644 96),(R (R Z5868 u115 115) u127 127),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u64 Z2474 64),Z7205,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4249 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z990 4),(R Z5302 u127 127),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1961,(R Z6850 u95 95),Z1961,Z1961⟩,⟨(R u53 Z2819 53),Z7358,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4601 u107 107) u115 115),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1135,(R (R Z5495 u91 91) u120 120),Z1135,Z1135⟩,⟨(R u57 Z2095 57),Z6975,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3384,(R Z7479 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u4 Z554 4),(R Z4792 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u124 (R u96 Z1433 96) 124),Z5725,(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,⟨Z2388,(R Z7128 u95 95),Z2388,Z2388⟩,⟨Z3633,(R Z7702 u95 95),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z717 15),(R Z5095 u91 91),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R Z1734 u42 42),Z6732,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2583,(R Z7239 u95 95),Z2583,Z2583⟩,Z3840⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4354 u91 91) u120 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1038 53),Z5355,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1982,Z6885,Z1982,Z1982⟩,⟨(R u57 Z2918 57),Z7385,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4647 u127 127),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1179 u95 95),(R (R Z5554 u107 107) u115 115),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2198,Z7013,Z2198,Z2198⟩,⟨Z3462,(R Z7535 u95 95),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z602 15),(R (R Z4825 u78 78) u127 127),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨Z1505,(R Z5800 u107 107),Z1505,Z1505⟩,⟨(R u15 Z2414 15),Z7161,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3686,Z7751,Z3686,Z3686⟩⟩,⟨⟨(R u15 Z760 15),(R Z5137 u127 127),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1789,Z6753,Z1789,Z1789⟩,⟨Z2670,(R Z7261 u95 95),Z2670,Z2670⟩,Z3884⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4413,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1089,(R Z5399 u120 120),Z1089,Z1089⟩,⟨Z2018,Z6913,Z2018,Z2018⟩,⟨(R u64 Z3174 64),Z7421,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u68 Z373 68),Z4685,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u57 Z1248 57),(R (R Z5577 u115 115) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2319,Z7053,Z2319,Z2319⟩,⟨Z3538,(R Z7598 u95 95),Z3538,Z3538⟩⟩,⟨⟨Z656,(R Z4876 u78 78),Z656,Z656⟩,⟨(R u96 Z1537 96),(R Z5833 u120 120),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u64 Z2457 64),Z7185,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3738,(R Z7785 u95 95),Z3738,Z3738⟩⟩,⟨⟨Z890,(R Z5182 u127 127),Z890,Z890⟩,⟨(R u4 Z1838 4),Z6775,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2737 117),Z7294,(R u117 Z2737 117),(R u117 Z2737 117)⟩,(R Z4025 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4173 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z968 u91 91) u115 115),(R Z5234 u127 127),(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,⟨Z1924,Z6823,Z1924,Z1924⟩,⟨(R u117 Z2786 117),Z7339,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4524,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1119,(R (R Z5474 u91 91) u107 107),Z1119,Z1119⟩,⟨Z2058,(R Z6941 u108 108),Z2058,Z2058⟩,⟨Z3337,(R Z7455 u95 95),Z3337,Z3337⟩⟩,⟨⟨(R Z487 u78 78),(R Z4766 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1349,(R Z5692 u127 127),Z1349,Z1349⟩,⟨Z2368,(R Z7086 u95 95),Z2368,Z2368⟩,⟨Z3585,(R Z7656 u95 95),Z3585,Z3585⟩⟩,⟨⟨Z678,(R Z5069 u120 120),Z678,Z678⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z6253,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2495,Z7217,Z2495,Z2495⟩,Z3800⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4277 u107 107),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1006 68),(R Z5312 u127 127),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1965,(R Z6854 u95 95),Z1965,Z1965⟩,⟨(R u117 Z2848 117),(R Z7363 u95 95),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4616 u107 107),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1153,(R (R Z5504 u91 91) u120 120),Z1153,Z1153⟩,⟨(R u57 Z2102 57),Z6982,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3417,Z7490,Z3417,Z3417⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4799 u78 78) u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1469,Z5736,Z1469,Z1469⟩,⟨Z2402,Z7135,Z2402,Z2402⟩,⟨Z3647,Z7720,Z3647,Z3647⟩⟩,⟨⟨(R u15 Z721 15),(R (R Z5101 u91 91) u127 127),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u106 Z1746 106),Z6737,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2602,Z7245,Z2602,Z2602⟩,Z3868⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4364 u91 91),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1056 117),(R Z5369 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1998,Z6897,Z1998,Z1998⟩,⟨(R u57 Z2951 57),Z7392,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4652,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1186,Z5559,Z1186,Z1186⟩,⟨(R Z2215 u59 59),Z7024,(R Z2215 u59 59),(R Z2215 u59 59)⟩,⟨Z3470,Z7554,Z3470,Z3470⟩⟩,⟨⟨(R u15 Z614 15),(R Z4847 u78 78),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1509,(R (R Z5812 u107 107) u120 120),Z1509,Z1509⟩,⟨Z2418,Z7168,Z2418,Z2418⟩,⟨Z3696,(R Z7760 u108 108),Z3696,Z3696⟩⟩,⟨⟨(R u96 Z804 96),(R Z5159 u107 107),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R (R Z1815 u107 107) u115 115),Z6757,(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨(R (R Z2715 u115 115) u120 120),Z7272,(R (R Z2715 u115 115) u120 120),(R (R Z2715 u115 115) u120 120)⟩,Z3888⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4472,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1098,(R (R Z5411 u115 115) u127 127),Z1098,Z1098⟩,⟨Z2023,Z6919,Z2023,Z2023⟩,⟨(R (R (R Z3206 u122 122) u125 125) u128 128),Z7430,(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨Z387,(R Z4704 u115 115),Z387,Z387⟩,⟨Z1302,(R (R Z5583 u120 120) u127 127),Z1302,Z1302⟩,⟨Z2336,Z7058,Z2336,Z2336⟩,⟨Z3546,Z7620,Z3546,Z3546⟩⟩,⟨⟨Z660,(R (R Z4882 u78 78) u127 127),Z660,Z660⟩,⟨(R Z1551 u78 78),(R Z5842 u127 127),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u64 Z2462 64),Z7190,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3745,(R Z7792 u95 95),Z3745,Z3745⟩⟩,⟨⟨Z903,(R Z5192 u127 127),Z903,Z903⟩,⟨(R u68 Z1857 68),Z6781,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2745 117),(R Z7298 u95 95),(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R (R Z4036 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4187 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z976 4),(R Z5283 u107 107),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1945,(R Z6830 u95 95),Z1945,Z1945⟩,⟨(R Z2805 u120 120),(R Z7344 u95 95),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z242,Z4545,Z242,Z242⟩,⟨Z1124,(R Z5481 u91 91),Z1124,Z1124⟩,⟨Z2067,Z6948,Z2067,Z2067⟩,⟨Z3352,(R Z7459 u95 95),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z512 15),(R Z4777 u78 78),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1364 u59 59),(R Z5703 u120 120),(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨(R u106 Z2375 106),(R Z7109 u95 95),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3591,Z7674,Z3591,Z3591⟩⟩,⟨⟨(R u15 Z709 15),Z5080,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R (R u96 Z1658 96) u128 128),Z6718,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R (R Z2506 u108 108) u128 128),Z7221,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4289,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z5326 u91 91) u127 127),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1970,Z6870,Z1970,Z1970⟩,⟨(R u64 Z2867 64),(R Z7367 u95 95),(R u64 Z2867 64),(R u64 Z2867 64)⟩⟩,⟨⟨Z304,Z4621,Z304,Z304⟩,⟨Z1161,(R Z5527 u115 115),Z1161,Z1161⟩,⟨(R (R (R u106 (R Z2186 u105 105) 106) u108 108) u122 122),(R Z6992 u95 95),(R (R (R u106 (R Z2186 u105 105) 106) u108 108) u122 122),(R (R (R u106 (R Z2186 u105 105) 106) u108 108) u122 122)⟩,⟨Z3427,(R Z7503 u95 95),Z3427,Z3427⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4811 u78 78) u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1473,(R Z5748 u120 120),Z1473,Z1473⟩,⟨Z2406,(R Z7142 u95 95),Z2406,Z2406⟩,⟨Z3674,(R Z7734 u95 95),Z3674,Z3674⟩⟩,⟨⟨(R u15 Z725 15),Z5109,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u106 Z1755 106),Z6742,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R (R Z2610 u113 113) u122 122),Z7251,(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩,Z3876⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4377,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u117 Z1065 117),(R Z5383 u107 107),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2005,Z6905,Z2005,Z2005⟩,⟨(R (R u124 (R (R Z3104 u108 108) u122 122) 124) u128 128),(R Z7402 u95 95),(R (R u124 (R (R Z3104 u108 108) u122 122) 124) u128 128),(R (R u124 (R (R Z3104 u108 108) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u4 Z352 4),Z4665,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1210 96),(R Z5565 u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R Z2266 u42 42) u60 60),Z7038,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3493,Z7574,Z3493,Z3493⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4855 u78 78) u120 120),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1519,(R Z5819 u120 120),Z1519,Z1519⟩,⟨Z2429,Z7176,Z2429,Z2429⟩,⟨Z3726,(R (R Z7771 u95 95) u108 108),Z3726,Z3726⟩⟩,⟨⟨(R u65 Z840 65),(R Z5168 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1822 4),Z6761,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2725 53),Z7279,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3966⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4488,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1102,(R Z5423 u91 91),Z1102,Z1102⟩,⟨Z2027,(R Z6923 u95 95),Z2027,Z2027⟩,⟨(R u64 Z3221 64),Z7438,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4716 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1312,(R Z5659 u120 120),Z1312,Z1312⟩,⟨(R (R Z2346 u105 105) u125 125),Z7065,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,⟨Z3551,Z7640,Z3551,Z3551⟩⟩,⟨⟨Z664,(R (R Z4888 u78 78) u127 127),Z664,Z664⟩,⟨(R u15 Z1567 15),(R Z5848 u120 120),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u64 Z2466 64),Z7194,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3775,(R Z7833 u108 108),Z3775,Z3775⟩⟩,⟨⟨Z914,(R Z5204 u120 120),Z914,Z914⟩,⟨(R u53 Z1874 53),Z6787,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2754 53),Z7304,(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R (R Z4048 u78 78) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4143,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z924,(R (R Z5213 u91 91) u107 107),Z924,Z924⟩,⟨(R u117 Z1905 117),Z6796,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2759 53),Z7317,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4500 u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1110,(R Z5447 u91 91),Z1110,Z1110⟩,⟨Z2033,Z6932,Z2033,Z2033⟩,⟨(R u64 Z3278 64),Z7447,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z461,(R Z4751 u78 78),Z461,Z461⟩,⟨Z1331,(R (R Z5679 u107 107) u127 127),Z1331,Z1331⟩,⟨Z2352,Z7072,Z2352,Z2352⟩,⟨Z3574,(R Z7647 u108 108),Z3574,Z3574⟩⟩,⟨⟨Z669,(R (R Z4896 u78 78) u115 115),Z669,Z669⟩,⟨(R u15 Z1572 15),(R Z5862 u127 127),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u64 Z2471 64),Z7200,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4240 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z986 4),(R Z5294 u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1952,Z6844,Z1952,Z1952⟩,⟨(R u53 Z2810 53),Z7355,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z251,(R Z4592 u107 107),Z251,Z251⟩,⟨Z1129,(R (R Z5490 u91 91) u120 120),Z1129,Z1129⟩,⟨(R Z2080 u120 120),Z6967,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3373,Z7475,Z3373,Z3373⟩⟩,⟨⟨Z546,(R (R Z4784 u78 78) u91 91),Z546,Z546⟩,⟨(R Z1418 u60 60),(R (R Z5721 u107 107) u120 120),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2382,(R Z7119 u95 95),Z2382,Z2382⟩,⟨Z3613,Z7693,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z714 15),(R Z5087 u127 127),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u65 Z1698 65),Z6727,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,Z7234,Z2576,Z2576⟩,Z3833⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4325 u91 91),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1030 53),(R Z5336 u120 120),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1975,Z6878,Z1975,Z1975⟩,⟨(R u64 Z2879 64),Z7380,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z330,Z4641,Z330,Z330⟩,⟨(R Z1176 u95 95),Z5540,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2193,(R Z7005 u95 95),Z2193,Z2193⟩,⟨Z3456,Z7528,Z3456,Z3456⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4821 u78 78) u115 115),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1498 u89 89) u125 125),(R Z5794 u107 107),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨(R u15 Z2411 15),Z7155,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3682,(R Z7739 u95 95),Z3682,Z3682⟩⟩,⟨⟨(R u15 Z731 15),Z5131,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1782,Z6749,Z1782,Z1782⟩,⟨(R Z2639 u59 59),(R Z7258 u95 95),(R Z2639 u59 59),(R Z2639 u59 59)⟩,Z3881⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4397,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1082,Z5395,Z1082,Z1082⟩,⟨Z2012,Z6910,Z2012,Z2012⟩,⟨Z3158,Z7413,Z3158,Z3158⟩⟩,⟨⟨(R u68 Z367 68),(R Z4673 u115 115),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1231 u120 120),(R Z5571 u127 127),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2304,(R Z7048 u108 108),Z2304,Z2304⟩,⟨Z3531,Z7584,Z3531,Z3531⟩⟩,⟨⟨Z653,(R (R (R Z4872 u78 78) u107 107) u120 120),Z653,Z653⟩,⟨Z1531,(R (R Z5828 u115 115) u120 120),Z1531,Z1531⟩,⟨(R (R (R Z2452 u79 79) u107 107) u127 127),Z7182,(R (R (R Z2452 u79 79) u107 107) u127 127),(R (R (R Z2452 u79 79) u107 107) u127 127)⟩,⟨Z3733,(R (R Z7782 u95 95) u108 108),Z3733,Z3733⟩⟩,⟨⟨Z882,(R Z5177 u127 127),Z882,Z882⟩,⟨(R u4 Z1833 4),Z6769,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2732 53),Z7288,(R u53 Z2732 53),(R u53 Z2732 53)⟩,(R Z4005 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4165,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z938,(R (R Z5221 u91 91) u127 127),Z938,Z938⟩,⟨(R u117 Z1913 117),(R Z6809 u95 95),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2763 53),Z7333,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4517 u107 107),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1116,(R (R Z5460 u91 91) u120 120),Z1116,Z1116⟩,⟨Z2052,(R Z6937 u95 95),Z2052,Z2052⟩,⟨Z3317,Z7451,Z3317,Z3317⟩⟩,⟨⟨(R u106 Z470 106),(R Z4761 u78 78),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1343,(R Z5686 u127 127),Z1343,Z1343⟩,⟨Z2362,Z7078,Z2362,Z2362⟩,⟨Z3581,(R Z7652 u95 95),Z3581,Z3581⟩⟩,⟨⟨Z674,(R (R Z4903 u78 78) u127 127),Z674,Z674⟩,⟨(R u96 Z1646 96),(R (R Z5871 u120 120) u127 127),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2482,(R Z7206 u95 95),Z2482,Z2482⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4252 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z999 68),(R (R Z5306 u115 115) u127 127),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1962,(R (R Z6851 u95 95) u108 108),Z1962,Z1962⟩,⟨(R u53 Z2820 53),Z7359,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4605 u107 107) u120 120),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1137,(R Z5497 u91 91),Z1137,Z1137⟩,⟨(R u57 Z2097 57),Z6976,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3385,(R Z7480 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4795 u78 78) u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u124 (R u96 Z1438 96) 124),(R Z5728 u120 120),(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨(R u106 Z2391 106),Z7131,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3637,Z7712,Z3637,Z3637⟩⟩,⟨⟨(R u15 Z718 15),(R Z5096 u91 91),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R Z1736 u42 42),Z6733,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2585,Z7242,Z2585,Z2585⟩,Z3854⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4355 u91 91) u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1041 53),Z5356,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1984,Z6886,Z1984,Z1984⟩,⟨(R u57 Z2927 57),Z7386,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4648 u127 127),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1180 u95 95),(R (R Z5555 u107 107) u120 120),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2207,Z7016,Z2207,Z2207⟩,⟨Z3463,(R Z7536 u95 95),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z603 15),(R Z4841 u78 78),(R u15 Z603 15),(R u15 Z603 15)⟩,⟨Z1506,(R (R Z5801 u107 107) u127 127),Z1506,Z1506⟩,⟨Z2415,(R Z7163 u108 108),Z2415,Z2415⟩,⟨Z3690,Z7756,Z3690,Z3690⟩⟩,⟨⟨(R u15 Z762 15),(R Z5147 u127 127),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1790,Z6754,Z1790,Z1790⟩,⟨(R Z2692 u60 60),(R Z7262 u95 95),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4417 u127 127),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1090,Z5401,Z1090,Z1090⟩,⟨Z2020,Z6914,Z2020,Z2020⟩,⟨Z3183,Z7424,Z3183,Z3183⟩⟩,⟨⟨(R u68 Z377 68),(R Z4689 u127 127),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1288,(R Z5579 u115 115),Z1288,Z1288⟩,⟨Z2320,Z7055,Z2320,Z2320⟩,⟨Z3540,(R Z7599 u95 95),Z3540,Z3540⟩⟩,⟨⟨Z657,(R (R Z4878 u78 78) u115 115),Z657,Z657⟩,⟨(R u96 Z1539 96),(R (R Z5834 u120 120) u127 127),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2459,Z7186,Z2459,Z2459⟩,⟨Z3739,(R (R Z7787 u95 95) u108 108),Z3739,Z3739⟩⟩,⟨⟨Z895,(R (R Z5183 u115 115) u120 120),Z895,Z895⟩,⟨(R u68 Z1848 68),Z6776,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2740 117),Z7295,(R u117 Z2740 117),(R u117 Z2740 117)⟩,(R (R Z4029 u78 78) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4175 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z969 u91 91) u115 115),(R Z5257 u127 127),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨Z1935,Z6825,Z1935,Z1935⟩,⟨(R u117 Z2787 117),Z7340,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4528,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1121,(R (R (R Z5477 u91 91) u107 107) u120 120),Z1121,Z1121⟩,⟨Z2060,Z6942,Z2060,Z2060⟩,⟨Z3339,(R (R Z7456 u95 95) u108 108),Z3339,Z3339⟩⟩,⟨⟨Z493,(R (R Z4767 u78 78) u127 127),Z493,Z493⟩,⟨Z1352,(R Z5697 u127 127),Z1352,Z1352⟩,⟨(R Z2369 u42 42),Z7096,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3586,(R Z7657 u95 95),Z3586,Z3586⟩⟩,⟨⟨(R u15 Z706 15),(R Z5072 u127 127),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z6713,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R (R Z2501 u108 108) u128 128),(R Z7218 u95 95),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4281,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1008 68),(R Z5320 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1966,Z6859,Z1966,Z1966⟩,⟨(R (R (R Z2857 u115 115) u120 120) u127 127),(R Z7364 u95 95),(R (R (R Z2857 u115 115) u120 120) u127 127),(R (R (R Z2857 u115 115) u120 120) u127 127)⟩⟩,⟨⟨Z281,(R (R Z4617 u107 107) u127 127),Z281,Z281⟩,⟨Z1155,(R (R (R Z5505 u91 91) u120 120) u127 127),Z1155,Z1155⟩,⟨(R u106 Z2180 106),(R Z6983 u95 95),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3418,Z7491,Z3418,Z3418⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4805 u78 78) u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1470,(R Z5737 u127 127),Z1470,Z1470⟩,⟨Z2403,(R Z7139 u95 95),Z2403,Z2403⟩,⟨Z3651,(R Z7724 u108 108),Z3651,Z3651⟩⟩,⟨⟨(R u15 Z722 15),Z5103,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u106 Z1749 106),Z6738,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2605,(R Z7248 u95 95),Z2605,Z2605⟩,Z3873⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4365 u91 91) u127 127),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u117 Z1058 117),Z5371,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2001,Z6898,Z2001,Z2001⟩,⟨(R u57 Z2953 57),Z7393,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4653 u115 115),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1203 u32 32),(R Z5561 u115 115),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2263 u42 42) u60 60),(R Z7028 u108 108),(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨Z3471,(R Z7558 u108 108),Z3471,Z3471⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4848 u78 78) u127 127),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1510,(R (R (R Z5813 u107 107) u120 120) u127 127),Z1510,Z1510⟩,⟨(R u15 Z2419 15),Z7173,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3719,Z7763,Z3719,Z3719⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z5161 u107 107) u120 120),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R (R Z1816 u107 107) u115 115),Z6758,(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,⟨(R u53 Z2721 53),Z7274,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3889⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4477 u107 107),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1099,(R Z5413 u120 120),Z1099,Z1099⟩,⟨Z2024,Z6920,Z2024,Z2024⟩,⟨(R (R (R Z3207 u122 122) u125 125) u128 128),Z7431,(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4705 u115 115) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1303,(R Z5586 u127 127),Z1303,Z1303⟩,⟨(R (R Z2342 u105 105) u125 125),(R Z7059 u95 95),(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,⟨Z3547,(R Z7624 u108 108),Z3547,Z3547⟩⟩,⟨⟨Z661,(R Z4883 u78 78),Z661,Z661⟩,⟨Z1564,(R (R Z5843 u115 115) u120 120),Z1564,Z1564⟩,⟨Z2463,Z7191,Z2463,Z2463⟩,⟨Z3746,Z7797,Z3746,Z3746⟩⟩,⟨⟨Z908,(R Z5193 u91 91),Z908,Z908⟩,⟨(R u68 Z1860 68),Z6782,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2751 117),Z7301,(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R Z4044 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4188 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z978 4),(R (R Z5284 u107 107) u127 127),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1946,Z6835,Z1946,Z1946⟩,⟨Z2806,Z7349,Z2806,Z2806⟩⟩,⟨⟨Z243,Z4548,Z243,Z243⟩,⟨Z1125,(R (R Z5484 u91 91) u120 120),Z1125,Z1125⟩,⟨Z2071,(R Z6950 u95 95),Z2071,Z2071⟩,⟨Z3353,Z7465,Z3353,Z3353⟩⟩,⟨⟨Z517,(R Z4778 u78 78),Z517,Z517⟩,⟨(R Z1366 u59 59),(R (R Z5704 u120 120) u127 127),(R Z1366 u59 59),(R Z1366 u59 59)⟩,⟨Z2376,Z7112,Z2376,Z2376⟩,⟨Z3593,Z7675,Z3593,Z3593⟩⟩,⟨⟨(R u15 Z710 15),Z5081,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1659,Z6719,Z1659,Z1659⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7223,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3809⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4293 u115 115),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1015 68),Z5328,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1971,Z6871,Z1971,Z1971⟩,⟨Z2869,(R Z7368 u95 95),Z2869,Z2869⟩⟩,⟨⟨Z317,Z4625,Z317,Z317⟩,⟨Z1162,(R Z5528 u120 120),Z1162,Z1162⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u122 122),Z6997,(R (R u106 (R Z2187 u105 105) 106) u122 122),(R (R u106 (R Z2187 u105 105) 106) u122 122)⟩,⟨Z3451,Z7505,Z3451,Z3451⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4812 u78 78) u91 91) u127 127),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1481,(R (R Z5749 u120 120) u127 127),Z1481,Z1481⟩,⟨Z2407,(R Z7143 u95 95),Z2407,Z2407⟩,⟨Z3675,(R Z7735 u95 95),Z3675,Z3675⟩⟩,⟨⟨(R u15 Z727 15),(R Z5110 u115 115),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1761,Z6744,Z1761,Z1761⟩,⟨(R (R Z2611 u113 113) u122 122),(R Z7252 u108 108),(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩,Z3877⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4385 u107 107),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u117 Z1067 117),(R (R Z5386 u107 107) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2007,Z6906,Z2007,Z2007⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7407,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4667,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1213 96),Z5566,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2267 u60 60),Z7040,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3498,Z7575,Z3498,Z3498⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4857 u78 78),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1520,Z5821,Z1520,Z1520⟩,⟨(R (R Z2448 u107 107) u127 127),Z7177,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3727,(R Z7772 u95 95),Z3727,Z3727⟩⟩,⟨⟨(R u65 Z843 65),(R Z5171 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1825 4),Z6764,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2726 53),Z7280,(R u53 Z2726 53),(R u53 Z2726 53)⟩,(R Z3977 u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4489,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1103,(R Z5424 u91 91),Z1103,Z1103⟩,⟨Z2028,Z6926,Z2028,Z2028⟩,⟨(R Z3237 u59 59),(R Z7439 u108 108),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4717 u120 120) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1313,(R Z5662 u127 127),Z1313,Z1313⟩,⟨(R (R Z2347 u105 105) u125 125),Z7066,(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,⟨Z3563,(R Z7643 u95 95),Z3563,Z3563⟩⟩,⟨⟨Z665,(R (R Z4890 u78 78) u120 120),Z665,Z665⟩,⟨Z1568,(R (R Z5849 u120 120) u127 127),Z1568,Z1568⟩,⟨Z2467,Z7196,Z2467,Z2467⟩,⟨Z3776,(R Z7834 u108 108),Z3776,Z3776⟩⟩,⟨⟨Z915,Z5206,Z915,Z915⟩,⟨(R u53 Z1879 53),(R Z6788 u108 108),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2755 53),Z7305,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4148,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z926,(R Z5215 u91 91),Z926,Z926⟩,⟨(R u117 Z1907 117),(R Z6797 u95 95),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2760 53),Z7321,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4505,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1113,(R (R Z5450 u91 91) u120 120),Z1113,Z1113⟩,⟨Z2038,Z6934,Z2038,Z2038⟩,⟨(R u64 (R (R Z3287 u32 32) u60 60) 64),(R Z7448 u108 108),(R u64 (R (R Z3287 u32 32) u60 60) 64),(R u64 (R (R Z3287 u32 32) u60 60) 64)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4752 u78 78),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R (R Z1336 u89 89) u122 122),Z5680,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨Z2356,(R Z7073 u95 95),Z2356,Z2356⟩,⟨Z3575,Z7648,Z3575,Z3575⟩⟩,⟨⟨Z670,(R (R (R Z4897 u78 78) u115 115) u127 127),Z670,Z670⟩,⟨(R u15 Z1573 15),(R (R Z5864 u115 115) u120 120),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2472,Z7203,Z2472,Z2472⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4245,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z987 4),Z5296,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1954,Z6845,Z1954,Z1954⟩,⟨(R u53 Z2817 53),Z7356,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z264,(R Z4596 u107 107),Z264,Z264⟩,⟨Z1130,(R Z5492 u91 91),Z1130,Z1130⟩,⟨(R Z2081 u120 120),Z6972,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3376,Z7476,Z3376,Z3376⟩⟩,⟨⟨(R u4 Z548 4),(R Z4785 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z5723 u107 107),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u106 Z2385 106),Z7124,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3620,(R Z7699 u95 95),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z715 15),(R Z5088 u91 91),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R (R Z1706 u105 105) u113 113),Z6728,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨Z2581,Z7235,Z2581,Z2581⟩,Z3835⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4337 u91 91),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1032 53),Z5338,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1976,Z6879,Z1976,Z1976⟩,⟨Z2882,(R Z7383 u108 108),Z2882,Z2882⟩⟩,⟨⟨(R Z332 u79 79),Z4644,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R Z1177 u95 95),(R Z5541 u127 127),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2194,(R Z7006 u95 95),Z2194,Z2194⟩,⟨Z3458,(R Z7533 u95 95),Z3458,Z3458⟩⟩,⟨⟨(R Z595 u108 108),(R (R Z4822 u78 78) u120 120),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R (R (R Z1499 u89 89) u95 95) u125 125),(R (R Z5795 u107 107) u127 127),(R (R (R Z1499 u89 89) u95 95) u125 125),(R (R (R Z1499 u89 89) u95 95) u125 125)⟩,⟨Z2412,Z7159,Z2412,Z2412⟩,⟨Z3683,(R Z7749 u108 108),Z3683,Z3683⟩⟩,⟨⟨Z758,(R Z5134 u120 120),Z758,Z758⟩,⟨Z1787,Z6751,Z1787,Z1787⟩,⟨Z2666,(R Z7259 u95 95),Z2666,Z2666⟩,Z3882⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4405 u120 120),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1087,(R Z5396 u127 127),Z1087,Z1087⟩,⟨Z2013,Z6911,Z2013,Z2013⟩,⟨(R u64 Z3170 64),(R Z7414 u95 95),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4677 u120 120),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1239 57),(R Z5573 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2316,Z7049,Z2316,Z2316⟩,⟨Z3533,(R Z7588 u95 95),Z3533,Z3533⟩⟩,⟨⟨Z654,(R (R Z4874 u78 78) u107 107),Z654,Z654⟩,⟨Z1533,(R Z5830 u115 115),Z1533,Z1533⟩,⟨(R (R (R Z2453 u79 79) u107 107) u127 127),(R Z7183 u108 108),(R (R (R Z2453 u79 79) u107 107) u127 127),(R (R (R Z2453 u79 79) u107 107) u127 127)⟩,⟨Z3735,(R Z7783 u95 95),Z3735,Z3735⟩⟩,⟨⟨Z885,(R Z5179 u120 120),Z885,Z885⟩,⟨(R u4 Z1836 4),(R Z6770 u95 95),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2735 53),Z7290,(R u53 Z2735 53),(R u53 Z2735 53)⟩,(R (R Z4013 u78 78) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4167,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z966 u115 115),(R Z5231 u120 120),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R u117 Z1914 117),Z6819,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2784 117),(R Z7334 u95 95),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4520 u107 107),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1117,(R Z5462 u91 91),Z1117,Z1117⟩,⟨Z2055,Z6938,Z2055,Z2055⟩,⟨Z3327,(R Z7453 u95 95),Z3327,Z3327⟩⟩,⟨⟨(R u106 Z476 106),(R Z4762 u78 78),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1346,(R Z5689 u120 120),Z1346,Z1346⟩,⟨Z2363,Z7079,Z2363,Z2363⟩,⟨Z3582,(R Z7653 u95 95),Z3582,Z3582⟩⟩,⟨⟨Z676,(R Z5058 u91 91),Z676,Z676⟩,⟨(R u96 Z1649 96),Z5961,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2484,Z7211,Z2484,Z2484⟩,Z3791⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4257,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1002 68),(R Z5308 u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1963,(R Z6852 u95 95),Z1963,Z1963⟩,⟨(R u53 Z2821 53),Z7360,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z277,(R (R Z4608 u107 107) u120 120),Z277,Z277⟩,⟨Z1146,(R (R Z5498 u91 91) u127 127),Z1146,Z1146⟩,⟨(R u57 Z2099 57),Z6978,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3412,Z7483,Z3412,Z3412⟩⟩,⟨⟨(R u4 Z557 4),(R Z4797 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u124 (R u96 Z1439 96) 124),Z5730,(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨(R Z2398 u78 78),Z7133,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3641,Z7715,Z3641,Z3641⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z5098 u91 91) u120 120),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R Z1738 u42 42),Z6735,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2598,(R Z7243 u108 108),Z2598,Z2598⟩,Z3861⟩⟩,⟨⟨⟨(R u4 Z143 4),(R (R Z4356 u91 91) u120 120),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u53 Z1043 53),(R Z5359 u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1985,Z6888,Z1985,Z1985⟩,⟨(R u57 Z2928 57),(R Z7388 u108 108),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4649,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1181 u95 95),(R Z5557 u107 107),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2212 u59 59),Z7019,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3465,Z7546,Z3465,Z3465⟩⟩,⟨⟨Z609,(R Z4842 u78 78),Z609,Z609⟩,⟨Z1507,(R (R (R Z5807 u107 107) u115 115) u120 120),Z1507,Z1507⟩,⟨(R u15 Z2416 15),(R Z7164 u108 108),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3691,Z7757,Z3691,Z3691⟩⟩,⟨⟨(R Z784 u32 32),(R Z5157 u107 107),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1813 u107 107),(R Z6755 u95 95),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u124 Z2706 124),(R Z7263 u95 95),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4419 u127 127),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1093,(R Z5402 u127 127),Z1093,Z1093⟩,⟨Z2021,Z6915,Z2021,Z2021⟩,⟨Z3204,(R Z7425 u95 95),Z3204,Z3204⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4693 u115 115) u120 120),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1299,(R (R Z5580 u115 115) u127 127),Z1299,Z1299⟩,⟨Z2321,Z7056,Z2321,Z2321⟩,⟨Z3543,(R Z7601 u95 95),Z3543,Z3543⟩⟩,⟨⟨Z658,(R (R Z4879 u78 78) u120 120),Z658,Z658⟩,⟨(R u96 Z1541 96),(R Z5837 u127 127),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u64 Z2460 64),Z7188,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3741,(R (R Z7788 u95 95) u108 108),Z3741,Z3741⟩⟩,⟨⟨Z897,(R Z5188 u120 120),Z897,Z897⟩,⟨(R u68 Z1851 68),Z6777,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2741 117),Z7296,(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R (R Z4033 u78 78) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4181,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z970,(R Z5267 u127 127),Z970,Z970⟩,⟨Z1937,Z6826,Z1937,Z1937⟩,⟨(R u117 Z2788 117),Z7341,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z225,Z4529,Z225,Z225⟩,⟨Z1122,(R (R Z5479 u91 91) u107 107),Z1122,Z1122⟩,⟨Z2061,Z6943,Z2061,Z2061⟩,⟨Z3341,(R Z7457 u95 95),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z499 15),(R Z4768 u78 78),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1358,(R (R Z5698 u115 115) u120 120),Z1358,Z1358⟩,⟨(R Z2370 u42 42),(R Z7098 u95 95),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3587,(R Z7658 u95 95),Z3587,Z3587⟩⟩,⟨⟨(R u15 Z707 15),Z5074,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z6714,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R (R Z2503 u108 108) u128 128),Z7219,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4285,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z5323 u91 91) u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1967,Z6865,Z1967,Z1967⟩,⟨(R u64 Z2864 64),(R (R Z7365 u95 95) u108 108),(R u64 Z2864 64),(R u64 Z2864 64)⟩⟩,⟨⟨(R u15 Z290 15),(R (R Z4619 u107 107) u127 127),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1156,(R (R Z5508 u91 91) u127 127),Z1156,Z1156⟩,⟨(R (R (R u106 (R Z2183 u105 105) 106) u108 108) u122 122),Z6985,(R (R (R u106 (R Z2183 u105 105) 106) u108 108) u122 122),(R (R (R u106 (R Z2183 u105 105) 106) u108 108) u122 122)⟩,⟨Z3420,(R Z7492 u95 95),Z3420,Z3420⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4806 u78 78) u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1471,(R (R Z5743 u115 115) u120 120),Z1471,Z1471⟩,⟨Z2404,(R (R Z7140 u95 95) u108 108),Z2404,Z2404⟩,⟨Z3671,Z7727,Z3671,Z3671⟩⟩,⟨⟨(R u15 Z723 15),Z5107,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1750,(R Z6739 u95 95),Z1750,Z1750⟩,⟨(R (R Z2607 u113 113) u122 122),Z7249,(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩,Z3874⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4368 u91 91) u127 127),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1062 117),(R Z5372 u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2002,Z6901,Z2002,Z2002⟩,⟨(R u57 Z2955 57),Z7395,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4657 u120 120),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1207 u32 32),(R Z5562 u120 120),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2264 u42 42),Z7031,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3489,Z7561,Z3489,Z3489⟩⟩,⟨⟨Z644,(R (R Z4850 u78 78) u107 107),Z644,Z644⟩,⟨Z1517,(R (R Z5816 u107 107) u127 127),Z1517,Z1517⟩,⟨(R u15 Z2420 15),Z7174,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3722,Z7766,Z3722,Z3722⟩⟩,⟨⟨Z811,(R (R Z5164 u107 107) u127 127),Z811,Z811⟩,⟨(R (R Z1817 u107 107) u115 115),(R Z6759 u108 108),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨(R u53 Z2722 53),Z7275,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3910⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4480 u107 107),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1100,(R (R Z5414 u120 120) u127 127),Z1100,Z1100⟩,⟨Z2025,Z6921,Z2025,Z2025⟩,⟨(R (R Z3208 u125 125) u128 128),Z7432,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4708 u115 115) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1305,(R Z5654 u107 107),Z1305,Z1305⟩,⟨(R (R Z2344 u105 105) u125 125),Z7062,(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,⟨Z3548,Z7633,Z3548,Z3548⟩⟩,⟨⟨Z662,(R (R Z4885 u78 78) u120 120),Z662,Z662⟩,⟨(R u15 Z1565 15),(R Z5845 u115 115),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u64 Z2464 64),Z7192,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3756,(R Z7824 u108 108),Z3756,Z3756⟩⟩,⟨⟨Z911,Z5194,Z911,Z911⟩,⟨(R u68 Z1863 68),Z6783,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),(R Z7302 u108 108),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,(R (R Z4045 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4205,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z980 4),(R Z5288 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1948,Z6836,Z1948,Z1948⟩,⟨(R u53 Z2807 53),Z7350,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z248,(R Z4549 u127 127),Z248,Z248⟩,⟨Z1126,(R Z5486 u91 91),Z1126,Z1126⟩,⟨(R Z2077 u120 120),Z6956,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3355,Z7470,Z3355,Z3355⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z4780 u78 78) u120 120),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1367 u59 59),(R Z5707 u127 127),(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨Z2377,Z7114,Z2377,Z2377⟩,⟨Z3594,(R Z7679 u108 108),Z3594,Z3594⟩⟩,⟨⟨(R u15 Z711 15),Z5082,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u1 Z1663 1),Z6721,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7224,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4297 u120 120),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1016 68),Z5329,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1972,Z6872,Z1972,Z1972⟩,⟨(R u64 Z2876 64),Z7373,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z323,(R Z4629 u115 115),Z323,Z323⟩,⟨Z1165,Z5530,Z1165,Z1165⟩,⟨(R (R (R u106 Z2188 106) u108 108) u122 122),Z6998,(R (R (R u106 Z2188 106) u108 108) u122 122),(R (R (R u106 Z2188 106) u108 108) u122 122)⟩,⟨Z3452,Z7509,Z3452,Z3452⟩⟩,⟨⟨(R u68 Z580 68),(R Z4818 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R (R Z1495 u89 89) u95 95) u125 125),(R Z5752 u127 127),(R (R (R Z1495 u89 89) u95 95) u125 125),(R (R (R Z1495 u89 89) u95 95) u125 125)⟩,⟨(R u15 Z2408 15),Z7148,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3677,(R (R Z7736 u95 95) u108 108),Z3677,Z3677⟩⟩,⟨⟨(R u15 Z728 15),(R Z5111 u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1765,Z6745,Z1765,Z1765⟩,⟨Z2623,Z7253,Z2623,Z2623⟩,Z3878⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4389,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1069 117),(R (R Z5389 u107 107) u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2008,Z6907,Z2008,Z2008⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7408,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4668,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1216 96),(R Z5567 u115 115),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R (R Z2268 u42 42) u60 60),Z7042,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨Z3527,Z7578,Z3527,Z3527⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z4858 u78 78) u127 127),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u96 Z1527 96),(R Z5822 u127 127),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R (R Z2449 u79 79) u107 107),Z7178,(R (R Z2449 u79 79) u107 107),(R (R Z2449 u79 79) u107 107)⟩,⟨Z3729,(R Z7773 u95 95),Z3729,Z3729⟩⟩,⟨⟨(R u65 Z849 65),Z5172,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1827 4),Z6766,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2728 53),(R Z7283 u108 108),(R u53 Z2728 53),(R u53 Z2728 53)⟩,(R Z3985 u78 78)⟩⟩,⟨⟨⟨Z175,(R Z4493 u115 115),Z175,Z175⟩,⟨Z1104,(R (R Z5427 u91 91) u120 120),Z1104,Z1104⟩,⟨Z2029,(R Z6927 u108 108),Z2029,Z2029⟩,⟨(R u64 Z3266 64),Z7441,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4720 u120 120) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1325,(R Z5673 u107 107),Z1325,Z1325⟩,⟨Z2348,Z7068,Z2348,Z2348⟩,⟨Z3566,Z7644,Z3566,Z3566⟩⟩,⟨⟨Z666,(R Z4892 u78 78),Z666,Z666⟩,⟨(R u15 Z1569 15),(R Z5852 u127 127),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u64 Z2468 64),(R Z7197 u108 108),(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3778,Z7837,Z3778,Z3778⟩⟩,⟨⟨Z916,(R Z5207 u127 127),Z916,Z916⟩,⟨(R u53 Z1885 53),Z6789,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2756 53),Z7310,(R u53 Z2756 53),(R u53 Z2756 53)⟩,(R Z4131 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27942 ok27942)
