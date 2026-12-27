import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s26570 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3227993) (lf 155659) (lf 155659)) (node (lf 11611234467) (lf 125358150811726) (lf 11611234467) (lf 11611234467)) (node (lf 5302231115) (lf 124809334456400) (lf 5302231115) (lf 5302231115)) (node (lf 2056429) (lf 8117450182627737239578) (lf 2056429) (lf 2056429))) (node (node (lf 113261375783055) (lf 113261777895476) (lf 113261375783055) (lf 113261375783055)) (node (lf 132503030849705) (lf 8265123247394833252438) (lf 132503030849705) (lf 132503030849705)) (node (lf 101553901350691461298487312) (lf 6936768482219049484300) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1085498367919587504) (lf 7010609516003201613862) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5973155865) (lf 8043591158634331406380) (lf 5973155865) (lf 5973155865)) (node (lf 855785096552530070) (lf 1022407285298987028) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 9224362949183415074970) (lf 8117459183229922230286) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 136904768684216) (lf 1044943972181082182) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 1351717) (lf 125356405981236) (lf 1351717) (lf 1351717)) (node (lf 34638576148527) (lf 1022420480512458788) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876195) (lf 81370169344020) (lf 1876195) (lf 1876195)) (lf 3490077))) (node (node (node (lf 598033) (lf 3408231) (lf 598033) (lf 598033)) (node (lf 90673421238059478307651596) (lf 131956025983066) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388921925) (lf 6124958620587021942796) (lf 44535388921925) (lf 44535388921925)) (node (lf 8389501029) (lf 747685504442744864) (lf 8389501029) (lf 8389501029))) (node (node (lf 10805715085) (lf 1671244) (lf 10805715085) (lf 10805715085)) (node (lf 12550840499) (lf 9298276031209849946212) (lf 12550840499) (lf 12550840499)) (node (lf 6241689621) (lf 846753702068322316) (lf 6241689621) (lf 6241689621)) (node (lf 2007219) (lf 882802289357127728) (lf 2007219) (lf 2007219))) (node (node (lf 120409073868939) (lf 139649520484396) (lf 120409073868939) (lf 120409073868939)) (node (lf 136901614280857) (lf 1022405086409916438) (lf 136901614280857) (lf 136901614280857)) (node (lf 8389369933) (lf 7010456383720266088468) (lf 8389369933) (lf 8389369933)) (lf 1139548161054572732)) (node (node (lf 810742502202319010) (lf 9297996782744185028662) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 13624713411) (lf 1044959919260631078) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 792716003158392854) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440941))) (node (node (node (lf 13624254603) (lf 3408249) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488486540) (lf 138553901154406) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306960629901) (lf 666609716973174796) (lf 130306960629901) (lf 130306960629901)) (node (lf 9298240007367613317292) (lf 8560136014899087638560) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14161240211) (lf 139651667968076) (lf 14161240211) (lf 14161240211)) (node (lf 93091568025198314593222676) (lf 1022424876948422668) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 118761685926038) (lf 990868890144440332) (lf 118761685926038) (lf 118761685926038)) (node (lf 16712114405) (lf 8117414170323392626744) (lf 16712114405) (lf 16712114405))) (node (node (lf 6241624091) (lf 102266258800686) (lf 6241624091) (lf 6241624091)) (node (lf 103916399648939) (lf 1022413882771505178) (lf 103916399648939) (lf 103916399648939)) (node (lf 52232909938767) (lf 7010510426915794632724) (lf 52232909938767) (lf 52232909938767)) (lf 8389599345)) (node (node (lf 1035923583082487970) (lf 123157785346106) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 1026932878649893058) (lf 1044959920468590648) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 66528037642341) (lf 972859988790345750) (lf 66528037642341) (lf 66528037642341)) (lf 3440955))) (node (node (node (lf 112159850864778) (lf 3211649) (lf 112159850864778) (lf 112159850864778)) (node (lf 7010555477762724118670) (lf 9150611993433217990732) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 113813078204559) (lf 6493974566855176880140) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911055) (lf 6936768495413189017636) (lf 16040911055) (lf 16040911055))) (node (node (lf 118207768879251) (lf 131956025983066) (lf 118207768879251) (lf 118207768879251)) (node (lf 1499191) (lf 1022424877082640398) (lf 1499191) (lf 1499191)) (node (lf 1008925627905540248) (lf 720654011073822734) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121147481) (lf 972880879511273532) (lf 8121147481) (lf 8121147481))) (node (node (lf 6509830169) (lf 9371864819434403758126) (lf 6509830169) (lf 6509830169)) (node (lf 8389107771) (lf 1022420480244023328) (lf 8389107771) (lf 8389107771)) (node (lf 6510321745) (lf 846758099175309332) (lf 6510321745) (lf 6510321745)) (lf 3260681)) (node (node (lf 11879653543) (lf 9298122885732774887482) (lf 11879653543) (lf 11879653543)) (node (lf 5436416071) (lf 124807723745348) (lf 5436416071) (lf 5436416071)) (node (lf 9150634525732254580904) (lf 7231916395095520575514) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3490127)))) (node (node (node (node (lf 548883) (lf 3391835) (lf 548883) (lf 548883)) (node (lf 12550791339) (lf 138552290541646) (lf 12550791339) (lf 12550791339)) (node (lf 6107553867) (lf 127558583386192) (lf 6107553867) (lf 6107553867)) (node (lf 2056431) (lf 990876586591518746) (lf 2056431) (lf 2056431))) (node (node (lf 2214731791) (lf 139650057355316) (lf 2214731791) (lf 2214731791)) (node (lf 797232803100295312) (lf 9371954913417183887446) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 712787) (lf 792710505600253964) (lf 712787) (lf 712787)) (node (lf 974965) (lf 855775194974240806) (lf 974965) (lf 974965))) (node (node (lf 14563877015) (lf 102266124582956) (lf 14563877015) (lf 14563877015)) (node (lf 1515577) (lf 1022421578950361108) (lf 1515577) (lf 1515577)) (node (lf 6241869901) (lf 972855591146553358) (lf 6241869901) (lf 6241869901)) (node (lf 1007707) (lf 118753564754000) (lf 1007707) (lf 1007707))) (node (node (lf 55528894308389) (lf 138550545711156) (lf 55528894308389) (lf 55528894308389)) (node (lf 105015911309487) (lf 1022425978070679588) (lf 105015911309487) (lf 105015911309487)) (node (lf 1876069) (lf 990873288190951444) (lf 1876069) (lf 1876069)) (lf 3244321))) (node (node (node (lf 1253521) (lf 3359083) (lf 1253521) (lf 1253521)) (node (lf 97318390292621) (lf 126458870415456) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132727140365) (lf 639588118269378572) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389500973) (lf 7231916398394055458848) (lf 8389500973) (lf 8389500973))) (node (node (lf 1204243) (lf 1835104) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 9298276037806919712880) (lf 12282388643) (lf 12282388643)) (node (lf 12544308438262711091220) (lf 855760901323079692) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 1859763) (lf 891809488611885104) (lf 1859763) (lf 1859763))) (node (node (lf 119859250946186) (lf 8855355984270085161004) (lf 119859250946186) (lf 119859250946186)) (node (lf 1116994424628641944) (lf 1130506870629826582) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 139103322218701) (lf 8559982885914686996500) (lf 139103322218701) (lf 139103322218701)) (lf 8523604031)) (node (node (lf 1026919682631073957) (lf 126456051843126) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 14161633475) (lf 138000521101360) (lf 14161633475) (lf 14161633475)) (node (lf 128108608413863) (lf 6936804516513626652694) (lf 128108608413863) (lf 128108608413863)) (lf 3244337))) (node (node (node (lf 11476885643) (lf 3375485) (lf 11476885643) (lf 11476885643)) (node (lf 26941189349391) (lf 138555109113976) (lf 26941189349391) (lf 26941189349391)) (node (lf 1062970472097464460) (lf 8117243009348296425484) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584210991) (lf 7305793446681575456800) (lf 7584210991) (lf 7584210991))) (node (node (lf 434197) (lf 125358150811726) (lf 434197) (lf 434197)) (node (lf 103916265447589) (lf 1022435872064864268) (lf 103916265447589) (lf 103916265447589)) (node (lf 1777753) (lf 7231790287708884205582) (lf 1777753) (lf 1777753)) (node (lf 16443547829) (lf 8117450199120411656248) (lf 16443547829) (lf 16443547829))) (node (node (lf 4093911053) (lf 113261375242286) (lf 4093911053) (lf 4093911053)) (node (lf 105015911211163) (lf 1022425977399590938) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 7010555462912068419604) (lf 1843297) (lf 1843297)) (lf 14167666970339759226976)) (node (node (lf 1384489) (lf 136351925076026) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 138001326407740) (lf 1630279) (lf 1630279)) (node (lf 132506789404901) (lf 6936696432321592819738) (lf 132506789404901) (lf 132506789404901)) (lf 3350935))) (node (node (node (lf 1171471) (lf 117659287601196) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715618958) (lf 9372081008709192351820) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071970524325265550) (lf 7231844329804901122060) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16040714415) (lf 828752496758816804) (lf 16040714415) (lf 16040714415))) (node (node (lf 963870386017198226) (lf 139653010145376) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 30239992635415) (lf 124804099866638) (lf 30239992635415) (lf 30239992635415)) (node (lf 1117015867454455960) (lf 792711605111881742) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8121032761) (lf 972880879913992252) (lf 8121032761) (lf 8121032761))) (node (node (lf 123156108083344) (lf 8855446057362144362542) (lf 123156108083344) (lf 123156108083344)) (node (lf 8389107757) (lf 1022425977802244128) (lf 8389107757) (lf 8389107757)) (node (lf 53332287299617) (lf 8560136008302017871892) (lf 53332287299617) (lf 53332287299617)) (lf 3162383)) (node (node (lf 12416524453) (lf 113263388508236) (lf 12416524453) (lf 12416524453)) (node (lf 5973286981) (lf 124807723860036) (lf 5973286981) (lf 5973286981)) (node (lf 1007725) (lf 8117360110635189665818) (lf 1007725) (lf 1007725)) (lf 3260753)))) (node (node (node (node (lf 1335435) (lf 3539291) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 125358687682646) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 138003205570648) (lf 13758980235) (lf 13758980235)) (node (lf 1859755) (lf 972862188216320026) (lf 1859755) (lf 1859755))) (node (node (lf 3288473613) (lf 138550679928886) (lf 3288473613) (lf 3288473613)) (node (lf 1080961228892078224) (lf 9371954915616207143002) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6107619411) (lf 8560081960708442816524) (lf 6107619411) (lf 6107619411)) (node (lf 974899) (lf 7010609521500759752752) (lf 974899) (lf 974899))) (node (node (lf 12416458905) (lf 117659287601196) (lf 12416458905) (lf 12416458905)) (node (lf 11511025036863824265240) (lf 81370504888340) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6241869901) (lf 6789077440436839301140) (lf 6241869901) (lf 6241869901)) (node (lf 2056411) (lf 990910671586295896) (lf 2056411) (lf 2056411))) (node (node (lf 10773348927599102173218) (lf 8855401024664405458996) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 105015844192430) (lf 124805576376356) (lf 105015844192430) (lf 105015844192430)) (node (lf 130307766132901) (lf 6493974572352735019030) (lf 130307766132901) (lf 130307766132901)) (lf 3227941))) (node (node (node (lf 1646745) (lf 3285391) (lf 1646745) (lf 1646745)) (node (lf 103915728511117) (lf 139653010145376) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827939109294114947084) (lf 5682263784414951669772) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175177933) (lf 792721501656055840) (lf 16175177933) (lf 16175177933))) (node (node (lf 10134659219) (lf 2031736) (lf 10134659219) (lf 10134659219)) (node (lf 6863008549520194945170) (lf 1022399588180606988) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48934106488855) (lf 8117459182130410602508) (lf 48934106488855) (lf 48934106488855)) (node (lf 991349) (lf 1044931877553176624) (lf 991349) (lf 991349))) (node (node (lf 2214813709) (lf 9371909854331165917228) (lf 2214813709) (lf 2214813709)) (node (lf 94905178124558541550665770) (lf 137998776270870) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 138553297944780) (lf 7010483405318030360596) (lf 138553297944780) (lf 138553297944780)) (lf 17114808510)) (node (node (lf 10846928735012546469922) (lf 139650191573046) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 55530505150531) (lf 1044959919931719728) (lf 55530505150531) (lf 55530505150531)) (node (lf 1071983720075411622) (lf 7305757412386998288406) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3506485))) (node (node (node (lf 5167489035) (lf 3506557) (lf 5167489035) (lf 5167489035)) (node (lf 34637770711055) (lf 8855365009061525962828) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523139655) (lf 6493947545257412608012) (lf 44535523139655) (lf 44535523139655)) (node (lf 8523735119) (lf 891800692518862880) (lf 8523735119) (lf 8523735119))) (node (node (lf 12080816274) (lf 119861129461846) (lf 12080816274) (lf 12080816274)) (node (lf 134702591025301) (lf 1044959917515800588) (lf 134702591025301) (lf 134702591025301)) (node (lf 8120901657) (lf 8117243010447808053262) (lf 8120901657) (lf 8120901657)) (node (lf 8121147447) (lf 8117423179721670639676) (lf 8121147447) (lf 8121147447))) (node (node (lf 6241296397) (lf 125356003328046) (lf 6241296397) (lf 6241296397)) (node (lf 9224218816401005428890) (lf 1130524463084568602) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690018385) (lf 8117360107336654782484) (lf 53332690018385) (lf 53332690018385)) (lf 3326211)) (node (node (lf 7046766631) (lf 8265060181606887161914) (lf 7046766631) (lf 7046766631)) (node (lf 127008023109831) (lf 124807186989116) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803301) (lf 720660609083113498) (lf 136905372803301) (lf 136905372803301)) (lf 3227975))) (node (node (node (lf 1216014783430656015) (lf 112161863598126) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 62125695688745) (lf 9298122896727891165262) (lf 62125695688745) (lf 62125695688745)) (node (lf 53331750412365) (lf 8560009903114404757516) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584194609) (lf 7969840206738331500580) (lf 7584194609) (lf 7584194609))) (node (node (lf 2214797335) (lf 138553901154406) (lf 2214797335) (lf 2214797335)) (node (lf 105015777091763) (lf 990869989991612430) (lf 105015777091763) (lf 105015777091763)) (node (lf 104576584825608357357961242) (lf 8117414147233648443406) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905641238745) (lf 891820484667686980) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 123156108083344) (lf 9297978767246163886132) (lf 123156108083344) (lf 123156108083344)) (node (lf 139100905971885) (lf 1022435873407041568) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101296856) (lf 8560145015501272629268) (lf 15101296856) (lf 15101296856)) (lf 3162391)) (node (node (lf 15637881001) (lf 126457528238156) (lf 15637881001) (lf 15637881001)) (node (lf 7047159881) (lf 1022435875957178438) (lf 7047159881) (lf 7047159881)) (node (lf 909387) (lf 7010609509406131847194) (lf 909387) (lf 909387)) (lf 3391829)))) (node (node (node (node (lf 1597603) (lf 3391845) (lf 1597603) (lf 1597603)) (node (lf 33538393350157) (lf 139652339056726) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698504387) (lf 127558583386206) (lf 14698504387) (lf 14698504387)) (node (lf 1941613) (lf 738678305187987488) (lf 1941613) (lf 1941613))) (node (node (lf 5436219409) (lf 125356808634426) (lf 5436219409) (lf 5436219409)) (node (lf 3557187619) (lf 8855473106447699329120) (lf 3557187619) (lf 3557187619)) (node (lf 14698569923) (lf 7010609501709550452748) (lf 14698569923) (lf 14698569923)) (node (lf 111830139851395718072385586) (lf 8117414165925346115632) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6107127827) (lf 126455380754476) (lf 6107127827) (lf 6107127827)) (node (lf 136901614297269) (lf 1022438071625023508) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510321741) (lf 5903651739295679725588) (lf 6510321741) (lf 6510321741)) (lf 139104664395965)) (node (node (lf 99517413531813) (lf 9372080995515052818484) (lf 99517413531813) (lf 99517413531813)) (node (lf 139650796011694) (lf 1022421580158320678) (lf 139650796011694) (lf 139650796011694)) (node (lf 9003074085041039229092) (lf 6936723451720333836310) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3227943))) (node (node (node (lf 1812062219) (lf 3424627) (lf 1812062219) (lf 1812062219)) (node (lf 130304812884109) (lf 138553766936676) (lf 130304812884109) (lf 130304812884109)) (node (lf 112713566560397) (lf 6936642381429482881036) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676909) (lf 8560118000500578123808) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403111059) (lf 117661435084876) (lf 10403111059) (lf 10403111059)) (node (lf 31339638464533) (lf 1022413881831981068) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748119) (lf 76972122832908) (lf 119311441748119) (lf 119311441748119)) (node (lf 958565) (lf 1044931877553291312) (lf 958565) (lf 958565))) (node (node (lf 4093861909) (lf 98967723868206) (lf 4093861909) (lf 4093861909)) (node (lf 94905178124557991190806554) (lf 1044959918186889238) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825498701915) (lf 8560009907512451268628) (lf 69825498701915) (lf 69825498701915)) (lf 8523849825)) (node (node (lf 100617059360931) (lf 112162668904506) (lf 100617059360931) (lf 100617059360931)) (node (lf 11953940561512800755778) (lf 124806918438968) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 57731273498697) (lf 8117423158830949711894) (lf 57731273498697) (lf 57731273498697)) (lf 3277113))) (node (node (node (lf 112709673787531) (lf 3441023) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318524477583) (lf 8486511192379956658252) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232238784527) (lf 7305604284502109274124) (lf 52232238784527) (lf 52232238784527)) (node (lf 17114734831) (lf 1044923081460154400) (lf 17114734831) (lf 17114734831))) (node (node (lf 1252047977019793426) (lf 138552827412566) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 9002857885867424759956) (lf 1022405085873045518) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136903762043033) (lf 7231817309306648477710) (lf 136903762043033) (lf 136903762043033)) (node (lf 7986798679) (lf 891816085681651772) (lf 7986798679) (lf 7986798679))) (node (node (lf 10478164998020239933452) (lf 139649654702126) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 4094124085) (lf 1022407286104293408) (lf 4094124085) (lf 4094124085)) (node (lf 53332689952801) (lf 828743700665794580) (lf 53332689952801) (lf 53332689952801)) (lf 3383707)) (node (node (lf 3825606697) (lf 9150512904345811009594) (lf 3825606697) (lf 3825606697)) (node (lf 1035945575865450695) (lf 124807321092158) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 136905372803241) (lf 8117315074638915878938) (lf 136905372803241) (lf 136905372803241)) (lf 3440973))) (node (node (node (lf 113811198713999) (lf 138550143057966) (lf 113811198713999) (lf 113811198713999)) (node (lf 11216124826914660876304) (lf 9371927887421373104206) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62128917192781) (lf 7010510422517748121612) (lf 62128917192781) (lf 62128917192781)) (node (lf 7583965233) (lf 6936768496512700645414) (lf 7583965233) (lf 7583965233))) (node (node (lf 3825410069) (lf 95669054717996) (lf 3825410069) (lf 3825410069)) (node (lf 101717107859607) (lf 1022399588717477908) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733373595) (lf 7305793436785970806798) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905574121688) (lf 972885277960503364) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 12013838499) (lf 113261777895476) (lf 12013838499) (lf 12013838499)) (node (lf 138551150198956) (lf 137999447474208) (lf 138551150198956) (lf 138551150198956)) (node (lf 123709823844512) (lf 8117459186528457113620) (lf 123709823844512) (lf 123709823844512)) (lf 3293463)) (node (node (lf 3959808043) (lf 139651667968076) (lf 3959808043) (lf 3959808043)) (node (lf 14564270277) (lf 138001997611078) (lf 14564270277) (lf 14564270277)) (node (lf 614443) (lf 846761398649716762) (lf 614443) (lf 614443)) (lf 3408215))))) (node (node (node (node (node (lf 286731) (lf 3277145) (lf 286731) (lf 286731)) (node (lf 12550774955) (lf 126457662455886) (lf 12550774955) (lf 12550774955)) (node (lf 5167996995) (lf 138003473989712) (lf 5167996995) (lf 5167996995)) (node (lf 1941707) (lf 882790195668746266) (lf 1941707) (lf 1941707))) (node (node (lf 113261375774858) (lf 119858847760436) (lf 113261375774858) (lf 113261375774858)) (node (lf 132503030849681) (lf 9298140915524447191126) (lf 132503030849681) (lf 132503030849681)) (node (lf 101553901350691461298454544) (lf 7010555458514021908492) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507124990128) (lf 846767994779959334) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10268893333) (lf 8855247897879028072492) (lf 10268893333) (lf 10268893333)) (node (lf 828762948696850582) (lf 1022413882368851988) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1126020317460381850) (lf 972855590743834638) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2056315) (lf 972886377472131142) (lf 2056315) (lf 2056315))) (node (node (lf 29140078338083) (lf 126455917625396) (lf 29140078338083) (lf 29140078338083)) (node (lf 69823216705591) (lf 1130506871569350692) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892579) (lf 1044916484390387732) (lf 1892579) (lf 1892579)) (lf 3522845))) (node (node (node (lf 598041) (lf 3424615) (lf 598041) (lf 598041)) (node (lf 90673421238057828838834188) (lf 136354072559706) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 42336231399437) (lf 6493893502061884063756) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693645) (lf 8560036935707285307424) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879456909) (lf 1687630) (lf 11879456909) (lf 11879456909)) (node (lf 12148170915) (lf 9372081021903331885156) (lf 12148170915) (lf 12148170915)) (node (lf 12544308438262711205956) (lf 8560136003903971360780) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 2056419) (lf 7969876242132420296752) (lf 2056419) (lf 2056419))) (node (node (lf 102264984453258) (lf 7600977387255553949740) (lf 102264984453258) (lf 102264984453258)) (node (lf 833265998702641304) (lf 1022413882503069718) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123709890977997) (lf 693635711844433940) (lf 123709890977997) (lf 123709890977997)) (lf 1139548160517701820)) (node (node (lf 1026915284316102818) (lf 112162400469046) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 14161584323) (lf 1022418282294476848) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563297027211302) (lf 7969786155846221561878) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457325))) (node (node (node (lf 10403045515) (lf 3449251) (lf 10403045515) (lf 10403045515)) (node (lf 8707709974640019669132) (lf 136355548954736) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472097464516) (lf 8559955859918876213260) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584211047) (lf 855771895499833376) (lf 7584211047) (lf 7584211047))) (node (node (lf 7748434236364146507923) (lf 117661569302606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447603) (lf 1022425976460066828) (lf 103916265447603) (lf 103916265447603)) (node (lf 972895731106496662) (lf 6124985643284297842702) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16712114357) (lf 846777891324133432) (lf 16712114357) (lf 16712114357))) (node (node (lf 2214764557) (lf 8855274920576303972398) (lf 2214764557) (lf 2214764557)) (node (lf 103916399648923) (lf 1022418280818081818) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825364451415) (lf 747678907372978196) (lf 69825364451415) (lf 69825364451415)) (lf 8389599329)) (node (node (lf 1035927981128999074) (lf 125356808634426) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 125357748953282) (lf 1130507972691607612) (lf 125357748953282) (lf 125357748953282)) (node (lf 62129454227497) (lf 1044917583902015510) (lf 62129454227497) (lf 62129454227497)) (lf 3473723))) (node (node (node (lf 918828891648401546) (lf 1409068) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8781505959783715651750) (lf 8855473095452583051340) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405532684431) (lf 6789122472035066576908) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911023) (lf 792723699739787300) (lf 16040911023) (lf 16040911023))) (node (node (lf 118209782145171) (lf 138553095848026) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638441930791) (lf 1130511268139532302) (lf 34638441930791) (lf 34638441930791)) (node (lf 1117015867454570648) (lf 8117288046444081840142) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8121147449) (lf 990895278289190972) (lf 8121147449) (lf 8121147449))) (node (node (lf 6509830161) (lf 8265069182209072152622) (lf 6509830161) (lf 6509830161)) (node (lf 4094074925) (lf 1022421579755667488) (lf 4094074925) (lf 4094074925)) (node (lf 53332555735073) (lf 7969840197942238478356) (lf 53332555735073) (lf 53332555735073)) (lf 3293449)) (node (node (lf 12416524455) (lf 8855464078357723643962) (lf 12416524455) (lf 12416524455)) (node (lf 5973286983) (lf 1022435875822960708) (lf 5973286983) (lf 5973286983)) (node (lf 9150666052579047833768) (lf 7305703371390492999706) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3178833)))) (node (node (node (node (lf 548899) (lf 3440987) (lf 548899) (lf 548899)) (node (lf 11745452171) (lf 139651802185806) (lf 11745452171) (lf 11745452171)) (node (lf 13893214411) (lf 138004279394384) (lf 13893214411) (lf 13893214411)) (node (lf 1958091) (lf 84668704227354) (lf 1958091) (lf 1958091))) (node (node (lf 3288473615) (lf 1490998) (lf 3288473615) (lf 3288473615)) (node (lf 1080961229026328744) (lf 9298185951520720978006) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 745555) (lf 7969786150348663422988) (lf 745555) (lf 745555)) (node (lf 958563) (lf 1044926379995037734) (lf 958563) (lf 958563))) (node (node (lf 10805780629) (lf 9297996777246626889772) (lf 10805780629) (lf 10805780629)) (node (lf 66524279136309) (lf 1130507970007253012) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389369947) (lf 990869989656068110) (lf 8389369947) (lf 8389369947)) (node (lf 1007675) (lf 120952588042320) (lf 1007675) (lf 1007675))) (node (node (lf 55528894341157) (lf 8043699249423435006004) (lf 55528894341157) (lf 55528894341157)) (node (lf 140200551866551) (lf 124805576261668) (lf 140200551866551) (lf 140200551866551)) (node (lf 57731139018789) (lf 5903651740395191353366) (lf 57731139018789) (lf 57731139018789)) (lf 3277089))) (node (node (node (lf 1384593) (lf 3391851) (lf 1384593) (lf 1384593)) (node (lf 103915460059301) (lf 131956428636256) (lf 103915460059301) (lf 103915460059301)) (node (lf 51132458639373) (lf 7969633027961332547596) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315497005) (lf 7305703374689027883040) (lf 7315497005) (lf 7315497005))) (node (node (lf 1543675923) (lf 1867876) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 1022395190134030348) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 8560145011103226118156) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 8560181059691454447664) (lf 1728691) (lf 1728691))) (node (node (lf 981886983751221386) (lf 9298077842039919706156) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1116994424494424216) (lf 1022424877619511318) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1135030266232520908) (lf 6493974571253223391252) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 115457101795695841518534718)) (node (node (lf 1368103) (lf 131953610063926) (lf 1368103) (lf 1368103)) (node (lf 8338874188302428700867) (lf 1022435874480783408) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1071984270166999238) (lf 8117396137233185439766) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3309873))) (node (node (node (lf 13624369291) (lf 3416479) (lf 13624369291) (lf 13624369291)) (node (lf 34637904994343) (lf 139654620758136) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707854107422429315212) (lf 675616916227932172) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735143) (lf 882793493264105504) (lf 8523735143) (lf 8523735143))) (node (node (lf 98966248267922) (lf 131955220676686) (lf 98966248267922) (lf 98966248267922)) (node (lf 103916265447573) (lf 1022438071088152588) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510288983) (lf 666610815545278478) (lf 6510288983) (lf 6510288983)) (node (lf 8523817079) (lf 990893079400251448) (lf 8523817079) (lf 8523817079))) (node (node (lf 6241394701) (lf 117659421818926) (lf 6241394701) (lf 6241394701)) (node (lf 9224227824150620029098) (lf 124804905173018) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332690051153) (lf 7231916391796985692180) (lf 53332690051153) (lf 53332690051153)) (lf 3162371)) (node (node (lf 2751782949) (lf 138550948364346) (lf 2751782949) (lf 2751782949)) (node (lf 56630687948871) (lf 1022435875286089788) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835916005) (lf 7010483408616565243930) (lf 136904835916005) (lf 136904835916005)) (lf 3547567))) (node (node (node (lf 1215997189231337482) (lf 136350985551916) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 8781505959233624260750) (lf 8043744299713359953998) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130855776895118) (lf 720652911562194956) (lf 130855776895118) (lf 130855776895118)) (node (lf 9372026984762097385646) (lf 7010609514903689986084) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 117659959230615) (lf 131956697071716) (lf 117659959230615) (lf 117659959230615)) (node (lf 34638307581975) (lf 137998239399950) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 7010609502809062080526) (lf 1794139) (lf 1794139)) (node (lf 8120901689) (lf 8117450202418946539582) (lf 8120901689) (lf 8120901689))) (node (node (lf 15033704600) (lf 6863008549512073887796) (lf 15033704600) (lf 15033704600)) (node (lf 103916399665325) (lf 1130512368859136032) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510288929) (lf 855765298430066708) (lf 6510288929) (lf 6510288929)) (lf 3211535)) (node (node (lf 15637749925) (lf 117661435084876) (lf 15637749925) (lf 15637749925)) (node (lf 7047028805) (lf 1044959921273897028) (lf 7047028805) (lf 7047028805)) (node (lf 893003) (lf 792718203121172506) (lf 893003) (lf 893003)) (lf 3293521)))) (node (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 131955757547606) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198019) (lf 1044959922616074328) (lf 13893198019) (lf 13893198019)) (node (lf 2056395) (lf 990876586725834778) (lf 2056395) (lf 2056395))) (node (node (lf 5435957261) (lf 1523770) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 8855464095949909688410) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 6936804511016068513804) (lf 14698602707) (lf 14698602707)) (node (lf 1007667) (lf 7305757426680649449520) (lf 1007667) (lf 1007667))) (node (node (lf 14563942553) (lf 119858310889516) (lf 14563942553) (lf 14563942553)) (node (lf 94300641405253634983526424) (lf 124804502519828) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6510321741) (lf 6936651393026784149524) (lf 6510321741) (lf 6510321741)) (node (lf 2056379) (lf 1044956066809102428) (lf 2056379) (lf 2056379))) (node (node (lf 10773348927599370633253) (lf 8412697181293080428596) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 1144019321196298414) (lf 1044959919126413348) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 134705812644005) (lf 6789122477532624715798) (lf 134705812644005) (lf 134705812644005)) (lf 3309861))) (node (node (node (lf 1646761) (lf 3482023) (lf 1646761) (lf 1646761)) (node (lf 130304812916909) (lf 126459138850916) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344827939107644646129676) (lf 5903624713299868942348) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175177901) (lf 8560081971703559094304) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403094675) (lf 2064508) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 1022401787203895308) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 891789698342109196) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389566565) (lf 972874282844225584) (lf 8389566565) (lf 8389566565))) (node (node (lf 4093911067) (lf 8855419034664868462636) (lf 4093911067) (lf 4093911067)) (node (lf 94905178124558541550665754) (lf 1022435872735952918) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138553499295948) (lf 720657309608706068) (lf 138553499295948) (lf 138553499295948)) (lf 140204511707326)) (node (node (lf 10847144907794660253730) (lf 8265060179407863906358) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 6778560579) (lf 1022420481854636088) (lf 6778560579) (lf 6778560579)) (node (lf 1908841) (lf 846759198686937110) (lf 1908841) (lf 1908841)) (lf 3408183))) (node (node (node (lf 5167521805) (lf 3359103) (lf 5167521805) (lf 5167521805)) (node (lf 91277957943850287122169894) (lf 8265123241897275113548) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232238784583) (lf 6789095450437302304780) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523735087) (lf 8560181050895361425440) (lf 8523735087) (lf 8523735087))) (node (node (lf 12080840853) (lf 123159664394326) (lf 12080840853) (lf 12080840853)) (node (lf 103915996881045) (lf 1022398488803180558) (lf 103915996881045) (lf 103915996881045)) (node (lf 103972048137830297584074776) (lf 6125012664882062114830) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8523800679) (lf 882808886426894396) (lf 8523800679) (lf 8523800679))) (node (node (lf 6241624085) (lf 126455514972206) (lf 6241624085) (lf 6241624085)) (node (lf 9224227823600260169882) (lf 124804905287706) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510338137) (lf 792714904586289172) (lf 6510338137) (lf 6510338137)) (lf 3416479)) (node (node (lf 3288670245) (lf 8855355991966666555450) (lf 3288670245) (lf 3288670245)) (node (lf 963883583378350274) (lf 138001326522428) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 136904835899593) (lf 8560009910810986151962) (lf 136904835899593) (lf 136904835899593)) (lf 3260743))) (node (node (node (lf 1216014783430647818) (lf 113261375242286) (lf 1216014783430647818) (lf 1216014783430647818)) (node (lf 11215841098488869093392) (lf 9371909873022863589454) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 62127843434573) (lf 6936714439023520940044) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584161873) (lf 846766896207855652) (lf 7584161873) (lf 7584161873))) (node (node (lf 3825410071) (lf 139653412798566) (lf 3825410071) (lf 3825410071)) (node (lf 101717107957911) (lf 1022438071222370318) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357895706) (lf 846754801579950094) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905641238713) (lf 972885277557784644) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 2617548835) (lf 102266661453876) (lf 2617548835) (lf 2617548835)) (node (lf 103916332548268) (lf 1022438072430329888) (lf 103916332548268) (lf 103916332548268)) (node (lf 123709823844512) (lf 882786896194338836) (lf 123709823844512) (lf 123709823844512)) (lf 3211543)) (node (node (lf 8560118009301034123428) (lf 131955086458956) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13490512069) (lf 1130522267014070342) (lf 13490512069) (lf 13490512069)) (node (lf 909355) (lf 846761397710192666) (lf 909355) (lf 909355)) (lf 3424597)))) (node (node (node (node (lf 106663500726410) (lf 3424613) (lf 106663500726410) (lf 106663500726410)) (node (lf 33538124849165) (lf 123159932829786) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698504331) (lf 5460875833932270125068) (lf 14698504331) (lf 14698504331)) (node (lf 8389533805) (lf 8117306070738196004896) (lf 8389533805) (lf 8389533805))) (node (node (lf 9731956877) (lf 131953878499386) (lf 9731956877) (lf 9731956877)) (node (lf 3959873587) (lf 9298194966416557129828) (lf 3959873587) (lf 3959873587)) (node (lf 14698569875) (lf 846753701128798220) (lf 14698569875) (lf 14698569875)) (node (lf 2056437) (lf 846773493277622320) (lf 2056437) (lf 2056437))) (node (node (lf 6107127819) (lf 131952938975276) (lf 6107127819) (lf 6107127819)) (node (lf 136901614297257) (lf 1130524462681915412) (lf 136901614297257) (lf 136901614297257)) (node (lf 8389369933) (lf 6493947549655459119124) (lf 8389369933) (lf 8389369933)) (lf 139104127525053)) (node (node (lf 125905692598437) (lf 102266795671606) (lf 125905692598437) (lf 125905692598437)) (node (lf 1144019321196298414) (lf 1130507971215212582) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 9003074083391570215076) (lf 8117315072439892623382) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3260711))) (node (node (node (lf 9597722763) (lf 3473779) (lf 9597722763) (lf 9597722763)) (node (lf 6936768500368374268044) (lf 139653278580836) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793849485) (lf 7010429357724455305228) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980484301) (lf 846764696245076000) (lf 16980484301) (lf 16980484301))) (node (node (lf 12013723795) (lf 123158993305676) (lf 12013723795) (lf 12013723795)) (node (lf 33538661720085) (lf 1022418279878557708) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441649815) (lf 1044912086343876620) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852564533) (lf 7010609525898806263864) (lf 7852564533) (lf 7852564533))) (node (node (lf 6241345557) (lf 8043591159733843034158) (lf 6241345557) (lf 6241345557)) (node (lf 105016045559987) (lf 1022405086678351898) (lf 105016045559987) (lf 105016045559987)) (node (lf 53332690001999) (lf 738671708118220820) (lf 53332690001999) (lf 53332690001999)) (lf 8523817073)) (node (node (lf 127005875298467) (lf 113262180548666) (lf 127005875298467) (lf 127005875298467)) (node (lf 125907840311491) (lf 1022435875017654328) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273498665) (lf 855766398881218582) (lf 57731273498665) (lf 57731273498665)) (lf 3309881))) (node (node (node (lf 112711552835723) (lf 3473791) (lf 112711552835723) (lf 112711552835723)) (node (lf 105015240155279) (lf 9298167931624653324364) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232104501263) (lf 693631313797922828) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175194319) (lf 8117540257918819696672) (lf 16175194319) (lf 16175194319))) (node (node (lf 10256777044238889312274) (lf 139652339056726) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 9002839869819446395028) (lf 1130491476929937422) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136904298930377) (lf 8117261024846317568014) (lf 136904298930377) (lf 136904298930377)) (node (lf 7986798647) (lf 7969885255928744820796) (lf 7986798647) (lf 7986798647))) (node (node (lf 10478164998019837231116) (lf 7600977388355065577518) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 68723570860085) (lf 1022408385615937568) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510338081) (lf 8117396136133673811988) (lf 6510338081) (lf 6510338081)) (lf 3178761)) (node (node (lf 7046832169) (lf 9298086856935755857978) (lf 7046832169) (lf 7046832169)) (node (lf 1035945575865442498) (lf 1044959920871243838) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9150666052579048063176) (lf 6789194537325686030362) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3457357))) (node (node (node (lf 95667176464522) (lf 100067638165556) (lf 95667176464522) (lf 95667176464522)) (node (lf 97318524526761) (lf 9298167932724164952142) (lf 97318524526761) (lf 97318524526761)) (node (lf 62128917192777) (lf 8117315066942334484492) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192074417) (lf 792724799251415078) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5972893717) (lf 8043564137036567134252) (lf 5972893717) (lf 5972893717)) (node (lf 105015642841255) (lf 1022401787740766228) (lf 105015642841255) (lf 105015642841255)) (node (lf 1126020867820241098) (lf 882783597659455502) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 136905574121656) (lf 990899676470018116) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 11476983971) (lf 117659824472116) (lf 11476983971) (lf 11476983971)) (node (lf 1135011022429913260) (lf 1044959918857977888) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 827491) (lf 891794096388620308) (lf 827491) (lf 827491)) (lf 3326231)) (node (node (lf 3959775267) (lf 117661569302606) (lf 3959775267) (lf 3959775267)) (node (lf 15638012101) (lf 1044959921408114758) (lf 15638012101) (lf 15638012101)) (node (lf 109412288176133264657432618) (lf 8560136011600552755226) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3424599))))) (node (node (node (node (node (lf 548875) (lf 3342681) (lf 548875) (lf 548875)) (node (lf 11611234443) (lf 131955220676686) (lf 11611234443) (lf 11611234443)) (node (lf 6107537483) (lf 15234482256) (lf 6107537483) (lf 6107537483)) (node (lf 1941675) (lf 8117459189826991996954) (lf 1941675) (lf 1941675))) (node (node (lf 1187857) (lf 123157382692916) (lf 1187857) (lf 1187857)) (node (lf 132503030833321) (lf 9371927891819419615318) (lf 132503030833321) (lf 132503030833321)) (node (lf 101553901350691461164236816) (lf 7231916387398939181068) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507124957360) (lf 846767995719483430) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 10805780631) (lf 9297969755648862617644) (lf 10805780631) (lf 10805780631)) (node (lf 855785096552431766) (lf 1022418280415428628) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1810525) (lf 990869989521752078) (lf 1810525) (lf 1810525)) (node (lf 1024123) (lf 990900775981645894) (lf 1024123) (lf 1024123))) (node (node (lf 55528357404707) (lf 131953475846196) (lf 55528357404707) (lf 55528357404707)) (node (lf 69823216705583) (lf 1130507971080994852) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859779) (lf 8117540251321749930004) (lf 1859779) (lf 1859779)) (lf 3178785))) (node (node (node (lf 598057) (lf 3457383) (lf 598057) (lf 598057)) (node (lf 90673421238059478307602444) (lf 138553095848026) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 51132727140421) (lf 7010402336126691033100) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315693613) (lf 6789194540624220913696) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879587985) (lf 1753174) (lf 11879587985) (lf 11879587985)) (node (lf 12148170899) (lf 9298240003512342544486) (lf 12148170899) (lf 12148170899)) (node (lf 12544308438262711205908) (lf 855760900383555596) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 2056403) (lf 8117450194722365145136) (lf 2056403) (lf 2056403))) (node (node (lf 119857170497674) (lf 7896125292435443646508) (lf 119857170497674) (lf 119857170497674)) (node (lf 1116994424628740264) (lf 1022418280549646358) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 139103322218715) (lf 8117261028144852451348) (lf 139103322218715) (lf 139103322218715)) (lf 9335178535360133824700)) (node (node (lf 1026919682362613922) (lf 123157516910646) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 13624729795) (lf 1022424879364341808) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777095) (lf 8117360108436166410262) (lf 131407277777095) (lf 131407277777095)) (lf 3457327))) (node (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (node (lf 8707709976289488437388) (lf 138554572243056) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 990904631520952460) (lf 5903633720499123699724) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8523751535) (lf 855771896439357472) (lf 8523751535) (lf 8523751535))) (node (node (lf 1220629) (lf 119860592590926) (lf 1220629) (lf 1220629)) (node (lf 101716973740197) (lf 1130512367516958732) (lf 101716973740197) (lf 101716973740197)) (node (lf 118761685827734) (lf 6493920524759159963662) (lf 118761685827734) (lf 118761685827734)) (node (lf 16980549861) (lf 8117423177522647384120) (lf 16980549861) (lf 16980549861))) (node (node (lf 4093911061) (lf 9150422825756193669166) (lf 4093911061) (lf 4093911061)) (node (lf 103916399583387) (lf 1022420479841370138) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825364451407) (lf 6789194534027151147028) (lf 69825364451407) (lf 69825364451407)) (lf 8389533793)) (node (node (lf 1035927981531660455) (lf 126456320278586) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 125358017388738) (lf 1022424880169648188) (lf 125358017388738) (lf 125358017388738)) (node (lf 66527500738633) (lf 6493974574551758274586) (lf 66527500738633) (lf 66527500738633)) (lf 3506491))) (node (node (node (lf 112161729912970) (lf 112161729380396) (lf 112161729912970) (lf 112161729912970)) (node (lf 8781442908838841073806) (lf 9150621000632472748108) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130855776895174) (lf 6936696424625011425292) (lf 130855776895174) (lf 130855776895174)) (node (lf 17114718415) (lf 7969786163542802956324) (lf 17114718415) (lf 17114718415))) (node (node (lf 100065759912082) (lf 139652607492186) (lf 100065759912082) (lf 100065759912082)) (node (lf 34638441930775) (lf 1022425976594284558) (lf 34638441930775) (lf 34638441930775)) (node (lf 1117012018962432152) (lf 8560009904213916385294) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 66528440164409) (lf 103360401899580) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 1297089471455625232) (lf 8486430111093989425198) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 68723570810925) (lf 1130507970812559392) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510321697) (lf 8117414150532183326740) (lf 6510321697) (lf 6510321697)) (lf 3326217)) (node (node (lf 15637749927) (lf 9298239979323086733370) (lf 15637749927) (lf 15637749927)) (node (lf 7047028807) (lf 1130522266879852612) (lf 7047028807) (lf 7047028807)) (node (lf 9150666052578913616040) (lf 792718202181648410) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3211601)))) (node (node (node (node (lf 1161964990027153418) (lf 3473755) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 12550758563) (lf 119861129461846) (lf 12550758563) (lf 12550758563)) (node (lf 13758980291) (lf 1022438076188426328) (lf 13758980291) (lf 13758980291)) (node (lf 1958059) (lf 1044919782925271066) (lf 1958059) (lf 1958059))) (node (node (lf 5435957263) (lf 112162400469046) (lf 5435957263) (lf 5435957263)) (node (lf 1080961229026328720) (lf 9298194958719975735382) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 680003) (lf 8117360102938608271372) (lf 680003) (lf 680003)) (node (lf 974947) (lf 990883183795601446) (lf 974947) (lf 974947))) (node (node (lf 12416393365) (lf 112161729380396) (lf 12416393365) (lf 12416393365)) (node (lf 66524279136297) (lf 1022424877485293588) (lf 66524279136297) (lf 66524279136297)) (node (lf 761947) (lf 5903633724897170210836) (lf 761947) (lf 761947)) (node (lf 2072827) (lf 1044956066809086032) (lf 2072827) (lf 2072827))) (node (node (lf 10773132750418941878306) (lf 8412634130898297126964) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 140200551866543) (lf 1022435873675477028) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076773038304280644) (lf 8117261029244364079126) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3178789))) (node (node (node (lf 1646737) (lf 3457387) (lf 1646737) (lf 1646737)) (node (lf 103915728511141) (lf 136354475212896) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939109294114947140) (lf 8117206980551277395980) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175177957) (lf 792721500716531744) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812111379) (lf 1884262) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 1130481581190922252) (lf 12550824099) (lf 12550824099)) (node (lf 52232775721031) (lf 8117450174931155845132) (lf 52232775721031) (lf 52232775721031)) (node (lf 1126034062429536434) (lf 990888681219424304) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 981886983751221386) (lf 7896134299634698403884) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1531963) (lf 1022425977131155478) (lf 1531963) (lf 1531963)) (node (lf 123160135155916) (lf 6789122476433113088020) (lf 123160135155916) (lf 123160135155916)) (lf 17114808558)) (node (node (lf 30239724216359) (lf 136351656640566) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613893) (lf 1022438073504071728) (lf 1613893) (lf 1613893)) (node (lf 1071984270166999206) (lf 7010609507207108591638) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3375413))) (node (node (node (lf 7453250302387237781643) (lf 3441021) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189316623) (lf 139654889193596) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062970472097415308) (lf 5903651734897633214476) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7449927759) (lf 8117450185926272122912) (lf 7449927759) (lf 7449927759))) (node (node (lf 10201768082) (lf 138552290541646) (lf 10201768082) (lf 10201768082)) (node (lf 101716973625493) (lf 1130524462145044492) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120901719) (lf 8117234003248553295886) (lf 8120901719) (lf 8120901719)) (node (lf 8121147495) (lf 7231979464182001549372) (lf 8121147495) (lf 8121147495))) (node (node (lf 6241624097) (lf 119858445107246) (lf 6241624097) (lf 6241624097)) (node (lf 9224227824150620029082) (lf 1022435873004388378) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510338141) (lf 7305703368091958116372) (lf 6510338141) (lf 6510338141)) (lf 3227907)) (node (node (lf 3288670247) (lf 139650460008506) (lf 3288670247) (lf 3288670247)) (node (lf 12027664488512367419458) (lf 1130522266342981692) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 136905372803303) (lf 720660608143589402) (lf 136905372803303) (lf 136905372803303)) (lf 3195205))) (node (node (node (lf 1216014781417381898) (lf 98967723868206) (lf 1216014781417381898) (lf 1216014781417381898)) (node (lf 1450033) (lf 8265105228598277226574) (lf 1450033) (lf 1450033)) (node (lf 130855776862350) (lf 8117288045344570212364) (lf 130855776862350) (lf 130855776862350)) (node (lf 1974385) (lf 7231970443788607258660) (lf 1974385) (lf 1974385))) (node (node (lf 1253401) (lf 136354743648356) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407855654) (lf 1022435872199081998) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52233044189211) (lf 846754800640425998) (lf 52233044189211) (lf 52233044189211)) (node (lf 66527500640313) (lf 990896377935134782) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 15033704592) (lf 100067638165556) (lf 15033704592) (lf 15033704592)) (node (lf 139100906021045) (lf 124805307826208) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510223393) (lf 8117423157731438084116) (lf 6510223393) (lf 6510223393)) (lf 3244303)) (node (node (lf 12416589993) (lf 119860458373196) (lf 12416589993) (lf 12416589993)) (node (lf 5973352521) (lf 124807857963078) (lf 5973352521) (lf 5973352521)) (node (lf 892971) (lf 8560081968405024210970) (lf 892971) (lf 892971)) (lf 3342673)))) (node (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 33538393350181) (lf 136353804124246) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698537163) (lf 124809334472796) (lf 14698537163) (lf 14698537163)) (node (lf 1663147) (lf 8560280126788628873242) (lf 1663147) (lf 1663147))) (node (node (lf 3288604689) (lf 112162668904506) (lf 3288604689) (lf 3288604689)) (node (lf 3691421747) (lf 8486529217773582450784) (lf 3691421747) (lf 3691421747)) (node (lf 14430134467) (lf 8117396131735627300876) (lf 14430134467) (lf 14430134467)) (node (lf 811091) (lf 846773492338098224) (lf 811091) (lf 811091))) (node (node (lf 14564139161) (lf 123156845821996) (lf 14564139161) (lf 14564139161)) (node (lf 11511308765289750265880) (lf 137998642053140) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 8389402717) (lf 675621313334919188) (lf 8389402717) (lf 8389402717)) (lf 2072701)) (node (node (lf 125905692565667) (lf 8855419039062914973748) (lf 125905692565667) (lf 125905692565667)) (node (lf 139650796044470) (lf 1022413883576811558) (lf 139650796044470) (lf 139650796044470)) (node (lf 128108474179749) (lf 720658409120333846) (lf 128108474179749) (lf 128108474179749)) (lf 3162407))) (node (node (node (lf 109962438312080) (lf 3359091) (lf 109962438312080) (lf 109962438312080)) (node (lf 130304007577741) (lf 131956697071716) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114897932) (lf 6493920523659648335884) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16980484325) (lf 828750297735561248) (lf 16980484325) (lf 16980484325))) (node (node (lf 12013707411) (lf 2080894) (lf 12013707411) (lf 12013707411)) (node (lf 33538930286629) (lf 1022405085738827788) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511432038939215151174) (lf 972854491232206860) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1024117) (lf 990888681353740336) (lf 1024117) (lf 1024117))) (node (node (lf 6241394715) (lf 8855464070661142249516) (lf 6241394715) (lf 6241394715)) (node (lf 94905178124558541550600218) (lf 1022438071759241238) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332690034775) (lf 8117288049742616723476) (lf 53332690034775) (lf 53332690034775)) (lf 8523849849)) (node (node (lf 10847144912192706764834) (lf 9150611981338590085174) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 5167980613) (lf 1022424879901212728) (lf 5167980613) (lf 5167980613)) (node (lf 62129454243941) (lf 7969840199041750106134) (lf 62129454243941) (lf 62129454243941)) (lf 3178809))) (node (node (node (lf 5167751181) (lf 3383707) (lf 5167751181) (lf 5167751181)) (node (lf 97318524510351) (lf 8855419052257054507084) (lf 97318524510351) (lf 97318524510351)) (node (lf 61028331806791) (lf 6936669403027247153164) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449731119) (lf 990879885126402080) (lf 7449731119) (lf 7449731119))) (node (node (lf 1237015) (lf 125358687682646) (lf 1237015) (lf 1237015)) (node (lf 6936804533563976614036) (lf 1022399588314824718) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 136904298930391) (lf 6493947546356924235790) (lf 136904298930391) (lf 136904298930391)) (node (lf 8523800663) (lf 7969876248729490063420) (lf 8523800663) (lf 8523800663))) (node (node (lf 6241624077) (lf 136351119769646) (lf 6241624077) (lf 6241624077)) (node (lf 1548349) (lf 137999044821018) (lf 1548349) (lf 1548349)) (node (lf 53332690018337) (lf 8560081965106489327636) (lf 53332690018337) (lf 53332690018337)) (lf 3449251)) (node (node (lf 3825541157) (lf 8265069188806141919290) (lf 3825541157) (lf 3825541157)) (node (lf 1035941177416278210) (lf 1044959920737026108) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 136904835899561) (lf 8117306067439661121562) (lf 136904835899561) (lf 136904835899561)) (lf 3342663))) (node (node (node (lf 96216999387275) (lf 119858445107246) (lf 96216999387275) (lf 96216999387275)) (node (lf 11216124826914795126800) (lf 8265123242996786741326) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62128917192783) (lf 7969732107153134878732) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584161841) (lf 882795692287361060) (lf 7584161841) (lf 7584161841))) (node (node (lf 5972893719) (lf 139654083887216) (lf 5972893719) (lf 5972893719)) (node (lf 105015777091751) (lf 124804099981326) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584816600607743361050) (lf 8560136005003482988558) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 136905641107641) (lf 107758448410692) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 11208532131) (lf 9297996781644673400884) (lf 11208532131) (lf 11208532131)) (node (lf 1135011022429913260) (lf 1130524463487221792) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15101296800) (lf 8117450179329202356244) (lf 15101296800) (lf 15101296800)) (lf 3227927)) (node (node (lf 3154485291) (lf 136353133035596) (lf 3154485291) (lf 3154485291)) (node (lf 14564270279) (lf 1022438074980466758) (lf 14564270279) (lf 14564270279)) (node (lf 811083) (lf 7969840201240773361690) (lf 811083) (lf 811083)) (lf 3473749)))) (node (node (node (node (lf 204817) (lf 3457381) (lf 204817) (lf 204817)) (node (lf 90671650296583557193433100) (lf 125358956118106) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8043708269824413548682) (lf 5682236762817187397644) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584194637) (lf 6494001599448057430048) (lf 7584194637) (lf 7584194637))) (node (node (lf 10805715087) (lf 138550948364346) (lf 10805715087) (lf 10805715087)) (node (lf 3691405347) (lf 9150666049822886068324) (lf 3691405347) (lf 3691405347)) (node (lf 981902380672499858) (lf 7969840193544191967244) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007267) (lf 8560136023695180660784) (lf 2007267) (lf 2007267))) (node (node (lf 6107389979) (lf 136350985551916) (lf 6107389979) (lf 6107389979)) (node (lf 136901614297241) (lf 124804502634516) (lf 136901614297241) (lf 136901614297241)) (node (lf 761933) (lf 6789095454835348815892) (lf 761933) (lf 761933)) (lf 1139548161054703836)) (node (node (lf 125906229469349) (lf 8855274924974350483510) (lf 125906229469349) (lf 125906229469349)) (node (lf 4765294659) (lf 1022424878693253158) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 6936768487716607623190) (lf 57731273252903) (lf 57731273252903)) (lf 3309863))) (node (node (node (lf 10403029131) (lf 3506547) (lf 10403029131) (lf 10403029131)) (node (lf 8707709976289488486564) (lf 131956831289446) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960629957) (lf 666609716033650700) (lf 130306960629957) (lf 130306960629957)) (node (lf 16980484269) (lf 8117414157129253093408) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161207443) (lf 126457528238156) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 1022420478901846028) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118211661586583) (lf 8117540246923703418892) (lf 118211661586583) (lf 118211661586583)) (node (lf 958517) (lf 846777890384609336) (lf 958517) (lf 958517))) (node (node (lf 4093861901) (lf 100067235512366) (lf 4093861901) (lf 4093861901)) (node (lf 105016045559979) (lf 1130491477735243802) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825498701911) (lf 8117306064141126238228) (lf 69825498701911) (lf 69825498701911)) (lf 8523817057)) (node (node (lf 127005875364007) (lf 117660227125306) (lf 127005875364007) (lf 127005875364007)) (node (lf 125907840344261) (lf 1022438074040942648) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642343) (lf 882787995705966614) (lf 66528037642343) (lf 66528037642343)) (lf 3359035))) (node (node (node (lf 112711552868493) (lf 3506559) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403519221903) (lf 8486529206778466173004) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364644900102929465414) (lf 8117261023746805940236) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194287) (lf 972865486751203360) (lf 16175194287) (lf 16175194287))) (node (node (lf 1252047979033067543) (lf 123159932829786) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 9002857884217955877012) (lf 1022413881966198798) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136904298930329) (lf 693632414249074702) (lf 136904298930329) (lf 136904298930329)) (node (lf 2039929) (lf 891816086621175868) (lf 2039929) (lf 2039929))) (node (node (lf 10478164998020239884300) (lf 8043699246124900122670) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 4094124077) (lf 1022413883174158368) (lf 4094124077) (lf 4094124077)) (node (lf 6510321753) (lf 828743701605318676) (lf 6510321753) (lf 6510321753)) (lf 3211529)) (node (node (lf 7046897705) (lf 8855401027962940342330) (lf 7046897705) (lf 7046897705)) (node (lf 1646665) (lf 1022425980218163268) (lf 1646665) (lf 1646665)) (node (lf 9150666052579048063144) (lf 6936768489915630878746) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3490125))) (node (node (node (lf 113259362508938) (lf 1474612) (lf 113259362508938) (lf 113259362508938)) (node (lf 97318524526737) (lf 9371954909019137376334) (lf 97318524526737) (lf 97318524526737)) (node (lf 101553310987325458780586000) (lf 747674510265991180) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507124990184) (lf 6936804525309719674918) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 3825475609) (lf 6862999537914772619308) (lf 3825475609) (lf 3825475609)) (node (lf 105015642841239) (lf 1130488178797658132) (lf 105015642841239) (lf 105015642841239)) (node (lf 1126020867820241050) (lf 882783598598979598) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 136905573990584) (lf 972886377069412422) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 12013854883) (lf 119858847760436) (lf 12013854883) (lf 12013854883)) (node (lf 138551150149804) (lf 1022413883442593828) (lf 138551150149804) (lf 138551150149804)) (node (lf 843875) (lf 972858889278717972) (lf 843875) (lf 843875)) (lf 3375389)) (node (node (lf 3959775243) (lf 119860592590926) (lf 3959775243) (lf 3959775243)) (node (lf 15638143177) (lf 124809065988176) (lf 15638143177) (lf 15638143177)) (node (lf 1958125) (lf 8117423161029972967450) (lf 1958125) (lf 1958125)) (lf 3473751))))) (node (node (node (node (node (lf 286739) (lf 3359067) (lf 286739) (lf 286739)) (node (lf 11745452195) (lf 136353267253326) (lf 11745452195) (lf 11745452195)) (node (lf 5167996939) (lf 16845094992) (lf 5167996939) (lf 5167996939)) (node (lf 1958115) (lf 891797394923503642) (lf 1958115) (lf 1958115))) (node (node (lf 1140973581) (lf 125356405981236) (lf 1140973581) (lf 1140973581)) (node (lf 132503030833297) (lf 8412724221582542372950) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728595) (lf 7305703363693911605260) (lf 1728595) (lf 1728595)) (node (lf 132506990739632) (lf 8117423167627042734118) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 12416393367) (lf 100067101294636) (lf 12416393367) (lf 12416393367)) (node (lf 855784546461073558) (lf 1022420479438716948) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510321755) (lf 1044913185855504398) (lf 6510321755) (lf 6510321755)) (node (lf 1040507) (lf 990910671452045392) (lf 1040507) (lf 1040507))) (node (node (lf 55528894275619) (lf 136351522422836) (lf 55528894275619) (lf 55528894275619)) (node (lf 69823216672815) (lf 1022424878559035428) (lf 69823216672815) (lf 69823216672815)) (node (lf 1859747) (lf 972858889681436692) (lf 1859747) (lf 1859747)) (lf 3211553))) (node (node (node (lf 1188989886728962064) (lf 3309929) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 103915728511147) (lf 125359358771296) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388872717) (lf 7231763265011608305676) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501005) (lf 6936768493214165762080) (lf 8389501005) (lf 8389501005))) (node (node (lf 792721505079378060) (lf 1785946) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 12550856883) (lf 9298276032309361573990) (lf 12550856883) (lf 12550856883)) (node (lf 12544308438262308438036) (lf 8117423153333391573004) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 1859795) (lf 8560172052492199690288) (lf 1859795) (lf 1859795))) (node (node (lf 119859250946194) (lf 8486421102795223040044) (lf 119859250946194) (lf 119859250946194)) (node (lf 1116994424628740248) (lf 1022420479572934678) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 139103053766861) (lf 693635712783958036) (lf 139103053766861) (lf 139103053766861)) (lf 2089087)) (node (node (lf 1026919682631049378) (lf 125356540198966) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14161600707) (lf 124806381568048) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777063) (lf 8560081966206000955414) (lf 131407277777063) (lf 131407277777063)) (lf 3178801))) (node (node (node (lf 13624270987) (lf 3219847) (lf 13624270987) (lf 13624270987)) (node (lf 1433647) (lf 139654083887216) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 6493929530858903093260) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584211023) (lf 8560145022098342395936) (lf 7584211023) (lf 7584211023))) (node (node (lf 204821) (lf 123159127523406) (lf 204821) (lf 204821)) (node (lf 103915996995749) (lf 124803965648908) (lf 103915996995749) (lf 103915996995749)) (node (lf 118211594469526) (lf 7010429358823966933006) (lf 118211594469526) (lf 118211594469526)) (node (lf 16980549813) (lf 855785090578890808) (lf 16980549813) (lf 16980549813))) (node (node (lf 6241394709) (lf 112161863598126) (lf 6241394709) (lf 6241394709)) (node (lf 105015911276699) (lf 1022424877887946778) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364418639) (lf 6936768486617095995412) (lf 69825364418639) (lf 69825364418639)) (lf 8121098337)) (node (node (lf 1035927981531652258) (lf 131953878499386) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 125358017413317) (lf 124807186874428) (lf 125358017413317) (lf 125358017413317)) (node (lf 108807751488355205353373736) (lf 6789122479731647971354) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3522875))) (node (node (node (lf 112161729937549) (lf 113261241024556) (lf 112161729937549) (lf 112161729937549)) (node (lf 8781505959783715651726) (lf 9150666036628746534988) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 113813011087502) (lf 7010483400919983849484) (lf 113813011087502) (lf 113813011087502)) (node (lf 17114718383) (lf 8560081973902582349860) (lf 17114718383) (lf 17114718383))) (node (node (lf 117657945956498) (lf 125359358771296) (lf 117657945956498) (lf 117657945956498)) (node (lf 31339772698647) (lf 1130512367651176462) (lf 31339772698647) (lf 31339772698647)) (node (lf 9150593986187843141784) (lf 6936768483318561112078) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8121032793) (lf 1044938474622943292) (lf 8121032793) (lf 8121032793))) (node (node (lf 10805772432) (lf 8412697177994545545262) (lf 10805772432) (lf 10805772432)) (node (lf 8389107765) (lf 1022424878290599968) (lf 8389107765) (lf 8389107765)) (node (lf 6510288977) (lf 846758100114833428) (lf 6510288977) (lf 6510288977)) (lf 3195149)) (node (node (lf 11879653541) (lf 9298276008120105762874) (lf 11879653541) (lf 11879653541)) (node (lf 5436416069) (lf 1022438074846249028) (lf 5436416069) (lf 5436416069)) (node (lf 893027) (lf 7969786158045244817434) (lf 893027) (lf 893027)) (lf 3244369)))) (node (node (node (node (lf 1204363) (lf 3490139) (lf 1204363) (lf 1204363)) (node (lf 12550758539) (lf 123159664394326) (lf 12550758539) (lf 12550758539)) (node (lf 14698520779) (lf 124809066037336) (lf 14698520779) (lf 14698520779)) (node (lf 1859787) (lf 8117540254620284813338) (lf 1859787) (lf 1859787))) (node (node (lf 2214731789) (lf 125356540198966) (lf 2214731789) (lf 2214731789)) (node (lf 1080961229026295952) (lf 9298167939321234718810) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 679955) (lf 792710506539778060) (lf 679955) (lf 679955)) (node (lf 974931) (lf 828759093828583472) (lf 974931) (lf 974931))) (node (node (lf 14563877013) (lf 113261241024556) (lf 14563877013) (lf 14563877013)) (node (lf 66524279136281) (lf 1022425976996937748) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718605901) (lf 6493929535256949604372) (lf 68725718605901) (lf 68725718605901)) (node (lf 2089211) (lf 127550328914000) (lf 2089211) (lf 2089211))) (node (node (lf 10773348923201055662114) (lf 8412643138097551884340) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 140200551833775) (lf 1022438072698765348) (lf 140200551833775) (lf 140200551833775)) (node (lf 107598678076771388835266596) (lf 693636812295585814) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3195173))) (node (node (node (lf 1384601) (lf 3506539) (lf 1384601) (lf 1384601)) (node (lf 97318390243469) (lf 138553498501216) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344237589254090412032012) (lf 639588119208902668) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16980517101) (lf 8117360113933724549152) (lf 16980517101) (lf 16980517101))) (node (node (lf 1812127763) (lf 1966192) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 1022398488668962828) (lf 12550824083) (lf 12550824083)) (node (lf 52232775720983) (lf 882782499087351820) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007157) (lf 96763332132912) (lf 2007157) (lf 2007157))) (node (node (lf 2214813717) (lf 8265069181109560524844) (lf 2214813717) (lf 2214813717)) (node (lf 32439015923739) (lf 124804636737558) (lf 32439015923739) (lf 32439015923739)) (node (lf 138553499295962) (lf 6936696429023057936404) (lf 138553499295962) (lf 138553499295962)) (lf 140204511707326)) (node (node (lf 56628540203047) (lf 138550679928886) (lf 56628540203047) (lf 56628540203047)) (node (lf 5167947843) (lf 124806381682736) (lf 5167947843) (lf 5167947843)) (node (lf 1044962122311188646) (lf 7231970436092025864214) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3424565))) (node (node (node (lf 1155085) (lf 3473789) (lf 1155085) (lf 1155085)) (node (lf 34637904994319) (lf 8265069198701746569292) (lf 34637904994319) (lf 34637904994319)) (node (lf 1695823) (lf 6051225687487578062860) (lf 1695823) (lf 1695823)) (node (lf 7449927727) (lf 8560172043696106668064) (lf 7449927727) (lf 7449927727))) (node (node (lf 98966248267922) (lf 139651802185806) (lf 98966248267922) (lf 98966248267922)) (node (lf 134702591025317) (lf 124803965763596) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120967257) (lf 666610816484802574) (lf 8120967257) (lf 8120967257)) (node (lf 8121147479) (lf 855787288662622268) (lf 8121147479) (lf 8121147479))) (node (node (lf 4093812749) (lf 123156980039726) (lf 4093812749) (lf 4093812749)) (node (lf 9224227824150619963546) (lf 1022438072027676698) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332690051105) (lf 792714903646765076) (lf 53332690051105) (lf 53332690051105)) (lf 3260675)) (node (node (lf 3825541159) (lf 7600977394952135344186) (lf 3825541159) (lf 3825541159)) (node (lf 118211393151171) (lf 1022438074309378108) (lf 118211393151171) (lf 118211393151171)) (node (lf 132506789404841) (lf 8117288053041151606810) (lf 132506789404841) (lf 132506789404841)) (lf 3162439))) (node (node (node (lf 9961593105863934074890) (lf 1425454) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 62125695688749) (lf 9150548944137946316878) (lf 62125695688749) (lf 62125695688749)) (node (lf 44535523156041) (lf 720652912501719052) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856716849) (lf 846766895268331556) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1677910037) (lf 139653278580836) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730989123407855638) (lf 1130522263255973902) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961290) (lf 7969840194643703595022) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 113643491687329514818043960) (lf 891820483728162884) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 123156108083344) (lf 9150404814656219037748) (lf 123156108083344) (lf 123156108083344)) (node (lf 139100906021037) (lf 137999447359520) (lf 139100906021037) (lf 139100906021037)) (node (lf 123709890961569) (lf 855765299369590804) (lf 123709890961569) (lf 123709890961569)) (lf 3260687)) (node (node (lf 15637815465) (lf 123158993305676) (lf 15637815465) (lf 15637815465)) (node (lf 7047094345) (lf 138001997496390) (lf 7047094345) (lf 7047094345)) (node (lf 909411) (lf 8117396139432208695322) (lf 909411) (lf 909411)) (lf 3375445)))) (node (node (node (node (lf 1597587) (lf 3375461) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 138552827412566) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893197963) (lf 1044959922884509788) (lf 13893197963) (lf 13893197963)) (node (lf 9224444023323630321834) (lf 6493992592248802672672) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5436088337) (lf 113262180548666) (lf 5436088337) (lf 5436088337)) (node (lf 3959857203) (lf 8855464099248444571744) (lf 3959857203) (lf 3959857203)) (node (lf 14430134419) (lf 828739303558807564) (lf 14430134419) (lf 14430134419)) (node (lf 811059) (lf 7969840213335401267248) (lf 811059) (lf 811059))) (node (node (lf 1269787) (lf 125355869110316) (lf 1269787) (lf 1269787)) (node (lf 11511308765289616048152) (lf 1022435872601735188) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 794717) (lf 8117243013746342936596) (lf 794717) (lf 794717)) (lf 114852565098911132447113276)) (node (node (lf 125906229436579) (lf 9371972909123995729972) (lf 125906229436579) (lf 125906229436579)) (node (lf 139650796044462) (lf 1022418281623388198) (lf 139650796044462) (lf 139650796044462)) (node (lf 9003074085041039229124) (lf 8117288050842128351254) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3211559))) (node (node (node (lf 1006739467) (lf 3391859) (lf 1006739467) (lf 1006739467)) (node (lf 103915460010125) (lf 136354743648356) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849541) (lf 6789068428839538032652) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906676941) (lf 8117396142730743578656) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161191059) (lf 113263388508236) (lf 14161191059) (lf 14161191059)) (node (lf 33538930286613) (lf 1022407284762116108) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441748167) (lf 990868890010124300) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566517) (lf 8560280138883256778800) (lf 8389566517) (lf 8389566517))) (node (node (lf 1812111373) (lf 9372080991117006307372) (lf 1812111373) (lf 1812111373)) (node (lf 94905178115550791936065562) (lf 124804636852246) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332690034767) (lf 720657310548230164) (lf 53332690034767) (lf 53332690034767)) (lf 8523849841)) (node (node (lf 127005875314855) (lf 9150620988537844842550) (lf 127005875314855) (lf 127005875314855)) (node (lf 6778626117) (lf 1022425979412856888) (lf 6778626117) (lf 6778626117)) (node (lf 66527500755045) (lf 846759199626461206) (lf 66527500755045) (lf 66527500755045)) (lf 3227961))) (node (node (node (lf 9887797121270329483274) (lf 3408255) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 105015240155303) (lf 9298140910026889052236) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535523106831) (lf 7010456379322219577356) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194343) (lf 87967239110688) (lf 16175194343) (lf 16175194343))) (node (node (lf 1252030384833749010) (lf 131955757547606) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 9002857885867424759972) (lf 1022401787338113038) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136903762043081) (lf 7010456380421731205134) (lf 136903762043081) (lf 136903762043081)) (node (lf 8523800631) (lf 882808887366418492) (lf 8523800631) (lf 8523800631))) (node (node (lf 10478164998020239933460) (lf 138550143057966) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 33539064504365) (lf 1044959918455324698) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510338129) (lf 6936804515414115024916) (lf 6510338129) (lf 6510338129)) (lf 3514795)) (node (node (lf 7046766629) (lf 8855364999165921312826) (lf 7046766629) (lf 7046766629)) (node (lf 1035945575462789314) (lf 1022424880303865918) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 136905372803273) (lf 7010510430214329516058) (lf 136905372803273) (lf 136905372803273)) (lf 3375437))) (node (node (node (lf 113809185431691) (lf 125356003328046) (lf 113809185431691) (lf 113809185431691)) (node (lf 11216124826914795094032) (lf 9298140911126400680014) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62127843434513) (lf 8117306059743079727116) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129454063665) (lf 8117450188125295378468) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214797333) (lf 139654889193596) (lf 2214797333) (lf 2214797333)) (node (lf 105015777091735) (lf 137998239514638) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510733439131) (lf 855762000834707470) (lf 121510733439131) (lf 121510733439131)) (node (lf 136904835801273) (lf 1044942872669454404) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11476967587) (lf 112162266251316) (lf 11476967587) (lf 11476967587)) (node (lf 138551150198964) (lf 124805307940896) (lf 138551150198964) (lf 138551150198964)) (node (lf 15101264032) (lf 891794095449096212) (lf 15101264032) (lf 15101264032)) (lf 3277079)) (node (node (lf 3959791659) (lf 138552156323916) (lf 3959791659) (lf 3959791659)) (node (lf 15638012103) (lf 124807858077766) (lf 15638012103) (lf 15638012103)) (node (lf 811051) (lf 8117414153830718210074) (lf 811051) (lf 811051)) (lf 3490133)))) (node (node (node (node (lf 335889) (lf 3506533) (lf 335889) (lf 335889)) (node (lf 90673421238059478307651620) (lf 126458467762266) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1679437) (lf 5903597691702104670220) (lf 1679437) (lf 1679437)) (node (lf 7584194605) (lf 6789149504627947126816) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879456911) (lf 139650460008506) (lf 11879456911) (lf 11879456911)) (node (lf 12282405043) (lf 9298240002412830916708) (lf 12282405043) (lf 12282405043)) (node (lf 5973254165) (lf 8117414146134136815628) (lf 5973254165) (lf 5973254165)) (node (lf 2007251) (lf 855780692532379696) (lf 2007251) (lf 2007251))) (node (node (lf 120409073868947) (lf 138550008840236) (lf 120409073868947) (lf 120409073868947)) (node (lf 136901614280873) (lf 1044959918052671508) (lf 136901614280873) (lf 136901614280873)) (node (lf 1024093) (lf 6936669407425293664276) (lf 1024093) (lf 1024093)) (lf 1139548161054703804)) (node (node (lf 125906229502117) (lf 9150422830154240180278) (lf 125906229502117) (lf 125906229502117)) (node (lf 13356277955) (lf 124805710479398) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 7231916392896497319958) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375405))) (node (node (node (lf 11476770955) (lf 3252619) (lf 11476770955) (lf 11476770955)) (node (lf 8707655931444491223180) (lf 136354877866086) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793800333) (lf 8117234002149041668108) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906480301) (lf 846764697184600096) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013756563) (lf 138552156323916) (lf 12013756563) (lf 12013756563)) (node (lf 93091568025196665124454420) (lf 1022421578413490188) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 118761685926086) (lf 972854491634925580) (lf 118761685926086) (lf 118761685926086)) (node (lf 16980582645) (lf 7969840217733447778360) (lf 16980582645) (lf 16980582645))) (node (node (lf 6241345549) (lf 7600878309163263246382) (lf 6241345549) (lf 6241345549)) (node (lf 105016045559963) (lf 1022407285701640218) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701903) (lf 6494001592850987663380) (lf 69825498701903) (lf 69825498701903)) (lf 8523751521)) (node (node (lf 819750800968704162) (lf 119859250413626) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 112163609419970) (lf 124806918553656) (lf 112163609419970) (lf 112163609419970)) (node (lf 62129454243913) (lf 882787996645490710) (lf 62129454243913) (lf 62129454243913)) (lf 3391803))) (node (node (node (lf 94567664820362) (lf 3539327) (lf 94567664820362) (lf 94567664820362)) (node (lf 105015105872015) (lf 8855464088253328293964) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644900102929465358) (lf 693631314737446924) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114718439) (lf 990879885260718112) (lf 17114718439) (lf 17114718439))) (node (node (lf 1252047979033059346) (lf 125358956118106) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 9002857885867424645268) (lf 1130506870092955662) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1117015867454570696) (lf 6493974567954688507918) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8121147497) (lf 8560181066288524214332) (lf 8121147497) (lf 8121147497))) (node (node (lf 1318945) (lf 8265060175009817395246) (lf 1318945) (lf 1318945)) (node (lf 68723570860077) (lf 1022418281220735008) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555800609) (lf 7010609506107596963860) (lf 53332555800609) (lf 53332555800609)) (lf 3227913)) (node (node (lf 11342766245) (lf 9150548933142830039098) (lf 11342766245) (lf 11342766245)) (node (lf 4899528773) (lf 1130512371275055172) (lf 4899528773) (lf 4899528773)) (node (lf 8855486620552901755048) (lf 7010555466210603302938) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3440975))) (node (node (node (lf 927837190414786698) (lf 112162266251316) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 132503030849709) (lf 8855464089352839921742) (lf 132503030849709) (lf 132503030849709)) (node (lf 101553901283135817486237712) (lf 6789194529629104635916) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1085498367919587504) (lf 8117396146029278461990) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5972959257) (lf 98967589650476) (lf 5972959257) (lf 5972959257)) (node (lf 855785096552530086) (lf 1022405086275698708) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1126020867820175514) (lf 891790796914212878) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1121530463204868280) (lf 990900775847329862) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 8338730055520019054755) (lf 123157382692916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1564735) (lf 1022418281489170468) (lf 1564735) (lf 1564735)) (node (lf 811043) (lf 990873288056635412) (lf 811043) (lf 811043)) (lf 3440925)) (node (node (lf 11745468587) (lf 123159127523406) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 138003205521488) (lf 1663051) (lf 1663051)) (node (lf 1941731) (lf 882790194729222170) (lf 1941731) (lf 1941731)) (lf 3178841))))))
set_option maxRecDepth 524288 in
private def p26570 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1764508900909ba135430486130e22404450b8035013e40623f2c7e50ecf211c3b350198c2618242358a0907b229041e58bf8a02340442a1854514e2405e01a9015813e11aa808ca83006a151c04f846b14ed40267ff85d914221c44309860920222a3c804853f0a7a29dc541846b09b2404e04f8034a02328bc29c9008a01f00d41418956a01328447ff85d9200e301c2b68b78a00f044c7fdc0a50069214e30488531ff3174433e4853942218247fd885303da176433f4a118c1225462eb867c90a73fe4429900714721c4c8048a110e1e00d44a880a50aed402601a828713860d7c48b4ffb9ff6214c34d86fd14722846388870f147628744a884d51422150c5e950078c121a0a7fdcffb0e26270a7fdc36114713fe67fd85d11ff13fee34d86f9022a1bea7fcc70f14723fe4088811520113fe634d86fd09ba1c3c4a8ca3b0e72289a429c69b200e1bec2e685d70bb21bf47fc8a3906aa1c4438186090e26403c39c8a27143a270c51984d509ba192c3698a11006a150c35a850b0d060a0c14389511ff60e1438b88530e55403e3878a3aa00f3fe451c870f1ffe1bdc803815f2013402451d500d835e2e6a804c7390aee289a803d00d20123ffc2eb81f11ff2182438983750d060c643878713200e00d4052828307262d92806d0091ffe175c0f8860920021a0a804c71320112e6e387871307262e6a805c027031e1e3c3ae500986420dda803c70f0e26270c51d8383134d2e6e0e28b9aa007400c3af5005890a2004801c83f0fcd400614380349fff182433e4791907e1e427fcc6a30c121c4c34d85d11ff219fc2cc822d06e9203e08a803482531b542a1849109e2203c40a87c510ba0cd42f9872a824f04a400781269ffb15145384ffb947218a448b4ff98d461b0c2e886fb059216627fbc27f0cba099a7fac493074e0f4a7f9c30705fe02e408380e69fe3074c0c64fef855e0ab47d847c78f8e1f2c40847fb90861fea7f6c7cb0f8d3fae41988249f3b1c2c1c18f9c9fd30f442d54fe79e7221227f2c03305213f8e7d686169f4715f47d14fe1813e01f27efc60f0d4e14027eec3cb0b3d3f6e317871e9fb301541db84329faf102c22147618ec2009a3dbc83f0f6d1eee40987ba8eb31d643cf4fd58c6219f27e9c65d0d053f4641685fa9f9f19643964fcd8a4a1c8434f84fa9f671c4c35582ad055e3ecc2814fcb8932006a7e4c2090c2d3f1e7d88616871b1c4c1c686670e65201e42a88069f8b00b4018816889c70f440b644df8cb619f2146c4df0062138a145c28d00560a2a20bc4170826006a7e1c3d108c9168e2be85a28e5f102c7b7438f871e1cba7e0c1e503be16627dfc5830b0e0702414c759105217ea7dec7171f7717ec424885510513ee60f0825705111d5e3ab880e9013212c4044fb788363eca7dac04b023e3ece20c801a9f631044206801a8ea71d4c4044faf802e04921d4c04b0752030400d4fa79f4e21627d6c5850b0e006a3edc8330fb53cb62948f2c9f57187c239840100aa10c27b7c63f1edd3ea6245850909dd3e4e2c086391edd214e7c988529f4f210c4114fa583f2094a7d1c3cb0b451ff641288330ff93e8612180a3051d3e7e2fd880d106620b27cec29b06613e6e24484b49f3313bc218880710aa1f5a7cbc11506553ae633c86731d713e564038f9390aa21223d2c8330f493e460df86631e9d3e3e18a80270f721d8641887609f1b0aac35680bd06013e2e1cf83d49f13077c0ba81a485bf0bdc19142d585aa1a8416f4f87814a05c27c2c23100bd3e0e24984fc816b02dc05a86ac9f030a841a54f7f8cba019c02f86310082082c30b4f7d8d86034a7bdc10d00693d9e2d483f71ecd3de60ba81a2874b0e9420583d29eef07fc10081c09eeb16042c283c09ee307840ef823c9c9f3dc472783e71cb1392672483e107be392a724ce5107ce39227b9cb6907c22db27b8c3ef07d6392a7b7c7130406185a7b6c6610816185a7b1c1ff1ec5032e05980ca9ed70e4433383949ed302cc08680ca9ecf070c00c83d69ecb04440b34f638cc609927b0c3f700693d7e33a86791cb13d7611882909eb71c3c3564f59846e017a7abc32906461b0c16e4f5585920c8a7a9c05f00c218fc11e4f51867e048a415c0a102cd1a4e34b86930d2217ec2d0882b109620823c7c8470f1d3d3e0ef8f4e82df04440b74f4f82ea070a7a6c1e103891f3e42287ce9e97062c1b187549e931c3431a86c50e3d3d1e35a87070daa12247a2c5e70e2e21243ac87bd106a0cc42fb86988bcf179c2f6869906623d0e41c88430f813d0605880d08eab14741db86b900aa15ec2c7881b0eaa1e843ec8f3f844617e42194f3d80521382417c7dd0bf61d5c4174f3b8912132c25a4f2389261c44791850308320f5279cc8550f791d4e3a988569e2f3c5c2814ecf9d9a32642138ece844718ac1114f378c7614b279ac2a105b93cce2c085969e631dd441f876c9e5f1c4420785009e5b18ec3914f2b87f21be2794c7111e451efe42587be844701541114f27852e0cc2792c769108a1f8a791c415064f124c2814325864e00bc1924f21854e0ab40e14f1f8e12122c28584ee9e3b0e7c1f986c107853c6e42a88529e331d5c42e4f178932126c00d416d8b06198c0de85b082d705ac014816c9e2b14ec20083cb08b91776014802f0521176e2ed80330bb9) (q (ReplayFast.packedGroup 6 0x2bba667c6c10b02166437d81e917bd32b636085d10df132ae32d85830b9a3fa2617c5870c22069411f4bc9850e2b8a18ec31d1791165e3608f2b0b2d30462608c078d3e1bf2601c4c509820e9c1ea4bff822605c2562c4db1589295e28e850d14ad2fe6097814318b92fce08481070df92fbe26c84c297cb1a845efc6f90df604541914bcd8cb6102c2354bc9863600d25e1cbc3028e052c6204bc39b12050c6604b9b8bb20c6c37d4b799b02333c22b8d7a96df14741db8b6496d733746678137185d2d966ba8e01026e32b259ec65b12a116862be864f0db606bc2d047bd81f23e3a3acc7590f792cc634f84b90df92ca62c18aee8f4720cc3d14b1588123c7a585c13716752c261e58bf695fb3714695813718c12bde0fc8f2695df173434d4aeb844e185a573c5cd10592b8e32d868295bf173432b867e95b735c465581431c8d2afe5568c65026e3722556c12f02863152416c6570cf917ee25b86ac88472c2455f814316c5108631186bb0af61c2c0fc829706621ef43e188551066205c416858d0bf6108c2108ac695231c2c0fc838106612a262b78f869423183434148538f4a1f0a411cf430d3120761e58ef08ed3095412d83528d37195c2d644518b021142240c82310861f7a228c6c10ba2165a1e0c83310390d5e1ab84511ffe176442985890d362844304868314d61c3c24083c1013e00d45448b650ed222d2544c70f0e26096c1cb47698e261a6c45484dd0dfa0c7444987038706222a1e0ca110c121a0c34d8a6b09022dbc38887130cda2b6c046870307821f8c422876900da00e40938b3c8e07120438786130c121c4c381803505060e5c5b2846b16f21ca4505448196de155c5bc435788a23ffc1ab86090d06284424085d90e1e184c30488a3116a1ce445484dd202d1e2e3c581648fd3192c2cf47038c26182426e87028903114434d8a111ffe1764304868314d6184c37e87e90902027c2bb87028fd315b42b58bfe890300d41908f7b09022c54389814506ee2f22240c035064203b47bd87110e2619b41bb81270fd205140998afc8783120c24083ed07c20f9c20f8bf317ca0e7c1e047e9812e2f341f6848302ca1fa4418878a8ebf20fc3af8026950b120c53cd003004d29d6437838511251c0e23589fe88ab206c421884c88a3113c34d8a111ffe1764304868310a60d5c53585cd0b6615ec22883d908aa2dbc603855b0e05095e12b81c088ab28447ff85d906ae1824341885308a2113c2e683d908aa15b434d8a6b0b6615ec381c3c90e0612ec2bb88a88e071c4438786a51522130222ac70308a929ae8038a7d0df91c0e352869b08b229ac37e84c114fa041c3814a6ba00e1364381d01315b5115634d84550dfa401c5bc445594fa2de2228c8531ffe0d5c30486830c4217342ec857b14221a6c53a84510dfa29f4381845308aa2de2400c7ff0ee321143b844558d361bf4381845308ae0f8453e87130cda1b742b6809710020a1c051809f08aa0f2c53c837915bd2006608869b0dfa00d4083832101da1c4c36e8a8509a60f2c2588a7906ee2ca2381ca7d0dba2ffc5b783e301fe15ac57380351ef6041c58a8b310962134c3ff88450ee229ca22ac58907c2115c5778adb155a159c07f84d3100220fc3f38485083e109c1e38ae288a317342ec87110e061c4c8038a6b09aa136401a809f05062a2422b845508a2114c56d856d1382253c50d8f1f03f23e7a544c71116de2c2c2978c0294d7113c5448aeb14d6301a575c4dd006a2b9e04f8aeb08b6301a544d00708a62a245bc4ac589ba00d2544c56d1512283c1e58a289513114c22b84dd006a027c57b4a75889e214c7ff83570c121a0c2e685d90b6615ec50887110e1e2fbc544900716d615b45488a7509ba00d404f8ae708b22fe2548c4d5145228c450d864d0da615142048f1f0b3e3fac4064a8997de214c7ff86090d0617642c48a110d4a1a6c33686dd0dfa2fcc2b383ed14fa2dac04b80ff151212ac26184d3020e200401a883f01461f9c5628485084e107c1e38bde951328447ff85d90c121a0c34d86fd14fa113c2bb8a74950b200441f8a818f12059253ec1111ff529e64e2835b06be260c48c8321200120de42588370d312096412877494eb29ac5fc4a538a36294a539c0ab01b129ae3878a6b14ea14d429b853914e529d653a8a7d0a822a2253ac5430a8a29b2535c7110e1e29ac5488a750a8e2a02535c7110e1e29ac542853b14f129ae29e853f14d52e165188a1b0a86283a585c5650a16286a1abc60906ae1a0a52dcb0b0a0e142452d4b0b951e144c52b4a838212039241cc84310721a6253dc83f100129de4228768904b20fc3c4437586ea3ff454143758a86151c53b43579ffe17342ec85b310a62844389869b20121bf4808835700520c84088810d020e0c74412837504fe2e6c5208957035e26ba1bac713104a162414481a906ea2902412c9cb070626ba1bac71306ea29ec12d857b0e061a943098609098211ac4128a1694f72e145858bc305762622412c6d30c9629ec395885b106620947ee8a0894f714f42a3857714f50d5e2ec835717070a0c01a43578bb2173434d86fd20221c4c1ab83191396403c52089af070a40321abc0350b121c4c14381a913961c4c1ba891f13120d5c0c58b82a0231c3c52647fd8db212d43fe859ea0131c3c5268fff0b9a) (ReplayFast.packedGroup 6 0x1ce452250e78406439c85f50b78e2642da874c10f01a5439e3508350853301540ae41838532060c15f50cb854e432a872c4cb0192122425250e38142019a870c10501d5437e04e8080a1bb198430b50db8302088a86cc6c706da0a8438f860506a1435e06482bca1170a5484550d5854e0c024c8c0c91321434e0eb8760a1271ad484950d186d2409e35a9026a1730a9c1c590b92175433e311909aa19b00a414750cb871208241a950c9880a10ca863c0c9094d431606090c3893a004c09250c18d7e1be285fc63d06de1c7a3f2c093090a1f9402b50bd8172039a812c319204942ee1c58732a17318341a950b7854e1ab285ac5670859415e2649056a14f1b0c85350b383020eb42cd50b180520332857c35b1069409614f9024a15b1b1c38f438f8cce0e3a855c6bf0df942a615481c0a14f0c6437e50a583fe099a851c6c90d5942860ff8616a13f13ac297509d891613c284dc3b70b1d42660cf82dc9ef70a847238f7aa12f0d0c356502b8d9240aa53ec40b14f91fe63648f328b5f1b042d743658d6e18a41b247f18fe21fe284ac03b0035413e35b904ea127189c38b50918c4e3e52847c10301c942360cf859886cb0d9438b508b8afa1b6c41c4bf98caa2fe2844c7631091421e019802f09d1421630a8240a1070a6c1995081821203aa7f1c0a1088d0d26090811f06923f8a83fc2a105b141f619f8126a0f704140725079833e41de31c859aa0eb00a4274507386da1c92838c6690c2d41be24484a2a0db0a84356506b86a208241cc447f94f211fa834c03f00bd419e08880349fef103c7fb506590a21e040ac50638d5a41861d183bea0bf197c39647cb8f961f9a82ec3c10b19415e2d986f88b5f172c2d585af0bfa198c7c19057037d416e0bc81a0a0b303241b384a70e2e1fdc428505782ea166282ac39f07a51fd61db84a3085a1f6c3fa50538a52407a828c1e5037d413e1b38716a09b18d4362871c8ba70fd41fb86f88b2f174c2cb504b876e3e62824c04300f5411e35f8fd107fa1bf2822c36d07213ef62008fbca087005c1ea504183e2177a81fc19f0bbd40f60f68322a07712d43fd880aa0731eac3ae503784120d2a81ac2b10022048a819c043010540c63ae87ab04ed40be2db8f518c463d427ccc5091f3220c2816c5290ae940ae0cf82d6a053215c40488309f2b3e5438b50278c521c5a812c6c305b1408e06d90218ee21d4280fc63b0e394076021807ca037180c38e50198ade1c0280bc40b08c94046333872ca01f163425187f7103d4036296871ca01318ec293871c907f11c441f5003882a149427d4fff8c761c7a7fec4910a1e3fee20284ee9fef148c27d4fe98c161cb27dec70503f20d847de4fdd83ce06a27e8c6bf0df53f360f785de9f87122c7d4c40909dd3e662518f5d8fe6202a13cc75d0f5609e27aac49309f53d461db858c9e8b188438b4f1783f20ce278ac6650e591f7e3ef87fb096930be04f808097f307d440d44678c16119a57bc39f07ad2ab63a58750906310144184a7d8cc23f0a42ac7091f31212e3828f44908f160461747fd8afa1ff2094c70b025117a63888f168bcf17a42f345978b02165a422c6d91fb9210e3888fcc8eab18ac3aa483f8c9a3c521c7c70f071d20f60a38bf88ed31c4c3b4483b828a2ab241ac70b15ed1fa62be87e8906707b453e42df820e0b7a418c7091f51209e0f48f54903300f47a8481581463d7219ac70b066916362bd858c8b3f15f42cf47f190961fc23e9c84b10311d8e42a87628e9f20c43a7479b90621e6a3b7c8310edd1f4641887d28e9b20fc3a64799907e1e623bac83f0ee91f2e41f87d08f071f2c3c147f7902a1fda3eec8150fb91e0640a8780903720cc7e847af90861eba3f9c8430fe52016421881a8f931f2440247ed8f921fb23eac7c90fa9204e40988268f57204c3d5479d90261e723c9c8130f251f3642387cc8e9721143a54795908a1e5234cc83d0d311d9641d86988ec720d434c40278eca009a3aec763004d1d6e3ae80268ea31d6c013400d8ea200323a7c74f00191d363a6800c86631c2c19843398e160ce2199c70b06650cde38583368e2f1c1438b472b8e0e1caa279c70909e513be38484ee89e31c2427844f58e1213d22c7c57b0b1d3d2e3158f4a979318cc5e4469b8b061a6a7efc63115c50d5e38683569fb707fc7fb4fcf8e1a3f6a7e0c70f1f9d3e460ef8f909f0b028c7c24f838b023f02796c70d1e590c9e38883269f031c447c14f7b8e263e027bcc1df1ef13d9e0f28f669e8700f47ac47318e1e1cc2396c70f0e591cce387873289ff1c4427f44fd8e2213f21a9c71306a5140e388850289f71c4427d45018e221402390c70d0e4105fe2c3817e875716141d545b18b0616c22ccc5810b3116be2c185ae8b5b160c2d645ab8b0616aa1a5c71306950d36389834c869f1c4c1a743518e260d422cdc5810b351c9638687248e471c34391471f8e1a1c7a38ec70d0e39114631684509e571c447ef474b8e960032793c0991e3f0f84542404780f6011402386169d1719d433c8e8a9e3329144ab826f123d362e1eb8585074e1ab2622cc451a1a04dc6c547e18d5a030c3f04e478c22083c10686ad1af7125424b801a8fc31844307804d1f59117e383865108be1cac78c87e09aeb1a7437c4d71808e01f266ec2090712099a577c583037a))) (q (q (ReplayFast.packedGroup 6 0xcc0e481e303da07a48d991d923ca476c8ef91dd0b1628d4519816102c616fc0b98e8b1729479e1b8869d11621be4874863d23c2475c8f38188a3db03241db8b0ca3d704745ab51e78d3a2f7c2c08587034a1be4303867d23ce0fe48f291db23be47742c58981019247a62b68b12a3cf1a7418e86faa3cb16045ac8b6d23ca2d9a8f0c3710c0e16042c185870c7a00b401591b5034a47648f08b5916da2d9c8f185df23cb2dec2c586731469478e1438682a3c306242ad856d1809477e2b68be0a3bb15b460451db8ada2e2a8ecc5810b0a0f0a8e9cb6d0ace2dc2409c8130eb9471e2b5856d17f946fe3278420a3670a140f8867ea073473c4aa4bdb85ce2c825d5cb93163e0ae45e04b99821a034a0c4ca2d031246ca35dc6bb1596050c58c46bb828e052c55745d3982e04d48df41898ba608c435d91c70c7a0dc430386110b02160c0c48fd1208e2c242ef81e504c6476a584c6070d0506264bf8231046e181c10891c50d06160c5148581144e28ac2da85810b06211c37b904107ba2c245ae8b7d174e2eac04b818901fe2a063af8a80961319e45b68b8b17b22ff404a8385031203fc139d03904e5211e60486791761174e31e83710c0e16042c18847005a00c482385d323ae25445138a29145616d45848b7b15a2034c0a18b1e96131bdc2c18a290c0e183c35384bf08ca283c8e68b0913fd211e35d91c706e218f48e98b990b02160c0158847050e3f345138a291456253c2da838517b52e668e991c70d76184435485830b0e18f48ec91d123b607045cc51db9fa21aec8e386a903ca2e6617f8b98a3a3045401a81ed23a147662c185870d3a35d437e81f1063a07045ccc5831452253c4d28385035e2e628ebc69d238a47565ff86fca3a71aec1b885810b061a7431e91d504f609fc7e691d317bd475630386110b0208fc7c48262a3a716042c1827d04fe0c747e68fd0a3a307a411f51cb83820c0a35dc37f238e0dc41aa86070c1e472c01680310066411c0b882df061247442e98465239a1aea2e9c69d0ba5474635384d7098147364698547118d472e31e872706de0dc430385810b060e5c1ca91cd1fa2472c2ef91cf84fe1a0a8e6c5810b0e0bd418d81a5239a09f418e51cd8c0e184411f826501360c7242cc1e903491aee2c0858316ee289c4bf8a290d760a5c369864b0e56216442b87af0f7e0af40978332a3973f441b8802f03de17644bf8a2b01a603245818679162547265af8b5905722bfa8e3c36f13812cde5fb8c0f09622cda8e2d1b502dd100e13f867e8763188c1d884030865470e22b8f26a38307c419151bf96ae305c0a3814b163e2b448dec0b3237700f47d651b98b02160c8dbc031005e177a8dac02b014a028442351b3a35e28c28d8c69d0e3946be303872ca35b20447f68332a3571b14392508d8d9242328d4c3ed0aa2114c1e687cb08f9469e2fe860504cd46961cf83c2a347105423551a1897a1ab28cfc1e3038546762d486f8a33705d40d051998146017a8cbc2ad041a0d2a8cac59b03d63cca4adc47908ea256a8c9c63f048546460518446a31f103c29184fe9f671aac7d9420f8c2a083410785e8a31b02945ff5171876e45c28c5c6bf217d42462e6867c9ffb18bc343c36d2159143e7fe850f21211a1634385fd0d0921162be88449f9f1afc7e75189820a039a8c3c6bf20113ece281841b1f65461624984be9edb160c7b65183881e0c9a8c0c41508c945fe0f38288a2fb0a9c1a5517b8b9220b28bcc6e7094545de83083bf073e12fa8bac3c1101945ce8b78432a2e31634216916f8fba207a8b6c3fb078d45ae18484c90df945a63879167853e1ab28b2c2a11e6a0b5c08680cca2c7067c31c823ca11b18e48464f7b8e263dea8b0d15b0212039c54184b905fa43ca8aec58522b9457e2ec8034a2bb0f742c08bf707860f7c5f4515b817602f4879c6f10d59038600a800f01c243ca8acc0b5229543761eb83d3074a4372074c0e922af02f405d86aca2ab00ec04d805f00c2444403d840b0cd2402a8a9c09d02cd45462fe860b088d16c62d885de889b11343018444a29f110421d8616a29b0ab41068350a297042c06651498f2a06c4123807aa28f024c3a851458c0a185422451438d92166a236c7d50ef5119e233846c89cf178c01784e6a19b00bc866400781ae001c0d851178072445c87d514187ee0f6289fc5fd0c161122805c63f2141209e08888268b7f16fc2da900aa27b1bdc2f1513b81422ffa89cc033051d44de14f82fea26b198c0de85aca267180c30a823ca26318f43638724a25f02fc01e8343025544b67f58764a25702fc356512982f20692893c5930349449625584e0a24702cc066512185e61ab288fc5950785445e88b8056a23b00f4030511b8092049288cc39f15ee172c1e151178ece1daa88ac7350e7a28ba3a1c7431499282e50389ff0e7a282a889c03700dd444601d809b00f9443e3548302a21b1054281510b83ce0692884c1e9034500263b080270eee1f5406d80090799441e2ca83c6a20b124c2605103893a1ab2880c823106943fe04580891c5943f608682cb065543ee01c806ca1f3025c0468cde9d470fb41f38ea2a1ef0fb460447eb90261faa87ac7930eb943ce6bd84c0a0b31adc82c4af787e62bda0c6c173031943c611781a2a1df0d641b18908a1db096c04f8288a1d7) (ReplayFast.packedGroup 6 0x29e621f83c49027204c55e8143160d204e0a288128b7f16fc57f42cd859a21624c8c03b00fd204e0a48aae8ac7158c5d881cd1741158e0ed81d1172910863bb80d882c3158c2108a7906e221640b086070c1e18442c085830b0a1a7431e871d20a6149487483c5102647a48d98b8d1756474488e8061007611ac1ea8bb914a229fc4c88b7716d304bc5a94a7f96ce04bc5a34a51a3862db24c8c581177e23ac528845308b22b92409c8590b0216141e286070c1e160c26d84d50dee0f5c33e84651772204c5ac8b7b16ce2ddc5b68bb716d1204e07b85850b06135426d83d70dee16041e288590a92204c5f58b8717d22f845ee81d7012e19cc7b948138c0e183c2c2858309aa136c1eb84650dee21642c0881317262e445c58b890ce6114c5288a7e9027181c30785850b06135426d83d708ca1bdc36e881313222efc6048675174e08c40a18ac6977f19cc4238bfb0462114c568842713d1264660c86731809204e07b86070c1e11944c88bbf1832457460281d70b16171c04b8812977f16045df858b181229442298bfa94a30edc5284bbf9526150453f4bb98c0e183c2328581163e2c045868b1d16262c3c5dbc58b08a619cc53f442194f2108257ccb0f09622be25d5c02b00520caa5c6c03100660caa584cc15026a2d4a53cc63d06e246d47b2856382c21a7431e856314f215bc38e4a7994f2158c0b083710d3a414c54e8b090b0216141e28be3162e1a7437e91bf17560ae48f08e8b17192c2654e869d0dfa1bac5d54b03820a059a54ec10b01a529e62b181610a92181c2c085850d3a18f438e90530ade0f145df86fd17762ee45da8a79178219f48f08673153a0edc5334a79976a0fa45dc86070b02160c10885db0cda1a0c11881ef157647dc2f080930fca0fdc0028bb7095a46a22b1c1610a920dc42c085830b0e161434e863d0ac62d7c581866d20a60f145da91dd1d162dfc584823103de09fc53c8abb03822ee48fb86fd011e2e5c1f3848521d2072c3f38b0501ee1d7a53cc66d0b02160c2c3823103de09fc55d85e1038247a45dc91f7011e0f745cb8bbb090a072c07f8a78a3bb2c0c31e86070cf92c0e2b1816106e21a748298b0317821bec8ee51eb816603428eec5810b0a0f145da8583237e032458290e923ba290c51b91d78b6a28fa581c69d20a616042c283c5176a46e40698b05144703248df45639606158c0b0836f06e216042c2869d0c7a1ba438e90530df614941e291d701a202cc51b89c9144627d408e83b7168d475e3748bab8b0216141e28a37130e47b44fa4b038ac605841b783710b02161434e863d16f61c748298525078a2fac5818b1f237e2eac11b91c982862b428dfc981076e25da581c69d0df643a406891e1016627248f58a22952b29dc03545638ac60dc40b086070b02160c34e863d20a6476454a85db0bc207bc3414a959d161a7437e90e90b0a160c26a83d70a9218442c08a950bbe3f348eb802b039208fc07e8061007a00ec58191bf238704bc5a551bf81fa04bc5a08ad7237e2d22581cb1316062c3c56991bf8cf2470a54ace8b21d216142c184d507ae1524303866d0d0608c454a8aff155e2c4c5808b0f163a03f404781d51ee7114c78f4a95952a2d6454cc143156d2a5607c86070c1e11940ea82b9152a2b0c5638acf08a625e254ac14316da2da45b38b771ee6109c049845308fd158e1fe84218aee05861b885810b0618f40b086dd0ac6108454a8a99237e2d7c5bd91c90bc20ff43758b70a3930dc401780d3084218f41b881610ac62a5454c91bf16f63a2c8e4897ea38b0f843ad51bf8dba16042c18587236a05c4018802f021606942f08bab12fd2a662b181610b02160c54bca290b6e289a54ac4210ac6058436e83710c0e16042c1863d238a46cc5bd8a97152a170433e8a98952f108431e8371238a058436e91b316f6158c54b51b38b02160c0f885e100620caa54bc6dd0c0e160454b86e723663e5c5b848598b02161c42c4f69977a1bb46064a978b6e16f454b44218842158c0b083710c0e16042c1863d144e28a42db8f6915a208c433f884714553da60a18131163e2d5c8748f6923c110862b181610dba0dbc1b883550c0e183c2c085830c7a16cc2ed91f50bc20fec341823104fe111c210873306fe289c4bf8a29138227bc8df894ea3ef2ee45da8427157510862c08583144e25fc51489c1146227bc4a7864b070a10828fac63d03de058436e85830b022c242ed51f3801e01828f8c0f101b147be04a8278a3c347848eec6e70dd22eea2b1c1610dba0dc430385810b0618f42b191c5236a2ffc0b88031005e178433e91dd23c32f043758c12a3bb160c8ee8747147947762c085b70b7a28d22b1c1610dba16042c1863d02c647a42ed856316f61d1c8f045638dba160c2c085db0ac647728f4c6070b02160c33e8683050a479e1fe85e08ac7158c2c0858323c328f42db8a348ac716042c185bd0b8228ca2afc55f0ad2158c606455f9802157c5fe51db866e17e427a51d7a3922d745b6867913093a2e2c0858703d606920c4c1eb047d05861b8869d116218f40c491e123ae058474586fd21d2476c8f48afea3cb3d7425251db86e2474a807c623076e403a8e9c0c910f93a2e37b81628b7f2d9c24f8b7082c7471c8e941618c7a0dc445891e123ae062430385810b061a7410886fb23ce)) (q (ReplayFast.packedGroup 6 0xca2967c3f907854b3631d8fd6a5974b2c9668147259d40de1c490369f5f004c7d7506ba0d60d32969c02d25a300c40b352cfa59a04ec6e252cd9a3604d469552cb9c5e35440978de89ab7356c6f7813719294b260f181c0a58f042407352c58bba4b0e0528166a58344ac09252bf891613d295ec6ab068614027e5c71306a61ab489581211f953f861318fe104d54aee156929506a506e60dc82609f073e0c0e052b98c3e088295bc01309394ad604f8290a567083c7d98352a563166c8ca81a0a55f0a9c8658493024212647f981b900354ab6318865b08162f34232913107e6111a955d2952211459601e8064a2130a848b280b31e6a442416c5165854245940d1802f03d2033416c52a98162039a953c26d0d094a9620784fea5471aac1528fb70a054a8624c841909f54a7e2078f6ea53b18c42078ff70d4e185a94dc65b08d5453694a914ca4db188c2bd818b03ea0d8c414879f044542ee85d860d24d94a660ff86330c2d4a5e2498ff6a21718fc8c9910b04814a5600880150249210e39186031085457e2eb915e86931c4c1a4524d81e64932723c7131c8d21562028854a2f718dc8bd527587e249d2837c6b520dd445e043911689cf0ff42734f9989163e62825c6b920954a4614d9290a50f03d4943528387c64a0a112c0910449428e2c090a2a40b03d49025209811a48228dac1cb236947ee04f91faa27b07c489e50eb8e7e43aa88cc3fb2231449e0f591269e071044781520d83d24832920c1e5248106360e5818ca3a317fc8e85137863244da422c64d1089439e1b790e6a227021c88950d18a3e4342878c1e721e143fe04690fea1f3026487c4a7381de29ca3f4c6d30fd1095e0f08256902b07b440a4a95811609dc54a87a6a50b026c9425131807644c28d2c10b22450fce1f991a49323026c4c8529387f2476283cc6c920f141561f9905486af18041ab4f9182ea3e427c5c3f31f154a460fb8383066149b61c5917ca0170a949364439a01610e411f528f8f8e0cda946c3fd09d1203e0f6880ea517079c0d042d1821a0b420c7c3bf031e0f0a944c3ed01321d42168c2d1059d4a1e25880af01b54a1601d91110cd201ea941c4ad08a60f32940c0f50ebd1fe60d087f9034549fe019802d05121974148527d8d82166293dc65b0d0249e6301846aa4ef1354262510787f6441a93ac1dd02021d7a939c0a324b149c604f90489e4b3c9423e526f8096012430b526d8546006a935c65b081618c430b52698bd2047c00d506d8e2641b2933c63108162f34023c255013e011a837c51b20dd4996200842ca4c71afc8295089a09e0a548444b31898a2cc425f4f318216059a134d0fb015e3cc2130c2690c1a098289ac5cb226946ae31a91aaa4af495c2215261832a05fa222c445089218dc8d25037854e40da92fc09d203902de08580cd224602dc280525d86b20cca92dc0a124b300f402f4a8f8a3e2a3a781c05b040a0132684cd091e12115c78152578c7e017c22647fd879616dc3fe5255820e0bdc07252538ec2200c26943a588ce2bdc1cf83a50cc211aa928c3bf073e0e84232524f8c5a1662926c3130f6a1dc406b418f8c6e1662005c00b031d48b61ce922ca49700bc0158166a4930f9c3b0512b818244aa122c115243508ee11d860504893cc679880d6a48f044c52d52458c661a0a921c00f00bd49062d481c2a47f47c4412c82502c948f61fd83c2a4770fdc1eb52398ce6121291bc43f00c148d608a86f707fa1392919c0a100c148c6050805ea1470a7c851439f873e0fcc1df522f87f21382916c3e1079948ae27688dca4531eec3bc5227806e021c03652258ba218b433f5223a2ae039a17ec2fd0d5948861fa83d2a43f00ec04d8060a43b0bc4356521b83e20caa90cc03d1ea5485e0599200856305e4158520fa41e0332167c0b501990b1616782c50d5948561f0845308f9484e014802b05e20b0c1915211819e483e7be80b4a41b0b140d2520b83e217822d6c6610b5900fe01f80410c2d447e1fd911ea337077c8cd4063805600cc0318013077d482601b842700ad478e31991e2a40f042485e51318136017a52dc0a10069294e1b8913088c7118c5294a578c5a137a529ca5b0a2a294a231c50b14b5118628f8a5684bb1184231861684ab095412e8616a40b12c406c4225842e015a10ec21d0bda08922c9c5931f11480e016802b078600640d24a8381722a0a900c10f01993cf60168f3ca3ff004403d4191839605cc0c851fd83e207a42cc4a81812a2a028fdc2590382004403f42d185a22e6241dc83b186204cc61c51f98d8e1b140d241618c7a1a740b0871ea1eb43d40a48133156508f611e8243014601828fbcf7104ae0c040e14a29944e16d451451f580863eb28e8c61123a147b618c8858a3d327041c189a4960f2c1c5bf8bb305762c128eec08915d147461218f730481470e07780ab01ad299e2de8a3294c7160c53183b714ce29962da8a6494c717042db83b714c52e465c88beb07ce30228dac2bb031946ce07f80f7162d46a604d915d807601ea87acb4502622af255dcbb302922aea7b9c5810b0e442a5fdc09901162ba25dfc103016203325dcc11d13912ede0858170960f2edc58382b516012ede15b82b91701064e87a819297230fbc1f58be0971b2e340a2813315f52e36583812f16892e260478097158d) (ReplayFast.packedGroup 6 0x25ee4be880912f1217e29292a1209a1b74170832507060a6c42f92971f020f1408b83330f861f041e087af0ec61ac44c08977237e14747a886e91d91217e826838310be420c08b901a90bf1ac41c186d105361c2c3e08fed0f5e217c4bd8763131d25ee3b1897aa25b0cb41b94a0d9226202448749958a8e28324c9c73d1151263632d8fd4931720dc328854526fd24ce32885450e55240635886d105361c2c48087c10f8a1ebc3ab87630e762654245811d0a1a4c3a480c38321064a4408e873b12651f1e35886d10f5e1d8c1c1829b0e161f1c41c848b1202264c953898a8f8f15ec2fb89930f8e263280dc4fd09fe1a7c80d498f891220e42bd85ef225a263a9cec651225b151c39547638d620a6c9d045a183ee16849ce475983fe09922d0c759044115fe2be912d0b41128e2bd83b709450a762bf829d0ec50eee31b8fb100360eec22153ad83ea09bc1104327864e1cb2955c52d25554eae0fc835d00aa09bc198875925714a9e9ce81f7254e1f0a9d4d11514614e9e2c185e0a74b07e47f353a38cd24282203c48f01321004203874b0fc6120a9c0d3810e394e8618582bd81920d6415e539f8cb61a928bcc6b122f13f9e1988fe70e2d4d6632b9358879f0f3c1d5539d86ba4a42372c50d0dc94e6e00a812290130e0c14d854510114e562498503272a3e029ccd21f047d4e5e36881af0b421ba41765395881e14ca9acc62d26b14e4e0fc8654a5db1c2c0fb92eca723103c2938f54a5db1004976538d86aa0d649c64809891619443958857101220dc7e183550a0a1c8a9c7c30b21ad40be358902ea71b42b44bf538b83ca07127bdc6c706da3dea978c35d03ee187c97853899ef20c0a9c3c03d24654e1639d8a30a707103c293900927031a7c27d52a787821e8c7a882210b664a9a9bfc8570e553e0e7c18302a6fb124c85b537ba4de048a7aec4a51eba13ba8bcc3b722f23d42992c6c70e411b8e31787228cab195420088288dc3122c35882970dca032437086e3094a4c9415e46e5891603243588297023a0d6437284f50bf217d44118336a6f3183412053778c6608fa9bac6ab26321064281537387760eaa9b8c6330481168e32585a28dcb0a5c358880b10221d5c3f987af1fda129415e83370dca17dc34c536f881e3d528fdc1e123f54db604e807ca39f19748e7531985524c629b5c6c70c7a0dc438f43278c160c9a9b4d2d90d054d9e39893659ed61cb29b1c62f0e394d1e16386aca5533fa47aa5173a68e0c9a899c6c722cd040e08192a8a137188c1db862f0e1a197413f90a103fe0ffc89982410302013c8b9909a8dbf15ec3e187c1078220e436f858ca01b1b1c8065361a2da19f2473c8bb076e239a7e1c5451f8520de38587bf106d04a608e850d02511d4e3a98fa8a6bf23a446e8545118d3f2632e8fc880af00dc0438056a533197494c44c587ee1312933c1e105111a969338fde8417130435286a7092e1254105411f8242047c7d65139805a44e29aec6c720114d069a08352a6b70d1430b4837a67e20da9acc5c90d01082e1058616a5eb18c497a53578816111a9aac14f18994aae1b691ab14a61b1c1b682a10e4a181495545e5a51a0ff42f2534f8a0e4d3a850c63d02c242829a9c3f9078d4d4636286350b354c162459304a69f14dc7e1504b8916412a9a6c175047d038e071849701854d2e0d5869aa69319741cc53099092201c96f848b109a1fcc42787db261243229a3d2a3268b183c356534387e2494a9a0c20306f94bc69788336a5470a8c951530789124c1a99fc5f70d2e0cc2882c4d522090d3e1a9834f05420df299ec58b07714afe28592bea6771b04958533987de1d7a99bc69f0a014cd609b8c6ca66716cc7a853318a823f0a997c40110353ef631386551f794cb630a823e8f3706c43cd8776a6571b24836532982ea0702983c57d260d02d605a80d0a64f105427f53258fee1ec2105c20b040e006a991c47324c9167e366859ea64345bc86444a389461fdc34c531f8afa193440d47c7823a4c543e38334a63b124c35650c98a12432298dc01907764ac298cc2ab00354c5e1e1844ca62b047496f5313837a0c0a8edc8071e72476a988c00f0199179601785e4a51f4a3c96f530f89ea17d441c530d89160474982530b823a2392982d30525bd4c2609b84a6a60f1b6441c4ddf891619240fc870b0c3a4b7c6ef868d0d2e4c16385880b102220e47f685f706714c0e1fc83bea5bf142496f53018916143420484f49bbf14242028ddea5ff0e8c97c443983fe0e8431f81ff0b0241e40cf84388743160431c907907424be297bd14325ee166297ec013002e048a851d079211a428c97dc3a325ed4be683c908d25ef0fec1df52f588161122979c017025942663649098a5e31a5c40d458f8a12163a5d5cbab1ec9088602a862b04413e7e01780290511377e7cf92de990735246ef813719054bbe6b28c9f028638f2976c62b10354bae0f68288a5d3053c0a88e3ca5cf0b9c70e52e5821a448a7d9c20305420dac1a84329805600a41944aa9841e3ecc1a84aa595522a7c2db8aa4a5c7170455352e19aa237a409b8c8c8b1f1ae41db858f25bf122c96d4e379bde38dc0988c94a5bb05140a48c42a5b7101427a423d847a00f4121458fa2ea163a1d0c3a10c2d4b660518066a5af17f43058442a5574aac1a852d583da)))) (q (q (q (ReplayFast.packedGroup 6 0xa8484c92e5205545e6388931ca2df0db47a447fd8c9a1ff289ec38b0e61422682f88ac8d8f17042db8a3c8d871b1c3618741211244ce7e088aea25b19647ea5089a11222d287ec3f707a918962bd86248b1b188c3aa85130b19433e3859392a16b027c12c926689a3134406384a8a1670e141c3899aa1431cd44594bf98cb61192267c4cf115118963128bf8a1134224363c6c71165426e20a929aa1131cd4361458da2de163232ac6550fad420e32e827f108141d6093911d040609022fcc5310ae1084e2fc82129f3b028c88e4b15962a142c7ca48238e0e0a6c4118f9c8f9748b43e59214a0e31cdc521505d8dae0612361c6c311613ef62908fbc88ab146c3aa84550e2d40a63a28a2ca0074ab42984fe9881e140a7e4c63110692a7e39d8a9e8bcf147c2f34f518b7a16d45504f3f9e361f4a219c5d10d09084e10984329d93196452a4bc3906220343ed8405076e188c85a904a95271194548c3f507ad29563168ff8825b010c0964a1fa69e032424591e48f33124c80140078eea1e640034a1d806e01aa506c6ad225613dc0954a09a2ae03924c5c62f12ff1afc38e497da42243f24bdc23124e525de202862b00aa10c41f390c88197042c06540cf80ca019c8b292d921c6003c01480cf25950a46051829092571d541db93209203082483845c980aa18b436485c91e6616641d681811e7d217e31991ce908719740ff827f27320992420c6310d0520de202881a906b1c4c7e448298e1a44ca410c3eb267920260a192e88fbb18dc98d420d841a4aea3e9c6d527391f1e2c0932a8f671ae486745a38da6168a3b2c63126ad1d8e38690a08eab1ae47a8475387fa44f23a5c17924191bbe35b90888dcb2f0c72f8d3702a231ba370cf1511451b7e29286d11fd24e02368c5fd0e5919fe3a38a468bef1124226913f081a48f47ea432d8e161b9206ac32d01aa22d2196c32d05c24d9a19bc80b102220e47f685f7066d1866363901e8bcf143451245158a2a27da2e2c51f0a3a27da2c6c3b70b19168601690748b1b11c493244a385362a42237ca3b0b82291a198c1f90661100e319865d080510e630e892a885b047492e44078c4e4cba1d8d0b304450c9638581f70c3e206a187c70d2745035639a80d511650bbe814872a830b24cc2a2875281ab03541c186d10536061439d873d061e18bc177938c861f0d741ac891b26d62612177cf2d0c5e1c8c292862f0e3e1b1c357835912ee4c344be418581aa3d2439d873d05de1b1c38f87210c3218bc31e863b0a0a28ac48d852503090bbe36e82e1064a035439d83830e4e0cb4177898506160e5475d42ef8e7a22a406a862f0e46149479682ef0e3e1abc28286dd05c20c947a483830e4e0a6c385832d061e0c2c75d83930dc2244c50e909b13d90c3e47f898112ee426c4bd42ef81aa1c7c35787231e921cf414d9291061e25fc796852505dd0c3e3e087af271d061635892910f8a1d5c3e086d105361c2c50686b125221f043f987c30fb60f0439d873d14aa2a4c1db87550b4201547a89179030a0ec421984350b8a101a177d2910f8208443e3890085db149442141fd8c5e2b8a0fdc11d0253144496d40d58dbe0d54358873507061b4414d870b0e76291406a8a25091620dc42b8933141207ec3198ae309be09fc2d9811d0252255c9828a170afe27dc53e8a4083f71b7c196837881ab1b7c1aa87350e76291488a86dd065a1c441bc83770c660354504865b082a2b8c26f8465050a089c1fb929d07424e9c30b40d58d621cd439d8a45222a0e0c368829b0ca2128c2438695091e12242468ff7142e27dc28e81fd0f6607ec26486eb05de035426041fd8c661c441c187bf0fa6420c7ce811703f2140c4ab860b04fe10e433f9333147107ee4fb86b10da20a6c3d9882110821d8c51c83b703f616cc37485b705da4d2c52041fb8c461004368870b0b1a1bbc40b881f061e0c3441487dd03fa07ec21684330e9611bc8a344a38ca21ac439a873b148a44541c186d105361c2c2f388370f66208442b872b0a8e285c94b89f70a3a1d8c51c857b09460edc3b286e720b91d8e3888581211a4be42e4841914824a649cb89568dbf1b7c40486b107061b4414d873d0e7622a451087630d8e414c98689f28ec71b7c404873b14421b4438586e513091b7e3b1880906aa0e0c368829b0d621c2c39e873b1152400c29293270d3e121c82681172012179c51a833313e60edc36f47638ec62024358835507061b4414d873b140a2884245898a8ec720241aa876306e2264c292873b26ba41345028a35123627cc328857b25224bb43e1476390120d54896863d1326149438e869f0e760e0c4c287630f5a3ce4841811709f920261aa88350d8e0dc4404885f0d621b444c9862f20a62b8c38e826d0a0a0e0c14d8a1f12264c344864a1f85361c2c94885a10f821f144f68757141b122c08e930e90bf20d4363862f0e3a14944c94809906a0dc43638355132618bc35886d10e3a414c292862f141a4a443e187c50eae217c328880913da4bb42d092a70afa09b450e9359143d217e4f4931513f920d64c9862f0e1a0d541c1829b225a058442f865b15c609fc113926b0c2e10544bd8ec90f82420c41a811d12993b263d7876292f725f449c8977023a07e4947485f90be18bc35883830da225ec3b187ad1e72420c4c7c11d114d) (ReplayFast.packedGroup 6 0x18442c1858504da073480a8265211e01f40168079013a0f545b38be117ba03dc8e2407d820e06d4308860704da405413280e5001e01f4075908f173a07348d78be301f61d6c1f68be0a35f181c307922ca11f02645f05015936a2f5c0da86070e5a0e627a0c3ed17222f8c37b920a936f26d45eb81b5235e091c1cc4277813219e413b49b586fe4e4a4b7c1b10eb51ee604b809316ce20ac56041b58c0e06d417b879da71e2f5a3cac0930eb506c62c08587039607345c38ba5253a43c40d88ac0836b0b843b981b48ebb12ac2c18585095e12cc5f18a9117b91ba65b385b982224b0a18bc1ed0b06161c0e1831385f20b840dad1c3165506c60a78bc48047029401182e716062caa011c6e9014a06ac189802302ce2e1c18486a90d3a044c08581050dfe2c3416d910f057225ba011c1ef0d3a008c0188a6b0945008e2dc8309062e0c4c5c38173014a008c12381cf0c0e183c2c085830d3a0fdc1fe8be117ba2f8c37e85670bb619b40d88ac1036a0234570803b08ca01fa0dac75d24a62a143ce81b48363451c0d8879524a62a140dac3cb036916e60f780a50b02160c251915f1f990c5e0f785830b0a1a741ee84a30dfa044c5f083e117ba48ec26a8f86862702940e783090b02161c0f390f11ee62b0408581b11f1e0f7401a41b181262f82011c3170b721ba44da802316ce02940858312804716e44da86e90046073c2c08587062a1ed43dc8795036205cc3b08b87011e43c456049b581da03f49618b668b730c5c17082e7211e2caa189cbe106121aa42c085870d3a0c4c15993a3012602345608ae121e24e6416b4023861206ac2c085830d3a1ba47a08b2b221e0b9c0118beb0df626d42dc89b680470c2418b8f4116560b9c374802300420f74303860f0d3a4ccc37e810f17c20c4c1f082b317ba4e8c80a90fc9e830f7434e930e862f0c2434e8f731e820b9c595831707ba4c3e9bf8beb26661bf497c8be107c22f7218bc3091ee63d041718bd7261e2d9c9d38b0d170e0ae407c81cf0ec21ee43748316a74f02240478ae11582096c01d808500f54dfe1ee937f07ca4be45ee530f86123dcc7a082e7261e2caa7b9c6a90d3a4a7416c8f729e832c3407c81cf170e05cc15c81b10f2a1ed41884313839e3dcc5c3817303621e543da93a716ce4ea41898b0d01f20c42189cf73170e4e9c5b393a9039e05cc0d887950f6a3d0459580f30dd20c4a9d4c2b92586042c58653a797c2025c07e8b8702e6073c0d887950f6a1d445c893a706291ba637493a78dba4ccc1fe86eb17c54e8e5f081cf06261ed43dc8795036205cc3b08b8717220f840f38f6117b94e86118828aa73b00ec8cc46e98dd22faa9ccc03b1f094e5e5eb93938c0e4e3e5f48733271b1ca445a4aa1946e1cf45134a9fa03e2a7c55052518b6e16d452147698ed20de25cac5810b061a7492886fa960b2c145af4b2396462e529c0c09d1e614a9e2c38585008602cc00d4fe7867e0dda5edc1f71fcd2c8e1738b229513044c5444bb383ca070a582cbdb16b52aee5d98b5f028a2aec8de8b04a1ef00c40198322948f4a9c5234c138b02161434e905307890fc660983f107de2ff2609d0f718254dfe1f583f117c5467e2c18587233d4d761ea8bdca5d32b2424f8aae9463291c9748a30a6b30b2c5cc44558d7211524e6c10700690e064e6838113614d5e0f885810b061a748208a6b26094d2e5df92eaa68b028c01a534187fa4cca585cb0b267b050c0988afaa66707bc251532f958210a45f0532b9f0e058a55ecabd178a109c5e344558c421152990c1a30592090298ec1e503814c6e5ac8b5f056a2d82585cb0b15fd4c661fe84a2a61f0414961530d805a00ac25153058c0e17fc34152f98b06161425d83d6a5d71aa42c185870602095c88752e98e8a293296dc5810b064aee016802b0bbd43f62c1858521f94a9e4ac826f124147be3a391eea53b16042c3822d03ce068a94cc6070c220e5c8a98264a52315bc0b5528f971e162c5f3527988920f1292ecb67158204c45a352518dfa0ff47e651e1a3c2290a8fac0b923e948b625d8464a22b0ff42ef4f07a22a15b42b58f06a22b396c2b38e54a18313548605071949a291c3a08a4aa03f1cd48384cdd8cba33723a1c743275228b23a1c74314921ce45254743a22a1d0a512c0a525d5287e39c8a249437145c2868a1a929b032450f856b02ad244e4a6826f12253c165158737145d0d369a0834c955b00640dd83d490a317f493c47b38a2e287a2d5c6390b9649f2254c3fb24a1123e98c86ac890320fc2408844891b3c2c68584571e090f0635f901e830f0fd4232415b8b9a16aa029c8d70a8e232a028c0c9209e21443c0815b00a2014c0ab884d0fe6213c1e086b50c4e0edc22a87b320b212a40eb83f1030e123424780ff1559485615486aca41b01840338633007d423e058908ea3df1cfc5254ed19da2329c0a78d6ca39f07648f751738a7611c4784442d852e10b2129c64f04a5426631483690e2d41962f9872a9f47015464d4f1b8db23e8a429c711268a140a425c6c30e22124c8b945eb8da61caa21ac6950d161a3434b884a885f10d42f5842e8947160c2c085e084a70e0425181af10a6094a347c1eb034517c601f8f8486cb41941b244f3900e3c6c27984f10be21a3c3954fa38c9a3e8a827c5210c4e413a815c36b1f66)) (q (ReplayFast.packedGroup 6 0x25c8ee4375969a2d5c3768b4286972d8c5ac80eb16b605cc01d809b15fe1a9c30886a90d3a2c84061830705d625ec8a48b6105ba0d2c3c682bb236a0d744b541038046040c01183751f8a47621bac0232526181c30786a70b0217fc2c28c130e5a22d40d88d750cfa0f141f98ff7097e11941ba46e78ce6211a0d6c5ff0c0e19f46ba8c01182e06b460643758b02160c54f901f06ea303c60c86e724a22a9a40cc03715291ffe227853f26bd1ee6303860f08d51ede60684b116691eae1af8716894f1224253479d81423cc23b5c0a10ed5040e94981b102051e5e01891d88ed7044c0b3475d80461ba62c0858514f1167630385810bfe160c2ed93330d0500e601c8c0508ae2fda2accb370ab212b42578b2c8ab32fc42598b328907041485e4311817246ea0dacaff16e6054455a41b18b02161491e410396f62dc45b686070bfe1a740f140b3816602de8ec8031019900e622c845b17d9008e01c80230aea06c203ec3f525f1008e01c85ff0c1e110c5f38023161a1a7405b871d08c100e60118b0d177e00e45a381b1036a2d9c2b78be317c20fb4303872d116a2fa40118b0d0216152435385ff0d3a2cac260875d01ea0c443bd87c901a6120c2698bb50e6a0b2c38f8a16807306c40da8b670ade2f8c5f083ed00462c34303860f254e01f4570846b011a040c59580f50071040e08586a70b061614081854b897e0f54016816683c71be433e81ad8dce078a01cc023161a4a9c57081ad00462c342418038835b160c2c387ff100629dc3b8876101ba03640e482e10002070c03581ad1739120e5f18be107da06c42a48023161a181c2ff869d06121bac37e84d3177e2cac2418beb0cfa078e3398a42836b2fa40da815f0aee06c20dac1e3036215240118b0d24022f840da80971049078e01181e3161913b611f837c8907160c2c284ab096248ec5ee43dd81623eb218bd31100bd0c4e8758f0484eb17fc8d841b184ea2d1c5f481b117ce13b430786a709f623742a58be084eb008c5868275237a2b0213ac023161a4a9c027860f0bfe06c42258ae117ce2fa43038be108d64cbc2a58459149d06c60d88be117d2008c58686a70d521a742ac855116ce2f8c90b82748363008c58681b116ce1a9c1898b47242e01f418b84c1141d0c5e5f08be90c0e183c8fa8ae108d61164463431380462c3435386a90d3a045c13ac85304e90c46057875d01b109d630785ff229614bc296800f02c2111c7f1805e8363008c58681b103c703c45df8b2a83632fa45f0809700462c340b287850f121dc453d81b117c648040dac023161a02a40588b2b0eba47c20d8cbe107da01f426784d280fb2fa40118b0d09561d740818b2a80734b945da402380722ed407c81b500462e940f18ac1036201f45b38a7f012a00f45f08be90ab209d45eb81650f123eb43db80b906220b94595427580fa2d9c0a28bc500462e9404a8039176a29fc0f18ac101f2206405480b917d22cac3ae923e80fb05ac0118ba500722ed430385ff0d3a01f49cb860f0d4e2f9c0a9813b178a2d1c19f84fb024d078e0a18b6702d605445f3814316ce008c5d28039176a181c2ff869d00fb15bc5f08be30dfa1a0c33c86eb1485008e01c8bb501f2160c2c380231582050c03e8b66804700e45da80f90c0e160c2c381e300462e7412b879c83c72d9c53f814512f62f120dac039176a03140ec81d5174a3dcc5c341b180722ed42c0858705660ae415b8b87178a08dc0d340eb83c209647df407d80462e7412b939680e3096c824403980fa1e3c0388b9d036200e45d281cd036a2d9c07b81e3048e093457091a901d606d492e40eb80722e940388b9d00fa1e3c0d881cd036a2d9c07b8be101d6078c1268ae1048e19e43af87e72066113c8ef848283c72f8433c80eb206106d69cb8111007201c43038f6501422b0409b814f168e2f1419f872d253106ce0508f6480731ba40d981b515c207b403e878f00e22e740d880eb0b02161c87880a3170e072c0f1823112f60a245a3824700723d945b380f70ebe1db403541e38b0e16048788b8700e22e7403e878f178a46d41089199007a04e45a341b58b722d9c0da9399028a2f120dac5b916ce06ce0a18ac083632f842c08587013202340498ba515c22b049cc90f1273a2f145c38211236901c60758be103c63efc0388099011a2e9412c8ae080e301c48cf82f9165603bc0f18fbf048e1d7c3b087a90eee0c5c13b8ba480e3078c7df82470b02161c0d887790eee1eac3b781b3174a09645708a1d00e22b04227845721e22f745c390fd03ae2faa0d9c1e31f7e091c8cf85810b06161c0e981db170e2fac8f681a30bb60844336827480fb1dcc03e81b18626467a03ec0c5173a06d403e8b2b01de06c4075875b17c2024c56086a90b02161c04c808d012e2e945708b6703da43c49cc81111ead03ae1ee85810b063d045f0407d836a1dac08389b517ae26dc03e8ba5202a06cc56080eb15c2096c03d800f01c906ce3b589b700fa2e944e683dd202a07b408381b525aa2e743cb80c50d5216042c390f1170e3d5c0b981cb102a06cc8af8beb0b3a2f741fa8be317c203ec3dc875a81d71dac4db807d174a27341ee8107036a4b545ce808701d6135c5f180fb12dd273680a81ed139940562c18585005a027c0518ae117c22b04889844f08ae4d7203ecb9d0c0e) (ReplayFast.packedGroup 6 0x41a2105c6db0afd078e311917080ff14cc7f4852e803f007c77a84571de1007e22d84591ddd007600e807f003e05ac590418d8bfe1a7438e818c803b007c042801d00fe2c8416b820b1672008c1d686070c1e17fc34e8b2f011a2b5490f84430ade078c59942d780460eb430785ff02c2019c2948442841701fc00f8b2100460eb430786a70bfe082c2b78b3508860b3627d84608417007c00e86070c1e1a9c2c18585165e023456a84c124761194888418d8c1e1a9c27d81698a2e14345474071975a022c579401f803e00740b48071010a3d920b4c08500460eb430786a70bfe110c871921f223a05842808461180202345794071803e0074042860f0d4e01c4871911d02c203fe281853080e301c400f801d0c0e1aa42c085870d3a03fc87882db02d214a42b786fd0e5a22d40b98187960e262439a898682e708c41be416982d6007a07fc01f003a0214303860f0d521a8c2c1869d01d600ec05b911100f603fc0b48fc5022603846c5846481ff181c30785ff0b0616142b7820b08ca4b441eb40eb97f62b740468ba680e3007c3ce801c803f007403f86a70c221aa42c0858702e6007c5b6808d01322b645ae803b01d602dc89890f12732030c108835101fe2e645b092eb26362c141b0896a803f01fc5b6801d00fe007c04285810b0e01c20b9c01d00fe007c04285810b0e05cc5b68071811a026456c8b5d016e4a9c8788071069505ce03f801d0d4e184435485810b0e2db4046809915b22d7401d80eb016e44c48789399018608440b08351030e03fe03f8b5901d62d6c0b9801f010a1aa434e82b305ae06340f6878d229203fc1708b6304b60a3c7e08392830f2e649758b05263625c205bc5870b0a425200ec01d016e02440438093010a181c3078ae9174e03ac602872d116a1ca45ec825b185e0e640c3880f221d02de35384c1003a024c01183ad0c1e17fc2238b2f17fa0b34602401d803a2b0c05b807f156a008c1d686070c1e16042ff85830b0a1a742238ac701322ae41f283f50ade0f5c396871d09aa22d49998ad10cfa298c54f43e580460eb430785ff088e2b3c55886a715921304166c4af0046160446a83b7117102de00e8ac300fe2ad404286a7016e2ffc26040b78d521a8c2c1869d1f8a362a00ecab100461a9c1e4839d016e2abc0558acf0966131c16683e507e22aac22d801c87e312cc011839d010a4074227801c87cb12cc011839d0d4e1aa434e8853003a234c29b88d0859b2abc03f8ab500460b342b784a115950b369748022816f2ac405b8023073a2ac4563808d15564a9c55980af159e114c00e407f80fe2e2205bc4b3159d01fe05b8097104a4e640758bc7173e01fc16685870b0243c45c591bd162646d41089272859b025c05b882527322f1c0998b4a80ff025c2c380b70b0243c45c5882501d62e7c0b9803b2732007c04286110d521e341668b2f229203fc1708bd904b6412403f8f1506a20e52166c31107ba2e3207fc01f010a0bac8a4401d803a008407f80d8835b0e741e641038f36035a07fc7770fa20f3205bc095012e2e9a059c3e50ec1008e0119293004616042c2923d004602dc2c0858514f2040c05980ff0ad2075c0d681c903b60b34409929d15322c02166c6110b0217fc2c38b7d264221620d8c09f00e102ce07f81ad004602dc08185810b0a29e4086912301660b340eb8ab702622cfa07fc1ad004602dc08185810b0a03fc0d88a79021a2b248918131169906c607f8023016e16042c28b17078a10fc2af8ac881ff040c0af8163004616042c280ff083e0f1207fc023016e040c2e980b707e206b42b481b108fa040c07f86e90eba1a0401387ed026216ec58792e5169116ee37f810d247216ea37fcb1308a62c72340c10301fe009c3f686808dd302dc01183f10ad2040c07f85810b0a009c3f6855f14f21a0691c8ac688fb040c07f80230b0216148ec83c5006210fc5c480270fda11f45638131028616ea2e9c085104a2e2401d9236836306c401145698ad202ce0598ad08ad3008c37480b6835b008c05b85810b0a1a040d6856914f22b422b4c023016e1a040d6810311ba0fc42c08585078a107c21f8ac9158e15a404b85d28d03184435485810bfe160c2c381c90d02076c0ee81d703a22e8c5bf8b9703464a747b98bbf23ed1a060e485830b0e2f040ec81cf03aa2ec45d08b9303864d2c7b941ad835a02ce0818023028604c458f80b316ad06b60d6810311ba0fc42af8103011e008c09885810b0a47641e28031083e16ec2e9c0270fda48e22ddcb1322462d2a2afc143020506c62c083f2835b471c08140b7804616042c285ff016e183c93c40b7820602dc04b8095104a30045d3803b1f0a05345e340b7804602dc8ec802d0b020fcc0d881030ba606b42af85b7969e04bc58c455f826a051c57d41ad86ea46cc35383f10abe16042c1831124b2130c0b08681035a147c5458a8d0b7616dc929468186ea2be40a387b686eb30340a38b16816f1e5c891879701a602dc08182cb12de04d40998bce816f26d40d880230c0e1aa42c085ff0b0e1a741ba868121e202dc16b4375820606c41ba813503590dd608181b10d3a1bfc0118b5716962d3c1ba814d14862d1433b8b41016f3e1400780b6936b1e5c069496f969e05345a247978f2e008a0d8c1b100451ede3db8bf491bb03fc07e8bba904b))) (q (q (ReplayFast.packedGroup 6 0x260a208c4eb0a9214b420885cf0c6213c22e7c73f115d104639f873d1486160c10487130916141439e854909d61c9c208852d030a49ac50544118a5e1c9c36b86d50d32113c33185830412173c4d6852d082206f41c48fe08d33282c4d684e3142917ae39c89cb10ba1cf439f89c9067227145a089c689e3198c848416d866a1cf42a484eb09e21ce439f816d126a05b419a873d125105b629c885d0e7a13c42c1816d0f5a17ac32b8fcf1ffa18bc38f86af0d323d243d885490bdf255455089870bde247234ccf490e2614e42a484eb0406439c5508b0513ea453c94a910a8bdf194c064818b06c61cac34882be8bd73d2439f8539160105b619a873d09e21ce4245850509d605b40c286d70bde40dc2f589ae8bdf1cfc39c892913ce279457789a082db217419a85390e7a13c439f87390a0a427440587fb0a9213ac0b686d70e5617bc34c8929126b279c29583cd13c924a64948fcf139124a67a4873f0a722a344f1863b160a274a34cc6d70e7e122c29c87070f5a3d2449489351f9e18bc7fe871f0d5e1a6414a898692530824389873f0a921c9c31d8a8d1eda3f3c50547ad8a92427a0b6c73f0e7215240b6852f0bd71cfc2a485eb0be73cdc54645eba06e3f3c4d6416d8bd61b5479d83c902da266a2f5c2470be617ac4f389e11956276a2f9c5f3128a3f3c4a145f38bd63f3c4ef89d909c6267a2f5c9d7133a138c4ee44f190ba14e419c873f0e7213c219cc64b0bd50cd629c8505091621743e2833506aa1eb42f986530c8a192c19c829705361ce439e892909e328f42788a4092531cf42a48929062629244d78aef12ad24a639e85391e9224a4580ca8d0c7624d651a8b0513e524a63178fcf0e3e1b0c4c347ad8a0a122c29c885d0f8a0cd41aa854909d61cac34886d30d961cfc19c8f1703ee1eb429789290cae18bc7e79039123924a67a4873f0a722a3431e863b126a2c1449447ad947a14bc278cfcf147d0cd627883350d22419215ec7ef0f5a1af406482bd22d6129234dcb0107e625420efc1df2651173e38686570c5e185a0dbc1b70b9e1a6a5a0c62f15cd2cfe0f781e10d350ec602a87db0f460ec42174b3995ee11a241bc709106d2cde0328067001e42c2599c4d519592cbe2e8908c965b00f40914b2b8c56432258bc6331792457c26f4a578d821be24bec5d114ad1f4e1c387d2821b04344be49cd820e273222ec6d9079619342a0840909221f7c22e4b158e261c4409347b7962a1edc75684271d491ede21587b6962b3234644842519091f4e0d787d2804f0f7c0134b0f848208141018122961b19649a4441d80961072359c6b31e891f4e78d8fa70fa52c1e26a85708bdb199c32f81c086cb47e438f41d786ce0d92005c1d700150d6e14b835a89a31ac426842138bda084a582c5071785210e3198842951f145c54749018e2624023d5c6290f551ffe39387fe92ef161c90a492b8c4624aa288c51112ed19fe39e867e857b1af415e458f8c46163a0d6c3df03590f3e24a83ce960314a49664a1d810e2872071c2ab01c52bee361907e95f31b0c8364ae18d8645a216ec6c305b90b6636182d895bb1b0c8934ac98e164bc2561c6c322111bbe38286ee8bef18c42fb45098a124c22203c705080d0af614b82bc95831af486b46c98d924bda55cc51f20b12ade30e932295630ff40f79006950307645404aab8b2a16a61d1923c8b2710842d48d8a88431b0c2c9400581de02ac259800508412a9e459889306be218a54fc8b50a7e228a54cc36906ce23fa547c6bd21c92a3639e871f0d7e290a545c11f1e551c9635f872494ff31b472a84271c99254680b8467250a44fa3e8c83122ea1d5213fc98d1fbe18c4205865b0b0a160c011923b075a11a43b2919122ba09fc898476f81aa22c2352c63100460eb48c886a50b3a00c41fe932a8d4b1a740f7895122be29ac26c8162894726347ef81ef0cb6102c5e684650d4a027c1fb8f610d3a1a9c25184d917e61302397c98d1fbe07bc318865b08164bd422180a3075a008c397883505110b6e36182da8a6f3e347e343cd8c622b9a036c44f0ffe4d7c29b88e4800b1dbc3e8806d000a0f3253dc0ab24090c6e18d82fe94f31be460381f120cd0c1618290a906010f9608783e494c70c6436182a7204a0b6c1b58f78949f047c8bc4a17839e0b9c18a922901b9087e30f81f504de087a507c01325e5016e31f820500b608fa474d1e911d127560838a090d860c8a4e6c2f705be1b0c50449b781ea03624dac47908e627524b8c035101e07bc37d496f8c5a174493e42578602095c181496b8d6a142c7ca92be8d6f331469f82511a910d6e35b835b2749185630a844691bb0ae470b48d5828604bc62848d38e3a18f41b948258da21c72129c1f904a5007e00f8cfb19fa114c67c4823a43a1ab41618be49043196c8c047ed8a1a3f0a3dbc4291d411e6e15d82b919251e5e3618f348f1b1afc38f415b8cae056a3aec6b50a8a2c5237fc62b1fb11ba636b88228d470edc0c58e768a1f150c28744f1a35a13c2340cd35266a373a2e9c63f047d16ee61c8d2f0262347a2bfc3cb1f3515a63148bda8abf1ae480745018d860a7c8bc4027873a009c3ea91250799002e2c5800b104112860f283f70b52177a23ec2f71ed61cb41ca43f19e2a417c1ec43e5a1d21b0c167434b8e1a1c4c1bb42d78452) (ReplayFast.packedGroup 6 0x59c90989f50e961d246138c1b093e30aa3a4c4270e911d2e0f8867913e51d2666c8137199107c66118cc5026e33520cac10d0329073618c9044832b1afc37e86f903e204440ca82110e5a1cc42fe871f13ca0c6450a41958d7e05ac386874b0dfa04443968607059e17f438f905f032a1cc47e08a070b721be436f81cd0012059c83e921313ea22bc33c847d0e911d2e35f856f10491d266a68d4b186a346c22b8427222d11f6046847d190e323c1f08453000911f609b8de11bd6378c1f389ce87e331fc6a281371bb5073635f81cd14160fc40b791d487e31afc2b78a02839b1afc0e6882485bf369462381511a1d073605280a1005600b400486bf0dba1c9c38a870d02d6152478a856f1f821cb439886fd1466181c4e682d1243a41840e686791b3e343c24f8da2839b1d244308767039a116446541cd9b7e48246254009801204369488a0a8013002435f86f9021a172c0cac6bf0df20fdc37e81f126ae1c3478a873107e22734601410d8d7e1be41fb86fd1f82417c8204009940e1afc4f389e10d7e1bf437c81f10e1a0b2442c80090e9606943568019002a043416f8730821b05ac36f92770939002651e836f0d7e1bf408886f903e20b24191838f05c22164386810d0b72172c2ca8195038205ac36f81270e623d9423e8085013a278c51f8d7d1b02350c6a78ccb1aee34541f484af08b6073407a8008947f127c77e8cb51a063c246e083df139d278e779801f1bfe36f467d89e31ae528f635f86fd0592044437c81f113ca1cc2503c0a1140d279e2dc89e694671afc37e86f9022247044f08a1586da4d9a505c6bf1049281e35f8a039eca1bf22dcc6bf0b721bf24fad2fb0d59279e35f86fd0df207c4088872d0e6217f4306871f047e279418c86871ed5273e22d89ce93cb0c8c1c5837293c703ec13449e18da21c7a248c49120764cc24efc4d50aed277635e90c693b73ec47b749d983fe160431c861693af1b0c9a347638cc61d8a4e9c0f50962134a4e7c087000917ce1fc86f50e9617cc35644cf815e0fb426785ea84bb229445a8543114d089e113823304b911b6258928308da47c24e4d157231126de08984e0936b1b0c83941798b02166c99d801502f2440a4d6c51d0abd205e292901a8faf34846e5814318ad1e7e2a1883084270edc40b879f0fae1d5421782130cee4ae20e1c0c9031634f20bec17d038526a6725842b18d526866e8856d1c15267e2ab855b1b99227e985889e933b15b46c0499b826a04bc6c4496985ce4932493c479124d2596137825292c704dc0988d309187230c5c2495592aa3304620813b18bd25564aa8e1302a2349a4aac137027e36224a9c40b0cc211a24a6c18b076e39d2337c0550c3e07dc2029315023a203440887db0f463fb421882210cde2b224a2c50d1269250e0f2803492830a541054935852e122c08e91db057924ce07e8a808fa305e40d346498a921f42321c6490c8e190c4b2492f829e052469b492992d211cc4b1492788e624ba492cca11ace050c71f49239dae359c24f8ee8923b12bc2f54919936a274423a89ce91b7236c33c86751c19236e6f286731bd9234610b8c9c918b19d475748c39186239429a88da918714f429c88d0898b131437c485da3fe06fa3ffc923124e211449247bd83aa1ef23f7d1cd0a7e14f446147d18ffe14e446244a3806600bc270427f894609fc9cf47b38d7a1eca3e2ce6b1d760ae46af42a3a26e3de43c841a38546068a3d8c4931eb51eb636183190df51ea635f8ffe8f4f00a41914791853e0c6416d475981924792397c489099a157a352c0550192147461f469983d607c416d469180f209f43ac4689840249822f9c3a30785000e04587a90f4e1e4453b8ff1000601aa2f7d28707c640822f5c0f509a620044db45cfa16624f41c1894089e727cc137894689e3160436086ac885b1b4c45641038fa2415c82540078c7249f2000c1cd000e1db403580010006040a15fc73f0e720afc45744118b960cd636086fa857f22cc0b6885d0e7a1ec43e2862f0e3a1b0c4c58987209a28dc357872306aa032421689c906de24740c58f4b057e27d4348872f1266281a0b6c54909d614bc19a816d0e7a3f3c458433582da1eb439f854909d617ca0b6c5cf02da0cd408e8410866b0cd42a484eb0a5a14bc3958fdf131a102c32d85490d4a3f22208c7390a72217439e8339138a272c5a089c8866b173c0b6853910ba1cf419c8549066a13ac297841116822ee2208c11d13890cd60b681170916141429c885d06720cd420890cb140641744d4433589d6152442e852f06da0dbc29685390e7a0ce43d887070bde280c4c18a3f1232254c9a784090d7a1ecc4068625099232b4519416d8a9213ac297885d02da13ac29c850509e61fbc19a85eb0d32152429687130e7e1cf43d887190e360dbc1b684f10d123db41a089290bdf2d048bd8aa10d7217ba494c9851c8e2a3c50946898e7e22bc282816d09d614e424583350bd61524296885d0d3213c41b6836f0e7a1ec45a0917b140e061434485ee89e30db41aa853910ba1cfc19c8a3d09e2280c395c36f131a3f7c0f78289013e2f3234cc4eb0a9214b438985390e7e0ce41048411147a197434c926b081626347ef86a58d4a09fa34cc41106aa14e428283390a92427c1b68a0309e314e4279877d09160ce40c28689129a)) (q (ReplayFast.packedGroup 6 0x50c15c8c4e907b20f43408135029630c260fcd7f0cf235420a9c15102a63152550c137027604e464f4a33954228ca295c23720ed00264db800907fa14ac60f47218d7e1c825fdc67917f5096e12d8c2e988b2a3c46d813518352ee60a68bb91c79310e0518970969b19e45a64b45826604bc6b447b7973a1edc4504a03968a19d45014c358cea370a615cb5b168604dc5774a8d88c61a024f3ca8d0cea279a614cc1b180243ca613c6c305961bea60fc4631837306c60f4c2384624b6260dc67918452f7e35686fb05862f7a588c66d0b06160488a86e68ec71afc1b890bf10fa224c45188a911422294064848109122c4445682bd135a10443b190cf10ed30668e98d3297c73064589cbe318362c4a5f1ce5517c634ca611c6731d6d307e75686751e192fb604e8bfe87e3027c4b84269933e09a446a83f125ce31125d3c36d039a2fb2493c28b071a0de23ffc9270ffd1f1e336837d06f21f1c57c82a10b062e9a41dca8d0cee279a340c83b0d012c4e7048d7f025e3952528ca511625306e0a381351a4509a646a81f11b2209a46e24c198cf24b2a5d3c6e70d32177a423c8db151e303c09786751b051b9e42386e70cea2e9a609c34f06f1303e6f28d4f025e38b25fecd7f196e04dc7044a8f9ebe2a3a163c2c720b52fc665281431ad505265fe8bf1186a05246a34bfd9c4e31840a78d2a97f7323474c813d1bd12fde9508fae800303cc0004bf1828605146404be1832e2f825f6c3910f220a7c9c44beba5260b5230ac267234e18525e0ccf508ae3b7a5ddc1451bf505360a68bc1193e04c46fb414182820554626414d826605345dd4be99e9e05f416d4bd9824e16ea46acbd911aa04c461a4be7825e050c62d42d58bfe183c22141a385b2068c16a4be5867e0de24adc95b11612e2e35486a717152f8e09d8dcc9693402c16c495b8e8222ca28acced1dca3b646d980051ac1144e289851513dd144e289851b145d24f65a488bb92b622ea000c2e700010946128893c97c30e3c8e544e5805a00a42724bdd87fa178c01784e497b744e486684e4973f0fe41d1818e95d732240a18d4e8bdb05d42f6423384662baa41dc83d1a4a04c461f474b82122e7a2ddc83b0b761d2c9aa8d1897b3235468d4bd798a6050c68e4bc991260d844594bc5a5ba328c0a18d68978705140a48c3c961704bc0988c42956717f4306860713ae08fa557cb0b156a4cf4557812f15652f060a5813518a907be0f790129777052462e4bb998da04f46e74bb598d6054472a4bb196e62d840a08b3a974b22b42da88aa939730f40a58d7e846b0d641b389ca845308a411a8616974317fc3088240973f1c3c9114ac9a4ae018252ec603210920262fe93788b8329742e088091866055469a4a5d94ba05240a2814d187d29769778147029630e2404c153101231b22e0cc65101234ba2dec5c10b7a29724cfcac9133d0fd61fa83d8971304dc6354a678c7e1122175cda91d760bac73e42bb8c064cb215ac2b50576358415c8e6e91bb299c699461f9a56237471242b79cae338422d8e50856b0aec15b82b51a7510e630d861f08712a6e7a892e31535299e71a82b91c310aee7348d5905763af251bc22d0515024631a92b0811f023c048499f933e34340798d2c91772d2445d40999712299c51b408f812a023a048c08f013202446354b9d90de09bc4314b8788ce0fd45c34b9785ca0bac73f4b8b81863eb25c4c5c123ad2e1e3328b8588d62dfe233841307ad2d7604a80971d612a8604a8aa0946728cc5504ac981ee2b22519c0991465260e4c18b5c96fb004c1eb498387ce0fbc7534981930216d44c141e183c200d25b3cd9f084e36825b1ce4f133a1d6a4cfc0f901ee03bc6c9499d933e267258fcb1f0ce62c4a5aeceb107d63a825adcc6b0ce631c25accd230ce634a25a6c6731b4d2d1e5709366968b32443398c88811f2d14047809719112d1663080931c5902260448b4716892d2623c8475116d2d1e049808d183d2d16635808719c102260478097011230a25a1cdd30ce63732580cce10ce63392059ceb101663aa2577cd330ce634e2564c0fd01e2344255fc09b00692a8687f90f919d12a3e71686731c652a366aa86731a9d2a064498383116929260f381ed05b529066a98cc508b6353251fc8b10b8222aa422c9c5137621144de4a3d947a1d04814490d8cda28fa300c6010c261122279c4f3121901e603c80a6947f41c480f873b149128c6454874511650c4e3368313146128f651787471491256e23989fe925319b44ad892912bd28ce0458ce0929325244868473121d2526336826f09e611cc4a44a17814e00d250ac38f2101253e05580da922b2454137894e9417092c1278cc2940f01241324a038cf232ea4f3c6791b0524f61bf82e304c224f24acc5cf12b127963608f3293c7044c91749e18e2214ba4e6c5ff0c1e111a4d0c9cd0e261c3c1ca499f83a2077470f499d9c46073c71c486183ba4ce212cc25903c206fa41dc5bb029220ea412c01925611d2e09c813d186516ee55f85ba8003093400042fd89720bf2002c45b00091d264cf89a08b73181c35f836d039a3dac37d8791155620a2167c55b133906560798a16821b1afc004905302d500260b58f1520221cc486f86bf0e1a043437e81110e5a181c16786f90bfa1c7c7e086df140e16e40ca800920fa) (ReplayFast.packedGroup 6 0x28dc145879106d60e42047c0090e5a18342fe873120be19b416f808f09b606441bc86df20fa1cb4004808f05be19b482f85fd0c1a136c0c88379021a23520c8c6c3047e0b240cc819f0bbe1bea047c2df06aa0024361872d0c0e17f482f87310e1e19b42518f3d17fe073408b92070a2625fc9b5900d0a0a13dc41186ad15c2275c2d983fd0dee177c149899f0b12450c1d68f3d17fe3c54336808f00120acc398837f2022417c0c88aeb090213cc199861d0f861f6c932842f00aa243a0c8c643123224a410f894906661f0c3d28feb1f4a1ffc0e5819127561e3c4af847b0eb5144e25182df00121cb430685fd20be19b41bc85330a2608fc1fe903e839b128c16f80090d861cb430390110e62417c54685330a5a4dac951874b039a4d9c5d38be105b50b7e0048731067e0db428a88d500121cb43038af909b64184361874b0c16417c78a83f52022437c2b784ff08c20b7a28ac00906da1cc419f85331519002628a866d0e5a00248a883f9087218342fe9011219a0a2c27085ed2326079c1479203227e165429190bb17b117b678a85150e620024336872d22a20fe480890cd09c2498c1bb825b227a40f482f833b1fce28dc1d684390c0e0fd438785ed21e6121c459887d0c362ae22f6c9b918562c2c5c48b59028630c462f8c59183a116c4404335a59e447c19a451580121cb430685fd0a2a090421c901102932e740a445158e5a00248a88515227e404478a87310bda1d8c79e926306ed1d8e78a9011010117b6387833b0102020c79e8013001e148c62a92ce8b2b165466745158ec60024396913f0bda14523b1c70f0212039c00b80bd017626ca2f6c72d0c0e1cc4387833f06ee4e0c35f8c57141e242496745158cda1cb40048439227e0fe430685fd20be14541bb83730a5208fc270883b0b2a46da28ac72d001210e4303860d0bfa1cc438790b9067609a4931837d107608fc55590f284d30fe4396860d0bfa417c78a83f5202219b425184e1038a20ec08a91b70b2a09a411f8b9c8873182c2fe81b113c6111a0d8c56f227d015e28a86731781002600484390cda3c543b19011240e417c1fa9139219a015c2704089880a25aa02bc66d20220a2c89c873103623c5439685fd0c1a19c404485050c0e0dfc387899d1376015c09386df112e22dc5e4851480af1cb4306866d20220a2c2fe824303ce17b438787310c0e44e44ce8211219a06c4338913d068e462c81e853109ee43cc4cf80890f6e015a4ddcfe70dbe41f24ced06126a64c0c4ce84f125fa0cec11e499da20e26ea3dbcbc50ce62f0c28a405781122d6c724899d16c61d443b38a771602489c02b8473056d1d8e21c90110cda1704338c1132585170689c90cd0aea138223ece49056e19e44e2443988fa1cc4004872d0c0e18342fe905f0e1e132433687b70b660ff437b86f10b82141421c871f067e0dcc11f81eb0bbe242462b86df1e2a1cb4305893d15d619c43b14909a25613c450684f7256d10e62e087b708fa1cc4004872d0c0e18342fe8f1520221c3c282837f0cda3f9c298824109ee10e4879834702923c6454c890912923e8c27945c18e5a17f44bf85c093770fe49a986c113761bea4e2ce311c56337c69580051b2126de27b90c28f6f11f452c45c18e6200247f385c108fb11f41fe89b70ade002439686070e1e1bc4895810d0e6217f48088fe7161e2fdc98187b688fb280c004810d0e6205ac7f3856f02ab055460d400988fa1afc396860b0d3e140c004853108c21a02004c72d0c1611f434f86bf0a061bc408992c30011270622d8d04801300242b78461183522de23988a0912f22dc4398881112e233430e835a93771bdc8309353243a333a23ec9bb08fa15bc2dd89c1137611f42928355202219b44e2828b21ce2f5a585c67316152f5e282893497132f5c098812f186d27164dd847d0ade23524e0c9bb08fa15bc26d872d0c1614c4281906120be1cb42fe866d06ee0df485c88d509ba40f411689bd0df6166c95d48d5937219e446a447d937615d423e872d0bfa25fc30584ff08c226ec26e92c317f62ff24dec4dd09b625c223ec9bb0aea1cb42fe897f0c1613fc23089bb09ba136c303905f1e2a0fd480887310e1e437c1bb90b9067603a435692c320c20b7e5fe8c1f0cf20b7c23e81f093773c545468533021a24f44dcc9b91a462f9c6e649b993722f9c0988c3c93732e246994481938a26ec4dc89bd09022702546cf3d0e5a182c2fe84ff12fe2ffc5464c57868e049a28aced90a2a0f7c769421f923224a478b87c30f463fac3ff835d043d2bae5758e2c9177155c45d4c3582d62a320c4c18900692fc6214842518d1296652c8a8e956730d46d04a599406050c4f349d18ce619e474e49b389e24b3a4b2d11d08c2028c60d495f92be274452c896513650ac630685fd047e2acc158490991f2247c484835b11fd208e41186fa8a27144c60d4b4397e2390a0aac15102aa2d0c6b448dd9602394c22b8e588c3f187c33c88dc8fbb18dc3ee8178924f08c44934c4f889a18ec8268449081a0f0a49ac87d114e24d44494b438ce63582577cb4315de04e472086731c752bf673386731cc5235646a8afc908f14bc627483b951e236c423812f1075315624e84f084d3023c60781f104d2235422b8e2a94cf11348a2863f14ce08fc4bf840d223e313e0b48c1a9863))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1664041852b025a1c3c78a80570d521a9c5f5893d08c630a202bc08300ae04b6041852b0625020e0418481007a04b48b2911d047200ac4bf8b110b32153e8b2823912fe2c5401e8965225e4a546bd90f2825b2c541e0936f025a1bc4423448181061dac5f1447b98362a3c21588db0a9e48aa096cbeb26de4b02041c0830b32020c249897f0c0613ea041c083025a30d42408126825b1c3413a897f0d7e17f430185bd08f611945f684b7051e44ac220812c8b7b020c7e885c112fe18f482683f9024e4a541b6868f0b7917060b58be28b7b24f443e88a110c625344554083a6de020a2dcd0b71411020e1e0844d0c022fac26b8a670f8e0df4355808305b51666954831289030cfc240459589b2282425c848e84e31c3426c8a09097220a2031c70d1eea0f1c356859904e2018c82d4371821e43a41b883168a5709d428ac70d07c9144e36085d50df505fe0f5817e89cb35e42728e0489cf19b4523873f1229139609b8cb087e74b3c1f98495098d128e5fe845903c11206398831288fb47bc454447b90a225fa23bc4670f7217ea220c713212d10e617282e31b3510c61268c78885f4c9c6b884fe88573ae44628f0e885310a460d43f9a09a0fe462793528853279c0a88a0287230e447858cc1084e3bea0cec5bd033910962c285830c1e181c549436b86d629fa15ac2b51c110e461c88caf084a32e21c8c42908563bd21b5cbf113510b7e16f836b026a052c62f436b9ba204fc63740ad9a5602b46e24189814e062219ac08d010e32e20a3c335028e374409d8d36828f266c0a38d26866b384c6c4812f1cbd0cce5848b7685bf330470981311cbd04ce5e78133169d0ad66f486771c29071e4a981c6851f1a0441e828f189a054468c428f827e04ec619419b83362ed4699419b9396050c0a38cb6800f066c0034271800e066c11b8a168493068c0d441e1999a30b409b8cda82a704ec0a941cd802205ec7a941c7881644fc59c844c833b29945304155a3e6452a0a4c9c11dfd02f6432888d10e222f444a88bf06be094a05dc10f241d002639680090c0e015e38783e48013015c50a866d00122f6c0048057038e481c33682708013002402b8109038e039c05d80bd001e0054903905f0e1e1cb4278860722b61d2c36186f510763e1487882df0ce6052202bc66d00ae40445ed800904920554220866d00ae404439893a10f1a1cb4303905f23522e1c1fa843f0146071c38784c9033a07344f2905f0cda0a3c51881c903da1524291899f1146007c5d288dd03c211dc924878a833b00243368057033a00241248155088219b402b901127421e34518415580ae0ad4336815485bf2bbc5a28bbb16b10ad602b866d0012028c88e819d0e5a17f4004824900ae308c3c68532833b137480880a305160a3c11881ed03390926004901100ae028c0e3866d0aea128c14740578492015c15a828d0a52256a15ac00900ae0ad4272911c856b19b402b81c704e3417c5ee883a84d3447441d424980ae071c82f866d0aea139c0f9ca8f13ce051c60d41cd807a1bc48958b2d024a0d1c27b90f280af002439686071e2a07cc01e8269039a015c45141cd8e1e1afc36f92c080af002478a81cd20be0fd488881f30e1e1cc4396860704d200f40e38a330a0a40440278249087e148c092812720fa030405f8af921e621f402b83671165092645b886f115a229445988a10afa0f2c382861b08023aa467f843104921952134c7311e7a447451887a9270641f20f9c1f31e2a002488881c7039a1cb482f83f520221cc438784c910761bc413892630dbe228c51982690bfa1c7c1aa883b0a0a181c4fa85b9067624d2138c1c710761bdc4cf905f03e6136c2a48f150012444451981cd07ea1cb430590110992228c15a918f0a0622dc8308c0f056e007c4378165114209c43c483b50ebd0ad64518a330a6210fc134c47d043e19e40f0421f981e29040978deb08b233520f9cf3d094600240e381cd0e5a181c30585fd20be1c3c336883b07fa1bc42ef8a311e9207cc9c1850300ce4bec29541f38a5a10fc2cd82371eb21f74009800f093a275a0e6c1c70aea07320f0c8a3114e22b422e88a4839b1cb42fe897f1461071e3b58008833b1cb426d89bd0c1a0784350830306a24d9a0c8c37906ee08dc16d4149856a2602004c66d001205240aad01117b5052682f80090cda2f7452c8009022613940b3408f9d4e19e477b408191a60dda004c70f0cda4044396860d0c0e0024040808f02aa10e48a8819d051605220aac0090d861cb4303870f0102409404793670c1a0a841a8912b20221e5c57c831f0dee17f43368191038e0a2c3fc8019093a13dc0aa8a02838f1cb42fe870f0c0e00243618081204a4d9c30682a106a244ac8088af90cda090433889b70b8106768c9819f0be5064637b83f920c24d4c162927c811f020400490250e622bec9b2408393ae0e8c19a40818cda3c5439687310c0e0024047915107f210e4808905f03220a2c04084dd24c60de45f2913d15f20a848c783a3093a4b3c00a800f038e020c50b8699063e06740f940818cda40440c8828b1e2a1cb4398860700121b0c3a5808f22a210e479e80810b720de45f2913d04d1066633c8e2b07c227120c8c66d0e5a1cc4004808f22a20fe430685fd20be40441b58191146e1e441c8408f80124044398866d011e) (ReplayFast.packedGroup 6 0x87e39c88b283e719740cc41d18ba2333a0ccc62f0d0506568a8868282e30c7c01a4165801622ba05dc24f103102ce28f90d10d66245a01dc3570d8218b401d91fd0a250256310891680fb00449cd4057852a2b0201dc96f0d8211441639062801719b4005803b00fa28f40b0805680fb00ec303872d001600ec26b84d900fa22d433685810b06135c7e684d90d3a0fc43dc873f127a28a4604407d80460eb430785ff0d3a01de8c8897080b72dec568813116ad00ee03b800b0cda00ec04a901108f900ee02d870d07ca01f4005918d0166308c01d40b38782016a03ec00b0cda01f404a901100fa11f2056cd7104a90256866913909d101f602d87190e1a002c336807d1fa220540f6810920221cb43988a371046124c5cf91510a5901f626b805b0e361c64005866d00fa14b48bc81092022417c3988327146e3f3419d859b25fa0efa03ec00b00b619b403e936b05164044084407d80b61c64804800b0a0a19b41aa810920220a2c1b78934804f009c224405b80b6124c9ca83130e620cfc5a38fe680b714bc005866d06261c3c3968731124e0f9483e913f1869015e2ee85a11fca13a201dc6e51176066a013c40d262d002e00586e70016181c30886a90b0619b48dc92db07fa1d4c01a8943012a058401392170d320dcc19f82ff0e66098c541803a804f002c04a81610cda015c8dc92db02e2009c29680671e5224f45a58ac702622db201dd10f116a139c39f8ba316462692013c095001619b496d9293004e1a9c26390fd00760dc44e6403b8cda4b6c8dc817117162abc01d87b8804f002c04a816107fa19b48dc92db006a072494985831286181c3a9861100fa2efc3968171155e44c4132802709ce016a04ac66d00ae002c34e83fd23724b6c01a86a9012a485c34c852f149e0dda005c16b0015029e6f28c89026e353a04ac0a700ad010e3a388b0801719b4005804307fa4a3401785e320be11f2022c5cf07022562013ca33004e19e46998e351ca20adc0228e4a804f38946958e311c5638a471680f908a6009a02dc46702ca087c4ff404996ce311a021c00b0de2015c021805b162a01d429685330026012c024871b0c2e02b404a8108815b124c1fe84c70b4a0f5403bcf150211018e20d937480b7010c02b852d064e0422022c0f9004d010e00586f109b20ff402d8043008a002c33683fd00b6177c02b807700c6149c82f8a7d033201b472b86791c61016e02b800b0de201dc0f580ad097202cc03a8a830106110402d879120120dea059c00b0de202b425c81eb00ae01dc26c807f0e1a09c48ad85b914121ab41b982a900b63ec40f9843f11a902b600581e503d6072402b86f100ee1bdc25580b30176066436e861f032a36440568e2512d238720cac6dd0cf2365471a81951c41066645481658e9204bc16740bb807a01d2059c05700161bc403b804511aa01d41f9804b22a2111c396871b062501de05d851513c1016605383f30e36111a022c00b0de21bdc1fe80570cda17542e58637016612e425d80950902011426c8035157e016403a8076808701d401e8042816718dc00585d50de213641fe8057016610fc55f859b046e00d402c807500c61c341f282c70d5a12dc6bd8197146611dc0b2819918310596084901111462e7410f41098bca22a2059c00b0baa1bc426c83fd00ae010c031870d07ca2352053d3950a5d01de25c84d900fe1c3413885b90b2a3c0c1b9404589b200d425c8043014e01fc386859500ee0112021c0750086285a03acb1522560494091834322f1011625c84d905fa28242ca897700ea01143358536812b0424398408f826e236a005c00b0856023c89d8a8e811f156c454400b801616845ff8a030b82485c52c400b82d6002a031d1830a5d002e54780570bda002c21584bb0972136426b84ab14b2018c047852d0a661c4435f8fd122422f7c0158268811f10ac2ad841f087e02547588b5d1d5607440474095883e10ac2ad867317523aa4750839d012a4554519409593ce03dc059816480c7156c2f689e701ee025433a867902ca302c78087850f121f3c1dc808f087e4d4c90f85330d8213c47e8871b0586018a1dcc1ad07be116c3af8d0703922afa0e8c4530f95002e0058a8e81670fac3c387890f9a1d7c2e183b88017015c2f689e70b9203c42f984ab14e61de43b987770ee21e4c3e686010c8600f40598085012e2d7492c911d1e8648dc00540b38f0a02cc758856d02c902ce33981d1004a260c2fd80b283a319cc3a890d303a2077457e8e7b1d1e0b2411b919a8c8717b452c46018b9212ac2f689e714e61dc43c280f1012a05942ad842a8bf710fc1cf45f38bda20ea005c41f04223a840058afc8bdb309c87445e58e7e22d22e4cb4d15651706547813111b507ce25c84bb0756165202bc1f302d6015c0879123251a31120f9c05702d628f4336904d0bca07ca084c70f02120bf68ab82fd01c901b6036935f0c92233a2dec51d0dfd0bde17b89a08b330f8c4e9454f8a8a26520aac0a102a914ae077894e848b1bdc1224481881a4dca23dc65b202d104e26a9184800f175400343cf88260f3a11cc62b0b9104b61c492ae8107110409340578106166402b86f7108e020e02b86f504ea25fc301808322f24af416180808107015c1e082750dee020c3b5854f08f5020e02b86f70a5610a202bc0830a56)) (q (ReplayFast.packedGroup 6 0x3f3c0b082331fbd12ce1ac85c312e90d661b1835906ce242a256c4ad096636d2310c621128d0e1e483838711f118a66ae8c9702a23b2a22dc45b1aa5052e31485450a8627ea09ac6490ca2052c09a8c508ca337a40988c8c8c933714717813f18c1190e71b8643029604d462946439b8e04fc6314629932a27f2310c9f9070e268a15bc65b22622f3415b461f8afa193c41b460189b6203a2fdc957070e26ba0bcc6c102f117ce31884488bdb07d4349820a85f7032417d435d8a1a0d72137c26f1295178e28e8faa866f0d6414b86bd066d0d761ae866e8bab0d644a245cf92f2243c4f48f4b1401020635f80808b6f1a2c2db45c9968619cc56d45c795362a922e1c35906ba24120b8c6c302e11706562857682e305c437e45b78d2a1a3434b833709e916c638582970d7a44022d5c4551475167639a8a6e8a2b0d8429085148b373b7476d84af1b6116564868a448b23067c2d5458d8af61ae4374447b8eca2bdc23d45678e563f3a2b2c08d1e4a43ea2aed2c9060d078e35c81e28a9b07dc11143378e160cda040c0810e4114de0fb90da8a2b10d47de4513945a4e1451545019caa38240988cb689df0fbc2e387eb090913a62db8b7289cf2e345b044b996ee2c740a18ace896f1f5c4b18c67025e30ea240c527254911f64998b88828b0514492431f8f5a1bec18f8bde828b24bc6378145188111de63984271cd911c600c922088d333dc7638e9f1b763a24000c08b0001117e6f58c8f026e354a22dcc8f02a23ad2222c6030c1619f221fcdf11abe04dc64c408f93ce023c501443180460eb44e64099813228d43638a42834307a40d0442d98721e6c639442b860a07120bcc82502f107ae0f5824887d715ac1f543c188560f0493d442b8cb611ac93d85cd16fd10362e6931c87ff1bf4350830287e703d407d81011a2101668f7805887e31bcc35643eb8ace373211ac23510f90f7e95182d887830fdc23343b98e021bf4360916c873b319409f8dc8838f11140e34215842a39c44688e9685530aa447a41978b22065c7c143838cd22762154c9ab0706226a10dc2a909e10866361916682ff05fc2d84215842a322c10d8e64842b086410a8c74812b18a404a438186d223f21b8c60504c90d0635f90b6865f43bc1ae88fe859f0b3c4544321865e20e2167c2cf1e0d05c6190817086632a6448f836313110806100801a859f153416742fd830225ba167c55d0aca3972023c65b008e3f7a15bd13100ca010423542af96ea04c456642ad938e0474510426991161dbc44941f39ada37f409b8ca683a3017401d4185830a34dc63781371ba1066665c8d81026e382a0cac1950332092c1278c20833310c46124195832a04dc0cc824b049e334a0ccccd7049a375a0caca0b1a8209346634185830a349c0988c40830b050c0978c5e80ef181c2ff859d0cf9016633f8a42807718c40ca400b80b200ec13a803b00b201dc0b080230c0e16042ff800b0a4e05b433e88e70c1e1a9c35485810b0e1a7426c85b30dee1a3c0c282db06e6293c28141858b02448c79482fc82db008c2c08165946a0edc4f9407780b200ec13a805909ae00ec8ec86070c1e17fc34e84d90a5a059403b819880eb1cb445a405980ea016426b803b09b20d548ec86070b0217fc0b6867d0b6628bc513845513dd01d626b84d900b2061403a803b151609c498241858a6600ec02c84d723b213640b6c60f0bfe1a7403b930480eb14bc01d84d723b2008c30385810e5a22d439c8a39076e0b544fb406d980215b45b94059801628ac01d86070e5a43ac45a4047808e11a201dc8a903e6136401d871302ca0cc435f836d0c5e01649be9179207a0ab415783410df619ec7db861680b300ec0b28331131614b40f986bf0c5e0dbc1b6871300b225ec94a844100ea0ea4945926f088e19ec5cf40598076059419886bf131614b41678fc106da07cc26c84d7056e01b4282862f15ce13246218059090e1aac723835306fe07440c288a7075a05b4223875707fe13ba0c2c50503a2229c216816d030a1fdc4ee888083a309a4472405989b2059419884d70d7e07cc62183f1131618bc01d836d0e260f9485b87e103a23fbc02c433984c60df2198c16506273f0414a42fb89163d72167c71324d60d0472342b78e26136425c85b8807707cc26c84d702ca098c0b282b709ae1afc31782fb22f24024167803b06e60b0c7e885b305fb2284451858d11550bee0f98165056e262c54481271126229c08e874885030a045c142b789ae13640f9816504e30de4131c285200107ce0b28fc1115205940f982710c5e1afc804849309ae22d415b8af906de00ec7e986bf20121c1c13188a110de218c455887d0ca2100493642b782ca09c431781f30d7e0adc45a82cf153e1afc8bc82930c5e2b7c804835504c6228444988ad08e20bec1c28fd310dd0bee369857d0802194419c845f10b6215c03492ed0f7e218c1988fdb10dd0b3e388865b1e5249bc03a42b78d7e45e48048395072e0bec2808b9b0cba0dcc912912910850a5610f88b48517180c305868283e705940f9827113160db429688a71fbe262c28284c905164d7c24588c7110a3ea435e87588517132413187b310f909c612a88b484d322243d988ce83e722a44538165116a09540f982638c5e2b8c45141f3a69e1d5c15f8893070a07cc43742559152) (ReplayFast.packedGroup 6 0x2c3c4885300fe0622054c0530c0e1cb445a800501521aec25c800b084a1fba054c0530c0e1cb445a83fd0dee0014354869d0072002c26c84e705b2310c01e8e8b0f1500e62c185851522109488887ef15ea2ddc60280390ada231a029c69d0dfa03ac34e86fd01524b940da86a70d521a7442980530d2602a400286070d3a1cb437e82cb01c2230a0dac0a9237a1a7437e81b501521a9c002816f00fd06d605480050bfe3cac9ac8bb10e4a05a4099418982d204cc5d8416f8bfe1a740b086e905961c7a054c69d0dfa02a4075c0eb005a4d5c6ba40eb800a05ba054c0050046183c35380eb015213ec0da83750ec605840b48163893e2c62054c0a90d7603ac0028023075a181c30785ff02c6111c299852d02c2047c3968373214e23a41ca8422815303ac00286a70b06161418884c1015248ec6ba40a98d4e0c44260816300460eb4303860f0b0216fc232855922222a1c53683b3237600e40548ae915ea2b9456a846d15d903ae00286a70d521a74557885301d614bc0b1816122621be43dc80cd21fa00e44ff40eb800a3cac50d84e8819b2b5c56c812f15a5001601183ad0c0e183c35386a90bfe1a742a480eb000a0ccc26a84dd242e0334429800f031215bc225872d12fe109445a846126da2b2c60a8c01169e153c57983e7084e15920c4c6a90d3a1a9c0028333242e214c26a80eb0c0e014c39684250297052c45a405396ee2d4c0988ace800b03ac01183ad0c1e1a9c2ff85830b0a014c27d844b036a062426a8a9112fe1094230878524be2b2c58c8c1518022fd42418af3012600120c4c57100a703ac303833309aa15bc3968425116a12e402985250295014e07583330ade12e4303872d116a13542128023075a183c2ff8447155e1aec26d869d0a62047c0c4867d0df6014c373880f06ee0de4394827d06320e6c2e4418989b6137437b818904e22e520c4c56f0c0e184435485810bfe160c34192db0bbe407434c818906f5158e0909268866715dc34e86fd0df2044430385ff0f0e3d920d9c2c9047d03ae01183ad0c1e06cc26e80eb019a003c3c985630f2606cc07586a90d3a1a9c90b885309aa181c199872d04b91e4e354869d0d4e06cc075921710a6160c2c284d51522136c26e86070bfe1cb46218425116a1a0c0ed905322221e3c46687371195076e59b81610a6103ae0ed85750c1e1a9c0ed84fb0b0616140d984d51522136c26e8023075a17fc34e80a112fe0b54564921f08c2003c6218af318022c6460a8bf5258e03ac002c3e7000a2cd20edc5830b0a06cc26a8a910c0e1a9c3968425116a076c7fb879283b7160c0d984d50f2e0c4400e86070e5a22d4212856f00460eb42c0869d223a3e748b2802b23c60844588911500a61bec5c88b77175e2c740ed80f704f11e5e0d9869d09aa160c2c28a910c0e1cb445a86a90d4e214c2128793a222228c3c7c0390a9e2bd22b1c0a115910dd61ba8b7083b7158c0ed81d3233e47b45c941b38d3a1bf40d985768f17181c30885ff0d064b6c7a944e789ce2e3459d813915fd1a4e87a8693156a04f459d47898d3a485c97286fc8f0f4b0c34192da8f0b183c353850308c22d3c5658137163108be117917e8ee72a5c51642d781460b5c906429194920a4222bc6070bfe19f49a080fd82c622a2079c0fd16be03cc59040fd81e203f4592438188ae0e023b7c99311611d9686a83788c9332f43248e0e8ec7008c1d682d522c91d6e02188ae8eb32e74457423b901208ec52e8f9303490c2e43e88b10616222a3a9c73d11611aee4098ab516c2053c57f455d8aba0c020dac6bb0369094e43788ad1126094c4454751a66e1c72376ce0f02a71bb472d413f82a630e409f8d1e8e971a0c3a4c6850ceb195c2f040478eca102c57b8046898b274477386751d290e761ce84c1098a29e20a1cd6f0286391233fc3ed200a19fa0e6c1cd03811cce32e82810d051cae81691648d1b135485545138d7e1e3400586fc80b3016428944d38dd6134a2cac0450d190bae838901f0b290b8e17182eb1b5a0b9c740414da34e053238cc4d518211c2e3028a108dff1a0c342865727151bb60988cbc85c70bac17282e31b3105ee0bd934c8dd3034c0688029248510e65cb84391b5505466ab8c9302a23b02372ced11d823a646788c9f0177076405d4001800237ba346cebb0d1a3a4235cc0f90d711b1e389935a8d7303cc689466f9d9a1f148df445388b23a521cec69f09810d8664f866f1bed00066c68cdb1bd200046ec413b9ab60d8409f813b186d0d8662981511a3905360ff8361047d05065dc814d02820e720a4c14908a6116468044b38dda4d0a1b0d0a51f2209821acc4b306b20d82359c3ed0d6518568a886148d670fa476945cb8b96279234bcdf5193a04dc6b1469587da0f9c76a4693a1ea2d82340cebd1b663a543408cec8d1b33ac6d680011d011a2e6f98d61026e326a0e6c17503990e1e1c389208cef058433b468180023a0a070c0d301a243a4070467f87da134a33bc2030c7a202452e86168ce73ba42588db68ce337e46b3813719410b5e05182d7229d19be09b8d648cd700ac3d346559a8e320409b8ddc8ca3042c9084115822a1382324c1371b0915fe36c857e8bf747ac068849b1e5d11fe2fd8a4c87030f8423f436186c20e02197d0ef065e25ca2e1c913144108ce32d840b0e1a))) (q (q (ReplayFast.packedGroup 6 0x1457c403f800a00fa158c00522550a4600282c484fb001490e427b800a483a13cc005234109d6002915484e700148ac426f800a4372128c00522c107a600290f283b7001485b41d1800a3dfa0dac0050c2d06ce00286ac83571cdc457419da05605820c6c95b115d062602a8b2a830f22d40b7c8af0e6e22ca0b6c013003210642f4416581a2034c00b816480c7018c42940e781724614073416580620efa0b1c98f1125058643183691165055645a90a11161050e0a18a68815302a447b4143954624dc7a5899881872304438887f112a22e41c280c2827323244338f4b110104ce45180b31156218c200884f0fb616f2096c60d161a0d3a056c005013e02b2028c87b111a0144447411f84de2442087c00505a103f6434854710cd03d645884cd1149018e031850281e7050c65440cd800a13dc22040c3852e3d1a05bc6a10df902c6459836710f902a646688d910f222443e988f081370e646094099876e007a049c679115d01de4fc89f70e6e27ca03ac005216e1bcc1ff40718d1a144a036c28703a1016e30482b080b306ac12840518a420142029c5290d35013607a85ee80730fdc2c940338d3e29e2011c49b025900762a08490800b0074002804d0319001600e8033009a001401c805b17fd001600e8023075a0b5400e80390046014c60b805902aa00145654053803a013401c805b00a62edc58c4053803a303424f8022809b013400e8052809b007413a801d009a183c35382cc809b013400e80338c0e17fc39682750cfa00cc45a400580da007401c91a5169e2a740028023075a160409e8bcf26b20b4c7b4928f14c101b62138c00809b007401183ad00da0b54026406d800a160c2c085db07fa01da026c0050b0616042ed866d0a9200740118c0d07d201345658c01084e024c24287e7003a00142c185810bb601345658023181a0fa401c805922962a748d280b1169e2cd409e9281179e4d641698bbd03aa2e3a02cc01d181a058c011404d803a00e40aa938716322d3c09c801d243e303401c8155163203ec01190e304220fa43368bcf184608dc5d68071171e074c13c4039803a00e40c6804d007200142c18581003a421c02c8c1700da1dca02cc0052631013607e8039803a15d2019c0050b0616042ed801d0152305a00ec04d00b20074019816100723e1a019c04d003a181c396800508ae00ca02dc0052619013600e804c80b3007400286070e5a1d0a026c6070bfe1a0c303872d0067001402c401d803a15bc0198075009a181c2ff8005268219f490b85810b06026402d40758066007404d80748153407c2e3409b800a4d042b786070bfe19f400284310b02160c0b68099163e47245bd40758066013630385ff0d0600142c185810bb61b9c218816c80670074303872d0bfe1a74019871f009a00149a0867d021d013601986070e5a17fc34180050bfe1a7438f82ea80670074303872d000a1a9c35485ff0d3a00cc90b809b10a61a0c0ed852905d500ce00286070d5217fc0198c2304624d04294867d05220df2019c6070e5a17fc34180050b0616042ed86e70ade00cc89887b9140a013439582ea8067181c2ff86830e5a00ca026ca51015211640664033800a0584175401d803a0584294857700664b0c01cc005006201dc2ee4033800a008c30385810bfe160c34185db0dce059200ec6a70b0616142bb80b7003a0414019803923ea120c3dc854a80730f74082860f0c22454c02640338072007405b84310aee008c1d686070c1e1a9c35485ff0b06161c2c285310a06047c8fa848301e61ee48c283d521fa00cc33e87f900ea0b741ac40398aee007408280b701864b0c01c40c3816e10c42bb860f0d4e14c4281811f018500762bb801d234a02dc35384310c1e03fa00ec0b7086215dc2a4860f0d4e14c4281811f018603cc00e84310c0e1cb445a800500460eb45538bcb178e2af45e88b2713ee243407a84af0e6a19fa079c6a9174247440528f6505b1030e354837906ee030c052929d1eca0b6a061c6110bfe06cc07940b7816e05bc2bb40b7818615dc05086070e5a22d405b91bd000a1aa47b282d901e63dcc0c340b78aee1e7405b40c38aee02840998b03018505be082882a826702840859359062e08c407940c3814202dc4bd8f6501e502de35384c10c0e1cb445a860f0d52160c2c28503018602dc3dc83db0ab21e3c002859d14e101d6218800500460eb42c08583157a01d45ea819d14bd043e00282ea807303cc165803881e7001430385810bfe160c34185db0dce478203fc35f0ad101d60118b810b162f52029c023075a0b52005c4d5001500e630885ff10b213b2002c039000a05aa01cc053000a008c1d685ff00ea00e4005921700fe0b543928f2b026501fe02980050072002c03a92170d26043c069807f0d3a1bec0b7884b0a5d00e603a8053007203cc90b869282672ec4231813281e71a7403a807f26b21bea04dc10f014608c418b407580460eb403f8b9100a6001436e86a70c2217fc2c1858500ea002c26b84d90d76139c188801d098e0f543dc91a9013644c455f824704f608440e48f71243207a40798abb04e62c8c7c7407580a600143038425007212e43f7807481d70cfc0c840a996ee2da458e403980a60014303872d007222d203fc053000a1bdc1fe80a9021e138402980050d4e1aa42ff869d0a26) (ReplayFast.packedGroup 6 0x4b1c1538256825715bc02840f38ade014426e84d50c6219f432e898d225a0f3493180f301a61eb405440f3931a44b426a852324c618c433e865d029615bc26d84dd0d0a063c0c2907d240e03cc131812b0eca11fa0c7c14b028904ae26d84dd09aa1a14318867d0cba0814291926306ae07b437a827b268a45440c78013002e0e8c0d981a106460df4153812a83430c7c162812b825616ea0c7c27b031e0f0c0d082c90522127406085ba834306841918015093a086a124c6850c6219f432e8577040b289480c42019fea13f20f5c4d50011072e5f983dc83930dbc796823c837f1aac350870f0e5a1cc49b385fd04fa01c20dbd0530a52210436285f725ae1a1432b923d07f6004c2f0802b00bd06be317870d20a63cb429488410d8a0d642fb41a78d8a414a0cbc1af0bd906461978aa6831b2a9c2ca40bd817a23d20bec1a700220192099c205040104be7e0818c824b1c2c1324121a346119c3308a9081ef014438a818d1f820336028871502a902f605e88d6811b1c4c18c808c81873f9c86a408d854e1b0c3d680cd0f220f74208819680a301442bb84d50186002404640c380a222ba05ec54311c1023638a818680a315dc26e80510b9a02345738685036e136c80988510cae3f5452a80c2811b0144594815b0b9a15dc26a84db09ba2b9c3428633167e0a0485a81bf10a211c202dc65b1709014602885771f82137426d84d506ae1c5413d805b0a62107c318827f0e660fd40a5805d04c630bc03682a7011a174452a84f10f5a1834862833906a1023638a826300da19b406683391fba2a648a68e7319e63b946b38e3f1dba023407b83810392072c0e08e8480db049c1bc8aa71bf2359c0978e3e80bb0d5c13d86850e1610cc2ec86f10dee457c1ee8305072e0a9c06681db218a16a41a8806d06f9016e2bb84dd06ae014426d84d50a46017414080bd054e016c061845120c213c2066c2a70d860c6453183dd0605030e131871502c2030a05ec4dd09b6098c26a842326062a4422888210e2a2a9c061405d86ae3f042648685086616cc2ec86f10dee0f7402e8305072e076c24388a1135a22aa02ec6850dee10cc02e838921a9017642f828b0e2a108c5538a9117f2030a028c57709ba136c26a871500ba0a04131805112fa400c02dc82121360f5c938816c80a315dc26e84db00ba098c02d80bd00a21c54298863109aa3f0426e84db029608340668fd5025a43147d7927322a20f0c4b782c5251503361ab85d90cf61bc49a2827b030a0b54158812480a302f42bb84d507ea137426d805d04c60a047a6805b0a464acc8408117083a13dc066805081d3228c437888b115a22943e988b480a31c54162837d207a2a6417186fb0d820142066c5d10de2048205ec57709ba136c02e82811f820e6203cc3cb0039017602d85771f82137426d84d506ae1c54342870b051610cc37886f722be03a413d813300ba196c58b82b717f23f7c2549003069e01e47b38d8b019a0a843e88a990cde0b8c1c38621134e3d2c4b6405d89ba0d5c342827b09aa1bc4074915f0dee1764219828b0e163f041fa81210a6202f40a5888b02fa2bec0a282e300ba0cc20bec083182601740c24083a18a020a090c523256645b427b8121019a0eac8cb9268826715dc26e868522be3f040998b17056e01e41cc41338e2a04cc2988b0d108104ce2bb83570d0a10cc02d852302fa2aa45869245026505f61a384f703d104ce1aa80c38266228205ecbb302fa006400a849d03d1016e2bb84dd09b6135438a805b12fa2c5c801882108460f5a02dc5771f82137426d84d50e2a016c3188733017a098c38a8aa704da094a05ec63106ae1a1438584330dfe176437886f722be03a413d80bd00ba01b4120823f0b520ecc1bb40bd87260de4553824903460b8c02287c512d9016e2bb8fc109ba136c38a839500b609c4140826325b21c54553826d0a62108c02280bd26063b3a02dc57709ba3f041ca84d506ae09ec21986850dee17642d9870b0e2a3f041ab850503d6217c922804500b62f24061405b8a62108c37b8fc100b64dc41ef803d1691016e022853108461bdc02d81e9032213dc25b405b8d564a8c152900b007a016a0f5d16d0b661c541bc8aa7012a07ac0d186b50e2e213c7f582d7108a1c0c33740c38186123c22a8898891f1ad406184551192145443b446d9ec6300a232c5b51281118e6bd82c488af3d24164935082f31c3431a8178889708f4431432f86aa42b419744478c561c1c443886d0af616f432981f5105d08f61b7823c88830db48a6844086cb1cec458423da29a18f410190e7047a0d9401581e720e911067a48ac321b110c61d6818126a1107627c8faf083910962cd84ad0ce5108e97e816c8833151c45242c38d861bf4161831085af16ac4fc411d823a2272002c00505ad011e002804687fb001436343f1800a194218fc005063d0fa600283f0845300141144219800a08621a0c00506810f9e002937a8107001404143e5800a16e21eec005244503a600280e887b700144ed43b3800a275a1cdc00513e90bde00282f6870b00144e4437b800a1ec2113c005044d0dd600289d486cf0014480435f800a0f921acc0050be10cce002848e862300148bc42eb800a282205ac00501690b76002883485b300149be42d5800a49ba168c0051f950b36002929e858b)) (q (ReplayFast.packedGroup 6 0x466c1fb8039074e0f5424b8417070506fe07d83ed0f2905de0bb822b0d1d068e05b8300834302bc48e418f9082195c342800523ce063c9698576831f00143a48840831b432c81b811706aa25aa0b9c48b0a1a277204cc0990aae2c120acc73b115d05260f58576828b102c1b34143a1d22a742bb41398a7222a2068c8a302c64c02018cbbf06be034c06884c30062410a096c6690d21049620b830e81332c142a98098821729d445a41079eee077c12140f3914222ac49588a681d718bc7e7800b05864032074c63b07ce1202023c00f008d0266311809881bb197409240cd82921232059d2ff20f102b6361900b036502a62da81e281473bb4746824b1d69026e35e93068133122c20287f4812b195c0d7408985e6130203ac6bf0e620dec1938347037d008e011834080c71afc038800b092612fc791806321ed01be313808880bf02e483d405d84f20c1a026c3ed228d00fe2228bf8807712bc06e4035895e15442674029943e239200fc51b2125006623b8e6e80271354009870113be0444961868480272ccc7e084d5000a16cc2e685d90bae007c0148413220a124c01d83c91e460f5458380b90026006428285250aee48cc9b68123020a41ec16281db25860a9c35786f319ba4c7417f8fe7047622fc54c80950e2e213c7f589f10fd227e2014c01f000a27b400f80051666175c1e385cd09aa0d5c01a803f0d7e1a342bb810f10663d940fe809d0052300c25e89e9008b15140364035800a3f0400f89f88067233c04c88ee803f001459985cd0bae0f1c01a8033008a3f3c4c5850509aa15dc0af86bf0bb21a34419870b03fa0d5c02f90a70052121c3558c03092e495425e8f65013a0d5400f835310fa1754449401f880a045c09384f5047a20443c181590272015400f83b7122d011601a803f800a14c45834035800a2ccc2eb85d90b9a16cc7e084d506ae104c88284931e46045c05c803b07aa004c00c92a1024614142928577177e118c0af810524be4e1c83d81a507ca4b0c66e82a70de61c2c20682ff1fce4dc401f89170eaa207c4028781109a00d40ab80b30192241201fc331007e050c02a845503ae265a01fc3310b9e100402a842d088d00ee88289df2136041404e915e8067135400280330d7e17e2019c0051666175c1e385d90b9a13541ab86fd0ae200a424a89df14d600cc298809d03fa0f544fe801f076e237a014c4d50366130408382f305d5003e318840b0cb63f7c01f82292331001601d8577005200ec002800f0bae17641e6835704fe017a014cfc1005200141e6863106ae01bc291843b04ea4a6c022812705ba03a2022c005007601bc2918fc106ae15dc8708029014209d421d929b0296003c2eb83cd24c620ac0888171016e01140e88f9f20d2026c9c5839920d60632022c35704ea217c026938b07320174022846880df00ec2b8404d8cf608a201dc029001e17642eb84dd000a1bc426a8fc1079a498c9238c4310823f7c32e8575019a02a2014c005001e175c2ec83cd06ae00a401d8fc10aee09fc026805f98060dd408280e520862cc202ec34d016e04448e0404d86ae09fc1e680e880773f0432e8841050600a4007857700760e74082915e8077003c2e885f721064ab401485770cba210414182470a4600142eb85d90dba0f343189263083e0d5c336854907b2052c05692c31eca4384076810b006a00ec1bc837d04120b745f4826b086e0cfc0cc8b6b066a017463e8c971966317c65f8c4b039e0b9c026405d806e01741f684850fc629dc036806e80bb361c09b8e1080773ba42128ca11dca33cc043867e806b0d540d183308053003c2e885f70a460f341ab84d50de215bc1af8fc108f6063c0a5802781060612002cfc1000a003c2eb85d90ba20f343188357004e17042bb802909aa1bc437b835f008e17dc1ee85230e66052c182818520fa0512013cfc1000a003c2eb85d90ba20f341ab80270a4615bc13f90a707e2017401a831d006604141ff80b709820f640a5803b04ae47ec00c923d01e500ee420803b0cba48f400c931c80bb0d5c013856f214e0fc413f85231f82001400785d1079a18c493180a510821c2c01d865d1f1648f42d49203097e005c00c8faf047e052c8c4840d06fa01d45538670804f001400785d70ba218c40134005800a15d40079263000a17642e0857709aa00a405188410cb219741e6852300b9001600785d70bb217441e6926306ae028402f800510823f7c145865913222b140198035063a05c41f88105016e0c041ff931d039a006455680eb247a2fbc281814b01e7228c036c01f16f2127c684405f81420d5c84181d0800b003c2eb85d914d6003c33d83570de200142b8400f888a003c2f992630d0a017c09687ad02e6028c318867d0cba183489680f30d4201b4144925b24ce0c6c1a8839680db1a14222800f0be6028c142806c825b017c3428445001e17cc0518631088619f432e81a124fa04b40f38285158a1c04088903c83cf49fc1e1801324610686051822e825b1a14222800f0be6028c36180f38df2180437d406d958a15c202fc685001e15e426e84db04c611142f986310886028c56281e724fa0f0c0099198801f1a140078249050e1c047b28576801f15bc26d84dd09aa148c318867d0d0a263489683cd24c603cc051814b04c6203c939831700be01b4008800f025a) (ReplayFast.packedGroup 6 0x107c96983c716de22aa049c0ef0e1a2a74049402f8e1a057c017809386be019a017c02f02be066c2b68575115100be0af802f00cf15cc167402f805a18f438e86af12fe107c826802f1152168428c911d203622ac04c88a6805f057c2ba402d883e03bc015815f005e459437480cf005a024c589402f805e03bc43186a510f900be20f802b02be03bc826870d00ce034c5cc816521d200bc32181a9016a1afc28e86ed0dd6261c43586a311d9019e07791ea805b41344c5862f00cd00ae28e802b00aa218a015c41f01de00ac080802d18da033c33c8e54805b438c9628c8d0cf232da015d04d083e262c317806718da492c826898b0c5e00ac0778a9d187e06a463b81670222044c64a8cbd0dd60ae44c3402b805a00ac052874a80cf4b6403393690d0a00b401586748203107c077904d020203bc82689851236062c51a41018202438c92581a918ed0406636817d1c3503be07786c30e3a18bc45740f986ba218a077c0ef264a0d541b6861914a64134450886302c6015407c89c3137e14742c792df100e084a07cc35d114d03be30c88a114a6218c992836d0d861c743018f550c32413495083c50da218bc1aa8a530e1a040407c80ef020a28ec4d8851d076e2a047754105914a224c0fb84891156163444541018a3a0d9451d8a4b143211bc39740f98e1a0e541cb829f06321eb4853835f208e094434c93130bbd03c617883e9243503be853835f054503b624c83aa81d7004c07540e5823e284a06dc10109a503667da856281af4c9c10040bb8e2619da04bc5f50b6d0056155801501721572034c40b038d01660348058810f23c439c88f2809b10e405d403b956215c200bc13f06c1000e44f803b00050006000801704ea1c4c388816280771cdc156401780022d4413a400180024e0400b40358cf20aa200bc0170002050401a82cb1bde0b4c6ea81d516a22efc026803b010d013600b804d0002050401a82cb1bde0b4c6ea8dcf177e363407882e105ca37f412f809700220054858807a812f005c7048dcf18ba096482881351c2a0ad410b83ef239d013600b8001028200d41658def05a637545a88bbf009a021e1af8e0e809b36346ec82e703aa00ee6e78d8d01e23824709804d007500d6000801721d2384c6e78e0f0aaa15cc4544017802e035c0a9809700022efc2808087006a0b7a06bc001002e0abc1af4097802e15d2026c3ed0eee1dc43b0804d012e31b205dce87087236e41738ec4810f31240988d9680d7002c37e40218e2209ca00bd3810001000e08e88e280032554147809d0002000c0358017085e00845fe406b9a2e04dc6244021851e059c089864907da05ac2a48f65027603b417082e5015e0b9c25781a103e6036436e830d0ee20c2c0b1914725123ecc63d8fb91919005e000828f013a2c0c0b38f6502d6044c09d85490c921bac03581371892005c65892871002166200bc28f013a005c0f98b03000201ac09b8c49159a2a847b2813b02ce044c32486eb01da492c01092e103b20c543da87710a5612bc4aa406b851e02740b380ed1606000468b80af01ae000461f813d06c20a3c04e801703e62c0c68b8b1b1eca04ec0b381130c921bac0b5854901da492c3bc877b0f761f242cc84e500424b840ec8314804343b4113825a802f0a3c04e816706fe0a3c0828111022604ec32486eb1116068c4584001851e02740b3828f02d603b414781051b1a349462e80010156021c06d877b0f92044c32481110276053c1b08021002e01aa043c28f0226192408281d71b19005e01781d9039e07540ee8de91bb2375470a8421002d00862a4802109a501ae076828f020a36346928c5d000202ac089864920460fb47044017845a0b1c95a8f9f26c61da2000c0c5009e04dc0728000800702745814001818a013c147813703c2000c00081c11b1a079c0778137018a013c00082e103c2021c3b6877514e6005c0eb8648802f0314027828f029e0d8409b8bfd1eca029419492e10dee078c99c8e14800304dc02780c502760a3c0018001160636341738dd903c200dc04382e12496059c0898649002e1db40358247038a417c1cc4017826e0b9c6ec808705c2013c062877524ea29cc53d81be8003013c062813b01f20a3c0a783610006078401b808705c204dc05280bb25c22ff42a481e303ca3764000824d21c22874255876d002e1d7c32483e1097613920f2c0c5009e04dc0a7836105c2078c5fe80f903c2021c0f6876d14ee1d7c43081e525120f8470a8d8d0c92139425d8f6683db013c0f081e7a44e128c70941e581f2021c1708137009e03143ba875f10c229cc1f081bf83ca385205dc04f018a079a001c0c5009e078405d804f018a07cc170814f06c20a3c09b811102ce013c14780a50cd64b845fe82b30592093c6ea81d3042e000c13b40bb809e03140f981e1051e04ec0df80a525c22ff433c80ba837f0314027828f026e04ec1728b031b190396147809d05c2492c0b38f65020a04ec6c682e705ca37640f9825f10b9005e062804f051e4b4c07d8137020a070407292c30276005c5fe92e103b212cc0df8e150ece127c5b283bf223e107c1128dd483cf05ac14741e589ca12ac7b341e3851e07640e9813b104e37520ebc4af1c2507461f88baa839b415457b8f1d223246742d641c185ee00ac7b2403982ea07940e086ab034a)))) (q (q (q (ReplayFast.packedGroup 6 0x61a028c04502d64a4405086dd25a6117c0cc867900a2432c0c382a70e26141435f926323160d04860839b0b8613cc2438ffb10161fcc03b8caf1882127c65f4077884e01544ee890280a312ac2a482ad1a4e384462f80fb0cfe107c21391771c0501160b592910142152412e845f16d6066433c8045055a349c5aa8e1118be053c1f680371bf20ddc1b986bf24c608441c287e51b1e109c701839f1c0e12c446b40458cf2028438990cb054e061c35f926323161be41cd85c309e605e408188ea804300540b3809d25a6492c52d809906564b0c02281d11efa0384010870d0e261824309870f069608d4235814b17a501160b580a125a625540118017054e0d3417a8045041e2aa40b684ff09fa035c457837d0c16106c24d801b0d1205fc047404582d625540118017217225540508571048a135404780bc80470434390881712fe15c4428800b0295005e1bb8235002d0056925832b013e008c02892d314b64b0c022801480a3002c37a8082808b3ebc0b580a306860d1458a92d30ae20efc1e18529087a1b04278837d047e2aac37c401580464a5404f816b24960cac051833f068a032c96181670142026404e92d314b6057c0289291008a14a430a915106fa0f6c31f85d3002a172c0d240458a0a0cfc3989295068a0d5458a81170a621afc11e834101221c6c37c83a9036a4aec33086630b4e16940228077016a1df440392df014a258205ac157019224e2052c7ed0b9d01de47d895d12763d2c4b34045916a01142e186b70192220a022c0450b9d01462b8800b0dea021a011c09f2586492c195809925a6296c0b3809d02d6028406580a3068a0d0c19f80230e62061a015c39100ed008e0b5873125a6057c35f918b0682498c292802305a20b6424c805112fe41340158ff310a213cc4f589e9155a00cc22d40a3824e02d41bb409f81324b0c925832b25a6296c05180a5024e032c58a816b014222bc04f80f1048a13dc2b840b58a4a0202052c0992586492c19592d314b6059c04e80a3019605ac050903707160294122808b115e061c3c68f4924c617f430183c708d602d4431836310f902d649180b5173a114c2e740b599ce19e467640a58196027c0b580a1115d028e0b580a10e62028c35f8186814705ac39880a301421be49488721030d028e05082450ae21bcc39880a3024e0bb40c340a3962a0ac48be81db09ee446a050c03f048a1a1204fc9e71406053c2624099a4960c8a01ac655087e00d434540938ae205aa046c4d504b9022e045820326e202ec0c340338a8e00ca045c8090e59021e09390c503b501f6319885f020d01ee45588b308aa2282033ca81111500fe2bb8013007e3d94052809d078100fe2bb811102ce15dc052809d002600147e08685086617348a08067007e228c8b6806c80cf45b40198419114500ce01988c0807f0d5c087403b89b6137413180130aea00ec01f405b800a14144c585c480a34c0c2b84047804e1374043804700a23f0401384dd00261a142ba828b22be13fc04e83c10295014600986850de2020c02884dd02ce02740138bf70d0a1734009923b000a262c41080598b8a013606688a2808f009c03d8059008e15d426e8b1700b640cc009920709b6098c3198adf07b23f04013898b000a4e1c950868505161c2c9bb9303246a13ec0ef83910d560c0c45f83990a3e013405180cd127d011e013804700ce014202cc07d004e137402c8087a58615d202cc4dd22be0d5c13d80130de2072c2e8800522da17642e69235010e01ec013898b051615d427f9387013a0e44314837906fa2f9445f808d0856147c7468d0b00b23bb2043c07b004e136c26e82810d0a457c399828b131615d427f809d17ca469a03dc4db09ba01ec04382810d0a136c26e82810cba48940028027131611841ab80130de248d42e685d9010609ec00080dd1ef20de41be8f2105b5021e03d8027131613741ab801300fa1bc491a85d1010609ec7e0837906fa0a8404682db073205dc609407d89ba1a14961805080f7009c26d84dd06ae004c13186850de2020c13d814700cf1dac4aa405b8cba100c8f1915e80a315d4013c0131f820144292805b0296009a02dc05100b607f2013c0510a4a3f3c35f856f06ae0014009802708661a1404184dd04f6061402785b301e5009e02884dd09b614947e786bf0ade0014009826325b20d5c13d802680b701445a0862f09b61374009805b03de137a01fc685088a00fc140929b013e42d403d8b2916f901462b780511165011e1ab835e808318c402340299f9e002c656898b0d7e18bc386802904664ab2014c65b0a5a4d8420a8f29079e06d41fe82b102660dca00ec5491f8205a4020808702b60f2401484cb003a1b5445a40618daa11742b0807880831b641e5854902d2132c00e8028805f143417d402d805a18f4391807d046e08c43868275012600bc108841f209a14740208d3519c638bc70d80c70192022c0e980611c9a4d4c0334061876e0ed40c940418a3a00b431e872300fa024c1b7841f01de41349c380a125a601841e380410ea2058c7008a231a4901f6016863d005e1c8c1b78099083e413497e83c500fa05ac1b5407d80fa00bc20f802d0c7a4134391836f01324bf41e2836a80fb00b431e871d0d3e1c8c1b78099024e01f492592d323f215c427d9007057502668268093051e) (ReplayFast.packedGroup 6 0x22a420785271e2214ec24084fb1146030433280e8800b008c00288b5001e22cc382905f115a005c445838f0e6244f44378fc106fe224c457861b12b607ac853887d052e42bc1ad87c10a16026c45392971149005e170936720be22b436d88a30c9a15f445986b50e0a0e344378fc1115e186c4ad81eb0aee15c42828523114e4b4c24584090dde21f436181710df216cc00b81972056218a011c0051e2a22d2002c005001f1c3493185291162069c4558035115e1b8c82985f70d3e1b0c007887d006e22d40118033114e00e4449836f012a00c443181b70a1a3f740e140398d960cb201bc659035d00d60d39263006a22d48298f2d0d860d5443e86df114e122c38488ab0af622c435890110e62417c437837f115a1194366888b0b6244f44494035a4c60d92019c529209a498c07a80230e4e097445886b10a52229c39d88af20a617dc361887d001e228c204802e801f1c340074023a52e001401988a30046014a002c72702de00140aa4023a52e008a019c8a50a8e122493188b101ea056493188b120a61b1445587fd012a22b2015c8a30c5e3f0445a802b13163f3c35f8b410a4a149c45688a911421b4c29f8033114a01c407583110016018c1a180bf00ba40d2019c489107e0f2c26587de80573f0445a88b12706228439e88a9004b14940164023882a1c442918637231e3fdc7eb895108924a8401e80c1077a09bc1dd83a5040e46a2010c1871166055425585d108a200144be801b075a415445088a30992056c456906f0fe215fa00dc03f0e0100661aa8bc915f602c200ac16702d6000c00a801909aa002489940198dfa1c0436080179f82417c95d401581a6005c00a8167013a0214969924b14b6000c9618019004242ac00d402182d61c0405b86dd0a9200ac0118021004a00cc01a8ec31b52355c25780ab0bd500d601281d903aa073c6738e9b1a8e36746408e611cf2273c0ba92411d2500ce74b81d91d7d008e35c83f31d7d00860b580b700561c64380802100460fb41f18ed91ece1a02015c16b00be43848358013072a00d2011c6dd0a921c649298425039a248c2578d13093e36ba010c16b0e0215247708e971dd233bc34b867908b2017c78f8a850e323b6c88c869480370cc40458234803305ac00b85710006005c603870125864b4c0b5924b02ce296c00a90ab06ee0df41aa86fd0d8200641cc801b0406174c7fb820d15b9006e38085b300f500661bb837d040602740a6885f1fce4aec7b184210ba60aec07f4017802a059c04e808525a6492c52d816b00064b0c94880d3003200841ca83990e260824011837d008e3f9c19d88af011e07a400b84ff2542126c305841b057609940ba801a80470e64123839501160cc40a880231d3233c464f8ee303b200dc33c8a948047016c0c34021803205ac94880210162061c336805b0dc9008600c816b09aa4a4436e92d306960ddc1be80470042008c01592b3002d00ae5fb8343005604841e980588057431405e81e90851008e0d88069059a052a010c20302d64a442a492d312aa116c3148bf703b2008420f81b1089a174c16683c3223e179c2c484291e2613bc7854021877e00aa00cc16b09aa4a4496986bf24c60fe482693630e4202044bf802d231617f4302885113d627a400c8bf7067e0f4c133803309e6116a00cc02312a900560b3809d25a6492c52d816b00064b0c00a870d0d7e498c34683f10dfa0e1494893630e42020401690d50712462c279833f0046117a00ac0d302ce027404292d32496296c00192c3002a2c540108039252214c405b8701180e0ee427c84f100324aec02280e70172169425082ff1fce01240918a07072d01261a4808b0c81011638080b707fe0c0498984a103760e5c07680d8803302dc58a8c0709e20ee4380816b05c21b7492592d30026173484d848307b20ffc022807d1f120cc421289eb003224b4024806c8033006410a80550d66324c3de8c38809303f4498403982d64b0c0b392d3002a027404984d517ee00e409083d3030e016c02640458186028a01cc0870de21a140c3402182d600140c34015a5a6492c52d816b00064b0c00a802125221bf43608531031e061a010c16b002f25540468570802b005400b8f81054e2aa41be871102da13fc27e860308361a7c24d8385003605ec1814015a522301c281828b030d000e96192d302d6492c0b3832b0132296c050801500424a445cc80390006205c0c34039a5a60e3c39890b90e5a3c54086905f038217f43068377046a300c1ec82410caa1094072400382d64a44050809d010a011402880490072000c03b938d1905000e1bb82350006377201cc085013a012402284ab02d64a4405086dd0a9200e420f852906ee08d43458697000619e433f80fb1a3d00e62989291013a011402e808500920144071816b01424b4c38686bf218201dc1cd809f00710176355808880731afc38681b3007201740ca8467116a21cc2a288748073430435f870d05f249dc250919d00724d4204fc6bf04c206f40dc82f918064aec092809080ef1afc04e92d303820bd41cb80770e3e0dcc096846c80ef17f41b8404980a20114255816b2522028417085490e26432c15380770d7e498c8c590c11c8e0e6c1a981c10eb207c40538ea30092346c6f3849f1bc1012622c90fb0aca1db40248775015e037a03bc16b0142)) (q (ReplayFast.packedGroup 6 0x3643180051142002445986270d6a171444987ab00fe213c14d888b071e422430f886e800300144508405001222cc31387050b8a22d4000886f0ca60034449810b03f200444318aa7204e10d47dd4011800a00242e288b3001a224c000886f1142189c085835b10fa061c0048b2f02a9003e0048154801b22d400288a1001222cc35a800d0a1e229439a88b10017004c0c34001916a0014450840509d600244598627048e14c40058713031a222c000800d833a02c2000c6d70916001445080091166189c35a87050b8a143c037801f0eba229408b811b0232213c42688490a12228c0008feb053a0ebc3a6800d0eda1f5403981ad15e23404377883907a221f414988ad0d8609e42d182e919a1002e0048bc9001222cc45a80051142189c3ae88a3003e213442786b50a1e2294037840509161c14449800b115a0f4427185af04d1002e2be864b0da60c8440d4009800a228400488a90016003c402801111561d542d990c1116228fc81788af115a18bc4164011802e45bc00488a90016005c01188b10d62003c3d78015114e122c00888110f061fcc00288a10a3a21f406484a5099215dc0af8f49047a0d5414c886280471a3426a916f0aee000e0888002802f004440386c50c6a002c00488a9000a228428e8893002e229c245802311621a3426a8597057a45dc22b887c80470024454800b002e058c4538893000a228435880231f821cc480888af06fe377c43740238016224c06a888b001222a400b88a70916058c008880d0f4618d43868005114222d43658f49066e0d5443e82192146125443185370d91005e36286350e1a005a008c6c50c6a002c00488a90e1a0014450801111264c5445380178a4a124c7c0842312fe3d54134804b0665004600787af001600244548015114e072400840158d8a18d429282d922de25fc8d5888b10fa0c2c1aa8056802300144508863001e1ebc3f9800b0956002428e848b0252045c08d811921b221f435e80c902e60d8c0c184a5075a0ed41d7874f26a2200c0c080db0581003e005800911520014450851d0efe1e843ec880b002a22ac31a86c5001e229c24581fb02523d24449811706aa0dbc1b6886310fa050c02a8511031203240ae83ad02be4d448ca80910aee277c0c080111f2e0874032847c802b202c3ec80091152001445083b7005a1494453848b03f606242258892801f1b1431a80091152002c3ec870d000a228429284930f323e044bf8f55254246ac9b188a300960ccc45785e3001e09a2005c0091152001445080250015003e1b788628017002c45886b101ea001445088a7080a0054418904b005e3e6440688ab10fa0eb43d1863520f24d4443181810d0e003a00ac8a7114a09742a086e0801f06442a68892801700244548005114200b429288a70d7e229400584c90aee1bf4086803f022222d412e88af002a191436a82ef26d6429c2208066801700244548005114200b429286bf001615dc37e810d24964b4c535803f04ba3acc45786791e11002e00488a9000a22840168525114e1afc45284890a3a1c34013856f06be22bc0a4861d116a097436a879f2096202c45587fb1e9212d404183c9030a013c90f885508ce11cc4514009800a22842a480170016229426580051142003c457873f116a00248b986e0801f002c45284cb0a9200ac7e088b50a7a1d4c32d862f114a122400288a114aa2cf44559361076e26b477c85b3022a3f42005c00f001600ac249910d0c5e1c3432d82d51f8222d42a4802300521dba011c2c5084602b2007c549000a005c450400b8a9205ac00288a1115e11e4005887d0192038400740178a5a00b2007cd330ab63602005c8af0eb615242f280750d86001445088a70a5a4aac9b18a53112603e44574005800a22a4005800f002e22d4011863b0a4e26d42fd851710fa03249b78d890a7a2292011c017116a001412a4017800a005c7e0801d946222ba00bc005001e3c5445188a92722149c8c388a501ea0a3429d85171e21003e0058005001e005c00e86e1000a002c0078017003a22a401188b30e8a44ca011c8a7000a22a49a7880b0f5e1fcc40684090016003c00b801d0e121afc8c5838d0f521104431886f06aa01ac43e862506121af40648173115610c4160401d914e22a445a8139003a228c9a784090eae0afc1bf873911663dec0b580e110fa1af4064802f0ad634da00ec8b51152087c31d81450ace04244574017800a22c400b89931169005e45488b10e8e44ca007c0051152002c007875b115e042400b88a30816199451887130c761ea4398833d0369005e45488a50996229c23a873f08ba422445a400f800a22a445284cb114e002c0078017114600747e08b41116a018445640178c6205142b38312801f001400588b1001e228c389827e801f229436788a9114e132c2838079115a1cf482f88b48017003c4578fc1002e22d400788af0c62001445487390e7a22cc458878d1316002c293816b02c6049c45383eb0272384200bc8b5001e22bc00288a9114a132c39c873d116622c4386898b1682149c4568041114e0184451400f800a04240028a31000a22a40218005001e4e440b188a9114e141c44986bf0f523c542ea83551146034443e80970c8e1024406936b064a218a007ca311152229426580090a2e003c4538163024e14d4708400f8e1e) (ReplayFast.packedGroup 4 0x4eb2005c009025e0552003c0030d8622a400488b30d6a00142e288a120560a8443181612132213c42687db0f463fac3f980071162002c43781f5275a088c11088af0302074c31682392286493c1d888ad075a16cc2be864f09a2167c2038f2680171b0c81582a1000e00241c68154800f001400485c511661ad44319099109e1e8c0b08001114e2284188800b000e21ba005c1f5275a088c17e88ae800f0e344528009116622d40108547114625f40d540039152001c001887d001222cc35a80050b8a228482780c9109a1fcc00588a5094e0eb422881868017002400540079152003c001c00911661cb432c88af0e8222c436081eb0dfa15c400180f6800300043968005114200244598015003e0d54008886f001a18e4000848b0c1a197c32c88ad115e256c00381eb14ae16cc00b819f1f42458a00bc355001222cc35a870510fa08d44a090bb11150056008886f001a000400288a1080a122c00488b30c4e1ad438285c5109e213442487db100e4afc08b80170cca197c32c88a3115a22bc2be8ab7219e0eb444990792172005443e40178e5a000200ad08b111500468088000801b0004431800d03ee07d4449838d10dd0036000800d06fe1cc2006c001001a0e340008863001222cc4378369000a228400488b30c4e007c427861f2111))) (q (q (ReplayFast.packedGroup 3 0xe09593531df5000645480090006001c005800d001e000445180119e2a061a000c00b001e000445387110012001400881ff0742199c0c34011801e22bc32380051142100444980091166189c35a87050b8a218c55381f70f56213c4248407263e3ce499f88ad06fe44d43988066801f18b432e8ff8801b22a400180071126002c00488b30d6a00142e2886f001e218c00687ab1d92004c4be8849116a042c4528f3f1145003e0058001114e1c4400488b30d6a1c14002859120f2423405988ad073e16cc10c84131116229414d848904150036457886f000e224c00488b30d6a00142e288a110c62a9c3d5884f0f46) (ReplayFast.packedGroup 2 0x132440f803f0fee129c06280188007002445988a9000e000c451801b0d0a04ac01d40039152001c00988a5001622d42a3844f000a228400088ab076e00242e288b3000600fc00d83b90bae17341ec881d1159002e7e08007800a228400088ab0012171445780071146100423980a92112061a003c0090021)) (q (ReplayFast.packedGroup 1 0x1524004801c80030024459800111621d044578fc102a9000600288a1000222ac1db88a9001222cc35a85c5000e004c4528489000616cc2af807b0eaa) (ReplayFast.packedGroup 0 0x18fc10002002414a40038002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26570 : (runProg 6 (evenMask 217) (s26570,get4 s26570 0) p26570).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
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
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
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
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h32 h64 h78 h79 h96 h104 h106 h111 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u2 := (R (R (R (R Z4069 u15 15) u32 32) u79 79) u96 96)
  have u66 := (R (R (R (R Z4070 u15 15) u32 32) u79 79) u96 96)
  have u3 := (R (R (R (R Z4071 u15 15) u32 32) u79 79) u96 96)
  have u67 := (R (R (R (R Z4072 u15 15) u32 32) u79 79) u96 96)
  have u42 := (R (R (R (R (R Z4981 u15 15) u32 32) u79 79) u96 96) u106 106)
  have good : Claims4 f s26570 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3727,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1056 117),(R (R Z5602 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1874 53),(R Z6658 u104 104),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2739 117),Z7373,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R Z332 u67 67) u79 79),(R (R Z4941 u15 15) u79 79),(R (R Z332 u67 67) u79 79),(R (R Z332 u67 67) u79 79)⟩,⟨Z1215,Z5789,Z1215,Z1215⟩,⟨Z2054,Z6819,Z2054,Z2054⟩,⟨(R Z2908 u104 104),Z7588,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u4 Z566 4),Z5080,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1390 u123 123),Z6114,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2346,Z7018,Z2346,Z2346⟩,⟨(R (R Z3103 u123 123) u128 128),(R Z7821 u104 104),(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨Z864,(R (R Z5346 u32 32) u96 96),Z864,Z864⟩,⟨Z1564,Z6362,Z1564,Z1564⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7160 u104 104) u111 111),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3456⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3786,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1100,(R (R Z5628 u32 32) u96 96),Z1100,Z1100⟩,⟨Z1925,Z6718,Z1925,Z1925⟩,⟨(R u53 Z2758 53),(R Z7417 u104 104),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R (R Z4979 u15 15) u32 32) u79 79) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1268 121),Z5860,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u42 Z2154 42),(R Z6845 u111 111),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u121 Z2934 121),(R Z7661 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z645,(R (R Z5126 u32 32) u96 96),Z645,Z645⟩,⟨Z1436,Z6174,Z1436,Z1436⟩,⟨(R u14 Z2368 14),Z7059,(R u14 Z2368 14),(R u14 Z2368 14)⟩,(R Z3207 u128 128)⟩,⟨⟨(R Z911 u66 66),Z5429,(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R u65 Z1692 65),Z6442,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,(R Z7232 u104 104),Z2635,Z2635⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3859,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1126,(R (R Z5645 u32 32) u96 96),Z1126,Z1126⟩,⟨Z1970,(R Z6745 u111 111),Z1970,Z1970⟩,⟨Z2805,Z7451,Z2805,Z2805⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5001 u15 15) u79 79),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1314,Z5998,Z1314,Z1314⟩,⟨(R (R Z2238 u111 111) u123 123),(R Z6878 u111 111),(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨(R u121 Z2974 121),Z7693,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u14 Z662 14),(R (R Z5222 u32 32) u96 96),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨Z1478,Z6246,Z1478,Z1478⟩,⟨Z2412,Z7098,Z2412,Z2412⟩,(R u64 Z3275 64)⟩,⟨⟨(R Z966 u67 67),(R (R Z5514 u32 32) u96 96),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R Z1761 u66 66),Z6526,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2677,(R Z7278 u104 104),Z2677,Z2677⟩,Z3593⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),Z3888,(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨Z1176,Z5695,Z1176,Z1176⟩,⟨Z2016,Z6781,Z2016,Z2016⟩,⟨(R u117 Z2844 117),Z7502,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z523,(R (R Z5032 u15 15) u79 79),Z523,Z523⟩,⟨Z1341,Z6070,Z1341,Z1341⟩,⟨(R Z2290 u106 106),(R Z6940 u104 104),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u64 Z3058 64),(R Z7754 u104 104),(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R u14 Z771 14),Z5257,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u14 Z1510 14),Z6310,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u64 Z2468 64),(R Z7131 u104 104),(R u64 Z2468 64),(R u64 Z2468 64)⟩,Z3355⟩,⟨⟨(R u68 Z1002 68),Z5557,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1825 4),(R Z6606 u104 104),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2716,Z7335,Z2716,Z2716⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3735,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1064 117),(R (R Z5606 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1885 53),(R Z6666 u104 104),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2743 117),(R Z7384 u104 104),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4951 u15 15) u79 79),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1229 u96 96),Z5801,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z6823 u104 104),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u57 Z2914 57),(R Z7602 u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z5102 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1394,Z6134,Z1394,Z1394⟩,⟨(R u42 Z2353 42),(R Z7028 u111 111),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7834 u104 104) u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z879,(R (R Z5350 u32 32) u96 96),Z879,Z879⟩,⟨Z1590,Z6374,Z1590,Z1590⟩,⟨Z2560,(R Z7167 u111 111),Z2560,Z2560⟩,Z3471⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3801,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1105,(R (R Z5633 u32 32) u96 96),Z1105,Z1105⟩,⟨Z1939,(R Z6725 u104 104),Z1939,Z1939⟩,⟨(R u53 Z2762 53),Z7426,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z387,(R (R (R (R Z4984 u15 15) u32 32) u79 79) u96 96),Z387,Z387⟩,⟨(R u121 Z1276 121),Z5869,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u42 Z2162 42),(R Z6853 u111 111),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u121 Z2943 121),(R Z7667 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z5134,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R Z1445 u96 96),Z6196,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2388,Z7066,Z2388,Z2388⟩,(R u64 Z3221 64)⟩,⟨⟨(R Z916 u66 66),(R (R Z5438 u32 32) u96 96),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R u65 Z1703 65),(R Z6472 u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2649,Z7238,Z2649,Z2649⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3873,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1132,(R (R Z5650 u32 32) u96 96),Z1132,Z1132⟩,⟨(R Z1974 u104 104),Z6760,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u53 Z2810 53),Z7461,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u42 (R u14 Z459 14) 42),(R (R Z5006 u15 15) u79 79),(R u42 (R u14 Z459 14) 42),(R u42 (R u14 Z459 14) 42)⟩,⟨Z1325,Z6010,Z1325,Z1325⟩,⟨Z2242,Z6893,Z2242,Z2242⟩,⟨(R u121 Z2981 121),Z7708,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u14 Z666 14),(R (R Z5236 u32 32) u96 96),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1487,Z6266,Z1487,Z1487⟩,⟨Z2454,Z7109,Z2454,Z2454⟩,(R u64 Z3285 64)⟩,⟨⟨Z970,(R (R Z5518 u32 32) u96 96),Z970,Z970⟩,⟨Z1765,(R Z6548 u104 104),Z1765,Z1765⟩,⟨Z2693,Z7297,Z2693,Z2693⟩,Z3613⟩⟩,⟨⟨⟨Z281,(R (R Z4912 u15 15) u79 79),Z281,Z281⟩,⟨Z1180,Z5707,Z1180,Z1180⟩,⟨(R Z2026 u104 104),Z6785,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u117 Z2848 117),(R Z7516 u104 104),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z543 u67 67),(R (R Z5041 u15 15) u79 79),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1355,(R Z6078 u104 104),Z1355,Z1355⟩,⟨(R Z2294 u106 106),(R Z6976 u104 104),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u64 Z3070 64),(R Z7760 u111 111),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z5294,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u14 Z1520 14),Z6322,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2472,Z7135,Z2472,Z2472⟩,Z3382⟩,⟨⟨(R u68 Z1010 68),(R (R Z5587 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1833 4),(R Z6618 u111 111),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2723 53),Z7339,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3741,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1076,(R (R Z5619 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u117 Z1907 117),(R Z6680 u111 111),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2748 117),(R Z7389 u111 111),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4964 u15 15) u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1234 u96 96),Z5822,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u57 Z2095 57),Z6827,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2922 57),Z7643,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z5118 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1415 u32 32),(R Z6145 u104 104),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u14 Z2357 14),Z7042,(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7843 u111 111),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z888 u2 2),Z5386,(R Z888 u2 2),(R Z888 u2 2)⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z6390 u111 111),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2599,Z7190,Z2599,Z2599⟩,Z3491⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3823,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1116,(R (R Z5637 u32 32) u96 96),Z1116,Z1116⟩,⟨Z1948,Z6732,Z1948,Z1948⟩,⟨(R u117 Z2782 117),(R Z7431 u111 111),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z4988 u15 15) u32 32) u79 79) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1282,Z5962,Z1282,Z1282⟩,⟨Z2198,Z6865,Z2198,Z2198⟩,⟨(R u57 (R u42 Z2949 42) 57),(R Z7676 u104 104),(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R u14 Z654 14),Z5164,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1469,(R Z6212 u104 104),Z1469,Z1469⟩,⟨(R (R Z2399 u78 78) u106 106),Z7073,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,(R (R (R Z3260 u111 111) u123 123) u128 128)⟩,⟨⟨(R Z938 u3 3),(R (R Z5442 u32 32) u96 96),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1718,Z6486,Z1718,Z1718⟩,⟨(R Z2665 u123 123),Z7250,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3569⟩⟩,⟨⟨⟨(R u14 Z237 14),Z3878,(R u14 Z237 14),(R u14 Z237 14)⟩,⟨Z1146,Z5659,Z1146,Z1146⟩,⟨Z1978,Z6767,Z1978,Z1978⟩,⟨(R u53 Z2820 53),(R Z7468 u104 104),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R (R Z491 u66 66) u78 78) u106 106),(R (R Z5021 u15 15) u79 79),(R (R (R Z491 u66 66) u78 78) u106 106),(R (R (R Z491 u66 66) u78 78) u106 106)⟩,⟨Z1330,Z6022,Z1330,Z1330⟩,⟨(R u42 Z2258 42),Z6913,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u57 Z3003 57),Z7737,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u14 Z670 14),(R (R Z5241 u32 32) u96 96),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1498,Z6280,Z1498,Z1498⟩,⟨Z2459,Z7114,Z2459,Z2459⟩,Z3327⟩,⟨⟨(R u4 Z980 4),Z5525,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1808,(R Z6558 u111 111),Z1808,Z1808⟩,⟨Z2703,(R Z7304 u111 111),Z2703,Z2703⟩,Z3645⟩⟩,⟨⟨⟨(R (R Z306 u3 3) u15 15),(R (R Z4925 u15 15) u79 79),(R (R Z306 u3 3) u15 15),(R (R Z306 u3 3) u15 15)⟩,⟨Z1189,Z5723,Z1189,Z1189⟩,⟨Z2032,Z6791,Z2032,Z2032⟩,⟨(R u64 Z2874 64),Z7526,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z5049 u15 15) u79 79),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1368,Z6085,Z1368,Z1368⟩,⟨Z2318,Z6997,Z2318,Z2318⟩,⟨Z3092,(R Z7800 u111 111),Z3092,Z3092⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z5325,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1544,Z6330,Z1544,Z1544⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),Z7143,(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,Z3422⟩,⟨⟨(R u68 Z1016 68),(R (R Z5593 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1838 4),Z6634,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2728 53),Z7353,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3776,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1090,(R (R Z5624 u32 32) u96 96),Z1090,Z1090⟩,⟨(R u117 Z1914 117),(R Z6702 u111 111),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2753,(R Z7405 u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4973 u15 15) u79 79),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1244 57),Z5843,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2126 121),Z6839,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2929 57),Z7648,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u14 Z606 14),(R (R Z5122 u32 32) u96 96),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1424,Z6154,Z1424,Z1424⟩,⟨(R u14 Z2363 14),Z7053,(R u14 Z2363 14),(R u14 Z2363 14)⟩,Z3203⟩,⟨⟨Z901,Z5417,Z901,Z901⟩,⟨(R (R Z1604 u79 79) u96 96),Z6414,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2608,Z7217,Z2608,Z2608⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3837,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1122,(R (R Z5641 u32 32) u96 96),Z1122,Z1122⟩,⟨Z1957,Z6738,Z1957,Z1957⟩,⟨(R u117 Z2786 117),Z7442,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4993 u15 15) u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1302,Z5982,Z1302,Z1302⟩,⟨Z2219,(R (R Z6871 u104 104) u111 111),Z2219,Z2219⟩,⟨(R u57 (R u42 Z2954 42) 57),(R Z7685 u111 111),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u14 Z658 14),(R (R Z5195 u32 32) u96 96),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1473,Z6226,Z1473,Z1473⟩,⟨Z2404,Z7080,Z2404,Z2404⟩,(R u64 Z3267 64)⟩,⟨⟨Z954,(R (R Z5509 u32 32) u96 96),Z954,Z954⟩,⟨(R Z1735 u2 2),(R Z6510 u104 104),(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨Z2669,Z7261,Z2669,Z2669⟩,Z3585⟩⟩,⟨⟨⟨Z258,Z3883,Z258,Z258⟩,⟨Z1161,Z5688,Z1161,Z1161⟩,⟨Z1986,Z6772,Z1986,Z1986⟩,⟨(R u117 Z2834 117),(R Z7477 u104 104),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R (R Z5027 u15 15) u79 79),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨Z1337,Z6042,Z1337,Z1337⟩,⟨Z2278,Z6924,Z2278,Z2278⟩,⟨(R u57 Z3013 57),(R Z7748 u104 104),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u14 Z676 14),(R (R Z5246 u32 32) u96 96),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R u14 Z1506 14),Z6294,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2463,(R Z7122 u104 104),Z2463,Z2463⟩,Z3341⟩,⟨⟨(R u4 Z987 4),Z5539,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1816 u67 67),(R Z6578 u104 104),(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨Z2710,Z7328,Z2710,Z2710⟩,Z3674⟩⟩,⟨⟨⟨Z317,(R (R Z4935 u15 15) u79 79),Z317,Z317⟩,⟨(R Z1208 u32 32),Z5731,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2044,Z6809,Z2044,Z2044⟩,⟨(R u64 Z2879 64),Z7568,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z5060 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1375,Z6102,Z1375,Z1375⟩,⟨Z2330,Z7009,Z2330,Z2330⟩,⟨(R (R Z3099 u123 123) u128 128),(R Z7809 u111 111),(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5341 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z6340 u111 111),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R (R Z2506 u104 104) u128 128),Z7154,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3428⟩,⟨⟨(R u53 Z1038 53),(R (R Z5597 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1859 68),(R Z6644 u111 111),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2735 53),(R Z7359 u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3729,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1058 117),(R (R Z5603 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1877 53),(R Z6660 u104 104),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2740 117),(R Z7374 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z333 u67 67) u79 79),(R (R Z4944 u15 15) u79 79),(R (R Z333 u67 67) u79 79),(R (R Z333 u67 67) u79 79)⟩,⟨Z1218,Z5794,Z1218,Z1218⟩,⟨Z2055,Z6820,Z2055,Z2055⟩,⟨(R (R Z2909 u104 104) u128 128),(R Z7591 u104 104),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u68 Z574 68),Z5084,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1391 u123 123),Z6122,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R Z2347 u111 111),(R Z7022 u104 104),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3105,(R Z7824 u111 111),Z3105,Z3105⟩⟩,⟨⟨Z869,(R (R Z5347 u32 32) u96 96),Z869,Z869⟩,⟨Z1566,Z6364,Z1566,Z1566⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7161 u104 104),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3458⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3787,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1101,(R (R Z5629 u32 32) u96 96),Z1101,Z1101⟩,⟨Z1931,Z6719,Z1931,Z1931⟩,⟨(R u53 Z2759 53),Z7421,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R (R Z4980 u15 15) u32 32) u79 79) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1270 121),Z5862,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u42 Z2157 42),Z6846,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u121 Z2939 121),Z7662,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z5127,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1441 u96 96),Z6186,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2376,(R Z7062 u104 104),Z2376,Z2376⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z913 u66 66),(R (R Z5431 u32 32) u96 96),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u65 Z1694 65),Z6450,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2639,Z7233,Z2639,Z2639⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3861,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1127,(R (R Z5647 u32 32) u96 96),Z1127,Z1127⟩,⟨(R Z1971 u104 104),Z6746,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u53 Z2807 53),(R Z7455 u104 104),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z436,(R (R Z5003 u15 15) u79 79),Z436,Z436⟩,⟨Z1315,Z6002,Z1315,Z1315⟩,⟨(R Z2239 u123 123),Z6888,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u121 Z2976 121),(R Z7694 u111 111),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u14 Z663 14),Z5231,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1479,Z6250,Z1479,Z1479⟩,⟨Z2413,(R Z7101 u104 104),Z2413,Z2413⟩,(R u64 Z3276 64)⟩,⟨⟨(R Z967 u67 67),(R (R Z5515 u32 32) u96 96),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R (R Z1762 u66 66) u106 106),Z6536,(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,⟨Z2679,(R Z7281 u104 104),Z2679,Z2679⟩,Z3594⟩⟩,⟨⟨⟨(R Z277 u66 66),(R (R (R (R Z4908 u15 15) u32 32) u79 79) u96 96),(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1177,Z5698,Z1177,Z1177⟩,⟨Z2022,Z6782,Z2022,Z2022⟩,⟨(R u117 Z2845 117),(R Z7506 u104 104),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z535,(R (R Z5034 u15 15) u79 79),Z535,Z535⟩,⟨Z1346,Z6072,Z1346,Z1346⟩,⟨(R Z2291 u106 106),Z6942,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u64 Z3059 64),(R Z7755 u104 104),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u14 Z773 14),Z5261,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R u14 Z1517 14),Z6314,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2469,Z7132,Z2469,Z2469⟩,Z3357⟩,⟨⟨(R u68 Z1004 68),Z5573,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1827 4),Z6610,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2717,Z7336,Z2717,Z2717⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3737,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1065 117),(R (R Z5607 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1900 117),(R Z6668 u104 104),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2744 117),(R (R Z7385 u104 104) u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R (R Z4953 u15 15) u32 32) u79 79) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1230 u96 96),Z5805,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6824,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u57 Z2916 57),(R Z7621 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z583 68),Z5113,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1398,Z6136,Z1398,Z1398⟩,⟨(R u42 Z2354 42),(R Z7031 u111 111),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7837 u104 104) u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z882,Z5355,Z882,Z882⟩,⟨Z1592,(R Z6378 u104 104),Z1592,Z1592⟩,⟨Z2576,Z7173,Z2576,Z2576⟩,Z3472⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3803,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1107,(R (R Z5634 u32 32) u96 96),Z1107,Z1107⟩,⟨Z1942,Z6726,Z1942,Z1942⟩,⟨(R u53 Z2763 53),Z7427,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z4985 u15 15) u32 32) u79 79) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),Z5954,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2189,Z6854,Z2189,Z2189⟩,⟨(R u121 Z2944 121),Z7671,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z650 u78 78),Z5136,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1446 u96 96),Z6202,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R Z2395 u106 106),Z7070,(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3237⟩,⟨⟨Z917,(R (R Z5439 u32 32) u96 96),Z917,Z917⟩,⟨Z1706,Z6474,Z1706,Z1706⟩,⟨(R Z2660 u123 123),Z7244,(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3875,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1134,(R (R Z5651 u32 32) u96 96),Z1134,Z1134⟩,⟨Z1975,(R Z6761 u111 111),Z1975,Z1975⟩,⟨(R u53 Z2817 53),(R Z7462 u104 104),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z487 u66 66) u78 78),(R (R Z5008 u15 15) u79 79),(R (R Z487 u66 66) u78 78),(R (R Z487 u66 66) u78 78)⟩,⟨Z1326,Z6014,Z1326,Z1326⟩,⟨(R u42 Z2243 42),(R Z6895 u104 104),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u57 Z3000 57),(R Z7727 u111 111),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u14 Z667 14),(R (R Z5238 u32 32) u96 96),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1495,(R Z6270 u104 104),Z1495,Z1495⟩,⟨Z2456,Z7110,Z2456,Z2456⟩,Z3317⟩,⟨⟨(R u4 Z973 4),(R (R Z5519 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1782,Z6550,Z1782,Z1782⟩,⟨Z2694,Z7298,Z2694,Z2694⟩,Z3620⟩⟩,⟨⟨⟨(R (R Z302 u3 3) u15 15),(R (R Z4918 u15 15) u79 79),(R (R Z302 u3 3) u15 15),(R (R Z302 u3 3) u15 15)⟩,⟨Z1181,Z5717,Z1181,Z1181⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z6787 u104 104),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z2857,Z7522,Z2857,Z2857⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R (R Z5043 u15 15) u79 79),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1358,(R Z6080 u104 104),Z1358,Z1358⟩,⟨Z2295,Z6992,Z2295,Z2295⟩,⟨(R u64 Z3071 64),Z7772,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z5313,(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1531,Z6324,Z1531,Z1531⟩,⟨(R u64 Z2473 64),(R Z7139 u104 104),(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3384⟩,⟨⟨(R u68 Z1012 68),(R (R Z5589 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1834 4),Z6622,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2724 53),(R Z7340 u111 111),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1082,(R (R Z5621 u32 32) u96 96),Z1082,Z1082⟩,⟨(R u117 Z1909 117),Z6682,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2749 117),(R Z7392 u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R (R Z4966 u15 15) u32 32) u79 79) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1235,Z5824,Z1235,Z1235⟩,⟨(R u121 Z2121 121),Z6829,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2925 57),Z7645,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z5119 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1418,(R Z6146 u104 104),Z1418,Z1418⟩,⟨(R u42 Z2359 42),Z7043,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7849 u111 111),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z890 u2 2),Z5391,(R Z890 u2 2),(R Z890 u2 2)⟩,⟨(R Z1601 u96 96),Z6394,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2601,Z7191,Z2601,Z2601⟩,Z3495⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3830,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1117,(R (R Z5638 u32 32) u96 96),Z1117,Z1117⟩,⟨Z1949,Z6733,Z1949,Z1949⟩,⟨(R u117 Z2783 117),Z7432,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z4989 u15 15) u32 32) u79 79) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1288,Z5966,Z1288,Z1288⟩,⟨Z2207,(R Z6866 u111 111),Z2207,Z2207⟩,⟨(R u57 Z2951 57),(R Z7679 u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u14 Z655 14),Z5168,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1470,Z6214,Z1470,Z1470⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z7076 u104 104),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,(R (R Z3263 u111 111) u123 123)⟩,⟨⟨(R Z940 u3 3),Z5447,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u42 Z1720 42),Z6494,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2666,(R Z7251 u104 104),Z2666,Z2666⟩,Z3574⟩⟩,⟨⟨⟨(R u14 Z243 14),Z3880,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1151,Z5680,Z1151,Z1151⟩,⟨Z1982,Z6768,Z1982,Z1982⟩,⟨(R u53 Z2821 53),Z7472,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R (R Z492 u66 66) u78 78) u106 106),(R (R Z5022 u15 15) u79 79),(R (R (R Z492 u66 66) u78 78) u106 106),(R (R (R Z492 u66 66) u78 78) u106 106)⟩,⟨Z1331,Z6030,Z1331,Z1331⟩,⟨Z2267,Z6919,Z2267,Z2267⟩,⟨(R u57 Z3010 57),(R Z7742 u104 104),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u14 Z671 14),(R (R Z5242 u32 32) u96 96),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1499,(R Z6282 u111 111),Z1499,Z1499⟩,⟨(R u64 Z2460 64),(R Z7115 u111 111),(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3331⟩,⟨⟨(R u4 Z982 4),Z5528,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1813 u67 67),(R Z6560 u111 111),(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨Z2706,Z7305,Z2706,Z2706⟩,Z3647⟩⟩,⟨⟨⟨(R (R Z307 u3 3) u15 15),(R (R Z4926 u15 15) u79 79),(R (R Z307 u3 3) u15 15),(R (R Z307 u3 3) u15 15)⟩,⟨(R Z1203 u32 32),Z5724,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2033,Z6796,Z2033,Z2033⟩,⟨(R u64 Z2876 64),(R Z7528 u111 111),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z5050 u15 15) u79 79),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1370,Z6086,Z1370,Z1370⟩,⟨Z2319,(R Z6998 u111 111),Z2319,Z2319⟩,⟨Z3093,(R Z7803 u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5327 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1547 u78 78) u96 96),Z6334,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R (R Z2503 u111 111) u128 128),(R Z7146 u104 104),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3424⟩,⟨⟨Z1018,(R (R Z5594 u32 32) u96 96),Z1018,Z1018⟩,⟨(R u68 Z1848 68),Z6636,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2729 53),(R Z7356 u104 104),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3778,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1093,(R (R Z5625 u32 32) u96 96),Z1093,Z1093⟩,⟨(R u117 Z1917 117),Z6713,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2755 53),Z7407,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4975 u15 15) u79 79),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1248 57),Z5855,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2128 121),(R Z6842 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2931 121),(R Z7649 u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u14 Z608 14),(R (R Z5123 u32 32) u96 96),(R u14 Z608 14),(R u14 Z608 14)⟩,⟨Z1429,Z6156,Z1429,Z1429⟩,⟨(R u42 Z2365 42),Z7056,(R u42 Z2365 42),(R u42 Z2365 42)⟩,Z3204⟩,⟨⟨Z903,(R (R Z5418 u32 32) u96 96),Z903,Z903⟩,⟨(R Z1605 u79 79),Z6416,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2611,Z7223,Z2611,Z2611⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3839,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1123,(R (R Z5642 u32 32) u96 96),Z1123,Z1123⟩,⟨Z1959,Z6739,Z1959,Z1959⟩,⟨(R u117 Z2787 117),(R Z7447 u104 104),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4995 u15 15) u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1305,Z5986,Z1305,Z1305⟩,⟨Z2224,(R Z6872 u104 104),Z2224,Z2224⟩,⟨(R u57 Z2955 57),Z7688,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u14 Z659 14),Z5200,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1474,Z6234,Z1474,Z1474⟩,⟨Z2406,(R Z7089 u104 104),Z2406,Z2406⟩,(R u64 Z3269 64)⟩,⟨⟨Z958,(R (R Z5510 u32 32) u96 96),Z958,Z958⟩,⟨Z1744,Z6514,Z1744,Z1744⟩,⟨Z2670,(R Z7262 u111 111),Z2670,Z2670⟩,Z3586⟩⟩,⟨⟨⟨Z264,Z3884,Z264,Z264⟩,⟨Z1163,Z5691,Z1163,Z1163⟩,⟨Z1995,(R Z6773 u104 104),Z1995,Z1995⟩,⟨(R u117 Z2835 117),Z7479,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z517 u3 3),(R (R Z5028 u15 15) u79 79),(R Z517 u3 3),(R Z517 u3 3)⟩,⟨Z1338,Z6044,Z1338,Z1338⟩,⟨Z2285,Z6928,Z2285,Z2285⟩,⟨(R u57 Z3014 57),Z7749,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u14 Z677 14),Z5247,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨Z1507,Z6298,Z1507,Z1507⟩,⟨(R u64 Z2464 64),Z7124,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3351⟩,⟨⟨(R u4 Z989 4),Z5540,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1817 u67 67),Z6594,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2713,Z7332,Z2713,Z2713⟩,Z3675⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u79 79),(R (R Z4937 u15 15) u79 79),(R (R Z328 u67 67) u79 79),(R (R Z328 u67 67) u79 79)⟩,⟨Z1209,Z5736,Z1209,Z1209⟩,⟨Z2047,Z6814,Z2047,Z2047⟩,⟨Z2892,(R Z7572 u104 104),Z2892,Z2892⟩⟩,⟨⟨(R u4 Z561 4),Z5065,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1378,Z6106,Z1378,Z1378⟩,⟨(R Z2342 u111 111),(R Z7010 u104 104),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R (R Z3100 u123 123) u128 128),(R Z7812 u111 111),(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5343 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1551 u78 78),Z6342,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7155 u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3430⟩,⟨⟨(R u53 Z1041 53),(R (R Z5599 u32 32) u96 96),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1860 68),Z6646,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2736 53),Z7360,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3732,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1059 117),(R (R Z5604 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1879 53),(R (R Z6662 u104 104) u111 111),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2741 117),Z7379,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z334,(R (R Z4945 u15 15) u79 79),Z334,Z334⟩,⟨Z1221,Z5795,Z1221,Z1221⟩,⟨Z2056,Z6821,Z2056,Z2056⟩,⟨(R (R Z2910 u104 104) u128 128),(R Z7594 u111 111),(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨(R u68 Z577 68),Z5086,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1392 u123 123),Z6126,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2348,(R Z7023 u104 104),Z2348,Z2348⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7827 u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z871,(R (R Z5348 u32 32) u96 96),Z871,Z871⟩,⟨Z1568,Z6368,Z1568,Z1568⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7163,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3469⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3789,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1102,(R (R Z5630 u32 32) u96 96),Z1102,Z1102⟩,⟨Z1935,Z6722,Z1935,Z1935⟩,⟨(R u53 Z2760 53),Z7423,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R (R Z4982 u15 15) u32 32) u79 79) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1271 121),Z5864,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u42 Z2159 42),(R Z6850 u104 104),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u121 Z2940 121),Z7663,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z5129,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R Z1442 u96 96),Z6190,(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2377,Z7064,Z2377,Z2377⟩,Z3209⟩,⟨⟨(R Z914 u66 66),(R (R Z5436 u32 32) u96 96),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R u65 Z1698 65),Z6462,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2645,Z7234,Z2645,Z2645⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3866,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1128,(R (R Z5648 u32 32) u96 96),Z1128,Z1128⟩,⟨(R Z1972 u104 104),Z6749,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u53 Z2808 53),(R Z7458 u111 111),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z440,(R (R Z5004 u15 15) u79 79),Z440,Z440⟩,⟨Z1316,Z6004,Z1316,Z1316⟩,⟨(R (R Z2240 u111 111) u123 123),Z6889,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R u121 Z2977 121),Z7701,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u14 Z664 14),Z5232,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1481,Z6254,Z1481,Z1481⟩,⟨Z2415,Z7107,Z2415,Z2415⟩,(R u64 Z3278 64)⟩,⟨⟨(R Z968 u67 67),(R (R Z5516 u32 32) u96 96),(R Z968 u67 67),(R Z968 u67 67)⟩,⟨(R (R Z1763 u66 66) u106 106),Z6538,(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,⟨Z2680,Z7295,Z2680,Z2680⟩,Z3595⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),(R (R Z4909 u15 15) u79 79),(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨Z1178,Z5699,Z1178,Z1178⟩,⟨(R (R Z2024 u104 104) u111 111),Z6783,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u117 Z2846 117),Z7507,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R (R Z5035 u15 15) u79 79),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1347,Z6074,Z1347,Z1347⟩,⟨(R Z2292 u106 106),Z6944,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3062,(R (R Z7756 u104 104) u111 111),Z3062,Z3062⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z5263,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1518,Z6316,Z1518,Z1518⟩,⟨(R u64 Z2470 64),Z7133,(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3359⟩,⟨⟨(R u68 Z1006 68),Z5582,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1828 4),Z6612,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2718,(R Z7337 u104 104),Z2718,Z2718⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z3738,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨(R u117 Z1067 117),(R (R Z5617 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1903 117),Z6674,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2745 117),(R Z7386 u104 104),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4954 u15 15) u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1232 u96 96),Z5809,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u57 (R u42 Z2091 42) 57),Z6825,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u57 Z2920 57),(R Z7627 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z5115 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1403,Z6138,Z1403,Z1403⟩,⟨(R u42 (R u14 Z2355 14) 42),Z7038,(R u42 (R u14 Z2355 14) 42),(R u42 (R u14 Z2355 14) 42)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7838 u104 104),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z885 u2 2),Z5357,(R Z885 u2 2),(R Z885 u2 2)⟩,⟨Z1594,Z6382,Z1594,Z1594⟩,⟨Z2581,Z7184,Z2581,Z2581⟩,Z3488⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3806,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1113,(R (R Z5635 u32 32) u96 96),Z1113,Z1113⟩,⟨Z1945,Z6727,Z1945,Z1945⟩,⟨(R u117 Z2780 117),(R Z7428 u104 104),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z4986 u15 15) u32 32) u79 79) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),Z5956,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2194,Z6859,Z2194,Z2194⟩,⟨(R (R u121 Z2945 121) u123 123),(R Z7674 u104 104),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R Z651 u79 79),Z5139,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1447,Z6206,Z1447,Z1447⟩,⟨(R (R Z2396 u78 78) u106 106),Z7071,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,(R (R (R Z3258 u111 111) u123 123) u128 128)⟩,⟨⟨Z922,(R (R Z5440 u32 32) u96 96),Z922,Z922⟩,⟨Z1712,Z6478,Z1712,Z1712⟩,⟨(R Z2661 u123 123),Z7248,(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3563⟩⟩,⟨⟨⟨Z225,Z3876,Z225,Z225⟩,⟨Z1135,(R (R Z5652 u32 32) u96 96),Z1135,Z1135⟩,⟨(R Z1976 u104 104),Z6764,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u53 Z2818 53),Z7464,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R (R Z488 u66 66) u78 78) u106 106),(R (R Z5010 u15 15) u79 79),(R (R (R Z488 u66 66) u78 78) u106 106),(R (R (R Z488 u66 66) u78 78) u106 106)⟩,⟨Z1328,Z6016,Z1328,Z1328⟩,⟨(R u42 Z2245 42),Z6897,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u57 Z3001 57),Z7733,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u14 Z668 14),(R (R Z5239 u32 32) u96 96),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨Z1496,Z6274,Z1496,Z1496⟩,⟨(R u64 Z2457 64),Z7111,(R u64 Z2457 64),(R u64 Z2457 64)⟩,Z3321⟩,⟨⟨(R u4 Z976 4),(R (R Z5520 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1787 u3 3),Z6552,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2697,(R Z7301 u104 104),Z2697,Z2697⟩,Z3633⟩⟩,⟨⟨⟨(R (R Z303 u3 3) u15 15),(R (R Z4921 u15 15) u79 79),(R (R Z303 u3 3) u15 15),(R (R Z303 u3 3) u15 15)⟩,⟨Z1182,Z5718,Z1182,Z1182⟩,⟨(R (R Z2028 u104 104) u111 111),Z6789,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z2859,Z7523,Z2859,Z2859⟩⟩,⟨⟨Z546,(R (R Z5044 u15 15) u79 79),Z546,Z546⟩,⟨Z1363,Z6082,Z1363,Z1363⟩,⟨Z2299,(R Z6995 u104 104),Z2299,Z2299⟩,⟨Z3072,(R Z7791 u111 111),Z3072,Z3072⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R (R Z5314 u32 32) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1533,(R Z6326 u104 104),Z1533,Z1533⟩,⟨(R u64 Z2474 64),Z7141,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3385⟩,⟨⟨(R u68 Z1013 68),(R (R Z5590 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1836 4),(R Z6630 u104 104),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2725 53),Z7341,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1087,(R (R Z5622 u32 32) u96 96),Z1087,Z1087⟩,⟨(R u117 Z1911 117),(R Z6690 u111 111),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2751 117),Z7393,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4967 u15 15) u79 79),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1239 57),Z5838,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2123 121),Z6835,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2926 57),(R Z7646 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z5120 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1419 u32 32),(R Z6148 u104 104),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u42 Z2360 42),(R Z7047 u104 104),(R u42 Z2360 42),(R u42 Z2360 42)⟩,Z3158⟩,⟨⟨Z897,Z5393,Z897,Z897⟩,⟨(R (R Z1602 u79 79) u96 96),Z6402,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2602,(R Z7196 u104 104),Z2602,Z2602⟩,Z3498⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z3833,(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨Z1118,(R (R Z5639 u32 32) u96 96),Z1118,Z1118⟩,⟨Z1950,Z6736,Z1950,Z1950⟩,⟨(R u117 Z2784 117),(R Z7438 u104 104),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z4990 u15 15) u32 32) u79 79) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1299,Z5970,Z1299,Z1299⟩,⟨Z2210,(R Z6869 u104 104),Z2210,Z2210⟩,⟨(R u57 (R u42 Z2952 42) 57),(R Z7682 u111 111),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u14 Z656 14),Z5179,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1471,Z6218,Z1471,Z1471⟩,⟨Z2402,Z7078,Z2402,Z2402⟩,(R u64 Z3265 64)⟩,⟨⟨(R Z941 u3 3),Z5496,(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u42 Z1723 42),Z6502,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2667,Z7252,Z2667,Z2667⟩,Z3581⟩⟩,⟨⟨⟨(R u14 Z248 14),Z3881,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1158,Z5683,Z1158,Z1158⟩,⟨Z1983,Z6769,Z1983,Z1983⟩,⟨(R u53 Z2822 53),(R Z7475 u104 104),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z493,(R (R Z5023 u15 15) u79 79),Z493,Z493⟩,⟨Z1335,Z6034,Z1335,Z1335⟩,⟨Z2274,Z6920,Z2274,Z2274⟩,⟨(R u57 Z3011 57),Z7743,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u14 Z672 14),(R (R Z5244 u32 32) u96 96),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1500,(R Z6284 u111 111),Z1500,Z1500⟩,⟨Z2461,Z7116,Z2461,Z2461⟩,Z3333⟩,⟨⟨(R u4 Z984 4),Z5535,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1814 u67 67),Z6562,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2707,Z7316,Z2707,Z2707⟩,Z3651⟩⟩,⟨⟨⟨Z310,(R (R Z4929 u15 15) u79 79),Z310,Z310⟩,⟨(R Z1206 u32 32),Z5725,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2038,Z6801,Z2038,Z2038⟩,⟨(R u64 Z2877 64),(R Z7540 u104 104),(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z5053 u15 15) u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1372,(R Z6090 u111 111),Z1372,Z1372⟩,⟨Z2320,Z6999,Z2320,Z2320⟩,⟨Z3094,(R (R Z7805 u104 104) u111 111),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z840 65),Z5338,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1548 u96 96),Z6336,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),Z7148,(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,Z3425⟩,⟨⟨(R u53 Z1027 53),(R (R Z5595 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1853 68),Z6638,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2731 53),Z7357,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z3780,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1097,(R (R Z5626 u32 32) u96 96),Z1097,Z1097⟩,⟨Z1919,Z6715,Z1919,Z1919⟩,⟨(R u53 Z2756 53),Z7411,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4977 u15 15) u79 79),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1250 57),Z5857,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2131 u106 106),Z6843,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2932 121),Z7650,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z5124 u32 32) u96 96),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1430,(R Z6158 u111 111),Z1430,Z1430⟩,⟨(R u42 (R u14 Z2366 14) 42),Z7057,(R u42 (R u14 Z2366 14) 42),(R u42 (R u14 Z2366 14) 42)⟩,(R Z3205 u128 128)⟩,⟨⟨Z905,Z5427,Z905,Z905⟩,⟨(R u1 Z1663 1),Z6418,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,Z7228,Z2623,Z2623⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3840,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1124,(R (R Z5643 u32 32) u96 96),Z1124,Z1124⟩,⟨Z1967,(R Z6742 u104 104),Z1967,Z1967⟩,⟨(R u117 Z2788 117),Z7449,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4997 u15 15) u79 79),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1311,Z5990,Z1311,Z1311⟩,⟨Z2230,Z6874,Z2230,Z2230⟩,⟨(R u57 (R u42 Z2956 42) 57),(R Z7691 u104 104),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u14 Z660 14),(R (R Z5209 u32 32) u96 96),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1475,Z6236,Z1475,Z1475⟩,⟨Z2407,Z7091,Z2407,Z2407⟩,(R u64 Z3270 64)⟩,⟨⟨Z961,(R (R Z5512 u32 32) u96 96),Z961,Z961⟩,⟨Z1750,Z6518,Z1750,Z1750⟩,⟨Z2671,(R Z7266 u104 104),Z2671,Z2671⟩,Z3589⟩⟩,⟨⟨⟨Z270,Z3885,Z270,Z270⟩,⟨Z1165,Z5693,Z1165,Z1165⟩,⟨Z1998,Z6775,Z1998,Z1998⟩,⟨(R u117 Z2836 117),(R Z7480 u111 111),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R Z518 u3 3) u15 15),(R (R Z5029 u15 15) u79 79),(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨Z1339,Z6054,Z1339,Z1339⟩,⟨Z2287,(R Z6929 u111 111),Z2287,Z2287⟩,⟨Z3052,(R Z7751 u111 111),Z3052,Z3052⟩⟩,⟨⟨(R u14 Z678 14),Z5250,(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R u14 Z1508 14),Z6302,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u64 Z2466 64),(R Z7125 u111 111),(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3352⟩,⟨⟨(R u4 Z990 4),Z5555,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1818,Z6602,Z1818,Z1818⟩,⟨Z2714,Z7333,Z2714,Z2714⟩,Z3677⟩⟩,⟨⟨⟨(R (R Z329 u67 67) u79 79),(R (R (R (R Z4939 u15 15) u32 32) u79 79) u96 96),(R (R Z329 u67 67) u79 79),(R (R Z329 u67 67) u79 79)⟩,⟨Z1211,Z5737,Z1211,Z1211⟩,⟨Z2052,(R Z6815 u111 111),Z2052,Z2052⟩,⟨(R (R Z2906 u104 104) u128 128),Z7578,(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨(R u4 Z563 4),Z5074,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1379,Z6108,Z1379,Z1379⟩,⟨(R Z2344 u111 111),(R Z7013 u111 111),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R (R Z3101 u123 123) u128 128),(R Z7818 u104 104),(R (R Z3101 u123 123) u128 128),(R (R Z3101 u123 123) u128 128)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5344 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6354,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7158 u104 104),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3451⟩,⟨⟨(R u53 Z1043 53),(R (R Z5600 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1864 68),(R Z6654 u104 104),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2737 117),Z7366,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3733,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1062 117),(R (R Z5605 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1881 53),(R (R Z6664 u104 104) u111 111),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2742 117),(R Z7380 u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4946 u15 15) u79 79),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1224,Z5796,Z1224,Z1224⟩,⟨Z2083,Z6822,Z2083,Z2083⟩,⟨(R (R Z2911 u104 104) u128 128),Z7601,(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z5089 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1393 u123 123),Z6130,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u42 Z2349 42),(R Z7025 u104 104),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7833 u104 104),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z873,(R (R Z5349 u32 32) u96 96),Z873,Z873⟩,⟨Z1571,Z6370,Z1571,Z1571⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7164 u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3470⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z3799,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1104,(R (R Z5632 u32 32) u96 96),Z1104,Z1104⟩,⟨Z1937,Z6723,Z1937,Z1937⟩,⟨(R u53 Z2761 53),Z7424,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z384 u104 104),(R (R (R (R Z4983 u15 15) u32 32) u79 79) u96 96),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨(R u121 Z1274 121),Z5866,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u42 Z2161 42),Z6852,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u121 Z2942 121),Z7665,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z5133,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R Z1443 u96 96),Z6194,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2382,(R Z7065 u111 111),Z2382,Z2382⟩,Z3211⟩,⟨⟨(R Z915 u66 66),(R (R Z5437 u32 32) u96 96),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u65 Z1700 65),(R Z6470 u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2646,Z7236,Z2646,Z2646⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3868,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1129,(R (R Z5649 u32 32) u96 96),Z1129,Z1129⟩,⟨(R Z1973 u104 104),Z6752,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u53 Z2809 53),Z7459,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u42 (R u14 Z453 14) 42),(R (R Z5005 u15 15) u79 79),(R u42 (R u14 Z453 14) 42),(R u42 (R u14 Z453 14) 42)⟩,⟨Z1319,(R Z6006 u104 104),Z1319,Z1319⟩,⟨(R (R Z2241 u111 111) u123 123),Z6892,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R u121 Z2979 121),(R Z7702 u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u14 Z665 14),(R (R Z5235 u32 32) u96 96),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1485,Z6262,Z1485,Z1485⟩,⟨Z2418,Z7108,Z2418,Z2418⟩,(R u64 Z3281 64)⟩,⟨⟨(R Z969 u67 67),(R (R Z5517 u32 32) u96 96),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R (R Z1764 u66 66) u106 106),(R Z6546 u104 104),(R (R Z1764 u66 66) u106 106),(R (R Z1764 u66 66) u106 106)⟩,⟨Z2692,Z7296,Z2692,Z2692⟩,Z3596⟩⟩,⟨⟨⟨(R (R Z280 u66 66) u78 78),(R (R Z4910 u15 15) u79 79),(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨Z1179,Z5702,Z1179,Z1179⟩,⟨(R (R Z2025 u104 104) u111 111),Z6784,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u117 Z2847 117),Z7510,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R (R Z5036 u15 15) u79 79),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1349,Z6076,Z1349,Z1349⟩,⟨Z2293,Z6972,Z2293,Z2293⟩,⟨(R u64 Z3069 64),(R Z7757 u104 104),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z5286,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u14 Z1519 14),Z6318,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u64 Z2471 64),(R Z7134 u111 111),(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3373⟩,⟨⟨(R u68 Z1008 68),Z5584,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1831 4),Z6614,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2722 53),Z7338,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3739,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1069 117),(R (R Z5618 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1905 117),(R Z6678 u111 111),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2747 117),Z7388,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4960 u15 15) u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1233 u96 96),Z5821,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u57 (R u42 Z2093 42) 57),(R Z6826 u111 111),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u57 Z2921 57),(R Z7637 u104 104),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z5116 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1404,Z6142,Z1404,Z1404⟩,⟨Z2356,Z7041,Z2356,Z2356⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7840 u104 104) u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z887 u2 2),Z5367,(R Z887 u2 2),(R Z887 u2 2)⟩,⟨Z1597,Z6386,Z1597,Z1597⟩,⟨Z2585,(R Z7185 u111 111),Z2585,Z2585⟩,Z3489⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3808,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1114,(R (R Z5636 u32 32) u96 96),Z1114,Z1114⟩,⟨Z1946,(R Z6728 u111 111),Z1946,Z1946⟩,⟨(R u117 Z2781 117),Z7430,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z4987 u15 15) u32 32) u79 79) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),Z5958,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2196,(R Z6860 u111 111),Z2196,Z2196⟩,⟨Z2946,(R (R Z7675 u104 104) u111 111),Z2946,Z2946⟩⟩,⟨⟨(R u14 Z653 14),Z5141,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1464,(R Z6210 u104 104),Z1464,Z1464⟩,⟨(R (R Z2397 u78 78) u106 106),Z7072,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z935,(R (R Z5441 u32 32) u96 96),Z935,Z935⟩,⟨(R u42 Z1717 42),(R Z6482 u111 111),(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨(R Z2663 u123 123),Z7249,(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3566⟩⟩,⟨⟨⟨Z228,Z3877,Z228,Z228⟩,⟨Z1137,Z5656,Z1137,Z1137⟩,⟨Z1977,Z6765,Z1977,Z1977⟩,⟨(R u53 Z2819 53),Z7466,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z490 u66 66) u106 106),(R (R Z5011 u15 15) u79 79),(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,⟨Z1329,(R Z6018 u111 111),Z1329,Z1329⟩,⟨(R u42 Z2254 42),(R Z6898 u111 111),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u57 Z3002 57),(R Z7735 u104 104),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u14 Z669 14),(R (R Z5240 u32 32) u96 96),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1497,Z6278,Z1497,Z1497⟩,⟨Z2458,(R Z7112 u104 104),Z2458,Z2458⟩,Z3323⟩,⟨⟨(R u4 Z978 4),Z5521,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1802,Z6554,Z1802,Z1802⟩,⟨Z2699,Z7303,Z2699,Z2699⟩,Z3642⟩⟩,⟨⟨⟨(R Z304 u3 3),(R (R (R (R Z4924 u15 15) u32 32) u79 79) u96 96),(R Z304 u3 3),(R Z304 u3 3)⟩,⟨Z1186,Z5722,Z1186,Z1186⟩,⟨Z2031,(R Z6790 u111 111),Z2031,Z2031⟩,⟨Z2869,(R Z7525 u104 104),Z2869,Z2869⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z5046 u15 15) u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1364,Z6084,Z1364,Z1364⟩,⟨Z2316,Z6996,Z2316,Z2316⟩,⟨Z3076,(R Z7797 u104 104),Z3076,Z3076⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z5324,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1535,(R Z6328 u104 104),Z1535,Z1535⟩,⟨Z2493,(R Z7142 u111 111),Z2493,Z2493⟩,Z3386⟩,⟨⟨(R u68 Z1015 68),(R (R Z5591 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1837 4),(R Z6632 u104 104),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2726 53),Z7349,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3775,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1088,(R (R Z5623 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u117 Z1913 117),Z6694,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2752 117),Z7399,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4968 u15 15) u79 79),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1242 57),Z5839,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2125 121),(R Z6836 u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2927 57),Z7647,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z599,(R (R Z5121 u32 32) u96 96),Z599,Z599⟩,⟨(R Z1420 u32 32),Z6150,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u42 (R u14 Z2361 14) 42),Z7049,(R u42 (R u14 Z2361 14) 42),(R u42 (R u14 Z2361 14) 42)⟩,Z3183⟩,⟨⟨Z899,Z5407,Z899,Z899⟩,⟨(R (R Z1603 u79 79) u96 96),Z6406,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2607,Z7198,Z2607,Z2607⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3835,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1119,(R (R Z5640 u32 32) u96 96),Z1119,Z1119⟩,⟨Z1955,Z6737,Z1955,Z1955⟩,⟨(R u117 Z2785 117),Z7440,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4991 u15 15) u79 79),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1300,Z5974,Z1300,Z1300⟩,⟨Z2217,(R Z6870 u104 104),Z2217,Z2217⟩,⟨(R u57 Z2953 57),Z7683,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u14 Z657 14),Z5192,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1472,(R Z6222 u111 111),Z1472,Z1472⟩,⟨Z2403,(R Z7079 u111 111),Z2403,Z2403⟩,(R u64 Z3266 64)⟩,⟨⟨Z952,Z5500,Z952,Z952⟩,⟨(R u42 Z1729 42),Z6506,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2668,(R Z7254 u111 111),Z2668,Z2668⟩,Z3583⟩⟩,⟨⟨⟨(R Z251 u2 2),Z3882,(R Z251 u2 2),(R Z251 u2 2)⟩,⟨Z1160,Z5685,Z1160,Z1160⟩,⟨Z1984,Z6770,Z1984,Z1984⟩,⟨(R u117 Z2833 117),(R (R Z7476 u104 104) u111 111),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R (R Z5025 u15 15) u79 79),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1336,Z6038,Z1336,Z1336⟩,⟨Z2276,Z6923,Z2276,Z2276⟩,⟨(R u57 Z3012 57),(R Z7745 u111 111),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u14 Z675 14),(R (R Z5245 u32 32) u96 96),(R u14 Z675 14),(R u14 Z675 14)⟩,⟨Z1505,Z6286,Z1505,Z1505⟩,⟨(R u64 Z2462 64),Z7118,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3337⟩,⟨⟨(R u4 Z986 4),Z5538,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1815 u67 67),Z6570,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2709,Z7323,Z2709,Z2709⟩,Z3671⟩⟩,⟨⟨⟨Z311,(R (R Z4931 u15 15) u79 79),Z311,Z311⟩,⟨(R Z1207 u32 32),Z5730,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2040,Z6802,Z2040,Z2040⟩,⟨Z2878,Z7542,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z5056 u15 15) u79 79),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1373,(R Z6092 u111 111),Z1373,Z1373⟩,⟨Z2328,(R Z7006 u111 111),Z2328,Z2328⟩,⟨Z3098,(R Z7806 u104 104),Z3098,Z3098⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5340 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z6338 u111 111),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),(R Z7152 u104 104),(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,Z3427⟩,⟨⟨(R u53 Z1032 53),(R (R Z5596 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1854 68),(R Z6642 u111 111),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2732 53),Z7358,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),Z3782,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1098,(R (R Z5627 u32 32) u96 96),Z1098,Z1098⟩,⟨Z1924,Z6716,Z1924,Z1924⟩,⟨(R u53 Z2757 53),Z7412,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4978 u15 15) u79 79),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1265 121),Z5858,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u42 Z2151 42),Z6844,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z2933 121),(R Z7657 u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z644,(R (R Z5125 u32 32) u96 96),Z644,Z644⟩,⟨Z1435,Z6162,Z1435,Z1435⟩,⟨(R u42 (R u14 Z2367 14) 42),Z7058,(R u42 (R u14 Z2367 14) 42),(R u42 (R u14 Z2367 14) 42)⟩,(R Z3206 u128 128)⟩,⟨⟨Z908,Z5428,Z908,Z908⟩,⟨(R u65 Z1689 65),(R Z6426 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,Z7230,Z2634,Z2634⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3854,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1125,(R (R Z5644 u32 32) u96 96),Z1125,Z1125⟩,⟨Z1968,Z6744,Z1968,Z1968⟩,⟨(R u117 Z2789 117),(R Z7450 u111 111),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5000 u15 15) u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1313,Z5994,Z1313,Z1313⟩,⟨(R (R Z2236 u111 111) u123 123),(R Z6875 u111 111),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨(R u121 Z2973 121),Z7692,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u14 Z661 14),Z5211,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1476,Z6238,Z1476,Z1476⟩,⟨Z2409,Z7095,Z2409,Z2409⟩,(R u64 Z3272 64)⟩,⟨⟨(R Z964 u67 67),(R (R Z5513 u32 32) u96 96),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨(R (R Z1760 u66 66) u106 106),(R Z6522 u111 111),(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,⟨Z2672,(R Z7269 u111 111),Z2672,Z2672⟩,Z3591⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),Z3886,(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨Z1172,Z5694,Z1172,Z1172⟩,⟨Z2001,(R Z6776 u111 111),Z2001,Z2001⟩,⟨(R u117 Z2843 117),(R Z7483 u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R (R Z5030 u15 15) u79 79),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1340,Z6064,Z1340,Z1340⟩,⟨(R Z2289 u106 106),Z6934,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u64 Z3057 64),Z7752,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z758,Z5251,Z758,Z758⟩,⟨Z1509,Z6306,Z1509,Z1509⟩,⟨Z2467,Z7128,Z2467,Z2467⟩,Z3353⟩,⟨⟨(R u68 Z999 68),Z5556,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1822 4),Z6604,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2715,Z7334,Z2715,Z2715⟩,Z3683⟩⟩,⟨⟨⟨(R Z330 u67 67),(R (R Z4940 u15 15) u79 79),(R Z330 u67 67),(R Z330 u67 67)⟩,⟨Z1212,Z5739,Z1212,Z1212⟩,⟨Z2053,Z6818,Z2053,Z2053⟩,⟨(R Z2907 u128 128),Z7584,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z5075 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1389 u123 123),Z6110,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R Z2345 u111 111),(R Z7016 u104 104),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R Z3102 u123 123),(R Z7819 u104 104),(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨Z859,(R (R Z5345 u32 32) u96 96),Z859,Z859⟩,⟨Z1553,Z6358,Z1553,Z1553⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7159 u104 104),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3454⟩,⟨⟨(R u117 Z1053 117),(R (R Z5601 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1871,(R Z6656 u104 104),Z1871,Z1871⟩,⟨(R u117 Z2738 117),(R Z7371 u104 104),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3725⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26570 ok26570)
