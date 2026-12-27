import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s41800 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227927) (lf 1153009474932572172) (lf 90117)) (node (lf 8412490009117514285188) (lf 1135019265209892940) (lf 1153049061915164752) (lf 8412490009117514285188)) (node (lf 97926090784102505085681668) (lf 8855473077860397006892) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454243941) (lf 9298194958719975735382) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 2885787659) (lf 3490127) (lf 6493947549655459119124) (lf 2885787659)) (node (lf 97318390292645) (lf 1080990363332509798) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 9372026949020989390894) (lf 1679437) (lf 1679437)) (node (lf 8389500973) (lf 1022418280012775438) (lf 8389500973) (lf 8389500973))) (node (node (lf 1543675923) (lf 3449251) (lf 7010555469509138186272) (lf 1543675923)) (node (lf 3959840803) (lf 1135006070465789980) (lf 3959840803) (lf 3959840803)) (node (lf 8855378520966094717072) (lf 8412679170193105797178) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 811091) (lf 1022424878290599968) (lf 811091) (lf 811091))) (node (node (lf 14698111123) (lf 94566926450732) (lf 1153029268558086192) (lf 14698111123)) (node (lf 1126004372998078618) (lf 1144046255204073500) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1126020317460381850) (lf 1135020364117213262) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2072701) (lf 138001863393348) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1335431) (lf 3309861) (lf 120955675066380) (lf 1335431)) (node (lf 15503581351) (lf 1135020364855738446) (lf 15503581351) (lf 15503581351)) (node (lf 118211393167559) (lf 8043618181331607306286) (lf 118211393167559) (lf 118211393167559)) (node (lf 128108608659625) (lf 9298239996915272777818) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 42334217805837) (lf 3211609) (lf 7674638249566820237332) (lf 42334217805837)) (node (lf 26941189316623) (lf 1144046255808168048) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898132620) (lf 98964100251700) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584210991) (lf 1022413882368851988) (lf 7584210991) (lf 7584210991))) (node (node (lf 46732801187861) (lf 3473791) (lf 855771896439357472) (lf 46732801187861)) (node (lf 29140480991253) (lf 981896874993221660) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544308436063486623764) (lf 9371972912422530613306) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1859763) (lf 1022431475628900388) (lf 1859763) (lf 1859763))) (node (node (lf 1946329101) (lf 95665565057031) (lf 8560145035292481929272) (lf 1946329101)) (node (lf 368669) (lf 7600869300864496861228) (lf 368669) (lf 368669)) (node (lf 17248788641) (lf 9298185947122674466894) (lf 17248788641) (lf 17248788641)) (node (lf 14093884496544902398014) (lf 140752723771472) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1613957) (lf 3277107) (lf 7674584203072756809742) (lf 1613957)) (node (lf 15637749927) (lf 139646903238740) (lf 15637749927) (lf 15637749927)) (node (lf 7047028807) (lf 8043708253324154880046) (lf 7047028807) (lf 7047028807)) (node (lf 1007727) (lf 1135033558257041510) (lf 1007727) (lf 1007727))) (node (node (lf 9961593089371192508422) (lf 3391845) (lf 1044956069761974292) (lf 9961593089371192508422)) (node (lf 131404458745999) (lf 94563637493788) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405666967751) (lf 9298239976024551850036) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040714415) (lf 1022408384944848918) (lf 16040714415) (lf 16040714415))) (node (node (lf 1237139) (lf 9060384796) (lf 140748226543648) (lf 1237139)) (node (lf 12819308723) (lf 117653516222492) (lf 12819308723) (lf 12819308723)) (node (lf 118211661586583) (lf 9298086866831360507980) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443547829) (lf 140752723427366) (lf 16443547829) (lf 16443547829))) (node (node (lf 104463940632718) (lf 98964099989511) (lf 140752253861950) (lf 104463940632718)) (node (lf 12819325103) (lf 7600977387255553949740) (lf 12819325103) (lf 12819325103)) (node (lf 1892579) (lf 1144031961552699476) (lf 1892579) (lf 1892579)) (node (lf 3187075) (lf 5903597691702104670220) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1253511) (lf 3195205) (lf 1153029266276384782) (lf 1253511)) (node (lf 11611234467) (lf 1144031962157006934) (lf 11611234467) (lf 11611234467)) (node (lf 15638143177) (lf 8412697177994545545262) (lf 15638143177) (lf 15638143177)) (node (lf 1958059) (lf 1022421578413490188) (lf 1958059) (lf 1958059))) (node (node (lf 5435957261) (lf 3506539) (lf 140752253534230) (lf 5435957261)) (node (lf 91882494582086001678942224) (lf 1026916379263352860) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 101553901283135817486237712) (lf 7896134307331279798330) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141303419347121) (lf 1022421579353014298) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10805780631) (lf 783720902222528556) (lf 120957419896870) (lf 10805780631)) (node (lf 1107989973884518550) (lf 1035947767908483100) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 14564384969) (lf 981896877006602316) (lf 14564384969) (lf 14564384969)) (node (lf 66528440295481) (lf 124809335210040) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 8338730055520019054755) (lf 1080966174210916410) (lf 7969930297422576746566) (lf 8338730055520019054755)) (node (lf 3825606689) (lf 1080958476085788716) (lf 3825606689) (lf 3825606689)) (node (lf 9003074083391570215076) (lf 1135039055815114836) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326217) (lf 5903633720499123699724) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548871) (lf 3162395) (lf 7674638245168773726220) (lf 548871)) (node (lf 1368103) (lf 963883578881130574) (lf 140751984640088) (lf 1368103)) (node (lf 125907840344261) (lf 9298239971626505338924) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129454243913) (lf 9372026971011221946454) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10403029131) (lf 3260753) (lf 6789122476433113088020) (lf 10403029131)) (node (lf 130304007577741) (lf 126452897874022) (lf 130304007577741) (lf 130304007577741)) (node (lf 12249124497688531386380) (lf 7600896326860307644468) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16175177933) (lf 1022431474152505358) (lf 16175177933) (lf 16175177933))) (node (node (lf 3422773267) (lf 3219847) (lf 990888685782564896) (lf 3422773267)) (node (lf 12550840499) (lf 102260219002908) (lf 12550840499) (lf 12550840499)) (node (lf 6107619411) (lf 9298122885732774887482) (lf 6107619411) (lf 6107619411)) (node (lf 2023669) (lf 1022435873407041568) (lf 2023669) (lf 2023669))) (node (node (lf 120409073868947) (lf 810743599364210734) (lf 990906279042613296) (lf 120409073868947)) (node (lf 483373) (lf 6862972516317008347180) (lf 483373) (lf 483373)) (node (lf 16980353229) (lf 8486466157483194499150) (lf 16980353229) (lf 16980353229)) (node (lf 141304224653533) (lf 1022431477910601798) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1597579) (lf 3227943) (lf 1153049057351761932) (lf 1597579)) (node (lf 3288670247) (lf 1144027564110495822) (lf 3288670247) (lf 3288670247)) (node (lf 127007486173379) (lf 837765196256067630) (lf 127007486173379) (lf 127007486173379)) (node (lf 132506789388457) (lf 8855473108646722584676) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 81000834017453136398098436) (lf 3359067) (lf 7674701299961603538964) (lf 81000834017453136398098436)) (node (lf 91277957943850287122169894) (lf 138547525812344) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232238784583) (lf 8412697181293080428596) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523735119) (lf 1022431474555158548) (lf 8523735119) (lf 8523735119))) (node (node (lf 810731505810817156) (lf 94567060045852) (lf 8560172043696106668064) (lf 810731505810817156)) (node (lf 3557072917) (lf 112158239719452) (lf 3557072917) (lf 3557072917)) (node (lf 1761367) (lf 9371981919621785370682) (lf 1761367) (lf 1761367)) (node (lf 8389599349) (lf 124809335046180) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805764239) (lf 837768495663366196) (lf 990906279579484216) (lf 10805764239)) (node (lf 8389042221) (lf 9371756731943835041836) (lf 8389042221) (lf 8389042221)) (node (lf 17248690337) (lf 9298194954321929224270) (lf 17248690337) (lf 17248690337)) (node (lf 141304358887615) (lf 1130531064315183192) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 581639) (lf 3326265) (lf 7674638246268285353998) (lf 581639)) (node (lf 12416589993) (lf 981902375571374166) (lf 12416589993) (lf 12416589993)) (node (lf 5973352521) (lf 9298086850338686091310) (lf 5973352521) (lf 5973352521)) (node (lf 811051) (lf 1144046255204139120) (lf 811051) (lf 811051))) (node (node (lf 11745222795) (lf 3359079) (lf 990876590483390486) (lf 11745222795)) (node (lf 8781505959783715651726) (lf 1035922479140667420) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071971074416656582) (lf 9372080995515052818484) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 62129856913457) (lf 1022431474689376278) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1253401) (lf 125353251864604) (lf 1153018272636338212) (lf 1253401)) (node (lf 16577454265) (lf 131948912214044) (lf 16577454265) (lf 16577454265)) (node (lf 1108004270019068054) (lf 1080976068271833164) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8121147495) (lf 1022431476434206768) (lf 8121147495) (lf 8121147495))) (node (node (lf 1319057) (lf 918836587625283642) (lf 7674737355146901635140) (lf 1319057)) (node (lf 17114325167) (lf 8855355984270085161004) (lf 17114325167) (lf 17114325167)) (node (lf 57731139018789) (lf 1135026961187029076) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326211) (lf 639588119208902668) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1253509) (lf 3342661) (lf 1153035863346249742) (lf 1253509)) (node (lf 12550791339) (lf 119855693889626) (lf 12550791339) (lf 12550791339)) (node (lf 6107537483) (lf 9298140893534214635566) (lf 6107537483) (lf 6107537483)) (node (lf 2056363) (lf 1022435872064864268) (lf 2056363) (lf 2056363))) (node (node (lf 9731956877) (lf 3441009) (lf 7969714100451206758426) (lf 9731956877)) (node (lf 132503030849705) (lf 1135002771930857500) (lf 132503030849705) (lf 132503030849705)) (node (lf 14027448525) (lf 8855364999165921312826) (lf 14027448525) (lf 14027448525)) (node (lf 141303419117745) (lf 1022435873004388378) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12416393365) (lf 918828891043889196) (lf 8560118009296671146032) (lf 12416393365)) (node (lf 8120639529) (lf 1144034160575987740) (lf 8120639529) (lf 8120639529)) (node (lf 52232909840411) (lf 1026932873280389196) (lf 52232909840411) (lf 52232909840411)) (node (lf 13872496543863466164280) (lf 1022424880303865918) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 55528894341157) (lf 1135009369605242938) (lf 972886377472131142) (lf 55528894341157)) (node (lf 97322144410151951708749891) (lf 8043744281021662281772) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 108203214782563847118798886) (lf 1144052852273938516) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162383) (lf 7674539165976971395084) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548899) (lf 3244321) (lf 7674701295563557027852) (lf 548899)) (node (lf 10847144907794660253702) (lf 1026933973664432206) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1026932878448541828) (lf 9372080991117006307372) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129454227529) (lf 8855464095949909688410) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 11476787339) (lf 3391829) (lf 990879888884105236) (lf 11476787339)) (node (lf 1062946280693907596) (lf 1135033558995271782) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121510062301381) (lf 8412553066105004310580) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676909) (lf 1044959917650018318) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161191059) (lf 3441021) (lf 7674674284960909033504) (lf 14161191059)) (node (lf 1466531) (lf 1035930175722176540) (lf 1466531) (lf 1466531)) (node (lf 14430134467) (lf 8855419042361449857082) (lf 14430134467) (lf 14430134467)) (node (lf 2007219) (lf 1044959918857977888) (lf 2007219) (lf 2007219))) (node (node (lf 18143888236557) (lf 918829990421299246) (lf 1153040263674527792) (lf 18143888236557)) (node (lf 3959857181) (lf 7895990184446622285868) (lf 3959857181) (lf 3959857181)) (node (lf 69825364451407) (lf 9371909873022863589454) (lf 69825364451407) (lf 69825364451407)) (node (lf 1153060609606975708) (lf 1044959921408114758) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 7158066364012550996100) (lf 3244331) (lf 6124994650483552600078) (lf 7158066364012550996100)) (node (lf 3825541157) (lf 126452763508820) (lf 3825541157) (lf 3825541157)) (node (lf 8486430125394151096454) (lf 918829987132964910) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1049465172316979368) (lf 9298240002412830916708) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112711552868493) (lf 3490139) (lf 8560172037099036901396) (lf 112711552868493)) (node (lf 91277957943849737030778894) (lf 1144052852743716988) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 52232104534031) (lf 8855464075059188760628) (lf 52232104534031) (lf 52232104534031)) (node (lf 17114734831) (lf 124804502634516) (lf 17114734831) (lf 17114734831))) (node (node (lf 98966248267908) (lf 98965106622492) (lf 936836689732173856) (lf 98966248267908)) (node (lf 134702591025301) (lf 963883575726948380) (lf 134702591025301) (lf 134702591025301)) (node (lf 52232641372183) (lf 1135009369001230394) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389566565) (lf 1022418281623388198) (lf 8389566565) (lf 8389566565))) (node (node (lf 12819062935) (lf 98961684070407) (lf 140749837156408) (lf 12819062935)) (node (lf 4228341807) (lf 7896044227642150830124) (lf 4228341807) (lf 4228341807)) (node (lf 140752254009504) (lf 9372026966613175435342) (lf 140752254009504) (lf 140752254009504)) (node (lf 1153061709118554302) (lf 16846127198) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 1630343) (lf 3350935) (lf 1153022669206519822) (lf 1630343)) (node (lf 3154485291) (lf 1035945571099918422) (lf 3154485291) (lf 3154485291)) (node (lf 14027399367) (lf 1135002771931168814) (lf 14027399367) (lf 14027399367)) (node (lf 1958125) (lf 1022398488668962828) (lf 1958125) (lf 1958125))) (node (node (lf 7600842263877932630150) (lf 3506535) (lf 7969714098252183502870) (lf 7600842263877932630150)) (node (lf 3288719405) (lf 1144008871808172060) (lf 3288719405) (lf 3288719405)) (node (lf 1071971074416623758) (lf 8043699252721969889338) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 13577312605488510795824) (lf 124804636852246) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5972893719) (lf 131950455947292) (lf 1153025969217847332) (lf 5972893719)) (node (lf 12013854871) (lf 981902372551442460) (lf 12013854871) (lf 12013854871)) (node (lf 1777753) (lf 8412679180088710447180) (lf 1777753) (lf 1777753)) (node (lf 7986798679) (lf 124809335144496) (lf 7986798679) (lf 7986798679))) (node (node (lf 3422855203) (lf 102263507550266) (lf 8560226106682844512324) (lf 3422855203)) (node (lf 516145) (lf 927836086876094508) (lf 516145) (lf 516145)) (node (lf 134705812644037) (lf 125352379449428) (lf 134705812644037) (lf 134705812644037)) (node (lf 3514795) (lf 7010429357724455305228) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1384593) (lf 3293511) (lf 120955809284110) (lf 1384593)) (node (lf 6862972516324592599178) (lf 1035953267547095140) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13758980291) (lf 9298185929530488422446) (lf 13758980291) (lf 13758980291)) (node (lf 7584194661) (lf 140752723214348) (lf 7584194661) (lf 7584194661))) (node (node (lf 10805715085) (lf 3359091) (lf 990893083426488346) (lf 10805715085)) (node (lf 797232803100295312) (lf 927840484519739420) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16174948559) (lf 963872580610719802) (lf 16174948559) (lf 16174948559)) (node (lf 9445818464107209818288) (lf 137999044821018) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14564139161) (lf 94563637493767) (lf 990896383437815856) (lf 14564139161)) (node (lf 12416622745) (lf 1135032458745249820) (lf 12416622745) (lf 12416622745)) (node (lf 12765696388194831515674) (lf 9371981929517390020684) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1024123) (lf 1044959920871243838) (lf 1024123) (lf 1024123))) (node (node (lf 88255274414894044227608580) (lf 1144016568994218042) (lf 140750776680518) (lf 88255274414894044227608580)) (node (lf 13624729795) (lf 9371909854331165917228) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288199) (lf 9298140915524447191126) (lf 135805324288199) (lf 135805324288199)) (node (lf 3326223) (lf 6493974566855176880140) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 882782499087351820) (lf 1335429)) (node (lf 15503532199) (lf 113257751363589) (lf 15503532199) (lf 15503532199)) (node (lf 98530627489893313900199942) (lf 7527109347266800336942) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642313) (lf 1035947769116541018) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7453250302387237781643) (lf 3359063) (lf 7231862348601457147924) (lf 7453250302387237781643)) (node (lf 26941189349415) (lf 131950321795184) (lf 26941189349415) (lf 26941189349415)) (node (lf 121509793800333) (lf 9371783757939645825076) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 1022401787740766228) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 3359103) (lf 1153022670414479392) (lf 14161240211)) (node (lf 1482805) (lf 1144016568389681180) (lf 1482805) (lf 1482805)) (node (lf 981902380672499858) (lf 8486529196882861523002) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023603) (lf 1022418281489170468) (lf 2023603) (lf 2023603))) (node (node (lf 1946378253) (lf 963865986695086126) (lf 140749300285488) (lf 1946378253)) (node (lf 8389091357) (lf 783720901215895596) (lf 8389091357) (lf 8389091357)) (node (lf 17248788697) (lf 9371927887421373104206) (lf 17248788697) (lf 17248788697)) (node (lf 69826975096895) (lf 124809335406672) (lf 69826975096895) (lf 69826975096895)))) (node (node (node (lf 565253) (lf 3457327) (lf 990876589946519566) (lf 565253)) (node (lf 7046897705) (lf 8053751815) (lf 7046897705) (lf 7046897705)) (node (lf 1646665) (lf 918829989548884014) (lf 1646665) (lf 1646665)) (node (lf 893027) (lf 9372081021903331885156) (lf 893027) (lf 893027))) (node (node (lf 918828891648401540) (lf 3318163) (lf 990906277163565076) (lf 918828891648401540)) (node (lf 131403519221927) (lf 810742494416699420) (lf 131403519221927) (lf 131403519221927)) (node (lf 100949364644900102929465358) (lf 1035926878395613236) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911055) (lf 1130488178931875862) (lf 16040911055) (lf 16040911055))) (node (node (lf 1252047977019793414) (lf 112159246352412) (lf 1153040262600785952) (lf 1252047977019793414)) (node (lf 1098979476296319124) (lf 1080977167783411740) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 103367511432038389123694614) (lf 8412643151291691417676) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7852564533) (lf 1022435873809694758) (lf 7852564533) (lf 7852564533))) (node (node (lf 87971266216078) (lf 1026919677798285319) (lf 1153029269497610302) (lf 87971266216078)) (node (lf 1432213954964701230) (lf 8855274919476792344620) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 843875) (lf 1035945568885194836) (lf 843875) (lf 843875)) (node (lf 17249067249) (lf 127558583386206) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 598033) (lf 3522881) (lf 1153025967741452302) (lf 598033)) (node (lf 3154468875) (lf 117656804851798) (lf 3154468875) (lf 3154468875)) (node (lf 14564270277) (lf 8855401021365870575662) (lf 14564270277) (lf 14564270277)) (node (lf 1941675) (lf 1022407284762116108) (lf 1941675) (lf 1941675))) (node (node (lf 3288473615) (lf 3359083) (lf 891795195900248086) (lf 3288473615)) (node (lf 62125695688721) (lf 927837185984806940) (lf 62125695688721) (lf 62125695688721)) (node (lf 62127843434513) (lf 918836586618650682) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419363537) (lf 1022407285701640218) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3825475609) (lf 138547525812252) (lf 1153018272770555942) (lf 3825475609)) (node (lf 1107989974287270054) (lf 117655797940252) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 66526426865689) (lf 9298122895628379537484) (lf 66526426865689) (lf 66526426865689)) (node (lf 16577781975) (lf 1022424879901212728) (lf 16577781975) (lf 16577781975))) (node (node (lf 11208532131) (lf 1026922978548154426) (lf 120959433162820) (lf 11208532131)) (node (lf 4228259873) (lf 9298086849239174463532) (lf 4228259873) (lf 4228259873)) (node (lf 9003074085041039229124) (lf 126451891093588) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211529) (lf 666609716973174796) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1646761) (lf 3457357) (lf 6789077440436839301140) (lf 1646761)) (node (lf 24741897609229) (lf 125352379449351) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698537163) (lf 9298194936729743179822) (lf 14698537163) (lf 14698537163)) (node (lf 8389501029) (lf 1022405085873045518) (lf 8389501029) (lf 8389501029))) (node (node (lf 14027071633) (lf 3252619) (lf 120956614590490) (lf 14027071633)) (node (lf 1080961229026295952) (lf 1026919677798285340) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 16174948557) (lf 102262635135034) (lf 16174948557) (lf 16174948557)) (node (lf 958547) (lf 1022408385615937568) (lf 958547) (lf 958547))) (node (node (lf 50031738724379) (lf 1026915281966759980) (lf 7305793455477668479024) (lf 50031738724379)) (node (lf 3959840795) (lf 1135033558256893980) (lf 3959840795) (lf 3959840795)) (node (lf 1126020867820241098) (lf 1135019264605880396) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2072827) (lf 1022435875822960708) (lf 2072827) (lf 2072827))) (node (node (lf 99517413531813) (lf 981896877879017548) (lf 120960238469200) (lf 99517413531813)) (node (lf 46734143692867) (lf 9371927868729675431980) (lf 46734143692867) (lf 46734143692867)) (node (lf 9076870068535266394278) (lf 1026938370838528086) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277077) (lf 7969714092754625363980) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 155653) (lf 3277079) (lf 6789194529629104635916) (lf 155653)) (node (lf 8412526037914533249156) (lf 1135019265344110668) (lf 120960775340120) (lf 8412526037914533249156)) (node (lf 97926681079912863791333380) (lf 9298194935630231552044) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500755045) (lf 9371981935014948159574) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1812062219) (lf 3178833) (lf 990876590349172756) (lf 1812062219)) (node (lf 97318390292621) (lf 126451891093509) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 1135002771931463726) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 1022424877082640398) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812111379) (lf 3473785) (lf 7231916398394055458848) (lf 1812111379)) (node (lf 3959840787) (lf 1144013269854748700) (lf 3959840787) (lf 3959840787)) (node (lf 1728595) (lf 8486466146488078221370) (lf 1728595) (lf 1728595)) (node (lf 811059) (lf 1022425977802244128) (lf 811059) (lf 811059))) (node (node (lf 12550627467) (lf 1135001673023848492) (lf 891809489551409200) (lf 12550627467)) (node (lf 1126002723126591642) (lf 138546787581980) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14832853197) (lf 1144027563506171982) (lf 14832853197) (lf 14832853197)) (node (lf 1711436586065756268) (lf 1044959921273897028) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1597575) (lf 3326245) (lf 1044956069225103372) (lf 1597575)) (node (lf 8486285992611741450374) (lf 1144027563506122757) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127007486189767) (lf 8412553062806469427246) (lf 127007486189767) (lf 127007486189767)) (node (lf 132506789404873) (lf 9372026973210245202010) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 80999653353768227677749252) (lf 3227993) (lf 1153018271562596372) (lf 80999653353768227677749252)) (node (lf 34637904994319) (lf 138546787581957) (lf 34637904994319) (lf 34637904994319)) (node (lf 8707854107422429315212) (lf 1144013269855010868) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735143) (lf 1022418280415428628) (lf 8523735143) (lf 8523735143))) (node (node (lf 83417800140907063963435012) (lf 3506559) (lf 1153025968949411872) (lf 83417800140907063963435012)) (node (lf 3825639461) (lf 1026932871938015260) (lf 3825639461) (lf 3825639461)) (node (lf 102762974708232082422267924) (lf 8855473085556978401338) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1728691) (lf 936838890701586468) (lf 1728691) (lf 1728691))) (node (node (lf 10805797015) (lf 1135002772535476270) (lf 1153025970560024632) (lf 10805797015)) (node (lf 1024045) (lf 8043591158634331406380) (lf 1024045) (lf 1024045)) (node (lf 17248755921) (lf 9371972923417646891086) (lf 17248755921) (lf 17248755921)) (node (lf 14093884496544365527102) (lf 124809335472216) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 122887) (lf 3309875) (lf 1153011674090078222) (lf 122887)) (node (lf 11879653541) (lf 139646433132551) (lf 11879653541) (lf 11879653541)) (node (lf 5436416069) (lf 8412643134799017001006) (lf 5436416069) (lf 5436416069)) (node (lf 909387) (lf 1144040757646000230) (lf 909387) (lf 909387))) (node (node (lf 9961593105863934074886) (lf 3424613) (lf 140752253517844) (lf 9961593105863934074886)) (node (lf 7010555477762724118670) (lf 963864884028997660) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912858267791) (lf 9372026952319524274228) (lf 114912858267791) (lf 114912858267791)) (node (lf 9372026984762097385646) (lf 1022424877619511318) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14429642899) (lf 117656804573212) (lf 1153049058693939232) (lf 14429642899)) (node (lf 12416606359) (lf 119852807913500) (lf 12416606359) (lf 12416606359)) (node (lf 135804116066455) (lf 963882476215369804) (lf 135804116066455) (lf 135804116066455)) (node (lf 138554908639412) (lf 1022418282294476848) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1318945) (lf 1135006071070359604) (lf 1044939574134685758) (lf 1318945)) (node (lf 140200551866543) (lf 918828887621337132) (lf 140200551866543) (lf 140200551866543)) (node (lf 1859779) (lf 1026940568519524436) (lf 1859779) (lf 1859779)) (node (lf 3195139) (lf 7010402336126691033100) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1384583) (lf 3227973) (lf 990900779202691086) (lf 1384583)) (node (lf 12550774955) (lf 1026940570734198874) (lf 12550774955) (lf 12550774955)) (node (lf 8560262142083443769540) (lf 8486484154289517969454) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1859787) (lf 1022424876948422668) (lf 1859787) (lf 1859787))) (node (node (lf 3288604689) (lf 3285391) (lf 6493974574551758274586) (lf 3288604689)) (node (lf 97318524526761) (lf 1035923578652311580) (lf 97318524526761) (lf 97318524526761)) (node (lf 12396716465226540220432) (lf 8043708259921224646714) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 141303419314385) (lf 1022424877887946778) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12416393367) (lf 810742499852582956) (lf 7674674293757002055728) (lf 12416393367)) (node (lf 1515577) (lf 1080983764853276700) (lf 1515577) (lf 1515577)) (node (lf 14564384921) (lf 9298140910026889052236) (lf 14564384921) (lf 14564384921)) (node (lf 66528440164409) (lf 1044959920468590648) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 1351717) (lf 102263507845178) (lf 990906280519008326) (lf 1351717)) (node (lf 1441185969377509408) (lf 94566053740588) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1892455) (lf 1144046255204073556) (lf 1892455) (lf 1892455)) (node (lf 3195149) (lf 5903651734897633214476) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 155659) (lf 3195163) (lf 990888684440387596) (lf 155659)) (node (lf 10846892702916925472774) (lf 963883579015348302) (lf 17181671518) (lf 10846892702916925472774)) (node (lf 918844288368394372) (lf 9372026947921477763116) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 62129454243881) (lf 1135024762164019286) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11476770955) (lf 3293521) (lf 7010483405318030360596) (lf 11476770955)) (node (lf 792728653582860428) (lf 1135033558256893957) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12249124496039062568972) (lf 837768492375031860) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175177901) (lf 1022435872199081998) (lf 16175177901) (lf 16175177901))) (node (node (lf 10134659219) (lf 3375485) (lf 792721501656055840) (lf 10134659219)) (node (lf 12148170915) (lf 963872580610506780) (lf 12148170915) (lf 12148170915)) (node (lf 6107586627) (lf 9371909862027747311674) (lf 6107586627) (lf 6107586627)) (node (lf 2056437) (lf 124809335013408) (lf 2056437) (lf 2056437))) (node (node (lf 120409073868939) (lf 837765197128482862) (lf 936845485825196080) (lf 120409073868939)) (node (lf 483357) (lf 7527055302971760164908) (lf 483357) (lf 483357)) (node (lf 138553297944780) (lf 8855401038958056620110) (lf 138553297944780) (lf 138553297944780)) (node (lf 139104664527069) (lf 1022435875957178438) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1335443) (lf 3260711) (lf 990873291411587086) (lf 1335443)) (node (lf 3825541159) (lf 117656670355540) (lf 3825541159) (lf 3825541159)) (node (lf 127008023044291) (lf 9297996778346138517550) (lf 127008023044291) (lf 127008023044291)) (node (lf 1080992019110461640) (lf 1035953266674679908) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 95117487743115) (lf 3391835) (lf 855765299369590804) (lf 95117487743115)) (node (lf 91277957880799342247591950) (lf 139646903238776) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 44535523106831) (lf 981883682867068980) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735087) (lf 1022435872601735188) (lf 8523735087) (lf 8523735087))) (node (node (lf 83572884127876) (lf 95666437472284) (lf 1153029267484344352) (lf 83572884127876)) (node (lf 101716973740197) (lf 1135019264605519900) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232775721031) (lf 1080966173204283450) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121131109) (lf 1044959919126413348) (lf 8121131109) (lf 8121131109))) (node (node (lf 12819112087) (lf 918833288956182580) (lf 990910677626060856) (lf 12819112087)) (node (lf 8389042205) (lf 7527109346167288709164) (lf 8389042205) (lf 8389042205)) (node (lf 140752254075088) (lf 9371981930616901648462) (lf 140752254075088) (lf 140752254075088)) (node (lf 1153061709118619886) (lf 140751984681048) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 1171591) (lf 3359035) (lf 792711606051405838) (lf 1171591)) (node (lf 15637815465) (lf 1026938371710943318) (lf 15637815465) (lf 15637815465)) (node (lf 7047094345) (lf 1026916379263664174) (lf 7047094345) (lf 7047094345)) (node (lf 1007659) (lf 9372081028500401651824) (lf 1007659) (lf 1007659))) (node (node (lf 13892706443) (lf 3408231) (lf 6493974572352735019030) (lf 13892706443)) (node (lf 8781505959783715618958) (lf 1080958476085461020) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 936862535504150670) (lf 7600977394952135344186) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 62129454063665) (lf 1130517865746268182) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1677910037) (lf 125353386082332) (lf 1153022670682914852) (lf 1677910037)) (node (lf 12416508055) (lf 8053751836) (lf 12416508055) (lf 12416508055)) (node (lf 9076770979996205891734) (lf 112158239785036) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147479) (lf 1130517867491098672) (lf 8121147479) (lf 8121147479))) (node (node (lf 1335331) (lf 927843786745823290) (lf 891820484667686980) (lf 1335331)) (node (lf 2089151) (lf 918828890037256236) (lf 2089151) (lf 2089151)) (node (lf 107598678076773038304280644) (lf 1144034160575987796) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3416479) (lf 5682263784414951669772) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1384581) (lf 3162439) (lf 990910674807488526) (lf 1384581)) (node (lf 11745452171) (lf 1135026961791287386) (lf 11745452171) (lf 11745452171)) (node (lf 6107553867) (lf 9371927869829187059758) (lf 6107553867) (lf 6107553867)) (node (lf 1663147) (lf 124809334849548) (lf 1663147) (lf 1663147))) (node (node (lf 10805715087) (lf 3457393) (lf 990879889286758426) (lf 10805715087)) (node (lf 132503030849681) (lf 1144009971319816220) (lf 132503030849681) (lf 132503030849681)) (node (lf 132505178595533) (lf 927843785873408058) (lf 132505178595533) (lf 132505178595533)) (node (lf 9445818464107210014928) (lf 124809334964250) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14563877013) (lf 927836090164428844) (lf 1153022671488221232) (lf 14563877013)) (node (lf 8120639513) (lf 1035953265466703900) (lf 8120639513) (lf 8120639513)) (node (lf 12765696389844703002698) (lf 8855473095452583051340) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 13872496543863466033208) (lf 1022431477373730878) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 88253503491431971867082756) (lf 1135009369000722439) (lf 120959567380550) (lf 88253503491431971867082756)) (node (lf 13356277955) (lf 8855401020266358947884) (lf 13356277955) (lf 13356277955)) (node (lf 108202919607636519910162470) (lf 8486484176279750525014) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3211535) (lf 7969687071156861091852) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277089) (lf 855760901323079692) (lf 77978150488493595035746308)) (node (lf 11342766243) (lf 1035941172919189582) (lf 11342766243) (lf 11342766243)) (node (lf 1026932878649892996) (lf 6862999539014284247086) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 62129454227497) (lf 1026940569861783642) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 13624270987) (lf 3424597) (lf 720657310548230164) (lf 13624270987)) (node (lf 1062944631225090188) (lf 1144040757645852677) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724033677) (lf 8486340042399976734772) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980484301) (lf 140752723230734) (lf 16980484301) (lf 16980484301))) (node (node (lf 10403111059) (lf 3473789) (lf 7969822190140798730272) (lf 10403111059)) (node (lf 1466515) (lf 1080966172666970140) (lf 1466515) (lf 1466515)) (node (lf 14430134419) (lf 981886981401952314) (lf 14430134419) (lf 14430134419)) (node (lf 2056439) (lf 140752723378208) (lf 2056439) (lf 2056439))) (node (node (lf 2214830107) (lf 927837189676056622) (lf 120958090985520) (lf 2214830107)) (node (lf 8389091381) (lf 8043564137036567134252) (lf 8389091381) (lf 8389091381)) (node (lf 69825364418639) (lf 8486484171881704013902) (lf 69825364418639) (lf 69825364418639)) (node (lf 1153060609606910172) (lf 140752723689542) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 106501) (lf 3457325) (lf 990874390923231246) (lf 106501)) (node (lf 7046766629) (lf 131950321729620) (lf 7046766629) (lf 7046766629)) (node (lf 8486466154191170060422) (lf 7896125293534955274286) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080992019110232232) (lf 9372026978707803340900) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 774698310208405636) (lf 3539291) (lf 1153029266679037972) (lf 774698310208405636)) (node (lf 97318524510351) (lf 1144052852273938439) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232104501263) (lf 1026919679140855860) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175194319) (lf 1044959918052671508) (lf 16175194319) (lf 16175194319))) (node (node (lf 1237015) (lf 102263507337244) (lf 8560226086891635212320) (lf 1237015)) (node (lf 134702322458773) (lf 981897974504865820) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215151174) (lf 1144016568390189114) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389566549) (lf 1022424878693253158) (lf 8389566549) (lf 8389566549))) (node (node (lf 12819062927) (lf 963869285229969460) (lf 7969876249829001691198) (lf 12819062927)) (node (lf 8523341883) (lf 8043618180232095678508) (lf 8523341883) (lf 8523341883)) (node (lf 140751985574048) (lf 1135020364117508174) (lf 140751985574048) (lf 140751985574048)) (node (lf 1148555360443678910) (lf 127558584336488) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 139271) (lf 3375425) (lf 7231979438893234110478) (lf 139271)) (node (lf 3959791659) (lf 1080981567239487574) (lf 3959791659) (lf 3959791659)) (node (lf 14564270279) (lf 1144009971320127534) (lf 14564270279) (lf 14564270279)) (node (lf 1941731) (lf 1022399588180606988) (lf 1941731) (lf 1941731))) (node (node (lf 1187857) (lf 3211625) (lf 8560009908611962896406) (lf 1187857)) (node (lf 62125695688749) (lf 810743593928343580) (lf 62125695688749) (lf 62125695688749)) (node (lf 1071970524325265550) (lf 8412634134196832010298) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13577312605488242360368) (lf 1044959918186889238) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 2214797333) (lf 8926461980) (lf 990899681167441956) (lf 2214797333)) (node (lf 12819161239) (lf 1026938369496236060) (lf 12819161239) (lf 12819161239)) (node (lf 66526426882133) (lf 8486466156383682871372) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114783975) (lf 1044959919931719728) (lf 17114783975) (lf 17114783975))) (node (node (lf 3422871587) (lf 102263641767994) (lf 1153035866970128452) (lf 3422871587)) (node (lf 516129) (lf 7896134299634698403884) (lf 516129) (lf 516129)) (node (lf 134705812644005) (lf 1135032458745249876) (lf 134705812644005) (lf 134705812644005)) (node (lf 3547567) (lf 7231790286609372577804) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646737) (lf 3342663) (lf 140747018584078) (lf 1646737)) (node (lf 1417261) (lf 1035953267681312868) (lf 1417261) (lf 1417261)) (node (lf 14698520779) (lf 9371972905825460846638) (lf 14698520779) (lf 14698520779)) (node (lf 8389533805) (lf 1022398488803180558) (lf 8389533805) (lf 8389533805))) (node (node (lf 11879456909) (lf 3391859) (lf 990899680496353306) (lf 11879456909)) (node (lf 1080961229026328744) (lf 98961684070428) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14027448465) (lf 981886979388637242) (lf 14027448465) (lf 14027448465)) (node (lf 9445818464106941382832) (lf 1044959918455324698) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1269787) (lf 963864887183458348) (lf 855780692532379696) (lf 1269787)) (node (lf 101716906541208) (lf 1144039658134208540) (lf 101716906541208) (lf 101716906541208)) (node (lf 104576584825607806998102042) (lf 1080976068808933452) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1040507) (lf 140752723623998) (lf 1040507) (lf 1040507))) (node (node (lf 99517413499043) (lf 927853682350473292) (lf 990910679236673616) (lf 99517413499043)) (node (lf 14161600707) (lf 8855419034664868462636) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 9371927891819419615318) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178773) (lf 6789122472035066576908) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 1153029266142167052) (lf 1597573)) (node (lf 11745419427) (lf 113258624122958) (lf 11745419427) (lf 11745419427)) (node (lf 98531217785703672605851654) (lf 7600896323561772761134) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642281) (lf 9298194960918998990938) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1155085) (lf 3424599) (lf 6789194534027151147028) (lf 1155085)) (node (lf 34637904994347) (lf 131950456012912) (lf 34637904994347) (lf 34637904994347)) (node (lf 8707854109071898132676) (lf 9298086853637220974644) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584211047) (lf 1022405086275698708) (lf 7584211047) (lf 7584211047))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 7674701306558673305632) (lf 7748434236364146507923)) (node (lf 31339638579237) (lf 927853678659469340) (lf 31339638579237) (lf 31339638579237)) (node (lf 48933972369477) (lf 8855464078357723643962) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056419) (lf 1022424878559035428) (lf 2056419) (lf 2056419))) (node (node (lf 18143888187405) (lf 1035923580733145134) (lf 1153049059767681072) (lf 18143888187405)) (node (lf 434221) (lf 9297942734051098345516) (lf 434221) (lf 434221)) (node (lf 14832836769) (lf 8486529207877977800782) (lf 14832836769) (lf 14832836769)) (node (lf 69826438225983) (lf 124808529166416) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1155205) (lf 3309873) (lf 6493974567954688507918) (lf 1155205)) (node (lf 11342766245) (lf 138547391594580) (lf 11342766245) (lf 11342766245)) (node (lf 4899528773) (lf 9298077843139431333934) (lf 4899528773) (lf 4899528773)) (node (lf 893003) (lf 1080990362460094566) (lf 893003) (lf 893003))) (node (node (lf 1171471) (lf 3342687) (lf 936830092662407188) (lf 1171471)) (node (lf 105015240155279) (lf 837764092583575580) (lf 105015240155279) (lf 105015240155279)) (node (lf 100949364644899552838074382) (lf 9298194940028278063156) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040911023) (lf 1022405086409916438) (lf 16040911023) (lf 16040911023))) (node (node (lf 118207768879251) (lf 113258623778844) (lf 120957017243680) (lf 118207768879251)) (node (lf 9002839869819446395028) (lf 113257751363612) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748167) (lf 8486430127586663841868) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852433461) (lf 1130522264866586662) (lf 7852433461) (lf 7852433461))) (node (node (lf 104464343318678) (lf 1035926879268028468) (lf 990906279982137406) (lf 104464343318678)) (node (lf 12819325103) (lf 837764096744439852) (lf 12819325103) (lf 12819325103)) (node (lf 811075) (lf 1080981565829988436) (lf 811075) (lf 811075)) (node (lf 17249050865) (lf 17180680286) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 335897) (lf 3547567) (lf 7305793436785970806798) (lf 335897)) (node (lf 3959775267) (lf 1135024762768031830) (lf 3959775267) (lf 3959775267)) (node (lf 15638012101) (lf 963865985822670894) (lf 15638012101) (lf 15638012101)) (node (lf 1958115) (lf 1022408384273760268) (lf 1958115) (lf 1958115))) (node (node (lf 5435957263) (lf 3391851) (lf 990906277297782806) (lf 5435957263)) (node (lf 7583703085) (lf 95663149137948) (lf 7583703085) (lf 7583703085)) (node (lf 62127843418129) (lf 9298077849736501100602) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419363505) (lf 1022408385213284378) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5972959257) (lf 139646903238684) (lf 8560118003799113007142) (lf 5972959257)) (node (lf 1107989974287270038) (lf 1135024762163740700) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 12691760790363645214744) (lf 9371909871923351961676) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2023655) (lf 1022425979412856888) (lf 2023655) (lf 2023655))) (node (node (lf 11476967587) (lf 1035930177802911802) (lf 140752253911108) (lf 11476967587)) (node (lf 466993) (lf 9371873825534146887724) (lf 466993) (lf 466993)) (node (lf 9003074085041039229092) (lf 1135033558256894036) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227913) (lf 8559955859918876213260) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7379454317793767374980) (lf 3490125) (lf 7969669061156398088212) (lf 7379454317793767374980)) (node (lf 26941055082509) (lf 1135032459349426276) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893197963) (lf 9371981913024715604014) (lf 13893197963) (lf 13893197963)) (node (lf 7315693645) (lf 1022407284896333838) (lf 7315693645) (lf 7315693645))) (node (node (lf 14027202705) (lf 3375481) (lf 140752253567002) (lf 14027202705)) (node (lf 1080961228892078224) (lf 1035926877187244060) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14027432081) (lf 1135009369000935482) (lf 14027432081) (lf 14027432081)) (node (lf 974947) (lf 1022413883174158368) (lf 974947) (lf 974947))) (node (node (lf 50031738707979) (lf 1035922481221517356) (lf 7674728336952530599984) (lf 50031738707979)) (node (lf 32439015923739) (lf 1144040757645852700) (lf 32439015923739) (lf 32439015923739)) (node (lf 1126020867820241050) (lf 9372081008709192351820) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2089211) (lf 1130522266879852612) (lf 2089211) (lf 2089211))) (node (node (lf 125906229469349) (lf 1080976069681348684) (lf 1044956073788506192) (lf 125906229469349)) (node (lf 55531042021443) (lf 8855464070661142249516) (lf 55531042021443) (lf 55531042021443)) (node (lf 9076843046387410583718) (lf 9298185951520720978006) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3326229) (lf 990879888347234316) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 90119) (lf 3293463) (lf 7010555458514021908492) (lf 90119)) (node (lf 8412526040113556504708) (lf 1144026464464650316) (lf 1044956074325377112) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 9371981911925203976236) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731273498665) (lf 1080981566367072342) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 2885902347) (lf 3211601) (lf 1153006176934510612) (lf 2885902347)) (node (lf 95119232770189) (lf 126452763656294) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124497688531386436) (lf 9372080992216517935150) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16175177957) (lf 1022425976594284558) (lf 16175177957) (lf 16175177957))) (node (node (lf 3422724115) (lf 3506553) (lf 7674638256163890004000) (lf 3422724115)) (node (lf 11289668610479358230546) (lf 918836583665713180) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 5839167571) (lf 8855401027962940342330) (lf 5839167571) (lf 5839167571)) (node (lf 679987) (lf 1022431475360464928) (lf 679987) (lf 679987))) (node (node (lf 14698111115) (lf 1135001673158066220) (lf 1153030368069730352) (lf 14698111115)) (node (lf 9224227823600260169882) (lf 139646433427484) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353243) (lf 8043744299713359953998) (lf 16980353243) (lf 16980353243)) (node (lf 141304224719085) (lf 140752723673156) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1204363) (lf 3162407) (lf 140752253452300) (lf 1204363)) (node (lf 1384489) (lf 1144027563976278094) (lf 1384489) (lf 1384489)) (node (lf 127008023060679) (lf 8486340039101441851438) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404841) (lf 1135026961187274842) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 81000833945388945089052676) (lf 3277145) (lf 990893083023835156) (lf 81000833945388945089052676)) (node (lf 34637770743823) (lf 138547391594616) (lf 34637770743823) (lf 34637770743823)) (node (lf 8707854109071898083468) (lf 9298122882434240004148) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449927759) (lf 1022424877485293588) (lf 7449927759) (lf 7449927759))) (node (node (lf 83418980732527781374738436) (lf 3539327) (lf 7674728328156437577760) (lf 83418980732527781374738436)) (node (lf 3825639445) (lf 1035940071326973980) (lf 3825639445) (lf 3825639445)) (node (lf 12544308434414017740820) (lf 1035930176930496570) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9224480056518695862450) (lf 1022435873675477028) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805797007) (lf 1135002771930857479) (lf 990899682509619256) (lf 10805797007)) (node (lf 1024029) (lf 8412526040109193527340) (lf 1024029) (lf 1024029)) (node (lf 14564335777) (lf 8855473096552094679118) (lf 14564335777) (lf 14564335777)) (node (lf 115457101795695841518534718) (lf 124809066037336) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 188423) (lf 3178809) (lf 1153012773601722382) (lf 188423)) (node (lf 12416524453) (lf 139647037456468) (lf 12416524453) (lf 12416524453)) (node (lf 5973286981) (lf 8486430111093989425198) (lf 5973286981) (lf 5973286981)) (node (lf 909355) (lf 9372081023002843512934) (lf 909355) (lf 909355))) (node (node (lf 11745239183) (lf 3457381) (lf 140747421237268) (lf 11745239183)) (node (lf 8781505959783715651750) (lf 981879282806915100) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 113813078204559) (lf 1135006070466347060) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 1130511268676403222) (lf 1974385) (lf 1974385))) (node (node (lf 14429642899) (lf 119855693643804) (lf 6789194542823244169252) (lf 14429642899)) (node (lf 12819308711) (lf 125351037141020) (lf 12819308711) (lf 12819308711)) (node (lf 1108004270019068102) (lf 1026932871938080844) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2023543) (lf 1022424879364341808) (lf 2023543) (lf 2023543))) (node (node (lf 1297054836503805968) (lf 1144013270325116980) (lf 140750239809598) (lf 1297054836503805968)) (node (lf 17114325179) (lf 7896125292435443646508) (lf 17114325179) (lf 17114325179)) (node (lf 1859747) (lf 1035947767908483156) (lf 1859747) (lf 1859747)) (node (lf 3227907) (lf 7305550241306580729868) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1646727) (lf 3260741) (lf 1153030365788028942) (lf 1646727)) (node (lf 11611234443) (lf 1035947769988956250) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 8855419035764380090414) (lf 1663051) (lf 1663051)) (node (lf 1859755) (lf 1022425976460066828) (lf 1859755) (lf 1859755))) (node (node (lf 5436088337) (lf 3375473) (lf 6789122479731647971354) (lf 5436088337)) (node (lf 97318524526737) (lf 1080959575597105180) (lf 97318524526737) (lf 97318524526737)) (node (lf 12396716465226540187664) (lf 8412643141396086767674) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 141303419314353) (lf 1022425977399590938) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14563877015) (lf 837764097616855084) (lf 7969822198936891752496) (lf 14563877015)) (node (lf 8120639541) (lf 119854821228572) (lf 8120639541) (lf 8120639541)) (node (lf 119311374549144) (lf 8486529206778466173004) (lf 119311374549144) (lf 119311374549144)) (node (lf 66527500640313) (lf 140749837197368) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 55528357404707) (lf 102263642062906) (lf 1153035867104346182) (lf 55528357404707)) (node (lf 1597507) (lf 1135001672419541036) (lf 1597507) (lf 1597507)) (node (lf 57731273252903) (lf 138546787582036) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244301) (lf 6493947545257412608012) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548875) (lf 3178785) (lf 8560081960708442816524) (lf 548875)) (node (lf 88859811084653856798556166) (lf 981897977390645326) (lf 140753059414120) (lf 88859811084653856798556166)) (node (lf 8412634141899923931268) (lf 1135001672419835948) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500754985) (lf 9372081014206750490710) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13624254603) (lf 3342673) (lf 7674566191972782178324) (lf 13624254603)) (node (lf 1062946280693907620) (lf 1135033558861054054) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12249124497688531337228) (lf 7896044232040197341236) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16980484325) (lf 124809334865934) (lf 16980484325) (lf 16980484325))) (node (node (lf 10403094675) (lf 3391869) (lf 8560081971703559094304) (lf 10403094675)) (node (lf 12148170899) (lf 981886979388424220) (lf 12148170899) (lf 12148170899)) (node (lf 6107586579) (lf 8412697184591615311930) (lf 6107586579) (lf 6107586579)) (node (lf 2007267) (lf 138003474546720) (lf 2007267) (lf 2007267))) (node (node (lf 981886983751221386) (lf 837765192095219719) (lf 1153035865627951152) (lf 981886983751221386)) (node (lf 1024059) (lf 7600842279266732589100) (lf 1024059) (lf 1024059)) (node (lf 52232909938767) (lf 963883578008715342) (lf 52232909938767) (lf 52232909938767)) (node (lf 9445872513900345131228) (lf 124809335324742) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1597587) (lf 3309863) (lf 666610816484802574) (lf 1597587)) (node (lf 7046766631) (lf 119855693643860) (lf 7046766631) (lf 7046766631)) (node (lf 127008023109831) (lf 9371783754641110941742) (lf 127008023109831) (lf 127008023109831)) (node (lf 1080992019110461608) (lf 9298194966416557129828) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 112709673787531) (lf 3440987) (lf 1153025968144105492) (lf 112709673787531)) (node (lf 91277957943850287122169870) (lf 139646433427463) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 61029271347279) (lf 9298140896832749518900) (lf 61029271347279) (lf 61029271347279)) (node (lf 7449731119) (lf 124809334915092) (lf 7449731119) (lf 7449731119))) (node (node (lf 810731505810817156) (lf 95666571690012) (lf 7969930276531855818784) (lf 810731505810817156)) (node (lf 101716973625493) (lf 1144026463994478620) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232775720983) (lf 9298239979323086733370) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121131093) (lf 140752723410980) (lf 8121131093) (lf 8121131093))) (node (node (lf 12819112079) (lf 927840488210939956) (lf 1153040264211398712) (lf 12819112079)) (node (lf 8388976669) (lf 7600896322462261133356) (lf 8388976669) (lf 8388976669)) (node (lf 120960776274080) (lf 1080977168320561230) (lf 120960776274080) (lf 120960776274080)) (node (lf 9445881521099734106302) (lf 140752723837016) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1237127) (lf 3522875) (lf 8560081961807954444302) (lf 1237127)) (node (lf 15637881001) (lf 1026938371845161046) (lf 15637881001) (lf 15637881001)) (node (lf 7047159881) (lf 1080959575597416494) (lf 7047159881) (lf 7047159881)) (node (lf 614443) (lf 1144052852273938552) (lf 614443) (lf 614443))) (node (node (lf 113811198697611) (lf 3424615) (lf 6789122477532624715798) (lf 113811198697611)) (node (lf 8781505959233624260750) (lf 94566053412892) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781587041621250719886) (lf 918836584202731578) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13577312605488510992464) (lf 1022435872735952918) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2214797335) (lf 126452897726492) (lf 7674701308757696561188) (lf 2214797335)) (node (lf 16577405095) (lf 138546787287068) (lf 16577405095) (lf 16577405095)) (node (lf 1108004270018969750) (lf 1135019264605585484) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8523800679) (lf 1022435874480783408) (lf 8523800679) (lf 8523800679))) (node (node (lf 2617548835) (lf 927843783054671879) (lf 7969930296323065118788) (lf 2617548835)) (node (lf 17114325167) (lf 9298077842039919706156) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076773038304280612) (lf 1035953265466703956) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3449251) (lf 5903624713299868942348) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1646725) (lf 3227975) (lf 972855591146553358) (lf 1646725)) (node (lf 12550758563) (lf 1144034161046044762) (lf 12550758563) (lf 12550758563)) (node (lf 6107521091) (lf 8486529190285791756334) (lf 6107521091) (lf 6107521091)) (node (lf 9224444023323630321834) (lf 124803965763596) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11879456911) (lf 3482023) (lf 1153009475872096282) (lf 11879456911)) (node (lf 132503030833321) (lf 837768490630152220) (lf 132503030833321) (lf 132503030833321)) (node (lf 114912858316945) (lf 9298086856935755857978) (lf 114912858316945) (lf 114912858316945)) (node (lf 9445818464107210014896) (lf 138003474497562) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12416458905) (lf 927836090298646572) (lf 7305766433879904206896) (lf 12416458905)) (node (lf 11511308765289616048152) (lf 1080989262411497500) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12765696389844703002650) (lf 1035940072535146572) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 13872496543862660726840) (lf 124809335259198) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 88255274378863047984037892) (lf 1135009369739460666) (lf 1044956073117417542) (lf 88255274378863047984037892)) (node (lf 13624713411) (lf 963864886311043116) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563297027211302) (lf 8855419057754612645974) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244303) (lf 990876589812301836) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1138821) (lf 3326241) (lf 7305793435686459179020) (lf 1138821)) (node (lf 11745435815) (lf 1080977169192976462) (lf 11745435815) (lf 11745435815)) (node (lf 1630279) (lf 9297969756748374245422) (lf 1630279) (lf 1630279)) (node (lf 66527500738633) (lf 9298185953719744233562) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11476885643) (lf 3473749) (lf 8560009907512451268628) (lf 11476885643)) (node (lf 1062946280693858444) (lf 1144040758115811430) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510062301325) (lf 837768494790950964) (lf 121510062301325) (lf 121510062301325)) (node (lf 16980484269) (lf 140754333843470) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161207443) (lf 3506557) (lf 990893083829141536) (lf 14161207443)) (node (lf 12550824099) (lf 102262634922012) (lf 12550824099) (lf 12550824099)) (node (lf 14698569923) (lf 9298140900131284402234) (lf 14698569923) (lf 14698569923)) (node (lf 2023651) (lf 1022408385884373028) (lf 2023651) (lf 2023651))) (node (node (lf 15944730714125) (lf 927837189810274350) (lf 140752253747248) (lf 15944730714125)) (node (lf 3959791645) (lf 8412499018511429255212) (lf 3959791645) (lf 3959791645)) (node (lf 1576329145188270158) (lf 8855419053356566134862) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 1139548161054703836) (lf 1022435876628267088) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 172037) (lf 3359023) (lf 675618015739559950) (lf 172037)) (node (lf 3825606697) (lf 131950455947348) (lf 3825606697) (lf 3825606697)) (node (lf 8486466157489772093574) (lf 8412634127599762243630) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1080992018976014504) (lf 1135032458745413732) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 918813498284261508) (lf 3162463) (lf 7674737328758622568468) (lf 918813498284261508)) (node (lf 105015240155303) (lf 1144052852877934716) (lf 105015240155303) (lf 105015240155303)) (node (lf 100949364644900102929465414) (lf 9298185932829023305780) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194287) (lf 140752723279892) (lf 16175194287) (lf 16175194287))) (node (node (lf 1252013892092182534) (lf 102258473926663) (lf 972865486751203360) (lf 1252013892092182534)) (node (lf 828761849185206420) (lf 1026933971449659420) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 103367511432038939215151126) (lf 9372080998813587701818) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566517) (lf 1022425978204897318) (lf 8389566517) (lf 8389566517))) (node (node (lf 12819030159) (lf 981883683739484212) (lf 990899682912272446) (lf 12819030159)) (node (lf 8523341871) (lf 8412553061706957799468) (lf 8523341871) (lf 8523341871)) (node (lf 1153042465383121056) (lf 1144027563506466894) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 141304359002353) (lf 17181671523) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 204817) (lf 3440961) (lf 7674701296663068655630) (lf 204817)) (node (lf 3154468899) (lf 1080981567373705302) (lf 3154468899) (lf 3154468899)) (node (lf 15638012103) (lf 8043744282121173909550) (lf 15638012103) (lf 15638012103)) (node (lf 2056429) (lf 1022401787203895308) (lf 2056429) (lf 2056429))) (node (node (lf 1140973581) (lf 3309929) (lf 7231916392896497319958) (lf 1140973581)) (node (lf 3288719377) (lf 837765192095219740) (lf 3288719377) (lf 3288719377)) (node (lf 1712209) (lf 8486421110491804434490) (lf 1712209) (lf 1712209)) (node (lf 13577312604388730732592) (lf 140752723296278) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 3825410069) (lf 9060679708) (lf 6789194543922755797030) (lf 3825410069)) (node (lf 16577257623) (lf 1035945568885194780) (lf 16577257623) (lf 16577257623)) (node (lf 48934106603545) (lf 8855401037858544992332) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114783959) (lf 140752723509296) (lf 17114783959) (lf 17114783959))) (node (node (lf 3422904355) (lf 963872583764852794) (lf 8560262135479863541828) (lf 3422904355)) (node (lf 4228325425) (lf 8043708252224643252268) (lf 4228325425) (lf 4228325425)) (node (lf 128108474179749) (lf 1144039658134208596) (lf 128108474179749) (lf 128108474179749)) (node (lf 3383707) (lf 7674512144379207122956) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1384601) (lf 3375437) (lf 1153049057485979662) (lf 1384601)) (node (lf 26941055131685) (lf 1080989263820882020) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980235) (lf 8855473078959908634670) (lf 13758980235) (lf 13758980235)) (node (lf 7584194637) (lf 1022399588314824718) (lf 7584194637) (lf 7584194637))) (node (node (lf 14026940557) (lf 3424627) (lf 990906277566218266) (lf 14026940557)) (node (lf 8855234388183685070992) (lf 963869282075574300) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 132505178595473) (lf 1035930175722389562) (lf 132505178595473) (lf 132505178595473)) (node (lf 9445818463007429755056) (lf 140752723329050) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 50029725442067) (lf 963864887317676076) (lf 8560145030894435418160) (lf 50029725442067)) (node (lf 1531963) (lf 1080990361923141660) (lf 1531963) (lf 1531963)) (node (lf 121510733439131) (lf 9298239989218691383372) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007707) (lf 1022425980218163268) (lf 1007707) (lf 1007707))) (node (node (lf 125905692565667) (lf 963882479369502796) (lf 972891875030270032) (lf 125905692565667)) (node (lf 8338874188302428700867) (lf 981879284820557868) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143297191) (lf 8486529212276024311894) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195157) (lf 7010483400919983849484) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138823) (lf 3227941) (lf 972854491634925580) (lf 1138823)) (node (lf 127005338427555) (lf 113257751363591) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217821732469624815622) (lf 837765193840148526) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751488355205487591464) (lf 9371981937213971415130) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 42333143965709) (lf 3490135) (lf 7010555462912068419604) (lf 42333143965709)) (node (lf 26941189349391) (lf 1135039056419192944) (lf 26941189349391) (lf 26941189349391)) (node (lf 8117504253868195217548) (lf 963869282075836468) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523751535) (lf 1022407285298987028) (lf 8523751535) (lf 8523751535))) (node (node (lf 1220629) (lf 3408255) (lf 7969849211738563002400) (lf 1220629)) (node (lf 31339638579221) (lf 112155823800348) (lf 31339638579221) (lf 31339638579221)) (node (lf 48933972254741) (lf 1026922977675739194) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056403) (lf 1022425978070679588) (lf 2056403) (lf 2056403))) (node (node (lf 2214830101) (lf 1080959577006932014) (lf 7674701319752812838968) (lf 2214830101)) (node (lf 434205) (lf 9371729710346070769708) (lf 434205) (lf 434205)) (node (lf 17248788689) (lf 8855464089352839921742) (lf 17248788689) (lf 17248788689)) (node (lf 14093884496544902529118) (lf 138002668699728) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1220741) (lf 3162419) (lf 7674566188674247294990) (lf 1220741)) (node (lf 11879653543) (lf 138547525812308) (lf 11879653543) (lf 11879653543)) (node (lf 5436416071) (lf 9371864819434403758126) (lf 5436416071) (lf 5436416071)) (node (lf 892971) (lf 9298240003512342544486) (lf 892971) (lf 892971))) (node (node (lf 43433863553039) (lf 3514795) (lf 990910675210141716) (lf 43433863553039)) (node (lf 105015105904783) (lf 918828887084204060) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912858300615) (lf 9371981916323250487348) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114718415) (lf 1130491477466808342) (lf 17114718415) (lf 17114718415))) (node (node (lf 1253527) (lf 113258757996572) (lf 1044956070567280672) (lf 1253527)) (node (lf 1098977826827436180) (lf 1135020364117164060) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804250415303) (lf 8855365009061525962828) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549861) (lf 124809335062566) (lf 16980549861) (lf 16980549861))) (node (node (lf 104464343318670) (lf 1080962875541815348) (lf 1153035866567475262) (lf 104464343318670)) (node (lf 1564859) (lf 9297996777246626889772) (lf 1564859) (lf 1564859)) (node (lf 811043) (lf 117655797940308) (lf 811043) (lf 811043)) (node (lf 141304291885296) (lf 17181728862) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 79791760605869320014184452) (lf 3457347) (lf 7674728318260832927758) (lf 79791760605869320014184452)) (node (lf 90067113590792198824411146) (lf 1144031962022789206) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14564335817) (lf 9298122879135705120814) (lf 14564335817) (lf 14564335817)) (node (lf 2056431) (lf 1022413881831981068) (lf 2056431) (lf 2056431))) (node (node (lf 2214731789) (lf 3441003) (lf 936831192174034966) (lf 2214731789)) (node (lf 7583703081) (lf 963865983540641820) (lf 7583703081) (lf 7583703081)) (node (lf 12396716465226540220488) (lf 9371864826031473524794) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 132507057856721) (lf 1022413882771505178) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5973155865) (lf 139647037456412) (lf 1153025969352065062) (lf 5973155865)) (node (lf 1107986675349635222) (lf 1144031961552699420) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 12691900403601495359512) (lf 8486484170782192386124) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2023639) (lf 1022431476971077688) (lf 2023639) (lf 2023639))) (node (node (lf 12013838499) (lf 1035930177937129530) (lf 140750642462788) (lf 12013838499)) (node (lf 466977) (lf 963864884029325356) (lf 466977) (lf 466977)) (node (lf 8707908163813707907236) (lf 1144040757645852756) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3260681) (lf 1153002877862707212) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1006739467) (lf 3359055) (lf 990874391325884436) (lf 1006739467)) (node (lf 3020201997) (lf 1144039658604183652) (lf 3020201997) (lf 3020201997)) (node (lf 14698504387) (lf 1080959576134516782) (lf 14698504387) (lf 14698504387)) (node (lf 7315693613) (lf 1022408384407977998) (lf 7315693613) (lf 7315693613))) (node (node (lf 7674638256168252850316) (lf 3408249) (lf 7969732118148251156512) (lf 7674638256168252850316)) (node (lf 1466419) (lf 1080962874132037660) (lf 1466419) (lf 1466419)) (node (lf 16174948553) (lf 1144016568389894202) (lf 16174948553) (lf 16174948553)) (node (lf 974931) (lf 1022418281220735008) (lf 974931) (lf 974931))) (node (node (lf 10404224881745549475850) (lf 1080958477495304236) (lf 990899681972748336) (lf 10404224881745549475850)) (node (lf 94905178124557991190806554) (lf 131949449314332) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1126020867820175514) (lf 963883575726997582) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2056411) (lf 124809335308356) (lf 2056411) (lf 2056411))) (node (node (lf 125906229502117) (lf 112159112495180) (lf 140752254009424) (lf 125906229502117)) (node (lf 55531042054213) (lf 9298185928430976794668) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870067985174806694) (lf 8855473100950141190230) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162391) (lf 720652912501719052) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 155655) (lf 3326231) (lf 7231916387398939181068) (lf 155655)) (node (lf 8412526040113757855876) (lf 113258623828046) (lf 140752254074968) (lf 8412526040113757855876)) (node (lf 97926681115943860034904068) (lf 1080958476622889004) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66528037642343) (lf 9298239994716249522262) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9597722763) (lf 3244369) (lf 6493974571253223391252) (lf 9597722763)) (node (lf 97318390243469) (lf 126451891093511) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827885064449117683724) (lf 7527109350565335220276) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16980517101) (lf 936826794463068174) (lf 16980517101) (lf 16980517101))) (node (node (lf 1812127763) (lf 3187075) (lf 7969786161343779700768) (lf 1812127763)) (node (lf 1482931) (lf 927843783054671900) (lf 1482931) (lf 1482931)) (node (lf 6107603027) (lf 963872582892437562) (lf 6107603027) (lf 6107603027)) (node (lf 111830139851395718072385586) (lf 1130517866417356832) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14698373275) (lf 1144008872278605868) (lf 7969930285327948841008) (lf 14698373275)) (node (lf 483381) (lf 1144052852273938460) (lf 483381) (lf 483381)) (node (lf 139103053766861) (lf 8412679181188222074958) (lf 139103053766861) (lf 139103053766861)) (node (lf 141304224719069) (lf 140750642700356) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1335435) (lf 3211559) (lf 140746884366348) (lf 1335435)) (node (lf 2751782949) (lf 1144027563506122759) (lf 2751782949) (lf 2751782949)) (node (lf 118211393151171) (lf 8855274920576303972398) (lf 118211393151171) (lf 118211393151171)) (node (lf 132506789388489) (lf 9372081016405773746266) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 81000834017446539126980612) (lf 3342681) (lf 1153022669609173012) (lf 81000834017446539126980612)) (node (lf 34637770711055) (lf 138546787581959) (lf 34637770711055) (lf 34637770711055)) (node (lf 1695823) (lf 9371909858729212428340) (lf 1695823) (lf 1695823)) (node (lf 7449927727) (lf 1022425976996937748) (lf 7449927727) (lf 7449927727))) (node (node (lf 83418980840614172431630340) (lf 94566925828124) (lf 882793494203629600) (lf 83418980840614172431630340)) (node (lf 31339638464533) (lf 1080976068271767580) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308436063486509076) (lf 9298194943326812946490) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2007157) (lf 1130522264732368932) (lf 2007157) (lf 2007157))) (node (node (lf 12819112091) (lf 1135002772669693998) (lf 1153029269094957112) (lf 12819112091)) (node (lf 3557138461) (lf 8855247897879028072492) (lf 3557138461) (lf 3557138461)) (node (lf 17248755873) (lf 1035941172046774350) (lf 17248755873) (lf 17248755873)) (node (lf 141304358953151) (lf 1044959922616074328) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 319495) (lf 3277113) (lf 7231916388498450808846) (lf 319495)) (node (lf 15637749925) (lf 981902375437156438) (lf 15637749925) (lf 15637749925)) (node (lf 7047028805) (lf 927837188803641390) (lf 7047028805) (lf 7047028805)) (node (lf 811083) (lf 1135039055815180400) (lf 811083) (lf 811083))) (node (node (lf 13892722831) (lf 3506533) (lf 5903651740395191353366) (lf 13892722831)) (node (lf 8781442908838841073806) (lf 1026915279751708700) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405532684431) (lf 1144013269855305780) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856913489) (lf 1022425977131155478) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1761431) (lf 119855827861532) (lf 8560081973902582349860) (lf 1761431)) (node (lf 12819308695) (lf 126450682986524) (lf 12819308695) (lf 12819308695)) (node (lf 972895731106496662) (lf 1035940071327039564) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8523817079) (lf 936845486160740400) (lf 8523817079) (lf 8523817079))) (node (node (lf 1319065) (lf 918836587491065914) (lf 1153049060707205182) (lf 1319065)) (node (lf 1564847) (lf 8043699245025388494892) (lf 1564847) (lf 1564847)) (node (lf 1876069) (lf 1080983764853276756) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 7674485122781442850828) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1187973) (lf 3293509) (lf 990906276760911886) (lf 1187973)) (node (lf 11745452195) (lf 1080983766262743130) (lf 11745452195) (lf 11745452195)) (node (lf 5302231115) (lf 981880384332185646) (lf 5302231115) (lf 5302231115)) (node (lf 2056395) (lf 1022431474018287628) (lf 2056395) (lf 2056395))) (node (node (lf 5436219409) (lf 3408241) (lf 7674566195271317061658) (lf 5436219409)) (node (lf 132503030849709) (lf 95665565057052) (lf 132503030849709) (lf 132503030849709)) (node (lf 12396716465226405969936) (lf 8486430117691059191866) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132506789224625) (lf 1022431474957811738) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10805780629) (lf 918828890909671468) (lf 990893084902883376) (lf 10805780629)) (node (lf 66524279119913) (lf 1135026961187029020) (lf 66524279119913) (lf 66524279119913)) (node (lf 1794139) (lf 8855464088253328293964) (lf 1794139) (lf 1794139)) (node (lf 13872496543863466164312) (lf 140752723574840) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 55528357437477) (lf 1135009369000722437) (lf 990910678565584966) (lf 55528357437477)) (node (lf 4765294659) (lf 1144008871808499756) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798918) (lf 139646433427540) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260685) (lf 6789095450437302304780) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 286739) (lf 3211553) (lf 1153018271025725452) (lf 286739)) (node (lf 10847144904496058220550) (lf 981897977524863054) (lf 140753058463838) (lf 10847144904496058220550)) (node (lf 1026930679425286276) (lf 1144008871808794668) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642341) (lf 8486529214475047567450) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10403045515) (lf 3375445) (lf 7969714097152671875092) (lf 10403045515)) (node (lf 8707655931444491223180) (lf 1135033558256893959) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724082829) (lf 8043618184630142189620) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676941) (lf 124804099981326) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013707411) (lf 3416479) (lf 1153018272367902752) (lf 12013707411)) (node (lf 1532083) (lf 1026922976333217820) (lf 1532083) (lf 1532083)) (node (lf 14698602707) (lf 8486484160886587736122) (lf 14698602707) (lf 14698602707)) (node (lf 2007251) (lf 124805307940896) (lf 2007251) (lf 2007251))) (node (node (lf 18143888236565) (lf 837765197262700590) (lf 990910677089189936) (lf 18143888236565)) (node (lf 3959857197) (lf 783720898799976492) (lf 3959857197) (lf 3959857197)) (node (lf 69825364451415) (lf 9298122896727891165262) (lf 69825364451415) (lf 69825364451415)) (node (lf 1153060609606975724) (lf 124807858077766) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1597603) (lf 3162411) (lf 1153002877996924942) (lf 1597603)) (node (lf 3288670245) (lf 125353251864660) (lf 3288670245) (lf 3288670245)) (node (lf 7896134315035445444742) (lf 7600977388355065577518) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8855486620552901755048) (lf 9371981942711529554020) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 112711552835723) (lf 3473755) (lf 990899680093700116) (lf 112711552835723)) (node (lf 91277957943850287122137102) (lf 1144052852273938437) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 52232238784527) (lf 8486529193584326639668) (lf 52232238784527) (lf 52232238784527)) (node (lf 16175194343) (lf 138003474448404) (lf 16175194343) (lf 16175194343))) (node (node (lf 98966046916740) (lf 98964972404764) (lf 990906277968871456) (lf 98966046916740)) (node (lf 134702591025317) (lf 113255335444508) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106488855) (lf 9372026955618059157562) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121131061) (lf 1022413883576811558) (lf 8121131061) (lf 8121131061))) (node (node (lf 10403111055) (lf 98964972666932) (lf 140752253812792) (lf 10403111055)) (node (lf 1564735) (lf 837764094328520748) (lf 1564735) (lf 1564735)) (node (lf 140752254075040) (lf 9298239990318203011150) (lf 140752254075040) (lf 140752254075040)) (node (lf 1153061709118619838) (lf 15235514462) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 1368199) (lf 3309887) (lf 1153018271159943182) (lf 1368199)) (node (lf 1400875) (lf 1035945570965700694) (lf 1400875) (lf 1400875)) (node (lf 13490512069) (lf 95665565368366) (lf 13490512069) (lf 13490512069)) (node (lf 109412288176133264657432618) (lf 1022395190134030348) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13892968591) (lf 3457383) (lf 7674566193072293806102) (lf 13892968591)) (node (lf 1450033) (lf 1135001672419213340) (lf 1450033) (lf 1450033)) (node (lf 1071971074416656526) (lf 7896125300132025040954) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 13577312605488510992432) (lf 124809334931478) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3825410071) (lf 131950321729564) (lf 855774095462613028) (lf 3825410071)) (node (lf 16577405079) (lf 139646433132572) (lf 16577405079) (lf 16577405079)) (node (lf 1108003719927611542) (lf 1144026463994544204) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8523800663) (lf 1130522265537675312) (lf 8523800663) (lf 8523800663))) (node (node (lf 2885984291) (lf 927843786880041018) (lf 936856480941473860) (lf 2885984291)) (node (lf 516153) (lf 9371864818334892130348) (lf 516153) (lf 516153)) (node (lf 107598678076771388835266596) (lf 1080989262411497556) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3482023) (lf 6493920523659648335884) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1253521) (lf 3260743) (lf 1153040261392826382) (lf 1253521)) (node (lf 12550758539) (lf 1144034161180262490) (lf 12550758539) (lf 12550758539)) (node (lf 13893214411) (lf 8855464071760653877294) (lf 13893214411) (lf 13893214411)) (node (lf 1941613) (lf 1044959917515800588) (lf 1941613) (lf 1941613))) (node (node (lf 14026940559) (lf 3506545) (lf 1153018271965249562) (lf 14026940559)) (node (lf 132503030833297) (lf 918833285130780700) (lf 132503030833297) (lf 132503030833297)) (node (lf 14027448521) (lf 9371873833230728282170) (lf 14027448521) (lf 14027448521)) (node (lf 8892402629997261095088) (lf 124804905287706) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14563942553) (lf 94566926155820) (lf 7969849220534656024624) (lf 14563942553)) (node (lf 12416622761) (lf 125352379449372) (lf 12416622761) (lf 12416622761)) (node (lf 12765696389844702937114) (lf 9298194953222417596492) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 13872496542763149099064) (lf 138001460740158) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 88255274414891845003001860) (lf 1144016568860000314) (lf 140752253927494) (lf 88255274414891845003001860)) (node (lf 14161584323) (lf 9298122878036193493036) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777095) (lf 981902374564741206) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260687) (lf 1153006176397639692) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1204357) (lf 3457315) (lf 990899679556829196) (lf 1204357)) (node (lf 127005338443943) (lf 1080977169327194190) (lf 127005338443943) (lf 127005338443943)) (node (lf 56630687948871) (lf 9371756733043346669614) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500738601) (lf 8855473103149164445786) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 13624369291) (lf 3490133) (lf 1153009475469443092) (lf 13624369291)) (node (lf 1433647) (lf 1144040757645852679) (lf 1433647) (lf 1433647)) (node (lf 130306155323533) (lf 9297996781644673400884) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906480301) (lf 1022399588717477908) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013756563) (lf 3539325) (lf 8560118000500578123808) (lf 12013756563)) (node (lf 12550824083) (lf 1135009369000722460) (lf 12550824083) (lf 12550824083)) (node (lf 14698569875) (lf 9371927876426256826426) (lf 14698569875) (lf 14698569875)) (node (lf 2023635) (lf 1022413883442593828) (lf 2023635) (lf 2023635))) (node (node (lf 1946378261) (lf 95666437783598) (lf 1044931877553291312) (lf 1946378261)) (node (lf 8389091373) (lf 8855220876281263800364) (lf 8389091373) (lf 8389091373)) (node (lf 14832836817) (lf 9298140911126400680014) (lf 14832836817) (lf 14832836817)) (node (lf 2089087) (lf 1130522267685158992) (lf 2089087) (lf 2089087)))) (node (node (node (lf 303109) (lf 3440943) (lf 1153003977508569102) (lf 303109)) (node (lf 7046832169) (lf 8926462036) (lf 7046832169) (lf 7046832169)) (node (lf 8486466157489704943750) (lf 8855355985369596788782) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909421) (lf 1144039658134372452) (lf 909421) (lf 909421))) (node (node (lf 918828891447050372) (lf 3244383) (lf 891794096388620308) (lf 918828891447050372)) (node (lf 97318524477583) (lf 783720896249823260) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364581849158054887438) (lf 8855473082258443518004) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 17114718439) (lf 1022401787874983958) (lf 17114718439) (lf 17114718439))) (node (node (lf 10256777027746147745798) (lf 102263641554972) (lf 8560262115688654241824) (lf 10256777027746147745798)) (node (lf 1098979476296319140) (lf 1035941170838618140) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 103367511405016791359471638) (lf 927853679062138956) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7852564565) (lf 1022431475763118118) (lf 7852564565) (lf 7852564565))) (node (node (lf 855771900466610318) (lf 1026919680013271092) (lf 882809986878046270) (lf 855771900466610318)) (node (lf 69823216705583) (lf 8486340038001930223660) (lf 69823216705583) (lf 69823216705583)) (node (lf 827491) (lf 9372081009808703979598) (lf 827491) (lf 827491)) (node (lf 17249067261) (lf 17181728988) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 335889) (lf 3473729) (lf 855762000834707470) (lf 335889)) (node (lf 3959808043) (lf 117656670634070) (lf 3959808043) (lf 3959808043)) (node (lf 14027399365) (lf 8412679163596036030510) (lf 14027399365) (lf 14027399365)) (node (lf 1941707) (lf 1022405085738827788) (lf 1941707) (lf 1941707))) (node (node (lf 2214731791) (lf 3342697) (lf 1153018271696814102) (lf 2214731791)) (node (lf 7583703087) (lf 918829986595848220) (lf 7583703087) (lf 7583703087)) (node (lf 62127843434573) (lf 8855355991966666555450) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192074449) (lf 1022405086678351898) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5972893717) (lf 138547391594524) (lf 8560081975002093977638) (lf 5972893717)) (node (lf 855785096216887446) (lf 1080981565829988380) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 66526426865737) (lf 963882478497087564) (lf 66526426865737) (lf 66526426865737)) (node (lf 2089207) (lf 140754334122032) (lf 2089207) (lf 2089207))) (node (node (lf 87650737709102135901454371) (lf 963872583899070522) (lf 1153040265016705092) (lf 87650737709102135901454371)) (node (lf 4228325409) (lf 927836089292013612) (lf 4228325409) (lf 4228325409)) (node (lf 134705543946405) (lf 1080990361923141716) (lf 134705543946405) (lf 134705543946405)) (node (lf 3178761) (lf 990873291277369356) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1646745) (lf 3440973) (lf 5903633724897170210836) (lf 1646745)) (node (lf 26941055131661) (lf 125353252028516) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198019) (lf 1035923579860729902) (lf 13893198019) (lf 13893198019)) (node (lf 7584194605) (lf 1022401787338113038) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879587985) (lf 3473779) (lf 990910675612794906) (lf 11879587985)) (node (lf 1080961229026328720) (lf 981883680853491740) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14027432137) (lf 1080966172667183162) (lf 14027432137) (lf 14027432137)) (node (lf 974965) (lf 1022407286104293408) (lf 974965) (lf 974965))) (node (node (lf 50029725442059) (lf 981879285692973100) (lf 1153025970023153712) (lf 50029725442059)) (node (lf 4228341787) (lf 126451891093532) (lf 4228341787) (lf 4228341787)) (node (lf 121510733373595) (lf 9372026965513663807564) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007675) (lf 1022431477776384068) (lf 1007675) (lf 1007675))) (node (node (lf 125906229436579) (lf 963882479503720524) (lf 8560262142076933308496) (lf 125906229436579)) (node (lf 1613893) (lf 9298140892434703007788) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394310) (lf 8855464093750886432854) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227925) (lf 7674566187574735667212) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1204359) (lf 3260709) (lf 1153040261258608652) (lf 1204359)) (node (lf 15503515811) (lf 1135020364721520718) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768226848774) (lf 7896044228741662457902) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 132506789404901) (lf 1080983765390327898) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 42334217707533) (lf 3178841) (lf 7231916391796985692180) (lf 42334217707533)) (node (lf 34637904994343) (lf 1144046255673950320) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707800064226900869260) (lf 1026919677798547508) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584211023) (lf 1022408384810631188) (lf 7584211023) (lf 7584211023))) (node (node (lf 46731190542357) (lf 3441023) (lf 990896382364074016) (lf 46731190542357)) (node (lf 3557187605) (lf 963882476215304220) (lf 3557187605) (lf 3557187605)) (node (lf 12544308436063486623812) (lf 9298185936127558189114) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1859795) (lf 936838889090973732) (lf 1859795) (lf 1859795))) (node (node (lf 2214830093) (lf 95666438078510) (lf 7969849224932702535736) (lf 2214830093)) (node (lf 1024053) (lf 6862999537914772619308) (lf 1024053) (lf 1024053)) (node (lf 14832771233) (lf 1026933972792016974) (lf 14832771233) (lf 14832771233)) (node (lf 14093884496544902529086) (lf 1044959922079203408) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1351813) (lf 3227955) (lf 1153009475066789902) (lf 1351813)) (node (lf 12416524455) (lf 139646433132549) (lf 12416524455) (lf 12416524455)) (node (lf 5973286983) (lf 7896134300734210031662) (lf 5973286983) (lf 5973286983)) (node (lf 909411) (lf 9372026979807314968678) (lf 909411) (lf 909411))) (node (node (lf 9961448974183116652550) (lf 3375461) (lf 120956211937300) (lf 9961448974183116652550)) (node (lf 105015105872015) (lf 927836086473162780) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858300559) (lf 1080962874669400116) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114718383) (lf 1022407285433204758) (lf 17114718383) (lf 17114718383))) (node (node (lf 14429659287) (lf 8926167068) (lf 140752253616160) (lf 14429659287)) (node (lf 1098979476296204436) (lf 1144027563506122780) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 119311441649815) (lf 927853681478058060) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549813) (lf 1044959919260631078) (lf 16980549813) (lf 16980549813))) (node (node (lf 104464343285902) (lf 98964972961844) (lf 120959030509630) (lf 104464343285902)) (node (lf 17114325179) (lf 9371783753541599313964) (lf 17114325179) (lf 17114325179)) (node (lf 1876195) (lf 1135024762163740756) (lf 1876195) (lf 1876195)) (node (lf 3162371) (lf 140753059471464) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1187975) (lf 3178821) (lf 882783598598979598) (lf 1187975)) (node (lf 11745468587) (lf 1144031961552699399) (lf 11745468587) (lf 11745468587)) (node (lf 15638077641) (lf 9371909855430677545006) (lf 15638077641) (lf 15638077641)) (node (lf 1958091) (lf 1022418279878557708) (lf 1958091) (lf 1958091))) (node (node (lf 3288473613) (lf 3457387) (lf 120956346155030) (lf 3288473613)) (node (lf 7583703057) (lf 981880382318559260) (lf 7583703057) (lf 7583703057)) (node (lf 12396576851988690042896) (lf 927843783457488954) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 141303419347153) (lf 1022418280818081818) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10268893333) (lf 783720902088310828) (lf 891803991993270310) (lf 10268893333)) (node (lf 1107989974287171734) (lf 1026940568519524380) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 12691900403601361141784) (lf 8855419052257054507084) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 66528440295513) (lf 1022435875017654328) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 11476983971) (lf 1080966174076698682) (lf 1153049061109858372) (lf 11476983971)) (node (lf 401441) (lf 981879282807242796) (lf 401441) (lf 401441)) (node (lf 9003056068993060733092) (lf 131949449314388) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3293449) (lf 5682272791614206427148) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1812045835) (lf 3457359) (lf 5903651739295679725588) (lf 1812045835)) (node (lf 90673421184014633310388236) (lf 1144039658738401380) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14698504331) (lf 9298239972726016966702) (lf 14698504331) (lf 14698504331)) (node (lf 8389501005) (lf 1022413881966198798) (lf 8389501005) (lf 8389501005))) (node (node (lf 1204243) (lf 3424633) (lf 6789194540624220913696) (lf 1204243)) (node (lf 3959857203) (lf 98964099989532) (lf 3959857203) (lf 3959857203)) (node (lf 16174948497) (lf 8043744288718243676218) (lf 16174948497) (lf 16174948497)) (node (lf 974899) (lf 1022421579755667488) (lf 974899) (lf 974899))) (node (node (lf 12550627475) (lf 1080958477629521964) (lf 882802290296651824) (lf 12550627475)) (node (lf 1126004372998078634) (lf 1135039055815114780) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9224362949183415074970) (lf 113257751412814) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2056379) (lf 124807723860036) (lf 2056379) (lf 2056379))) (node (node (lf 6641602578041397330052) (lf 112159246712908) (lf 140751447769168) (lf 6641602578041397330052)) (node (lf 55531042086981) (lf 9371972904725949218860) (lf 55531042086981) (lf 55531042086981)) (node (lf 1908841) (lf 1035945570093285462) (lf 1908841) (lf 1908841)) (node (lf 3211543) (lf 8560009903114404757516) (lf 3211543) (lf 3211543)))))))
set_option maxRecDepth 524288 in
private def p41800 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7b49b1c81b0fb11f7602e87dd11494d863ed88f9110d4d7e177807a903b23e440e535d94fa29fc03d535b82e201ea9acc5911b1d4d5e17386b505914d560a7815d0a694d4e90e87330c761e0a9a8c317062a11d244dc25304b607aa440c9011135216e45e8880909b216c42648cf91da233a9a7c2d105591e7e3b983b30f3d4d3636782cf05894d2e32a8651079648429a4c77f0f1e1c441bf52b58cee4ad243ec91b10f91f3e2dc87cea68f1d34351879ca68b198c38f857e8df3105c2f3456f8df215ba9a1c6010d9d4d06316933f84920dca99ec0a107fe122a974c46f0935486622d807aa42f1dfc90b838324320c5418b92e89013241c404533b8fba017290bc77f0cd609b41379216a67324743ce53378a1214d299ac5f30c614cce34486eaa6631a743ce48df91be193a997c6b10f554c0e345847926054cb62c287910e1e15e2995c7550f554b9e3bf8723062a0c5c9738580921b145401847cb8f962432994c4d70da14c9e18792aea64b05cc98952bb8eea11a433f92baa64709a4336532188ea19b298fc77f04d20f0c35f87b30e320e12968c26325a14b5e06784ce9153246c454456f8eea15bc2b6864325ad49363bf818b08fe493498e47a38ee61e8a98ec77f04de062c1c1531b885a484a98cc6a90f45246635887b08fab1acc93846f98ee2246448e87d50f96242c45586f8a4631dfc91846f98ade15b431d86f90f054c5e1378183262b0ef496952d18efe0f1496853138efe0c3c1de83808e030ed43805311828e06ea987c0c705e10bde12582f085e70bdc03882f2a61b1dfc1df9210a6171dfc1df87b2a6131dfc0c39224a60f1d740a38360a60b1d741b0454d828e151e2a687170a8d4c0e359866ca60311ec23b8030a5ff1dcc3c1928b25fb1dcc3a686a30f3d17b62dc85eca5f7170435c842d0eb217f297cc46f25794bde3da87aca5eb0f243d652f3848208ec2ed52f18b82171411152efa4421e7246cc7d511b2193a458c68b24ea0a3417382228fa31f4445852ed8cfe48f62c8877325da1e0c48587d51152246491e52ed8b2211ac35487730dee1be43ce92510ad54bae48788aaa5d311fc973c47d00614b9613184b98efe0c3c25c447588ea11c401852e38f3a494692888aaa5c31a5414652df856a0be296ec2db0d9d4b6e30085e8a5b3233448f52d78dfa1e7296ac5c30b8a00c2969c77f25a30c3c1c252cf8e9e164c3ce52cd922621e64768878a59716243498792a59319dc26b846701421222963c4d5099d4b1636792c3921a243c47347c18f821fa406052c1a436239295fc67711b61b3c41a891b11c94af634b9270a57724743e588ab12321f5448587830df215aa95cc69d256f1dcc3cf52b585b61b42959c0cf04d20f0416452b18b7e1a4493852af8eba051c1ad528ba5162462956c7230a9d4a8e3b992a2a55720dc466c90111994aa612b82a891b7094416982a89073236c32747cf882e17b23e6c5b90d32197c3cf8919123e24843ea87cd0f9e239446688390bda0aa415784150c7a02ec26592a789aa1b42952c0f305f14a8e12883b505a24a863d2928505514a7e32788af11da237a25cc3bd06fd0a7631e864d0da20a7425c529d8a0a14ca94bc65b0ca24a5a94dc50f0eba051c2a7479d8ee61e7294cc4d50d994a5e39e85daa52b15ac24492939152246c43a529182e20dca947c59b037d4a36454928b9236242a944c8ed10714a1e3b98257076e0ac43d29285907223b449047dd91c61f7208ac3130e4a04541ad528387d610c219fc03f047607641014335866a1c4419f52818a1e15ea088c111021e1c9293fc30906fd49f6183835aa4271d6c909527b8e321c8c2a25137a26e43fc11c910ca26f08d411b9116a26744cc89b844b225944ce2268449226549e601e816900f517d62e085f50cd949de0ec8200a4eb08f411d828ca24b44948948443226544962258447224949ce2278451093549c63bf82630cd949be35c846f0cd9000600680010a3a1002936c04f047e01ea094c10d02d204a2935c25f0d2e49a6239866ca4cf014422a807aa4cb02cc05a86970519498e22f86e30c6502ce01d80b29037242440d5261801a0014000805d08321f5c435c90710d5497e27b807aa4bb098c149828d0706022407980b4a4b71de4346873d0f1d496622f807aa4af042c09752378efa48da470c87b0c9e1f4447052558d82134a929c181030a00c2913c50f0efa489c2c0847d0861212e48d884aa4a31f2c48e524f828e0702926c7230b01485690a8580a497109c018522f8b6e1ce433e922ea493051c2a4524786120cf2922c8a90a0e0ffc3ea888f0a3d490e0dd82bb037117662df85d8a483200447c87eca47f1d74392523d8ee61aa4235879d0dfa15aa42cc7790d2611cc3ca870f0afd1f4e3e98858a4770c3c39252398efa143c91bc4790af148d63be9226a4671dfc187837ea4630c3c134837ea45f07a42e7522d88b618ca915c773115222ac3ea87cb121624743c186370f3948a63f4890711051c063b987a1123a1f2c45584690d06488c380856aa44f11e4912c50f0b01488e3b986ab04a21e7c910c64f123a236e48788daa43f1cbc1b2876aa43b1dd4283856aa437246c48c52198afe1c8c1c152178afe485628a85170061484e2e086bb044217f2908c7570f6518b6037807505f518ae31580790c59) (ReplayFast.packedGroup 6 0x4a1e8d88765241149961f58432a4bb1efc3e452498aa61d9a913c46924391f363b987cc815300cc054429d8d5a0a7290ac7732541246e3ba9294921f1dfc92e49098ee24d4a483c2d3257d22c602788b092031df490a48ff8076499237cc7510df123e63be932c91ef1aac95148f18d564a1a476c051244d23ae2dc93c491c71d7492448df8ef64bd246ec04526f9236e2dc938a91af013c9c148d584924daa464c7732741226e01b889a91871a8446d48c18ef64bda000c445000117ae2dc85ea8b9716dc2e54123806a048a2f3c5b90bcd07b601b81ec83df00dc0f741eb806e07aa201c0390805100601c8400880b00e420240a78066029a051c0330145029601980a4826f011409b4139808a04e209ac0450269049e01a8126817f010c05f40c180860302061c04301850836023820c841f011c107420b808e082a203c039080d07c601b81f08423011c1084125806a049220dc04908351076024841c8833012420c441f8092107a3d0c7730f4117a62dc85e89123243c44848bd921e2302418c91b106122ee48d88c89133246c44c486591c62192415c8e31055207e471881e8fcf238c3f347ef91c61fba444c8e3111121be471886e8fc323e43f047c591f21f12431c8f910c520a647c8828900323e440047f791f21fda436c8f910d9227645e889c912f22f444b487b917a21ea45cc8ed11bd0fa647683e883af23b40eb48b591da23aa453c90111fd224e4808892911b2404461485190a222ea434c85110d121ce42888d690c32144453485d90a22232427c85110e5205e45c8816908722e446a48419172213a41dc8b9107520b645c882c904322e441047c392121f0a41fc90910c1202e484880a905f241c417425d920e09723dfc9070f7d20f648388b4904b241c412470791ee1c1a418c8f10e0d193e46e864e87d321741f4430590820c12417c83d0609205e42183048fc320fc182425d905e09723efc83104b9075e40b81d680bb1f8402e47d98fbe01723ebc7d900b91f263eb805c80271f2400947c78f8e004a3e2c7c500251f0e3e18012a7b30ffc33d87370916026c14981e30b9d4b6e34d85b925b522ae48e890f115615ca98cc77326310df63bb837c8f071dc43c147a58ee61e922b9c7750ae515ae3ba856a8adb1dd42b645718eea15c22e6c5b70b99173e2db85ce897b014425e53b38d164eca9c7c5c1271d42de27590b6a76b1a249da53af8d124eba9abc25f26ad24663bd8918a65f1dec997532b8ef64caa979c5bf25e54a0e0289282a7af098c97052b38d824aca965c77925954b3e35492cea44b1df491252818efa4a0293fc77f24fd49de11d9276825300f40945263849a498a111c04f044510ce0288432886f014421b443180a210c2217c051085d10d602884348f5f1dec3d747ad8ef61eb23d8c77b0f611eae3bd87aa8f671dec3d952118ef64842100c03f040115f63be857c8af71df42bd43858efe0e122c0c77d0b0115e63be85788aff1df42bf48598b0e21623c8c7790f2102de01d80b6816b00ec05a41e18b8a07821fac5c307e904be01e812e825700f409540d1809603422fec5c10bf9495e01e9256817300ec05c412d807a04b2098c03d0261176e2df85da8bbf16fc2ef45fb8b8217ea2fcc5c10bf117de2e085f683ff00fc0ff4207807e081a101c03f0405081601f8204881b0104206440b8082102a208c0410821103e020840e88270104209437f8efe0dfa1c0c77f07010e0e3bf83828bbb16fc2ee45e18b7e17823cac7790f291e4e3bc87928f1f1de43c7478d8ef21e329dfc771277d4e663459398a68b1df49a252f1809e4bc23dfc7bf00254f56049866ca7a7017409187f50fb14f468cd91910eca45aa9e7d3cf05ae0b6c5cd53cf98fe0b4460453cd99060b5c72353cb8866170c1f98724a7931994137826d0e4a4f1e288851300610266332866301324b529e2c6a30bd112f625e83f108614f0e025804f058d4f0618783bd260d4efe3ba87731c4d4ef60288546a7670bbc9d953bb8e9a1d3c70053b9835a16ca8aed059054245729dbd0ef0322403a85dc6ab0d4631e285bc6b308de133a816d0bb205a12ac85b50f387fe42bc8798195202d4ed635984eb0de14ece35984f50de14ec690d88be906723b441953af8076010427c84a4a75b11ac90e53ab8d6613c426853a9832a40029d3c209059e0aa29d2d0972002065487653a38d6613c437853a18a12163c2b6487f91da21fa9cfc3b50766262a9cec58f0f394e6e29d8724a73300ec01f82e704be0a3a9c6c2d127194e5e33086f0906b246c41a537f844e3cfa054c05d26fe02a29cac6b309e21baa9c9c26907760b329c8c06700d60bc29c7c6af0bf14e3612882a8918b23b446247c180861f029c5c6a30bcd1f6e47c87db00b94e2644681c510a220529c3c4e526c34d8402e536380ba4d8c0f55385918624044885383856a088a9c0c89f0ffb241c3fe536b82da4daa479c90f11e61c1a9b9c1c526e62002450c8a10feb24243fa537f8fc61f629bec101026d4dee27f807aa6f301340278360a6ef1ce447ac90111ea1c1a451c8f911454dd640687e9920e1fa29b9c8f910214d669b993591be14dce2c785931b2d4dc607692668fc724243f1536f828e0d729b6c16f26d703dc03d5369809a013c1ae5367872e0e4c4b14c91873e0e34648536580ba)) (q (ReplayFast.packedGroup 6 0xdca320c68909d611bc2f188370a52499424f808b0cca19a402884152a061acc1d7836301d20af40d983cb2a1a1bbc2ff824d08aa499ca948433005e0fcc1a48341077a0dc448095090e4a1c9ca9986412a6b39341c68d32aa6714242828dcaaa1b0924a865531a4ca014412684550c621d04a984837879620daa98d3cb06561782a8ec38d17754f261d183891a6120de1d7841509d61acc344951d0dde17fca94846f0bc611541268631099e16fc028950306c60d241a088370ef21cf4a84866d0e4a4f2404882bd0a064f1c13080c724ce0dc4a978641182f303c1cd8cc68c8316e43a48769120623f446785e70c821a9c4798c2d05fe305aa97d52f198e1cec6f3552f8e5a1cbc651552d871a30b241bc46f2a0617fc2f1824d08aa18c42df84cf06920d1c41b83af082a54a4a96866d0efe1c742a4950eaa5b0d1c1a4824d08de540c04883bd018e499c1b8952d04c25412a96c0512a562d741d58ca6aa574f1c2a44837875e1054a9480bb00a238342a4871d0cda093c04882bd278e3214130883705a23042a94c74d25fa4b6446d48378d4e0ab441b9289119a24842f392fd0e923932a93c7192a4b1c8c2a4551d89d611bc359951d01da133aa8ec6e508de1a2427586b30796547426795250692238c38e81daaa4b0aec05d82cf075e0ef4a8786a325fa24849449525055a548c31e8d070e524bfaa92c3a515b9548e12b82acaa1f2d741cc8d0aa4cb113c93241db849201442379503084e108403d81630a921c3c391871f03b6543ca8fc40f093d547612482cf00a213ac344846f2a061acc1d787bb099e02ec15d95072a3a4af4065951f11c61c749e3952184c219b2a8fce0d18ba342435192fd04ae248494482acaa3b0ebc1b185bf0e3e1c541a385491c1a382c6fd951b8e9a4bf4a089519914e247aa8bc1cd03d55456143820089c300e427055139d660ca47955511870e0e6c1ce8abaaa1f19b4267950d8506541a0edc0510b7e176c336872503b6133c04893c6aa171e1c39e840f093554263bc8051279649943c3849aaa0f0aec07682f0aa0b0e8c1c6839f173d540e020803b093d54062e1871f0866133c0da8548a9f7098ca7d94cca47f1dfc187923ea9ff05ac09854fd84c64b4aa7dc711070553e62339294a9ef0c3ca6e54f5862e0e0aa79c3db223153c607880b8a9df1ae410f85fca9db1fd43ff54eb8d7219b2a74c73f06121e3c32c8382a99f0c3c1df94cf0f59539e18783bf0701539633d94a8a9c70e2ca70c3a11771537e03782f8a9bb0eec1348384a9b711a424554d982421492a6bc7470f4153569e4837ea9a708841b054d184120aba3d6c757077e1eb2a67c6610709533634a878ea99701bc09552158d564852a64c173049e0e0aa63c1e30b99531635c8759085a17daa61c4610c6953060f487390b9952fe33c8782a97b1aac3d154bb8e7e1e3aa5cc36306b5237e3ab86bf11bd52de1888222a96b097c14854b384be0b22a58c7410e4952be12f866ca95b141c2b654ab8d7e0f0c3d954a987fe173aa53c1fd0679529618493c924fd528e980866ca7fb1d049fe54a18f064a2c3d0549fa7920e0aa4ec4e9293711bca29c6b928a5526634794978e821762a4ac6470ad5524e0438030a9231aac63a548f83fa0cd2a46c5530a69522e2a9851ea91307f42ed548786120e0294ac6ad252952162ff85f8a907229c3b554818e521ccc6ef547f9062242aa3ec72927cd51ee3358290a8f314242838dbaa8ef01cc2065475885200c2a13c505284d51ce3fa87d6a8e307f434885e0a8df18ec3c1546d8d8219b2a35c55106c61daaa34c5050a3d519e131837ea6c30c24392431d9126229c47a8521063a1daa270d36109c151963a387292895518e48e94618f961e0aa2fc6790e621e0aa2ec26324fd516e04580b2a8b307cc14654578a0e51129c1c4732705515626a9453885a1322a28c3ef0815513e3a986b70f5551362ff85f6a89748ac2b5863b0c8651263c1928b0f3951163998909245615ac48e944490db21b44435447a43615aca22c6430f39510e39b85050a3e225444788c51132172c29994418bfe10542fb543f8bfe50f62a88766922b225c48a543b87d610baa1cc72b0a12154ca0c54378d6e1d4c229943588c217daa19c5fd0bee090431a50c58a3a4312a18c7d112464d1aa17d2eb0ad550b639993e6a8571004a14c86900b9509e2a98532a84b1a3439e878ca8471cac2e554218df2507e3b3941d917623eaa0dc363066d4fde34693f6a8330ffc9a954178f9623f2a0ac4f30b65504e126862ea8231cac3018768a81f0934319540d914e22b2a05c7d9105a082a90ec5090aa64874a04c533110222b2a03c16902595016134837ea807180ca00c67b25e94d4e9a99226a7ff13a42c485b0a7fb07f419b5287923a4bac913520fa50e483a9fdc3ff23b5242697587cb12114fe609b87fd0f914fde39e85d8a7eb195c3c653f389d24fc623784c8a7df1afc99553ed8b964fae28f93e9912e231a9f3c67f0f054f9639493e0a7c7154c90453e18cfe4f149468782a7bf11e42c28578a7bb1a4c3c753db8d7a4caa9e2c509274311a42b5538b882a179a9c1c5830af14df6125862ea6d711ac2b553538a3e4cb644988aca5ef143c2bc52f587fe172a95fc24b0c654a8e35e87aaa5432204299529584a222e2265c65f0995) (q (ReplayFast.packedGroup 6 0x14741f384008997132c268483b8d6e1eca170c7d910760b829b2c047006e07349b2820d104a20643e4861103d9537e03a94deaa7b1d5ca9e443588aa10d2aa2c6510cbe1282aa1c697295d1fee43487faaa8318046ff5365806e182430093648f83020c3e0553f821604aaa9ec3cb0f5d138633984e0aa6311043ed525d88961b2c15482af04aa096406d925caa3f1d5c3db87aea55b1d740a392ad260d543e3ad86bb044217e2a84c6570cd60a32a81c695092f1cfc3ca435f891e125c336435786be1c641ab5501849a530aa76c157020253ae2978136a77f281c2c88a2ca58b130c068524b822e1c9290cc3070e49461e2ea8634a25b048c00580a29e9f04340954f4b8eba152279dc08901693c1e3fe88dc9d8b01f406080a51d7b1f8c3f542858d2219b414285da9d73048ca7681369d6f0c4c0184deb9e9a1fb26e1c7210e2a0d72445c4790b0120569e3952b0a8a050c92545e38486080a270d2c50f05137698094ea8683091410042bd829a3e0408387ed100204da0edc0412431072e35986c509d61a2423785e30992133c0ed86ef08aa0af41a084290c3e072c063840f093e021c05941cb849a0d14334846f2a06072c1b8926701d20a420e5c77f0efa19a41a38481094e0dcc0a4816d05220a3404382030056072c0c684e109ba221c41488151e763d3c114820e902b137442e8815110e200475e81391d71138678383df1e950d0627586b30d12076c37782bd0ef20d1c389871d0a9219a43bf846f0992115426785e30902129c36292650866127c01480e90166222c76293be857b13ac3598689068e11bc2648051099e1384a81866d01220af41a483410942126c07492652a0254aa1a0c5830d6613ac237868909c213240ed86ef049a115415e83bd069217fc20a85e30902129c1b186c51b8654c4219837307e60d040a4816d0e4a54243938eb72a1e44b428285071bd544b69df874b0aa61da447e88fb112222642908537020204d4401888909ba461c1ef912caa1f2d1c1c58cf4aa1b224447e53bf9a060e347004dc38d6613ac344846f0992133c270866d057a0ef4048834700a2178ca81952b04c2370c9df8bb707162b229dfd5110712324a709c3891805370e35984eb0d1211bc26484cf03b61bbc126950306e2031c9334ca9914e1da215ec6b309d611bc267868909c219b404884c903b61bbc22a824d0bfe014420a9503085a10a42f8861f2a3e03a493381b32a1a0ef415e83af06c61ee43dd93bf06820dc43a187250a0632a46508dc31c261d3ca87876911fa23ec3e5921b297e1e8495b858f0d5631a2a87d50f2a7334c4a9ac38b1705543e3a785b70cf252fca5089110b1e23d465582ff1a25384e9df95350b6e1d2c3b488fd0f9623cca5f8cc905fe34d26e1ce131b86543c7064e139a0e2d641cc8e0a9b871d1c3b488fd11f61f2c90d94bf256e1aac62e4ca9995232446fd4ca99952324471c4ca98e9e32a47098e351ba2163ca224ca98e9e370c3968ca90ed222744824dc39ba6370ca8ec58f28c932a63a785530a66163c654839f1c295436480950184c202caa14c38b19f1328639b87390e5632829e4d3c92a39426658c903b873a32627d4c38b16053bc639587470ed2240c47d88c52436172c31bc637256d076e35984eb08de133c27086890dca3bc4336950d093e1acc275846f099e03b4264868906923e740ed92649de31acc275846f099e06d40d981ad0492541c37284c90bc6120425386c50ef219a4389871d0a923e744458ebd1de13e761a48345271d3e5e06c80d722093e0604180c09ef7039406d903a9e9b200409a4f398a3a2bca271c035007200dc84c44dd89ba01642714f278eb617f2270c46f09d61acc2e085bf09c2093431884550991138633285c10bc612e42708eb796ee0e2c69244e18d8a129c24084eb0b821acc34483450bc642dc0d681b508de1324a81804b0b8a1c54065952b24ca540421c84e1079606cc96a80ff1d6d13867ca8f391f4e3c247668f79008e08b4072814d09c13ade237871f0b0213ac2e08481094e1b143dd8eb71de338041d28b549d6f17042a98eb71bba37142c78f9a9d9711247cf4837839a083a2f1c4eb08de1acc2f184c88c8320843ec45e38d1213ac23785e3106e14a4932849f0d66133c04395390c82126c02895030902129c36280b311160d1c2d081b306923af433692d52a0203fc21c8eb71d9214b47cd4eb789ba221c42e8801102a3b2c2968eb71e4e3aea765cf0f1da2056c09a4ebd9d96112426e888710ba200440a8eb90a5a054409a81071de13ae675c8ebd1e4f064c072815b03893b162949265049a115431883470866171c2df83e50cda3b2c22484dd110e218c2018f810a5a3b12765cf9d0a5a3b2a445c68909d611bc932849f2a72540c24086b311160b3c377824d08aa0d149338631086605242e385bf07ca19b47cb8f7b1e76039c01c84430806011c1149428911709cc34484eb08de499424f84810d66129c3628f4d0cda3e5c7bd8f4f08861b941a282871f523cec79384dd045a17240e681ed1042222a7a6c68909d611bc932849f0902129c36285c30b8a16fc7ca8f791e9a10cc22186e504920d14a8a80771f4e0dcc79c8f25063208b40e681eb1046217426e553b871634caa9cc46f09d61acc07484ce8c8313ac23786b30c82133aa9bc07100de) (ReplayFast.packedGroup 6 0x233c90d939d15ba574caea8ae2aba71a743838ae91216486c9ce8add2ba61c5c496892b0a26577448988b50ce610b4a6285ff0d9a1354a2994ef2601574e34e890b24364e7456e94492bb6574c57155db8d3a242c90d939d15ba244c46795d58e9a5754aed55e1885a1d642a2539d8e9e4e72aeec70715d219cc56c95dd2bc248f456f55e18e0e2ba4ac4850f15ba518ea3192ceabbf087c1ae55dd8e0e2ba4339944915b25724ac49463268e4b3c57195d315b9575e3ad923aaba7170491f55c98e0e2ba4ac4892b125a1dfc2c9859115ba2b7c2879309030e19ac331847f25ce0e1439283af0eb24bfc5715449ab92512438787090e0e2ba433995890f06244c48888cf114e574c56f858f247a2b7456c95d72bb62b8c2168ae7287a1512aedc8eb2bb308249e055d38e0e2ba434e95890ce61c3c3c1890b24364adc1d787112ba6574456e55d78bfe531457195d58c0e2b9aae9d2cf2b862b62ae8d309030e19ac1c255cf841256c2a24c70715d219cc34e95892b925122ae6c60f0ecd572ea2b8adaab931d1c57352d381124b4aae3c3bf107549be2e0926ea18b47748629208a4771dfc91d55c5923e229c3b355c186c6570433c868115c22adc573836515a60c1c9fe55c1ab125702adec8cd123e56f2ae1c187111557061e792feab7f11e426455bd879e4adaaddc75711831ac41e588c0aaf719f41b281e92af556e6300869b25b956deac4876aab6b1c1c57455b1882a10b42f68ae2ab3f0c1c3ae835aab330ecc56a82632b6152260c39312a4f755d43b3490f8ece50742f348c78d7a13223c2c42909911c1eac4927b0e7a1cfc5708adb15a62b9c38387b70f761e1c3c28aeb15ca1d1c34e83650c1e19c43b48903118a22d42e585cd0d9e1b3496e83f707fe078c16784d5156e2b5ca84849a8e0f1c1c56a927b0e7a2b8456d92cb15ae0ffc33d8ae72b3216dc39f8ad30e22562449594890f16161456f87750a0e231c2e781e303d2243c55b48c7917e231c4188897063e1492a44d27b0e7e2b4c3c9869507362ada383d27b0e7e2b4c38387930d2a0e3c55b4707a4f61cfc56982ff0eee1cf45708adb25962b5c1ff867b15ce56642db95890f16161456f850708d220c445f85cb0c1e1c1c572527b95ce567c3db87bb15d62b9493d8adf0b0a52243ca55af8ed256b645388e8a9131a54ad68ab707122b5293dd59f0f762b943db8aeb15ce1de4495892d0ace522456a95ad2b5e17fc307860715c22b8c2df85d924f60ebc187875b0e4a0fbca6a93130232146293dd59f0f762b9493d8ab705b619dc57395af0c0e2b8c2ff87b715d6522456a95ad0d3a1d1c95b8921123a22d497586d10f2a1eec57287b715d6162456d8ad7244e135c2c78ad9298a2b72ad9c7590bed49ee573959f0f762b94ad7860715c61edc575948915aa56b434e874704c61e54ad885890b324adc56d8ad7123a141c23492eb0ad615c42c8858f02e62b6456e8383085a49eaad7cae72b3e1edc57587bb15ca522456a95ad0d3a1d1cad792dd156e098c3ca95b10b124adc56d8ad7123a141c23492eb264a15c2ad8c3af24654b7633b92dcab5f1d1cac4892b125a23a447288a724361da43ce92b706ca163c1d78ad315ba1d74a5255ad8d3a1d1cac486590cde1a543468ab715c20b6c30786cf11d22394446921b0b9a4adc0f483af24fe2b4aa44d59f0f762b943db8aeb0d3a2b9c3a383b3256e248445a94890cde1a543468ab715c20b6c30786cea913567c3db8aeb15ce1d1c3dd8ae50d3a0ecc95b891f114e248445a9589291217fc3b487950b122b5c33a95ab87b61b3aa44d48908d22b5c2c48794a9131e54acf87b715d62b9c3a387bb15ca1a741d992b7123a4bac49087732b12162456d8ad70a0e19d42b8837b11720e1c1c485b715a62adca448ae086f719241bd88f28e0f17fcac485b70cf60ffc301870715c621e4357848509aa1baaad4c61f2b4f1abc375559fab3e2b94ad2c6870f1d568e0e385630b655686358932aab3f2b9cacc93dd15ae562433a925b0f1e1e4457086510cae16143078adb15be0ffc28384690b9622fc46388bb10f6225c242851f09aa135c2a98ad915ba13249ed9453082a2bac46d8ae2ab331d24acc8ae2ab3b1d9428f55998e8e5662acdd519256d5666a278aeaa82b0724a0a5597918a22baacad5910915564e2e584852b2321ec463558f88b6104aac6c87b11dd5626ac48ae6ab1717fc16786ceab131cb456d55878d6e56161e59210aad31a743a3860f2ad24ada974c4e925d1506e490891f118a229c2e6876903c6506aab7d56f1241560e1849247066e05a4095558183fa1a44146557f917a239a654cca9123d55f6307957b8b9a55e6aba8768aaef183c2e55575917a23f2a63c8c5298d55ce90d92b6aae30a5414881f304ca00c2ab7c8b50d9d55b61d28adaaad71a44a4454a58efe5292ab4d2c10d99559e3998782827700ac012813b2a5555960889556aac711bc3609542aac31aec162555faaa61f22aaec51d0202049aaadc6510cbe127a252c4a50cae12729c4c0e52712137aaacc31504da0e0aaabc1670255555607288110389554e3fe8134aaa300cc07087c88dbb196433584a08003000405246d78dba1b5c336554f8206063c092554d88c218c42f086330d0a18c2aa5c5990b2e1bc2aa4c7410bc1551e427880689a3)))) (q (q (ReplayFast.packedGroup 6 0xf4477d45d7ac9258dc07285d71d663a640c99334acaf011c0218e7cac8717042e1843100e6590a2ebc03502a6175c3ed851d102258f40e25655810e0342b29c3c70589594638f85c10b865914218845300f201cc21b87150cb6199439082f92c9a593c15d9306ac9f0f1c166564d86961522b22c65b0cc6591412484cf01da033c17c564b833e3942b22c6950e1a1e5433296450521591eb238fa6a26744ccb24844b08923e9a170c6cb05c13cbe7978f5304523cfa797c237045a3cbab24cf9f1d52591e0ce9334ac8b196c33184cf01d2021cb21c5890169590699d963f90260712750c803026d36962e08eb31d523a8474f86cb1d4e12a42f28da4ac7b3c040c78ee2a8271b9ca09563ba66a3efab1cc2a11d2158de7d38eab1dd2063c99a563580ee58d26fec5bf0b8237d46ff860f1bf955a63389568a66b16fc2e09334ac6b01e41b95633895214ac6be56318b52167c3c6562f82ce04c2b16c5bf0b82377cb15cdd10c023762b14cd4b1a8e180c6a2560f826e4e042ad45d38a56174a99ad3352c1e589e303860f16d5589665c8cb3197f180465f5623821a04bab10c4572bfd587e2df85c1049a18c403b83729da316fc2e28ed0ac3b009405a561b95f6180c57c5619829a04dab0bc8651005585602480451d8d584e38a871f0a9158467df8fad0eca3d9ab07c5bf0b8258365ba860316d9582e06384ceac1319342b856078b7e17141238202a7db19ec1ff93ecac0b3e1428e8facac073c0428e8f08ac030bbc37855ff8b7e170c207484390861f62170c2a105c157f6497893100f524b6495892d00f557ee2488457081957de1208358a6d31c54390936894f300f453c556b8e2a1c842e085c506b60d741e38222a66b16fc2e0907596de2df43008b76a0df05a409850618b7e17048308b48880f01744348406a0c32d1c3008b44a0b316fc2e08afd15f6180457c50519cd6066c75650439ec60f847a9503f8b7e170c81bc459081d40be0c2818125a93b4612282029d2b3e3c7d2852f1da12ab617386ec94f3043404492d494731cf43ca49c18d3a1d1c95b49b18e8255aa3eec45514f10ae602282b9206d175e3ee855a8ba71124254841910da137a2e8c6510cb20b22199c6910bb10ae602390450092419415c834b20a217443a0854320de174c22a844f20ea0ccc83045d38e82011c822804920ca26848308a7920ea0cce3b289c11472410c28e8333205d174602490650ba2150c83745d1a4ae40bc02390450696414415c804920ca174c28e9061089e17422e9c047208a26c41939043067e174c83a87651471174692b902f0572012483283eb134217442eb907494f3090499a49c18eca172453c49a187d6103a2ebc2b9008e41141a590510eca28e44e0851d064e418482185d7081d0ae602490650572150e0b2853f06ab114c2b2435188f2133a15cc543207e41bc0239045009241940268e951d260d4c1aa83510696416408a87250a8241441f9851907aa413c3d7823d01ee26849e5843708a211e426786b305720be24d0c047208a012483285f3044241d43b28aad076a26822a1c047208a0d4c1a5905907ae41422a0c5410a861c92afac80f0fea048aae7c0f30165572e187875b06b55706101833f048e17e2adbc31504da0dfaad8c5e1048e1762accc697052555de3959576ab1303cc07d849ea63b013402581c095af061c973931c956f2b5c55b8aeaa97f4c2c1c15483830e2b7e23985830af92ade3838ae9156e2b743a7892b125a0c3c1de931d15be163cae5531d830e4c2c1c252e78e464b9a985c66b04da09bc48052f582e62b8e284857295b3520c48f4ad7a63a57b45724ad387fe564a55bcab725ea2b5a55bd31d15ca2b4c56c95f515c64c2c575870715d252fc466891f07464bf4acc8ab6a97f2b4c56c931d15ca1acc278846f09924c2c57595f515c61a8c57387472bb256c297ad30b15d64c745728ae70e8e2b4c56c870715d2562433f87831226244446288cf114e4bd457186a32b8256dc2a881472782573c2a352f5ab1253142ff861f15c24bd456d4ad3a6162bac5698ae30e9a1c1c57494bf15be511456d55c9849a05b41b954bf8e0e2ba49858aeb15a62b8c3a694bf2b124e0c56b867f0f064bfc48583af24364d1cafb95c8a88b141ca2254bf8a06143c56f8adb288b1644a224ad3a6162bac3838ae915a6140c2878adf0b2251945734ad38eb217043838ae90efe52fc392830915a552fe3838ae9297e2b4e1cf8ad2abf30ef4ae854bf8e224c2c57586a90e0e2ba4ac4874115c22b9c33c94bf0e8e48f44858adf24364adc1d795d0abef1c44ae855f588de13aca29530ba63a2b943588755261557ce33c8603283557c634394ba8deb0f5c3b546f38dea194437955ed8f7257b2af7c68909f21baa37cc5b90df157b635887aca63b1c1c574931d15d60e8c1cf8ab715a6098c1df927eabd74bac9b555e98f064a349b555e78f06505c3b355e58bce1d9c20a85510a894d961199364abc7441488d83d52221508634f85b90c0e5082aeec6bd2421575618781870b02574e3358382a893244c45a86cca5cf160423f92e6a63b5124aee95d315be11e498e87232ba9576e2878544a63b11e43838ae9125624b498e95d50a2a145c018839f07462b4c55b81f32b0557560c38580aba71c1c57495890ce61e0c34e89131216) (q (ReplayFast.packedGroup 6 0x50ae02483e728555a8e1268630ad431ae42fc554f82a6553ab4fc08b011a19b2b4ec4af01815a6e25580c0864700d4191569987ce179420d56018d165802b4bc0e901655a5635e87b2ad271d2c282872d0ed623ec44c8536ad230fbc208568f8d0a4e52263c4c5098e19b2b46c103064e048a053c27b014d5a2e03a80770be618ca8c3c45b230d5a26416820ead0f00bc1015685829a041c9b9813491430494450855aad0700a4068568182d604aab3fc24d048a176a159c0910566034292cc0fb24b159f601c8445267559ee04180be86630cc48374fcb833a064c7e55679833e064c72a5677851a0a4c07980b4aceb14bc76948bd917a232a93ad27511ae0d6ab39c08f25a90af606b82bcace3012c02f82cd05f1598eb318f1906523a8ab37c0d71d1159b690d87a0acd71b2c782565d82be3aeab29ce9b02ae3c226e6c6071b9958b60a58101026929fe53992fd14fd580e38a8721035a06a41b04cb18b8232c4b1683ff1ae64dfe3008d6c9963183c3018d6b07fe375a657c5bf0b8232bc659860719613c56b018f8308863e7a6d2cf1526fe3caa65fc3292a2d26e6372862a8c83056c0a98eaa86474cec3fc8124815702ac65f96672ce2199434a83230c820a4c12182908c831a5419180710e1a26e43ca43238d2a1c343ca80ab0646017c32089b98b123cea320c061003e1a5438686650e4216fc2e282932cca080a191c5bf0d2a1c3405586650e421714b2e832300de03cc6d243238d2a02acb2e85c30b7e1c343ca8641081e594c65f966b1e76125419189b92c060f747b143239e76125453c819d06463acc2258ea89e0f3c1c3e4566b8d2a02ac3869653197e1e3cb3583dd033e397ab35c3dd2cd9586e01f803b05251906b298cbf01561a5438687950cca1c842df85c500ca01cc03b8079087259acb2e86411372369614982031e9e0ce24dcc7210e1a0a1c19b832307ba3d8c78c83292c351906b2e819d06463d3c78743238e4216fc3868273050e3cec53c83371d3a126424a8da51d663a8c7548ea504620c8c2e4815901ca26e4320565d8cca1c842df85c50e1a0a441468a792cb959ae65f80ab2cd60f74b375671997e59acb2980ab0d2a1c343ca966f1d321c842df85c30e1a067c0c98e551de60a1c79c83371db23b8ca7f83230b923ba43b28cb2acdf064c76f566baca602ac34a870d0f1e59acb36cf630f764cd2b35c3dd197d59a603f80a2accf0f741ef8f428bc716fc2e285e2accb04ac19c4cbf997e1a5438687950b321e3ab2fc0e701b23a2265fc6950e1a1e542df85c3197e16242085541aa820ce2b2ec339040555060af835aaa7f16fc2e08e052a8237e20afc15f2a7d32fe05586950e1a1e3c3ca965f2cca16847848f010e4216fc2e2870d0072111465f8319066e0ce40fc803f2a2a16842e085bf0c563bf47888e5702ba08e43b2933503323b5c086812b00c2057c96a8ebb011e011473c80d52cc132fe2df85c5197e168477e832506463a6c77b965d040558961e687b2997f16842e085bf0c563bf478885bf0b821d94b124cb9997e32e2b32c6952cb5598e19283231d39598699d884706d9597e05586950e1a1e3c3ca85a12cb1597603a81f90261596e38687bb0f1d596677e83db1df502ae05596538b8216fc38686950f1e1eec315564b87ce174ab24c4950169586e2df85c12c362bfab23c5bf0b863ce278ac233045a3c52320c64103e158ce01c80371e35580e22584471eed4d8e0e693629d3306740c98e98a25b05a47a740ab8d2a1c343c787950b421eec0554eff81ba03947334c9d8fea44b22ebcb250c062c8a055c6950e1a1e542c486950e1a1e5433280ab0526175c1468249193a05a40798efeaa2700940954f398932104264ec7210b7e170c386833d2c6a0dcc0b88163193a12642064c9d8e2a1c7c2a585bf193a3ce47538eb31d2e3a947558e9d0a5e17246fe8df90c0e37da79cc70d0e420cf40ce93351f063e9ca898f38993b1c7c38687150a961c8419e8e9b1e063bdc75d96031e1214bc1948c9c81571a54386878f0f2a16740554da5806a00e475240ab9da20cb418c824504e602ac1438da52c92039478793351d6639bc0a983d31ee20d1c769810102461fe43f380a300fa3a44a39c0ed22670aec17c4f0f833a592a6d2cf111d36395c0d0933481571a5433282911da20cb42eb870d0f1e1e542df85c30b1216642088f0f2c9a3b44196964901ca118c8998245007e0dc403d80e92cb23694b238ed1065a091401f837100f603a4b2c8da5006a3cbc05592d501fe0c640ad963302265854a399652acb3196c2e085c504460d14a59565382b659460ce8122ac9b007402f80b4ac6f4cd47794da58cb6198c2648da4ac67196c33184c91da20cb418c8245007e1c7c390837100f6034c07480ab25aa03fc08d834b2cae3cbcb198da59b4a3ac2b19c03526761fe409181270a3a58f2787c7150e3e151432d866309923a6c7828f031e12580cb198f0e8baf1a54386878f0f2a19942ce85d72c6e59161469643865a3b42b1bc6950e1a1e543c7859d0bae05a4332824906e60cb414980f30b123bfeb0e812a8baf1c5438f85c10b865914218843708a6593434a86652ca20a442e085c32c8a10c42278453087201cc21b870d0f2a1c5432d871f2ca65954b2180892cae175c1a385488baf3cbc29485d71dfe) (ReplayFast.packedGroup 6 0x1e422d81fea5e74bcc11141ff83fe176abd7c3af0f7a5eb6919866124215eae1e99106af531d2434d86070bd250743b457a78eea141c47955f78bb6178422d922d281e57dabd2d5ad0ecd5e8e03a823f02560cea8f4c72d23d15e86ad692dcaf3f033c0de579d8bc256c40ff579b8d121acc23790b709925a5c4d0849ea5af1b0496b579988de1a2485b9697094150be9ce85090b1e50bc48e5797811202dabcad2dd11b22392b9fc5892e7d531e307872b0ce255bc4e082cf1242531c146579387120e2c560434186120d02923c73f2b6e0c24a2e838106835994086924706820ce2b32c3092b06080403a82452cc95e4612684550c695e3e34586f0a74f1abc37793a7271d51661309458af1b08843ad950f06b217fc1b18768af1717fc367578984d249fabc3c2d72add52fe0c394beaf0b183cb6d57838cf21cc42e656db8d425b6abc0c57b0afa145c23f8030aeff087c0f0577d8a2a11f42bc577b83e60782a77c75b028e10b4a29854f29de144c98057798d1211cc9c1925f8e3e19b227dc4fb24bd5ddeab7874707b65dc2bbac6b3099d5dce345826305195dc6307976f99522702bb6c72b0e623792bb5c24d0c6955be34e86711382183cab747ad8f5a1984baa534d8d76543c11085ff26995da635a825f05ce1a2c162833f05195d9e28788e2aecb098c919576384be1a2c3365761a426543cbafc455085d4d0e16b9342aebb1a9c30096da8fab1a2c23c87d4aeaf143c9c14bc38cf619f45e148f98f26195c47c55afab5e1b3ab97c02704c259da969c0b701164b4a9a4c69504c64d22b38d51913814dee27e937a9b9b183c6e644dd8b821372a4fc77f293d53563bf94d4a8571dccbab443b887650aaabdc0632ce150863a894208e731ce4abd550b8d26542a142c5bf050948763a5921ca79701449e5491b88d2246ab96c4492e5d5c9e226972cae1310fcb9354698e6651a2b6dc6732e114dce0839372880b10fc20256c3820e5b6ab49c5532d25192e0a696c2827701a409d437b8c960deaaa6c24d2a994f263c093c8a6a7141c9a954198e6e5062483c6a1120d5bfe2c396fead1b0554b46569b81b65a6a053c0df014d5a7606d969cad33111cb4c54b18b7e52c2a75c15129d532fe1138cbe9d8b035476244d1887e1342aaec1512ab950463a4941083af16f40eb43e98b760fa2ba4c0f32e91175612385d4ae6f1154b9b44c188aa1302b8ac45f2e29461e1239186aa2f089ca8b55778ce255da37cc6a50df156a634295a8a9df1d6ca775515848654527cbc0db1f2d3dee0738f7a91d71d3447548dd8296237246dc74d11b5235e11e88d695ab2adc56a5697810e5a5abadc1671e9d0ae602182b89343113c4d0565581d25952aeec3cb2bb920ee3a9883aa8e31d04a38543b889e50ea25ec45109794a0e2279282a4ef00fc93b57598d82033c16657578b72488497e5755877e48cab89c30d2e2522860ab88a0aea708241ac575185ce52d2ba7c6b12b095d3619d815f06b95d2e92887a4a6b709249ad574984860a1c17d5747848607faba2c24b0c690cc60b48330add3102cb74840eae87112407387c8ae8303d405c573f8d261e522eac45b0ba90cc6198832eae7b01e403982f8ae7701140a887daae7307fca4b8200a7ab01e403982f10d6a0bea159c0ed01a20acc9ea57378be610c2b9ac4af01855cce35986ef2e63195c267572f895e137ab96c2392e5705743ed57298d161bbab93c52b0ab95c9607991f4ae47035403e84af2d3a48a426f57218cc219ac269571f81ea125479d571d8ca21984146571b87da102ab8cc0ef01a149661259258ae2f025c04a866c898317bc2608430ae2b1b9c95f56dd81ea5b72b89c30b00615c46359846f0d1219b20c4c901031200c2b87c67f08d212129b0c77f26c15c362338484ae174b0c368570985ae1b3ab83c5c30b821c7c38a85452e0b11442184deb9f02041c6f542cb8fd21ff4060800b02690b0e165866105855c0e35082acae031af435f86b718895bfe23986930af25bf6387879494731a3451c56fba4fe1cfcb7cc6590f295bd6b7a849aadef07d40f0449d893a128434789a0a3eb022405951e98ea2154ca10506da0da47d425591e8adeb1a5c05984a4ade71abc2fb56f1a4364b3ab77c1a70af95ac622183e709525ac2b76d33b114a1572925c40b07d60fb426441198232492ab75c07d01aa0292b74c68f0bb55b9e00881ecad770f9cb5d56e589525aeab71c03908864ceab70c45300f55a6e041969aadb700cc072814d2db55b7e40781c4adbb124c05a56db808a557ab24c0f52c915b0e0c781c4852b5b0c091428b8516196414a56178a5204daa76d5470839101628e83e729da585c20256d9831e5a122eac5d50c615b5e91484e4abeb57d40e256d582e25ab2b69c1952d795b4622d840ead9f115421956cd83fe0ccc10156cb88b21592b64c0f12d8f126405a56c582e211842b256c3aaa61fcab60c0f1016952c618394b087d70fac227840aad7f038424180a4ad7b01fc05256bb887a10629b9c14d26e604dab5cc24d00f55ade06a8483095e3b12b5ac453085d5ace04380e901695ac629884188f631af43d856af8886137ab56c24d06e55aae0869680aa630124a9856a9802e007c03d56a7802a007403d432f822204aa195c32f06561c92b52c43d0952137a64ec7e31939))) (q (ReplayFast.packedGroup 6 0x824a42577b8f721edcbbd57f5860e1d040fe95f6afdb08241b18358aef70e2c5bf83cb07160c1c41d95dd0e5a2cf45bc91e92fda2d6a486c5ff1361213656f9383030a0604486430b86165dea381c5070d42095c3bb86752afa4a7c37d870310995fce35b87530bf15fc63dc87b71a6234b4bf7c72d07965774183883b19da349c8f48d092fdb4c1c95797eb84120d8cbd457e98aa61482bf3c24f117122ce4d88d1e909b1ddc45688b311ea2134324837cafcb116420557e38a0e11ac2b8529f88d24a7abf0c6a1248d5dee130977aafbf195c3358292af5f11bcbd757dd87de5f4abedcbef17b247a460157d984ce08740f057d7807e00ec14557d18d7e0f2490845dbaa925f442ed57d587160e2456754b1a8e226c4a5883ef2fa152363a5948cafa751c44d897d188b6102abe7c4e92f9b11bc25054a78d424b72963d2c70da149a63a094a6a48f0ffc9234cc78d1249a20ffccc703fd5f2e3ac938e83ff07fc3dd87b919920e745c357c9af8a5f1e1d08c10af8b0ef4a2e529fa53e55f2663c3bd03fe1eec3dc945d198d5f0e34188b8af83092417841ffaf5a07fabdfccc1198a329464d91e919755ef6131830907054ca634f9328af73181c36757ad877e5eb2bd7c4e9099d4c2e98592e70705574e2bd857d0e46574abd5c3a117ed5e7635e930cae8f391c718ce310c0638f2b7cc60f1c81599645a86d0a2071cdc1ff91032afb141c9e141ffa5ca07faaacc8c510f24f62a97c6712af93f6e0ce819f1fb54f0e2348570a6a35a7c05a52d3acee022414952478ce2183cabb916daafe1b3a881d5970b9d38be23792d683ff07fc3de4bf981e602e21a7c6510cbe126a0ffc1ff069e2fe428c82f287db0fb42084bff8d264ba25fcd10302e645b42c4858517f238bc1de924697f32ffc6058c0f17f22f3c91fc7370ce2183c28383ff08d248fc2e5516da2da440a91fd5970ae145b691f873f06825cfc017841122da5ee416d83a116e62cb41ff917ca2db2ffc5e783ff22fa14643694e2f975238ba881d55906ea45b42c487870b0a168491f83092cca0e0c0168025049e09a420880b70da6440c1d08b7317022e145968b6915aa16dc338860f08d21dd43509794a2072ffc5688bcf07fe440c0cf9006a52f5be41c1523fa2022ea61d0839d175148c635086cea2db0ef4a7b86d322e107fe1a781ff198d40160fb8030998f30441d08b868a330eec91841ff947216742c285990e7a5cfc34681ff22260bcc3699313077a05fc9698cc722de401428c819f0eba2e142a98b5ca2270f04bc4509da1c606647f841ff9472166439e973f0d1a16fc88984b926260ef413682692c465e740ff86d3213a0faca288cc722e645bc8b6923f033a14ac5ae51138d1a1cf42df82f304d20f041bf95b72f3a07fc9a886bb252d44065818e4987362b42717c39b1605331e88085a122e132f602e885d09bd2fc6050900a973b1d2c420c5530ed51b4e7178b9d18150d3e1a787b72f5d0d3e1d797650da65ebc1d79231069d1ce6028842b00610d3e1d7923304de19ac3308659061e0e0492395b706ea061c0bf97bd0e720d3c7248e37181e390ca608cc68e730c3c95793c1077308fc111434f85e654bc1d78bf12f8654cc3a58739197a1c243ca85990b42167488983632a6e0d3c3b581bf11fa034444884c90a421054b49962d100a21041dc82d72f5532f65f8874b0e7254ccbe1952f075e5efc1b1876b197a23ec104889906c204cc0d796930a6a1054269974727855efe1d7835b06b204f40d18223222601e42b257bd8cc20bcc1d7875b26f25f0495797bf2f7a5f0e2a98bf0af831d6cb1a95372ed617dc2fc821906960dcc03481c7006206fc21480d0af7f1d6c1d7835b027a068c65394358aca0d54a1a57bba9be4cfabd0c0f523e9530633886012b7255fca6055619176239265eccbd2f521d2c70154d584425582a69c3d7221138be16d82d11901330e3ad94d28e73330c6058e331c7e180c39c4cbdaf5232f46028e2f0c1e1ce2889c2f317e2154c653d11307aa0f5c8834bf1994e0e6c5f8525fa4be15e28d5c6071c5d469604b8089094145968d590a50a3a4692889d16507b2444a369c3af2f5e1cf43db8a392e7e16142ce97650da54d862838570982f013402581be8da70ebcadb868d0e7a305c184927f2f120e04330866b04de05fcac1803f0a321c5c3a2875d0eb6575cbde872d09925e841fb97b307ea01940184519ab0600fc184838102e65e2493f866b0cc216fc9b0937929aa140c28c83ef07e6176426485ff2a820d8cbdd86d32f7b303c1d08b84af77302cbdcc3a117011b4e39686d30ede154c5f883a116b91b4e48188fd116a4bac36986430d4215c463555d787d6176491dc4552f65305e1d7868d0e7a48c41d795b72f3a07fca2883f72a5e16fcaeb9233247e48ec33087452496305cbd0d7b91c1237cc6c88e0308d65e82bdcd5330e96154c28f8897120a0f3c3b555d78b7e575abdbc0fb05f5188631082430bb51b4e96e86d3179e135c5ed57a18b725d1c303869b1be62fc462f87750cee0944bca46d3a5ba1b4c5cec2d717395d1e34d86070aa647a43b397a117b54f0e70e8e030b1a36aa94bc73d0d1a07fc95f9747252d4d4602082690efe19b41f6840b26a2013cabd93c2af6b102cbd9d5b10c661762bd8c56502ca05c41ab41ffaf3a) (q (ReplayFast.packedGroup 6 0x1dc42dc869b0c0e1d242f4980d2db620c40e9836506d20424105882b060943f612a869704e612040ff87330ce61e0c48588a91222224c48988b50a0e15c42b684650c86191c236846b2e020d941b485d3261a5e14b6d82d70c321d94368851f09aa0fdc201849b093e219c41f85990b42208444281f109be0394883974921f9174e33987831222229c48988b5119e181c3a485e709c21b343b382df0ba55c0624087330ce61e0c48b87d31222229c4498913116a242c3b88b9d301a604498697852db618643af851f08065f8442f530dae024c32c08d80d173a098c240876b0ed220c42ab85ff0c1e0bf461782d70da2604407294aab0230f8cc07c3af06fd603630387490ed1601e5d88bb7298a2eb2c02c3a515755ffe1d18b88a957137c2ca883d110530beb80877b185e4ac4aa185c10b7e3462958cc1b183e53146124c2fae0230bc95e8715295530beb8092bd25621704636425583fe095461792d12fa26012968c17329cd30be39986730f06242c4548913116a141cabe85710c8611acc0383a317550956617825525a25ffac05c3a516095ffe39986730f06244c45a97d1073e5ffa968c17325a109560b987330ce61e0c48988c504aa5ef4c0597d11831602e3bd8c6b0eae5f4469dd4b1184530be39986730f06242c4548913116a141cabe857108d61d5cbe883cb10765a546178d3b3013181cb6d5807877e1d5c41d9695178234ec30392dcb00b1ccc3398783122622d41d18b892db6181cac38bb6a45b48b48e1580397122edc5d882d70d42531436884d7175960061e59310afff304cb6d86072b0e324a916c3af10751f866098c8d19260b5c35094c50da2135c64446498e821a44916425582e65ef418c87330ce61e0c48589111126244c45a92890a0e1dc4bc296db05ae1a842ff86070da226c468c8cd30d6e1d4c2fc84db09ae0824672883b298a0ebc68082a9055e1d2c2a98649010a095406088310a421fb408287e0aeab098cbaa577b8b725deaa9dc111025d0f36975957c865711e42be41ff86560f345c281ff2a755ff626b970caff711e496b516d8e6e19d48b694008d8f0ffc39b85b708d219d44628879117250043638484aff31cfcb9f57f7878e330abfac3c7255d5fc606280fcafdf051c0dc5591ab22536abf0c83d0b295f6e4498524af231544471432b83fe0f3419597912fb61eec1c58b80afb707fc1e6832b2f220e2c5c357bf8a1e1c92bd2c6a511b15e4669a87bb1a5d49263969248a9175e9496e50998aa25d9a5cec72d1739384e282948a86570f3484c832b1c255dae34f938aad231b0423c866c98d70ffcabb432ba1320f341958c6b187b0e2461e552f811206329f4c40f09494aae1108358a253543cbc8921298d71b143de873f0ef21a54a8185890b0a16849168c6b07162cb45b98b6925e648fc59f8173255531ae1c58b2d15d65f845b9432b879a0b6c84c832b187b0e2c568474587ee0474292432b85ae0b3c18386c50f7a1cfc3bc86952a0616242c285a1245a5efc0f1832b067204740af912907b619c4396860f0b9a2314481952f28221bf43a293e906ba30f41108d7086571cfc18382cf05ae1a54a8185890b0a1b143bc922d2f7e078c055872d06c644a4a978c6b0e8a5a44195512987162dca635c2d70d8a1cb4338860f0b9a22fc45491290c565dac22a92130e0e30f463581792af944a61c583df165a0ffc89457bf851a0cf412f811d187a31cc635850727d159fe36084c8a4931d2c924567781ca4dcaafbc119031955fe56f977d24a542661e681ff21322efc1d08b18a90b0d2419853e98e5a0ffcabb93e90a494e2e26b86cca5e71a7c307867107fe135cabb90f1aafe1b3284cc1ff079a42641e686c50f7a1a543bc81ff0e7e540cb9f85850b42337468b846921e248b46909247247e1a8434f8173185a33bc955c3c72f3d48b61839471136252c49fe967f0eb648b2878ccdd0cea1cb416782d7185a097c1488cbb051a026c69081e30c1e0ffcaca85cca14b08fc1614fa9a1e2588c8524e13870e3ea265dc1fd2fa600a4b3b4c09832a14921e6c1ff0f6e1ee41e68c0919765efc6984cbb99764e2c6964cbb87965774be8921110761a6465d8bbd0736325a604cc091a620e246064c099c2634b41c48c089c271d5c1e595dd26965f44bf7921110761a6470987770b72181c95583b11736312433b82532f2a47a4235846718ba31a4bab8c3aa5574f3c179830722ea18ac3a095f703ee4bcc98383892fb5470e3509289116a230ca4292dc879b1ee43db81ff23860f3495597bf870e3312bbdc75111e94aae0ff87b70f72470c1e692ab27170e1c66052ab83fe1edc3dc91c3079a0f2caee97d1242220ec34c8cbb99761cb4303874925563054624836523d25ea43b4977b18b94aae3a486070762095c16b938b06c60d94bdf814706ae082415492ab0bd14e2e3a486070e5a5ea43b483870412240c9c597be99770e1c65d43cd9a6234b464b872d06ca0f3461586a10796577441d8ced1a4e47a430387492f5234243b4977b8412240c9c5d2ad119e4e2a1e6c72d0d7e097c1e6883b0f66349c3aa97a91a1208248f4975919d9470e3dc87b72fe21ddcbbd8e470eae0f2caee934b2fa2484441d8db319064f3434c8e412fea0ec412b85b91c6a18ac33886012686470c47388e5107220d425882aca90b) (ReplayFast.packedGroup 6 0x1ccc16b86a1073e0b7c6678c870eaa52c4669860f09c10b7e1cf86a105ae0a5c39981d7301a2e7433992470f06138448985ff116a1f844d882ab874a2c3a12ac6910bb9075e339873303ab518447e41d383a616842ce913083a747e42d4913a810b4dd40e2401183fe0954008808503aa074c0eb425dafa22e220e9c36b06d20d9439985070ce61e0c48888933002120448588a9122622d494487712f0a5b6c16b86a103a617fc30c86070eca1d8436885710a3e14841fb81030fd63464a4c8c9283ab021400881ff03aa075ebe897fe83ab021400881ff0e6619cc3c18913116a5b6c2ff8911114e60345ce890b1152075c9d681d483af1a843398913116a0b5c36896db0bfe4a240ea84af10be0e8c5db41d58746601a042c255090207fc04281d525a2075a0f8c3d507c2447a0ebc7330ce61e0c48588a90a0e15c42b6864308da11ac2e9930c83ab1ccc28386730f06120448588a903a64b442b841d38d42141c326864708da11ac0e9408583fe1ccc3398783121622a448888a70a0e603404292d10ae211ac986408583fe1204968808482ef040c09140858d421ccc3398783121622a428385710ada1934323846d08d65c02008c25503fe43f404282ab10120da41b283630e66141c33987831216244c46788b51222229c8838273112623143bd877129a21b5435b817700221b3c31f83a515da075c3b1883105fa04249fe81d52f06245c0e8882f1031075e399851f0a420fdc08e9471066a078cbc181d5afa2308a008c7330a0e19cc3c1890b1226233c45a8911114e441c36a836b06d20d944499801090222043b8860f0c321d943b0851f0a42040c0ea94d10d6e1d4c2ff85f7082a186430784810ce61dc40eb86d10c7e1a7c41894ab0a6e04d440287ff102e20fc008840283af534435b87530bfe17dc20a84d9295614dc1d2829483ab01743ec8869060a100a0bbc5c106d60da41b287330a0e19cc3c1890b1226233c45a8911114e441c13984811152224c16f825d249205dc9d6856b08ca190caa186cd183e515460d41778e6619cc3c18911114e492428388933002244c45a81d50aae1d9c28f85210dfe110c1fe83f90d9a191434f8177116e16520bbc1030fee2074414812303e208440bb81d70f8907562b487330ce61e0c48888a72492141c44998011226231448587710f92017499d87db0fb21f5c41e88690ff2208436487632fc21a7c48b81d50b7616f420185250206048c0bb87c283ab20c446c810903aa20ba48bc7710b6e5e0c41881d103d51b262b487330ce61e0c48888a72492224c48988c51216141c3b887670a3e148437d8103024605dc2ca869f11b21f7c00881cf2f06100a12ec7330a0e600433987710c1e18643b286c90f92017428f8869080616ec006801108da097446c480986d60da41b287330a0e19cc3c1890b1226233c45a8911114e441c449980125121dc4bc296db05ae1a842ff86190eca1d84368852102060b743f5c7530bfe1adc2fc82090d4220ec42f83af0086036c92e87d9060b16ec008881710610b7668c89b1192502160ff87330a0e19cc3c1890b1226233c45a8911114e0aac8838893300212044548b9d185e1fac3b4876f0df6155c2ac8085275a15ac32184e10d9a0b7416f84df110e1b543ed408584e607fc39985070ce61e0c48888933002245c3e98913116a242c3b8856929a21704182869f09c21b3446c82dd010a1b54ba1880904ba003c1d2817c8dab5f444c643058ce61dec49a83050da924d649a82dd05be5f843e44935939a558c4c647eb8e6619cc3c18911114e2e74283890b1226233c45a910711521fac9d694aa8fd7186c30c85ff0e6619cc3c18911114e2e74283890b1226233c45a91071126600448b87d310fe15a4a5594d10d3e1adc3a9883b0bee0ebc20a87eb0da20f8c26c839f074a57d42908559038a204449a87daabeb040c0a995f48fd71a7c30d861930020b7c36584b7008659ec04187ed0fd61f6c40585590a42040c08f817cb00300d401c8524a9a35f4461254ab8bfe5f449584c2f83fe1ccc33987831222229c5ce85071216244c46788b50556441c0b989170fa622a494497852db60b5c35085ff0c321b44a558c2f060a169c257885f3002340aa55d3ad074a2c1c58894c5161530be34b8305094e12bc42f8d031a32051c47185470e1e4a0c2ec485f8d6e1d4c41d85f9075e5342182c481295603941f183af074a20ec58842ab89021ccc3398783121622a44888893122622d428385710ada193423286430c8e11b4235981305561d2c3b0876309c21b3428f82df088652aa155c50709021ccc3398783121622a42b8864d0c86191c236846b03a615b42e984651222229c4408893122622d4155924909c21b34c08876685571204283860f0c321d94617851f0a42100c42f886b0ffa106cb16853683a70d9439986730f0624444498913116a4a2448587712f0a5b6c16b86190eca1d84368851f0a4220c42018105107e2194182888503a6137c06d82aab0271ccc24085d30ce61e0c48888a7122622d45ce9701185e1384366876f30230b7c2ab94aa985f17fc3078c2eae031ccc33987831222229c5ce85d31126244c45a928912161dc4bc296db05ae186430d86d10b2a5c0445b883110c61d7c201851eae0352ac2ca80db116e0aac41481d3041d43f696890fca20f))))) (q (q (q (ReplayFast.packedGroup 6 0x4f1c2a5587388ce4f62c38c6af0eb65102415c5530a0a1cb444988a70a4620ac924431b8c1e19c43a3872d1242247c3b088c5114e173418d87688adb49442b6532d8a424cb42b547618c1e16dc3a387730e5a248448f88c5114e1d8447a586f819e1b04c36d2d70cd60b22c35c0bb05996136c26865f25ed61a6356846711b11f8623587e0b0cf033c0df52a1a542247ac32c6610521176634285d88c6f18dc3c158638c0623aaa1fd4c5287e5782bd2c5b92f49618635185eca8df4bac3e5946f26c1617e28c95b7044551063a585530a0a2204453853328824922c2ec91128bd616e33888b89d6f0c4475b5859860e5f4c9fe9269005a0dc4095532ba5ee197c995585787ba44e43b29142b0ab17fc26a93a6866b19ec19a457f816e5e5c046857eb0a75d045fc86f0b0a31d54392519f994e467a802d4552009613e01f803d067961363aa87b2866b0d8c1ff872d111a224ca54940103c61d9419a811d0a4d612e1da982ab0931a8ca155847a50e1e82c22c7d112464ada98ac0b72f2e09bc98a584390ea122aa4fc759293d61060b9957cafcf0fac2a653d990f223142db867b2fce4f62971d2e3244d1d163488744b07f27049d88c6ab07b187ca62524f878e493ac1dc58f28711efe3df881903d55da61e39768b073563c20984570dd560de2a99206b06b0ffc6045833830e5372c18c5912759525647a92eb29294d0635984eb0ddd46b68d682db26824642b36d66d11f560be2c79456b05b247c967582b8d564adac14c3c72f19609e3ad938eb04b08ec11158238d3a1382ab9d573121560861e3927cb03f1df435a926ab03b4b642f6581b8c065044a0e88eaabd757ac48e5321837e06ec04780d09c5f013c3bf86890d6a53dc134821b02fe38bc99053238d6a4c8abb1c6b52ec560662a485470a2210c2c0bd6550371605611e82f0b0271dec35f9322b0231d543d758078a3a469ac02d13f2186066c812580384961baabccc4eb2f315ffe30f86eeafd31a2427597ccafc305cca5657b989d611bc24f574382665d0abd4c45708255dee1c38b12ae870d8c93e57018716344214ac10102960a52afbc33706620cf2afad7172bed3f8e0d08fe2ab3b0f2c957554187160e1c57b54e797f6180c60054d38862151aa68c13306c65a4aa58c6b70bed52be34a80ab295d48c616b9230a957116420948e191c25c32a4bc7552831522e34d86070e92522aa46c68d0bc1518616b86a10da15156020803f0bc1401680285daa7d71cb41ff93eb18d5506635f9624a793141ca0c530d874a2e12968c5052fd1497e2cc9766a4bb1414a4641ff88e61282008c1ff071a0042916c1450a26046a8d2c3c726ad45c6a0083ff2b39459e27892d6a277187ca8751318aa64924415851ea23f1d749b7474583fa55243a29268a20f224c39987710b6e50041ff88f50ebe147a40bc2cf0521004600887b903fe205c1d28b18a1fb1c7438f97109c5f1c5418783bd262a060c9bc817f25a9205e0ff80110f724b9440b4d9382c64cfa604c90b115255f428389111126244c43c8c088aaf155c2ac964098133024a6d4d3b8d0a525a632d28d28bd30be1e39540939b198c392498f877a2b5a4c6c1872f7900460ff878100221ef249ac6b90bed245eb898724916f1ccc3b885052ef503160e480c5037d21a626c916688071724201485f87fe5c3241ec2691063061c98a482b8bfe0fdc2ec482989d238ba40bc3a3074a2b423e0c0db09be1f0444148098b1a4eb23f5c46711711f8635688b8802307fc1c680108f9312a42f3476382f25f8a3b0c7670a3655da36ac5ff2a1d1b2602780510bf9191e105882b1005191634d97b8802300440ff97ad074a2c4a30cc0790445174e1b28b9c8b7b2fcc1688c64802307fc00897ad07964f24bd6883b1a4a1a6c33987330f06244c45a97d118524d0cb6d8d1d0bfe26c41cf8c948b770ffc29244d9a9a645c2236c1732f790b7e10492da83af05ccbf1401183fe00440eb836306ca0b7cbd683a5161a4e0c38b87230e1e0f2caa08aec87f3076411143058d36181c3a485e885bf0d94339873307f21364ab389131222233c45a88a705be16ec23683048b7722d433982d70d425b6c36886070eae0f2c41d969519aa135c67342df8ce60fe41b284d92ace244c3ab8bb3116a0b7cbe88d0f18421adc91644d98ce61ccc26c89130f0513663bd88c509b21d5cbe88c19182631ac69d44d9916a5e14b6d85ff0c0e561c16e43f98ce65d54ab383f9122511b634d86070e92179c96e8767249210542a8825d2fa22e421fcc3f907fb061ca7343f9916a19cc16f83f9077e20ecbe88c6287f322d416b86a10da20efc41d8d5d09ae1d5cb4a8d9285bf1a6c30396db25ba5f445c9425d8eaa576a0ebc01103fe075cbd6825d0746601212ed7ad06d24e0c28b871f0e1e2b7c2c18733074a0b7c12e95ad1739097633983a5073e5df423986970ef609741fc94d10d6e497caa1826504c2263c4c5803087f319cc1d2839f0d2e1dec16b86a12f0a5b6c36885ff09aa0b7425086b7050a2c3a1b4c3a516190b7ebab8b0a84bb1a5c34d86072f521b3c3668209059e1354beb91a5126e2bb4185803083af07fcbd686730e66075cab38913122222d44538b9d301a0e8c3398bab04ba5f44b6d85ff3005075e39981d7301a0b7c182d58729a10b7e0eb8b9d0ef6) (q (ReplayFast.packedGroup 6 0x1a3439e93f72b625ecc2ff807b0d6662fc448960117f11bd63a3872d2256147c44788972436241437a92b6b00733d41fb924b0a3e1b044478c252436612a9f8d8032fce4fc2c01cb1130060e9469358038b36158466a8cf5284a346420993faa7e3335427a85ab27e2339ca8385851a1e1ebc694859119ea4b8c3a38d24aa0f5d9c2c553f18b560724ad18cd513b62774a83842100f64fc4693858b0cfe48d423c80c5034a5dd29f8d3f10d661a1cc0198bea7e3335467a8d231a4a5ccc9f8873d0c555cce67a8cd51a4a348c1f593f10c561a34aeb55078a8e06a426553f1a7ee346430783ff23bd4afe06282dd94723462062c0c5075e348c3d78d291a4e0b743c1890b2436270469242dd9a4e1ccc67a40c59a4e0b7461287af1a52276c4ee92bf0aa2158c2b08cf51a4a1ccc3a387831222051c453876b06c60d5c10a80c500f54afe3d792bf1a514ee6c5793a99052339a95fc1472ece33d46878733247a1e0c673890b019e20a445481c13082335216ec2971a461ebc6948d2705ae0ed469287bd2f0e45dcb9e82f3073e4afc16e47af8f2e1d541e587af002233d227ac4f51a461a743508d29292e309227ac69909ea309435595851a5113d6a4b8d290d52339c27a8d0f27e25fea27ad3b90ace13d49b6c0270056063227ad3a9292e34a43548ce7019e1a644ed89dd0eba0f1c0a381bf09ea10849f884cf0cd611ec164936d2a554fc6a4b8d290d5213c467353a9a92e34a43548ce70d3213c49d453b9a92e34a43548ce7019e493a9d4c2e9019e133cb99866b0482630227ac547099611740b784f500f5246621695d691231cb4283876711fa4bac448957d0a42063c9d44281a5461c5c38c870912321dec313861f0d0a1acc27893b905021784925926527e14ee626584cf08ee5b3a140c685274613c431386290b7e03b40da81b32772541c03d816b050207d408d94a283ab1cb433981d52491648e28793dea6c7089c9b140bf80fa02fa2bac725023215d40c65921934246da9bac4590082012c076935a8c97035c32593752cf5647e8c890a30a3a4602c8ed12b2272147484b591b88d21a0c05084890886536ac8cc3d92345645e29e84cab22b1a2427c86eeb22750041ff9590b22317fc2ee590f816e5e5c1378382a66713ac3599332a8db09a4a36590d8a1216349b5590baf064e14a2f588f8d6a097c173988f058d63ee34498fab2130404191590788d222e2c3cc5bf30f14c8e3bf9322a9531cdca544403888e100a935c77d24d55f561c697d4ad231df4b484cc78efa331abbac4f12ee95e1e1da9786ae5b036cb96573581b65cd209dc06102755ffe34297fea9cb1cdca7258618e9a6182bdcc6892f71500639b9400aedb1cdcbb6577f86225dfa479c7b711e56416933807b0096132aaafc0472abd57ce39895f2a8371caca0d431d8e5e0c723e6c74d0f99640e2ff86030bee3912c80c21d0e7163fe2ff86030bee38faabad575282123ce2c298ff0f1a23cc384865f0f5563fe328865731fb1eac38b85788bb71d04bbe857b0bb607dc92948c18e122302a58c753296163ee27c86f0b1f313ac26458ed80ee63b2c7bc73f27b963d602480450a6d63ce3469454b1e331fc638927b1875514e2878479247257842cb9452b1df033c92a48e188ce2382c76c06f0a0163ae1fb98e98bfe4fdaad0c7b92b41639e26a85b29d73040475c53298cea4ca2c72c38b071a2e1ac5ec7593179638e34387bb0f2555ce2c2850f2ae61e52c70c38b070e2bcac6fc38b070e2c02556c68b0d6a2ab207ec0c701f9637634e86ccb1b71aa4be157ff8d5e5ffa31bc8fd11f61f2c90d8636a9471acca51560f82a2583aac5c9b12b16560283ec19d20f91fae33f87eab1b316dc33d98d78eee1aac12b88b8b1ab1cfc3c858d390c2208aae6c72b2b9952be3bc94aeb1a313c42d85287a50e1e92af5d3f50b2257aac67c47b099d633634a94ba91f3161447c58c18d826302c65c6c12965632612f86b505ce0b12c63c41511b563163218572b187181c37c58c1819e0b1ac5fc6870f764e8ac5ec42d0a9d4fd635485910f4915f62bd857d0e1e4fd2c5ac6ab316962ee84b8193033e421479d8fdcb1731d6435d85f8b16f066480058b58d523122c59c6230eb21abc21285f6b16315442d958af99aa339cabe81732f3d62b620a8536b157057c2a458a98b2633b2c53c60711b544c63969130b14b0de4a3758a38d26161c3c958a18d0a40163a09004b13f141c31c54af8d8252bac4ec81b03d5624e12882d304fd56ce35d95b2aae71c242a448f3b1261e3231fd28b28bd04b600f812c8c7323cc31c863f2ae61e0a93dc72d07fe49eac4dc6af28814b4639692d0b13319cc3c1412d80c204b293cc24924f1625e184833d021a560a1e6c3cd123951fe2db947f28bd0fd621383f4b12b23ec5ce58938e1e15e2c48d3e725164b3ac47d6b3051d582612b986886fb58241be527b8c1e49ecabb588dac4604bc18b8380b11749fc32c94bab1131ddc12997c2b10f11cc2c392f6af87119cbe154038e5a500a973c18725ce5742479c77111e623d448e89110c6d621630385e6a6631d1c99858838d5662064649251273961fe34e939cb0fb5c5c0c654958eea1e7448f949512395e6e275979ab0f70ebc4e058798b8218ac7df49358eb624d2898c505226161de04496c0b0eb) (ReplayFast.packedGroup 6 0x48c4ad788e906c6233437c959d1b7d340e3cb801099eb181c3008e3499cf345467d8d1f2792336a66ac2790915210e421861c86370c6c9984c93a44e565ca724c2588a610ca5dbc2d72651277607b82fa93b74b0ca3048f388be5ae2448c21319e90a061b2872f0ed1084ec60828119aa56c4c60828119aa16241098d03112234a43db93dd24161c242c692a319cd22461098d0331820a0466a8d250aa616242c7920b2406169c9dc42818502349237ac6a9285d13d634e942e8503084c68185053182276c4ee85530e5a13d437a8d0f0a3e0fdc1ff8d190d1a1cf49fb91310bfe240c47e88b525d6489cc86858f19ce34a43db88df05023094691867524611bd61098d030aa61d2c24098c10dea1eec691927b1a321a3439e95d7318223cc69482131a06154c3a5850526e2224448f8c25259e339c588c47931dd1bd6c6085852efa1204a128d1908224fea27ac2131a061d2cc60888f24361bd4687858511e65df469492cf19ce11e427a46f5911e22a41098d03244e64342c786f519cd246e34180a112351ebe16d93288deb577469445db8b1a4f8227ac3ab309630921d5c0cf25ae495427784328427084c6878cf5246a1ebc694859109ea60c43e889231a4a0b763a3879c8427084c37a97668427143c94081810af2195cbab8b11042634644ed89dd19ea176c0978c930242430c2878b1119ea084c68c85790cae276cbab89dd0bb6324c090928105ba05ccbbe83ab1a4e1eecbda8d2506ca58d47d443ab99260eac58842dd9622084c68c873d0e82349c1d58c92842716dc3d78d290ee648d427a8cf52256084c39f82dd27ba633466a8b11176e119c33d83ff0142122c43b887510f6223445488d911de5394c1882751a1e4ca42c28d2327e31a1c3c64213842633d469386790f5e34a43b9923509ea48f4a2f8d0f12265d5c43c8b1119aa119c1ff848b01424fc2895ccf52256349c33c821319261ebc6948773246a13d491e945f1a1e244cbab8b1119aa0e9c23393f1976e1a2c9ec512b992633d49f8870922554fc616e87af1a5248d49ee93f119aa1a1c69192f31a490b763d78d29246a1eec6918d2525e61d1c66a82dd310e343a895ccf50f5e34a491a8d250e8e44ac3dd8d2325e60b7466a95b1adfe343a895c4f5246a1ebc6948cf51a4a1d1c895870f2b6144ae2c4858519aa44ac68755b1992633d458881210f5e34a491a84a72b623354c438d0f0b22482aad8c3ff23b6430c94194ff0a894fc639b93dd0f1a33542c283ff1622343c0908591244e141cbed88aca57f0b3c1565235818a339a484c7a312122472062d2352bba34a467a80c52eae343c95f98c0a753077c1ae52bf89d21624bd993fe8427580469140c599ea48d410983af13ba276c04a8c252bba34a40a384f519aa4ea46918675018a3494bc38d190d1a1cf495f95d70dea151a9d4c4f1275216c437a85b2a7531eec6928d270e8e4adc91fd28b285948d610989dd13b6577469481470eba069c0d692351a1e48fc2a6854908421c3c38e871f19ea07240e38b11065e01ec9d48cd507d65ba469186b309e2133c9f8865708f61684ad880b521e63462b74ccd519ea1b1433a80c51a4a5ccc3a382dca7530e94b9f8d26a47f154410981a7246a343c0d689dd13b6025461295dd1a52169c2d293f119ea3494c6090b70a0e22446914213828e1d744ed89dd04264ab4983842708421c8c18983110062152498080cb038206fc04485a70dea169424e93f08427051c3ae89db13ba48fc03c823b047e090410992af0e221c8c18985490a9e109c01880cb038206fc04486f50b4e1694b7484a527e148fe4ee89db012a051c97882230622077c9d4929b0a8e600c2b0923eb007051c01580272f0b06340dd53a98eba051c1ad89dd13b6025461295dd1a52108491f81bf018e01ec0b883711a4a152464987470e3a0e6cc2584c7176e248434a868b0d2222d46938d232f0a346291fc75d028e0d6c0b681c900f502560a3875d0d82033c1e3924f037e48fc9d4821b042a600ca95854d0a9202542108723059223541ad580382de01ec229845d09954ea61e392ad260e5d64213826b1d6d48fe06786c101f203dcc3642dd8d8a1a7416e939d13824cc468183af0b22339c9d4984b19aa30940678147249e06fc0b985a70b5248fc471854d25ae346438786572bad0b7636285071242247c48e88c526e24bac2a885533062340c67382dd19aa31ac68c868d0e7a575c2a642dd8b121a4c97483f72aee0b729d4d331309616449d48c24af6716b42a893b98a0e34943a387bb1a4622446129371115a247cc1889c1075e4ee29b8c72d1126229c28f95cd0ece0fdcc748d1891231cb43a397873096346448f8893114e147cc7587668deb33d4692856313b6165c2cc97b32b4234a43a386f519aa1a24bab85891a1e349ca228ce708de1acc9ca93a3216e132412593708deb5eccad08d290b32165c2cd8d250ac2158c2a8848109ea6494687889119ea141c24095a11a521d1c3968d270cfe48f43c18ce71222600c45386f50ece0ffc2ff968f1a3164962c298c19a4e62be1d28b10af67348c2cc97b319aa19d42cb859b0ac2158c2a884f5018a1ebc2c28d291122343abd9cd230b1258066938673018944ae2c892e2912333d42838b111a4a1d1c3968cd513b62774971859119ce600c37a83ff1a32))) (q (ReplayFast.packedGroup 6 0x48c48e185ff181a17e497c8209255234c2604c73f11863904386870b2ac6303436a92dc91870aac338873f0e1a1c2c9a195b91906558c606484b85561cfc0c58e470ce2303c6f287970f7a1d8c16f884b1af25274720874d1052320c91892c13095212e28382ab0e821c9c387870907fe4fb42a895e10a8a18ac2b4c9a123bd0b7e2ff8601298a39020c5cc0f0ec60aac18c87270cf21bfca2f8913116a35fc46182df1096062c4fe89ff0ad202546b6975d1871212e6b983ff18122df216fc8c30ec6303ca4e82df0d461a7471d42df91861d8ca4e8c0f05561bfca2f890b24361e5c39f87bd05be38ec414874d06fb612c63e42df8556517ca4e8913119e1c441be83af076a20a463b93070e9a0b7a1bec2ab28be242c90d949d109622a44888893122622d42838679094e16dc3a087270e1e4bfc41488e318ee1544918837d0a3e48d42e483bd27824544a2e92769187303c37f8d7f0556517c485884b243622a448988b50a0e19e43b185b706321c9c38687091c0a230c34e882918b60ed49a1837d1bfe341c35c91c325f22fb26bfc74f305d230e702818b1aad1bfe1d28b4a8ad31ae43a0870f0e125784216856128650df61db98d7256e1e8c37f856906f91d8e39f8c0f118635fc1d9838d1b66164498c891d25d61d8c5c14d7f871a3792461cc0f05561cfc6bf8c0f05561cfc4618db30b224b34607873f26324d1c1da8e411886320a461c679247a517c6d68ceb1226242c34e928924364e746c683bd22264f04a2e8c4704122f5c1da88c29aff37946bf867924794b3648e92eb30614aae34e87a283af075cbde51678a0e57a2895c60123a1276e4ed93e69bbf4b34bfe418b9222224c4898879118a141c33c877107fe1b1ca72940129b6149428f81cf0c26184413c815703d6634c2ae41898316087c0c44c438e820f1c8948c56981f310c39f8e4d071a34cc1de8c430e7e3934a2e83a3181d310e3a0873f0e4e1c24a9e9419002237946ef8c4f0d420b5c1c68cf9078a20ec69284e097fb1dc42db87e11226517a3e4c7c90d992b8635c821f099e1324065947494ff5e6c2c542ab8e820aac9f08d1d17fa0ef4a2e92aa85570aac3a08bfd074a2d12340c911114e244c46787490e4e1c4438485e92fda1da2155c2ab1216486c3408a7f0e8e1d048b3984b15c12636393870f287d0aae155874125562ff2155c68114fe1d1c5fe82ab0e821c9c4c6912b27f60e945878ae116be1aac1db8c43313d4fee34b8bfd0e821c2c131926f074a2cd4a228b5ea25750b41d28b22931b26345fe942d0e821c3c9c193fa9b9b08246e646818d0209a41e0912aa5570e941d18ac6a2571c441bf468197fa29fc3a082ab25560e8c35d87470e1a51ac9f08681225551ae5fe942d0e824fee669839916454aae3a387270e2224444539828a51b5fec2ce92369baf1154123863494ff0aacac38a7e98c355f4946942c98af1c4438492aa88db330c2a1921285570aac5fe87410e4e1c3c6eb874722ce612c1d1891d0f9650b45b58ac718c22d7c62b946f08da2c3a8b3c3a517f9385638788e29baf3ea453f4d19884e153a62bc3b718ad310e62192b698db0b3c9544c61a7062c8a62bc749313e4bf4621d8a512392e56a0b942c85571d041558b951bae31ca5cac2ab172a004446f4a7f8e8229fa5cac741055629fe71a8bfc85572e541e382aa8d03515c2c88c5685572e545fe87410e220aac53f8c43280a1c9c3868d1925fe19cc33f86811a36334c35a912a98872ff43a08a7f188624743e58397073250b4386870b18c22c8c5af8ac72eae607cab18b5316da47a459a4c618e822daa621c74713824bf495b8e291c1e1aa46cd8c3588f2459a53fc74717fa1e5c3a0872728ae1644c4f858f1886629448e92fd14fe30d2621c74717fa515c2c785910e821c9c3888c4325fa4bfc48e867f28de05cca6e8cd318af20a46724c438e8229cc61aca711c290aae5ca8711280a2ff43a083b30555308e957946b11c52e565fe87410e1e31b4ad893fb18c216446218b95075e308a5cac7270e1a4bfc339867f0d0231bc61a8b950d664be4ace4c238e821c3c5fe8c6d2b624fec630858f18ae1d0438892af260e0dbcc2f83b318454fee387874117fa4fec2a8855311c6315a9fdc70f2b624e0c61a942d1222229c48988cf0e4e19fc97f83af0e8e1c443848dfb0ed631bc1b193fb188613c423c86b309921054ba99860a7f7164c9fd55b18e8e515c9a38c61123a1f2ca16938318695676611839915c14fee9578c56a7c30e345fe526b8e92507c475512b9a1a49ac5da4e35874a2dca70acd9b012a37d26fdc7490ce6181caf34c71882a0824c3045358e4e1c2444088a70a6a5d0c3b54bfd8e7e1d045b88bfd0716347a5fec7410e7e2ff48898c709b431aa42c8879c97fb1d0439f8b711b4238540c397bd07422ff26d0c7410e7e44ac71c8e350e8e612c48f88a711020ed46e987110e12141caf58da127c237ec2c7925d173a04cc1b183bd06b54f86388870f077a4ee6957814727820dbcc5e985ea6e3163cba588c88deb11ac37a512b8e7e1d046e98fa98f2e375e008953c9b9b0d8c1ae4ca98e8e32a49984d299b9e377c3018dd69a4b3734b154d239bc237943078dd29a1f378439f8de50e82374c30786710e125a546c0869f0e4e1c4441d87b31bb61afc3a48c5105ae) (q (ReplayFast.packedGroup 6 0x141c457856a8aab1cfc2478d3103be320c0c487731bca0aac2db870f0aaa35e41ff867b030e5ef44458c0d1b662e0c050846730d2610a2ddc6310de5155639f848f290634c2247c73f2a69123635984f106a10df628385ba85bf1c3c384854e85b311e444581af2ee90a762c8931883bf1cfca9c871104d2603c0ef425ba53e35e20efc73f0312031415587410e4e1c440ef825b3066389212dcde51af20ffc5538aa30d8a159c12d85911b660f0406784f1099626842c591b484b711a4283867b07fe1dcc2db8c93244e4f2445788ad118a21e445c88932802122c24286a30a4a08cc22580e102ae210a0efc269018a1ad40c487730e7e379415585b70e1a1c2cb888cc71b6638942c886a908d60eec9d6945d115e303433e88b8831738bc1ac41898e7e062460682511906094c28c8d308313031439f818b19060b9c385870d2ec61ad43458de503123894283864d0c7a093c1558727051a0a440f1809b03be35e4b88848f1b665ca42c885ff0ad6565c2e641df87fe5644a72418b8e7e095cbe28d308313093c39f8189106234c20c4c73f018a093c12b8c8304a63034386868b0e165d8c6f282ab303e35e41ff82e70c9a18f4082d5090522078c04d959529510316062873f0dfe3792062c18b018a077c1d28b64818b1c3c9c1825b0556077c33c8c0f0e4e1c4408285290312031462d8d3f1226244448583ff118a22d4449921b0b9617fc30986010c22369c14e83af2ba22cec1cc8cea853b287450c869d256e1bf428f85252a1e055c62396ed05b2136c36840c5981e04140c4869d0a520aac0ef86790e4e514ca2f89131222242c46288791126486c06292b725fe1bf46b68a8715062ddc1ff94010a3e1494309861102ae5bb426d809d0919031615581df28be244c462810528a611e40c48529053a303c3cc80c505be1804a00887a85bf2a245428094818b0ebc155869d0e4e1c4416f8b770732574406242dfa8be244c46788c50c024b6c2709401053e30e20c4c25b181e36b44619453121638ec90d874d06fa2a6c54c8094820b096c0ef870f020a36b423c8581030e2df41cc8d2a820b096c0ef82ab0e1e1c2416f942d12262314a0085ff0c0204146c68dff08f21ae42fc85f70b0210a45ac8a5714b20e640c48d06820b303c3a7872703be0aac3b9850528fe50b4488889307fe14940828913118a53940e894690aaa1a74485921b256e50043008613063217b41db882f0fe6206409183ad03d517b612d870f0bda1604445847d1b4e5d8462345ed83be50b4607874f1216486c95b8187076622446218c2885bf096c0ef870f1a7e11e42c08c77030e0e6466c425b83be0a7460782ab0e1e164c12d8e052706377c6ab425b981e0a742c986a90556077c33c87730b6e0c6438782df28be244c4628879119e23bc9c193091ae634ac1ff84670fd65004a72970d31b2096c119844b113612a440c8823104a21cc30e874d041617b2477c2ab1bbe21ee3878c77261221ea16fcc0f053a164c0ef870f08e60b7c4fe89ff18ee263c43dc3991c3d0b7e2328657181e1aa415581df0cf21dcc1ff942d1bbe244c43c848b16fa02849ec8c0683bf0a740c58c0f0f2e1dcc15585b70e821cfc3878e471c4a19c434e93831af20ffc0ef8db309ae164c70597fd11c221dc43d824f111a23bca0094e5265217fc30081e3059e09d47208c0d05be195c23f83ed051e02d43de80f523a50b7e5528581261206040c28d3104ae320cc5c99012b65077e39f870f270635e45528aa905561c2423c858105be2484462940129ca17fc30081e31c821ae42fc85f70852494c0ef977e85bf4e0c6bc869d154a2aa416f8e0b0e9e4adc1d78ad7076634c23b1c0a120350b7e23c869d0ce20b7ca29940122da390445f888d0e9a4bf445d88e925b6236c366829f082a1354b3f8c82853b062c14e873f1c4a303c3b1869d05562f2c31f87a297971cfc0c5829d1c4a0aac31f818b181e4d1c70c818b181e310c1da8c66853b303c3b1829d055630246ef8c7d0d3a42641cc83ad28be387c485921b0f460ebca2e8bcb2eae2fb284ccb592eae2ca26efc67107fe377ca164e1f9a0e5d5c66c4c7d98124b3c48e87cb109531de9c18b28853b303c3b18c090e7e0aac14e88d31af10a7634e86710ee616dc1ff84d708ce5ff4470887510f6486c43e88ef268e12d414e8e41082a484c6414c098d3a0aac3a0873f0e4e1c3c3848c091242247c48e88c511261f2c62d92372706517c6bc8b8307fe50042ff860105be390470586b90a0a17dc29289a123ba16842ce912706a2066cb59901898b70aac39f945f1b653026155873f0e4e1e8c3ce86fd0e9e30246d98d8d2eae34fc1ff942d1222224c84c851e98134d1c1d983b51812514c5448a85012a31da604ca5914ae263c6834763981e1e5c15587410e7e1c2446189131216231490d93471c7630246b983ff280217fc3b18dad0d7217dc4d087bd23b91d8e0c58e1f0e7e391c60782ab06321c3c3b14c098316387c469c70f2705230e39f8e471097517c15547638d5219e43b985b7270635cc5be83ff08ce50b4489890b118a21e43f5921b29ca5004b86848b268e073c119844b0c3a0284c4e88d28317303c155873f0e1a1c243b1818b1bca391c338869d1096382c3a7858f273a4b8c4908d79251222d44618e410d72302464193cd076a) (ReplayFast.packedGroup 6 0x37241de945d17ca14643808c50866b04142b7873f077a162c19a851918760ed48df43358e7e04142c5809f077a2a9ca2e856f0e8e0aac384867b07fe0cd41f685533076236470d8e210d5e510a1f6c67b1be22fbc5ad922708d24a4c99e4335828e1d0416f89a123b104162b7809f05561d0439f870f020a0cd41f68cdb1a2a339cc1d87e18aa2238c68443ed866a041404f856f0e8e0aac39f87270e1e1c241d987a1123e229c55483c707da1f846b7860324921d9cbc88d588fc31cfc2b787090556027c082833507661d1c55483c707da30ecbc38d7504ae358c3d0891f313635640a386ab013e1d1c3d0891f114e248443f92890ade1dcc15585b70e7e1c9c3878709131a0b7c4718d41082a15443f0846b096a1d9c337985487db1d1c3d08921118a247c6359403308e38841f6989b13a52aa604f87470f42247c453856f05561cfc39387110e1e2a9c29a83ed2f1a274c6118d5893a71e8449088c52802611c2ff8df118d25314c6c84671b2d0fb66b798471c350cd6082809f0ade1d1c15585b70e7e1c9c3888d4d19f6372433d846907661e84490891f31ae229c19a41058ade1cfc08283ed11e30e2c5a643ed813e0ecc1f684790e1e222c3a387a10ace15bc15587410e7e1c2447883ff181e1accbba84f10366648426448f18ade1d8639f838b16550fb604f87470f42247c4538921119e15bc155873f0ec20fb46a088f11ade180c46d8417082a4a6c6ac48f18e7e15bc48f8567013e0aac4788c0d18863022478c73f0ade280450188a7013e1d1c393870931363564bb381472536109421585510ac61d9c2ff938f2a1e082410f8219187623c4929807b017607240dc43ed813e1d1c3d08921123e229c3b088c50ace15bc15587410e7e1c241ff940118d6500c2ff83ed1b5236bc357989b0bee363c4d0976723ba16648ec43ed813e0aac3a387a112422314a00940318d60ffc33d856f0ee616dc35484673112635c1f682ab1242027c39f8c0917361a2cc3943ed8bfe027c3a0873f0e1a1c2c1e3950f236e38c460183ed2ec51d862b7809f0e8e0aac2db873f0e4e1c446a68d810cf6119cc6b833598a20f1c553978d1bb5041639f856f19f6336c2b3809f0e8e1dcc15587270ec22c5c1d08bbd020a1a2c61586ab3096248448f88c530e6229c19a940319da2e7461c8d268adf0aaca2f856f2912027c1c687470e12244448588a724364d1c3ce87a13096224434c83af13a6514c5448c1d2882307a4e9c7470e4e1c44bc68a9a8adf2aa44e9809f0e8e1c9c91593250add2aa65548c4d874a2d0a554c9d3013e1d1ca2b8aa9074a2c82554c09f0e8e515c39382ab155219e4a1694a11226244448583af076a231490d94010f3a17fc35485352226318c62a94c51881274e155809f071a19e43a387270e22274c554945711223344a1694a112220ebc1da88a72f1a30824e9ccf3199a1d1c97693e525765284c2583b3183a27444e98cdf012a33c23b0cd2d1a2a4cc430788d90ec232a4490891f0aa61c1446288931a1245c4bab8cda988f0ffca018e131c0130e6a298d08981f2484462891f18d6500c7108e3d28a61ae4a208e06981b5e1c6ba4c09923e229c49088c518fe31a43078c6b249230ecbab8c5c9797312462e949d18f12aa631f9346954f4d1c551ca99123d2a6e35486ab18352a6645388cd013e0aac388870930c65fb4a084a898e4e1c44bc64a8788ce6362541c257242914d604f85530a0a14d2082c3ff0cf61a2c386870b2ec60b9c12f8465020928761d28b089433082411098631bb527fe34597bd0e161c34357971705561c9c384977328b2078c39c944d0b99279634e86ab189923be04f874705561c9c38787090c061d9c2a8854891c30e9458e48d98e8e4cc4a8c95cc91870e34584489b8d5e1aec63f487b8e8e0ecc3d04843876a52f237fc74f16b118761c68b148c2311a4354983127b222ba0f3c64d19a903160798f3a813f0aac04f863f10f6027c0f3861d055619e4062861119f235fc683923d19d613c44f289e30dfe025461446ff93ca278c1da92fd29de2242308c87b013e079c44d83b530961aac97e87a30e9e164430883a51675184643d884303ce03143888709077a18449bc8a371bb236f427894ee8c231c34062809f0d660aaca2f890b11521bfc3a087270e221c3c1de979b2772517c33c8b59306a184244dc87b013e079c1558679247a226c8898c4691370ef4a2e82ab013e19e406287410e4e5e6ca2f9113189e2adcc1a8c3890f7210c5b283a5013d21ce05090169087027c30e8843074a2c52421c70f2ba9123e131848e905f03849c341e7813e079c9864823a5f25e6a37fc68b2f7a49c4327c17308ca4d8230ec38d013d18466b08d7f1aad131633584c5059917b616782c88aab0ffc470448f8d164b4cbde425b84ae1f820f3d74f0189027e39f80c5013e5d3c72641df8f724cba0c4c9a12f71027e39f85551c4a0aac6f2818903be320c355848f1a6217b43868db3018a1acc30885b70ee6096c606809f0e825e6a04fc73f1bca141c0ef8c830d5606243b98aa71546031436282ab0b6e1c9c6bc83ff08d222e432788d9112a223443a837d0a3e5394a0094db090a055c22681e7013e4e1a12dd7bd25f205cc12d46118cf619f46bc92f9181917b63b985b708d617b445c867d2f8a30322f6c46b0b22)))) (q (q (ReplayFast.packedGroup 6 0x27c3a3873f0bf618fc68a984b0b1e247c68488a713a518fe04f82ab076a1aac1fd45fb8d56027c15583af07f605ec082809f0e8e0aac39f89e91a2a27b4bc3984b0b22163c696891f19da342427888a7028e53bc47782128adf180ca0f88da8a6b2a8c97e43018c1e4e2a0bdc09f0e8e0aac180817b28be242c90d984b2ad90c0ea9492fd082a247c2a288a7287905ee180809f020a0aac3a087270e2205ec18183af0f360ecc29a98332ff613c4621945f19ee224430786808a6b1e6c1d786790e8e14d426a84f10ade183c36688e9114e0f3c3b4456f9b8e28cc51a80950b1e36ea29ac6c1019e1d1c96b84cb082a014426282090fba543c29a860311b656f4c0d45359462371404a858f1b710c0e180838d02f6027c1558711060660ccbfd84d509e255a467b430382f60aac1808679013e04143a38727222633cc2c78cf10c6e4bfc4c6889082f70c04181838d02f50c0e180871130660e3450e4301813e04143a3873f0e220c041818d810d5216442c98dc91b7e60cc67d83b3256e0f1c0a38cc3123e2a646ed43038e7e0c0451e8a3b013e04141558711060637242c780951b7d0c0ec1997fb19f6135427883b32ad23782180c09f0e8e1cfc628984b12420aac1808d4d0cf604142db8711060636042c884670b263724c6b8dbf2bf233ea181c09f0e8e1cfc628984b123a24841808d4d0e1e0c0c6e4888b030e23c2181c73f18a21aac155867b0ee616dc23498d7107233ec12784b88603027c08282ab0e7e1c3c9c183011b9216442c78d811b7e11bc41484e9293a31446ed9787076a180ca948de1082a1acc2644301820a1c3c9c183010b223132180c301074a2cba180c301071a1d0438683030a6a0ebc1da8c1d28ba0e8c5c745358556027c1fdc7470c7e4ada181c6990d5627944118c1c86030e343879383105205ee082817b0b22444c679417ba226337a082c17b07460e94082838d16125f14560418b916a56aa082c105013e1d1c0bd818b0f420ebc3ce86ab0d52515c155985d0e1e4e0c04f88a70a6a274c6c2882918a90b561de89d283170aac31f817b8ade027c39f818b05aa05ec1808553055d0c06384873f0556027c2b7818b0766535c48f8747114e26140bd83010d56248494487970e4e1c443b3876b0bfe0d8c3808209271e17ec1ae87bd0a86483a180cc5d0aa6510446c889a82f7027c3a3818b0766535c48f88a7130a24749758893124221fc944856f020a0aac2db873f0e4e1c443878709028e5e4446c87670ed617fc30a861706c60daca62835d316a0824027821f0e0226944d1889b189217dc20a842b0fc231a428397a708d60c0418184b50ae612ec06d817b07f51f86239925324491c061d983db25510fee1fd80350072148a1fdc7d70f860fec28f42d58e02027c0c583b329ae247c453892125121d1c39f87270e221c3c38482d51c02051cbc889d30ed60f1c1b18c7921760d7412b820907b60aa216ac73f0e022a2c547809f03160ecca6b891f114e220449092890ade1d1c3b982ab0b6e1c9c38887090a0a492429a8b9d24ba23d49aa86150c2e0f1c1b18133060631e485d835d026a095c104880305520b5499d4701813e062c1d994d7123e229c2b7874705561cfc393870f0c061d9c9249791055f0e2c5ad418b8ade027c3a382ab0e7e1c9c38782af031622443019347123e229c3b392490fc1062e04f81050e8e1d0439f83bd28ba062c47d921b3096444c380418b8e7e027c1de8aa7151a51742b781050e8e0aac3a087110e12274c7008553249214d45ce88d91c62247c1b1984b03161c02157c56f013e1d1c39f88f729ae247c45382af077a517429a89d313cf2fbc1d08b5a93a71c9c388870f18450abe04f874711ee535c48f88a7130a248443f92890ade041424082ab0e7e1c9c387870913d6279c61586ab2f0e34b4357989b1a125e443b3876b0bfe185430b836b0bf264542fb94c504120b3c20a8ced05520abc32680bd096a1f6c44384e6930b1c9c388982891ef15bc04f87470e7e1c9c38883af076a23dc615978d0442484c47d9307082a2264a138d0891ef1c2438883af26f20ed42b7809f020a1d1c3a0873f0a3251744d18701123e247429a92eb18ba4b9c63497e126251c063a393310f3a31fcbcd98b48adf027c3a3873f0ade1e84c2583b318a2146467d456f820a1c0404f874705561cfc3848921251215bc2ff86031bb61abc9c7991504120b3ca878c510d560ed447b92a917ca5f1467d456f923e229c490809f0e8e1c9c3b4873f119e0d8c2b78c51130a0ef44784985820a1c04344873f147a28ec04f87470e221c343858709154e0d6493e8ddb04120504357821f11ee11d45f2866d04c623c64788cfa8adf027c155873f0e221c242b74701813e0aac3a0873f0e4e1c443848d231bc24cc4654978712420d8c62888cf0adf0f1c50c835887db22a4a23418989f21a243a0870d0e1611bc9d197110d665e6c264828303110cd69d89402820b15bc04f87470ee60aac39f87110e1e1c2408283353066061cbde888b316a1e7449083ed130a1c045018a01131d1c063a398b50f3a248446287730b6e500463594030bfe1c046248831049e636a4c2c1872f7a260c4c2898e8e031dcc47b82510412636c6d4938f1b5d0fb62db8d4d18a22f0c5f294f91b010cd6082809f0ade1d1c39f83351a9a) (q (ReplayFast.packedGroup 6 0x5c387817b27061dcc15585b70e7e0c0c3b0867b25e6119ca0094e531ae22e42ff81e3049e0abc16a8c78855f005c0c28181013e1d1c39f8709113617dc04f873f130a5dfc4d1873883cf005c39f870f03ce0abc1b58535030e190c6ac8d4119b6514c1d983031add190e46980168a6b222c2c084731a810dae00b838d0e1e4e0c3ef42af83ce027c0bd874705561c9c1b582af285a244c488890b118a21e4453921b28065004c2585ff0a6a4adc321882f071a208a417c2ab0cf6005c0bd87110e1e061cc198ab711165ef499e8b8c8a6b05ec155809f0e4e0dac157942d12262314a0085ff0e8e242c90d984b2806244445381e7002e1c441d783b30a6a208cc1995d1187d208e4488985256114d600b809f0e8e1c3c4458187315e2a24958436b87fe1d1c34e860f2aee491c45f88c52436240c95b82d987aa1da2157c1e7002e1cfc3878535055e0ebc1da82d91116061c4f48d09185627b404a42d9943e288456b8cec855f0aac00b817b013e1cfc3888335055e0b6450f8a21297e33b216cc17b05560ffc00b87410e7e1c3c384888b05b20dac0c385510a92342229ac17b05560ffc0f3809f002e1d0439f87110e1e1c241d98335055e14d423c888b05b20dacbba818109e2154402581b30a92296c7008ae106c114d6155809f02f60ecc19a867b03ce005c3a387730b6e1cfc388870f143e28846d48d8f25365d9c215846d189262d4c258257124222e44628465280216042ff9253043e5f2a1b5c479111648dc359977509e206cc26489a1237216648d942af9c0e36bca298e3c83cf027c0bd82ab0aa60abc1d9821306d60aac04f817b0aa60abc1d9821303ce005c38793830e7e14d46ba42138e8e084a29ac38d055f079c00b870f013e05ec9c1874705561cfc39382af0a6a061c4458d410e0234f229accdb0e02335a157c553055e49ec6d795c31a59079e00b870f013e05ec08293830a0a154c29482ab0e7e1c9c362853510460ffc157851f06d6225c1d78905173a0d8c4178a1f1442263c0f3482f8e1e1c2416c927c90471c3c3ef8cdb2b8635023efc7df074a2c6a3efc70f1116061cc054535871a0ecc36280170e1e4e0c39f836b1a8211e444582d909e25dd40d980170e1e222c0c084790e7e280c50087110e120d8429a8ae11add0dae04f817b0a0a154c3a382ab0e4e19ec1ff93ed0a3e185430b8895111e225c46288792436226448294e5256e63d45ce80370c860dac245882f09090cd619a92fc83cf62a4684408190f2231433c85b707fe119c3f5940129ca122c0e781e70c2e02040f5881d0fbd1f8630188da8f434a6496b4303813e0aac30187470e4e1c3c384830287f7154c15742d5878e274a157c3ff285a2454a344213ace2573200bc017071a084a00bc213020a1cfc16a858f055e027c08282d50b22084c155873f0e4e1c44387979111c6051c16f8415002e15bc6d483fb316a11b61e3846c87f704142c8873f076605ec283809f0e8e0aac3938709256e248448f88c52512224c45395cd130a1dac3b38daf189217fc1fd91711a8115be3a3856e802f027c16a814705be014420a870f2f22084c1ba82ab0e7e1c9cc5e87a10fc2033c04a924f002a005c0c647e18e8e16dc85d879b18f235bcc25867b08d2635c49047a18e8e20a485d879b07162de23cdc603121d0b5639f809f042605ec38883b305aa31a41e385351c36315c909822119860d8c20a930702665a4c6f842d58e7e0b546b182130766027c3a382ab0e121aacbc3984b1c42248448f9289114e1e6c2ff860307f6386a3cdc73f013e05ec3a387270e1e1d9c92497911be10fee357938f322a082463642d584260ecc04f873f02f61d1c15585b70e1219ec1ff82d518d21aacbc3984b1c42248448f88c52512635c45394012806119c2ff8e1b1b2e4e3c4c682091be24aa41ed8b9c85ab084c1d9809f0e7e0aac1e385351c36315ca8783630bfe3bc2109c73f07f60b541098d15222631a2109c2d507f6041439f85910b1e084c3d0879b22262f2c61d479b87f60b5410981050b221cfc3cd851918911e6e3f0817b0f420fec16a850705561cfc3cd8a91151a025463c47e187f60b5410981050b1e1cfc28c8c5c8f430fec16a8213020a163c39f87a1222631723d0c7a10556027c30187272bb249aa3d0c70f2f21084e04f817b020a163c2c8850705561cfc393870f0e1230ac6768d091052336c3cd82130c06500c9f688bf0aa222ecc6385448f371c9c38794c52bc217fc2a893ec86d331542c98c4085ab0fec1b4879b2226027c155817b28be244445381050b1e164439387010cf21d1c3a083bd05aa517456e8c3f18b260d4bcd8c328f37027c155817b28be244445381050b1e16443a387270e1e1e6c60d8c1f131a084c30197910ecd1e6e15587a128bd0da63cd83688f4324441e3817b013e1d1c4538a99130a084a3cdc3bd28ba0e8c1d28ac48e0319e4307945f0d3a1d1c4898911121622d4453921b0d9e1da41ea89c08c7f31ac2fdd38528590fee04f82ab0d5617ec31f83b507f518fe31f81050b1e027c3a3984b123e229c39f82d5077a51744f3463f82f6041404f874705561cfc38497873096388448f8881114e18fc29485530a0a49245ce93590bfe180c1b186b31c360ef4ae585f7026662b231fc09f0e8e612c48f88a70e7e0b546f845fb820a) (ReplayFast.packedGroup 6 0x14dc3b5814f270d074604e82af03ae1c9c155809f002e14840bd945f121622a423483190b6e17fc30b87710cf21abc0828913118a173c43c970f0916073c2b584d50bb612b46e087eb04f20b54b948be6839f290c51f85672a66142c2868dc1298a360c1b5986904b2073c13c87be82130aac157809d03ae1c9c04f80170a4205ec18c8105148628fc38486af0bfe17dc20a85670c2e183c30a870f0aa21d7c084953311c63702084c67928be244c43c846909165c3c07088c50b9e242c45487710b6e0fa42b5857128fe01fc08481d10f8e1f14410888703d6156427241058cf21dc430b86150bfe16dc28383ff285a0fec63089131222242cc1a88c510f2224c45494e5220e5c3ca6d837d0a3e6004913810901c201fc0ab81050246297c3fc94c50fce289c0518559895a09e4be145218c2e180c30a83191ae22a5c5498ddd020b0ffc2838679285a31844898911306a231443c8893220e5c3ca6d837d0a3e0424070815727a5027615782ab013e180c00b809d074a2dea04ec521013a075c0bd82af0bfe005c04f82ab020a53141fd8df2820b148404e82af03ae05ec00b81e71b31027604e87090d5e17fc2fb86c9271e0abc0eb817b055617fc00b809f03ce0fec2ac94c5085229740824559944a36442158105843e494a04ec2af03ae05ec15583ff0cf2027c30b860f0c2a005c393870f1116160423281e7285a288c5138b3f1226244443c889309161214082809d270d14861578017096f0e945a7448f87422d3a0ebc2ab013e180c2ff801711a612dc0eb8dcb1c3a1abc29041d7896e1a24155809f0c0617fc00b87410e12075c6ee86af0bee268427c86ef0ab2360c237848e8ab312dc34485ff0556027c301801703ae377435784f90dde0abca2f8913121622a4c8682d51b81149e335849a83af12dc15582af013e180c00b85270d661abc35a8dab18f619e4a2f8bfd1216094412b88a9180a075c44845278bfe12dcaf780170021123eac4848e8a430044af744b791a60aac15786790ee2027c301860f0bfe005c2db8e231c7e14846d8945f122612dc697825b2a1e320225bc2ab013e183c00b8de3055e234c71187110a4236c429385592fc605cca2f891308d619e43b885b70e1a12dca6e8c0b252a32022acc2ab18ca0aba293c2af013e0aac30780171bc6180c71f86790ee216dca2f8913121622a429345358b1a459a290c09f0556183c00b87090c0638fc35c98ff082a17fca628e090e96378c2a985f908de0abc4698e2309d2141c5508a9f0e4e1c44387945f1222224c44088a72f5e148429b8b9d023a04cc1b18ae124fa06cc08d45278d721aec6d88c8108d65f8c12d929502e634bcbde8c0a896f5ef432792bc891f1c34385866d093e5a7c14180b285ab005c52087090bfe4e3c11e86af0d9217dc15582af0cf21dc42db94c5084a360c235813f00f60bac17782d4827f1c3c3848563027e1522185c46b061633f412d836baa1e314a185d7bd29ba0b565f3929518a50ace1c68d2e85631d2ca1342af802e1cfc04f82ab0c1e392c3018e450d5e17fc6f480112bde35ec38482d50dd6195c9c782b30de60c0c2678db70e820abc4d082b0860703b415b981485ab0aac00b873f013e183c72584f91af619ec2788db709aa1d0438482af134217fc3018e451bd216dc16a885f10ea0c0ca878c8504a261a2181c3ff1f0d0b5600b873f013e0aac3078e4b09f235ec2788db71bd219ec26a87090bfe180c722938f0d5e2ac455a8c110d162ab437682cf047a4dec42f81490e7e005c64286ad08ce1c2404f82ab0c1e392c2ff86031c8a4e3c10482af082a37a45578ab30c2e185418c871110ee21d4446883510fa539425b80bd0fb220840f581cf055204f41b883af06b50ace34580110dd50ac6155809f0c06183c2ff83ff0902005c39f81e71c962e1c72286f30d5e1bac3458c1117f21d8a157c6030c1e392c72286af3205079e1558481002e027ca2f92f312262314a7281e3071a0e8c1d28ad11632123c5c0417b802e561c39f8d7b02f60e3466e417b8e7e05ec38480172b8e35ea0bdc3bd002e05eca2e8bcf075a2cb20bdc7092b8d047ea878890820b156408f85268103500c45e87e0802f027c00b817b020a1d1c3b982ab06321c4438781e70d52164c9c182af071a517c48989111216229c90d984b256e0ebc04089d3199e60cc61942af820a164c35484a7055e0acc1d9809f0e8e4adc48f88a71126248494480170e1e15ec2c0847d0cbe119432b938302f60aac3a0873f0e4e1c4438483032f225d9c0a382d50ed61d9c2cd85990b2e06e41b185ff01760d74375820931e2095c1584303918a3564623976131b23172159c70f002e041415785810cd6164c253873f1062342439f80170e1e4e0c2c0866b1062336c32f86570af6027c0bd874705561c44386870b06065e44bb3814724f611b42cd85990b2e06e469682b30de10c0e00b97672536114c47642af802e1c3c04f81052706164c3a382ab0b6e1cfc3938711030e06040c282af19b6342433d84672f224a6c18184150ade2242181c9e92ece4a6c23687391856087c1da922306162ef2157c0170e1e027c0bd81052706164c3548747055616dc39f872707664adc490891f118a224c45382af1ab2311c33d8467130a635c62e42af813e1d1c35483b3256e247c4538921118a))) (q (ReplayFast.packedGroup 6 0x5a40b889d3278208fc3ae830f26f2051c1c2826d245a09bc39cc75d043e1ce4c3a49ff93a64f041de9327047e1d74187937906e6005ca5249eb994637745f38de329823752136d4dd04da088a4f3c6512e610eb61d483ad2bf9274e1de9327278208fc187806906e6005cc2749cd85a20b6c4ce49a588b6492a4c6c5092a39261633f87290c0e51249f349178e121c3c42549158a02165c9f8490fa3f241c425591ea91ef13a426548f1a0d212cc8f248ef8e5237ea475d1ff23e212ac83942dd8d520b72469c41711211d4e35b87530d9122f603080650ac922ee235942e91374b5c987488b88a61174264418b8e5219cc34e874703160f3c1e895ae83171ca4339869d0e8e2704bb7818b124121f6bbe92532f0121de128934e90e7061c2be41f58d2207d4b97484b809a01442a7482f942e28540184823874a253a3f0c3070fbf005c19c47cf8d2e4ba23e3c1f3055d1f161ff88728d030ffc34047bf8eae4a8a3cdc0111bc11d8e05a80b90d165a7a3b0c0512dc11d7e34a87948e830824c35473fa9ee09a435d8221198606bc16646fd8dfa15ca0fbc1f303ed193e3278b7c8d4f1a8c12986832855193e353864e8e170b448bb46a796fa0ef4bb283a1180d1a960b998808d030484857464f871634aa321c35903620d7230bd2fd25b223aa30ac451086514363a8850c88ff005c3be866308fe245a2fec77d139a16022fdc47b0196134a2e7c5b730b515ee1e598108adf19dcbca45598b8216fc3184535b1de31c4bac4315848e0802136c31504da0e12299c2212eb1148690d88a90a12163cc62939c8a1b1a943e7450b8a12163c3a7944a89db04bcb1194f4896f5ef41849269225a4ff2256c8b52b15122e044803087d31aac1da87a486f31df4bdf436b88e6161cb77430b8376023c0df4301b1ca2c641d28d3485ab1d6c35c86c904420f1c06797fb2fee0b0c09e9258856713b4b0542af802e57da0fbc1f7055749dc2fe8dd70bf10aa611d97a2813b14cc99b841b2a8e04d200bc09d1f52005a13fc46f31f10966338860f04b1096e0239362813b096c04e8a1d071a096a13cc5b7027e239410b425b8e7e005c38481df0796343a12cc2d70d4256ba04ed7ad002f027400b873f096e37a210bc69f0601079e3e593e683af115421841cf8d4e179a0c4c68b2ea104fe3bb960882131d24af241058d1213e404fc4730b06126a04ec09d002e027c155873f0e4e1c3c0e781091c4e4e0c6bd9401020a231470689032f224fb437e876682131cfc00b81cf013a0aac393870f0a0e04246bd810527da5e4470641098e7e005c0e7810900222ac43a087110e1e1a2427c81891c1a04fc0a388e30ac20b7c4d081e71a6a0ef49e092af0fba49b4af786f30cbe56220c4c017039e1cfc0848011031236dc0eb990c83cf1cfc00b98e483af22b4453809d2492027a0e7c01700220e9438781d72706005c5b4810903ae06241558679013a005c04f8727071a2c6459f81e728be505c0e741e78a6a2d720ebc01703ae0e9459641d7813a05ec15541d18a0e4fb20bdc5fb2801042615581d102f6027400b809f021238240eb8913116a079c62f83c71886380c34d868083cf19e491841098556074404e8017013e1cfc0f38109039e0aca084c8fd0f9604220f3c1470e1e027cbc881d1013a005c393870903ae244445381cf0ede0d8c93e81e7078e54b20f3c09d0556074433c81d7122622d491841d7909607460bd809d002e027c155873f0e4e1c4438787091c96383433881d11a6a5e440a381d7190a1a8412b923107620b5c47488e5114e20d43b78dcd0551075e39f80171c96027c3938711078e310c98392af2fd639120e8c2ab0e7e005c725867102f6383404e81d111d248c48898c8483a3027404f88a7039f1c9c388870f0e125e440a383bd29721dba0bdc09d002e027c155873f2492041447e87cb02f6517c6bd417b85561cfc04f8017013a492447e87cb021219c448188b50e96154c393884b2462321462188291c8a36dc34d84170f350426a2f8e4a820b0274155809f0e4e154c28293ec813b027c155860f002e027415781d71aee180c71f8de30bfe0fec70494c503ce36c204ec0170e4e0c64155809f055e02740eb852102f6041452084690e121abc2ff85f70d924e3c33c87710b6e517c48988c50212176c6e08425039e026c16a813f03a2085c629825b252a33f45f3817f13fd085e10b937b00f60724bf841d1802e1c9c18c82ab013e0abc04e81d70a4205ec08281090b6e1dc433c945f122617fc388830a839f02740eb87270556027c00b82af0a4205ec234867928be244c43c848909aa0c6408281090d5e17fc2ed8dc10ee216dc16a972917ce4a541b54109855604242e481d70e4e027c00b82af013a14840bd945f121622a448988330632041423485ff0ace19e43b887111b0653146e0874b2a6651fc2b88173039e0744bde94dd17ce314c12882d104fd073e04e81d70e4e0aac04f8017055e14840bd846928be242c4548567063204142ff94c51b8254cc2b887710e9651fc0b981cf03a30de467e41cfaf7a2f9c0508b4e8213027415781d70e4e0aac04f80170a4205eca2f890b1222229c440891310f2231418c8105148628fc23487090d5e17fc2fb84150cf21dc430b860f0c2a16dc2e7970f0916038408481cf03a2360ca628dc10e96) (q (ReplayFast.packedGroup 6 0x1c5432d87b3076a0262107cf690b820844107829f076e07347a288911e36178ca2e85d498cf3dfc7b487150cb63e1479986630e3e19942df85c124c65a8c4dc8f7708aa11847a282c51eea13242a28f79053e14ac2548c3e98bf1ffc62f4c658a5217042e1852d0a623de46128f7498c30d2c62fd62d1d85316e023822d0fad315602380451e660d2c7614a3f84120d8c51f4c4d808e3c6cb1981cd2815311e3018f82988710e455684411877190c7ba43398e421c3419c85e2987330bc7c187651ef2169c7c24c2f8b7e17044dc8f849847021cae74c118baa09cc0cf80a2981f4f2c7ba4c0d87c23c02605c0d701c639fa604c69d0d463002603c6030c02193a602c04b009e0b32601c03d0b8a170c047810d00612f962df85c30e1a4f742084aaf955e3c0a5edcbdb089a112c7ca4bdb9d963e9a55ac5bf0b8657ea557cef90bca3c42553caa71f7d2ab6223844d1ef12a9e7a085e51f250bbe32986652c36196c03d82ef2e522a9c1464aa384925eda54bcfbf1f0a1724796418382fe060c96a4a918b7e170422f941283cb1184501409983ca0264329965a942f057c5114a03849615622eac5bf0b8a2a4204cca97109202645018fbe81332a5c2ea809903ca16fc2e0824d0c622a8c2308a1713722ab45fe8de8955b2ad45564a17849a285c32d865310921bc254bc5d5152e0e944ae8aad8cca1c8453c838306012a8e2df85c1049a301254bca970baa280c0f2865b0e4216fc32985c50e1a0e7c1d28b03067a545437686ef1ea616a41ef8f10952f02642ea8a0303ca09341b1865b0e4216fc32985c10b8a1c34b0f8a17067a078ca8a86f1002237546ee8be51bcd17562ea809917862ab40f18363140617041c68a9711222f9469945d58b8a16fc04c8bc3155e0dbc556820103ca062419683191406170469a8c8507620e2c5ed85d515452f6e7598f71068e0a547694aa3978617142df8099155e0dbc556820103ca194c332829106e22ad4551832d0b82285c4dc846117b52ab65e18c03155a0e341d18bbe980b116c3184bdb8cc6194c24f8fa11ce23e145fe8bda98071994329829297fb581475a4aaf813219943298ed105262aba5f2d5752f05261e9cc898697b7120c6a74bcb9cae3bec13d8ef69787199425c4b9b9d362df60d08e5686a70a44100409986a602645494ae18022372a559d28910ed2a3e120822281330264511870d0e420cdc92b966316060e946644a8b847a4bc21a9c1e515162a3c2e085c5047a088c1738a2306a6026433287210e1a0cdc9198aafaa0a2ab660883891a692a3e5458a230e2a1c845564a8b83ca17042e28a3f155209045454099807e079438a87210b7e1714547824304020b9c978809906b12a3e5018aaf048e2a3c5494aaf9ec60f6c7a94aa98cb6194c37685a90ddd2a2e5458222954f00fc3328653052207e407a807a8927124c2064aa38b7e171401f824326be0802321c5c10b8614fc21940998b82171446b8a2326d21c5439085bf0e1a178ca8a8339021606d43218098951b2a543018aaa94072a342df85c1074a280a54bc5bf1c692a362df85c11c7239143018e4c94471c5439085c10b8a0d6c46b8dc2904b17f42c545eb8ea217a22afc0cb099d079651185bf104a00446ea8a8d144620943de80ab002217ac0f283630b8219c4395855f1bba1a6c3a495ae951b288c41280111bcd07962df85c10c560792521cf2d1ece0c9c75a49eb8b7e170cb684849802237a20ebc5c10b86075a422c69b0e6213820f2ca2303ca2096c3c85eb8b822aa20f2ca23151a17045518aa703ca3d4c008855f85b62f9a0f2ca8d00222f9c0088a8d05e60a5c2e08a2314862a5c5518aa71ec63e9c0ae8f2b046207a40f289eb1c860db434d95b9108a2124474882510c22334105855f087e17aa4f5c5c1002237740088a2314862a343868aa30e2a1c842df85c12b7223a4466830513d60824ba64aa38b7e00446ea4a97951a288c32d86630b7e15442d385a3155e2a5c2678ab31546368c7cf8fb9095e3a42559c65b0cc6133c2e08aa71f3e3ee474884af1b562f6c6da872b29152abe2e08a89155e2a9c8214aaf9546410a556c1ab06b12a5e54b82f295532a8c553c60f0c02390a551c5bf0b8246ac71b4aa18d963d5254cc60122d92a360558a230f7a3efc5468f6714be06ac1e78f72951b1c5439085bf0b8217141ad8dc311ae3d5416b83c718e6180463d4a438b7e290c19f85e3147e2a4a521c03f26d21c5439085bf0b8a1c3419c8a8d048654541008a4302162a6404c8c2f0e2a1c842e085c50446190a54cc0ed152e0be2521c7150cca1c8432985c10b8a290a54bc7150e420aec15b8358951b2a4c51f823b15192a4eb3396589523090c1004a8f947e2a369788a8b8cb619941e3956b03520b2251fc7150e4228fa544cf112cd63bea52fcf6707ba3c4a521d2751b85288e5218a3d0b7e38cc2e08a231c7d290e2df85c10c5528fe1ac81ab06b928f60088de2946b198c2df86530b86115c518c4a10821289e08996729447193c3018fbe943b1d243958603283e17a250cd6391e7d285e22f855894072e145b9860316f528066648b87024237a24ffc6590cc21bb239ccb7b170a181c5c0438581ee5f02137c673247909b69e083bd264e08fc0a3875d061e4de44e989ff02e209b40c1817f0e72617a136c3bd264e) (ReplayFast.packedGroup 6 0x7be0268113058d07ae086800482c716a47db410d821a57fc03b812a827312bc2598f888147170c00285bf0821003e75e80a2800f114c32140059efa001c0028ea503de3b8cb55800f02be0842007c00f09163dda007c0051d4a07bc77196ab03d63e140b180051d4a082c7418f7f095e196c26a8663099e3de4086800f03861c5438f85bf0b82170c0998549086e361c5058d891eea06fc09c8a792e120ebc2ad8e6300220cd4b914139913e1ff409c41ef800a3a940af81ee891716747c241ef9efe3b0c6328f850b3a3ddc07281ee83d700140f58ea486db1c5438f804d00a2152a19dc04b29250c5608592d485df16fc2e085d685c30c6492b422781e202cc0129556841f544c059420b8096300a102c5c10b8618520f7c19326e507ae0a6816382be3b0a007cf7f000a3a9401e865b0cc617042e1852918ca14ac7618f75009a10dc2af92d4800b058c7ac80051e8a089c6064007841e3c02002c1631eb2001451f8f33001e288c1778c5f1eed00160038005033a3c02007c00f02c63d6408e83391e360c9c0038155006a17042e288d71ed2288c0f5933b108e0db41eb8c391e0107ae2e08c430bc63e0cb8a8f76801f011c02187e6800f058c7ac811d046a08c47a283391e3500161058f7702c63d640aa80051d8604042ab8123000e039c5118f44800f04040228f7702c63d640aa80350b82170c3f987f90ffa4cec21c843d1eea585c219400584163ddc0b18f5902aa047401a87210b821c3402685e3000a211c3fc82ef000e3a0c02187d71036081478d833b064e5a340918ee301fe003c0f581ef058e398c13d8f4515f60db46178c46858f17142e1803b091508161058f7705de00d42f181631eb205540038e8300861f5c3f180050ff2013408e865b0cca16fc32985c50b8600fc19c8f45040a0c6409180ff0016040c0188ee30112398c0518273062a49dc7c186ef1e660b1c36582a115c908160b1811d06723d140218f5902aa00d42df85c5067e581c1028f331f0609cc1704007800a1fe402681631eb205540038f1b007e289c7718103064a048a003c0050ff21fd47a2820b1eee0bbc2f1804d02c63d640aa8035064e5a340918ee3000e003c51387d70076206c731827b03d51fd60b18f59023a0ce478d968d035e3b8a177c0db01ca3a0c0d48f00800b082c7bb881f000a039c06d82ef1e8a1f9e7418f33060708f415bc2b725e100161058f770bc6058c7ac8155006a196c329933b0092011c0218f751e663a0c002807908a611549788f791f060adc3b28f450dde1b2c3274005806a082c7bb85e302c63d640aa933b00863a0c0248f75000a1f9c44485c10b8610c425384e509be120418180a32d66398a181c0431d06011c799827305b60c0c7a245e38872112421e8c3b1ef1155e0b183251eb1082e2ab816307ba3d620b1c1631e8a31842f141d78cf6564a0b1c1d702c6082c2abcc5f1e01082e60881d70336398cb8f8f7c82c7304410587f5023a1c842df85c50e1a058c731803b0112545478d833d065231ac7808153024603fc08092d5009a3b0a0b1c1d704161f8c2ab81631d0601f463380a282c7155c0b181d715223e0c608820b0fea012c607808f1e3608cc0d28f0102a63274091827301fe040496a8ec32722310c1818297189a3cca2abc5571821058e60881630aaf037406a8f01034a3a0a0b1c3191da23c6c0eb8a911f0608cc10587e318da028c0058f7f267e315410587f5006a05240b8816302da04947bc8aad1d863c0463285572dd931b60eb8c6784e6319a635c16d267d319e12480fb05f61ba47c24c11982231860eb8c5f8b3e3df2608cee30206082c3fa8f012c7a054c09183191da20ca478d41d783ae3d1411385e387be3c02113cf7d041f16847c241d78416206c0eb8f3305de083c3f180350bc63a0c62f8e6300fa30447808c6118ce028c1398f7d0baa0e1478d8297044e06ac2cd80bf1d863de4b9d87ec98cf06540d38ee298c3304478080f70bc609240eb865b0cca194c16682f91efa168463386ea9823178c7418c5f1cc601f4105881b03ae3ccc1778047041e1f8c01a81531822066c78d82272c81317e2e285bf2a2a3c6c2f181d71e66082c40d87f50cb619941948cbf04e6573c0448ee30206065c091815302963c047618385068e0b322f1c20b1036075c79982ef0fea012c6078f1b0bc63c040a98c5f0076021c96a80ff0652594262fc03503ae3ccc105881b05de303c78d8227041e011c2f18f0102a61f6c4088e631847066c0e24c0f8096092410587e30b7e171401f8ed10402545418c82731cc6068464e966902963b8c5138ec28bc7075cb0142ef9eee16fc2e280e701b603847a28e831cc654546118f1b04e632fa0ebc20f1eee08fc97881d701ce036c7a282b71d05083e21c820e83af075c1a58ec30296315401a933b100658b20ebc23f25e20a5c2df85c518c2200c3f782ef1e8a0adc74180bf0186398c25384ab2a2a3dd478d81d704663e0a177c34507a23da2105c7ff18c2082a108c4390e2a1c8438d85c10e1a3de421f9613181d083e2df85c12d463c52105cf33008e209c01a87150cb616fc32985c518be01341a381630f6602647c28c671f06310c116820f0bca3dd4108820b039a3c6c01f8ed1048a080405587bd05de4dec2298f770dde3de4a8a81571cc603843eb42119ed2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2aa441b815f151120de32d8653000a07ac37787210cca0e0c38687950632590c047883715ca2864b59969709020b9cb2a84a727123e6250cce7b143239f2572c30306965a1473a4aa98e4219941c18ee91db2056c50c8edb068a0f4c7704a19806e2862085c0a7021658da50cc04726c60e8c1c48b1682171f64b2180a7266a042a18ac04d0629042e00281eb17b6023c02085c50b863e9c554815b009a042c41b8031010e3a423ecc00503d6029c5ed808f008216fc2e085c50b8627ac5be8be517f62b9499a804d02163bcc01880871d221f6441b82972a2a3d4cc128a1897f700140f5865b0e4216fc32985c50e1a1bbca8a833697cb023c5e5c1931dd52df6245813095cb58dc99a8aa9811e00142e08ed301464dcc29492648917122c0024a9181c6037472e4a8982b605347664a358092011c79a49eb82b605647af48378086023c00285c10fb2071414b880d10261fa47c084a72506207499d80371e425a6c78e481d844a4bc46d247d9810a59ea249c0e52cdd0b8632d866309925952051cef31f3e3b4c0519676857f1c5439085c10b8a088c15f835a81473e9cb3a8f90811f0014249808f014e028c17087150cb606b42d487b30fb22aa43f2c3032c051f6633185bf0ca6170c3de80ab2d2e28c22ead53f1bfa181c3018df685c3023c2d08492856f17046578a91180e183c65b40a38146124c04785a11d19029e4f58004811f028c00285bf0b8639e4b6896211e220adc77b8233006e012c0208f050896023c81f8f090fb23bec2ea80e7014e2074b9d8ebb02164b540438bcb06963be41709516814f082c76b87e51e1616fc2e18f390822395c240807f014d1f662e18f050fb2038472b85bf1e723c2a416c3b311211f6615b8303011e3be40238f111e0a112c77b8233006e28d43ec882d1df23c4411985bf13422abc41b4a35a07e3c240a8965c811f3c44782844b1d3628d472b80e11512023c0aa81571dfa4dd4784408f856e3bdc1818ef9008e3c441198037008216fc2e187d70fc6023c76b8aad2da5023e1818ef9009617142e1808f144e00c475d80ff2abd2a2651a8f11056e196c33285bf0ca6170454486ef17960a3c5fd8c0718012ab62408410954f0c0c38a872106c128fe0d98360946b5acc24c8f0a8bab3bf4788876514690ade78882b71dfa08e4b108f05089616fc2e285c3207e3c240ae8765146a0ce4a8a85d50416395c139841113423b5c07084811e06066402480a8946b196c3298a890dde193a15bcf112c423c142df85c5048a3b44b21820106323a6c81f8f0902ae3c2c15b84992d650ade01a8273089619943298e57052203840d08c9d18b60adc77c44939e26001451a8a3f154e40fc38a865b0cc61c7c2df89a10a8a13247c98fa11f5a3ef42548492954f40fc2d54aa18b8a170c025808700621c7c39081a9034a046a51ac00513d628fc51a4a918b8232e46574a3fac420012501c65b0b7e194c2e0862b14061bc251ac65b0ca628d2051c0050b82028c25392832bfe115c09c45e39f3e12ac7c845d782963ae2266caa714a1028e05185d7000a58842df85c3000a5b4405d865b0cc61f9c2668f910b7e17042f14a358dd658ea2ebc0a30176001432d86630b7e170420a85d713d658842668f9f0bc72cdc2f18b34908f052cc8447f58b7e17043fa481b887e5caa3fac6e726f9175e20a80a30176196c33184d5099a175c00285bf0b865b442e08b370b7e2cd478885e38c062cea2ebc663082a196c05d84d5099a028c00285d70bc640fc7d784150e2a1c7c7d185450a562cc22f1c0f10e2a196c331871f207e084424c80b901562cf42d085810a8a1eac5998b310132263459d45d78146001420a86630cb602ec26a84cd0e2a1c7c2df85c3082240fc59784810a8a2cc42eb85531675175e7628e6883073e8c2978ece814700140c180a30abe591c785455f9dae066472b40a3830602ec002865b0cc6028c2f1903f156a1f9c26687f50bae057c2ab81390abd1fce7df8aa11f41175e00280bb0bc61f9c2eb87f50cc62ad432d84cd0fe6001455a903f108e06547348e67103639b2423c005156a40fc7548eb11d56206e25584928feb1f9c81f87150e3e15123f9ce65032a3a9a3f3c5bf1341175e00285e3156a3b9c05d8ee509563b943318005156a196c266903f1dd21c5438f85451dde124e295855e814702ec002865b0cc617040f580a3099e4a0a051c1830145122e03b95fe814700140f5848b0b7e170c249903f1e723bac2eb84810145175e3f38f891f16175c914972c8fcf3e64b4d87f110ba5cb47d145d781b63e02249c5bf0b863ce47d7448b83d617042539283027107ae2df85c308ae124a0c1c0bb000a196c33185c103d6122c2eb80892dba133c94181390e2a175c0f7871f0b82001432d866301760224b6e84cf2506153c1088041030617040029283207e155a30acfaf1f1a14c476741838cb6198c05d84cf0e2a282c7568faf1f323b3c46e8803034e060c3f787b31eda3384b9a83b70131175e00285d70bc728d4aff45d78176001432d86630b822ad426792830bae04e609c8f9b09563e3a2ebc005207e1704941871f0e2a15140d185570abf00142d08be50abd155e2ab8e948abf0e946c745578aae14ac2968ec68aaf3e2c2988ecc891707ac0028e9b1e162df4108c5bf0b86022424c94772d8d) (q (ReplayFast.packedGroup 6 0x1c7c390811b06c2092c01d87150e3e17042e182bb05c25b3c933816b0a91048e07280a90b8a028c2df95151e42124c025803b010e4b5407f80551032207c3fc81232aa63b22091c03b024507ae07285c5014616fca8a80a91e42124c1818f37009600ec04392d501fe01540f58819103e1fe40f68ec9024707bc18a8e991d520ca409141ed80aa554a0f5c1cd00ae07b413995ce8153171405185bf2a2a035c00285c1021602a47488e7b0b9207ac742822f04223a2c19c804f11ae0d4c1a58e8106461d946cf8417028e37e21a9ce8b1d0a070c0028e75080a39cc53c81b68673035c054821103d63a1400280a302163a442e285bf2a2a39ec2e480d31cfa179419182490cb6199474986e915460be405582cd07921ef2191ce8b1d2216fc2e08e810eca38aa108c0d7015207ac74280050146042c74885c50b7e545473d85c90076034c2e0845d0646084473e85e514e60622191c45d045e001406b80a903d63a141f380a302163a442e285bf2a2a39ec2e4803b00b2034c38a85c1009a059403d823d1cfa17946cd832310ce100c240850103be21c474780990b261072191c1cd00ae5a22117c0a903d6196c33184d28423013c0c440a780aa016405341eb81ae02a438a871f040a3a340f585970a9107ae06b80a3015200140858e910b8a16fca8a8e7b0b92114408686431d163a4400281eb0a3a057c73941eb8b7e17042788d251b9d06269ad8a22826b130c08640a981521c540f780a30e420c0c51f410d8b82170cb8240a9810e02a409a81b5021904d6b248ece821b021c025803b25aa070c0a081ba8217117c3fa40a98146021c025803b25aa17142df951501fe592405440a7814e04da054c0a30606015402b80d31e523cf40e680a901a20a5c3238134815304cc02a8059000a129c26186151f1a04dc1f380a7900621bc20c40a381c603946058a911e92021cb248f5080b710f499d4005800a40fc00285bf0b865b4400280a70b7e170c79c805a811f16fc2e28f2f2a2a369202dc10b021a08b405180a9011e016c04780a30216043411980a9044a08dc0f58f0f00ae0d2c0c441eb8cca16fc32985c506a63c5a0c4c5c10b8a088c14b830303123a7472c8ebf1cf602fc920962c831316fc2e2820103124cd202dc05b00ae08942df85c51d3e396c6d2819b1da2080418c827303d50436051810b00b6015c11280a9014e023c2df85c51d6604347688201063209cc0ce83231cde07ae64e96de821b015c04780051b4a20747958297045e0d2c7a98ed3060658b474888030c961fbc77980bf042239ba051c10b015200140538ab5011e16fc2e18f392c8605a44d08da51e9e0d2c19c81eb1cde043405141ebac8636941a58057046639640f58ebf1db206449b943399f4e08cc792410b815200140538ab517b6023c2df85c302163e5419c8f3902d239a47a78ee92d86057c76643398216152c7c5808f000a029c55a8f9501ca3e9c2df85c30c823aac01a95311022104424c89eb1cd1042e00285bf0b862ab400280a7156a023c30280a7000a2ad45ed80a90672152c41b87e7011e056c1b18a31146a042c50c87d700ba1f8c42e881b0fb23a9c8968ee48fb32ad4544964302d257fc3ec8f4f00e601e427384ab1db239dc36286cb1dba0bec18182f904e63b6c14b936495133aa42548eb094331f9c047815b06c6042c02e885d143128d6b2380049463029c0028ab517b602a42a587e7011e056c2df85c3006a01743ed885d102227ac79c8a19800a2ad47338e652d4a39b24f5cc23011d20de3f3808f02b60d8c0028ab5008216fc2e195ff0822019403b84991dfe042c3eb805d0fc6217426f8f891cce206c3ec8ee703360294b7592611d1214bc5138ec890370644b5e410b806a00dc019810b1ca11f9e51a834b2c2908c60c782308c0b034c2498eff010e5b1a19cc0050b7e26840478005014e2ad47cf80e502b62f6c7c88049064639bc019810d2c810c8e0029647014d08c60818322815300140538231015216fc2e184110932181472f42318e2a199439085bf0ca617042e28225046208dc11c8233045a3d0c78c8f3104020ce40af927484633d8c11a82311ea63cac50b83388153023c4f58005014e2ad45ed87e71f4e3e7c0868f63011e037401980050b7e170caff8411134201cc03c84811f22012440d80a9110e410c13984e70d8a0bea086c08f000a066c0c88eb3021a3bca3f3c08f000a18143f3819b03223a8c0868ede8fcf00140538ab50c0a3d7404780dd006627ac5ed87e71eb60124a9888870b7e170caff841100e601e424080a909ce09cc16d86c505f63d0a3eccea91e9e3b9a302c3dd011d152e3f38004814f0014b1080a6891709340ed41ebac86369478e852f06963afa085ce592c86397a053c0050b7e170c32980a70cc628c2053c08f000a07ac05380e51f31029e053810b1f65060e5a08b47082e2cba085c48b0b7e001438f810b1342023c32081eb014e2f6c38a8fa31d5a3e3401a80490fb23bac0f7854b030618123ecc5bf000a042c4d08f8d00923ab401a8fa303d63e64245808f0c821f64aaa95312e4e08b47b0834b1e7918162df85c116aa18145a947d99d9e060c9b9448b8216122c04746058c0a180cb76448b833a3ab2085c48b1e9e122c098808f1796194c38687d90f2a0c64b21800503d6029c5ed808f0216) (ReplayFast.packedGroup 6 0x28441ff8a13008202042958565143618c430191d48103020450d4059803610cc01d804114ba2a5453e83ff00b229b45888a25082e405419d89870142256a19dca25090201042808a9f09ae472202cc7370cf60ffc234858d144a033c26584f109aa016454f4339878e006ca8786bb24260884bb084c5019e5d6496b83238586097c37382fa862b2e5492442e18eba005c1838378857f19cc97f42598e7a63ca117c017060e613a10ec25f0d2a586a105d7d100960144105821d145249541e3820c843b0144be8820b009e0f1c98e92ad14c21634537818712ba0e2c4f84211809e0134391871706c10836027804b0cd6197c166420b841608341e3931d0422282c2c78a0f030e24f41c589ce8423164c2c88a49030e250c1c589d6841b0144027804d0eba153c39183c706c1082e028804f00961b04b90964e83db1724b738402839b03bc0e641eb81a200a40138091012617d430c843083a305fc18b94dc839b11442618500836f03bc22884c32d0610c20dad4ff002e0cba0c4d239028e5d9c067928e8247247c453921e81a7531444840598c02564a02ac01715da029c0698b0b162a01643a3801715da0d94393870f0e121cf402a8b09161e048c3b594110ed2154444885ff0c1e15142a48b131342495cbe5834b22c9048e3a389371266240c47d88c5116a486cc258ad502462c349ef97570af22c1c58286570cf60ffca729403042e48bc0f18891162621f455d821d311d048e47d921b30962b5449b89331b42025458340d3962a01643a3801715da0d94388870f01a62c5c5848553173a23ec90d889930964b3c56a8b0727be2c342c79337268e04ccbfb889081a7005c1cf8aec80b32c6438481df002e2bb402c8b0f0e7a029e1cf8b1680b32c4c58480170b8e2c640088743002e2bb41b287270e12513c3d588910d7e1d2412c870680ab2c2439e8b0f0b122c141ff8585161a1e2c3c38b150e1e1c2402c805501a6029c2b4854481a72c245878b0507fe180c30788911626513c3579395163260e4583859123b9015602c878b0f0e2c54584873d161e1c9c2a8859700aa180c30788912b4e2c4a05ec67b15a5029e58a8b090e7a2c3c39380a680b317fc39e8b0f162a2c243938059014f2c2c282855327da16245824059961238542ff873d161e1c9c2a880558b0a162458681d11609014e02991cf0956472a029c4b3095e4722009c0a300263aec053800507ee198c329820b1d92036c73a96b30936168476a4013802604d400980a700a6015402bc03b1541015600980a700a6015c0b687210b7e171438680552a2a0cf499f40579446014c00980a700762a8402a405380261c8438680532c5e0cdc053801300a6555c0698025016658bc38a87210b7e1714a8a81f900aa0afc1ae405380265d6c00980532aad0156b2f8e7f01b63d22029d64306c6004c053803b00aa0164069800507ee1c5432d86630e3e199432985c10b8a170c00f802501fe02d4059849b015623fc46a85a1109a166c02984cf0a9207043d58437075e026423185570bfe04dc401880710de218402b960f0aba146c3a380bd1b1e57ac6f840bd8e8e1ccc31b876880af00147c580571f29014e06980a70cca590c01288ff0606014a02bd6b11f49014eb018013814e028c38f87210b7e17140f58ed7020e048c05181eb1dae041c0da80a31dae029c01d80d30b7e17140548e7901b2020c77d951502163bdc029801300a2081422881892c25014e2e280a90b82235c0db4013800a028c78183e71e22014c02b80391df22abc0e680130f86213c4139699017a08320f5c0a3014e07b40f58f0483db028c06d80e71cf23bec0d98aa683d75c7c78541b58146029c01296491e15048e78280db01ce39e477d80a92d2e545408d82730246028c77b83031df2015418c95172aa62062091d06f144502a601d85c50b860cea053c0a7014602a409185a50b2e3c2a091c0e101463c142d38fa081531c5438f8549014e028c09180a903d607b40da8ebb0417167c76741ed9e12167c7d141eb800a0fdc33186530946167c2ce8f12836b037c06a80a300aa016400285bf0b8204d473c8efb1e06042c18183e70a5e2abc20e8d531bea21ac1ff889f0ab504d62d4859f1f6d02a605380df01aa038405180a88247029c06f80d501c2028c10280a99e0a3a243f28f48814f028c72b80a71cca02a473380db01ce393c3f28e5c81531694b098204814f394c0918e6d0a623944080800507ce028c72b80a7095202a473341239ca607ac00283e71ca6048c73380db1c9e082c72a81071cda12a405341238146395c054c59f1cd5028e02c800501ba035c05180a91dfe393c08583031cde396c09a8e6507ce17940918e53036a395408381ed083a551cb0c41ed826a39940f5c5311cd906d600281351cca0f9c1058e511cda14c4a7688dc8247037405480a31dfe042c73780d71c9e0c0c72d81351cca17940da804b144e048a0dac0050b7e170401f81b514e1048e05480dd0146035c72783031cb63bfc0858e6f026a39942f286650e42170472a838311220ddc09141b58b923962091c1b51cc102a605180e50152124c02583031e6e048c0f681eb036a0f4c7b541ed8b8a16fca8a8f2114f23aa465f82732e4907ae07280a9014600142e285bf2a2a3c840f585c91f3e124c181804b0076021c96a80d30e2a))) (q (ReplayFast.packedGroup 6 0x17fc090950f13750c86034806700d601b44a489452bfa16dc1ff8507244e324c456889311ea0c84292451b84b229dc4df8a690e6e0ffc2839227115a224c292812112a507a62c281e92a0601ac034806700da016412c803b007e146c0028e6b1e5209f41ff89788a3701a403682e10aca14cc90141e984b20874034806700760104035806d03d2258c4db87c52bf907a601e803f0082146c1ff9153215e07a409089268a3700f401d8979129202840908fd6898728ec26185510a3601ac034806700da01640ea8797007a01044ab80a113064e643de90c48a6700f402090bf0a3a4762261c51b00d601a4033806d00b228ec552872d098607543a3803f00824e6454e933111b2247c53d88a70d2264443b344c38986260a28dc06b00d2019c0368059147600f401d80410a363f6428e90188a3701ac034806700da016428d803b2041146e01d901d0076166481344c38142255a1cbc3a9072e26a2249c9b70c1e26f220ec469285d101602293f8880740a48ef848324010f26134853286f328549cc896a86a7181ca878a708677299c3078a62867316dc9bb4323a73229d213dc38d31bd082e399867322cd0756be88519045e27bc1c389c48313033cb909758817f105c94e407d93b209644f4400f80fa035400780be80b35f44105807b00b229040ea8059041601ec0c4827b145a163c51542c9819e1b041e382c9058619ac11083aa84f7033c1e3801b2ff62c44219950f04420c8cbac418983aa033c1e3820b00f65a9cb54924f03120cea0eac059041601ec13d93bf041601ec00d83c706a6051c19c929b086217040ea950e86a709ec02c820b00f6281c2c98a2a84f70164105807b2fa229020eac2e12d590166105807b2d4e5aa402c81d504f6006c1e3814706720d4c983830706e50d4e040801b078e051c19c85510eba00fc02097d1044210c42a782df0a0655342ef8353140a29f454683778e6e4fb21a9c03f0082051c00d822108620b7c04083c7067255342ef929b007a00ec1a981bb0b360ddc2c889f914c643cc4a24377807a00ec02089f3127643cc508435380360884218929b0677274c0c643398eba0d6c1ab872304420afe218854e84f7082c03d805913a60f1cb5396a9019e493c0c4818c83ab20a402c8147078e082c03d801b007e01040ea868f28aa177438882df2e6e4c1a0ead6a92d4e082c03d805903aa02042a8875d028e0f1c00d97d12eae18d4a8784310a9e4ab43918209255e0d8c13d82bf14fa2a7c5128aab152a1a7c50e42bf8b222844509981b143509ee5318a6d14ce299453487370c0249aa0eac08113a6051c1e38041020a4ebc2cd978481031d740a3854930321c8cbfb4059841601ec01d80412fa2016404081d504f60afcbdc833906760414536433b80760104bdc8593020a283215fca050b1e164c4fc8c3513e509ee105807b00b202040ea801b2fa209ec502858f0b2627e44f98b11067610ca13dc20b00f6016404081d500365f4415f9761085e0ce4317835304f60ddc2c98a130c0228521bbca9f0c022a5213dc27b144a2a5453684170b0647b213dc737007601042c98a0d1426285423985830d46128c3498697143e25acc8584e104f6408a1a9d35d0b26284215fc3c7041601ec00d80cf08de0eac110835283ab5f444fa81d5057e0cee31a950e857f006c15f846f07550afe01d80410672291c23985832906128c4ea86930d2e296c1cb897283ab00ec02097b906720414523408180b2082c03d803f0082096404089f514b61a3c2ee9549136607543199399075225ca0eac68f28aa00fc0209549078e0dcc62b4081841601ec02c83c7003607542c785930102543c11097610c3e5d64067833a81030afc01f80410c6602042ee868f13e50afe34294550e1e0204506938313e5075601d803f00825f44502868f28aa17743878aab03aa18ccbdc8339270629b20eac711078e484c62b8cc3082a534202cc3c7041601ec00d96a72d5201640ea82bf019e11e41d5950f0442187c1a9d75906770b0c12f82fa857f0964240801b2fa25d8415f8a5d1412296c527833b14a64e64c508973075226ca19dc25914b61aa426b898514ad0afe00d842f2ec2120401e97d1057e289454a841706a6140454f833b09ae42d428e856523c10d4e12c8ab10036261cc5083a913890afe12c84810032006c2c98a13143e0afc4179399314225ac1d489ac857f1ccc15f942d122222dc17e98330766272a0ead7d103aa0ce45368a470b26283219cc3390b1e1634512433986ee29720eac259078e5f4406781d514ba296c39980812a1e088430f85ff05860ce452941d584b25f441a98ab10102543c30f85ff1556075454f4353819e09641e3858f14d61ccc040950f0442187c2ff82c314ce0ce616798228103033c00d803f008210cc1d593ab0cae18cc2ee4059878e082c03d801b2fa20ce4219805906a6020436080cf31de5c841648465059e0de42c78a6314ca4eac3518a9914cd0de626584d51496293c1ff867b0e6e564c30093ab14a502061a997d1041601ec19c80590102291c1bbc59114110d4ebe8820b00f60ce402c8773003610cc58880811412292c527846707fe19ec1a9939912e60ddcbd288bf2806295a1bbc24f04a620c44ea4353949e292c5048481008214043178a5309ae44aa040d7d1041601ec19c80590b26) (q (ReplayFast.packedGroup 6 0x1ac12a82f90d0e0e441a988c10f1d095602c837904aa27341a9803b007e403c13e914884ab0d4c1c8825900d601b412a82d286f300ec01f828b06a601a4035822f13020dcc4b1836506f10d4e1c882590f0201640348067007600fc035806d0f6a08bc31a82f906e60a2c1d3898106a6257c4b1897d06ca0b5c3079168874f08bc1d3839b137d0e9e035839100da09643da863500b2019c17c822f139a0e9c1cd8492874f00ec01f914704fa403213cc67104f10e4603e8391045e27121c8c07d073a256a029c05320ba417c254905a86fb1a1c3c942d38d0e1ac43764255a89e18c20eac6b309e256fa03ec07d03aa08bc1c841d580fa0164033806b04aa0be41d3803f27ae25f41cd822f137901f6261805900ce01ac12a82f9074e096416981d5007e5e1c28d807d27ae25e41cd837c8a370b4c2619787074e09641c3837c89870e9c02c806700d6095417c803f0986278c9eb89810736146a261c3870a350eb633883b50d564d0c96092fc872309544ef89bd0722253a1d3c1d504aa2a7416982d7074d0ea60ca90ee874f075455283a92fae260c3a381d504aa2a7416986ab2f0e0e6cc258a7b1386248400b88b5074d0ea612a805900ce01ac17c43a7807e0104a2a85df0cde5e2a1bcc03d007e452c19490a684ab0de412a806900ce01ac03683a1045e57f21bcc39b04ab07541bc8687045e0e9c1d4961b04c609544d443a983aa0b4c1bc822f0d0e01641a9896313021cac3a3939106ca612c48f88a728221da44bd85ff0d5e1eec37643a7845e0e9c4b18391124d0e9e0ea82d306f21a1cb0d86612fae0b3c01d803f2fbe0edc11782590d5601041c389b7137e1d1cc2589212512548c05d83a70dd2127c4d598d908ce133c4d643a7afae0b3c16983b70d5607541bc822f070e26fc3a3984b12424a249548209123e224c034933f0d0e00f4020806d0f1e1c24388835d06b226bc0a381ab13661594c8e92d1033a24ba1bcc9830d16586c117826313860e1c4f4433b8aee0632169c22f05a50c8617c97d685a7075402c89a313120b4c4ce8687125601641d3895f00b20e44b0d826313150b4e02c898905a60e6c4af42d380b2019c03586c505f207544d1803f27ae14920eac3ad0642075416986c506f201641d1895e85a708bc26183a9075a19cc34e84c305a60c8419d81d53132244c45a86d109aa00ec0208533136a11cc24f8659106114ce4d781d51afe274c4d944c3875a1b1419081d506f20e7c4b141d583aa08bc261936712c9130e190833b075a1a741cbc6970ce600ec01f804105165f7c167849f09aa5c2cc4c433b8e4e1ccc398833b145d0de602c8067007600fc035869704c60be41474321872e0ed41d6854b064228dc1bc89c086430c8429984c286430e7c1904533875a50b4485921b13824ae43a785328a971ca43998a36872f130c1d680591322265ca16890b2436152c95c874f072d152e1d680591322130c36287810f2e01a4033803b00d601b41d7854b28ba0be44af892d05b602843de900e8a9701644cf8747131226444cb942d1222229c261921f0aa60e5a261c0590a9626449cf83ad00b2265ca16890b2436130a2a5c38d0a960ed41d689d1285a242c90d8913116a1ccc33992ff257222443a789d505ae5b6c99485ff298a272a2a5c9c707260c82261c9c1133d0eb62a58569098625bc117806900ce01ac03683ac8ad308bc1c6868b2c36098c1cf89a88a9728cc261c823098608bc1cf838d1351149602c898b070e2622261c22f0076010426183b50a4a244c48588c5243660ac97e8747150a152c3a78a1b14ae5ee4a62983d13fa17fca008a768a974b3c299c9d314ad149601d803f285a0e8c1cf89ab12c6098cacc44c380b20e7c4c4439793a626621bcd28b31310d4e4c1825912f10cee01f80410d1e1782191c69d0d9d09561ce8932843b1a7496e41e9808a211a0eac22f072d0166261832304aa07540f4821d0e8e01a4033806b00da01641c6945712ca20f44bb432384aa07a410e806b00da4e6419d83530d2e1a444fd83230c6a05ec301950f15010d4e12f961a8677097cb0d939903aa07a410e872900d601b434886350e0207540f4821d06a6062a12ac21d03d2075401f804112de4e64519818b0bfe183c12a8a2e86470c8c4bc421d83d208741d18980843b07a451b803b007e097c10e942d2b3227f210ec1e92732193c33981d50d3a097c034806700d601b4489890b116a486c02c934725562a141d7934c83d300ec01f81e9098608744fe8533130108760f484c30a4a08bc2a5806b00d20dcc12c8365043a25bc4bc856912ce130c4be852503aa00ec020833b12ee5ee41bc85910f7646c22b4c1d500d2019c035806d00b20c6a2a5c21d12c514ce12f95988a4b14644f48387045e270a261c39b0985146e11789be86771a4c01d80410675130e11783890a3226a21bec22f136d0cee239858709450c8611789aa83d3130c0f483210a322742190c38b127d07a6035806900ce01b402c825903aa1dcc0f4822f0a361d1c396832100d601a4033806d00b207a4117851b04b200f4020837d136a298c09083a707fe25dc9cc833b0c6a42c21bec06b00d2019c036805904b2489c456889306fa26dc1c8812113b24b444e98a4a86fb01ac034806700da016491388ad112622bc462872d07fe19eca0185cb06fa) (ReplayFast.packedGroup 6 0x906027824100f525ce34e86ab172d25be39b92452af925ae350869f0d3631124b3c1a1033e424a13ed0ab2026068413e496589e613bc03d495f8cae1944025805109a509f6855914f04fa257a4b1c58f0b222cc2497c92f1fea0684845492f833a24ba4afc3291571256e29688d492af19643288c0492a75a9cb54818c929f005c18492969293253c5da83bd12922ed44a7c38b158d252618795b707020d04563839d1749251627885b2802b11f400a493f855e005c03a8245065e1f7a49dc7bb2be124ce0ce9000862f0c5c0bf8380911b1cac44688a70b9a1da40f18363066d24be845819f1fa124b6b32892086730eac1e3866b0e4e086cbac42ff85fe0ce2495c61f0bb1099e1108266924f3284659873b1ba12406351869d292123ce13096f691ab05442ae9381007d2306960821689eb11a427a48bf85b60b4461b489f8e9a1d3c3a3889e84d70c1c19b42678d723c9c21480cf078e0b341358267103e00c40a097f684fb404c13e914e916f33a498d8d04913f09b46ff48998022376a447c3cb2a3d21f60088d80823b04741b187de87f308ec1fc46258616207a2fdc2190c4a609a164c75b0d721b2497d842d028e087c2fd878b0a9d09563ad86b90d92543c9098221263610a41e382c9019e5d6426284cf04be0952438c775320d219e05b80b9004a532a23fc67708fd218626b805a90bf1eec965484f838e072403d46f98df24b64967484dade2223a403c6970efa11cc2c19521100d11fe01980373125005600a847e8ec300543b04847802a21f216ac01505a920de00a9904904f0054a514823802a4c2a40fc0151d6d207600a925290370054a4f4819802a213240ac015131d201e00a957e8feb005456b44fb802a13ea3f5c01529dd1f9e00a937a8fcb0054b8947d9802a4d6a3ebc015205d1f1600a957089bb005426e47c3802a20523dac0152a551e2e00a93c68ecb005446a4743802a485a393c015260111d600a84748e03005496a46e7802a2402363c01524d9192e00a926680630054018407b802a01ea317c6ab0c5d191e8059189090645f2321c77b30a1025600a80948c6f1afc35b822280b719fc4ed40498092016a0f6c23303d9096e01b825a8c6b19ec42f42178ce2085a317c74f26e1186639991668553005c15446158e3a01f2035c4d700d518163bf946c8bc31cb470942b388de0aca262c6c10989177e33d9912898719ec88143c98e56130a1ddc3bb07910fd628883f48bbb16245ff45cb862648b219bc017066d0cf600b833c8aef005caf94571802e506a2b4c72b22e10d0600b83408a971a4465d4533802e625a26cc7750d8d07c60f884d88a4b1cacbbb451b8efa5de2261c7472ee110ee01c843a896b013cabd44939962001220cc0172b050fbe33a97fc810b0214b4e43e587de5b4202dc0e500b503be24180ee85a7052c080853105a63a82190c3a506410efe99893b12aed0e9e86c84ab21b90e5e913959728010e4e17396968723005475b930686f3005447943538a624dca193cb71170e2dfcbc38ae886430e7c1d18ab885a71fbc43780c1001a1062152c48107ca102a14dc07300e218ca147c357296e0d6a12ac01524b21b9c316422f819e1b049c941b58e8e1d3470c413f95be5aca077c0dd103501f60b581b480db164c46c406b88ce1a7c25a4069805200b40c6406780ce448c1ea911880cf0f84c8c405981de4b12020c69704ca02bc147403f82a204da01ec3f12d9d00ee31186ea803719443308292802b08bc02c806700d60b4c17c835300fa01a400a801b12fa27341b9864f06ca00ec5194015802a0164033806b05a60be41a9825500fa01a416b839f06e62a9451d8365007700448b5401b80b2019c03582d30641005602c82d3002a0e9c1a98255134626744c989910e6a1a7c1d1839712bd00668269175054e455a00ac3a7002a09541bc8a1e802b0e44ac3805905a600544ce84d70d3e266c12a8059134626144cf4015807a00fc1d7801900ce01b416983a7090214041c8801500b2034401d801b008220ec218805309063f242548fc480330ebc1c883a700b2006400d806b00da12bc25582a71076088c218915e807f00fc169803d04aa2a741c88353007601041c989df027e12bc1e29013090646da09fc01500ce01641d380d1027e0f141c8413f8076010482984831f8500f61698255007e2a7433f83530e6a1dc4356806700da0e9c24085010722005402c80d100d600f474393e71226242c3f5813f05f2277c82483bf0536415201ec03f05a6095454e867f06a61cd43b8806700da0e9c2408501007a0a8c152832730d2242c3c1432785a60164033806b05f23d1a01ec2d304aa2a74033806d074e1204280839106a600f401d839313be0f144a79011237a42a40cd91bb0b42446a01fc06700da0b4c1d384810a020e4400a805901a200fc26b83271e3e3c8c820849307964532249c67505460a94994986911c90c9e169832700b2019c01e806b05f20b5c850432786a60b4c02c806700d60c9c24982f905ae458a249c06900d60dca1d3d5dd072301f412a8ab106f30e7c1a9c07d138a57744d6801500ce016406882d3137a262416b806b05f201f44e2801b00da0d4c827944f233212cc218918486a701f400889ae85a70b4c03e974f13890b4e12a807d2e9e0e7c55842598a1215c212ac05900ce)))) (q (q (ReplayFast.packedGroup 6 0xe845cf46f7937a443c1ee916a885f10bc4eb46cb8e32046a35ec2d72e05176e861913f031e43ea22cd0a3031e43ba068d5dd01a107a60f4910881c7038c0ce819f1f9d038e7f881a1210d0346071816b141a1edc2d386c51e9e04ac0af89d301a1038e07185db2d2e11622edca0d0b4e038c22c91f50bb511662d189d1117a283435e816500f611642cc84a508c2169c4e78a1e8d7b28342d38a0e81a3009406881b88c8f0c24c8745db879606f2217c19313f5101e1c583a507422ef21f8d50f02b10cce7ed876c850b194c331849a84f30c84567839b160107a60cf900a81c70f2c2d1859913a207a407186c52422197c35f89f5254a1164b8e842f2f6107c60cb90ea81c7038c0b581e91e9e2762071c1e90b46038c50683f081c71b144e88a0d03d21dec07184611412530c2ac86b70665038e1e581f101c61e5c41d88690f6e00444e8855106c64a44be89755060e0cf40f182851bca33ec6e98c511a9a09e46c04285850a1bdc48188c5116a5e0cb6d8c4a850b0e3467c40e38f2e20ec43485a70d8a168c4e881e901c64a9435f81e90b46169c3cb883b10d2038c1448a0d0ef61ecc38a935081c7277c0718407221907c60f881e9141a16fc3bd86910f524d420f8c9d113624a442d385990d8a168c0f482850d7e4a940f843f1ad661af44fe43338d224d42142c77b0f661c2419994ab14220a120f4c7970d8a15442cc85a30b4e1edc0f486972f9e129436e829308b2461c2b283f102d6273c0088b4116962d345a38b2f0e5250820f4c7b70f2e07a40b58565286e3d3c0b5856508c2169c2cc94ff13625ef443489f3057700444618b4c83d31b1450689d114261edc2d385a30b321e5c4e78a2500222d2c5a68b1d2422176c15d8a1501ba0fac3b089af0c8e05c44f886cb03d1176e3948b410aa2176c5974a2593a21b14b6294c300222d341cf948f15e5287e3db85990f2e15440088b2f16822d2c5a68b1d0e52176ea1085db168e2d0ca58977d2d6928767f883db1fe5286e88483db222928661ee9002942b132c463913313d5284e35f82f913d1284622c971a941f283cac249d180f22742507c6bf0f521af499049d98eae0f2c2d3969513b12836039806f0ac92826230863313a301d42b248698022349215dc2bb2e7a537c2b24637acaa06f2217c1d90c6d0aee15a82bb2fe627420f8c42f03e221a48d4442f885e44ba4ecc9d90379178e2f18e90940f49c4afa49aba11a06847fb49a39356268c7f1907e940b06740cf8fd48b930f7c2e449fdb19e02d24fdc19f1fd9275e7fd819921d508c611889d693eb02bc05896f48d971b2c4fa49f99fee066487349f587ba0f7c8b449f3a27a067c81149f187be275a4f7d13d033a43024f5c65728f527a63289864939f27a44e790908c3b18745c149e9833e06747eb49cf83423fea3b7c3c5037d1db684a81a11ffd17d630786071ac9056636285f4829705640a545f5ac4e41d2071c0e3139d0fc63bd97f329620fc42fa46f78eda1bdc3b749e393c60f541f0912093c745cc1eb910a938b0b6c4e2428fafa20f2c14749dfabc60f741e9919c90d321a436580e2848f33d4b7c8e2c829f4fdc2308246806700d401c80331fa5037606e89de8297052c83b814f2111038e1ec83e12341037607180dc93bf037407380df1fed2746265845313a1149e32c8526851f1d5c14749db81ca01140a696e32c7d2766074808701a110be88486cb227907a60f4842e80870114021440787b6101a118c3dd07be458a0f4d125226e08c40f442478c6618ac123948c93af44141ed911093a31af42678433899611dc21949cb81c6272a217c42f2119036606c89ca8b930f7484d415982a6056206cc0e701b110be84386cb212908c626a82310d962742203d0ff0d96445a1f8c3f1085d00de01b85c9088e101a0f4d12503d2433a021c047008640c20aac04f047a01ea0a5c15502a6052c86646139eae3d54392460b8c36184c3058e2a81df43bc80780ef23012756827969b230903764ea80dd01ca40224eacff101c2441206bc0d713aa038406d8fc093ab3fdc06a903c81af037407280d71f8d274e3de87a703752746882910d2196112c0f449cfa2d20f5c8ba415982b2053483c49cd809603a403d49cb9f2e3dec82449c785b60b5c5c949c585ae2e624e1c2db05ae2e324dfc2d7171526f61ef94f2936f054c4db40d981b240f24ddc2db1291113e028844f00f50346a0c80d0936f055c0a590d092c305340ad907a90cb0b6c16b89608ff30f7c8a14231a12a07a4869400982a6553c11887f900122194200416f8e3a1c4c0b0816f0a9126d63298663093d26ce7fc819921d108a64d989b5046e08a48ad49b5936645541169168936708ac11c823522ad26be0b28760883f14bca759547083d26b639e868d24764fda4d5c19f1f9526a6a888aed07122ae24d1c19703323f324cfc191031e3f72169c4b305a5267621e84a905a5266e0a88dea933347f4812848323b5265e80f848323ad264e47584af095241921d4c3a9201d264628494093219263e9ef85852df90426303810893170b6c5c749898cea22d443c848531d61b324c3c73b29b10de600b85c10eb6486207cc16d01f20de24c1c66b0cc263f2420c72f06ca21024c0c58f244d25f6329878c92f70c2c0c64979809a013c1ab4977a63a07040dd80eb00f5) (q (ReplayFast.packedGroup 6 0x27e34784e92706160c40c809f0e46129493293f311ee1f342369696856713a423783b519f61aac3a789ed0b821ae415993f3082a108c24e8d150b1e1e9448f8881056234c22eccc2b1a6a0ed46848cfb0a0a1aac3a7877319b62a8468a881d112216e44cb8d2d03aa10541f58d310aa60cd4c2595291a3e247c2ff831d0bb2005c64b4997876a2a04698481d9a1234d461586ab19f60ed466d8aa11a2a11e44f685c1132e12340ea80cb085220741d08bbd04c228d24cbc6b91a1234d461586ab19f60ed466d8aa11a2a11e43a78d2d0cea612c49088b528c2135426784c91a621ef4b5983eb0aa60d444cb4aa18e9e163c9434933926662ea539d0250342430a527c6b30ec65acc53944a5aa8a129493293f2893b160c56f880723ea1272123c2472e8d0d4623c8a310d721d6ca1a8351099204f40b880cb0852293c40ec81d0dcd0ce60aa9758837f0f1c0678c17037a0ce40df4a8185ae19d430389de8d7b095c1d886bc91eb13c451886b30b06146c40c82612f3123ce3118a8091a71ca43b348d1822606323bbc7470e9e341a2b4c5693096307a2b4c74f273a1dda28ac69b0c0e0c142f38189841210540c4433980d2044c19c42d5878e4a3439185170a2a084416a833887330e64ba783990ad20e9418088b3071633b423586a9285e3422459c38b1a2922760088d828ad30e942b4838b1a6a34246988ced0b2633ec967891f11020ac420a8417242622422b4c3a5071634d46848ced18561d3c2c983e91242247c4628893114e34c444e8cdb07422ef467d85050aa649245ce921f0bfe15a44598c96913b22049c1871719f6626c46982b090b748fc96746f98e8e60aa1ccc399074a0e2c37c4539882e630c46588d125d6216c44e8573097614e40b980bb0266070237cd53d0f2e004467d446d841223ca1ccc8f508da1be41cc8e451b6e392c72691e91bd10e6623686f915420e646974aa3a5a204745ce4aa1873233bc4488d3323d233f237cc46d074a1be43278daf1c7a105c2c992cf123e22041588de08df30e94236838b19da224437c8d3093a34944998446d88da23d61d2838b1a1111b618083a50f7a0e2c67685931a5a34c4998891f114e1d3c3b98fbb154233ec28292490e5a154c2ff860f11ea482468f82fd13a2283423689b105e24f3c8cc4aa1873a325a54fd5610c892a76bdc926504fd2a660d284ce918f11e44634a9588961f02352c6a52f791ebe3d7958d25912a46355932531012a3654692b687730ee41b04a8d875e2a260c3931d0fe9099e13383388df3181c37c4a858d5e1d6c311972908a25bca540c423126929f618383608b7716ec3784933834224ca508cf0b14223baa53dc6b505ce5e3a53bd3b7221d0b8e06786c105c652ca53ac3b32bd51f5e38f87150fad259e4b38ffd033a3f62312cc170c491f5e39087d70bf929ce33384ce8cbf1df432b865f08e64d42120c705136e423a11bc4552d160902114c237045126d600283f7136929c6196837294df18a4313807a88af115ca284a6d88b60902535c44d089247ea534d19f194e44741f0916e94cf196433086ee94330f7c50c4a658c1e15c21afc413082201e4b4340f581ea0d7cba04a63a6da08021afd45b06bd298690390e10a5e47ba503c9e9140d297689f819d218507fe34981fe94b703d479d4a5784420d5a529c0172431293e40f95de85970b2c4064a4b86220d72524c519156d291e395876894831a749714a3f8cb212e23bbd84b18410bfe3bb82fe946f1a74c4043dd87ba0f4cb36876a8f532acc4904407880e1ea23a1c1870e8513ae27597112fd21984141978e946b1df498148ab88d622ac9fa46b78db228da01bc005006e10ec78e408dad2e02dcba0808d099d0a3eac281470d6e0a3a2ddc6af0b75283ec8b8a0e8b7728d42dd4a038cb6194c50186ea947705c499f4a378dbe19b251ac46108ba1bca519c75d304128c60258051099528be10f8030945b141c9964a2b88d21a9a514c2e905d601ea312c62506b5289e6ae83ff1c1d28963449340943f109c13f4a1587660ed46134a13876a0ec458c44a18ce256ba1d4c3a909410afe2fc82be875311c49f442a38c5a52bca6f429fa2ba0a7c151904484670ea4851408581060212114c233047208a419f914492c3207c1ad408581ca021216ac2d52a1d0cee11e92de812f025c19d48f181e223c2382c15312c109fe359827e8c2b1c5c30a43f588ee0fd204ec705013918463b98610922b4f7448a45778e9215da4c2c69b130924b61f0892c94230644735497d8e1a25f23b6d45107d6153a138c26104e1002e060800b026d019e033876d22ed283e265939b1413198c32d84ce8007000cb0c49fda1e217324fdd1f92042120c8ec45d1878e17424f9c3b5076630624f8cb05070e2bba4c9c99312c62ccc2c98b5093272d745b4858d167d17d62fa899293bf4ae4960832293b30b5c16d8b9085c70b94171807a83e307c48488193210507c60ce81f093af064c7764271a75209c24e9c6710cee25224c9d37f1ad123c6b0e9556896712cc8f1445988b2443a475c99311e223aa4e5c0db01ce413a4cfcf3b0371037e06f80e12319066e9d2899f033642124dec6730cea2caa434c19f033a3f72259c4b320cd0346068953c8f535f5455d83a3162d1db688783d722d5066e0cd8fee81b3272c06c4719aa22) (ReplayFast.packedGroup 6 0x163c4b3418580da027c04e838b02464b2c47c81330d8202340678297094e06d40c28cf71772344428280a10b1e260448d8fc9115e036c43c80c332365b5a0c2d2cb11f204cc06786c1030a06d63a78cd119ae2eac284858f0d3a0b6c33b83ed285e239423292c6826704cc0da8185184e33dc50a8d110d562a820c2c69d030907de3078948836b0bcc6688bab117e163c8cc41338d0e62fc2199394813b027c036838b0246027408fc3a1176102761c5851f013e1eec036838b024606d400b97f9023e04cc04e94e082671eec2c292370e461c5c099411f813e01b41c581b502465fe43a787bb023e07dc6889479073107de34e82d5030b0e843a78bb3075a2eba08fc1b52ff21eec091858506565e5ca7085850656061491b85172efa1eec17997f9023e0a8c0fb82db17e107de2c287bb05e62ebc5c485532f0e0b5c8c781f712910a8e5dd89c517e1047e4f989c919b22eac45f956f0546334a04ec11f0b1e142404e8921123a22d497593a119b22eac33b82db0c8a13ca08fc7bb1a2634445d9867705b6027449088b5023d027634e80cf0e9e1eec95b83af013a09541a881808733163ca70869d0ad2247497593a105ab0e845d541b58e32048e0918d0b036a63341ce8c8c836b341c34a87bb1a0a06d460f8829295e097c23c847708f60e7464695032fa6168468084eb075e531a0dac7bb1a0a5e1c680839d191a5fe4a8189b128e216742a586611349048e0da98cd11f213bc81d81bf0ba21a54c66877701561de416a84f1272a0e64359858f0ec626948ff90270246174e24191dc8247048c66644ef873a323a0dac1b509de147c2e8d4af08ca50bc35184f384aa2242277c7bb0a3e0b563bb858f09de309c67b86ab30964b8c16a97f919ad13be34a85090b1e1ddc2b3869d0ad2247c48e8893114e4bac9d082d5002e5fe46668cd9183244c4bc38cd285ab163c284891d25d64e8448f889309de048c2ee83f70bc2261c64a41b58f7613cc067882905aa09541e38d171a2634446688891036a632c33a8515059e2a7a279c4f30a3f004467e44f38f761ddc27997f92a0616146898d1118423344bc383b505ae19d4686890d13bd13ce3bb84ef0d2a13ccc258c291826154c090921f2a1a4b42279c91f114e263c68985d3191d048e66c8c871832154c4f98123305513be1ce8c8a89d7619c468979e891b1d3c2c78a4088832794a174433837e0bda1ccc58909d50d4696b843330de01e44ee409d89de13cc0c0809d2c610ce6b5590ee8567247c158c8930e8904cebbe84790d822c441d580510266211a151c68d200907de2c292370e1e5df42d197e506a2053a0e9d6231e7624ca0dfca0d2829060612a81be826707dcbec409d819e196432b85d1078e0a8c19c406d813e223c1c5809f00da02746778d2f1a1633f423681331a2e16349d688ad1126220469992d10bc20ac409083f7082e3264448801731ee24ac66e94391a4104ce67e85852efa628c2be8609284a104466e8181002e3484097868119310276036838b013e027409981d319c2341c10fc59130621f4449182dc83a7027c1c5806d013a04cc37a8ce919d61eec96586870b1e141c665983b274233941cc88ac8267027467886f519bd027604e8d0519e233fc3dd85852efa628c2be8609284a10446678181002e340409786811919027604e87770b26087c09987bb259614142c981d31a2633443968553259e247c44988a70a3e1d9c1fb83ff0bfe4fdc68641338b262784688864f0b0a5df44238027103e4b3c48f8881114e49741588b9d0266105c1b188910eb6577a10fccf719e6074e3dd85852415027666f8ce919c61eec2c2977d0afa628c304942508220604665801719ca04bc3408c8880db0e2c04f806d19de34cc6858cfd0a0a027468b858d26d622b444988a70bc20fdc2a9874b249257342ff93f71a41027667e8cef0b0a0044c51942519ba4bcc690406d871601b404e8ce119e2341c2c889d130610276284858f0eee1a749ce891d25d64dac34e939d123a4bac48f88a71102224c284858f19be33ac3968553173a0ac492488c90bc252549aa844107ce181c0ba809c80db0e2c04f81d300da5bfc67f406d843e1a4c967891f1126229cb7f8cf31a26154c03682b31a19087eb7f8ce283a7027c1c5862f03a633c46678d0719fe4bcc2c28a391a01074e2c9869d259e248448f8879091a2204453821f09ae119c33a84892416067c0e9421f939233446668cd923d22e7492e884711220d8c099875b043e292a317ccdf19c2332c6758ce30a0a154c2c293eb14723392246c8790b0a33cc668846709ae123431a8d0c823f087432285ff023d094e1298257172d182634387bb0f1917662c298e2894b5074c06449da4265d841f98378891b135c4c4446d8f7628f21ccc893114e0ace39e9130813f0e64aee83a5071634241cc8d350e9e027c067882919b633ec12a88910d460acc696848d08d90ace12a88910d4633ec4148cdb1a121d3c159846d9a2a0eb62c792e2856709544488cfb1a122c4420a8d310c0e4924a0e88da813f0e941c58d091a6a1d3c1cc8c2b19f614142ec809f1a5a23d413f8d311a2a10542a9858f2542612a04fc38b07320e9468482b3112212041da86ab0e9e27b425382d7075a612c68f8921251222d404f8d150c5e50bc326863b055a48c4a3086090f81))) (q (ReplayFast.packedGroup 6 0x4b5a05bc0b7024504861ce838b074a325a05bc03d25ca2ea409692cb007a045405b92e507420484174443380c601841b98978830b0bcc0c2442987821fd205fc751017d108e448950f1535103e04e809f078a1edc3d843ad8ee61aac12892ee86d3033c8d241d38ce227f20a0c06912f206340a089608243074c09042e997462fd45ea8bdf17d21cec3a3855306ca164c56c82e883a7164435486f503a504865e08bd717a22e845e984690e5e154c090858f1459074e5f68bc517ba1d1c9714133875e57aa096c09d013e04cc9729313075a04b40e981c9038e068c0d3830f09720e6432c87090f29074eb1189cf2f4247d450685ac825b4c4c972812d0b1216841b497972c460ef428c81d2875b00441ce8ca286d316242d097972c46259a175c2eb0b22163c6c542eb9b2a164c6f641d3925e0ed41b4858f0b2230fa099c09f013a02dc9728132837f42740c9819f1fc904ce00b973f12760ef498b84b92626622c18b95b72df61964330866b0b3a0d0451884c9200a10a4aeb40b7813e02743bf80b705d604cc1de830f09724c4c32c878f0e1206fc0e981c703460e661b0835b2c6a1b1a09ec8bf179104ce099813c85ef13c434386b3317e0bdc37542eb816e4d24a7d92cb034e06fc0e940b7a5ca0bac09e83bd262e02dc25c93130a32198433583ad0f760bcc1cc988d07a224ba1d6c5a915310e66c4680e286b3276462c42eba5ca1dfc35c8133011a0ef498b875b0d9212e498983172b6e19ac1ac82eb006204a4ae48429139e167426443518352133a09ec6930b1213a42ee97cd24ca5a5c47b41338d721a4c2c484e92f5e49bcb4b86dc822b1614439409f81fa577404f40fd813e02740918017074a0ef4544945d026613c407e8351027a5f1c85d83a1022904f65188bc30efe04f2099c3bd28ba2a24be487bd073209a495986c1096a04ca1ccd45d279e0eb417983b5233231742c78c68842b0ed4c159285271904ce17981d1045e085410d97b702650d4612586b309e211bc344827f153a5ee44da84290846103cbff8621086504565fb8bef083a2f3207ec3bd28ba092c2788a8901fa56a408a424b8d665a5c85b808c830b0ed4385413d84d20744067822f0436279c413411589e228c42fd88f3109e061207ec4f114620ef43ad85fb11e6045442786e501fa01ec1b8813d24f9061653f98d0822b1d6c98b8bc3077a005c3bf82eb06a20dc408a41338e4e4b5a091c3a5013e02740998123077a2a245e1818504961d3c18783bd070205fc0b993170732163c29091c511f60ed428c8c7f134e320c60a83650e5e0a04c0685ff05d631e21ccc3bd0a3232b471283651c4231a41da82d723465eec8bb4185861e0ef41c0817315121ef41cc8519217662040c2424b89e21acc51f86eb0de2092c219866b097104ce1d2813286b305fc98b830f077a1d6c17595cb06b217cc09e81af043225942654433899e49c444d439989e228c435c83bd061e4c5c1c0817f097256dc335878500610d463ad9317126a5a841758423043205fc0a0897685d71d6c49a96a1085228ba04fc09d013e0e94175953d078a517441d83fd0f720e641a88df11b1e38047038bef0eea11ac34f85b90c0e15bc12897d118b90d463dc87970f360ff41e2883b28ba1ee41cc84330a121e5c23d869b086a1afc134931f02e60d4443e44358c0e0ff41e2883b0f7210cc17993cf093a163420b9197086a460a24ec79710f911ee3cb88988867386c6cb8e2117ee1a6c30398c32ac24b721ccc79700223792175c09f2fa20baa1a8c46b0b1a0d44457857285d7027ca9e83a5013e02741e2883b07fa1e5c3dc82eb073200446df43998f720e64219839d198110ce3a58509078a20ec3cb896b00223604235858d0a72376a1ccc39d19890bae7128e1b1b2e37c46568e210e96181cc61941d05010a8e34f86070f9104ce1ce8cc8813f027428c809e82470e74652409f874a048c04e809f2f9262d42b393590266363c1758c5c826762d445d98b50d4a0a8a04fc3a5024604cc6db8e0d0b1a11ac04f8e4c82670e9409181331b1e31741da83990a0e36fa1ccd5eb0e8e382a099c123074a62d404e88bb15223122091c133013a0e9409191132912389c9ac839918d10eb6a2e82f322ed0e661da83bd2389048e28c94891c4e37c43a7935918d20fa448f88a7024632b21a8c41710fe233c25d87410a190ba696782dd1bdd06d617386b531f504ce04e8133036a0e9442485670efe4d64be282a30dea0d4462e82e91b4212749dd43518d520bae1da87a305d3247497598311b7d0a8e1d08bd8836b04cc04e83a52f8a5224bd54133813a04cc0da82a31092159c9ac82eb194a0ba464d42eb8ace4d6417582e907362fba175cd8f262614640b998b531010ba628492cf08d6247497593250ae50a8e19081b5a5ca0272099c133025a0c84bd5412d830e520c92695d3104602dc2d0812d134504ce13183a5026606161ce8cac8267061ca4195d3104613b42d0964d1345048e7128365173a372208fc0111a9d027e664872f140237a42a98a2c813b01b4aee803d871601b404f809d013e01b41c58123007a047a04ec12307422efa01ec09d013e01b41c581230ef24b2c47c8133019e1b04046818509e21a1cc5f9395275628c496b8a0905d60ba401e8455109e17c42d9807d135e490cafa801709de) (q (ReplayFast.packedGroup 6 0x1940318558867717c43154311aaba1fec26842ed9e1e2e6a0a4c3b906b500de002807b25e20524b2b843b006e3e42130d0511e15088e1ab95cb044508c621e841b10da1392097c025025d07d627184bd212d07663578630813f12740c9819d210101de4d9819f03263faa020c75d06b900b693984308037006c03b804120de00b453940418462027c00d81f5028e09b42cd81d8805b027c00d81f500ee05b499f804106e6091483780f12c6a1b1c031802d0935010603b81f502da4cfc1b9824504621624130402d84da03c40d380891e7647d4020802d07210986b6094f101164b820fac1f500360982144c7472b361daa0fac09f003601dc0fa823129fe1624a9b8147098e5acc4cf4261884e29720fac09f0eba051c2a4801b08e207d42634041aeae01040c641f5813e07d40448243828e1d74136976704c107d60fa809f028e1d7425d85cb0372151c2a480a900965a5cb59871d0d2e090a130d36d050507d604f925708e23d2a08bc695317e13c49ca93b305da568c41b864b0ac2151a03bc2310036027c03b8117034e13ac957859b0e221e4208bc077013e1d7409d801b022e07d2101c2031ad507d600d809f028e09b411881d9846e533414741178b36126a03bc09f0eba051c09d801b046209b403b81d900d218941e381f527fe131c136936d0eba54bcb268f3b14b6045c03887eb04464dba0fac01b013e1d7409d84c7013e01dc13681d926da01a43ae814700360224a978283022e144c2b0856326de153c21882192d5203cc37b41d9813e006c136875d028e08c43bc81bb0372012c0fa84bb051e03a4b598695015604ec2e585db051212541888261067e4dbc19d81d9051907d600d809f0276066a03bc2310036027cc51858500ee16c42be8a5b300901de92b962329fe04c403b81f48a3f147cc5b90ec8a3f064c0cf8fee8a2f1bcc37884550d5e10c2144c1b9010e0a22286d6972d6606d49da9654846308c404f44efae3e131a276d87914860ada271c19d032e43b2263c8692002068484b44bd8326421224dd0c3032e43ea14dc29b0a0111c6387871d0e2e1c7ca9d429f853e45dc8ac82a7209d10be32c9396816f1d7411b97670a921c7438f80b6884f027c3ae813a87270e4cb2a437f86fe067c0c98fde86ff3f840cc90c68037027c00d826d0f76048219fc147097606e4b8880c7149d0b7e2f98a8e8583170435780b68483497c2c541f58a1e151c2a4875911d907760fa81dd1fe507d60c9819f1fcd07760cc90e4816f1d7413695f480df1c14120401b8036027c16080b72502588c03792f70cae4a044e785a7034655cc3de406f8036027c160928125ee198c33586572eae143c05b964d0afe197c423807100de0dcc3de92d303ea1e5419f81dd0e124dba160c01b24be027a15fc9c50c9d0a26018878b1a310a0e2a380510f69090e21380cb098e098427742378e121c3c2a4423184da0482114c0db01b312bc7c0401b81b2169c00d80b7013e1ef413688e30e1e1d7c147420392024bf43a6981c83c301442128219109d06de535844b240903660f080d90036027c2d1842f03e2495c09d9613037606e42a387130eb25a5cb5984bd036e0b04aa141e1ac4603642d1801b013e273c101952f003e01a452d952f048613a427b87590286534a0aac6950d265e5a0a5c449087a479a06cc01b0b5a53fc06c89ce828314f49cd40d9813e006c2d694ff016e03640f885ad0ac2158c07981552e4a3cec1418289050e1ef43af8a390e121c3c38889172e8a07840a0837f08ea06c44fa89a105bd05062b0802d028640dc15f40d9803616b4a7f81f10a1a027c00d85ad0ac20364a9b929104da11c48fa40d98936143404f801b0b5a53fc2948141036206cc0a580d90eba09b4a978069022e144c9b7854f046e28e483e89ef206e0cfc11484e30461000e022880d10221ff400187da8463011411885c908963c1a259c4ed09650506044809f0eba09b40a0449b803616b4a7f81f10a1a027c00d85ad0ac2022450d9537252209b405984719e760914034875f2a12542a15fc5dd069e126c23882be8a1b02dc3de44ed895212bc831444d982e051c3ae84ec848326dc120815120ed111e286844d23ee111c8e64237846e17cc14d449d893a438a286c4490a1913be3c587c30d9600c2276c30b09dd13ae3ae84ea8037027c0a38599013e13b400d85a12d66593427981b888db227423684d7023d13ce3ae84f284870224277420384da027a00dc09f04da006a04bcd3d1a7255bc69f401b8b3213b404f97e7013e051c05b87bd051e02ac2cc809f0a8e1e1c3c487790b4213b43ae88e302761c8c2888513134615d404b987d26da0c2c503801b078e5cf412182032d9a17bcbda44ed816e13b2286c44308964752279c08904da13ba226c445089a474219dd74906760782277d36d0f6a050c0c644ed8b121ef225dc147097606ea275c1472a4a4aba25dc147078e605a25aca05135512760cb908688f727e40c9819f1fd10ba605582e8886b17bc361437f8f2a273c388808906fe063209dc131025e53fc09d439d88921572147c38b0e3102de04f95dd0796051ca4b8755016e4c842d381c70a921c8c1cc40b7879620ecaee81470eaa01cc038981925220a3a04fc0b7013e54f2174c2630d2a27a44f5866c825b533c04e409f816e1edc04f412389aa) (ReplayFast.packedGroup 6 0x3cf45458303052e030c74640ab80123e642548fb3000a0fdc14285510b7e170412380ab0bea34941ff8d9f11de366a055c00507ce16fc32782310c063672054c0090b7e17040f284611ea25a8c1f0408f8b7e1704b144013806e004c0048f0b011e1ba41ef8f50811f00242d6407580ba62ac102405d80123ebc2e085bf0c563ecc7d187150e3e15147c6852b0ba9004e01b80090b8216fc3158fb30026340c3de40578b8216fc3158009000a3e8c7d98ead0a3a004a01bcfb7001300dc2cd8037001216841b6833f00a2013c02685c100ad00de004833f00a2013c02687150e3e170442580370b2e167402bc557099900de32d80090096198c02884d30e3e1c54425833f009a16fc2e080370b32155c52c8a4d14a2282c30185e2806f002438f87151096018403285650b650026004805d021616742cb80fb006e167c02b84fd24f2285a02bc6530e1a1e3c00285bf0b8217147898fad1f7e028c222815b14be015c123964311ae0e7c1d184bc806f00242ce86530b2e01740858037272a5c1c086859f00ea0bb400283f70b822ff40c18f9280eb00242ce86530e1a1e3c02e810b006e196caf787150e3e1c84b8f882480bb00242ce859f0ab900de2cb859d00e90026002865b0b7e194c2e080090b3200dc4da808f03ca1bac7df8fa11ce2124c241805c806f196c00485990b36198c39085bf0b8a02a4b5594ff011e5454079833724f2158444587210e1a1c7c38a85fd006e0312054c0090b32196c32980a90b7e1714a8a8721067a07943758a3b09d902a6004808f8b32166c2ae4075800a0fdc5fe801330f1015e1e98f72802716fc2e08d250ba10026329870d0012004c2d0878e80270024055800507ee1c842df86530b82171402b85b30f761edc3158099011e057c0098f4f2c4644b403a9739066d004e00985c10b7e18ac20d93351f4e3c447dc8ed31de614b49b9408f8b8216fc315800505da4cd47d38f111f3e3acc7378fb901460f4c28e84832c9611c2044c3b31629015e2c28589015600141fb87210ca6171421e979717f202e403980710ab25ce4c87842709a100262d886650e42015c0f783830e3e198c00485810b42162c20381ef0e3e198c2c0865b0e2a1eac057870106a2050c04780c480af002432d85a10e2a1eac38f8549011261dc53c858300ae03f450480c48113002438f87150a92196c2d087ab0cc61c8438d86530b82170c38685810112089c05480fd018a0eac26496cf27961bacb9e40c58cb61c543d585388153199432996450af9023e0a180fc81131c7c38a85490cb61eac24e80050e4217042e1811b0152282421b8557011204e47458e751ce603f4080851d1141022600283f717fa35f2004c0090b6101762fa8d66801300240af85b3001229e402e8089144603cc2df85c52a2a17044dc871f0e2a152400283f70cca1c842e1824924f2118c0938437116228241b081cb2d6502260048a7900ba1994329828d2c862a4a02ed697037100de78981931de9002638a871f0cca1c842df85c50e1a00dc0f78427070617f42c584810012545419e8d932cc609ec576400983de109c54980e703de1274002865b0ca60d2c02e86ef011e4cd47d38f111d660024779405d869607bc32d86630cca16fc2e096a308aa0d1c26482c50c6d00de24d849d000a00e438a86650e4216fc32985c10b8a004c2bf82c701fe157c04482cf137254540629725067a120413980372cc649d421d822b00ba217415b86c509ce3cdc12d8f20856f0adc2ee8568806f1c842df85c52a2a0cf407985c113721c7c38a85490026127400280390cb6198c332871b0e1a0924b1a93cb0992155c09388b105ce0e4c0478037080a3b3428e8e96824f1c5432d87bd2c4a4a92044ca930afe0b1c07f855f024e1c840448311067a138c0fc86530cb61bbc16387150f7a1ecc2e4858b016206cc38f87150a9200141fb85c10b86282421b846306e25aa22e4c70d0fad0c463328ed10b91049e38f87150a92126c2e085c32d9e155c54985c10b7e18ac3628013093a0014b0f96a3063201cc79d84810622139c44387f7100204dc76681271d2d157e32d87210b7e194c2e285cb2a2a5c9419e85db0dd6157cb319611056e2bfc2eecf11033a3aca2afc2490cb6194c37587210b7e1714a8a833d0abd176e1398721067a004c24d849d0cca16fc2e085c50c56587c45896630979172e00283f70cb616fc32985c10de218ac3f985cb17fa17462df85c11a51172e2e085bf0cb6194c378862b0ff23d4a2e4d53711fd16c64da870d0fae162a2bfc7210e3e046c05481b88afb196c2df86530b821bc431587f32c22193a115c22b047208b4798422b9ec608ac79f45698b7e170457c8afb160241644228afc8abf4a9428c86530e1a1e3c00283f70b7e3ad47968a9719220ca465a455d9e261c3438a871f0e420f7c309454b96ae164c59c453993263ef2004c51d001114865b8838d161d138e00283f70ca61714122973889a319943908653067a0a344d440e781463c140738efa897b3cb412d8f40893b001422184451f29126e320965288e317045a390612a51049e28e8126887b219c055858a8877011c0228ec0862300147648f891f2a0c4475444279d323b5c0cb8e9a87c30f847b0441bacf2157a1dcc01f00c204aa1c8c9d71e190d6e757819d1e190d5e50c8a1c867f))))) (q (q (q (ReplayFast.packedGroup 6 0x64542ff92490bce2d6ca4d8b78848f0b5c35585070f46248448e9289116a4bacb8194ad0ad618ec9188a9528c108165a68b870b662e0c3de8747040a087c59e420580021a2423786b3216e181497c80bb156e2b3c35583b50f52612a0a1c0cb0216160c102825b053216cc3de82c5048e16440a14247856e141c12386a904290b166bf90b704fe02ec20a82bb293620a416287470e9a2dda162c733058a0e3444842c58d460e3456a83b530964bfca9489210c7a17fc94492bf14490aee1c68b0a842b085448442998216032c102825b0b0616cc3de829904da0ade070899328ad0a660008d7f08de1acc95e826d07462b0a142cb5704de2cc212dc8c304b6142c39a873115e62d141d184b715810816065820484e362645c0425b84da2d02123cb3b28ca2cfa0e5cb2f0dea2d02065c0cb0216160cbd6809d0796077a065c10b0b0603f41d280cb023709b445940cb874a046c07e810b0b0616cc13680cb0482072c3a3984b1b4208c46244241871634c2065c7bd216e287c06541cb923a4bac1c58cfb306233b20a2c1450505032e00d882901961f943ae81df11c6051c3e181cb04e243f2118c3c703bd08561d781df889a4c420eac26d01f9046e1d288490b65042e08583f7042a046c3cb858b07d616cc09c87b903de089c48988790022231c123411b8216162c1f581df021608542c58241040a0fac1fb811b03aa08c45ad8b83169a2cf442685e0846308c4115891f123a224c3e5942d163e1784594422b81c208ac5858b310d521e7a115d2cf02870e34583411b82362cac5ad8b83169a2dfc2f08895112e21e448283ef24922cf42ff8607126a2de208dc0e103de089c4898911121621e446788932436046c12d82470a9608ac2f092cf1675046e07084792ff6132434c86b90f3a4adc08d81430bc22c2c1db8adc82872d245a08143168d096e051825b0f39099e05d86bc84c31e749a3874f16a909761da83b315a9096e490891d10f21f2c123825b16562cf41f78b7e84b707bcab34247963a2d241f78b2e848320542c5422b963e0fbc59842278f0603eca4041ef8ce619fc593414f96261a740a741998f964bac0f7947d0331085608581350b160fac12e83fd013904d609a858a83cb643c4d14029805200bc23e86e683bf1d74aed410b83be042c3dc85b283bf077c2c581e5021608140708227169a2d6c5c1872d0aa608541158b3c842b154c39685052ff6075457484150d560ed4c258289123e0d944498881042a4b42113c0e104621ccc113810d16522c7c58d85530457164c115410d81c250b4485921b021a612c56e838d107a2c2a086d42d1216486c48888a701c24b3c59d810d0aa60fec90f85ff166a34ec578422780025fec0ea8415044e0e8c1c68abd0faa2c12113c0e1285a242c90d8241044e612c56e4227a85a24444538881112614141134241b0962b9a118c0e1163a2d045a5867f0e521e0c485921b259e612c59797fb15b508ae1ee9134844f154c968921f042b0a5429b4205811e16ca0ffc47704cd06660cc8b2083df2ca45b293c516b1079607e81df848216ca0e7ca67058906de2a98b9d06c629a20d0c30706b9050e477852b02850666596898d163d064e3a48607153e073a0c1c4a50285058e35088b5119e19d42dc86070bd6191414c887082871d240a1414f961a2c1420e8b0a82871a6cc424135aece03f2085c10b026a16ca09cc011169904d63de87970b160ff415d412780222d2a085c58b0b66042cbb3809c82372c541db8ae6821b2cc459e8b3b165e0c5458d410b87fa1ef2080d2c32ed503eec4c87330e522d2a073c64f164e2dfc5a4831516ad03863a386fe818b5ef432340c38f2e0aea055cb85170e2d745968315169d02a63998af281471a743548b3881336384584408f80222d3a03ac6ab0429004e2d1801280bb13540db4057828e28ca01bc28f135100b62c381fe8027117448a40098e7a053a002c43f083d000e2c689908003002400283f70cc6194c2e085c300023ecc0018013050a4ba427c802d00b9000e00185a7006d004e00280030012015c735808f00ea0024001975b1dd60664009408f80123e8c00180051d5a147404780758906058c7cc4057800623c403a80568003002400283f7014602641428000814717042df862b0006169c2d28461140500062e085bf0c561b140018009000a3e8c22280751cd602647cc848301c2139c443888510c61f8c05180012d7e3ab403f975b1dd5028e00485c10b7e18ac03a8e6b0006028cbad81991dd5028e0048e6b03423ab204cc135000501d600280091f461114386860900061c5447898771d5a4d14775851d0206065c4508b4316962d344c681df0131001e0038b2880270bbc594400787fe2dba001c0090e1a000c4be8609000e168c38a871f00ea015a003c003001200141fb82850b8216fc38686090c563e647d78fb3000e120c73596b31d1a282425784930b7e17046cd8d9f0c0e3672001c0130006168c01b40078b8216fc2fa8d67180e35aa001c009000a0fdc14280130b82170c7858f99014602a47d980ab184a114c00384310a523b3c2538a09029a000c0e296b314225aac1304003829a001422180a30b7e170440980031112182c27240ab80123ebc3318fb3000a3e64221865b0ca63e3426483e7095202ac36286ef09ca08c444185e50fd2) (q (ReplayFast.packedGroup 6 0x6c00b80ab0b1216143bc813b0f12051c0ef875d060e08c42a3836d055e0bcc0eb81dc827700f400d80170b1216142d988e3028e1d7422b85110a8e07340dc81630cde04ea0ebc3eb26da0e4c1009739123210d20b1c4d508d21de40b9957d115e21e40b1868d27ee13041c94163890a12241ff80a11291037603b803d015616143bc80dd0f761a1c2d984fd09e208c40b181470eba151c0dc981900b21abc0dec0930122096a0b1c01b002e051c3ae82c13031037603b803d015616242c281630f120374118803d00361de40eb81bd028e1d7418381b907ba0db414196b328e6099414841bd837606f40af96b31345075e01e817303ca27940eb942883cb0e2c67e40dd807a161411885850b12037401e877905e6051c0ef81dd83725acc4d181bf06060f6c0ee40fb85ae262a06ec03d046205cc06e803d13ca03ec0ebc74702eb238c0ef8503075e61149e141638156042e2c4801b319a031606285b281bb2f9c065c39519f90316065810b225a3d3c31686f680ef006c00b80ab0b120c2449d911302c604343c4859d0022075cbde80c507060e0403b82f303ca11ec330866b075e11240df80dd02be0afc2a9821f0e8e07bc2728887100207cc48e92eb2afa05d401f837e83e70e041d7982b25fa0d6440d8c7483df0afcc1f89bb1386276448c84c883af006c889801702e614ccabe81e30fa2130c49181d703de1d1cc2581f303fa5174c3d8c6e83e7006c889826d07422e420f7d2e50036444c1798647057e038c8968357014209b45f641d7aafa22b44538893091a620c327913118dd07561de988a82c7006c0559113127604343c49313003624ec889810d0ef205cc0bf853302c64b9413683a117b906de1368dbc82c711a412c88af116a06dc2208c531bc60e840b18bb717ce377444e826303e613720dbc64f146e379a086d8cd297653a408682f3225a1bda0cccc95319a2eea0c8c72d08d20ffc30798e703ad0556a5d8036827752ec1474135860e0ac2097cb2116c62c345a18b6507120e1cc1f8ac515ee19245af411b8c1e177a086c1f502aa131a085c51f03ea5d04b2498cd025d03ee67c839517c5032e27781f481772fd4c668caa815702ec2ce953d0176167406580ab02162d9c5c38b4d021a2cf45c1976701f62d6a086c10b0156032c5b38b4d0b062e1c05d859d09aa13c45bf869d137a2e0c3969767102a2d6c58b8553076644e44e0892d0511042e05580cb01fa04d42c1811a81cf117c14d40ab817602ac07384f92a0d039e05d80ab09f213c427e859d01ce03f408581910052102c09d81990b262c7c0868b4083332cbc0868b1a827704ec9048199021a154c58f4199902a230a0c8c13b030e230c0c88199163e164c58d419982761ca49f3890b243608aa0c8d2090aa60aea09dcb5916522d2c42d8b3a82171dc45ae8b4f170a2cb43a585530a0a0feca168fab16e624443428893114e0c748988017160503ee2a985932411039e05d80ab09f213c406580fd16a22da459989930e9e1aa40cc93388157032c05d859d09aa02ac07384910b060e945b18b4316d22d94339869d01f6244c48588b524361b44c6e89c10bfe181c3078b6116be1d64a4c813b0215039ea8380ab819602ec055858309d203f45b18b5116862da459986730e66518a055c0bb0b3a135407e81ef0156162c1138911114e06445ab8b4901ce193c2ff9857173906460f782271216486c48888a7122622d4070869d25721b441d782cf0fea230c15d92b9075e0e340db8b14815703f405d84d5165a2e045a7873300b62bac0ea86d50155032e0c8820b170e02ec06584e9169a2cf410f8b828417159c05d820b09f2162a105c1910176135410580cb09d213dc13880a304de08542c8838d050b09b458342158ace09b410a426f969209bc5974271969e2e04399867304e2244c45a946101022baa105c1910ace02ec2c584e91326082c05183df11760a12105cb4f1702082c59f43df965e35fc59841d5965a2e045c2898516f506462b380bb0b3a0e9406584e909ee12540ea80fd0602238c04081df0a0662d41d781910b220e2c6764191a282409c3d181910ad9000600086d6828300040a043dd80021f1a07ac00101e90f6600086b687a7000452943b780024d421c9c0012be90db6000893e86c3000440343518002190a19fc0010c290b8600082e080fb000403e42af80020aba198c0010ae90cbe00092f8862b000499143118002604a181c00129090bbe000956285db0004b4842c780025d8a162c001066104660008118856f000419742a38002150214cc0012ac90446000811084b70004336420580021c920a1c67331b9042e1ec991c8197159c2c540c3ae0a151a05dc10b0b06032c05d8b671686030c3cb80110b65030e2c18b6901860e3458640c38186242c90d8205156e20a459992cf02850816c25874f028709b45a840c38746517c5628b5f073e12dc57b40bb819602ec3cb80c3027216ca061c0bb0196050c06185b2828702ec3cb80cb2f3a0f142d9883b0f72049c0088729165e2d245a3867301f61a7c3a486071226244427088cf116a229c16782a313c6603205dc0cb0216050c5c38b4d040a2c5c1d985b301762cf42c893ad24a20a7205dcb87076620a457482570d562e0c3de87470d6642dc13f984b01761054490891f2512233c45382ad059e) (ReplayFast.packedGroup 6 0x413c2579198837b120424181bc837f167c8ca41bdb0ee403a0cdc347069606bc8bb9159209e0b0c15380c28327057c86b4191849a192a0c2c3a7206906063cb82970f7a06120bac3430a91014e09e83b900a2012c4c98941127a014c816851d20d904b6096805882c700c42d7414f8c0e180468e413d809a4ef209dc46909b2093caac4135a52618d2099d25b299a2522097ca39021b1d7c4a440d78d7608842fc8f2714ae093422a876502da192c07582c2818b0b6c16b8b8b018a5f445e740c585b62af416d80c507162eaa062c0d304da0312069c2db021a035c5e380d30dea2f0202cc05901f9043616d80d30a5201b455e40d785b625a416b84291715034e16d8abd05ae2e2c167838b25662eaa062cb1f01a6356408687bb1aaa355c06b8d5b13ee006c04e911318665e1c6a880c51471047e18c801a821b2c7c00d80d31ab263345e283a1163d042e01885ac81bb069cbde40d7aa7a1edc6ac80d3874a2c7a062c5a10b3200c2061cad5071a56d201ec01b007a0c1c88f40ab86ca0a2204fc0e116ba1d2c5c24097af0e2be203bc3bd2df5016600d894f0079010e3428a6f0dd500c6055888f00030004055858500621eec343804316d20164586838715ee63340aa40598ee61eec4a28b33168624ec1368af716a214143a78b650aa63eac18e982c808702ac01880339276006a018c001015616242c2877900622da40198b0d076604ba019c58516862d8c13683bd061e519c5a88ac516ca154c16d85190e0e0bcc1da916e8063000405585890b0a1de4018803d11c6077c118810b0f122b84b80801b0a22051c2a383af0eba0c1c157836d0a26005c01981fd07ba1e2c1328163037213cc3e282cf008655bc1c58d0c80870e2c689403385e6075c4e3809f10ce06fa018c01b060e0ef4a339315062e56dca02838108320d0417981fb0006038c0af912d0445000e4e385bc800302ac4478001015616242c287790062010c3dd8687128a000c2d984fd11c6051c3ae82310e1e0162001c00300ee1eec4a2809700662ca410f8b1a806703843dd80330a0e251491387d1124629d443d8b3a812f2c2c37a8b0680ef1eec4a28b4b165e1d1c0e588e303be140c09940038f7625143ba8b19165a2d3c59f8b850006238c0a382310b661c3c28885470e0e135422b970504ae1ab44958b730b6e19ec2aa40038e5a2cfc5ae89930e9650e42a98b7326a6000c39e83f7082e24ac5bd40438062000405585890b0a010c03b8097164e193c5898747043e0eccc238b390b1e2d5c2a683eb085a2dd44d6833516d9025e05585850b12000403b8097160a2ca41d987470e5a087c4e08b1b1242247446780c30a9a105421698a71649030e58d8b050766141c58f81810b1e28dc383837b048d025e34e80ab0b0a162400080770a0e11a433a942f012e238c0a3875d03be08c438787230a22151c1d787070186095cc2480c50f121674069872d13821c0c49081732512099c0dc40d396ee0e241c387eb159a2bfc59d97d30c222dba062c7790b66533492d81cd006e06e4157836d14c5030e20a8b1505ae087c0c98b07085a224204bc0e1029e2d641d983890e5a0e1c95c983f15862bd448f813516a501de5a48b09169601dc1d983890e8e238c0a38ac104621c3c28185470d2a1c1caf59787165e24645a2407796922c7427a8b4080df17fc30380d2808700040558b85011e2d3c2c48b2d1702064492d8b728063000405585890062023c13693130a3203840b987070d566204c258b1f079a2d02018c00101561624018893b04da0ef49a48043006603840378b1d15de2ca458f850706ca0fb4c4a406f84da038403792270fa2248c1f485190e0d01be49d8ac107362bca021c3bd269224ec8804033928a258a018c001015616240188b2d163a2ca41368b1f0b1e4f8a018c1d50eea09b41de934900620384019864f16922bf4a3c8b571302154c4568fab063900ce234869d285e2b0c1cd8af480634d245c28b81169e2c0c5ae8ad106ca154c8d64001815616242c287790036005c00087b7319a16cca2797410f5a0274ad0875530224f6cc7682b7033601a40d880c28003006c05585890b0a1de400080770d2a63342ce87bb023e4b9401e88e3028e077c3ae83070462144c2888547075e0f741b682af2fa6104420a8dd70062111c1328163037213cc14880d7059e537c7a787e1096a259c019833300de0d142c88043012e32f43f5822d0bea080a03bc0010036005c05585890b0a1de403b803d018a1e243dd81470eba0c1c118854706da0abc17981d703725acc08640c580ee00f400d8017015616143bc85b3018a1a1c27e84f1028e1d7411880598a8e606435782c1037206f402c40c58156162406240778002006c05585891276191c8898077023e0bcc06e810d837e22fc4df813c81bb006c889817301ba09b41d08bc481bb28dcc418c3680ef006c055911312760432000c01b002e02ac2c2877900ee00f406e87bb0d0e63342d984ff09fa13c40a3875d0462151cc0c86af058217ec0dc82f100b2024c37680910001037606e8077007a006c05585890b0a1de409d8695319a1674471814703be1d741838511075e0f741b682af05065f4c0f1826502c606e40b980b72afa130c34c80110fa205d449187470e9a0a746cf87eb1c55058eb599473052104ee06e8077007a))) (q (ReplayFast.packedGroup 6 0x56ec9d5859f0b36014a090c04502420ef449b4121808a00644ac8779003a012c0268375070e0e244988929002e0c1c3af81b906620d241dc87e0808b04844a88045126e04944ae83b30032256400f801d263a06342c2877900a2013c4aa89c1042210cc9568921246e0de44a188cf127a630c4a6412180322564030805f003e011400e931d031a161402686090e121c4400b8398808b305c02f801912b2013c0258063008a255c161820d062a0bec09085a1269101165448947182e017c092895d00322564028804b00c6030c1da81310f764eac9a4893d12520bc42c880448263017c092895d01860ed4028804b00c6254417c82d722ee45cc2d485910261049600c951f12b1048600c89592df610ca00cc019024a25443c0812101861ef40064131899624f2090c121071a24dc0c38947024a2544339801912ba013c117893d0b2218644a04121a6260482092c05100964eac49e8019024a25341c68937077a09b454489431326251c4aa841708d648744a0412580a2013c3578f2680330064ba78950803325543948753129a1d2430380630d8a0194319869b0ce6017c027804b009a049406182f905ae00341cf95af00321e9c4988363034104961d18929009e012c35f825f059a0f0c090c38d126d0036362805f00c60a5c16b800c822312cc48741038e8e57144e040ffa09612ac8c540ef8c3a0e9412040eb85a22b2a074c97b0375039616b80c281bf5f74a3840d9802e1f9410240c18a2a233447480cf0182191412785ec818316e434d86070a2a232c466883911d211943d040a58cea0a04ad6976a810f09ec04140858d62146a041c07f02422c5a03fc121073e019e1c68aec8093006c57f404585a245ca01cc23504721b3a01ac2f3000900a61519304801b0be4002d195000a435c00691910b36057c88790a3033a00d400691910b36443c00290d702be428c0a98597231a03948cc81c5101a204c43588890052158429f918509525aecb7296a5054a460201ac529005300348c8859b0b2e463400290d702be428c01a904f035e116488780e502a6071440787e30052204c4449199008a021c0748039094e264c46f9654808b001486b800d2322166c2cb918d02be428c01a904f035e116488780e502a6071440787e302ca5b2c07740298b2e46342cd910f000a435c0268029027e160cbf280ee80735accb6384812d5e460201ad10f2332001486b803521de06c4a9e8039007f027407e988b003500e600290d70362066c033403582a6063c042400d800a435c02685510062167c8cc800d0a5646140af800521ae068c877918d089246640b08551214600d40ab81030072403c07881a90572413c4e584af1f021fb43fb87db044a00fc227991f024900e601a800521ae068c8779199231a058406f8195039206a415c904f095e3e04b5b87ed23021f6c112844e801b001486b804d0aa200c40d190ef0072001486b804d0aa200c42cf918d089246640d482b9209e272c25780830f8203043f687f10fee228c42e885109ca165433a869d001a428c01a81570fb60e742ad81770e5a1d1c30d83672b5d00e600290d7009a1544018859f231a11248cc80390352413c25781a321de1f0424096c1004a555c01fc197214500e600290d7009a1544018800d034608ca006c193000b00148879195001a46342cb803900620074b24819f201d00e60029195001a46342cb9191233214b4018813d1285003601c800d000a46541dc8030807300e4827800d000a443cb55816b233243bc25782bd0a5214c41aa918480730034002910f01ca4654025803f2d2e5acc074803129fe1264b55816b2f7a46048cc90ef007202744ed8353044a1d848c24039800a465401f800d2d6612648c08039009600c4a7f80171eae5a0408880ff02d603a4887814d0a52158429e81372d5246144018225009100fe025800d000a46548078045007e29da022c04b001a001488780e509aa05340e2880f0fc60114b5f80a5230212041f59185233216cc1a98338808b00148ca807f21de00feb558030801b428c002910f01ca00348c896d9000a466488790ef007e14a42989185008a06cc8bb83d722d605c41aa4045800a466488780e5029a413c257804505960712022c005033a443a01fc005221e03940a688dd0ffa20340ce81c4801b001426a98b0800b06fc8c6800d21de041c8ca859b2332464429684492c1e00fc3ff88030fc6202c3f780052146647c022900f2d92126404383eb13a9011608380df00fe0654b34817d071e175a002d1950b3646448cc852d001a43bc083803f10061fbc0df918d02ce0ee4098900f01be001407580d9209d00162248151008a14b401f87fd2aa20894401888911aa06f42419181089e076c8c2919b0952183400241bd844a5a9427391850c36192c8cd4131a32a166c8c8800d21de041c8cc852d037e46342248f5702ce04c400b82992aae009401f880310de22243ff883f100a208446a80f12d825b241078481230251c4139972d2d62413c8c2850d0676466c9e881ed065a4522006c00d2329046608c952e801b5d6c851800d230206fc8c6859b233246442968449034a413c4e582d311ba461440183eb11121204b96400d87ee5d6c006991f0b364652006c1a5037e46340e581bd0886413c4e584df110e220c43187e90802003406041cb834a) (q (ReplayFast.packedGroup 6 0x4b2c00f85a31c2a5cfa00fd73f0e221c3c384858914725bfc01681530902064c04b869500da068c2b08563075202c4009826d0976051c034936d0a9e40dc2188527069e570410c828d003e01020d1ca39012e068600d81a9027d00b62c48153034211ccc5188590af216a40d187230e2e00b4058836b038e0e620d0c58902a612040c980972e7e4b2c51c85a7034204fc70a81a993261c4434e8773013e1e74490891f123a4bac0d48aff16ca2cec5b7850708d60bfc2e78573299201520d4c1a915e2087c57b41a98d3a1e7448f88a7063621045a94193832606860a9801a8327023c9654097812e064a0cfd5411619067602483871629066e4e092fd16ed065658c83871605025e0a992cb25ca025c00d808e812f5cfc2c48a3902a61de4177801b00aa030c1c380970091064e0a992e5003627c20c7d503003506361a2826a830b1a7c0e9417d916a21e433a84890da2026c16794b482ef0dbc0fc826a82cb1d741e9413d827e04f400d816482cf03ec01a4165969e2bcc1c38b092eaa058e1cd8ac0827b5fe409e416186ca059204cc09902c904fe09e8589027e02640b181612a06059600d8af282c70e24bfc8c8a82c35e4c5d740998632006c18c8098827f1624349849702c204fc00d85890d26125c57985890d260d941cd87950e22058c1e48b4482c70ebc1da9467280a2e3a09fc5890d26125c09f41618b1228e209fc01b169504f609e81611a9e23846a6813f1862352cbc380d71a8904fe09f851919990586a9e87b71a9a352c0b08d43027a577469b812d2b0e351a0b0c1571a9a09b41c68ccc82af1edc2bd413d82ae04f201dc6af09fa00ea0abcd4911c224ec6a64153aa060354c66413f87162c7209ec01b163904c60a397f6824b04945a14065885e01944ff4125824a0e845ef412d8ce61ca4c618417119a060c47483db0c8904961c592e519e504861e38307028e330a085c04b018503e62ff950f018502f60ac80bc815702ac5a795a101f22c24be880ff9692030c16b838715e60e345a687b7319a00d207cc0ab2f5a2d3a055cb4b0aa21d1c08580ab01f223ec90d92b725fa2d1c35482c9165d03e63a3921f11a62bcc07c8b4c8157042c5a587470aa217fc07f92b70156247c5a688a7243e2bcc07cc93b1692035c07c410b876609b458440ab96961ca42ff80ff0e8e154495b80ab074624745798ac10f9626c4a2f8b4481ff1a8c3548b47298a2cba07cc213168903661d7946681af28e492d80d58b3a16842cc806c81a70b5c002400d801a036204ac00d02c501ee00680d680db0034085406b801a07fa021c00d008500060068000806300340184065801a03e2031c00d109d018600682e280bf00343a14053801a28a2028c00d12c9013e0068360809b00342454015801a0052025c00d01290116006881e8067003427d4023801a1f9a010c00d0fc9007e00687d8803b00343c54019801a11d2009c07b001b007c0118019001a006c00b804b00a2004c265803300421de402f801d00c601b4889973f05f202d417483a112e9008e01087790096014400984cb001a00cc00c805f003a018c011801b002e01b4889973f05f202d41d082e912d9008e0098051009623ac02280230032006c00b80210ef2012c028801309960034019805f003a018c036973f222602d41d082f905d225fa011d2cf124221fc0258051009a004c2c981850032006c00b80210ef2132c006803300be0074031806d004641b4b9f91130a5e02d417c806b05d2034c0294023801a22f2010c00d003203f400fc019009e006a006c13d00c2169c02880130096132c019801f003a008401188eb105e00344ca8153249d0186025804d02a606e2009c06500c2035407f80130b2e04f207fc0650b4a04f2032c061024a006400d809d31161674b7d406182420494019801900c2017c028804d00c6019400d8c17263a16942d481610a8e254c07e945d01fe0bd44328004824300cc0928051009a305c2d2859f0b52151c0908a54824b04c409680330032017c032801b002e0584092813f0a025cfc07e813d01aa165c1dc8a5c827f006400d801700a201344af813f0b3a165c3c78156827f007400c805f00a2012c47b80b5027d0586019801900be01940c3809d027a5d5c2878597246e1402098c1a7025b0064028804d026216942cf85a90a8e04b20abc54701f900ce01983a50031054e00c801b003e007413682e1031904fe1dc89ce826f0f14036412580c2017c025804d00c601943b78952806700cc092801900a2007c00e804b009a02740dc929b031900ce092803300320144025809d2756568409b8a20824b00cc028804b024a4eac51095ed026f0064028804b009a03f42a385a50b4e23aa098c04d009606e2019c033003104961de8c1681ab168c09e40138b5e017c06a878d12be004a027c04f009a1d5c1e58a7c81ff0f0c07f40d580c2019406a412180a2013453040ff841a255c18840d5922e1592029c051009603fc8c140458022291200cc045078e048400c89590186014c2d087bb0f6e28e44aa895112ba5e1c4a540538186048402f801912b2014400e802300960134031806524b64b2c4a5840d12820ee405a893907fe014c4a882f905ae45f4803909f22fe43548bc90470b3e03544ce917a80a7008c032801912b20484965925b081a23e4028804b06fa) (ReplayFast.packedGroup 6 0xa740ce82e102a62b120d7cb3d16020a741708b6681c306241da80e0831309b40a6d84b0e9e0ed44e08b58813f0ed40a6405f80be146402f879704da030c04f984a82bf09b45448992812f0c3c34e884325561e7406183af0e7e227a02fc69d11fa232c03a809702b60ecc4e0805f11ce011c3cb819b01f219d4339818902be0a745628b21003e2d9a0c4cabf1636007c59e40f98d9a518407c415f85c20e1c024415b808e2aec58380e1075e0ed4061825f008a02242c88799161a0b84bb38aed0aa2487c58a40458d7608849098131059a10ac064804481c3270458a4097919601d407082c925fa017c47380470f2e2b2402580c328c219d4339809716f101d6023869d03021d3cc3f92cf256e612c1d783b301862aec5838b0d04aa097c23c85351059017e34e84d500be01d40c0874f30fe4b3c95b984b07660734061407580ea03840a6c2c9033503861da810a81134aac9a3882c80eb0384044859100e903860708b0d076627045b24089a662022495540e180ea135cbab82e113e101d658383b313822cea02fc4d5008e1a74a44805f273a0ef413697651585017e34e826d16a21d3c0d74047837e0714016c1cb037e038400082730d3a06240e980c3005a057c06a92b5008e017c5b240478d3a0ed43a7984b12424a2443b80db106611fc48f8881089601d4116804705b6163c284839b029a0f8c9aa9660829b59040ad814d266d074e0c48001107a53dc0b98a3716c906260008188839706fc34e885710a622d490d8389256a13540e5874f30fe4b3cc2580c3035e073658397fb1619072e0df81c580022d620c4c3891629038633b82db0646239c97588e5243603840c48193037f0e24000826d1629064e96784a70d3a1e5c0c0826929ee20c40b9899316a21e7423586fc8313038433b82db0646239490d88e9119a0e2413981bf032606245838b3104d220c4c3f8b3283130ebc34e825504c21e640e2889111b606242f441c58d3a1b1411792b3047a5edc0d741bf81c219dc16d832311ca486c1c489df25fa1d3c0c981a983022cc41dd8b548327012c14240e18cee0b6c191800111ca486c06183b53096241c10488350d3a094415688430ee61bec2b784b101c1057e45a819281c3066c07092fb1675000633b82db0e8e057c1c489df076a0004061415f84e617fc0d4815f24b60fc4016415f8352183c06a8a3902bd06f6a878b78835309cc36287970f7a00b430385ff2a1e0e8c5bc40018cee0b6c191818b116a000458b826d0351000633b82db0646239490d93310e8e23a4453828113be23341d7877900022bb418381b71122236c28a8305082a2c1c1048593255a0602000c67705b61d1c4ef83af2f1219dc16d874713be0ebc19188e524364cc454488e9114e0a0457b826d0b1e00020dbc3792a1e484c098825507e65d7a0afc15f07122c3a0afc7470cee0b6c13981b706c60d9457c830f2df61f8413583af02be49dc4ef835d0eb605620dbc67705b606dc1cd8af8836f1d1c34e84972df61a4c1d78b2313be4adc2ff81591242247c45a88a726522cd4a628b53173a2d120d8c7b7011d0686083895a8303068457a838716150006bd68b5d03020004c2580c283475f440614181871214645854001924a1f4c48f88a70f2e030c16b83b503022bd41cf8b5b16b20d94ab7921f07c62d4c2a881c3000228e20c0c0c30d8a068c561802d01aa0ef4b7d8180835f1e5c3ce984b018653dc41e817f13261b04067806b099d06a628c81939242064c06141a3af8a06860d082bb16b50686585815307122b0a0c9c0e13095059e2cf800082c7006c0ca801b16064b947244161800216b20aecaf707362b1209fc01b15e64b940b1403980725d540ae8039027e059c06a81612691059e09f803902ba1d7c388946702c3006c1e080c3169e5e1c5a5413f82ba058406a8a39027d05860ae925b027d05760a9803882af237c016413d890204f209fc01b168900e601c80d712920e845a240fba9d203544a74039807203ec2478be681f71edc46f87b702b900e634e8671024a055c3a3872b0c1e00e4ad7832311d20584184888c8073055c39582cf027e03ec16d80390b224acc5e8415d8d8a059a0abcbe3027e055c2c781b682af11a434e86710b6e1dd428c8c4f04a24884421403989ea183c33885b70d3a4cc446c83bf19522484222815d118a22d4438855b0b9a1b341918039114a136c13a89712cf9031e396872f0e56327a052d4ff2c5e00c2034c469075900d65ce940d1301005600a809d0185005601a8c2b002a055c6164015802a306c034803518561de43dd84f10186006c00b815305ee0c1ca0a80c7141d005603480351856029430487090346005461040a5985230742c2821f184101a60c98069006a30ac05289210eba0682052cc29184e224430388b518521d1c3cb821d1712054c60980a5003e30620c9c069032630840d1c1a31839064e3ac8035032630aa0d1c21f185106860348c290e8e00d46158da11842064e2c2801480d3306c034818385922242034cc1b184e307401a8c2b32463084614872d00d21544081c6070a9a1054a948183075e0d8c275406998521cb430385b90e8e1d9c081926b11fa0ebc10497a705fa4c1a01ac3a50185005628792f70186005400d402d8d8a0b6c01a401f8b12054c2408193012e5cfcb7f8a390342)))) (q (q (ReplayFast.packedGroup 6 0x28e409c8b0300922bf42928af880ff0da4061406780fe1accc718b01017e2bbc1978066817f01240168af702722c0c3a38729131a4f9c57a890b2436612c085407f95721acc278807f07462c0203fc6090d0e1eec42f873d00e260e44cc8aee805b00b405f81430656061c03f4143817e2bcc09c8b03009200b43a384790efa160c577942d1216486c022984b15fa030c1638320805b2c042c280bf27be1c3c3048afd32462bd409c8b03005a1d7c55c40bf817e2c040a18aef00b6176457e4143817e2c0409c8b032eae2bd40a68afd005a050a0a6c0bf16021eecc514143803e2ae205fc0bf15ea5d5c024813916062bc435487470286242c90d8a8d00cd050e577942d15e502fe578814315e604e4581859300920b742a9891f110202fcc388afa82872bf402d8aef290601fa09ccfa915e504de2c18982826b0dcc99f8245051904c6595805b16fd049e536804d06b901cec6a94ff0b6901c6ba08bf90172614c379807300e20762091c2f301ca0012075cb29164e2af40008b2c81cb030c07280ea8243563cbd486f280d7012c035411382aa101a040c04b0101018629e806082130c1c0db4101881e04da03fc78100fd03e6063892681cf0c4c0158113029103863db846c81a31a8c2114021804200341ee801c80b301640684097802e025c0b24059881e0162068c13700b102f6389871d0a91025e38b82b68113036cb3d4075802e006a030c453184a1d642b2405b812e016c03a869f00c219d40448b871706011449088b50d9a2edc06185ff0c0e06f2044c07500c2022405e80d1008a248448e88b50f96085c0a1942d0bfe2d144d8839f15e50346022891d0f9650b40008ac0817b022405e8b4a8113016c5a7805b0d8a01d434f80610cea50b4073891301121ce205ec05f2859026e04f80d523fd016e04b807500c2026c06a944f01a202f45bb8b790e5a016c0d140bd80c201d404b809b0902162c06880bd1706181c396869f0cea5dac8f488e916b6233445387550a1e042205ec061012e026c06a944f00ea119c06880bd01c21a7c3998985285a016c1d1891301862b34348817c81cf19d4080942c81c32dbc5b8898516d502f62e3976d017903460708b4a8137034404b8b8301a201d4233869f00c219d43b880e71bbe50b44898879116a1224368809b059e2dbc07c8fb51172093c13b8acd0d220a4207cc797024d039e5a580d180c201d404b80e10f2e0344008944e81a3025c030807501a2038439680e7285a26144858b6111522024681886116aa4fbc06140e7812e120403086c501f22de48fe860701ce4832068c06100ea025c06880e1969a1ca434f8675130a4f9c0708b4681a3025c030879702422614008932b289e0344c1b8b54824303e49958b5b01a260da07cc7970271025e447807500c203e404b8b4a821b011c5664097821a28e45b785b7170a1dcc233869f0cea0ffc04b84870136011c0228acd12421a5445a88b90da2093c40b4097812e21d2086cb850b0a03545b28b4b24b660c409a8b6e81f301d40308123021a027c2c280d523fe496c07c859125e62d7a086c123147204840988047008a230408641318ef2119c33a8055008e01144908879116a122410b93290136252416782e8824328e4090875f008e0eccab489488243005c09041238362496c5b992f3169d04861d99569070e2be207cc1250b222d3a07ac0471581027e2cb816680f72b140238b6880eb2cec07a8b3f00f603d403a8b3d167e054c04f8af081eb01d44478b3c80eb2cec1d18abf0cea01d459f838d2eaa2c1a070c913011322d407c40758d3a062c0238045073e0e343078abf12422bc45838b3504c612b2030c06109ae01d407084d7122601d459f8089289e2cdc45a88df0186602459d40e180222cba04bd21b0089018604484d700c101d626b80750113135c59d84d7167a02245788097013f1d1c0238045157e247c45382810c1e2cd439e94cd01aa1d7a04bc4d7036254f459f408989ae2cf404481b1167e63340ab8abe8113135c59e815300f7000455f407580be0186a168b2e80bf242c3e5921b00bd003e1e38297008a248445a869d0d82012c067806100ea632c16782e5001e52bc41489bd02461b42007c1810d3a195c333846508de0edc007942f1619003e02383b3001e163c1c6838716ce054c57b400fa0ae003c809407580c2012c0c080470d3a2b1455d858f00ea1194a1740758766011c1e380cf0d820a5c7b7905725ae003c07a901280c3012c0c0874f04aa0f1c0228921119e011c23c83ab2efa0184564851515990186bfd8b1108a201842cb81c700610116023869d00be4bac04f80c3008a01ec1d783b30112033c04b8181157601d4c3f825f3196233458682cf11d20bb4bfd866f254d025e04f8a488113027c061804500be4bac03d819307660ebc3cb8b0702be025a03dc69d25fa4adc3a781930351011604f80c300f60e7c02292fd071a146457681211121011603d839f013e030c02383af076609b4025828515762bb412f82e1008a2c342c8808880f7027c06180470f2e01ec1d783b304da012c1428b171576056c00f825f12062c1402288b50cea20b4bb58607162901ee3ae809f0186051c0cd83c700f6543c0988a5703760c2c18396d50485027e1da89c1029a027c59d83b5029a027c070838d070e06bc0c489c1008e) (q (ReplayFast.packedGroup 6 0x1e5caee83cb10765064030809d030200445a680a3162a2c4c448812d160d028ebd6809d0f2e00443dc80fe80c31d5ca0c934b079620ecaee97ad01aa1decc26814700c2169c0e4854709d608dc05f8029029207ac9b681c080c3051c030931081370edc4fd408f84920be2045c01b013a04040bf80fb01f901aeb7d81a7129d019e2ff950f29cd019600a88b71121018607380e8809b2b440198acc808300d40204037847e08ec19b403586de0dc4009400d8ef200cc3a3879706c6496c01a8017319a63543c793dd0ca2195c34380310b0a027c2a88171295600dc055812301d61cb43b588fb2436013426784c907ea0334030853b00190136051805b0f3a2d8c2c88b38806f05c4c6a8797013e1614c668355141a132405c8993013603aa01ac03506fa00dc0198a3b006100d601b82cf00121cbc92d8363006a1aac351869d009a030a01ac0352596496c3a3804316922c9c33d83ff021617fc05488f916c611a410f942f167253145ab4035a596496c3a38b6d168a2c8c34e867500b656bc2ff80a9298a2d4c01a88f916bd010e30784a0806f496c0198797006e1a1c1be8031013e1bcc12685ba806f010c01b81228087010c34a828b051a022c96595370169010e92d8033048a081c34a8793252200c2019c16d03861d1c3cb836300ce003c02182cf01ee4cfc1f18853243660ac97e80c300ca01ac01940658ef2054c0848ac907122242026d12916e9010e0218797001e019c1b180d7009a03543dd8065070e0e24004801702a6023c097404d809a010c3cb800f00ce0d8c0598009070e043a059c0d7002e054c3c7868700ca0e24099808f87922b2a032cb0f07922c4a026c0430f2e003c033816d03861d1c1b180c3309624943e983e3009a1eec03286870226054c09a404d81860b5c0728b1302a60e1c004404380ce05b402180330012101c02681fd01e20a2a035c04d080d019e3cb800f00d605b40e1874706c61464061984b124a1f4c1f182d105ae023c1b99537077a5224136931725ca09140338ac5158602cc2c7827c811f023c072815316fd023e49d8acf01ba5172035c797011e003c035408f8e520e7c00484b70f2e003c0b681c30e8e0d8c28c836f01860e14c25891f124a229c3e9876907c617fc072802314ce12e2035c36303860e7c00483a30e5205b43a385190186612c48f8925114e1f4c3b483e30bfe4b94167836f0a320d8c4a480e52a36008c5648a671f3a49fa019c04300121e5c1838033080d010e1c380a68067003c1b1836f02a603bc0e180630e8e00cc58b8b7107922dfca8d8b790eb662cc357862311e62a142fc81812a1e2cf416782090186164c5414033871a14841e48679162600cc1f182cf150a22442bb92fc80671d1c42a8853114e223490d94110bfe60ac95b889101860954068400f82da0d8c007803300d60ed40e480c30086054c02683b3162a2c5c587808f162644a40ac818a809b26c40269470811f0ed4061825f075e0b9cc6494d50412606c4164043806601ac0e4800f06de05b41b1808f076a030c1d98047162a2c4c3a386b50046101c3dd868710be010c58486eb160a2c3c39685ff07fe1a0c085408f87662aea035c00f075e5e2412e8033801e0ebc01980c307622c64a2e838515a20b440478004806705b4007836f00660ebc035812902722c6408b8b81011e29ec61e4139819e4b5c26581c106961312094c06b02da003c1b78033002e0ebc0d281290d825fec96b84cb13ce199c262834d072504a658c811717024d5c61e411780b62cb418081b131ed01ae00783af2f1101460e8806b25ad00ce011805100662e0402d8b2c801f003c08b83af29ee05b40d28373267e429208bc0c3076a003c1d7808f01860c3c0b68381034a0dcc99f823f053d003e0078a130185003e0ca8009075e05b41d9810f2b9216a408b8b13073e003c02d8047162e2c1400f8aba822f1ad41b9933f047e073a087c0550012043c58995a5014d043e02a839f001e016c58b93dd1609042eabc94228207127c2cf84a2806f146401b40d98892068205fc72302e9026e04d85d3204d02a60ac960d0c9d019e0949407021e0e0202fc01b00110096012802b0eba0512016c1472b3e006a004c02d15ee002457881391606012410f8af28013017c0168af702722c0c06a806715da02a457a80bf15de036457983b305922bec08180310ac2012419a8a2b0eba051c57c8ab90eda045c004410380be04e40548af500ce02fc1648afb15da2c0c1d98af315de03542cd810b0a8e1054024872d066a54a40818af90bfe5a3c57e410b8152051c57a40d9817e017c016858a817f019c576805f0b120e3458040a980be01240168af702722c0c2c7898d160216245778af308d226043968553115a28b4440829524b9019e09c805f01aa027c0168af71606019c57e86b301522c0434385890dd62bcc57785ff04da2bd42c78981072e22b457c8893114e1cf48988048815302a41368af4815300b457b8139160626340244067815224743e58066815304e40228b0280cf017c0338b0101526262033c13901aa00b457b8b030b122bbc5798045008e247455c92eb308253ea02fc1391606019c57e80bf15da017c580804715721a5451c82630ebe2be4024871101b2531a02fc0a900ce2bf409c8b0300be626205fc06702722c0c1c68b010766) (ReplayFast.packedGroup 6 0xf3c1b28325215a0ef458a4007801203e4021832922960d7c8d380070e8e0102006c03b0002003458a92e51599010e8539635001a104c00390b2807300e40028001014a58bc03940419eca0c7c19497a7229623f41af98070ed500fe002813f013100ee0028162807300140b18039000a00c4004809f00020d9400691ae807300c404f80d7000200e4bd4800723b500e600092ca8063001400d401f8392018c1548040800b0004af88004802b0ecc1da8014800b054c06b8031003e011401c82f300760004002864f31aa166c00b878f0dee1944a8094e307421fe407d80e729cd00ee022801f00026354018859b0092027cc7b81530006159c04e803f011652ec07d864703665a044f382eb12cd00e6022801f000200c42a8804931ee054c00180d70a320274327803b043e00e40258d3c8073193c10f8529052e11a401c89491b3a346c98d83b30d4e38a201dc38b19ed00e63278507043e0ddc4b78c0702f2019200fc04902a60004c6a803b003e00e402385191575007e00098d50062166cc7b8153003e03ec32396ab098d007e00f803b0092054c06b89d300026354018859b013e63dc18c80030ace1de4021809d0ac2014c00282db129201d45d74053a956005c5fc97450806053c44886bb0eb217dcc5c854302820ad418680e8803f00ec0a9800131ee007c062800505e6146416a403b800263dc0a9803b0716007a01dc049076600c42a881530006035c1c489490426014c02b803a80a705e44b78be2806301141c5804900d6054c06b89d300be011400098d50062019cc7b831900a62ebc5d58075833201c61ff87370d3a1d1c307983f248e0f5408540538086027416d8053000901ae022800131aa00c4033815329c5019e000988b034e03ea02fc04502a6035c1d0894880a7277403c8080808b01240a9800131aa00e404f98f701ae1de402f865725ae444c02280531595017e00094ba80af60fc0864053808e2c4c1d98109078e02a431591c680930004c6a809f31ee054c024893b00722e0402280cf13ce52ea024c93b00920e2c0a9800301ae014c5df8cfd1a4234bc050811b1a65014e00098d531ee054cc4580fb0c8e0f040d3803105e61b4cb5580e280930004c7b815307422f3a022c05b003d00ee07a8b488007000447c803b0006345c1c58b68800700ec001801b16d100ee01d80030002045400d83bd26920572001c001022a63540a998f7311603ec323893b013e0f040bf81a700da00e417980032d02038a01dc00111f200ec00d819e8077012435486ab0d461a7434c80d700021de4c6a815331ee161404f80570d0e1bc4022983900762d8408480c280770ecc092809d0076289c63183c7237100eead1803b0592014c620405796c6385c06e8d948093000402f8057016a0e2402440578002017cc6a8585024a63dc0a980490766035c3a392b71242247c46288b5114e015c343811280af015c1c480be80af1cb43a3876906c6019c03d89d30646027402b89c680cf3844a008d5e80bf012402ac38700bd01260248055000223e202ac01b1619012606b800131aa054cc7b8585176633440928d0d008a344416d92471a2501165868bb319a202840928d0d07fe00043438071203660e420993d50241010e00a82f301a500e617980e50175007e5968047157900461368ac2800300040d8801f00020044030801b02a62f9a00fc0010362007c00880610195007e00081b10022018400f815307422f9a00fc06100020044021813d01aa28e400f8dd51946031c01c860f0736574c5f3869504c6263c969889d01c2078c0c240438f760004055401f800200440308de6800300043dd864f003e0434021801f0f76000406a801b002e5cfc3ca8651011a01141c583a117750116022801a8087010c03a973e808b444c03582f3057e07a2021c38b003e1eec000864f01aa047c02480170f2a196425c8bbb19d61ebc66c401f8f76000432780d500c2540c34a801f0086263c00d805b1651010e03087bb0002193c00f869501aa28e4021804516ca2dbc5a58b2902762482021c0d5031d000602a87bb01aa0004021950325ca006cbbd40558166000602187bb01aa28e40008747129201545dc8067172e612c48f8077174e125cb7d83090ca219bc44685ff019a539a03bc7470002010c3dd805500ce2e5cc25891f114e0d9403b8beb173a2f8203bc26d1771019e28c8bb880ab1eec000804301aa28e44a487470ef20ecc1c38ba7060e005cb9f8795179219bc02a8067021215c460492b680ab005c3ca866f060e0dd451c89490b6e1d1c4b98253256e24842b88871017e0b8404e8aca8087035451c8001008601541d980ea80ab010c1c380b280870354021875f2a064b9400d80548087035451c80010e8e1dcc3bc894913a65e1c3078043002e5cfc3ca8651060e01dc4468015175623a408483c7042e22440608bac8087006c06a8a3900022524bc38a4901de035451c800112921cac34e8747173e0d941e8804281df035451c800101d714944a440e78eb20aac29940018712000206ec2c90139000606e87bb00020e8458940dd81aa01dc068c39b00bd03363ad85f905560632000c3a1000102fe5f981f717e9001e0038b4a8177035400240b980c21ef205ac31931aa161405d40b382a6017a055c0611479028ebe8801480c31d5cbd687b90f6e))) (q (ReplayFast.packedGroup 6 0x3a013c0630ac201aa007c07b001e0ef4006400f8102169c2cd91c100d6003a00fc24514e1005600d82e100d50046136806a801300241d280150746007c0138ac5159a2b444c68010804f4b94004401faf5a002200ad48900130e94000c0810002005400f8181004e010402e803900920024061921304aa021ca1d9471001900263a38009309500e60008015003e060401380410766017497e8009923e229c1c4838700ae002401c89b0804f01041d9805d0062012c02492fd0c06247c4538026809701740208031070e0024183872b07661d6c02692890096543c061806704ae1aac357938f0712082402b92a90d160b3c9d3991509e201145438046809b1d1c4818921305260ac061404b8bfe1d6c01883870012231402680590efa0f4c084804b07ca019ca008105008901362ff804100620e1c00483070e561d1c1d9858f29ae247c48e88a725d61d9c2a8982900ce17ec3118063010a643402340398bfe009e924804a803f007c0008015070e002401389b10019009e020805d00960e1c00482e100b200c401386030092531410f8046804f00c4020804b070e00241708059060e1d743a383b30072291c1b197f5223e030c033820904ae1aac1c4984b0c2e015c49080490d16231494493a7280213e4022401f802a0174020874700020ecc2ff801f00620e1c004830705c2016402580270073240c47d88c52436500497e8da1008a0124a4e8046804f051c39585ff148e1d9c1b18551223e1f742a3401f8bfe005402e80410e8e00041d9801f00be1b8c313861f0c52012435192fd0c2e247c10488a705020024183804100c6447c025816106c61cb4041401f802a0174020874700020ecc006808705c251c402c801f11f6486c4e08da13056010c03f8046803f116c00a8087060e17fc02e80410e8e00e40b28513028e007c0134039810e005418385ff0eba01740208747028e009c0b781c9024d009e04a804b0aa21cb43b34015871a00060138015160a2c540268001073e0034589800909e21acc01c8b0f161205ec1fd86030306060201cd471134a26c2013c015160a016c5898039001a009c061825f05ce56040034039801a020458c8015160a013458392ed161a016c5898b150e52009c061976905c262440c0402781022c6400a8b05009a2c543a387293096079c48e4015802a020458c4015801a009c02a8009060e00545878b0900722c1c026804f28e226c49fe8409281d009e00a8b0f161200e4583882901862c543a3804d0e52009c5868507001a0ed431c839f30960bf41598008802b00e458385c700c22c4c00a827f2f3603544d087ce80c300e4583882901865e1c58a4039962a1d1c02680651626009c01c8b0c802b2c543a3804d004e2c3400a8039160d005699985ff162a1d1c0268729001a06d406180150df2248448f88c5114e1da4140836300120c1c13593fd03c65e0c587402780de2c64030802680df23d4583975703022c54967891f114e224c03a8307009a1ca408283f71612154c5ce8505023a148a032c05500120c1c3398001002e00e458682e103024b3c48f8a65114e2c3c3478b09173a04744154039a88a2c22000c07300aa0024362803900020114025805f001a616401880710f7e019201cc06f00b60e3401c406f871a01540048017060e2c14584942d0c7e244c488890b161e22d444988a724362a8c0c0806f01120d4405180df294e2aea044cb190e8e1a7495b88a70e5201bc16c84e080ab0c6402a404f8d7252740c08d7f009e2c32043c055001102162788160810715441444039b01600e2040c0612a7901ee136800c80f301ac04e85a70f5901de32a86690519015602a839f00990006000813080eb00040414073800226f2035c00101f9019e000832680cb0004180405f800202e202ec001170501660008b6680af0004567405380022d6a026c001162d012e0008b4c809300045bc404780022cf2022c0011655010e0008b7e808300045c3403f8002392a01dc0011a5900e60008cda806300045b8402f8002002413d827929fa029a009c0010b15002e00081ad035607240d3816d0b42169c0098031007240e487b90c921f2036c257852d01721b140054013839205b42d085a70b5247cc017843914d60934009402f8b4e16a42d091f30356436c0d390f523f200bc0d04039835a06ac0e4816d0b42169c018803b007e00e40219032807f00cc2d0816d039216a40d68111008a169c01d81ab007e054408380311e9a0102022c5a1035606b401f816d0392169c01d8043a0e200bc06c4041910e1fb406d84af0112139c7d882970082464c150834522c10106240808f04921b8436d844f013500ce0008032807f40cc25790de8073000406d80391f0100ee0008031240641ac11484af01b600e63f8885d09ca00ce36280b88063052c0c8805c805f00040d681a700c216842d385a901721b140188059005e14a481c90f721ea43e406d84af0892002e0a884e5110e220c40087e9001500c60008033170e0c041cf83a300125ef4026402f835a069c0b685a10b4e16a400d8059032e549c05e802f012e0cf2017c32d205642f485c90bf01b612bc4cd4027826e0212006c001080d001e0008086800b00bc0138020800750c45714001800254f400092cb007e00140188009007200ec00180d7000203441c3800d000e) (q (ReplayFast.packedGroup 5 0xdc400b8015010201ac008875d000615840038035000a07c44e7835b0231001600d833d0fbe091400a806b000e00140118561002e166400984c7009a273407980ad2fde00fc32e8330800b00cc2638a5d001a02c40094003810201ac0a3875d0022005400d830700120cf43ef8245004a238c05e85470a22000c019800d012a07f4002802100c6268422885ab0026006434b80af0205000e04080110006020403581470a8e006c1838009067a1f7c1228371004605840e4844f002e002c02a802f0039002e0a38547048a02040b08063084a10840e4807b11c6144405e801507f200a4007800b00e616acbe082872ab6004a007c00b0079002600d8307002e0054040806b00221d740a3800f0012009405e9557058a0254036802d2fea017402d806f07265fba004c00f010201ac3ae81470012006c183807d02d65aac32a865d02560074015801f007200dc16f8023004e00f42cc8390803f0204035875d00fa197432a96ab0ac2003c0a3801b000e00d41c881b901da017a007c08100d61d740a380090022006c183800d02ee003c13582af06e2195433480bd00ee0a4c0798760801f00cc040806b0eba051c004801b060e007c01c97f507f20b240f080952d5612ec28f40098a8e0cfc2a74003809e0032000c00104da00240298009002a016403a80410b1e020c1848079008600c4025800f01865374032806702e601242328002801f01d400483bd002a016428480410b1e1d3c1da8045008e00ec0b9800e808b0ef404280d5237d010e03a80830012005402c80410b1e1d3c184807f00ae01e42db867d010e011c021808500e2014406a8061018601a40224087801201fc02b867d0b6e01d4020858f0e9e11ac96783ad123a030c97592f529b902161de800900ea010403c8043238a014412e4083801201fc068805680eb01e403a800080ff4b94000407980020ef403c830f000101e6000803328ce501403c407b82da064200ac08129120052037c07b2e320244037407b812612fcb8c4015802a0002016c085005901e6362812280eb57b401640738a2e00b2038c24b005901be1ec802c80cf0c540164065a27600b2030d7e90059008e011802c80bf552c016405d8dbe00b202dc6d90059015635a802c809f1a2c016404d8d1200b2025c6850059010e278802c807f1bc4016403d8dd600b201dc591115500e6008803c803b0f1c00e401f82d2007a017c147016d00b6004802d04da00ec1c58042805b00b4040803e805b1e5c0358042803b020400d806b060e4c44016924f260e001c064821b003a238a007d487005d001e0078039039200d400340398ac201e4000400fa5ca) (ReplayFast.packedGroup 0 0x2006c18380090fbe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41800 : (runProg 6 (evenMask 217) (s41800,get4 s41800 0) p41800).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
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
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6627 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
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
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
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
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h46 h64 h78 h79 h91 h96 h106 h111 h112 h124
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s41800 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3425,(R Z6792 u64 64),(R u1 Z4 1)⟩,⟨Z913,Z4506,(R Z7842 u64 64),Z913⟩,⟨Z1734,Z5183,Z1734,Z1734⟩,⟨Z2667,Z5809,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z181 1),Z3686,Z7056,(R u1 Z181 1)⟩,⟨Z1103,Z4694,Z1103,Z1103⟩,⟨Z1924,Z5309,Z1924,Z1924⟩,⟨(R u53 Z2762 53),Z6058,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3861,Z7425,(R u1 Z389 1)⟩,⟨(R u57 Z1253 57),(R Z4797 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2079,Z5553,Z2079,Z2079⟩,⟨(R u57 Z2926 57),Z6318,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4178 u124 124),(R Z7666 u64 64),(R u79 Z638 79)⟩,⟨(R Z1496 u94 94),(R Z4900 u78 78),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2347 u111 111),(R Z5715 u106 106),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3158,(R Z6620 u111 111),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3495,(R (R Z6878 u46 46) u111 111),(R u65 Z26 65)⟩,⟨(R u91 Z961 91),Z4548,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1796,Z5227,Z1796,Z1796⟩,⟨Z2696,Z5833,Z2696,Z2696⟩⟩,⟨⟨Z248,Z3726,Z7112,Z248⟩,⟨Z1135,Z4720,Z1135,Z1135⟩,⟨Z1974,(R (R Z5379 u106 106) u124 124),Z1974,Z1974⟩,⟨(R u53 Z2810 53),Z6122,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z459,Z3884,(R Z7458 u111 111),Z459⟩,⟨Z1296,(R Z4841 u78 78),Z1296,Z1296⟩,⟨(R Z2159 u46 46),Z5576,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2943 121),Z6378,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u30 Z669 30),(R Z4243 u124 124),Z7703,(R u30 Z669 30)⟩,⟨(R u32 (R u30 Z1514 30) 32),Z5077,(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,⟨(R u112 Z2496 112),Z5741,(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨(R Z3234 u64 64),(R Z6670 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3559,Z6953,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4586 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1828 4),Z5260,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2727 53),(R Z5866 u124 124),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3776,(R Z7168 u46 46),(R Z303 u15 15)⟩,⟨Z1175,(R (R Z4758 u78 78) u106 106),Z1175,Z1175⟩,⟨Z2009,Z5413,Z2009,Z2009⟩,⟨(R u117 Z2848 117),Z6182,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R (R Z4012 u78 78) u106 106),(R (R Z7487 u64 64) u111 111),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u91 Z1368 91),(R (R Z4859 u78 78) u106 106),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2230,Z5661,Z2230,Z2230⟩,⟨(R u121 Z2981 121),(R Z6446 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4303 u124 124),(R (R Z7793 u46 46) u64 64),(R (R u79 Z757 79) u111 111)⟩,⟨(R u79 Z1593 79),Z5127,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5760 u106 106),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3318,Z6716,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3633,(R Z7015 u64 64),(R u68 Z161 68)⟩,⟨(R u117 Z1056 117),Z4620,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1864 68),Z5286,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2745 117),Z5994,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3808,(R (R Z7289 u46 46) u64 64),(R u4 Z347 4)⟩,⟨Z1205,(R Z4778 u78 78),Z1205,Z1205⟩,⟨Z2053,Z5533,Z2053,Z2053⟩,⟨Z2900,Z6258,Z2900,Z2900⟩⟩,⟨⟨(R u68 Z577 68),Z4124,(R (R Z7627 u46 46) u111 111),(R u68 Z577 68)⟩,⟨(R u91 Z1393 91),(R Z4878 u78 78),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u112 Z2273 112),(R Z5684 u124 124),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3061,(R Z6518 u46 46),Z3061,Z3061⟩⟩,⟨⟨Z859,Z4408,Z7818,Z859⟩,⟨(R u32 Z1623 32),(R Z5153 u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2611,(R Z5784 u106 106),Z2611,Z2611⟩,⟨Z3359,Z6749,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3441,Z6823,(R u1 Z11 1)⟩,⟨Z917,Z4518,(R (R Z7847 u64 64) u111 111),Z917⟩,⟨Z1750,Z5188,Z1750,Z1750⟩,⟨Z2672,Z5813,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z206 65),Z3692,Z7071,(R u65 Z206 65)⟩,⟨Z1118,(R Z4700 u124 124),Z1118,Z1118⟩,⟨(R Z1948 u46 46),Z5329,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2782 117),Z6078,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u1 Z404 1),Z3868,(R Z7430 u46 46),(R u1 Z404 1)⟩,⟨(R u121 Z1268 121),(R (R Z4816 u78 78) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2095 57),Z5557,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2930 121),Z6330,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z644,Z4190,(R Z7674 u46 46),Z644⟩,⟨(R u32 (R u30 Z1502 30) 32),Z5059,(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨(R u112 Z2388 112),Z5720,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3198,Z6630,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3501,(R Z6883 u64 64),(R u65 Z30 65)⟩,⟨(R u4 Z976 4),Z4552,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1803,(R Z5232 u124 124),Z1803,Z1803⟩,⟨Z2705,Z5853,Z2705,Z2705⟩⟩,⟨⟨Z254,Z3733,Z7139,Z254⟩,⟨Z1151,(R Z4724 u124 124),Z1151,Z1151⟩,⟨Z1982,Z5391,Z1982,Z1982⟩,⟨(R u53 Z2820 53),Z6146,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z487 u78 78),(R Z3980 u78 78),Z7466,(R Z487 u78 78)⟩,⟨(R u30 Z1305 30),(R (R Z4846 u78 78) u124 124),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2189,Z5580,Z2189,Z2189⟩,⟨(R u57 Z2947 57),(R Z6386 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u79 Z736 79),Z4258,(R Z7719 u46 46),(R u79 Z736 79)⟩,⟨(R u30 Z1518 30),Z5087,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u112 Z2500 112),Z5745,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3246,Z6684,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3587,Z6976,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1013 68),Z4592,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1836 4),Z5266,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2732 53),(R Z5870 u124 124),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u79 Z321 79),Z3784,(R Z7184 u46 46),(R u79 Z321 79)⟩,⟨Z1179,(R Z4763 u78 78),Z1179,Z1179⟩,⟨(R Z2024 u111 111),Z5417,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2866,Z6210,Z2866,Z2866⟩⟩,⟨⟨Z546,(R Z4026 u78 78),(R Z7511 u64 64),Z546⟩,⟨(R u91 Z1374 91),(R (R Z4864 u78 78) u106 106),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2238 u111 111),(R Z5668 u106 106),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z3001 57),Z6470,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z4376,Z7797,(R u112 (R u79 Z793 79) 112)⟩,⟨(R u91 Z1597 91),Z5134,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2576,(R Z5766 u106 106),Z2576,Z2576⟩,⟨Z3327,(R Z6728 u111 111),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3641,(R Z7026 u64 64),(R u68 Z165 68)⟩,⟨(R u117 Z1064 117),(R Z4638 u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1879 53),Z5290,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2750 117),Z6010,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3828,Z7302,(R u68 Z361 68)⟩,⟨Z1215,(R Z4782 u78 78),Z1215,Z1215⟩,⟨(R u112 Z2058 112),Z5538,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2905,Z6274,Z2905,Z2905⟩⟩,⟨⟨(R u68 Z586 68),Z4144,Z7641,(R u68 Z586 68)⟩,⟨(R u32 Z1412 32),(R Z4882 u78 78),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2310,(R Z5695 u124 124),Z2310,Z2310⟩,⟨(R Z3074 u64 64),Z6570,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z882,Z4414,(R Z7824 u111 111),Z882⟩,⟨Z1680,Z5157,Z1680,Z1680⟩,⟨Z2635,(R Z5788 u106 106),Z2635,Z2635⟩,⟨Z3382,Z6773,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3471,Z6850,(R u1 Z17 1)⟩,⟨(R Z942 u27 27),Z4530,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1763 u106 106),Z5192,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2678,Z5824,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z213 65),Z3708,(R Z7078 u46 46),(R u65 Z213 65)⟩,⟨(R Z1126 u94 94),Z4704,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1961,Z5334,Z1961,Z1961⟩,⟨(R u117 Z2786 117),Z6094,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3876,Z7438,(R u65 Z422 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4821 u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 Z2123 121),Z5562,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2934 121),Z6342,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z654,Z4206,(R Z7681 u64 64),Z654⟩,⟨(R u30 Z1506 30),Z5064,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2415,Z5724,Z2415,Z2415⟩,⟨(R Z3207 u94 94),Z6646,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3521,Z6904,(R u65 Z34 65)⟩,⟨(R u4 Z984 4),(R Z4570 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1814,(R Z5248 u106 106),Z1814,Z1814⟩,⟨(R Z2716 u124 124),Z5858,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨Z270,Z3739,Z7150,Z270⟩,⟨Z1155,Z4730,Z1155,Z1155⟩,⟨Z1992,Z5404,Z1992,Z1992⟩,⟨(R u117 Z2834 117),(R Z6158 u111 111),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z3988 u78 78),(R Z7476 u111 111),(R (R Z492 u78 78) u106 106)⟩,⟨Z1330,(R Z4850 u78 78),Z1330,Z1330⟩,⟨Z2207,(R Z5584 u124 124),Z2207,Z2207⟩,⟨(R u57 Z2951 57),Z6406,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4275 u106 106),(R (R Z7731 u64 64) u111 111),(R u79 Z743 79)⟩,⟨(R u32 Z1555 32),Z5106,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u112 (R Z2504 u111 111) 112),Z5749,(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨(R Z3261 u111 111),(R (R Z6692 u46 46) u111 111),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3613,(R Z6991 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1027 53),Z4604,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1851 68),(R Z5275 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2737 117),Z5958,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z330,Z3791,Z7197,Z330⟩,⟨(R u32 Z1184 32),(R Z4767 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2028 u111 111),Z5524,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R Z2883 u64 64),(R Z6222 u111 111),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4036 u78 78),(R Z7538 u64 64),(R u4 Z555 4)⟩,⟨(R u91 Z1381 91),(R Z4868 u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2242,Z5674,Z2242,Z2242⟩,⟨(R u57 Z3013 57),(R Z6478 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4382 u106 106),Z7806,(R u1 Z819 1)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R Z5138 u106 106),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2600,(R (R Z5776 u106 106) u124 124),Z2600,Z2600⟩,⟨Z3337,Z6739,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3649,(R (R Z7031 u46 46) u111 111),(R u68 Z169 68)⟩,⟨Z1070,Z4674,Z1070,Z1070⟩,⟨(R u117 Z1903 117),Z5301,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2754 53),(R Z6026 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3833,(R Z7349 u46 46),(R u68 Z371 68)⟩,⟨(R Z1229 u96 96),(R Z4788 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u112 Z2064 112),(R Z5542 u106 106),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2909,(R Z6284 u111 111),Z2909,Z2909⟩⟩,⟨⟨(R u68 Z592 68),(R Z4151 u106 106),(R Z7656 u46 46),(R u68 Z592 68)⟩,⟨(R u91 Z1423 91),(R Z4892 u78 78),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2320 u46 46),Z5701,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6594,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z890,Z4420,(R (R Z7831 u64 64) u111 111),Z890⟩,⟨(R u65 Z1698 65),Z5164,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2647,Z5794,Z2647,Z2647⟩,⟨Z3390,Z6781,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,(R Z6860 u111 111),(R u65 Z22 65)⟩,⟨(R u91 Z952 91),(R Z4541 u124 124),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1787,Z5223,Z1787,Z1787⟩,⟨Z2683,(R Z5829 u124 124),Z2683,Z2683⟩⟩,⟨⟨Z225,Z3716,Z7087,Z225⟩,⟨Z1130,(R Z4710 u124 124),Z1130,Z1130⟩,⟨Z1968,Z5339,Z1968,Z1968⟩,⟨Z2806,Z6106,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z431 65),Z3880,(R Z7443 u64 64),(R u65 Z431 65)⟩,⟨Z1288,(R Z4825 u78 78),Z1288,Z1288⟩,⟨(R Z2131 u106 106),Z5572,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2938 121),Z6358,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u30 Z660 30),Z4218,(R (R Z7686 u64 64) u111 111),(R u30 Z660 30)⟩,⟨(R u30 Z1510 30),(R Z5070 u124 124),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u112 Z2492 112),Z5731,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3230,(R Z6658 u46 46),Z3230,Z3230⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3540,(R Z6928 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z4579 u106 106) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1818,(R Z5255 u124 124),Z1818,Z1818⟩,⟨(R u53 Z2722 53),Z5862,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z280 u78 78),Z3756,(R Z7159 u46 46),(R Z280 u78 78)⟩,⟨Z1162,(R Z4752 u78 78),Z1162,Z1162⟩,⟨Z2001,(R Z5409 u124 124),Z2001,Z2001⟩,⟨(R u117 Z2844 117),Z6172,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4004 u78 78),(R Z7482 u64 64),(R (R Z518 u15 15) u27 27)⟩,⟨(R Z1337 u94 94),(R Z4855 u78 78),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2215,Z5657,Z2215,Z2215⟩,⟨(R u57 Z2955 57),Z6430,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),Z4291,(R Z7775 u64 64),(R (R u79 Z753 79) u111 111)⟩,⟨(R (R Z1579 u15 15) u27 27),Z5111,(R (R Z1579 u15 15) u27 27),(R (R Z1579 u15 15) u27 27)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5756 u106 106),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R u112 Z3298 112),(R Z6702 u111 111),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3619,(R Z7008 u64 64),(R u4 Z154 4)⟩,⟨(R u53 Z1039 53),(R Z4612 u124 124),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u68 Z1859 68),Z5281,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2741 117),Z5974,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3801,(R Z7275 u111 111),(R u4 Z340 4)⟩,⟨Z1192,(R Z4773 u78 78),Z1192,Z1192⟩,⟨Z2040,(R Z5529 u124 124),Z2040,Z2040⟩,⟨Z2893,Z6238,Z2893,Z2893⟩⟩,⟨⟨(R u4 Z563 4),(R Z4044 u78 78),(R Z7577 u64 64),(R u4 Z563 4)⟩,⟨(R u91 Z1389 91),(R (R Z4873 u78 78) u124 124),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2258,Z5678,Z2258,Z2258⟩,⟨(R u121 Z3039 121),Z6502,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4398,(R (R Z7812 u46 46) u111 111),(R u65 Z840 65)⟩,⟨(R u32 Z1614 32),Z5146,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2607,(R (R Z5780 u106 106) u124 124),Z2607,Z2607⟩,⟨Z3352,(R Z6745 u111 111),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3675,Z7042,(R u68 Z173 68)⟩,⟨Z1082,(R Z4683 u124 124),Z1082,Z1082⟩,⟨(R u117 Z1911 117),Z5305,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2758 53),Z6042,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3854,(R (R Z7392 u46 46) u111 111),(R u68 Z378 68)⟩,⟨(R Z1233 u96 96),(R Z4793 u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u112 Z2070 112),(R (R Z5548 u106 106) u124 124),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z2917 57),Z6298,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z609,Z4166,Z7660,Z609⟩,⟨(R u30 Z1453 30),(R Z4896 u78 78),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R Z2342 u111 111),(R Z5705 u124 124),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6610,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z901,Z4482,(R (R Z7837 u46 46) u111 111),Z901⟩,⟨Z1714,Z5171,Z1714,Z1714⟩,⟨Z2661,(R Z5804 u124 124),Z2661,Z2661⟩,⟨Z3417,Z6788,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3427,Z6818,(R u1 Z5 1)⟩,⟨Z914,Z4508,(R (R Z7843 u46 46) u111 111),Z914⟩,⟨Z1735,Z5185,Z1735,Z1735⟩,⟨Z2668,Z5810,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z186 1),Z3689,(R Z7064 u46 46),(R u1 Z186 1)⟩,⟨Z1105,(R Z4697 u124 124),Z1105,Z1105⟩,⟨Z1937,(R Z5310 u124 124),Z1937,Z1937⟩,⟨(R u53 Z2763 53),Z6070,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3862,Z7426,(R u1 Z392 1)⟩,⟨(R u57 Z1254 57),(R Z4798 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2083,Z5554,Z2083,Z2083⟩,⟨(R u57 Z2927 57),Z6322,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z639 79),Z4182,(R Z7670 u111 111),(R u79 Z639 79)⟩,⟨(R Z1498 u94 94),(R (R Z4901 u78 78) u124 124),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u112 Z2376 112),(R Z5716 u106 106),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6622,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3496,(R Z6879 u46 46),(R u65 Z27 65)⟩,⟨Z966,Z4549,Z966,Z966⟩,⟨Z1797,Z5229,Z1797,Z1797⟩,⟨Z2698,Z5834,Z2698,Z2698⟩⟩,⟨⟨Z249,Z3727,(R Z7117 u64 64),Z249⟩,⟨Z1137,(R Z4721 u124 124),Z1137,Z1137⟩,⟨Z1975,(R Z5381 u106 106),Z1975,Z1975⟩,⟨(R u53 Z2817 53),Z6126,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z461,Z3885,(R Z7460 u64 64),Z461⟩,⟨(R u30 Z1299 30),(R Z4843 u78 78),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2160,Z5577,Z2160,Z2160⟩,⟨(R u121 Z2944 121),Z6379,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z732 79),Z4246,(R Z7704 u64 64),(R u79 Z732 79)⟩,⟨(R u32 (R u30 Z1515 30) 32),Z5080,(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨(R u112 Z2497 112),Z5742,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨(R Z3235 u64 64),(R Z6674 u46 46),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3560,(R Z6958 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4587 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1831 4),Z5262,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2728 53),(R Z5867 u124 124),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z306 u15 15),Z3778,(R (R Z7169 u46 46) u64 64),(R Z306 u15 15)⟩,⟨Z1176,(R Z4759 u78 78),Z1176,Z1176⟩,⟨Z2010,Z5414,Z2010,Z2010⟩,⟨Z2857,Z6202,Z2857,Z2857⟩⟩,⟨⟨(R u79 Z532 79),(R Z4016 u78 78),(R Z7488 u64 64),(R u79 Z532 79)⟩,⟨(R u91 Z1370 91),(R (R Z4860 u78 78) u106 106),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2235,(R Z5663 u106 106),Z2235,Z2235⟩,⟨(R (R Z2998 u106 106) u124 124),Z6450,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z758,Z4306,(R Z7794 u111 111),Z758⟩,⟨Z1594,(R Z5128 u106 106),Z1594,Z1594⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5762 u106 106),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3319,Z6722,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3635,(R Z7018 u46 46),(R u68 Z162 68)⟩,⟨(R u117 Z1058 117),Z4626,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1865,Z5287,Z1865,Z1865⟩,⟨(R u117 Z2747 117),Z5998,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3823,Z7295,(R u4 Z351 4)⟩,⟨Z1209,(R Z4779 u78 78),Z1209,Z1209⟩,⟨(R Z2054 u48 48),Z5534,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z2902,Z6262,Z2902,Z2902⟩⟩,⟨⟨(R u68 Z580 68),Z4126,Z7637,(R u68 Z580 68)⟩,⟨Z1394,(R Z4879 u78 78),Z1394,Z1394⟩,⟨(R u112 Z2275 112),Z5685,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3062,Z6526,Z3062,Z3062⟩⟩,⟨⟨Z864,(R Z4410 u124 124),(R Z7819 u46 46),Z864⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R Z5154 u106 106) u124 124),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2613,(R Z5785 u106 106),Z2613,Z2613⟩,⟨Z3373,Z6764,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3443,(R Z6825 u46 46),(R u1 Z12 1)⟩,⟨(R Z938 u27 27),Z4520,(R (R (R Z7850 u46 46) u64 64) u111 111),(R Z938 u27 27)⟩,⟨(R Z1760 u106 106),Z5189,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2673,(R Z5814 u124 124),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z207 65),Z3694,Z7073,(R u65 Z207 65)⟩,⟨(R Z1123 u94 94),Z4701,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z1949 u46 46),(R Z5330 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2783 117),Z6082,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3873,(R Z7431 u111 111),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),(R Z4817 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2100 57),Z5558,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2931 121),(R Z6334 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z645,Z4198,(R Z7675 u111 111),Z645⟩,⟨(R u32 (R u30 Z1503 30) 32),Z5061,(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,⟨(R (R Z2399 u78 78) u106 106),Z5721,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3201,Z6634,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3503,(R Z6897 u46 46),(R u65 Z31 65)⟩,⟨(R u4 Z978 4),(R Z4554 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1805,Z5233,Z1805,Z1805⟩,⟨(R Z2713 u124 124),(R Z5854 u124 124),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨Z257,Z3735,(R Z7142 u111 111),Z257⟩,⟨Z1152,(R Z4726 u124 124),Z1152,Z1152⟩,⟨Z1984,(R Z5394 u124 124),Z1984,Z1984⟩,⟨(R u53 Z2821 53),Z6150,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z3982 u78 78),(R Z7467 u64 64),(R (R Z488 u78 78) u106 106)⟩,⟨Z1316,(R Z4847 u78 78),Z1316,Z1316⟩,⟨Z2194,(R Z5581 u124 124),Z2194,Z2194⟩,⟨(R u57 Z2948 57),Z6394,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u79 Z737 79),Z4266,(R Z7723 u46 46),(R u79 Z737 79)⟩,⟨(R u30 Z1519 30),Z5103,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u112 (R Z2501 u111 111) 112),Z5746,(R u112 (R Z2501 u111 111) 112),(R u112 (R Z2501 u111 111) 112)⟩,⟨(R Z3258 u111 111),(R Z6685 u64 64),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3589,(R Z6979 u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1015 68),Z4598,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1837 4),(R Z5271 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2734 53),Z5871,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u79 Z322 79),Z3786,Z7190,(R u79 Z322 79)⟩,⟨Z1180,(R Z4764 u78 78),Z1180,Z1180⟩,⟨(R Z2025 u111 111),Z5521,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2878,Z6212,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z548 4),(R Z4028 u78 78),(R Z7521 u64 64),(R u4 Z548 4)⟩,⟨(R u91 Z1375 91),(R (R (R Z4865 u78 78) u106 106) u124 124),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2239,(R (R Z5669 u106 106) u124 124),Z2239,Z2239⟩,⟨(R u57 Z3002 57),Z6472,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z811,Z4378,(R Z7800 u111 111),Z811⟩,⟨(R u91 (R u79 Z1598 79) 91),(R Z5135 u124 124),(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨Z2581,(R Z5767 u106 106),Z2581,Z2581⟩,⟨Z3331,Z6732,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3642,(R Z7027 u46 46),(R u68 Z166 68)⟩,⟨(R u117 Z1065 117),Z4642,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1885 53),Z5291,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2751 117),(R Z6014 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3829,(R Z7303 u46 46),(R u68 Z365 68)⟩,⟨Z1218,(R Z4783 u78 78),Z1218,Z1218⟩,⟨Z2059,(R Z5539 u124 124),Z2059,Z2059⟩,⟨Z2906,(R Z6278 u46 46),Z2906,Z2906⟩⟩,⟨⟨(R u68 Z587 68),Z4146,(R Z7642 u64 64),(R u68 Z587 68)⟩,⟨(R u32 Z1413 32),(R Z4889 u78 78),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2316 u46 46),Z5698,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3075 u64 64),Z6578,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z885,Z4415,(R (R Z7827 u46 46) u111 111),Z885⟩,⟨(R u65 Z1689 65),Z5161,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2636,Z5791,Z2636,Z2636⟩,⟨Z3384,Z6774,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3472,(R Z6853 u111 111),(R u1 Z18 1)⟩,⟨(R u91 Z945 91),Z4534,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R Z1764 u106 106),Z5194,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2679,(R Z5825 u124 124),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z214 65),Z3710,(R Z7079 u111 111),(R u65 Z214 65)⟩,⟨(R Z1127 u94 94),Z4705,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1963,Z5335,Z1963,Z1963⟩,⟨(R u117 Z2787 117),(R Z6098 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3877,Z7439,(R u65 Z424 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4822 u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 Z2125 121),(R Z5563 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2935 121),(R Z6346 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u30 Z655 30),Z4210,(R (R Z7682 u46 46) u111 111),(R u30 Z655 30)⟩,⟨(R u30 Z1507 30),Z5065,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2418,Z5727,Z2418,Z2418⟩,⟨(R Z3208 u94 94),(R Z6650 u64 64),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3531,(R Z6913 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z986 4),(R Z4574 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1815,Z5249,Z1815,Z1815⟩,⟨(R Z2717 u124 124),Z5859,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R Z275 u78 78),Z3741,(R Z7151 u64 64),(R Z275 u78 78)⟩,⟨Z1158,Z4731,Z1158,Z1158⟩,⟨Z1995,(R Z5405 u124 124),Z1995,Z1995⟩,⟨(R u117 Z2835 117),Z6162,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z493,(R Z3994 u78 78),Z7477,Z493⟩,⟨Z1334,(R Z4851 u78 78),Z1334,Z1334⟩,⟨Z2210,(R Z5585 u124 124),Z2210,Z2210⟩,⟨(R u57 Z2952 57),Z6418,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u79 Z745 79),Z4278,Z7771,(R u79 Z745 79)⟩,⟨(R u32 Z1557 32),Z5107,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u112 (R Z2505 u111 111) 112),(R Z5750 u124 124),(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,⟨(R Z3263 u111 111),(R Z6694 u46 46),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3614,Z7001,(R u4 Z144 4)⟩,⟨(R u53 Z1032 53),Z4606,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1853 68),(R Z5276 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2738 117),Z5962,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z334,Z3794,Z7200,Z334⟩,⟨Z1186,(R Z4768 u78 78),Z1186,Z1186⟩,⟨(R Z2029 u111 111),Z5526,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2884 u64 64),Z6226,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4038 u78 78) u124 124),(R Z7542 u46 46),(R u4 Z557 4)⟩,⟨(R u91 Z1384 91),(R Z4870 u78 78),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2245,Z5675,Z2245,Z2245⟩,⟨(R u121 Z3036 121),Z6486,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u1 Z825 1),(R Z4384 u106 106),(R Z7807 u64 64),(R u1 Z825 1)⟩,⟨(R u32 (R u30 Z1609 30) 32),Z5139,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2601,(R Z5777 u106 106),Z2601,Z2601⟩,⟨Z3339,Z6740,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3651,(R (R Z7035 u64 64) u111 111),(R u68 Z170 68)⟩,⟨Z1076,Z4676,Z1076,Z1076⟩,⟨(R u117 Z1905 117),Z5302,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2755 53),Z6030,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3835,(R Z7373 u46 46),(R u68 Z372 68)⟩,⟨(R Z1230 u96 96),(R (R Z4789 u78 78) u106 106),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u112 Z2065 112),(R Z5543 u106 106),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2910,Z6286,Z2910,Z2910⟩⟩,⟨⟨Z599,Z4154,(R Z7657 u111 111),Z599⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z4893 u78 78),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2321,(R Z5702 u124 124),Z2321,Z2321⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6598 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z895,Z4470,(R Z7833 u46 46),Z895⟩,⟨(R u65 Z1700 65),Z5168,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,Z5795,Z2649,Z2649⟩,⟨Z3412,Z6782,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,(R Z6862 u64 64),(R u65 Z23 65)⟩,⟨(R u91 Z954 91),(R Z4542 u124 124),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1788,Z5224,Z1788,Z1788⟩,⟨Z2684,Z5830,Z2684,Z2684⟩⟩,⟨⟨Z228,Z3719,Z7107,Z228⟩,⟨Z1131,(R Z4712 u124 124),Z1131,Z1131⟩,⟨Z1971,Z5371,Z1971,Z1971⟩,⟨(R u53 Z2807 53),Z6110,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z436,Z3881,Z7455,Z436⟩,⟨Z1290,(R Z4838 u78 78),Z1290,Z1290⟩,⟨Z2138,Z5573,Z2138,Z2138⟩,⟨(R u121 Z2939 121),Z6370,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z663,Z4234,(R Z7687 u64 64),Z663⟩,⟨(R u32 (R u30 Z1511 30) 32),Z5071,(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨(R u112 Z2493 112),Z5738,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3231,(R Z6662 u111 111),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3550,Z6934,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z999 68),(R Z4582 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1822 4),Z5256,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2724 53),(R Z5863 u124 124),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z281,Z3757,(R Z7160 u111 111),Z281⟩,⟨Z1163,(R Z4754 u78 78),Z1163,Z1163⟩,⟨Z2003,Z5410,Z2003,Z2003⟩,⟨(R u117 Z2845 117),Z6174,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z523,(R Z4006 u78 78),(R (R Z7483 u46 46) u111 111),Z523⟩,⟨Z1338,(R (R Z4856 u78 78) u124 124),Z1338,Z1338⟩,⟨Z2217,Z5658,Z2217,Z2217⟩,⟨(R u57 Z2956 57),Z6432,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),Z4294,(R Z7783 u46 46),(R (R u79 Z754 79) u111 111)⟩,⟨(R u91 Z1590 91),(R Z5112 u124 124),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5757 u106 106),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R u112 Z3304 112),(R (R Z6705 u64 64) u111 111),(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3620,Z7009,(R u4 Z155 4)⟩,⟨(R u53 Z1041 53),Z4614,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1860 68),(R Z5282 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2742 117),Z5978,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3803,(R Z7279 u46 46),(R u4 Z341 4)⟩,⟨(R u32 Z1197 32),(R (R Z4774 u78 78) u106 106),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2046,Z5530,Z2046,Z2046⟩,⟨Z2894,Z6242,Z2894,Z2894⟩⟩,⟨⟨(R u4 Z564 4),(R Z4046 u78 78),Z7586,(R u4 Z564 4)⟩,⟨(R u91 Z1390 91),(R Z4874 u78 78),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2264 u48 48),Z5679,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6506,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4402,(R (R Z7814 u46 46) u64 64),(R u65 Z843 65)⟩,⟨(R u32 (R u30 Z1617 30) 32),Z5147,(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2608,(R Z5781 u106 106),Z2608,Z2608⟩,⟨Z3353,Z6746,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3677,Z7048,(R u68 Z174 68)⟩,⟨Z1088,Z4686,Z1088,Z1088⟩,⟨(R u117 Z1913 117),Z5306,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2759 53),Z6046,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3858,(R (R Z7394 u46 46) u64 64),(R u68 Z379 68)⟩,⟨(R Z1234 u96 96),(R Z4794 u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u112 Z2071 112),(R Z5549 u106 106),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z2920 57),Z6302,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z619,Z4170,Z7661,Z619⟩,⟨Z1464,(R Z4897 u78 78),Z1464,Z1464⟩,⟨(R Z2344 u111 111),Z5707,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6612,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z905,Z4498,(R Z7838 u46 46),Z905⟩,⟨Z1720,Z5179,Z1720,Z1720⟩,⟨Z2663,Z5805,Z2663,Z2663⟩,⟨Z3420,(R Z6789 u46 46),Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3428,Z6820,(R u1 Z8 1)⟩,⟨Z915,Z4510,(R Z7844 u46 46),Z915⟩,⟨Z1736,Z5186,Z1736,Z1736⟩,⟨Z2670,(R Z5811 u124 124),Z2670,Z2670⟩⟩,⟨⟨(R u1 Z192 1),Z3690,(R Z7067 u64 64),(R u1 Z192 1)⟩,⟨Z1108,(R Z4698 u124 124),Z1108,Z1108⟩,⟨(R Z1945 u46 46),Z5312,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2780 117),Z6074,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3863,Z7428,(R u1 Z395 1)⟩,⟨(R Z1256 u27 27),(R Z4814 u78 78),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R u57 Z2086 57),Z5555,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2928 57),Z6326,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z640 79),Z4184,(R Z7672 u64 64),(R u79 Z640 79)⟩,⟨Z1499,(R (R Z4902 u78 78) u124 124),Z1499,Z1499⟩,⟨(R u112 Z2377 112),Z5717,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3195,(R Z6626 u64 64),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3498,(R (R Z6880 u46 46) u64 64),(R u65 Z28 65)⟩,⟨Z970,Z4550,Z970,Z970⟩,⟨Z1799,Z5230,Z1799,Z1799⟩,⟨Z2699,(R Z5835 u124 124),Z2699,Z2699⟩⟩,⟨⟨Z250,Z3729,(R Z7124 u46 46),Z250⟩,⟨Z1143,(R Z4722 u124 124),Z1143,Z1143⟩,⟨Z1976,Z5388,Z1976,Z1976⟩,⟨(R u53 Z2818 53),Z6138,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z462,Z3886,Z7462,Z462⟩,⟨(R u30 Z1300 30),(R Z4844 u78 78),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R Z2161 u46 46),(R Z5578 u124 124),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2945 121),Z6382,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u79 Z733 79),Z4247,(R Z7708 u46 46),(R u79 Z733 79)⟩,⟨(R u32 (R u30 Z1516 30) 32),Z5082,(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,⟨(R u112 Z2498 112),Z5743,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3237,(R Z6678 u111 111),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3581,(R Z6970 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4588 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1833 4),Z5263,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2729 53),Z5868,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u79 Z315 79),Z3780,(R (R Z7171 u64 64) u111 111),(R u79 Z315 79)⟩,⟨Z1177,(R Z4760 u78 78),Z1177,Z1177⟩,⟨Z2016,(R Z5415 u124 124),Z2016,Z2016⟩,⟨Z2859,Z6204,Z2859,Z2859⟩⟩,⟨⟨(R u91 Z535 91),(R Z4018 u78 78),Z7501,(R u91 Z535 91)⟩,⟨(R u91 Z1372 91),(R (R Z4862 u78 78) u106 106),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2236 u111 111),(R Z5666 u106 106),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z2999,Z6462,Z2999,Z2999⟩⟩,⟨⟨(R (R Z780 u15 15) u48 48),Z4310,(R (R Z7795 u64 64) u111 111),(R (R Z780 u15 15) u48 48)⟩,⟨(R u79 Z1595 79),Z5129,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5763 u106 106),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3321,Z6724,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3637,(R Z7021 u64 64),(R u68 Z163 68)⟩,⟨(R u117 Z1059 117),Z4630,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1871,Z5288,Z1871,Z1871⟩,⟨(R u117 Z2748 117),Z6002,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3826,Z7296,(R u4 Z352 4)⟩,⟨Z1211,(R Z4780 u78 78),Z1211,Z1211⟩,⟨(R Z2055 u48 48),Z5536,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2903,Z6266,Z2903,Z2903⟩⟩,⟨⟨(R u68 Z581 68),Z4134,Z7638,(R u68 Z581 68)⟩,⟨(R u32 Z1407 32),(R (R Z4880 u78 78) u124 124),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R (R Z2292 u106 106) u124 124),Z5693,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3072,(R Z6529 u64 64),Z3072,Z3072⟩⟩,⟨⟨Z871,(R Z4412 u124 124),(R Z7822 u64 64),Z871⟩,⟨Z1659,(R Z5155 u106 106),Z1659,Z1659⟩,⟨Z2623,(R (R Z5786 u106 106) u124 124),Z2623,Z2623⟩,⟨Z3375,Z6767,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3469,Z6827,(R u1 Z14 1)⟩,⟨Z940,Z4522,(R (R Z7851 u46 46) u64 64),Z940⟩,⟨Z1761,(R Z5190 u124 124),Z1761,Z1761⟩,⟨Z2675,Z5816,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z208 65),Z3696,Z7076,(R u65 Z208 65)⟩,⟨(R Z1124 u94 94),Z4702,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z1950 u46 46),Z5331,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2784 117),(R Z6086 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3874,Z7432,(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),(R Z4818 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2102 57),Z5560,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2932 121),(R Z6336 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4199,(R Z7677 u64 64),(R Z650 u78 78)⟩,⟨(R u32 (R u30 Z1504 30) 32),Z5062,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨Z2412,(R Z5722 u124 124),Z2412,Z2412⟩,⟨Z3205,(R Z6638 u46 46),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3505,(R Z6898 u111 111),(R u65 Z32 65)⟩,⟨(R u4 Z980 4),(R Z4558 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1808,Z5234,Z1808,Z1808⟩,⟨(R Z2714 u124 124),Z5855,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨Z258,Z3737,(R Z7144 u64 64),Z258⟩,⟨Z1153,(R Z4727 u124 124),Z1153,Z1153⟩,⟨Z1985,Z5395,Z1985,Z1985⟩,⟨(R u53 Z2822 53),(R Z6154 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z490 u106 106),(R Z3984 u78 78),Z7474,(R Z490 u106 106)⟩,⟨Z1328,(R Z4848 u78 78),Z1328,Z1328⟩,⟨Z2196,Z5582,Z2196,Z2196⟩,⟨(R u57 Z2949 57),(R Z6398 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u79 Z739 79),Z4270,(R Z7726 u64 64),(R u79 Z739 79)⟩,⟨(R u30 Z1520 30),Z5104,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u112 (R Z2502 u111 111) 112),(R Z5747 u124 124),(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,⟨Z3259,(R Z6686 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3596,Z6980,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1016 68),Z4600,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1838 4),(R Z5273 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2735 53),(R Z5872 u124 124),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z323,Z3787,Z7191,Z323⟩,⟨Z1181,(R (R Z4765 u78 78) u124 124),Z1181,Z1181⟩,⟨Z2026,(R Z5522 u106 106),Z2026,Z2026⟩,⟨(R Z2880 u64 64),Z6214,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4032 u78 78),Z7533,(R u4 Z551 4)⟩,⟨(R u91 Z1376 91),(R (R Z4866 u78 78) u106 106),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2240 u111 111),(R Z5670 u106 106),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 Z3010 57),Z6474,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4379,Z7803,(R u1 Z814 1)⟩,⟨(R u79 Z1599 79),Z5136,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2582,(R Z5774 u106 106),Z2582,Z2582⟩,⟨Z3333,Z6733,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3645,(R Z7028 u111 111),(R u68 Z167 68)⟩,⟨(R u117 Z1067 117),Z4646,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1888 53),Z5298,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2752 117),(R Z6018 u111 111),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3830,(R Z7306 u64 64),(R u68 Z366 68)⟩,⟨Z1221,(R Z4785 u78 78),Z1221,Z1221⟩,⟨Z2060,Z5540,Z2060,Z2060⟩,⟨Z2907,(R Z6280 u46 46),Z2907,Z2907⟩⟩,⟨⟨(R u68 Z589 68),Z4148,Z7653,(R u68 Z589 68)⟩,⟨(R Z1418 u27 27),(R Z4890 u78 78),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R Z2318 u46 46),(R Z5699 u124 124),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3077 u64 64),(R Z6586 u46 46),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z887,Z4416,(R Z7828 u46 46),Z887⟩,⟨(R u65 Z1692 65),(R Z5162 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2639,Z5792,Z2639,Z2639⟩,⟨Z3385,(R Z6775 u46 46),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3475,Z6856,(R u65 Z20 65)⟩,⟨(R u91 Z948 91),Z4538,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1765,Z5206,Z1765,Z1765⟩,⟨Z2680,Z5826,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z218 65),Z3712,Z7080,(R u65 Z218 65)⟩,⟨(R Z1128 u94 94),Z4706,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1965,(R Z5337 u124 124),Z1965,Z1965⟩,⟨(R u117 Z2788 117),(R Z6100 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3878,(R Z7440 u46 46),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),(R (R Z4823 u78 78) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2126 121),Z5564,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2936 121),Z6350,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z657,Z4212,(R (R Z7684 u46 46) u64 64),Z657⟩,⟨(R u30 Z1508 30),Z5067,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R (R Z2426 u15 15) u48 48),Z5728,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨(R Z3209 u94 94),Z6654,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3536,(R Z6914 u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z987 4),(R Z4576 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1816,Z5252,Z1816,Z1816⟩,⟨(R Z2718 u124 124),(R Z5860 u124 124),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R Z276 u78 78),Z3750,Z7152,(R Z276 u78 78)⟩,⟨Z1160,Z4732,Z1160,Z1160⟩,⟨Z1998,Z5406,Z1998,Z1998⟩,⟨(R u117 Z2836 117),(R Z6166 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z3995 u78 78),(R Z7480 u111 111),(R (R Z514 u15 15) u27 27)⟩,⟨(R Z1335 u94 94),(R Z4853 u78 78),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2212,Z5586,Z2212,Z2212⟩,⟨(R u57 Z2953 57),Z6422,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u79 Z748 79),Z4282,(R Z7772 u46 46),(R u79 Z748 79)⟩,⟨(R u32 Z1562 32),Z5109,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u112 Z2506 112),(R Z5751 u124 124),(R u112 Z2506 112),(R u112 Z2506 112)⟩,⟨Z3292,(R (R Z6697 u46 46) u64 64),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3616,Z7003,(R u4 Z152 4)⟩,⟨(R u53 Z1036 53),Z4608,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1854 68),Z5277,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2739 117),Z5966,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3799,Z7230,(R u4 Z335 4)⟩,⟨(R u32 Z1190 32),(R Z4770 u78 78),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2030,Z5527,Z2030,Z2030⟩,⟨(R Z2885 u64 64),(R Z6230 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4040 u78 78) u124 124),Z7567,(R u4 Z560 4)⟩,⟨(R u91 Z1387 91),(R Z4871 u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2246,Z5676,Z2246,Z2246⟩,⟨(R u121 Z3037 121),(R Z6490 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u1 Z828 1),Z4386,Z7810,(R u1 Z828 1)⟩,⟨(R u32 Z1611 32),Z5140,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2602,(R Z5778 u106 106),Z2602,Z2602⟩,⟨Z3341,Z6742,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3671,(R Z7036 u64 64),(R u68 Z171 68)⟩,⟨Z1077,Z4678,Z1077,Z1077⟩,⟨(R u117 Z1907 117),Z5303,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2756 53),Z6034,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3837,(R Z7384 u46 46),(R u68 Z373 68)⟩,⟨Z1231,(R Z4790 u78 78),Z1231,Z1231⟩,⟨Z2066,(R Z5546 u106 106),Z2066,Z2066⟩,⟨Z2911,(R Z6290 u64 64),Z2911,Z2911⟩⟩,⟨⟨Z606,Z4156,Z7658,Z606⟩,⟨Z1447,(R Z4894 u78 78),Z1447,Z1447⟩,⟨Z2328,Z5703,Z2328,Z2328⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6602,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z897,Z4478,(R Z7834 u111 111),Z897⟩,⟨Z1706,(R Z5169 u124 124),Z1706,Z1706⟩,⟨Z2658,Z5802,Z2658,Z2658⟩,⟨Z3413,Z6784,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3491,(R Z6875 u111 111),(R u65 Z24 65)⟩,⟨Z956,(R Z4543 u124 124),Z956,Z956⟩,⟨Z1789,(R Z5225 u106 106),Z1789,Z1789⟩,⟨Z2691,Z5831,Z2691,Z2691⟩⟩,⟨⟨Z243,Z3722,Z7109,Z243⟩,⟨Z1132,Z4714,Z1132,Z1132⟩,⟨Z1972,(R Z5373 u106 106),Z1972,Z1972⟩,⟨(R u53 Z2808 53),Z6114,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z440,Z3882,Z7456,Z440⟩,⟨Z1291,(R (R Z4839 u78 78) u106 106),Z1291,Z1291⟩,⟨Z2151,(R Z5574 u124 124),Z2151,Z2151⟩,⟨(R u121 Z2940 121),Z6374,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u30 Z664 30),Z4238,Z7699,(R u30 Z664 30)⟩,⟨(R u32 (R u30 Z1512 30) 32),Z5072,(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,⟨(R u112 Z2494 112),Z5739,(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨(R Z3232 u64 64),(R Z6664 u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3553,Z6940,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4584 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1825 4),Z5257,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2725 53),Z5864,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z291,Z3763,(R Z7163 u46 46),Z291⟩,⟨Z1169,(R Z4756 u78 78),Z1169,Z1169⟩,⟨Z2004,Z5411,Z2004,Z2004⟩,⟨(R u117 Z2846 117),Z6176,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z4008 u78 78),(R Z7484 u46 46),(R u91 (R u79 Z525 79) 91)⟩,⟨(R Z1339 u94 94),(R Z4857 u78 78),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2223,Z5659,Z2223,Z2223⟩,⟨(R u121 Z2977 121),(R Z6434 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),Z4298,(R Z7786 u64 64),(R (R u79 Z755 79) u111 111)⟩,⟨(R u91 (R u79 Z1591 79) 91),Z5113,(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z5758 u106 106) u124 124),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R (R Z3312 u96 96) u124 124),(R (R Z6706 u64 64) u111 111),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3627,Z7010,(R u4 Z158 4)⟩,⟨Z1044,Z4618,Z1044,Z1044⟩,⟨(R u68 Z1862 68),Z5283,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2743 117),Z5982,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3805,(R Z7280 u111 111),(R u4 Z345 4)⟩,⟨(R u32 Z1200 32),(R Z4775 u78 78),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2051 u48 48),Z5531,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨Z2897,Z6246,Z2897,Z2897⟩⟩,⟨⟨(R u4 Z566 4),(R Z4048 u78 78),(R Z7604 u64 64),(R u4 Z566 4)⟩,⟨(R u91 Z1391 91),(R Z4875 u78 78),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2267 u48 48),Z5682,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6510,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4404,(R (R Z7816 u64 64) u111 111),(R u65 Z845 65)⟩,⟨(R u32 (R u30 Z1618 30) 32),(R Z5148 u106 106),(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2609,(R Z5782 u106 106),Z2609,Z2609⟩,⟨Z3355,(R Z6747 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3680,(R Z7049 u46 46),(R u1 Z176 1)⟩,⟨(R u30 Z1093 30),Z4690,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u117 Z1914 117),(R Z5307 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2760 53),Z6050,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z384,Z3859,Z7406,Z384⟩,⟨Z1235,(R Z4795 u78 78),Z1235,Z1235⟩,⟨(R u112 Z2073 112),(R Z5550 u106 106),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2921 57),Z6306,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z620 u15 15),Z4174,(R Z7663 u46 46),(R Z620 u15 15)⟩,⟨Z1473,(R (R Z4898 u78 78) u124 124),Z1473,Z1473⟩,⟨(R Z2345 u111 111),(R Z5708 u106 106),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6614 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z908,(R Z4502 u124 124),(R (R Z7839 u46 46) u64 64),Z908⟩,⟨Z1726,Z5181,Z1726,Z1726⟩,⟨Z2665,Z5807,Z2665,Z2665⟩,⟨Z3422,(R Z6790 u111 111),Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3430,Z6821,(R u1 Z9 1)⟩,⟨Z916,(R Z4514 u106 106),(R (R Z7845 u46 46) u64 64),Z916⟩,⟨Z1738,(R Z5187 u124 124),Z1738,Z1738⟩,⟨Z2671,Z5812,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z202 65),Z3691,Z7070,(R u65 Z202 65)⟩,⟨Z1114,(R Z4699 u124 124),Z1114,Z1114⟩,⟨Z1947,Z5328,Z1947,Z1947⟩,⟨(R u117 Z2781 117),Z6077,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3866,Z7429,(R u1 Z398 1)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4815 u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u57 Z2089 57),(R Z5556 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2929 57),Z6328,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z641 79),Z4186,Z7673,(R u79 Z641 79)⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z4903 u78 78),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨Z2382,Z5719,Z2382,Z2382⟩,⟨Z3196,(R Z6627 u64 64),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3500,(R (R Z6882 u64 64) u111 111),(R u65 Z29 65)⟩,⟨(R u4 Z973 4),Z4551,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1802,Z5231,Z1802,Z1802⟩,⟨Z2704,Z5837,Z2704,Z2704⟩⟩,⟨⟨Z251,Z3732,(R Z7127 u64 64),Z251⟩,⟨Z1146,(R Z4723 u124 124),Z1146,Z1146⟩,⟨Z1977,Z5389,Z1977,Z1977⟩,⟨(R u53 Z2819 53),Z6142,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z464,(R Z3978 u78 78),(R Z7465 u111 111),Z464⟩,⟨Z1302,(R Z4845 u78 78),Z1302,Z1302⟩,⟨(R Z2162 u46 46),Z5579,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z2946,Z6384,Z2946,Z2946⟩⟩,⟨⟨(R u79 Z734 79),Z4248,(R Z7711 u64 64),(R u79 Z734 79)⟩,⟨(R u30 Z1517 30),Z5084,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u112 Z2499 112),(R Z5744 u124 124),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3244,Z6682,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3585,Z6974,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1012 68),Z4590,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1834 4),(R Z5265 u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2731 53),(R Z5869 u124 124),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u79 Z316 79),Z3782,Z7173,(R u79 Z316 79)⟩,⟨Z1178,(R Z4762 u78 78),Z1178,Z1178⟩,⟨Z2022,(R Z5416 u124 124),Z2022,Z2022⟩,⟨Z2865,Z6206,Z2865,Z2865⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),(R Z4020 u78 78),Z7510,(R u91 (R u79 Z538 79) 91)⟩,⟨(R u91 Z1373 91),(R (R Z4863 u78 78) u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2237 u111 111),(R Z5667 u106 106),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z3000 57),Z6469,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u112 (R u79 Z791 79) 112),Z4374,(R Z7796 u64 64),(R u112 (R u79 Z791 79) 112)⟩,⟨(R u91 (R u79 Z1596 79) 91),Z5130,(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨Z2560,(R Z5764 u106 106),Z2560,Z2560⟩,⟨Z3325,Z6725,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3639,(R Z7023 u46 46),(R u68 Z164 68)⟩,⟨(R u117 Z1062 117),Z4634,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1874 53),(R Z5289 u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2749 117),Z6006,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3827,Z7301,(R u4 Z353 4)⟩,⟨Z1212,(R (R Z4781 u78 78) u124 124),Z1212,Z1212⟩,⟨(R Z2056 u48 48),Z5537,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2904,Z6270,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z583 68),Z4142,(R Z7639 u46 46),(R u68 Z583 68)⟩,⟨Z1409,(R Z4881 u78 78),Z1409,Z1409⟩,⟨Z2295,Z5694,Z2295,Z2295⟩,⟨(R Z3073 u64 64),(R Z6530 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z877,Z4413,(R Z7823 u46 46),Z877⟩,⟨(R u1 Z1663 1),(R Z5156 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2634,(R (R Z5787 u106 106) u124 124),Z2634,Z2634⟩,⟨Z3376,Z6768,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3470,(R Z6828 u64 64),(R u1 Z15 1)⟩,⟨(R Z941 u27 27),Z4524,(R (R Z7852 u64 64) u111 111),(R Z941 u27 27)⟩,⟨(R Z1762 u106 106),(R Z5191 u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2677,Z5823,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z212 65),Z3707,Z7077,(R u65 Z212 65)⟩,⟨Z1125,Z4703,Z1125,Z1125⟩,⟨Z1954,Z5332,Z1954,Z1954⟩,⟨(R u117 Z2785 117),(R Z6090 u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3875,(R Z7433 u64 64),(R u65 Z421 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4820 u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 Z2121 121),Z5561,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2933 121),(R Z6338 u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z653,Z4200,(R Z7678 u46 46),Z653⟩,⟨(R u30 Z1505 30),(R Z5063 u106 106),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2413,Z5723,Z2413,Z2413⟩,⟨(R Z3206 u94 94),(R Z6642 u111 111),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3517,(R Z6900 u64 64),(R u65 Z33 65)⟩,⟨(R u4 Z982 4),(R Z4566 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1813,Z5247,Z1813,Z1813⟩,⟨Z2715,Z5856,Z2715,Z2715⟩⟩,⟨⟨Z264,Z3738,(R Z7148 u46 46),Z264⟩,⟨Z1154,Z4729,Z1154,Z1154⟩,⟨Z1986,Z5403,Z1986,Z1986⟩,⟨(R u117 Z2833 117),(R Z6156 u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z3986 u78 78),(R Z7475 u46 46),(R (R Z491 u78 78) u106 106)⟩,⟨Z1329,(R (R Z4849 u78 78) u106 106),Z1329,Z1329⟩,⟨Z2198,Z5583,Z2198,Z2198⟩,⟨(R u57 Z2950 57),Z6402,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4274 u106 106),(R (R Z7729 u46 46) u64 64),(R u79 Z742 79)⟩,⟨Z1553,(R Z5105 u106 106),Z1553,Z1553⟩,⟨(R u112 (R Z2503 u111 111) 112),Z5748,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨(R Z3260 u111 111),(R (R Z6690 u46 46) u111 111),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3611,(R Z6981 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,Z4602,Z1023,Z1023⟩,⟨(R u68 Z1848 68),(R (R Z5274 u106 106) u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2736 53),Z5954,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u79 Z327 79),Z3789,Z7196,(R u79 Z327 79)⟩,⟨Z1182,(R Z4766 u78 78),Z1182,Z1182⟩,⟨(R Z2027 u111 111),Z5523,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R Z2881 u64 64),(R Z6218 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4034 u78 78),(R Z7536 u111 111),(R u4 Z554 4)⟩,⟨(R u91 Z1377 91),(R (R Z4867 u78 78) u106 106),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2241 u111 111),(R Z5671 u106 106),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 Z3011 57),Z6476,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z817 1),Z4380,(R Z7805 u111 111),(R u1 Z817 1)⟩,⟨(R u32 (R u30 Z1607 30) 32),Z5137,(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2585,(R Z5775 u106 106),Z2585,Z2585⟩,⟨Z3335,Z6736,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3647,(R Z7030 u64 64),(R u68 Z168 68)⟩,⟨(R u117 Z1069 117),Z4648,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1900 117),Z5299,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2753,Z6022,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z367 68),Z3831,(R Z7342 u64 64),(R u68 Z367 68)⟩,⟨Z1224,(R Z4787 u78 78),Z1224,Z1224⟩,⟨(R u112 Z2061 112),Z5541,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2908,(R Z6282 u111 111),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z590 68),(R Z4150 u106 106),Z7655,(R u68 Z590 68)⟩,⟨(R u91 Z1422 91),(R (R Z4891 u78 78) u124 124),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2319 u46 46),Z5700,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3078 u64 64),(R Z6592 u111 111),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z888,Z4418,(R (R Z7829 u46 46) u64 64),Z888⟩,⟨(R u65 Z1694 65),Z5163,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2645,(R Z5793 u124 124),Z2645,Z2645⟩,⟨Z3386,(R Z6778 u64 64),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3483,(R Z6859 u46 46),(R u65 Z21 65)⟩,⟨Z950,Z4540,Z950,Z950⟩,⟨Z1782,Z5207,Z1782,Z1782⟩,⟨Z2681,Z5828,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z219 65),Z3713,(R Z7081 u64 64),(R u65 Z219 65)⟩,⟨Z1129,Z4707,Z1129,Z1129⟩,⟨Z1966,Z5338,Z1966,Z1966⟩,⟨(R u117 Z2789 117),Z6102,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3879,Z7442,(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),(R Z4824 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2128 121),Z5565,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2937 121),Z6354,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u30 Z658 30),(R Z4214 u106 106),(R Z7685 u111 111),(R u30 Z658 30)⟩,⟨(R u30 Z1509 30),Z5069,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u112 Z2491 112),Z5730,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3211,Z6656,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3539,(R Z6916 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z4578 u106 106) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1817,Z5254,Z1817,Z1817⟩,⟨(R u53 Z2721 53),(R Z5861 u124 124),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3753,(R Z7155 u111 111),(R Z279 u78 78)⟩,⟨Z1161,(R Z4751 u78 78),Z1161,Z1161⟩,⟨Z2000,Z5408,Z2000,Z2000⟩,⟨(R u117 Z2843 117),Z6170,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z515 u15 15),(R Z3996 u78 78),Z7481,(R Z515 u15 15)⟩,⟨(R Z1336 u94 94),(R Z4854 u78 78),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2213,(R Z5653 u106 106),Z2213,Z2213⟩,⟨(R u57 Z2954 57),Z6426,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u79 Z752 79),Z4290,(R Z7773 u111 111),(R u79 Z752 79)⟩,⟨Z1568,Z5110,Z1568,Z1568⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5752,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R u112 Z3293 112),(R (R Z6698 u46 46) u64 64),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3617,(R Z7006 u111 111),(R u4 Z153 4)⟩,⟨(R u53 Z1038 53),(R Z4610 u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1857 68),Z5279,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2740 117),Z5970,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3800,(R Z7237 u64 64),(R u4 Z339 4)⟩,⟨(R u32 Z1191 32),(R Z4772 u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2033,Z5528,Z2033,Z2033⟩,⟨Z2891,Z6234,Z2891,Z2891⟩⟩,⟨⟨(R u4 Z561 4),(R Z4042 u78 78),Z7576,(R u4 Z561 4)⟩,⟨(R u91 Z1388 91),(R Z4872 u78 78),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2256,(R Z5677 u124 124),Z2256,Z2256⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6492 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z833,Z4388,(R Z7811 u64 64),Z833⟩,⟨(R u32 Z1612 32),(R Z5145 u124 124),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2606,(R Z5779 u106 106),Z2606,Z2606⟩,⟨Z3351,(R Z6744 u46 46),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3674,Z7038,(R u68 Z172 68)⟩,⟨Z1079,(R Z4682 u124 124),Z1079,Z1079⟩,⟨(R u117 Z1909 117),(R Z5304 u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2757 53),Z6038,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3839,(R Z7388 u46 46),(R u68 Z377 68)⟩,⟨(R Z1232 u96 96),(R Z4791 u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u112 Z2067 112),(R Z5547 u106 106),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2914 57),Z6294,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z608,Z4158,(R Z7659 u64 64),Z608⟩,⟨(R u30 Z1450 30),(R (R Z4895 u78 78) u124 124),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2330,Z5704,Z2330,Z2330⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6606,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z899,Z4480,Z7835,Z899⟩,⟨Z1712,Z5170,Z1712,Z1712⟩,⟨Z2660,Z5803,Z2660,Z2660⟩,⟨Z3415,Z6787,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3493,(R Z6877 u64 64),(R u65 Z25 65)⟩,⟨(R u91 Z958 91),Z4546,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1790,Z5226,Z1790,Z1790⟩,⟨Z2693,(R Z5832 u124 124),Z2693,Z2693⟩⟩,⟨⟨Z244,Z3725,Z7110,Z244⟩,⟨Z1134,Z4718,Z1134,Z1134⟩,⟨Z1973,(R Z5376 u106 106),Z1973,Z1973⟩,⟨(R u53 Z2809 53),Z6118,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z453,Z3883,(R Z7457 u46 46),Z453⟩,⟨(R u30 Z1294 30),(R Z4840 u78 78),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R Z2157 u46 46),Z5575,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2942 121),Z6377,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u30 Z666 30),(R Z4242 u124 124),Z7700,(R u30 Z666 30)⟩,⟨(R u32 (R u30 Z1513 30) 32),Z5074,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨(R u112 Z2495 112),(R Z5740 u124 124),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨(R Z3233 u64 64),Z6666,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3557,(R Z6945 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4585 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1827 4),Z5259,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2726 53),Z5865,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3775,(R (R Z7167 u46 46) u111 111),(R Z302 u15 15)⟩,⟨Z1172,(R Z4757 u78 78),Z1172,Z1172⟩,⟨Z2007,(R Z5412 u124 124),Z2007,Z2007⟩,⟨(R u117 Z2847 117),Z6178,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4010 u78 78) u106 106),(R (R Z7485 u46 46) u64 64),(R u79 Z526 79)⟩,⟨(R Z1340 u94 94),(R Z4858 u78 78),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2224,(R Z5660 u124 124),Z2224,Z2224⟩,⟨(R u121 Z2979 121),Z6442,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R Z4302 u124 124),(R (R Z7791 u46 46) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨(R u91 Z1592 91),Z5114,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5759 u106 106),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3317,(R Z6710 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3632,(R Z7013 u111 111),(R u68 Z160 68)⟩,⟨(R u117 Z1053 117),Z4619,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1863 68),Z5284,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2744 117),Z5986,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3806,(R (R Z7287 u46 46) u111 111),(R u4 Z346 4)⟩,⟨(R u32 Z1202 32),(R Z4776 u78 78),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2052 u48 48),(R Z5532 u106 106),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2899,Z6250,Z2899,Z2899⟩⟩,⟨⟨(R u68 Z574 68),Z4122,(R Z7615 u111 111),(R u68 Z574 68)⟩,⟨(R u91 Z1392 91),(R Z4877 u78 78),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2268 u48 48),Z5683,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3060,Z6514,Z3060,Z3060⟩⟩,⟨⟨(R u65 Z849 65),Z4406,(R Z7817 u64 64),(R u65 Z849 65)⟩,⟨(R u32 (R u30 Z1620 30) 32),(R Z5149 u106 106),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2610,(R (R Z5783 u106 106) u124 124),Z2610,Z2610⟩,⟨Z3357,Z6748,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3684,Z7053,(R u1 Z180 1)⟩,⟨Z1099,Z4692,Z1099,Z1099⟩,⟨(R u117 Z1917 117),Z5308,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2761 53),Z6054,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z387,Z3860,Z7423,Z387⟩,⟨(R u57 Z1242 57),(R (R Z4796 u78 78) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 Z2076 112),Z5551,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2922 57),Z6314,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u79 Z637 79),Z4176,(R Z7664 u111 111),(R u79 Z637 79)⟩,⟨(R Z1495 u94 94),(R Z4899 u78 78),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2346,(R (R Z5714 u106 106) u124 124),Z2346,Z2346⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6618 u111 111),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z911,(R Z4504 u124 124),(R (R Z7841 u64 64) u111 111),Z911⟩,⟨Z1729,Z5182,Z1729,Z1729⟩,⟨Z2666,(R Z5808 u124 124),Z2666,Z2666⟩,⟨Z3424,Z6791,Z3424,Z3424⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41800 ok41800)
