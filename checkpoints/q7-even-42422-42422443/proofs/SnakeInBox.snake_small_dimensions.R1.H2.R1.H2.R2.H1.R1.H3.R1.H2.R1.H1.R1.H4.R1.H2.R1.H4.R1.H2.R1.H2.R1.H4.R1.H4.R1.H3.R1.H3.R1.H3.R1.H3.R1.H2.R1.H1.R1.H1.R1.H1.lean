import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s31559 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3162439) (lf 155659) (lf 155659)) (node (lf 97318390292621) (lf 8486466156383682871372) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132458639373) (lf 7010510422517748121612) (lf 51132458639373) (lf 51132458639373)) (node (lf 108203214782563297027211302) (lf 8191291208715307974694) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 3288473613) (lf 3359091) (lf 3288473613) (lf 3288473613)) (node (lf 103915996881045) (lf 138553901154406) (lf 103915996881045) (lf 103915996881045)) (node (lf 6107619411) (lf 8191210130727875624974) (lf 6107619411) (lf 6107619411)) (node (lf 15906676909) (lf 8117504250012521594950) (lf 15906676909) (lf 15906676909))) (node (node (lf 10268893333) (lf 139650191573046) (lf 10268893333) (lf 10268893333)) (node (lf 33539064504365) (lf 1022413882503069718) (lf 33539064504365) (lf 33539064504365)) (node (lf 104576584825608357357895706) (lf 6789122477532624715798) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 8121032761)) (node (node (lf 10773348927599370633253) (lf 100067101294636) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 125357748953282) (lf 1022431476434206768) (lf 125357748953282) (lf 125357748953282)) (node (lf 1144037465621479630) (lf 8560280126788628873242) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3178765))) (node (node (node (lf 598041) (lf 3260753) (lf 598041) (lf 598041)) (node (lf 4228259879) (lf 8265123242996786741326) (lf 4228259879) (lf 4228259879)) (node (lf 8707854109071898132620) (lf 6789077437138304417806) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136904835916005) (lf 7674701319752812838968) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1204243) (lf 3506557) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 846753702403866636) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232775721031) (lf 6936651393026784149524) (lf 52232775721031) (lf 52232775721031)) (lf 958547)) (node (node (lf 102264984453258) (lf 125358016593996) (lf 102264984453258) (lf 102264984453258)) (node (lf 4228341815) (lf 846761398985261082) (lf 4228341815) (lf 4228341815)) (node (lf 6510321755) (lf 8117315072439892623382) (lf 6510321755) (lf 6510321755)) (lf 1007675)) (node (node (lf 6912663591) (lf 8264979113515059462196) (lf 6912663591) (lf 6912663591)) (node (lf 127008023109831) (lf 882808887701962812) (lf 127008023109831) (lf 127008023109831)) (node (lf 53332555735073) (lf 8191201133424225517600) (lf 53332555735073) (lf 53332555735073)) (lf 3473695))) (node (node (node (lf 11476770955) (lf 3342681) (lf 11476770955) (lf 11476770955)) (node (lf 3959857203) (lf 123159664394326) (lf 3959857203) (lf 3959857203)) (node (lf 131406606508239) (lf 8117261024846317568014) (lf 131406606508239) (lf 131406606508239)) (node (lf 909411) (lf 8191210156016643063868) (lf 909411) (lf 909411))) (node (node (lf 1220629) (lf 117659287601196) (lf 1220629) (lf 1220629)) (node (lf 11511308765289750265880) (lf 1022418280012775438) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 122609976533143) (lf 7010609506107596963860) (lf 122609976533143) (lf 122609976533143)) (lf 1859763)) (node (node (lf 6375563287) (lf 125358687682646) (lf 6375563287) (lf 6375563287)) (node (lf 12819341489) (lf 1022435873407041568) (lf 12819341489) (lf 12819341489)) (node (lf 138553499295948) (lf 8191210135125922136086) (lf 138553499295948) (lf 138553499295948)) (lf 1139548160517701820)) (node (node (lf 3825541157) (lf 138550545711156) (lf 3825541157) (lf 3825541157)) (node (lf 7047159881) (lf 1130524465500487742) (lf 7047159881) (lf 7047159881)) (node (lf 1013431976714764496) (lf 8117315080136474017828) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3457325))) (node (node (node (lf 112161729912970) (lf 3457383) (lf 112161729912970) (lf 112161729912970)) (node (lf 33538661834773) (lf 9298194960918998990938) (lf 33538661834773) (lf 33538661834773)) (node (lf 101553310987325458780586000) (lf 8117315068041846112270) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1958059) (lf 8191246185913173721150) (lf 1958059) (lf 1958059))) (node (node (lf 100065759912082) (lf 125356405981236) (lf 100065759912082) (lf 100065759912082)) (node (lf 1531963) (lf 1022418280415428628) (lf 1531963) (lf 1531963)) (node (lf 136903762043081) (lf 8191291198819703324692) (lf 136903762043081) (lf 136903762043081)) (lf 16980549813)) (node (node (lf 15100813457) (lf 138553498501216) (lf 15100813457) (lf 15100813457)) (node (lf 13356277955) (lf 1022439172210409508) (lf 13356277955) (lf 13356277955)) (node (lf 69825364418639) (lf 8117288053041151606810) (lf 69825364418639) (lf 69825364418639)) (lf 1729451534465302624)) (node (node (lf 368683) (lf 139650191573046) (lf 368683) (lf 368683)) (node (lf 6107553867) (lf 1044959922079203408) (lf 6107553867) (lf 6107553867)) (node (lf 107598678076773038304280612) (lf 8560081975002093977638) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3309881)))) (node (node (node (node (lf 1161964990027153418) (lf 3342663) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 130304007577765) (lf 9298140910026889052236) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082829) (lf 8117423153333391573004) (lf 114912724082829) (lf 114912724082829)) (node (lf 1071984270166999238) (lf 8560280133385698639910) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 5436219409) (lf 3506547) (lf 5436219409) (lf 5436219409)) (node (lf 9002839869819446395028) (lf 139654889193596) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698569923) (lf 8117459183229922230286) (lf 14698569923) (lf 14698569923)) (node (lf 1957999) (lf 8560280150977884684358) (lf 1957999) (lf 1957999))) (node (node (lf 10805780629) (lf 119859250413626) (lf 10805780629) (lf 10805780629)) (node (lf 12685107381) (lf 1022424877619511318) (lf 12685107381) (lf 12685107381)) (node (lf 122610379350219) (lf 7674566193072293806102) (lf 122610379350219) (lf 122610379350219)) (lf 136905641238745)) (node (node (lf 99517413531813) (lf 112161729380396) (lf 99517413531813) (lf 99517413531813)) (node (lf 56629748359235) (lf 1044959919931719728) (lf 56629748359235) (lf 56629748359235)) (node (lf 53332690051153) (lf 6789149504627947126816) (lf 53332690051153) (lf 53332690051153)) (lf 3293453))) (node (node (node (lf 1384593) (lf 3424597) (lf 1384593) (lf 1384593)) (node (lf 11142112670088564097038) (lf 8486511193479468286030) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 52232238784583) (lf 7969669057857863204878) (lf 52232238784583) (lf 52232238784583)) (node (lf 136904835899593) (lf 8560145035292481929272) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5570207763) (lf 3408255) (lf 5570207763) (lf 5570207763)) (node (lf 105015642841239) (lf 1022431474018287628) (lf 105015642841239) (lf 105015642841239)) (node (lf 103367511432038939215151174) (lf 8191048004439824875540) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 974899)) (node (node (lf 2214813719) (lf 138552156323916) (lf 2214813719) (lf 2214813719)) (node (lf 8523341883) (lf 1022438072027676698) (lf 8523341883) (lf 8523341883)) (node (lf 68725718605901) (lf 7674674279463350894614) (lf 68725718605901) (lf 68725718605901)) (lf 2056379)) (node (node (lf 127005875298467) (lf 8265060178308352278580) (lf 127005875298467) (lf 127005875298467)) (node (lf 1035945575865450695) (lf 1022431477239513148) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 6510288929) (lf 8117423164328507850784) (lf 6510288929) (lf 6510288929)) (lf 3244321))) (node (node (node (lf 13624270987) (lf 3473755) (lf 13624270987) (lf 13624270987)) (node (lf 12282405043) (lf 125358687682646) (lf 12282405043) (lf 12282405043)) (node (lf 122609439662223) (lf 6789122473134578204686) (lf 122609439662223) (lf 122609439662223)) (node (lf 811083) (lf 8191237177614407335996) (lf 811083) (lf 811083))) (node (node (lf 10201768082) (lf 126455380754476) (lf 10201768082) (lf 10201768082)) (node (lf 12416639145) (lf 1022424877082640398) (lf 12416639145) (lf 12416639145)) (node (lf 999917878962077846) (lf 8191201126827155750932) (lf 999917878962077846) (lf 999917878962077846)) (lf 991349)) (node (node (lf 4228046863) (lf 138552827412566) (lf 4228046863) (lf 4228046863)) (node (lf 12819243169) (lf 1044959918857977888) (lf 12819243169) (lf 12819243169)) (node (lf 69825498701915) (lf 7969930271034297679894) (lf 69825498701915) (lf 69825498701915)) (lf 8523604031)) (node (node (lf 7046897705) (lf 8265060179407863906358) (lf 7046897705) (lf 7046897705)) (node (lf 14564270279) (lf 1022435875822960708) (lf 14564270279) (lf 14564270279)) (node (lf 1013430876934635680) (lf 7010591500505180471332) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3309873))) (node (node (node (lf 5301723147) (lf 3211625) (lf 5301723147) (lf 5301723147)) (node (lf 31339638464533) (lf 9372081016405773746266) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912858316945) (lf 6936804512115580141582) (lf 114912858316945) (lf 114912858316945)) (node (lf 2056363) (lf 8191327250706466537534) (lf 2056363) (lf 2056363))) (node (node (lf 117659959222418) (lf 138550545711156) (lf 117659959222418) (lf 117659959222418)) (node (lf 94905178124558541550600218) (lf 1130507970007253012) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1117015867454570696) (lf 8191345242015231868948) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 8121147495)) (node (node (lf 11208532131) (lf 138553766936676) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 846767996055027750) (lf 14161600707) (lf 14161600707)) (node (lf 123710025195735) (lf 7010510430214329516058) (lf 123710025195735) (lf 123710025195735)) (lf 3195139)) (node (node (lf 12550774955) (lf 112162668904506) (lf 12550774955) (lf 12550774955)) (node (lf 14698520779) (lf 1022439175968505948) (lf 14698520779) (lf 14698520779)) (node (lf 134705812644037) (lf 8117396146029278461990) (lf 134705812644037) (lf 134705812644037)) (lf 3440955)))) (node (node (node (node (lf 1335443) (lf 3490125) (lf 1335443) (lf 1335443)) (node (lf 103915460010125) (lf 126457528238156) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960662733) (lf 8191345237617185357836) (lf 130306960662733) (lf 130306960662733)) (node (lf 1908841) (lf 8117423173124600873008) (lf 1908841) (lf 1908841))) (node (node (lf 14026940559) (lf 3449251) (lf 14026940559) (lf 14026940559)) (node (lf 34638441930791) (lf 1022395190134030348) (lf 34638441930791) (lf 34638441930791)) (node (lf 6241853509) (lf 8191327224318187470862) (lf 6241853509) (lf 6241853509)) (node (lf 8523735119) (lf 8560280156475442823248) (lf 8523735119) (lf 8523735119))) (node (node (lf 14563942553) (lf 1523770) (lf 14563942553) (lf 14563942553)) (node (lf 139100906021045) (lf 1022438071759241238) (lf 139100906021045) (lf 139100906021045)) (node (lf 122610245066907) (lf 8560009908611962896406) (lf 122610245066907) (lf 122610245066907)) (lf 136905574121688)) (node (node (lf 810742502202319010) (lf 119858310889516) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 12027736546106405347394) (lf 1022424879901212728) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 53332690018337) (lf 8117360113933724549152) (lf 53332690018337) (lf 53332690018337)) (lf 3227925))) (node (node (node (lf 1646761) (lf 3424599) (lf 1646761) (lf 1646761)) (node (lf 11142328850567259275278) (lf 9298185947122674466894) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 100949364644900102929465414) (lf 5903651735997144842254) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1049465172316979368) (lf 8191327247407931654200) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12013707411) (lf 3539327) (lf 12013707411) (lf 12013707411)) (node (lf 855785096552530070) (lf 1044959917515800588) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 103367511432038389123694614) (lf 7674566191972782178324) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 111830139851395718072385586)) (node (node (lf 2214780943) (lf 125358150811726) (lf 2214780943) (lf 2214780943)) (node (lf 8523341879) (lf 1022413883174158368) (lf 8523341879) (lf 8523341879)) (node (lf 123709890977997) (lf 7010609507207108591638) (lf 123709890977997) (lf 123709890977997)) (lf 8389501021)) (node (node (lf 126456052383911) (lf 8265105214304626065460) (lf 126456052383911) (lf 126456052383911)) (node (lf 5436416071) (lf 1022438074309378108) (lf 5436416071) (lf 5436416071)) (node (lf 123710025212065) (lf 8117504229121800667168) (lf 123710025212065) (lf 123710025212065)) (lf 3195173))) (node (node (node (lf 1206988890464952330) (lf 3514795) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 12550856883) (lf 136353804124246) (lf 12550856883) (lf 12550856883)) (node (lf 8781587041621250719886) (lf 7969714093854136991758) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1958125) (lf 8117540273311982485564) (lf 1958125) (lf 1958125))) (node (node (lf 1237015) (lf 139649520484396) (lf 1237015) (lf 1237015)) (node (lf 136901614297241) (lf 1022438071222370318) (lf 136901614297241) (lf 136901614297241)) (node (lf 8120901719) (lf 8117423157731438084116) (lf 8120901719) (lf 8120901719)) (lf 8389566517)) (node (node (lf 10551960982613844508694) (lf 126458467762266) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 12416589985) (lf 846766896543399972) (lf 12416589985) (lf 12416589985)) (node (lf 6510338127) (lf 8560262110191096102934) (lf 6510338127) (lf 6510338127)) (lf 140204511707358)) (node (node (lf 15637749927) (lf 9371909859828724056118) (lf 15637749927) (lf 15637749927)) (node (lf 15638012101) (lf 1022431477910601798) (lf 15638012101) (lf 15638012101)) (node (lf 811075) (lf 8191201135623248773156) (lf 811075) (lf 811075)) (lf 3522869))) (node (node (node (lf 13825605775) (lf 3359083) (lf 13825605775) (lf 13825605775)) (node (lf 101716973740197) (lf 9298194964217533874272) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085556881) (lf 7010609502809062080526) (lf 123709085556881) (lf 123709085556881)) (node (lf 8389501029) (lf 7674737355146901635140) (lf 8389501029) (lf 8389501029))) (node (node (lf 3825410071) (lf 113261912113206) (lf 3825410071) (lf 3825410071)) (node (lf 103916399648923) (lf 1022435872601735188) (lf 103916399648923) (lf 103916399648923)) (node (lf 9150593986187843141784) (lf 6936669408524805292054) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 8523800663)) (node (node (lf 12013854883) (lf 138553901154406) (lf 12013854883) (lf 12013854883)) (node (lf 6778593349) (lf 1022431475763118118) (lf 6778593349) (lf 6778593349)) (node (lf 140202833862871) (lf 7010609509406131847194) (lf 140202833862871) (lf 140202833862871)) (lf 3547567)) (node (node (lf 1417261) (lf 9298140900131284402234) (lf 1417261) (lf 1417261)) (node (lf 13893197963) (lf 5903624713299868942348) (lf 13893197963) (lf 13893197963)) (node (lf 9003074085041039229124) (lf 7674701309857208188966) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3350935)))) (node (node (node (node (lf 204817) (lf 3490127) (lf 204817) (lf 204817)) (node (lf 8707655931444491223180) (lf 117661569302606) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 6936642382528994508814) (lf 130305886822541) (lf 130305886822541)) (node (lf 13282128667113555558440) (lf 8560280138883256778800) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11879587985) (lf 3391869) (lf 11879587985) (lf 11879587985)) (node (lf 34638307581975) (lf 1022405085738827788) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544308438262711205956) (lf 5682272796012252938260) (lf 12544308438262711205956) (lf 12544308438262711205956)) (lf 16040911055)) (node (node (lf 6107127819) (lf 113263388508236) (lf 6107127819) (lf 6107127819)) (node (lf 16980091053) (lf 1022405086678351898) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956933029609626) (lf 8191093041535610290198) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 136904768684216)) (node (node (lf 1026919682631073957) (lf 136350985551916) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 118211393167559) (lf 1022439173552586808) (lf 118211393167559) (lf 118211393167559)) (node (lf 53332555800657) (lf 8560118000500578123808) (lf 53332555800657) (lf 53332555800657)) (lf 3211543))) (node (node (node (lf 1812045835) (lf 3178841) (lf 1812045835) (lf 1812045835)) (node (lf 11879686289) (lf 8265123247394833252438) (lf 11879686289) (lf 11879686289)) (node (lf 122609573945547) (lf 6936669404126758780942) (lf 122609573945547) (lf 122609573945547)) (node (lf 893027) (lf 7231979464182001549372) (lf 893027) (lf 893027))) (node (node (lf 14161207443) (lf 98967589650476) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 1022405085873045518) (lf 1515577) (lf 1515577)) (node (lf 122610110881943) (lf 7010510426915794632724) (lf 122610110881943) (lf 122610110881943)) (lf 2007219)) (node (node (lf 6375612431) (lf 138552290541646) (lf 6375612431) (lf 6375612431)) (node (lf 17114325175) (lf 1022421579755667488) (lf 17114325175) (lf 17114325175)) (node (lf 123160135155916) (lf 8191201127926667378710) (lf 123160135155916) (lf 123160135155916)) (lf 139104127525053)) (node (node (lf 3288670247) (lf 123157382692916) (lf 3288670247) (lf 3288670247)) (node (lf 5973286981) (lf 1044959920737026108) (lf 5973286981) (lf 5973286981)) (node (lf 123709890961617) (lf 8191345248612301635616) (lf 123709890961617) (lf 123709890961617)) (lf 3162407))) (node (node (node (lf 112711552835723) (lf 3457381) (lf 112711552835723) (lf 112711552835723)) (node (lf 12550824083) (lf 9298167939321234718810) (lf 12550824083) (lf 12550824083)) (node (lf 1712209) (lf 6936714440123032567822) (lf 1712209) (lf 1712209)) (node (lf 1941675) (lf 7969876249829001691198) (lf 1941675) (lf 1941675))) (node (node (lf 10256777044238889312274) (lf 113261777895476) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 136901614280857) (lf 1022405086275698708) (lf 136901614280857) (lf 136901614280857)) (node (lf 103972048137830297584074776) (lf 8560172037099036901396) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 16980582645)) (node (node (lf 1318945) (lf 139652607492186) (lf 1318945) (lf 1318945)) (node (lf 104465954111648) (lf 1022425978070679588) (lf 104465954111648) (lf 104465954111648)) (node (lf 6376087639) (lf 6936696432321592819738) (lf 6376087639) (lf 6376087639)) (lf 8523849849)) (node (node (lf 12416589993) (lf 8486529194683838267446) (lf 12416589993) (lf 12416589993)) (node (lf 8560262142083443769540) (lf 1044959921408114758) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1859779) (lf 8117540260117842952228) (lf 1859779) (lf 1859779)) (lf 3522871))) (node (node (node (lf 2214731791) (lf 3506539) (lf 2214731791) (lf 2214731791)) (node (lf 103916265447573) (lf 9150621013826612281444) (lf 103916265447573) (lf 103916265447573)) (node (lf 1008921229187940496) (lf 7305766415188206534670) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8389500973) (lf 8117540277710028996676) (lf 8389500973) (lf 8389500973))) (node (node (lf 5972893717) (lf 126456051843126) (lf 5972893717) (lf 5972893717)) (node (lf 9224227824150619963546) (lf 1022401787874983958) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51133398278171) (lf 8117261029244364079126) (lf 51133398278171) (lf 51133398278171)) (lf 7986667575)) (node (node (lf 55528894341157) (lf 138555109113976) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840311491) (lf 1022418282294476848) (lf 125907840311491) (lf 125907840311491)) (node (lf 140202699612367) (lf 8191210137324945391642) (lf 140202699612367) (lf 140202699612367)) (lf 3227913)) (node (node (lf 33538124849165) (lf 138550948364346) (lf 33538124849165) (lf 33538124849165)) (node (lf 1679437) (lf 7010438364923710062604) (lf 1679437) (lf 1679437)) (node (lf 1892455) (lf 8560145025396877279270) (lf 1892455) (lf 1892455)) (lf 3195205))))) (node (node (node (node (node (lf 286731) (lf 3211591) (lf 286731) (lf 286731)) (node (lf 103915460059277) (lf 8265123241897275113548) (lf 103915460059277) (lf 103915460059277)) (node (lf 100344827939109294114947140) (lf 8117360102938608271372) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131407277777095) (lf 8117540261217354580006) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5435957261) (lf 3391859) (lf 5435957261) (lf 5435957261)) (node (lf 6936804533563976614036) (lf 9298276032309361573990) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14698602707) (lf 7305793436785970806798) (lf 14698602707) (lf 14698602707)) (node (lf 16980484301) (lf 8117540278809540624454) (lf 16980484301) (lf 16980484301))) (node (node (lf 10805780631) (lf 112162668904506) (lf 10805780631) (lf 10805780631)) (node (lf 68723570860085) (lf 1022418280549646358) (lf 68723570860085) (lf 68723570860085)) (node (lf 104576584816600607743361050) (lf 6936696430122569564182) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 8120901689)) (node (node (lf 95119098552483) (lf 102266124582956) (lf 95119098552483) (lf 95119098552483)) (node (lf 125358017388738) (lf 1022435874480783408) (lf 125358017388738) (lf 125358017388738)) (node (lf 1144036915530088654) (lf 6789140497428692369440) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3195149))) (node (node (node (lf 598057) (lf 3342673) (lf 598057) (lf 598057)) (node (lf 3288653839) (lf 119860592590926) (lf 3288653839) (lf 3288653839)) (node (lf 8707854107422429315212) (lf 6936651389728249266190) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 128108608659657) (lf 7969849224932702535736) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1543675923) (lf 3539325) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 1022420478901846028) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232775720983) (lf 7010438369321756573716) (lf 52232775720983) (lf 52232775720983)) (lf 958515)) (node (node (lf 119857170497674) (lf 126457528238156) (lf 119857170497674) (lf 119857170497674)) (node (lf 4228341815) (lf 1022424877887946778) (lf 4228341815) (lf 4228341815)) (node (lf 68725987057755) (lf 8191147084731138834454) (lf 68725987057755) (lf 68725987057755)) (lf 2072827)) (node (node (lf 10847144912192706764834) (lf 102266661453876) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 963883583378350274) (lf 1022424880169648188) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 6510321697) (lf 7231979448788838760480) (lf 6510321697) (lf 6510321697)) (lf 3490079))) (node (node (node (lf 13624254603) (lf 3359067) (lf 13624254603) (lf 13624254603)) (node (lf 3959873587) (lf 9298167937122211463254) (lf 3959873587) (lf 3959873587)) (node (lf 122609573945487) (lf 8191048001141289992206) (lf 122609573945487) (lf 122609573945487)) (node (lf 1007727) (lf 8560145037491505184828) (lf 1007727) (lf 1007727))) (node (node (lf 1243022086067363858) (lf 119858310889516) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 11511308765289616048152) (lf 846754801915494414) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 999917878962176198) (lf 7231970434992514236436) (lf 999917878962176198) (lf 999917878962176198)) (lf 1728691)) (node (node (lf 4228079631) (lf 126458199326806) (lf 4228079631) (lf 4228079631)) (node (lf 12819341473) (lf 1022438072430329888) (lf 12819341473) (lf 12819341473)) (node (lf 1826911) (lf 8560145016600784257046) (lf 1826911) (lf 1826911)) (lf 9335178535360133824700)) (node (node (lf 7046766629) (lf 139650057355316) (lf 7046766629) (lf 7046766629)) (node (lf 99135754527527676485877828) (lf 1044959920871243838) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1013431976714764448) (lf 6789194542823244169252) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3408175))) (node (node (node (lf 112161729937549) (lf 3506535) (lf 112161729937549) (lf 112161729937549)) (node (lf 29140480991253) (lf 138553095848026) (lf 29140480991253) (lf 29140480991253)) (node (lf 12396644407632502259728) (lf 6936768483318561112078) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1859787) (lf 7969930293024530235454) (lf 1859787) (lf 1859787))) (node (node (lf 117657945956498) (lf 126455917625396) (lf 117657945956498) (lf 117657945956498)) (node (lf 34638710399003) (lf 846758100450377748) (lf 34638710399003) (lf 34638710399003)) (node (lf 136903762043033) (lf 8117540251321749930004) (lf 136903762043033) (lf 136903762043033)) (lf 16443547829)) (node (node (lf 123156108083344) (lf 126459138850916) (lf 123156108083344) (lf 123156108083344)) (node (lf 13624713411) (lf 1044959919126413348) (lf 13624713411) (lf 13624713411)) (node (lf 6376054863) (lf 8191075029336124031002) (lf 6376054863) (lf 6376054863)) (lf 211114689232992)) (node (node (lf 3959791659) (lf 9298276005921082507318) (lf 3959791659) (lf 3959791659)) (node (lf 6107521091) (lf 1022438076188426328) (lf 6107521091) (lf 6107521091)) (node (lf 107598678076771388835266596) (lf 6936804525309719674918) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3326265)))) (node (node (node (node (lf 1204363) (lf 3375433) (lf 1204363) (lf 1204363)) (node (lf 103915728511117) (lf 123158993305676) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510062301381) (lf 8191210129628363997196) (lf 121510062301381) (lf 121510062301381)) (node (lf 1071984270166999206) (lf 8117396151526836600880) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 9731956877) (lf 3539315) (lf 9731956877) (lf 9731956877)) (node (lf 9002857884217955877012) (lf 9372081032898448162936) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698569875) (lf 7969930266636251168782) (lf 14698569875) (lf 14698569875)) (node (lf 8523735143) (lf 8117540284307098763344) (lf 8523735143) (lf 8523735143))) (node (node (lf 12416393365) (lf 123157785346106) (lf 12416393365) (lf 12416393365)) (node (lf 12685107373) (lf 1022425977131155478) (lf 12685107373) (lf 12685107373)) (node (lf 122610379350171) (lf 7969714098252183502870) (lf 122610379350171) (lf 122610379350171)) (lf 136905641238713)) (node (node (lf 125905692598437) (lf 113261241024556) (lf 125905692598437) (lf 125905692598437)) (node (lf 56630151012419) (lf 846777891659677752) (lf 56630151012419) (lf 56630151012419)) (node (lf 6510338141) (lf 7010510433512864399392) (lf 6510338141) (lf 6510338141)) (lf 3326221))) (node (node (node (lf 1646737) (lf 3473749) (lf 1646737) (lf 1646737)) (node (lf 11142328850567661961254) (lf 123159127523406) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 44535523106831) (lf 8117243010447808053262) (lf 44535523106831) (lf 44535523106831)) (node (lf 136904835899561) (lf 8117504242315940200504) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1812127763) (lf 3441023) (lf 1812127763) (lf 1812127763)) (node (lf 100617327796375) (lf 1022435872064864268) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151126) (lf 6051252713483388846100) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 811091)) (node (node (lf 2214813711) (lf 139651667968076) (lf 2214813711) (lf 2214813711)) (node (lf 8523341883) (lf 1044959918455324698) (lf 8523341883) (lf 8523341883)) (node (lf 6510321741) (lf 8117396137233185439766) (lf 6510321741) (lf 6510321741)) (lf 2072701)) (node (node (lf 100066833784994) (lf 112162266251316) (lf 100066833784994) (lf 100066833784994)) (node (lf 1035945575865442498) (lf 972880880249536572) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 6510223393) (lf 8191210140623480274976) (lf 6510223393) (lf 6510223393)) (lf 3277089))) (node (node (node (lf 13624369291) (lf 3490139) (lf 13624369291) (lf 13624369291)) (node (lf 12550840499) (lf 9150611998930776129622) (lf 12550840499) (lf 12550840499)) (node (lf 131406606491791) (lf 6936696425724523053070) (lf 131406606491791) (lf 131406606491791)) (node (lf 811051) (lf 7969885255928744820796) (lf 811051) (lf 811051))) (node (node (lf 98966248267922) (lf 1409068) (lf 98966248267922) (lf 98966248267922)) (node (lf 12416639129) (lf 1022425976594284558) (lf 12416639129) (lf 12416639129)) (node (lf 999917328870719638) (lf 7231979442191768993812) (lf 999917328870719638) (lf 999917328870719638)) (lf 8121131061)) (node (node (lf 6375530511) (lf 139652339056726) (lf 6375530511) (lf 6375530511)) (node (lf 12685090993) (lf 1022408385884373028) (lf 12685090993) (lf 12685090993)) (node (lf 6510338139) (lf 8191291199919214952470) (lf 6510338139) (lf 6510338139)) (lf 69826975227999)) (node (node (lf 11342766245) (lf 113261912113206) (lf 11342766245) (lf 11342766245)) (node (lf 15638012103) (lf 1022438074846249028) (lf 15638012103) (lf 15638012103)) (node (lf 1859683) (lf 8117396144929766834212) (lf 1859683) (lf 1859683)) (lf 3375413))) (node (node (node (lf 647183) (lf 3260777) (lf 647183) (lf 647183)) (node (lf 33538661720085) (lf 125359358771296) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709085573321) (lf 7010591488410552565774) (lf 123709085573321) (lf 123709085573321)) (node (lf 1663147) (lf 8560262132181328658494) (lf 1663147) (lf 1663147))) (node (node (lf 1253401) (lf 139650057355316) (lf 1253401) (lf 1253401)) (node (lf 94905178115550791936065562) (lf 1022424877485293588) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1008925627905540248) (lf 8560280123490093989908) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 8121147479)) (node (node (lf 11476967587) (lf 139653278580836) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 1022421580158320678) (lf 14161633475) (lf 14161633475)) (node (lf 123710025195727) (lf 7010555466210603302938) (lf 123710025195727) (lf 123710025195727)) (lf 3293443)) (node (node (lf 12550758563) (lf 113262180548666) (lf 12550758563) (lf 12550758563)) (node (lf 13758980235) (lf 1130525567025397852) (lf 13758980235) (lf 13758980235)) (node (lf 134705812644005) (lf 8560118003799113007142) (lf 134705812644005) (lf 134705812644005)) (lf 3473723)))) (node (node (node (node (lf 1597587) (lf 3408207) (lf 1597587) (lf 1597587)) (node (lf 130303739076749) (lf 136353133035596) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301325) (lf 5534689832924518449166) (lf 121510062301325) (lf 121510062301325)) (node (lf 66527500755045) (lf 8117450194722365145136) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10805715085) (lf 3187075) (lf 10805715085) (lf 10805715085)) (node (lf 34638441930775) (lf 1022398488668962828) (lf 34638441930775) (lf 34638441930775)) (node (lf 6241853461) (lf 8191345238716696985614) (lf 6241853461) (lf 6241853461)) (node (lf 1040495) (lf 8191345279398627213400) (lf 1040495) (lf 1040495))) (node (node (lf 14564139161) (lf 136351925076026) (lf 14564139161) (lf 14564139161)) (node (lf 139100906021037) (lf 999881587292880918) (lf 139100906021037) (lf 139100906021037)) (node (lf 122610245001371) (lf 6789140491931134230550) (lf 122610245001371) (lf 122610245001371)) (lf 136905574121656)) (node (node (lf 1026915284316102818) (lf 123156845821996) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 12027736550504451858498) (lf 1022431476971077688) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 6510338129) (lf 6936804522011184791584) (lf 6510338129) (lf 6510338129)) (lf 3277077))) (node (node (node (lf 109962438312080) (lf 3473751) (lf 109962438312080) (lf 109962438312080)) (node (lf 1450033) (lf 126457662455886) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929465358) (lf 6125012664882062114830) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9150634525732254580904) (lf 8560262128882793775160) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14161191059) (lf 3244417) (lf 14161191059) (lf 14161191059)) (node (lf 828762948696850582) (lf 1022398488803180558) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 122610110882003) (lf 7010501419716539875348) (lf 122610110882003) (lf 122610110882003)) (lf 2056437)) (node (node (lf 4228128791) (lf 126457662455886) (lf 4228128791) (lf 4228128791)) (node (lf 1040447) (lf 1022418281220735008) (lf 1040447) (lf 1040447)) (node (lf 139103322218715) (lf 7305757412386998288406) (lf 139103322218715) (lf 139103322218715)) (lf 8389500989)) (node (node (lf 126456052375714) (lf 117659824472116) (lf 126456052375714) (lf 126456052375714)) (node (lf 5973286983) (lf 999902478013808700) (lf 5973286983) (lf 5973286983)) (node (lf 123710025179345) (lf 8191291205416773091360) (lf 123710025179345) (lf 123710025179345)) (lf 3260709))) (node (node (node (lf 1207006482650996746) (lf 3375461) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 12282388643) (lf 138552827412566) (lf 12282388643) (lf 12282388643)) (node (lf 8781650092566125297806) (lf 8117288046444081840142) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1941731) (lf 8191327249606954909756) (lf 1941731) (lf 1941731))) (node (node (lf 3691192343) (lf 100067638165556) (lf 3691192343) (lf 3691192343)) (node (lf 12416622761) (lf 1022439170734014478) (lf 12416622761) (lf 12416622761)) (node (lf 6510288969) (lf 8191210134026410508308) (lf 6510288969) (lf 6510288969)) (lf 958565)) (node (node (lf 10551960982613844508686) (lf 1785946) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 104466222612656) (lf 1022420480512458788) (lf 104466222612656) (lf 104466222612656)) (node (lf 8523620447) (lf 8191345243114743496726) (lf 8523620447) (lf 8523620447)) (lf 140204511707326)) (node (node (lf 11879653541) (lf 9298140897932261146678) (lf 11879653541) (lf 11879653541)) (node (lf 14564335817) (lf 1022435875957178438) (lf 14564335817) (lf 14564335817)) (node (lf 811043) (lf 8191210142822503530532) (lf 811043) (lf 811043)) (lf 3408183))) (node (node (node (lf 13825597578) (lf 3391851) (lf 13825597578) (lf 13825597578)) (node (lf 101716973740181) (lf 136354475212896) (lf 101716973740181) (lf 101716973740181)) (node (lf 8265082710607389065360) (lf 8117414147233648443406) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7315693645) (lf 8117459212916736180292) (lf 7315693645) (lf 7315693645))) (node (node (lf 5972893719) (lf 117659958689846) (lf 5972893719) (lf 5972893719)) (node (lf 105015911276699) (lf 1022438071625023508) (lf 105015911276699) (lf 105015911276699)) (node (lf 1117015867454455960) (lf 7010456384819777716246) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 8523800631)) (node (node (lf 12013887651) (lf 2031736) (lf 12013887651) (lf 12013887651)) (node (lf 6778626117) (lf 1022435873809694758) (lf 6778626117) (lf 6778626117)) (node (lf 140202833862863) (lf 8191201130125690634266) (lf 140202833862863) (lf 140202833862863)) (lf 3383707)) (node (node (lf 33538393350181) (lf 123157785346106) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698504387) (lf 7674512144379207122956) (lf 14698504387) (lf 14698504387)) (node (lf 9003074085041039229092) (lf 7969849215037097885734) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3547567)))) (node (node (node (node (lf 335889) (lf 3178833) (lf 335889) (lf 335889)) (node (lf 8707709976289488486540) (lf 9150548944137946316878) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898132676) (lf 8191020979543525720078) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 108807751456828358694338600) (lf 7010609525898806263864) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14027071633) (lf 3416479) (lf 14027071633) (lf 14027071633)) (node (lf 93696104730989123407855654) (lf 1022408384273760268) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544308438262711205908) (lf 5903633724897170210836) (lf 12544308438262711205908) (lf 12544308438262711205908)) (lf 17114718415)) (node (node (lf 6107389979) (lf 117661435084876) (lf 6107389979) (lf 6107389979)) (node (lf 139100905971885) (lf 1022407285701640218) (lf 139100905971885) (lf 139100905971885)) (node (lf 9224362949183415074970) (lf 6936723451720333836310) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 1024123)) (node (node (lf 1368103) (lf 138550008840236) (lf 1368103) (lf 1368103)) (node (lf 127007486189767) (lf 1044959920468590648) (lf 127007486189767) (lf 127007486189767)) (node (lf 6510321753) (lf 7674692299359418548256) (lf 6510321753) (lf 6510321753)) (lf 3326231))) (node (node (node (lf 1812062219) (lf 3227993) (lf 1812062219) (lf 1812062219)) (node (lf 97318323159184) (lf 119861129461846) (lf 97318323159184) (lf 97318323159184)) (node (lf 122609573945543) (lf 7010456380421731205134) (lf 122609573945543) (lf 122609573945543)) (node (lf 1007725) (lf 7674701321951836094524) (lf 1007725) (lf 1007725))) (node (node (lf 12013756563) (lf 100067101294636) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136309) (lf 1022407284896333838) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311441649815) (lf 8117315071340380995604) (lf 119311441649815) (lf 119311441649815)) (lf 2056419)) (node (node (lf 6375858209) (lf 139651802185806) (lf 6375858209) (lf 6375858209)) (node (lf 140200551866551) (lf 1022424878290599968) (lf 140200551866551) (lf 140200551866551)) (node (lf 138553499295962) (lf 7674701301061115166742) (lf 138553499295962) (lf 138553499295962)) (lf 1139548161054703836)) (node (node (lf 3825541159) (lf 125356405981236) (lf 3825541159) (lf 3825541159)) (node (lf 7047028805) (lf 1022424880303865918) (lf 7047028805) (lf 7047028805)) (node (lf 123709890961569) (lf 8560280130087163756576) (lf 123709890961569) (lf 123709890961569)) (lf 3211559))) (node (node (node (lf 112711552868493) (lf 3506533) (lf 112711552868493) (lf 112711552868493)) (node (lf 6863008549520194945170) (lf 9371954915616207143002) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53331750412365) (lf 6936723447322287325198) (lf 53331750412365) (lf 53331750412365)) (node (lf 1958115) (lf 8117450202418946539582) (lf 1958115) (lf 1958115))) (node (node (lf 118207768879251) (lf 117659824472116) (lf 118207768879251) (lf 118207768879251)) (node (lf 16711622825) (lf 1022407285298987028) (lf 16711622825) (lf 16711622825)) (node (lf 123709622509769) (lf 8117459186528457113620) (lf 123709622509769) (lf 123709622509769)) (lf 16712114405)) (node (node (lf 6509830169) (lf 125359358771296) (lf 6509830169) (lf 6509830169)) (node (lf 103366442483872) (lf 1022431475628900388) (lf 103366442483872) (lf 103366442483872)) (node (lf 69825364451407) (lf 7010483408616565243930) (lf 69825364451407) (lf 69825364451407)) (lf 8523849825)) (node (node (lf 15637815465) (lf 9150611981338590085174) (lf 15637815465) (lf 15637815465)) (node (lf 1663051) (lf 1022435876628267088) (lf 1663051) (lf 1663051)) (node (lf 1859747) (lf 6789194543922755797030) (lf 1859747) (lf 1859747)) (lf 3211577))) (node (node (node (lf 3288473615) (lf 3539307) (lf 3288473615) (lf 3288473615)) (node (lf 101716973625493) (lf 9298194966416557129828) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728595) (lf 7674701296663068655630) (lf 1728595) (lf 1728595)) (node (lf 7315497005) (lf 8560262135479863541828) (lf 7315497005) (lf 7315497005))) (node (node (lf 3825475609) (lf 1490998) (lf 3825475609) (lf 3825475609)) (node (lf 9224218816401005428890) (lf 1022405086409916438) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 51133398212635) (lf 8191048005539336503318) (lf 51133398212635) (lf 51133398212635)) (lf 2039929)) (node (node (lf 10773132750418941878306) (lf 139654620758136) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 125907840344261) (lf 846773493613166640) (lf 125907840344261) (lf 125907840344261)) (node (lf 140202699579599) (lf 8560145018799807512602) (lf 140202699579599) (lf 140202699579599)) (lf 3260681)) (node (node (lf 90673421238059478307651620) (lf 139650460008506) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 51132727140421) (lf 8191029985643268849676) (lf 51132727140421) (lf 51132727140421)) (node (lf 57731273252903) (lf 8117450189224807006246) (lf 57731273252903) (lf 57731273252903)) (lf 3227973))))) (node (node (node (node (node (lf 286739) (lf 3260743) (lf 286739) (lf 286739)) (node (lf 103915728511141) (lf 8412697194487219961932) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939107644646129676) (lf 8191183108030599725068) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131407277777063) (lf 8560262118987189125158) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 3288604689) (lf 3424627) (lf 3288604689) (lf 3288604689)) (node (lf 9002857885867424759972) (lf 138555109113976) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134467) (lf 7674728318260832927758) (lf 14430134467) (lf 14430134467)) (node (lf 16980484269) (lf 8191327255104513048646) (lf 16980484269) (lf 16980484269))) (node (node (lf 12416393367) (lf 113262180548666) (lf 12416393367) (lf 12416393367)) (node (lf 68723570860077) (lf 846759199962005526) (lf 68723570860077) (lf 68723570860077)) (node (lf 104576584825607806998102042) (lf 7010483406417541988374) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 66527500640313)) (node (node (lf 99517413499043) (lf 9371783753541599313964) (lf 99517413499043) (lf 99517413499043)) (node (lf 125358017413317) (lf 1022438073504071728) (lf 125358017413317) (lf 125358017413317)) (node (lf 1843297) (lf 6936714450018637217824) (lf 1843297) (lf 1843297)) (lf 3244301))) (node (node (node (lf 1188989886728962064) (lf 3375445) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 4228259855) (lf 9298140911126400680014) (lf 4228259855) (lf 4228259855)) (node (lf 8707854109071898083468) (lf 7010438366023221690382) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136904835915977) (lf 8117423177522647384120) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1812111379) (lf 3359103) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091735) (lf 1022424876948422668) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106488855) (lf 8191029990041315360788) (lf 48934106488855) (lf 48934106488855)) (lf 974947)) (node (node (lf 119859250946194) (lf 1671244) (lf 119859250946194) (lf 119859250946194)) (node (lf 69823216705591) (lf 1022431474957811738) (lf 69823216705591) (lf 69823216705591)) (node (lf 6241869901) (lf 6936804516513626652694) (lf 6241869901) (lf 6241869901)) (lf 2089211)) (node (node (lf 100616656707747) (lf 9297996781644673400884) (lf 100616656707747) (lf 100616656707747)) (node (lf 1035941177416278210) (lf 891816086956720188) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 6510288977) (lf 7674701306558673305632) (lf 6510288977) (lf 6510288977)) (lf 3522847))) (node (node (node (lf 10403045515) (lf 3391835) (lf 10403045515) (lf 10403045515)) (node (lf 3691405347) (lf 9371954913417183887446) (lf 3691405347) (lf 3691405347)) (node (lf 122609439695047) (lf 6125039686479826386958) (lf 122609439695047) (lf 122609439695047)) (node (lf 909387) (lf 7969876248729490063420) (lf 909387) (lf 909387))) (node (node (lf 99516071190675) (lf 123156845821996) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416639157) (lf 1022420479036063758) (lf 12416639157) (lf 12416639157)) (node (lf 999917878962176150) (lf 7969840197942238478356) (lf 999917878962176150) (lf 999917878962176150)) (lf 1126034062429536434)) (node (node (lf 6375563279) (lf 1753174) (lf 6375563279) (lf 6375563279)) (node (lf 12819308721) (lf 1130524463487221792) (lf 12819308721) (lf 12819308721)) (node (lf 53332690034775) (lf 8191237156723686408214) (lf 53332690034775) (lf 53332690034775)) (lf 2089087)) (node (node (lf 3825606697) (lf 102266795671606) (lf 3825606697) (lf 3825606697)) (node (lf 13490512069) (lf 1022425980218163268) (lf 13490512069) (lf 13490512069)) (node (lf 1013431976714698912) (lf 8117360116132747804708) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3457327))) (node (node (node (lf 1171471) (lf 3539303) (lf 1171471) (lf 1171471)) (node (lf 33538930286629) (lf 139652607492186) (lf 33538930286629) (lf 33538930286629)) (node (lf 12396644407632368042000) (lf 7674638246268285353998) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1859755) (lf 8117504245614475083838) (lf 1859755) (lf 1859755))) (node (node (lf 963870386017198226) (lf 1474612) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 94905178124558541550665770) (lf 1022420479438716948) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136904298930377) (lf 8191327227616722354196) (lf 136904298930377) (lf 136904298930377)) (lf 1135043461982748852)) (node (node (lf 1335331) (lf 1867876) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 1022413883576811558) (lf 14161584323) (lf 14161584323)) (node (lf 8523604055) (lf 8191093043734633545754) (lf 8523604055) (lf 8523604055)) (lf 211114555015264)) (node (node (lf 483371) (lf 9372062982216054931510) (lf 483371) (lf 483371)) (node (lf 13893214411) (lf 1022439175700070488) (lf 13893214411) (lf 13893214411)) (node (lf 130307766132933) (lf 7010591501604692099110) (lf 130307766132933) (lf 130307766132933)) (lf 3359035)))) (node (node (node (node (lf 1335435) (lf 3440973) (lf 1335435) (lf 1335435)) (node (lf 130304812916909) (lf 9298167931624653324364) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306155323589) (lf 8191237151226128269324) (lf 130306155323589) (lf 130306155323589)) (node (lf 1044962122311188646) (lf 8560118009296671146032) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 10805715087) (lf 3252619) (lf 10805715087) (lf 10805715087)) (node (lf 9002857885867424645268) (lf 138001326563388) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 981902380672499858) (lf 8117504219226196017166) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7449927759) (lf 8191327260602071187536) (lf 7449927759) (lf 7449927759))) (node (node (lf 14563877013) (lf 125356808634426) (lf 14563877013) (lf 14563877013)) (node (lf 16980091067) (lf 1022431474689376278) (lf 16980091067) (lf 16980091067)) (node (lf 121510733439131) (lf 8117288050842128351254) (lf 121510733439131) (lf 121510733439131)) (lf 136905641107641)) (node (node (lf 125906229469349) (lf 117659287601196) (lf 125906229469349) (lf 125906229469349)) (node (lf 56630687948871) (lf 1022420481854636088) (lf 56630687948871) (lf 56630687948871)) (node (lf 53332690018385) (lf 8191102054232423186464) (lf 53332690018385) (lf 53332690018385)) (lf 3178773))) (node (node (node (lf 1384601) (lf 3490133) (lf 1384601) (lf 1384601)) (node (lf 11142328850567661961230) (lf 9298167932724164952142) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 52232238784527) (lf 8191029986742780477454) (lf 52232238784527) (lf 52232238784527)) (node (lf 1117020816129425608) (lf 8191291218610912624696) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10134659219) (lf 3473791) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 1022438071088152588) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511405016791359471638) (lf 6789122476433113088020) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 811059)) (node (node (lf 4228128795) (lf 117661569302606) (lf 4228128795) (lf 4228128795)) (node (lf 516151) (lf 1022407286104293408) (lf 516151) (lf 516151)) (node (lf 8389402717) (lf 8191183113528157863958) (lf 8389402717) (lf 8389402717)) (lf 8389566557)) (node (node (lf 126455112851618) (lf 8265069185507607035956) (lf 126455112851618) (lf 126455112851618)) (node (lf 1646665) (lf 1022435875286089788) (lf 1646665) (lf 1646665)) (node (lf 123710025212121) (lf 8117450185926272122912) (lf 123710025212121) (lf 123710025212121)) (lf 3293473))) (node (node (node (lf 7453250302387237781643) (lf 3539291) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12148170915) (lf 126458199326806) (lf 12148170915) (lf 12148170915)) (node (lf 8781650092566125297862) (lf 7010483402019495477262) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 614443) (lf 8191246184813662093372) (lf 614443) (lf 614443))) (node (node (lf 12080816274) (lf 136350985551916) (lf 12080816274) (lf 12080816274)) (node (lf 16711622839) (lf 1022431474152505358) (lf 16711622839) (lf 16711622839)) (node (lf 1777753) (lf 7674701299961603538964) (lf 1777753) (lf 1777753)) (lf 8389566565)) (node (node (lf 6375858199) (lf 123159932829786) (lf 6375858199) (lf 6375858199)) (node (lf 12685090977) (lf 1022413883442593828) (lf 12685090977) (lf 12685090977)) (node (lf 53332690001999) (lf 8117540252421261557782) (lf 53332690001999) (lf 53332690001999)) (lf 115457101795695841518534718)) (node (node (lf 11879653543) (lf 117659958689846) (lf 11879653543) (lf 11879653543)) (node (lf 14027399365) (lf 1022439174357893188) (lf 14027399365) (lf 14027399365)) (node (lf 827491) (lf 8560118002699601379364) (lf 827491) (lf 827491)) (lf 3424565))) (node (node (node (lf 9664848010) (lf 3309929) (lf 9664848010) (lf 9664848010)) (node (lf 93091568025198314593337380) (lf 9298185957018279116896) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709085573265) (lf 7674674275065304383502) (lf 123709085573265) (lf 123709085573265)) (node (lf 9224444023323630321834) (lf 8191345265104976052286) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1677910037) (lf 102266795671606) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124557991190806554) (lf 1022425976996937748) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1117015867454570648) (lf 5903651740395191353366) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 8121147447)) (node (node (lf 12013838499) (lf 1884262) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 1022424878693253158) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140202833862875) (lf 7010591495007622332442) (lf 140202833862875) (lf 140202833862875)) (lf 3416479)) (node (node (lf 12550758539) (lf 117660227125306) (lf 12550758539) (lf 12550758539)) (node (lf 13893198019) (lf 1044959922884509788) (lf 13893198019) (lf 13893198019)) (node (lf 128108474179749) (lf 7010609516003201613862) (lf 128108474179749) (lf 128108474179749)) (lf 3506491)))) (node (node (node (node (lf 1597603) (lf 3440975) (lf 1597603) (lf 1597603)) (node (lf 6936768500368374268044) (lf 138552156323916) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323533) (lf 5682263785514463297550) (lf 130306155323533) (lf 130306155323533)) (node (lf 57731273498697) (lf 8117504237917893689392) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11879456909) (lf 3219847) (lf 11879456909) (lf 11879456909)) (node (lf 31339772698647) (lf 1022399588180606988) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973254165) (lf 8560280120191559106574) (lf 5973254165) (lf 5973254165)) (node (lf 909391) (lf 8560280160873489334360) (lf 909391) (lf 909391))) (node (node (lf 7969822190145161576596) (lf 138550948364346) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12685058221) (lf 1022439171270885398) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956933029675210) (lf 6936714444521079078934) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 136905573990584)) (node (node (lf 1026919682362613922) (lf 125355869110316) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 12027736550504854519879) (lf 1022435875017654328) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 53332689952801) (lf 7010591498306157215776) (lf 53332689952801) (lf 53332689952801)) (lf 3293461))) (node (node (node (lf 1138699) (lf 3490135) (lf 1138699) (lf 1138699)) (node (lf 1369121227708629008) (lf 9298194954321929224270) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 100949364644900102929432590) (lf 6493947546356924235790) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1117020816129196200) (lf 8191345261806441168952) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 10403111059) (lf 3309953) (lf 10403111059) (lf 10403111059)) (node (lf 855785096552431766) (lf 1022399588314824718) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 119311441748119) (lf 8191093040436098662420) (lf 119311441748119) (lf 119311441748119)) (lf 2007267)) (node (node (lf 6375612439) (lf 1687630) (lf 6375612439) (lf 6375612439)) (node (lf 12819325111) (lf 846764697520144416) (lf 12819325111) (lf 12819325111)) (node (lf 139103053766861) (lf 7969840199041750106134) (lf 139103053766861) (lf 139103053766861)) (lf 8389369917)) (node (node (lf 1384489) (lf 8265123228703135580212) (lf 1384489) (lf 1384489)) (node (lf 7047028807) (lf 1022439173821022268) (lf 7047028807) (lf 7047028807)) (node (lf 123710025179297) (lf 8117540257918819696672) (lf 123710025179297) (lf 123710025179297)) (lf 3309861))) (node (node (node (lf 9887797121270329483274) (lf 3391845) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12282388627) (lf 8412724223781565628506) (lf 12282388627) (lf 12282388627)) (node (lf 8781650092566125265038) (lf 8191075022739054264334) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056429) (lf 8560262131081817030716) (lf 2056429) (lf 2056429))) (node (node (lf 5838675991) (lf 102266661453876) (lf 5838675991) (lf 5838675991)) (node (lf 16711622837) (lf 1044959917650018318) (lf 16711622837) (lf 16711622837)) (node (lf 8120967257) (lf 8560145015501272629268) (lf 8120967257) (lf 8120967257)) (lf 7852564533)) (node (node (lf 10551960982613844475918) (lf 136354072559706) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 104466222612640) (lf 1022421580024102948) (lf 104466222612640) (lf 104466222612640)) (node (lf 52232909938767) (lf 8560289131788860375062) (lf 52232909938767) (lf 52232909938767)) (lf 140204511576254)) (node (node (lf 12416524453) (lf 9298167919530025418806) (lf 12416524453) (lf 12416524453)) (node (lf 15638077641) (lf 1022438074980466758) (lf 15638077641) (lf 15638077641)) (node (lf 1876195) (lf 8117450188125295378468) (lf 1876195) (lf 1876195)) (lf 3424567))) (node (node (node (lf 1187857) (lf 3441003) (lf 1187857) (lf 1187857)) (node (lf 99517816152213) (lf 138553498501216) (lf 99517816152213) (lf 99517816152213)) (node (lf 941365585509941392) (lf 8191201123528620867598) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7315693613) (lf 8191246189211708604484) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214797333) (lf 119858981978166) (lf 2214797333) (lf 2214797333)) (node (lf 9224227824150620029098) (lf 1022439171136667668) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1794139) (lf 7674539171474529533974) (lf 1794139) (lf 1794139)) (lf 7986798679)) (node (node (lf 1351717) (lf 2064508) (lf 1351717) (lf 1351717)) (node (lf 11953940561512800755778) (lf 1022438072832983078) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 122610245099727) (lf 7969849208440028119066) (lf 122610245099727) (lf 122610245099727)) (lf 3178761)) (node (node (lf 26941055082509) (lf 125356808634426) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698504331) (lf 8191020978444014092300) (lf 14698504331) (lf 14698504331)) (node (lf 9003056068993060733092) (lf 8117423167627042734118) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3359043)))) (node (node (node (node (lf 598033) (lf 3211601) (lf 598033) (lf 598033)) (node (lf 8707709974640019669132) (lf 9298122896727891165262) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8117504253868195217548) (lf 5682272792713718054926) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13282196222757367775272) (lf 7969840217733447778360) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 14027202705) (lf 3441021) (lf 14027202705) (lf 14027202705)) (node (lf 93696104730989123407855638) (lf 1022413881831981068) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308438262308438036) (lf 6124994653782087483412) (lf 12544308438262308438036) (lf 12544308438262308438036)) (lf 974965)) (node (node (lf 120409073868947) (lf 119860458373196) (lf 120409073868947) (lf 120409073868947)) (node (lf 1135011022429913260) (lf 1022408385213284378) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9224371956382669815962) (lf 7010510428015306260502) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1040507)) (node (node (lf 3691323431) (lf 139649520484396) (lf 3691323431) (lf 3691323431)) (node (lf 118211393151171) (lf 855787289937690684) (lf 118211393151171) (lf 118211393151171)) (node (lf 53332555800609) (lf 7969840204539308245024) (lf 53332555800609) (lf 53332555800609)) (lf 3408159))) (node (node (node (lf 9597722763) (lf 3277145) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 9298140915524447191126) (lf 1466419) (lf 1466419)) (node (lf 131405666967751) (lf 7674539167076483022862) (lf 131405666967751) (lf 131405666967751)) (node (lf 893003) (lf 7969849227131725791292) (lf 893003) (lf 893003))) (node (node (lf 14161240211) (lf 102266124582956) (lf 14161240211) (lf 14161240211)) (node (lf 11511025036863824265240) (lf 1022408384407977998) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122609976631447) (lf 8117360107336654782484) (lf 122609976631447) (lf 122609976631447)) (lf 2056403)) (node (node (lf 1812127759) (lf 119861129461846) (lf 1812127759) (lf 1812127759)) (node (lf 139650796044470) (lf 1022425977802244128) (lf 139650796044470) (lf 139650796044470)) (node (lf 1135030266232520908) (lf 7969849206241004863510) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 1139548161054703804)) (node (node (lf 7046766631) (lf 126455917625396) (lf 7046766631) (lf 7046766631)) (node (lf 5973352521) (lf 1022431477373730878) (lf 5973352521) (lf 5973352521)) (node (lf 123709890896033) (lf 8560289137286418513952) (lf 123709890896033) (lf 123709890896033)) (lf 3309863))) (node (node (node (lf 94567664820362) (lf 3408231) (lf 94567664820362) (lf 94567664820362)) (node (lf 1482805) (lf 125358956118106) (lf 1482805) (lf 1482805)) (node (lf 53331750412361) (lf 7010510423617259749390) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056431) (lf 8191237178713918963774) (lf 2056431) (lf 2056431))) (node (node (lf 118209782161559) (lf 119858847760436) (lf 118209782161559) (lf 118209782161559)) (node (lf 16711622809) (lf 1022408384810631188) (lf 16711622809) (lf 16711622809)) (node (lf 136904298930391) (lf 8191246162823429537812) (lf 136904298930391) (lf 136904298930391)) (lf 16712114357)) (node (node (lf 1297089471455625232) (lf 1835104) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 4765294659) (lf 1022435873675477028) (lf 4765294659) (lf 4765294659)) (node (lf 6376087631) (lf 7674566195271317061658) (lf 6376087631) (lf 6376087631)) (lf 8523817057)) (node (node (lf 15637881001) (lf 9150620988537844842550) (lf 15637881001) (lf 15637881001)) (node (lf 5302231115) (lf 1022438075651555408) (lf 5302231115) (lf 5302231115)) (node (lf 57731139018789) (lf 6936768496512700645414) (lf 57731139018789) (lf 57731139018789)) (lf 3227961))) (node (node (node (lf 5435957263) (lf 3285391) (lf 5435957263) (lf 5435957263)) (node (lf 134702591025317) (lf 138553766936676) (lf 134702591025317) (lf 134702591025317)) (node (lf 712787) (lf 7969849201842958352398) (lf 712787) (lf 712787)) (node (lf 16980484325) (lf 8191345268403510935620) (lf 16980484325) (lf 16980484325))) (node (node (lf 5972959257) (lf 136351656640566) (lf 5972959257) (lf 5972959257)) (node (lf 9224227823600260169882) (lf 1022407285433204758) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825608357357961290) (lf 8559982887014198624278) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 8121147497)) (node (node (lf 10773348923201055662114) (lf 139654889193596) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 112163609419970) (lf 1022420481317765168) (lf 112163609419970) (lf 112163609419970)) (node (lf 1008928926708973774) (lf 8117540254620284813338) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3293449)) (node (node (lf 97318390292645) (lf 8265069198701746569292) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 8117288045344570212364) (lf 44535388872717) (lf 44535388872717)) (node (lf 108203214782563847118798918) (lf 8117459196424061763622) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3293509))))) (node (node (node (node (node (lf 548899) (lf 3293511) (lf 548899) (lf 548899)) (node (lf 97318390243469) (lf 119860458373196) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301387) (lf 7010609501709550452748) (lf 121510062301387) (lf 121510062301387)) (node (lf 128108608413863) (lf 8191345251910836518950) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5436088337) (lf 3473779) (lf 5436088337) (lf 5436088337)) (node (lf 9002857885867424759956) (lf 139654620758136) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 8191237152325639897102) (lf 14430134419) (lf 14430134419)) (node (lf 15906480301) (lf 8191345269503022563398) (lf 15906480301) (lf 15906480301))) (node (node (lf 14563877015) (lf 117660227125306) (lf 14563877015) (lf 14563877015)) (node (lf 68723570810925) (lf 1022421579084578838) (lf 68723570810925) (lf 68723570810925)) (node (lf 122610379350227) (lf 7231844335302459260950) (lf 122610379350227) (lf 122610379350227)) (lf 113643491687329514818043960)) (node (node (lf 125905692565667) (lf 7600977387255553949740) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630279) (lf 1022439173015715888) (lf 1630279) (lf 1630279)) (node (lf 53332690051161) (lf 8117306070738196004896) (lf 53332690051161) (lf 53332690051161)) (lf 3260685))) (node (node (node (lf 1253521) (lf 3391829) (lf 1253521) (lf 1253521)) (node (lf 4228177935) (lf 9371927887421373104206) (lf 4228177935) (lf 4228177935)) (node (lf 1695823) (lf 7674521152677973508110) (lf 1695823) (lf 1695823)) (node (lf 136904835915945) (lf 8191210153817619808312) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3422724115) (lf 3383707) (lf 3422724115) (lf 3422724115)) (node (lf 101717107859607) (lf 1022425976460066828) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232641372183) (lf 5903651739295679725588) (lf 52232641372183) (lf 52232641372183)) (lf 974931)) (node (node (lf 119859250946186) (lf 136353133035596) (lf 119859250946186) (lf 119859250946186)) (node (lf 516155) (lf 1022435873004388378) (lf 516155) (lf 516155)) (node (lf 8389369947) (lf 7010591492808599076886) (lf 8389369947) (lf 8389369947)) (lf 2056411)) (node (node (lf 127004935774371) (lf 9371783757939645825076) (lf 127004935774371) (lf 127004935774371)) (node (lf 1035945575462789314) (lf 936852083230507068) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 53332287299617) (lf 7969849211738563002400) (lf 53332287299617) (lf 53332287299617)) (lf 3211553))) (node (node (node (lf 11476787339) (lf 3440987) (lf 11476787339) (lf 11476787339)) (node (lf 3691405331) (lf 8486529212276024311894) (lf 3691405331) (lf 3691405331)) (node (lf 131406606491847) (lf 6493974567954688507918) (lf 131406606491847) (lf 131406606491847)) (node (lf 909355) (lf 8117450201319434911804) (lf 909355) (lf 909355))) (node (node (lf 98966248267922) (lf 125355869110316) (lf 98966248267922) (lf 98966248267922)) (node (lf 136901614297269) (lf 855762001170251790) (lf 136901614297269) (lf 136901614297269)) (node (lf 972895731106496662) (lf 8117414150532183326740) (lf 972895731106496662) (lf 972895731106496662)) (lf 2007157)) (node (node (lf 6375858203) (lf 136353804124246) (lf 6375858203) (lf 6375858203)) (node (lf 12819308705) (lf 1022439171941974048) (lf 12819308705) (lf 12819308705)) (node (lf 53332690034767) (lf 8191246163922941165590) (lf 53332690034767) (lf 53332690034767)) (lf 8523800687)) (node (node (lf 7046832169) (lf 9371783759039157452854) (lf 7046832169) (lf 7046832169)) (node (lf 14027399367) (lf 1022431477776384068) (lf 14027399367) (lf 14027399367)) (node (lf 1013431976446263456) (lf 8560081973902582349860) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3522863))) (node (node (node (lf 139279) (lf 3178857) (lf 139279) (lf 139279)) (node (lf 33538930286613) (lf 9372063002007264231514) (lf 33538930286613) (lf 33538930286613)) (node (lf 123709085573325) (lf 8117360104038119899150) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056395) (lf 8117540274411494113342) (lf 2056395) (lf 2056395))) (node (node (lf 117659959230615) (lf 136351522422836) (lf 117659959230615) (lf 117659959230615)) (node (lf 94905178124558541550665754) (lf 1022421578950361108) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136904298930329) (lf 8560262109091584475156) (lf 136904298930329) (lf 136904298930329)) (lf 8523817079)) (node (node (lf 2617548835) (lf 136354743648356) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 1022418281623388198) (lf 13624729795) (lf 13624729795)) (node (lf 8523604047) (lf 6494001596149522546714) (lf 8523604047) (lf 8523604047)) (lf 3162371)) (node (node (lf 352267) (lf 9372080996614564446262) (lf 352267) (lf 352267)) (node (lf 13758980291) (lf 1044959922616074328) (lf 13758980291) (lf 13758980291)) (node (lf 130307766132901) (lf 7674674288259443916838) (lf 130307766132901) (lf 130307766132901)) (lf 3391803)))) (node (node (node (node (lf 1597579) (lf 3457357) (lf 1597579) (lf 1597579)) (node (lf 130304007577741) (lf 125358016593996) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724033677) (lf 8191291194421656813580) (lf 114912724033677) (lf 114912724033677)) (node (lf 1071983720075411622) (lf 7231979457584931782704) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 11879456911) (lf 3424633) (lf 11879456911) (lf 11879456911)) (node (lf 1499191) (lf 124807724097604) (lf 1499191) (lf 1499191)) (node (lf 6241804309) (lf 8117540248023215046670) (lf 6241804309) (lf 6241804309)) (node (lf 909415) (lf 8191345275000580702288) (lf 909415) (lf 909415))) (node (node (lf 12416458905) (lf 126456320278586) (lf 12416458905) (lf 12416458905)) (node (lf 103916399665325) (lf 1022435872735952918) (lf 103916399665325) (lf 103916399665325)) (node (lf 122610245066955) (lf 8191075027137100775446) (lf 122610245066955) (lf 122610245066955)) (lf 136904835801273)) (node (node (lf 125906229502117) (lf 8265123224305089069100) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027664488512367419458) (lf 1022421581366280248) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 6510338137) (lf 7674638256163890004000) (lf 6510338137) (lf 6510338137)) (lf 3195157))) (node (node (node (lf 1646745) (lf 3408215) (lf 1646745) (lf 1646745)) (node (lf 11142328850567661928462) (lf 9371954909019137376334) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 52232104501263) (lf 8559964868217642598414) (lf 52232104501263) (lf 52232104501263)) (node (lf 1117020816129425576) (lf 8117540271112959230008) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10403094675) (lf 3506559) (lf 10403094675) (lf 10403094675)) (node (lf 855785096552530086) (lf 1022439170599796748) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 103367511432038939215052822) (lf 6936696429023057936404) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 679987)) (node (node (lf 6375612443) (lf 119860592590926) (lf 6375612443) (lf 6375612443)) (node (lf 8523341879) (lf 1022408385615937568) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 8560117995003019984918) (lf 8389369933) (lf 8389369933)) (lf 8389566525)) (node (node (lf 1035927981128999074) (lf 113261777895476) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 4899528773) (lf 990895278759051324) (lf 4899528773) (lf 4899528773)) (node (lf 123710025212113) (lf 7969930276531855818784) (lf 123710025212113) (lf 123710025212113)) (lf 3178789))) (node (node (node (lf 1155085) (lf 3318163) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 9150621006130030886998) (lf 12148170899) (lf 12148170899)) (node (lf 8191291231262545068174) (lf 7674566188674247294990) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 109412288176133264657432618) (lf 7969930291925018607676) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12080840853) (lf 138550008840236) (lf 12080840853) (lf 12080840853)) (node (lf 136901614297257) (lf 1022435872199081998) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510288983) (lf 7969849205141493235732) (lf 6510288983) (lf 6510288983)) (lf 1024117)) (node (node (lf 6375858191) (lf 125358956118106) (lf 6375858191) (lf 6375858191)) (node (lf 12685025441) (lf 1022418281489170468) (lf 12685025441) (lf 12685025441)) (node (lf 6510338135) (lf 8191327228716233981974) (lf 6510338135) (lf 6510338135)) (lf 140203773386943)) (node (node (lf 12416524455) (lf 9150548930943806783542) (lf 12416524455) (lf 12416524455)) (node (lf 14564270277) (lf 1044959921273897028) (lf 14564270277) (lf 14564270277)) (node (lf 843875) (lf 7010609514903689986084) (lf 843875) (lf 843875)) (lf 3473717))) (node (node (node (lf 113259362508938) (lf 3342697) (lf 113259362508938) (lf 113259362508938)) (node (lf 93091568025196665124454420) (lf 126458870415456) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709085556937) (lf 8191183109130111352846) (lf 123709085556937) (lf 123709085556937)) (node (lf 1941613) (lf 8560280146579838173246) (lf 1941613) (lf 1941613))) (node (node (lf 2214797335) (lf 112162400469046) (lf 2214797335) (lf 2214797335)) (node (lf 105016045559963) (lf 1022431474555158548) (lf 105016045559963) (lf 105016045559963)) (node (lf 1117012018962432152) (lf 6789095455934860443670) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 8523800679)) (node (node (lf 11476983971) (lf 136354877866086) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 1022425978204897318) (lf 1613893) (lf 1613893)) (node (lf 123710025162959) (lf 8191183115727181119514) (lf 123710025162959) (lf 123710025162959)) (lf 3514795)) (node (node (lf 837764100167843978) (lf 119859250413626) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14698537163) (lf 1044959923018727518) (lf 14698537163) (lf 14698537163)) (node (lf 134705543946405) (lf 8560136018197622521894) (lf 134705543946405) (lf 134705543946405)) (lf 3522875)))) (node (node (node (node (lf 106663500726410) (lf 3457359) (lf 106663500726410) (lf 106663500726410)) (node (lf 8707709976289488486564) (lf 139651667968076) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121509793800333) (lf 5903624714399380570126) (lf 121509793800333) (lf 121509793800333)) (node (lf 66527500738633) (lf 8117540266714912718896) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14026940557) (lf 3375485) (lf 14026940557) (lf 14026940557)) (node (lf 30239992635415) (lf 1022401787203895308) (lf 30239992635415) (lf 30239992635415)) (node (lf 6241689621) (lf 8560289127390813863950) (lf 6241689621) (lf 6241689621)) (node (lf 17114718439) (lf 8560289168072744091736) (lf 17114718439) (lf 17114718439))) (node (node (lf 1269787) (lf 139650460008506) (lf 1269787) (lf 1269787)) (node (lf 16980091061) (lf 1044959918186889238) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956933029675162) (lf 7010501420816051503126) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1121530463204868280)) (node (node (lf 1026919682631049378) (lf 126455380754476) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12027736550504854511682) (lf 1022438074040942648) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 6510338081) (lf 8191183119025716002848) (lf 6510338081) (lf 6510338081)) (lf 3162391))) (node (node (node (lf 1006739467) (lf 3539287) (lf 1006739467) (lf 1006739467)) (node (lf 11879686313) (lf 138552290541646) (lf 11879686313) (lf 11879686313)) (node (lf 100949364644899552838074382) (lf 6789095451536813932558) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1117020815994978472) (lf 8560289150480558047288) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 12013723795) (lf 3342721) (lf 12013723795) (lf 12013723795)) (node (lf 855784546461073558) (lf 1022401787338113038) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122610110881991) (lf 6789149498030877360148) (lf 122610110881991) (lf 122610110881991)) (lf 2007251)) (node (node (lf 4228128783) (lf 136353267253326) (lf 4228128783) (lf 4228128783)) (node (lf 17114325179) (lf 1022420480244023328) (lf 17114325179) (lf 17114325179)) (node (lf 139103322218701) (lf 8117414151631694954518) (lf 139103322218701) (lf 139103322218701)) (lf 114852565098911132447113276)) (node (node (lf 2751782949) (lf 119858847760436) (lf 2751782949) (lf 2751782949)) (node (lf 5436416069) (lf 1044938474623098940) (lf 5436416069) (lf 5436416069)) (node (lf 123710025113761) (lf 8191327234213792120864) (lf 123710025113761) (lf 123710025113761)) (lf 3326245))) (node (node (node (lf 1207006484530069517) (lf 3424613) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 12550824099) (lf 123159932829786) (lf 12550824099) (lf 12550824099)) (node (lf 8781650092016033906830) (lf 8560009904213916385294) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1941707) (lf 8191345264005464424508) (lf 1941707) (lf 1941707))) (node (node (lf 5838921751) (lf 112162266251316) (lf 5838921751) (lf 5838921751)) (node (lf 136901614280873) (lf 1022399588717477908) (lf 136901614280873) (lf 136901614280873)) (node (lf 66526963769417) (lf 8191237155624174780436) (lf 66526963769417) (lf 66526963769417)) (lf 958517)) (node (node (lf 10551960982613441822734) (lf 138553095848026) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 104466222547104) (lf 1022424878559035428) (lf 104466222547104) (lf 104466222547104)) (node (lf 69825364451415) (lf 6789122479731647971354) (lf 69825364451415) (lf 69825364451415)) (lf 1148555359906676926)) (node (node (lf 15637749925) (lf 9371954895824997842998) (lf 15637749925) (lf 15637749925)) (node (lf 15638143177) (lf 1022439174492110918) (lf 15638143177) (lf 15638143177)) (node (lf 1892579) (lf 8117504231320823922724) (lf 1892579) (lf 1892579)) (lf 3473719))) (node (node (node (lf 1140973581) (lf 3457387) (lf 1140973581) (lf 1140973581)) (node (lf 103916265447589) (lf 139653010145376) (lf 103916265447589) (lf 103916265447589)) (node (lf 1008921229322158224) (lf 7231979438893234110478) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8389501005) (lf 8191291225207982391364) (lf 8389501005) (lf 8389501005))) (node (node (lf 3825410069) (lf 125356540198966) (lf 3825410069) (lf 3825410069)) (node (lf 9224227824150620029082) (lf 1044959918052671508) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52233044189211) (lf 7969687076654419230742) (lf 52233044189211) (lf 52233044189211)) (lf 7986798647)) (node (node (lf 55528357404707) (lf 2080894) (lf 55528357404707) (lf 55528357404707)) (node (lf 112713432342723) (lf 1044959919260631078) (lf 112713432342723) (lf 112713432342723)) (node (lf 140202699612375) (lf 8117423161029972967450) (lf 140202699612375) (lf 140202699612375)) (lf 3211529)) (node (node (lf 59927477755949) (lf 126456320278586) (lf 59927477755949) (lf 59927477755949)) (node (lf 8043708269824413548682) (lf 5903633720499123699724) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9003074083391570215076) (lf 8191210143922015158310) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178821)))) (node (node (node (node (lf 335897) (lf 3244369) (lf 335897) (lf 335897)) (node (lf 8707709976289488437388) (lf 9371909873022863589454) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707800064226900869260) (lf 5903633721598635327502) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13282196222757233557544) (lf 8560136028093227171896) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 7674638256168252850316) (lf 3473789) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 93696104730988573316399126) (lf 1022418279878557708) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1761367) (lf 6789077440436839301140) (lf 1761367) (lf 1761367)) (lf 958563)) (node (node (lf 120409073868939) (lf 123158993305676) (lf 120409073868939) (lf 120409073868939)) (node (lf 1564735) (lf 1022413882771505178) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 7674593214670058078230) (lf 1810525) (lf 1810525)) (lf 1007707)) (node (node (lf 6912548903) (lf 100067638165556) (lf 6912548903) (lf 6912548903)) (node (lf 127008023044291) (lf 1022421581634715708) (lf 127008023044291) (lf 127008023044291)) (node (lf 6510321745) (lf 8117414157129253093408) (lf 6510321745) (lf 6510321745)) (lf 3440927))) (node (node (node (lf 10403029131) (lf 3293529) (lf 10403029131) (lf 10403029131)) (node (lf 3691421747) (lf 9371927891819419615318) (lf 3691421747) (lf 3691421747)) (node (lf 114912858267791) (lf 7969687072256372719630) (lf 114912858267791) (lf 114912858267791)) (node (lf 892971) (lf 8117423179721670639676) (lf 892971) (lf 892971))) (node (node (lf 7748434236364146507923) (lf 112161729380396) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94300641405253634983526424) (lf 1022413881966198798) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 118211661586583) (lf 7010591491709087449108) (lf 118211661586583) (lf 118211661586583)) (lf 1859795)) (node (node (lf 4228079639) (lf 123159664394326) (lf 4228079639) (lf 4228079639)) (node (lf 12819341497) (lf 1022431475360464928) (lf 12819341497) (lf 12819341497)) (node (lf 138553297944780) (lf 8117423158830949711894) (lf 138553297944780) (lf 138553297944780)) (lf 1139548161054572732)) (node (node (lf 3288670245) (lf 136351522422836) (lf 3288670245) (lf 3288670245)) (node (lf 7047094345) (lf 1022435875420307518) (lf 7047094345) (lf 7047094345)) (node (lf 123709622460577) (lf 7010510435711887654948) (lf 123709622460577) (lf 123709622460577)) (lf 3326247))) (node (node (node (lf 112159850864778) (lf 3424615) (lf 112159850864778) (lf 112159850864778)) (node (lf 33538661834789) (lf 126458467762266) (lf 33538661834789) (lf 33538661834789)) (node (lf 53331750412305) (lf 7674593210272011567118) (lf 53331750412305) (lf 53331750412305)) (node (lf 1958091) (lf 8117459209618201296958) (lf 1958091) (lf 1958091))) (node (node (lf 118209782145171) (lf 123157382692916) (lf 118209782145171) (lf 118209782145171)) (node (lf 9150418326558640242840) (lf 1022413882368851988) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 123709622509721) (lf 8117504222524730900500) (lf 123709622509721) (lf 123709622509721)) (lf 16980549861)) (node (node (lf 15100813465) (lf 136354475212896) (lf 15100813465) (lf 15100813465)) (node (lf 97322144410151951708749891) (lf 1022438072698765348) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 8523604059) (lf 7969714100451206758426) (lf 8523604059) (lf 8523604059)) (lf 8389599329)) (node (node (lf 1400875) (lf 138550679928886) (lf 1400875) (lf 1400875)) (node (lf 6107537483) (lf 1022439175163199568) (lf 6107537483) (lf 6107537483)) (node (lf 107598678076773038304280644) (lf 8117360117232259432486) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277113))) (node (node (node (lf 2214731789) (lf 3482023) (lf 2214731789) (lf 2214731789)) (node (lf 134702591025301) (lf 139653278580836) (lf 134702591025301) (lf 134702591025301)) (node (lf 745555) (lf 8117423154432903200782) (lf 745555) (lf 745555)) (node (lf 15906676941) (lf 8560280149878373056580) (lf 15906676941) (lf 15906676941))) (node (node (lf 5973155865) (lf 138550679928886) (lf 5973155865) (lf 5973155865)) (node (lf 1548349) (lf 1022408384944848918) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357961242) (lf 6125039690877872898070) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8121032793)) (node (node (lf 10773348927599102173218) (lf 98967589650476) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1026932878649893058) (lf 1022424879364341808) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1144037465621479638) (lf 8191345245313766752282) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3326217)) (node (node (lf 103915728511147) (lf 113263388508236) (lf 103915728511147) (lf 103915728511147)) (node (lf 51132727140365) (lf 8191093036038052151308) (lf 51132727140365) (lf 51132727140365)) (node (lf 108203214782563847118798886) (lf 8117504232420335550502) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342661))))))
set_option maxRecDepth 524288 in
private def p31559 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10ca168c2d119c13aee16880dd056517c636d8ebb0be13f9e06e8fdc9fcb13146d6c6b70e29361e6d685dd1b0d3f8e26484c506d20e927f0c5c91f5b13947d64fd79fae24a27efc107020a1c527eec4e309913f6e00880b5035a0ada670c2cf006533766708c1b085633727eccd611a1a04f46294fd78a4a255a7eac5cf0d1e1bdc0d085fe9fa703dc7984fd18d6e12d438a47cb8b9a214c3e585e104da184415c87128f9f1f3c3e0c87f0f813f3e35c87129f9b0f847514fcb871a2f5a7e4c1a11bc93aae0f28eaa83ff07fc3364fc78902155c27f481790fe205a7c3c72103ca3e1a7e2c5bf02c53f0e136885990b221fc3e74fc18f8a1faa76dcedb0d613efe2b785c69f7b06dc5bb4fab9f5600927ddc0251f56015a7dcc2cd066a0aba7dbc4dd0e21217e1668712902b217c44888149f6b09441574fb390fe21623bcc88d0ef200927d8c857112222727d7c10500651e5e44987969f5b139c01948839136220c358478f912a1e3a7d5c7830eed3ea63d4815c940714bc5014a099412283629085251419282652c852b14111f5644887d49f4f1b54442c891110a1ac241dc88d10753e667d38f9914793e9e2ab856114493e9643087ea8bfb1bd42548f490bf9207640e8783912a1e0a7d1c111013200ca7d0c3d30e213e7e04d80329f3b0c0c4b44f9b812200ca425c1130065049e3788557090213fc42588510fda22bc17486470e990496093800b02493e662ad8a1c9f2f078c18282e89f2b0adc1578831816a041407147a18e3e090c08d8eb909fe1e7e3f787f3109910d63d084350b4a16ac2578155106222443cf47a1902a205c448887f10621e8425785a902a93e4e39286970ea53dfe37c8f7e9f2322444184f8f90a220627c6c09d00653e2e3f987ee90c321fc4304f438c9e3d0c3f54f3f8e420c9479f4f898e42090c7c3c32305c93e1676988969f0712042a284fc9e97173c7a54f818cc61afc28d4f7f81ae0a7a7bec38d0bf93dee3948251066a0bf27bcc3e508353dde1e880329d3b1ca474d82fb1d3a095c7bac2591eb53b2e394873f0e821ae4765477b8ef6009274dc7290cd607ac0f68e9a8fbb22343ee47e1909e1f827b9c481095521de43b864e9ee314cc39f86b70a293dbe06b806b02a90fae39486c304ae09641f5851c91331ca428b86c305f91db63b688989ecb3d944184843914e210a767c729023e0fd4767872903da047c17d4f6d805600bc0b14f6b81ae35027b4c0b501d113b626784aa89d313a401784ec9ecf1ca419b87549ecb224445543ed87e20fb400b46018b9e18027b1c5d70d320e843074f6183a2072c2f948718bae176c0d647738ee621c43274f5f90963a7c772476f8ede212a7aec89b10893d6e1fa83ea9eb3012c08e83eb87e6005a1f3c3eb07ce005a768ced110893d5e00981229e9f3d3c4554f558bb2176c00b480f90fe203a75fc5371d7d3c3e3438f0e9ea711fc29284fc9ea3175436f867d0be51f1e2ea86811e1d1dc63b887c69e8309441868f409e9f224442f4f4d83ca08aa439c8730c9d3d2e1c686009e93218443f88329e8f1d3479a822a9e8b193c4248f4390fe21da7a0c6610cba0cd417a4f3f84860b9279ec1e504860bb279dc10701c13ce642188a7112d1f1643f87c49e6f1c740f2832904621d3479ac7c510fe22b2799c07300e2002c01380e29e630b0401287df0ef721f43bd4f2f86c20e92796c60503590a360e5816903290a0e14186b905193cae0e681aa9e53082c02e4f278906145a792c0b301621b12791c01b1e4300e40284f1f84960bd278ec2490561031e1248255018d3c6e36e80ce9e3302f4288848c9e2f042c0194f1582d2064c0c886e3050d3c4e0b481929e23075c319436786ce0f941d14445839a072c10b43a9888a18bc1d483a708760d8420d462f878a0f1c20d4445888a18ba787c72903d219b2786c1cf00653c2e05780c69e13071415e4f07815e3c1608580c69e070f1c21d84769e030f2c0194eff8bae3bf639286c49df7084402e4ef980ba017c34382169def0bbc09047b1912a1ec277ac1cb02d206ba779c1cd0361200644988009de311bc01947e785da055c3f3889b0f391f9638d87e50fda1dcc3b78897109613fc28086a10c7a1cda777c32700d6054a776c03f1dd7025402f4ee98e4619f436f873c9dcf0b6c16e80329dcb1c7437983310e993b8e1ea80329dc31b3c38e86f108fa3b7e76e8737112e1dcc3f2888105ca192c3584edd8c7218fc35882e51db7221444887e89db302b40664eb38e4e15ac7594ed7804e13aa76ac8110c9e1dbc43c4ea589061c9c752851d07e60e92769c8a70fc9069612982c9034a0aba768c76d11513b3e361851c9d333a6428e4ecd8e5207a418582f89d53173436a86751d513b2e32c82f49d931a0c29c4ec784960a2a762c84308fe0dcc3b9882509313b0e2ea85f09d831c9c1f4851a9d7f1a0c3a04ebd85aa0a1a75dc3cf0e213ae608d82ec9d6f035c0a84eb58e4e120c2ba8eb387de1452758c727090615d41f7851c9d5f22a4756c89b0fcd3aae12082e49d5305e42f14ea78236079427f86af05d93a961f784830a3921ce44d88729d471c7c23f852709f93a8638f811b05d1229645388a49d3f1dbc4574e9d8a361b0c17d4e9b8a363a66244848b002d18be1b383aa886315341ee838d086118b631680310c5d) (ReplayFast.packedGroup 6 0x432611f89a2a18f035c7b950c58f4213fc32590629d7b1b7475e50c38cd6086a860c0d70df23dca219c3e100d61a5421950bf84860b9a3f2c7e505cd42f608380e6a177024c20f50b9928a244424081e50f4142de1f2857ca16b073c0d850b3805200b40b150b18c2217ca857c6510ea542b635c87530cc20bd2854d0a912b942ae0d08deca15325d4853c75f12e542960138478a147092c14350a19a9e04c4648509f8206038284ec1e905e9426e12586c4a13307a484850978082017284ac10f006540461f49010a1270e84226509186123c7a847c36506f9423634b8750a1171b5c4424f659eca12aa844cfb30bbd421e3088710a10b188483f50838ede13fa83fc6090c1a19447b0907ea10305b40c8507f835605a42f9507d83360e1c307507b86c20e8a415c673099e1b4c23e852b06e61264201880f105541e631290790e2120d641a8874a06714dc81950798d2e0f241eb8608a0ef074431b507589ca1894388507383a206aa838c171035541be241839909b6130a836c67d0dbe1cea835c3c907961c42834c04708a117c631485f0a0cf19fc1bd8ec2a0cb220c45450638ede21d2821c37320854186022806ca0bf1b64805905d87ae1c5282dc0b520b30414070505780260e9282ac33f0e79414e0b08ee6a0a307743184f8f83d20bea431c3e1090221744318f5d1f1e20d42828437027a12c2827c38d0d1a0f847518849102e41360358436a0973d7475144a989523e4442347c98f921dda3f7c32b0fde2112824c1790f95411e0228072a08b184c79bc6731e6d38de38186ff1c6d3a5e74b8e30a08714947f4887aa08314dc2e2503f831e0a1281ec8a91eba21ea79ccf390e6d40ee33c8736a0731b74143503781b21e5c3b55035805a138c38c8f3d0e2940ce341873aa0630114037502f8cae1cea816c0b5024140ae23383e5089940a62668718a04f09041765025893220b442d50238d0614d439d443188b610c2810c30d1dd1407e1f785330a2940760488070a01b0f848068ea2a037205c42450198d061cf274bc7011d2d405e3418740a02b1204294901387be13f2808c5310a29403e34d85730ea1403642488170865402e36c8712a013076c318500788fe40161f084fca00708e411b80329fd312647edc829108d3f1e1d28fb9802603827cbc0b501c13e0e3bb8f7d8f9208d27b8c4c90986121c0704f538ad2120c28a4f4783b63cf636d86309e6f0dcc2ef4f198ce21cda77bc09902c53b7e0f282ec9dbb1a6c3a84eb9811e01c2755c1e110ed113e32f844e9d4f0d841d34e9f8ece1daa43dc3df10f51f2e36a87ca886b154421a4e998e3a3d1a3f3c7210fcd22de1938ea6916b1c6c76f48a78baa3fa212ac2551fb517f62e785fc8f430c8c3d041278e42049a44dc7271d3118ee31d8edc8be317542f848958dea3df2449c7271ee122463498f36911f1c8475c44318d1a10c2446c4071d3d17fe2e785fe91171c84755488984a23ee2443c71d1f8d22063908f9690ff1c7c7c1487d86423cf243dc71f1ea521ae2598f1890ab00fc77b42e98e420ba22efc5cd0bbd209e44d882690a3226c42a47f5914e1fd21afc8a706bd1ece43e87b28f0f21f43c3482190fa21aa402c87d10411fee43e88048fe722343fd4791911a1e423ecc7f30fb11f463f987d08f4b1fcc3d2483590a220d2416c8511059204642888108f4721443d1487790fe21da42bc891111d1f3644887cc9053224441447ff9122215a3f8c7f10ffd21be3f8886e90831fc442048238fe2208a436c7f1116d20263f88808909f213c43647c9909e1f223dec84f0f791ed642787b490f3213c45a4769912a1da23fcc8950ff11d9e44987668f73224c3dc46b191161ac243ac8890d61202e44386b08feb2204358464f90f6193a3bfc8790c9d1df643a864e8787202c1e1435f8fea0d7a012c77f00491dde3be80248eeb1ddc012476b8eea0092004c76b00111da63b480088fdf1fbc3f988b10e9921162af832b02360b9c357871d05d2193435486470e9a22a444d88450a090b9639082e485db1c8417642e78e420b9a175c72105d51cde38d87368e9b1c743a645018e3e1402282c71f0a0913f638f84fc89ff1c7c27f45038e3e140a2f0c5cd0bc1178e2e685e29e5b07347965001839606aa794c0951e513d862ea8f609d7f1c8c75f4f278e4e3c9a78fc7291e3d3c4e0e58f129fff00fc77d47558e4a1d523a9c7250ea51d4639287508eaf1c943ab45198e4e146228bc7270a2d0bf639482fc8a3b1c9c28e45158e4e145228dc7270a351cfe391873e86db17641b6460f8bae183a2f9c5d50be517d62ea85f48c1b175c306460b8bae182a304c5d70c110bd639482f485ef1ca417b42f98e520be217dc72905f517de2ea85f68e871c8c3a147418e461d0239ec7230e791cee391873a9fd71c6c7f54f818e4e3e027fec11b0fca3a823b3c767001101267e08230808f01b402380490cd93fee01280c30f1e1dda7fcc56d02493fde28581249feb0e9c2ec83690d893fce36280bf0099393e33281ed03d61b14242c485090e005a6cdce4f1b3616946ce4e4f8b5616a4727404d8cca198c0268f549d3f10e42d784728bff1a2c2ff48198e3a1a44219874d1d3e20627f8c6b50e213fbe21c85829fdb19d40fdc17903f53fae38f871d14d13fa62ed8665032a0862670c3dd08b6)) (q (ReplayFast.packedGroup 6 0x25dc3b788af1092205c27a856f21b2393c35b86b9209a0cd4887504d85ee0bd40f68123016a131c1c389350d224132727c30d0e46393c887d10311f53d0627a857f1e821602727c251066a393c17a510b89fa0f7c4924f4189ea3d0447d830d12ee1c7c27a851f0a721a0c894873d221e1b6486bc75d12e53fae34c83a10c113d061868ee904a20cd47a082f705ea19640f6873d0d6e1b648958123059202d412a83a10c12131c4ccc3d70c6d26560bc86d50bc107ee36989ba83ef262c0fb81fb0f81228632682ec8f8311fc88541fb92ea13d4888851f223616b42d88999113e1f0488389bf04a20cd488482cd0e2a0d541ac86db05fe08cc4ca847f09fe13f486b864d12ca07ec47241f7931607dc7f5911b0b5a15bc27a9111109a3e2c3b788a1225e22bc88389f91512294c19586f1226b1a4c3a6512f8a3e0b3487b87150d8e1b6c8978974a24f0c0c4455039849240e27f5c4f522221dbc450911b0b5a16c44ba89998a3e3fac4cc49bf866a0b1418483549333094419a91090a3e1b3c89a82ff06aa0b144df89989fd7094419a9109059a1c541aa86cf0db60bfc89341f789ea44444c585810b5a16c47f5913713f207dc51b51378a3e441c3b788a1109a3e2c16690f70e2a1b3c36d912fa1ea1cdc33889f5108a29fa87ad11f122126fe12389c30eb226fa7f5c4f522221dbc450851f1fd643d41998a88a1eb094419a910921ea44bc36791358e6e19e44ccc99d0eb22662897c2cd0e2a1b3c36d9127932a1cda87ac33505fe0d5416691069fd73fac87a51098616427287ac3350ede22bc42487c5151228dc348874d0dce2a1444482cd03360d64119806b045d3fae7f58934a09f0b341aa4feb8ede228442487c51fd625dc88286cf059a1cdc38a86710db625927f5c33504a20bfc17a835703be08cc869498b93160a3c27a851f1fd608d487a904f0af6442408d9112a213147c4f684812211413e28f904ea1eb1c7c4268f8b21ea0a3c27a8feb132f244411ac337061a42b4857873c83ef21347c591230d5a0c9c0f28ea10f4a212440b87c50e3e0f8411a90d303ee3aaa4c5c8fb06721d4c34d86890ca23e4c4cb898b0a3e413c424884d0f4a3e2c488912f224d44ce16686d90e2944be894851f209e21347c5912ea2631ba4442512fa24644b612088e4a2570ac41aa835301ba3bda894c6e1062e1cf2893c8170f8a1c7c5408a37064e07942e783e100d608d4750887703ee08b2892c2530359448e19381e5111d44861638714a23f0c0c47247c984920b1c1424235864e079408d83e10d2a01ac2198eef086e434c0ab8231010e0ec40dc823501de1f2288ec11b05d5265e47d83390ea61a6c7c9911d0ae2265a827d1130236401c4f5499792da24d48278944931723ec4c5833b04a2147c7c987530cc21a2434d82fd022e444c42488171e8213d45408a370a760f840358571086e0e34529498d82f209b24c5c8fb0676147c7c987530cc21a6c88e85711315262633b8988931723ec12882fd022e444c3b788a105ea0bfc18586cf0e6e19e44c58997209e263288ec72b223713d429d49958ce219e44ca511986e6178a88bc18f051544561f08695086d444e23f84fe85e30bc436250eb84860c8c875511183ce25d2873c1a11efd40fe3ec86b08c9f01ac1ee82310ee2193a3d0c6e3207d079e4a990e711f6079c19887451fd60cf43d0510fa1d226e2873c1e7220a079c38d851f11f61b3c873510d89ba43da873c47f21d22394184824b0dba0b54143869301823b9445588290936133487b50938d32424a862c6e31d85421636d90849efb192427e42478da219e487341e792ee3fac12381e68f4343740928d7883cf147c47d8755211a3b743a8831f0d121b3c0f381e5071711fc3d041e793ee1bdc0f342479fd63d9a122c03d002d079e23f871b218a27dc4f581a107c2401c0358849108e40343e2881710c24394118822f086e3f54122824703ce0784044838b038e3df4004510b8a3e442686e84fe9e3f0cdc18487570cc23c7a7f5c97512a642e47f5853b0b5a23ec4bb910911ca43dc88251098a3e43a2883c977220b1d644b94a878de61bb454351038d263b92880c23f0da2439287fc6911dc942e629d851f11f615c42b990b914c6294c51b80d70df212041f084fd108e1f547c884b1070e0e345408f930d2e183c18f8337033627e4121829ea17342e44a950fd8cee1cda85cd0b911f543ee06b90f989a212aa864c243219143d608d887ca1df43bc4a2893521e225b285cc51f08fe42e2879c6771e7142e687a90f3217143de36e82d50e2943ce19b8f930ea643cc848c661212143d627e83e1126943ce38d88471f2243cc11f86d121ca25b2879d0ef135e26cc4de90f181ae0e3425850ef8dee1be452650ed82020382875c84d0ede3e2c457888f0c8e3b927afc11b0f4213fc3238f5ea1d311fc379823f0dae43a427e86450c92419477250e98de6211c3b78885115e190477249898cf22622873c3070e6d43962e786f71109438e3ad875f150d43863af90df8eb229da86ec11b122129ce3ad8a729d571a5475550db83da0be286cc3e107be27fa86bc1171d9a232a86ac1e3060a3e22869c06b0d2a08b2862c11b04864312868c129025a34f2867c031005a13ca670c06b0d2a3382866c835095513b606b86f908fa13b2865c79f0a01) (ReplayFast.packedGroup 6 0x2bdc1348b9aa477042c0675239969e17745c851a3812e468a7d0c6b507aa3e82835c6b520d548de0ea8194962b2f5c5f284a5162948d60e681aca46702bc918c03f1ea948be2ea85d7245b00bc0168630a4571ad439d5229909a3e2c173522787aa489604e8476a4471b7c3a152218eee1f84784521f851a484c90ec6811d85486e1e484eea4330d841c05217897e1b1290ac1cf035d484e0b48190a423025402e4ddd844e3772907c25703d60bd2906c1090195482e30790730c1148262fb81d71d85481e343821ca40b047c86d5203812a027420f50bb813642ea900c08d20c147fe1f485310a310fae36183eaa3fb19ac0f581ed113547ee2408504a1e707540cc5015a02a14a487948958b9e22528fcc10301c5144636185070a223a6c17e51f78a863d9a8fac3370ea547ce1d08feb23d6132c3078f3b03a247c600881aaa3df041407343eb8a3a0fd41f551ed8906130a8f5c3a109853ea63bc8fa8a3d31a0410d51e7861a41328f2c6e3031e478e18a8284a3c306b415751df81ae34c28eec5692021476e12882f4a3b305e44058fb30bc1475e37f8498a3ab15c484651d390ee202a8e8cfb31091473e2b68750a39b075c0cc46a187a20e1234ec3170e7d0a76351869d0d421b1c3ea8f91053a12ac15c84cd0e29472e12486c4a393078c17251c78d0644a27bcc4671ef13ade1988eb6a38b15a426151c384963b1c142810b019147061638f1ca37f043427547d99faa068414fc8650fb20a7a838c62720e2183a8dec0b7017246ea7e2c09b1f8946ee38486c4a2a7004400580db22a546e679291aaa28f0e9c1d18367228d46de05c80b70d8946d601e91b3811601b28c3c107230d46c6328865f083d10963078630883b109432b841ca35f095c0f582faa35b030c15e87e10f2946ae08480c88bcb020c3b5440d8bca10341bf51a98cb219ac21051a7821e02347bb479b87aa11e222ac8090f35113e2278454a34b027423c51a3882611e28d0c6510cbe10828cfc70f0c6946761da8778a337092415751998cae19ac10b440988121054336519783ba0f5c3878636a32b03e405184a501b1464e430880aa32302ec362518f812210fc037518d82da06528c5c5eb03291e26010801d004605ec3da87950f124626061800100a1461e25d80e2a30b02bc064518385421b128c0c5ed070145fe205837ca2fb10ec26083a2a2f700fc02f517983461ee43d751778f6a1e528bac29502ce068a8b9c3611d4e18841c05171807a022c037516f8d820aca8b6c1d3032945ae1f69146a2d307540c95167890613128b2c48d0d89458e76d888a9b1f01ec03c8d8e988f021c03e8c46a2c30ef45f0515f97a62dcc2fd8be6a2bb0a94073515b8eee213c30f5153890a1312832c6c3098908b60f2822c9d4f0f1475341f782ce05ea0f3c207032506760fb850b03ce0674299853520c9262e394898aa277043406750fb83d20be2832c311227a0c3447d8ee912ee257487d857520c9440e08884eb0056058a832c6f30e3a2514472896508fa07ec89f823f0b9a419287dd103115a205c49a8ce112493dbe186910f03d21ae417d419d83ee142c0f391530b0a16b4298856b0ad225dc4ba851f033a0bfc18586cf13121cdc44b88a5128a1bc489f419da27623ec7b7910311563e443ea86f3066224d44a2892501ae01ac1ee847d096212ac40c90fb076603f4043897302ba43dc3d488e50ef208fc0ce8f7e9edf23ec88188af0f460cc449a8f6f1289456612c82faa2af1d6c4ae515392ba454c8aac75b12e9454e0f38976a2a311f424d514f8126018a8a6c10301cd452e0468070a2931a640d4860ea28f1a643365145807e048a8a1c045024507de0fb8952a2833b2439e513f866644d2877c13d18990c46370831104961cf485cc65905f5079e11a81f703ce15b42d885710ae6288c531851f066e42e412889bf227e44244db885d13221db412341e783ce15dc2bc850b0a3e393c47d8975066e3b347c9912111960c244728247113a3e44877513983861dea0f3c1f72272079a89fca3b04a20cec72790871f263e543448a5f03361bd47a5513d861a44ea87ec6cf21f944ee128833505ed079e531857d03ce1a6c84351398aee14ea89bc47d21f540ee367903aa25f1be406b84aaa1df251423e90ee9c9f094419d8e4f210d448617c86610ea544663399118a22326e453581791325442e36c8710a1d702d407150d984aa06b40068122a0730b1c81c508786761d4a727c66105f9262e12886c4908b133484347c18dba44820fbc98b03ee393c86c85b10a6e1f044268f8b12ee211417f910a908b21347c588491f663ba448890eb11f64444422910f0db207ec23f892512ca25cc339837320861bfc2ef4845908a44ae465830111c9444677486e1058a0924887835b050e0a140e981930476004401380c8a21f1a14874c3190e79436672787c11c9e43620fdc6d703f543664268f8b09ea14e4341912921b20bfc18c90e92217211448850e993f6270c4ce824103c6447286cc4f50a721a0c39e86d921af25dc7a0d0d712b9393e28f8f410b5a16c429b8e4f08fe442a727c30d0ede22bc4bb8e4f21d244a439e86b9221e436447d510f866a413417b835703be3e54119819b128a1bc41998e998d263a62874c30d0cb2413488750d98e3e43a4472504d84a20cd417a4e4f861a))) (q (q (ReplayFast.packedGroup 6 0x31ba9e6c33b23b54e561279394a7971fb43b785029e6b3cd486944338aba10ca9e4c79f05d54f1e768874ca3cb092416291e4a78b0f5c279484b83b2212a9e1c1d303214f061ea81db0c6d1f4e44187d305354d2e1be934b07014efe1de80890ed54ef604b8062a7770f4c27750c5832243140c953b9837a17740bec16702f94ede36d85f2a76b082411d53b38122110c81853b18bda06520c4c0c9019e002c019818900b94ebe04a9364a75b023c83053ab8136058a9d4c097082645ea9d3c11102c53f160888fc4a74b110c80e53a3832600548c053a18ca2198410b539f8272308a9cec36306f94e6e9ad894d0a5a255a771c1db1dc54e6604e81db047511e604d8478887b180c21e83a4a61f025c98753979ec206b29cac24d002d4e4e1b0917ea723226c08e80169f3f040c7cf509b8e52426a9c7c08f008d4e361ee8402a3c709248f1538b8db240ca9c4c4c91fa2130a9c3c5d90bae1afc2618a27878e0e9250fca27143e157451f4a278ac6156451352238cfa488a9c1d3831d6d4e1612583091d794e0e3d288b11dc910563938415007e3e04021535fa6be106a9c0c251066a44229bac10326ea038c2458514a6f34de44ae537f860a242a9bec251066a4d8a9b8d37102a54dee2ec85d5005e0e029bcc52d12e94dde0469030a6eb040c96790eb0a354dce24185770a294dc63d188aea6df0b1478e40b3821203248c280b30a354db6007801309124dae090851aa6d31ae4158536781264d9601f805ca6b714849ad5363859a0ac29b0c75912bd3a166488e8d08563a129afc68700ba10729aec6b70e2117f61c686130bf94d6e2938960a6b3041415280e0a6af1dec9aac83d09b13a9e2278ea726360d9c34c8452a6a70df498d836308994d46018802d09d54d3e30982c2a32313dc49e40bd817a46429a6c03700ee014a9a5c67f0be50e3e214838ea69304341e98032a68f0f2401953458722109c8b853438b6e058a9a0c80900494cfe37f84d8a67b16c42858ff7066e15fa94cc09725314cee13482c2a673002c03653378b76044427952e387ae4b8a10fc28f0df60afa10ac2150cb2087a22ac0d908aa0e4a971c11125c54cd6285853aa66705748c487a6a663002c02e532f82261c3c16f532d87a20e02995c3cb074d4ca60c8921d03294c9e0499325882e017a991c1130e1e0f5c27753218126017a98fc8010726127c073531d8126017298dc361078a0df298cc03900a50e3e1d8838ea62f07740195315a36e038a989c42708c14c4601e808b00bd4c3e207805ea61b02b4071530b83ae3c02984c03f1df14c1e05792ca84fb3c94064427184fa09c43625305876210a423051898f064622981c027005613ca980d1b725ad4bfe1b1837ea5fb220c42e8600a5f70f4c21d84b707454be61388194a5ef0774319427f819609cc13f86c4a5eb11b47d652f38d32182a021c041008619b2978c4b925cd4bbe1e98107097213aa976c5ed06fd46061e89180a427072c90952eb801e0df27cec90d1f3a2382974c35d0bf60e4202ac03707fa0152973c10721d54b96045805ca5c7024c01952e18d361d5a2bdc57b1db928261b2838294074b84504852d14054b862938a089faf3f5c96fc5270a5e247296ec0a504d2030a94bc1bb252d4b6e2d88162a5b317ac14652d7820e12e407152d58eee1f8415e52d38f7a068a968c01503294b3e25e80b901c54b3605a8f3aa59704340644ed780563b5a964c1b702ce05fa963c44920614b161e2844920f53b8e04e8ee2a5870ee43bd517f879a45fa960c6e10dbe0652874c6850d6a43a2775c2171dd6087295fc4a5162d2146428885c888b11140d652bd808a3d5295dcb270b4e2c9295bc665256d4a762d38b94971b4a745a78b8d04d62b8295cc07915994ade10e92a704354ad656c80f916814ace13380f701854a5e14882bc9427175c94b837314254a5e309837314214a5694a8bcf076e2f827ded2971f7a2d8a958c26b03ed4abe07e80f515e14ab601e806ca5571dec38287df05854aa603f8f20a54f17542ed916ca54b043427952a3811201ec56652a1879e0e0294fc101015a032294ed29d15ca099456d529d84ce09a45a9529b805a062406752998826017a94bc1c3037a2d2a94ac3bf07762f1a949c07f010e2aa28c4c78f23114a46491861312414a3e20b838295db196c331844d15da2bd2946c217251709ec93a528997c2169c5f34b6596ca2e240dc8b7696cb071c0de8b64a48b0f24922528795e2169c5774aed8bae2bdc5778add15da10a42fd8a32a50b2bb42528ad6a507175c5265281892a2bd293fc5bd0e7549f65738495177549ee08480cea4f302bc0665265a4ca25ca93bc0770ef549d62ea85db246d49ce537861314d549c6005805ea4df10fc1d2526d8bba2cea935c0851f0549a635f85d70bb2131c262843b0749499e93386ff0e022e52933cb9b0e062f9a932c5d50bae25b43098964a4c7498c2d385a117c5498e5ee859d17b549269219248a4c31934281525f8baa176c0eb8194a4bb075c10c525ba4a22cea92ccb3b24af12545a05255888645c2929cad90b522bc2928c5ab178d493e2d58be0a49b16ac5ad524b8baa17641c048a78052025c04e88a6a4932cfc2d28b40a48f213c3bb52458bae176425b83a6a48716a42d58bdaa483102c1e6837ea47f0a5457d523d96c6) (ReplayFast.packedGroup 6 0x1dfaa5cc10902c5521e0b49486a96f12e415854b59e260acaa59c339290152c601f9320a85f0cd4a1754af862e3ba2137c179132a216413754ad8abe40f489f54ab8d0a1d027edc6750bc113f6442884709f9126e24d8fdb09f917861208301239205e42f051d786e6475c79b54a99da6214aa53c249058a0abaa0ec11b0e42448ca0a87e9283a1412a52c69507ba1dca440c305110240eaa50c11b0a4e3a843f68f8b0ede228ca50544787c2511aa51c7530eaa1a6c2be54a18e6e18f493e549f8cc2086a9ecc48927b21452a17d38104a20c24162936f055e4a7ca175221838a48829b9c3e926e5263e182898ea93b3b4c88e549b813252660e6823a86371b84342831b0e79525e32f948ea92b247c1b9895aa92705d413648819f0a2202a48c243208611f4a3c882e90e73ab4a2d8872a91f120c2bb851ca91b4dcc32f947aa917159451c46fd8b9a1fac3f48fb3110a1bf42ef50178a6a405aa44cf5d1ef951e63908ead28f1521e0e581ac9da33b448024a2f945e159c2af8a20945f296c2ae8a2ea90b0f2c2645483823e04747aa54818aee1d52a3fc5791db951f62a1908ca8f715dc3a85479a8b6220aa3bc79f222551d663f8d3f026236a2a39c3cd0709482e08d93f0a16305d436f90b0873f0e7c905547181a212aaa07d40f0845151e2908546a8df1a5c304546d879e0e1276aced52719506e23f941aa8d7023402345478a8e401a74bc47f1d2d43e623e90f8a8d30fa421051318b9e44c2a33c485242e02faa03c421280e108aa32c6630d89511612186cf2889518e1e09356a8c34e54362545f8d9e1c6ca2ec47d2831516e32586ad05c9511623e9444a8b3046c4ac545789ba459aa2ac5551f99514e2ee8374a8a3149c88953e589ce1374072527d8a4e4f92709c6db1c252efe93e8bbea89f0ee49ab544d8d721c5aa25c3dd10ed512609e8c92a88f1a5443b54458df222d2a21c66b04315106293943f8aba401aa1ec06b18d550ee2938952a82311fca08481d903a1182a1cc81f0fe60dd29fbc11b27ed50662e79418a86f1ef4004543587de15ac28c5433817a04823e4c6dd0f9150c624c882d10e950be78a8282a85b1e7c174542b89061b12a14c56923d9509e26f811486f300541bc8e12a84b0e0420e542380160322a10c02f005a18daa0fd3c927e1140e3f48503283b1924442541ba82a4fc2a0cc6f51109505e7e090d2a82b1c84423884d110a3e2c32582eca8270f3c1be53f18a4a4fc2431c38d10c62252a08c3e10a053d16390811b1b7b14941ef8f449a2315cc9704c579b7a315c0a58d10a81f195c335821ca3fb0f948fe540d8236255a9e5c47f023614941ef93cb1d41502e2b691fea813003c0098120a80b0d94a0250f98dd643e2a03c46f070150161e8837ca807119ca00c3e50841445e37191169e8b3d149f853ff8cf621da9fecd0b029631429cfcc4b1a06052c6d04d9798a634340a58db89a5b34b49cf8d389a5b04d40988c7498df31bc6cb8d0102963122637cc6f1a5a04e461053fb821646129fcc1e904960c3c17d53f788fe15741f08504a3fb119c22943eba3fa0fac17d4a85950a4fd653e861315014fce24b8ccea7e311fc1ef85028087010c02f53efa3ba048a775ceeb007e08729f6c7f510a54f8604a80629a6f194432f841a98e731cc6cf81311a6d3d5e70993e106f917d60078f568be717cc2fa83c506c219fc1be53eb821a032a1cfc39f002d4fa60e781aca7cf025c9b250698cc219943359068a7cb11fc281436da416197c1b653e3850e4a7c78e436b86d6123244cc8990cd614629c1c25727060bf2904d2090c6a3b0a9f0ce1300620f440c885f2a7bf004c9a553dd8d1a0e3443186009d8f47f41f582fc9c2717dc9048190997b385c65e84951c250c46370910f06224e0c76351c3807e0182763c24b238602bc7639169050d470e12591c3032600b40ea80c9050d4f6e3e287d6a7b30fd400b448989120fcc28a4369802a0da49ea4ef188e23bc29e6c1e9042d46be9c191aea10f421c33093cca7af184c7ea51db83d2476a9b8c3cb0745481e349856700d64dc43a651dd890647728b6c687240e45b410d5383801a004409150afa15e1d02449c7410cae224a8e4c241060247222f0c6d50fd61fa47d987cd0bc21c0413650d9a1b206c2327c6950c9d4bf62e792fca2d7175c8b5427f821609fa8d6c0f72359218e2ae8862916f1c8445b51378aca4e0a75bc5651d6d1f6637b87d8a0871be489b4f5f8abe3d7a3f7c55f0fdd3a5e36990429c6f38dc74b5035805e40d278ac1cb1e294f3e12193cea7ab1a5c90551e3858a478a96ec0f725b910562098414a5d30eec974405580fa01529b6c3f326d94ac60db92b0a34f07748d3519f83ba467a8b9c3d122e506762a1819c99c31544670506f8ad641ba1afc5d106bd4ec60eb93b0881b0f54206443d879610f28c5c1d723154be60ea92f8a61b040498652ef8b664bba997c1dd265d4bb61e892ec83ef06dc0fb48a78ca6229a95bc653256d466e163919a912b1a3444a517d878e45f20f3c1d303cd363e03e8d8e988f0224623515d820a457280fc56b203d43fe2b390fe8bff1bbc2ff487d8e4221f2435c36510d54b9601e92e4a7a704248c25219878a48629e8c3cf249541ee1e2907aa00305a48004f2f878a3cba9e7c1e3064a0b92637c131026a)) (q (ReplayFast.packedGroup 6 0x3e430e4edb8e3a090c76d8f3eaa631a6c3a9552f88fa133c866c7210486035c37c90cc8fcf035c3f348638dea218aa96c09d08e954ae29789268dbb1b744b955298a5e3cdc7d88736aa4f08ec1ac552587de14728f9c69923e5548e42488172229548674e85b107d51b8e3718964aa3f0c2417b551d866e0c24856551b8a4e253aa8cc4b909d14f1e1e99224910f155c9e38886aa2f0ce43aa50578796415a923c2cd06721c542d687549057116c1ee882a8c3b491c30e551590f647447e15513889a543e1e483a6aa130ce4a51531787aa4c5aa81c2cd0e29540611f86d7110553de088803307920f4c22754ed8732113aa47c3e9291d53660e6816f82de06aaa60c817086d524636c873aa8af1c3425a86c4a8a7082c9d74f0b82123c2aa18c25905f94e36266849529ed4e0e123830702f2536444e52f9890215548024fab9f564aa27a8cf512426182a8cfc3bb28a50de633f8378a23307ac9c150b18de253b27e1c6d322313e1e2b494569e6f1b4c79b49958cea26527bec3d7233d3a8e0b692f88fa70b4ca8447078cea26540bc8fc28c9f193ca8894310e0e1d7c4ae856d211a1b2437682430e4225144b6847d0fa5193ea8894310e0e1d7c4ae856d211a3a8ca40831f0af6193a383c70712e9215e339938c8e0f50c4a88904512ba3a8c81784d50d921bb412188571dd219f417f8319062e232c47281e305761c1a42bcea3124a5444a1886ed04861c844b28f7d08fa2514a3d86972a051c1e7c487e90f9a215c13690b10e0d0a6e121829b1f0d41162b685332922411432f91cea92319448e74f4383ca3d0c7c3547d8ae21d42a18c95308fe1b2437694311d462492a18c5250a05502e2979444a7ef0c84a6e4f7d8d923df2844c3d308e53df62e6943106e619cc8444ea3aa224fdc3af940b12b918e623f85271efa1cdc31c863d110a211c75153f7a7ee25d4a8889532a02544c80b89450a860bfca4853f78dda11fc36494c10e421bb423f95110d92090c9fb8ebf0a6e41b417f8f870fd2221489885cd28fa258aa60d50f12b951f6a3e94c0aa270fa4341853520891f4e2e781a123260c8438087d2aa1f1484281540baa1e090ca898953281615b408b8edd126a25142b1806b01ae079419187e6aa2747744a955118bc225daa87c6c90dda543623f85270a054fde36486ed2a1a1b24376857b27ee24e2a86d4db1291542e0f294171f0d524619186c90dda5242a84c1d70505435633c90d4aa0f235c29288dca9f700bca7d45f3a00217caa82c1d306b51a76370869c8c9f1c844b689250c9e24d2a81c96d124a21444b255018a6a4dca9c6c373271953fe0358c7ea9fb15a424183ef1d6a47ac2dc90929dab0f7476a538d88b64e32a7dc02708e953e68db80e08013213c00454f7880611642e345038646140a7c3c2431f0d516e0f282e4a7ef11fc9fb48a19d5a3d74450544b8cee19c449048a1914214129e7c6772895475e1f7856b0a3942fe390869303ca21da81ed4d90fd140be29589249da340f43a646fda17e156c76845e1a9d61784817875d0dc253dca2d45e18eba257481785e122561a143a0853328b517862f091d70dc244a488786830cde40bc77488cb279e090c39086c912a62594492847f0df9475e3ae895d29f240bc75f832523ae222a86ed0dd12a5475e2f0902f1dd21fac3f48fb31052254c4b291d7124953e681785e11dd21bb412187210d9253e4a7d81e51e7d53ee3f4888508fe26daa7cc5cd11c14f2e49093cb129d475e23f852523ad17863ae895d205e1d74a7b86e10d6e14cc80f87410d0a1782a7bc73f29eb14cc4ae48938a66224aa79cf8b11621fb43b784810aae1d343228504a113202c37f90888dfb0dcc37e54f1a8f222a2a77c3a1099540be81794c38eba2572817d02f28b71b2437694c312a542fe348855b0e9940be3ac89750d920bfc19286ed04861c842998319062e41b42f0901f286a11ec08b82e70fd222142e689648bc314cc8368325205e477449288e5119617844b2502f8a661b2419286ed04861c84a7790bf279e3cfca2d81170c8e53c428b85190d6e40baa78c5430e9a22ac442847d118153be7c588b129de43fc49654ef8fd23e4482154ed8d2215843a654eb8eb225d2a74c35b0052009c16f41fd83fa08243364c07980e07d46e754e7867a0d5aa72cf2b06b5464e2e791931fa950c62e683732861538e2978924a3d307a48f454e182020392a6fc06b0ace3202a4bc06b22294986a4b947aa3b30794a6e5045a3b21cea428d3d710a241128ebc6c923ad431e37684d10ab2431a281c2430e3e046ca5e850324c1193e0f2864ea9bb3e1417250d5860a43547c2cf850e6d4fdea5e93f6a9b71564a6054d98f9a09b2327c6770b9e193aa6bc1d91e2d535632c873ca9a7009c11d437786ee106aa68c67b1b79533e0878162a99b0f5497b507f9d864c6c83f51d98d6e14523eac6130cea476214dc1a10fd21f5414d54cb88fe11f451c45e18ce61782a64c0110241410e2b29042a98b120c2ba94c51d613df644e8897110a210c7be54c7a36e03a286fd0df12c13e9643e8fa51fa952960f294a48c9f06843275261a4c20bb29ffc72103c60f749ff50458d924112a62c3a123d64b3426554c38abe530619182430e4211fc08d94bd0a0a52fe32686491db6223aa5ec3230486046ca0a54bb8cea) (q (ReplayFast.packedGroup 6 0x176c91a916ea4db49b4596556387ae1092ab0c26916b9557e18a8192aabb1c543165553aaa645ba56fcadf092a2dfaaa9c1d110e1551e2ea85d72a8700ac01486309fdb175c2ec955a840b17542ed82050f9f074c0c9426d84821b540f181791fda1f3c136553f96be17745e5553b88420e0a7d5cb3b154a2c8c03f80f51f55547e38a83d7201154762138070aa13499c4b952bd816a4af2a7ec1cd06b141762ea85d70d6a18b40e8905ca9e70f5c318505da0ba18c2a5dd30327eb0f4c23b53538676406a871c3d50c6536c66d885ab0b523a2a870c97321bf1d7c9fa4db19b6a16946d84a8b951625cc3ae90de95172a2c8708a889517257c8718a8a9f370f4c7cd481587a24d4a218c431102a2252743ce8f192610ac74354a588ce113a8fbc3c907a61132520c11309d50e760e781aa834b47dc48881a5073a25dc520856514a529062a18a4129070c34449439d92ee52ec2b389750906407c49a41a5922247dc4bb94a529e6159c0d294fd126906962b395090a861d644b984dd23da24d41f78eb120de0e7408f9391066a0b34a4181a51e7b3cf438c55098ace24d4a7e8eb1023a1d644b98f8701c2041481a54f392ee52ee2a9895c948315942a98a40a94b47dca5254ab8aca159c50c54a592ee15944a2548389060cd44c594831d8d4f6e3438f78a40f094c36245058db6188428251f7a3ee2442876c333240d391e14a81a2998f02b48764a678a96154c53348578496547a3f3c52b10ad191e7bf93db0461180612187e6845f391c66384951ca108a6117864704510a7e14f8600a8df076411d5465864a511280dc5710ea910de1f092f9203610da86dc06d20c2436aa30c12b19011d360e9823a85db155c24094f311420bb445486470e9951561e383a6939b1bd44e643f582b61c9c33183f528c1511e39394650a3950ae377874c85371bdc14d536fa392456675790b0a11711fc8454fc183ca434c7e08ea0916b1aac34f86a50d5a22d288bc1e52a7d18ce2eb85d50c6540f67c981ac9f930ce418d815b062e0b14a5382851dd23c4a7b9c5cd0e42078ca5d4f4b8de215943a64f1f8482449c18186d1207939160ee82de998b075c0c94ca184ae07ac17e4c19994204c460c4c6984a2056c1628309050927de63481311a4927363468f4a90bb074415a47a1819a49e48ac46e3865a3f22370c30f27f2092c88b93fb0f411b7601f80168bfb1c9ca1545f3863252aa2a6c32b2a75141634b946f0be6182a0adc6dd0a9a14142fe84f502b6127caa186e12aba542422e454d8dc217f4531954328fe17f42a686e1146d17f62fe86dc8c2f0ce49b7454d8dba15342fec75f0c2e25722efccc5092e39122a6c6dd02b6134423e95430dc61b844e685df12ba15342fe89f9066e21724e6c6dd02b6134423e95430dc61b8432785df12ba15342fe885d0672277a42ecf931501177e36e815b09a211f4aa186e30dc2177c42e85fd0a86545a42ec85d0ada545a42ed55114c1141630b85050bbd17f634685fc8a0b550c807815b08fa1b7437584d10dc61b84aae833926de55443aa875301a2150c3448f73105e3d7451b83e10bfa141448746178bbe550c80786dd02b61bac26886172aba0ce49b7875501a2150c7b9882f1eba5154a28811b13d5185e0ad847d0dba1344aa186e3201e0ce4aa887550ea6150c2b68689144617f452f45dfaa86403c36e88fb0c9e177c30b8a230ada3c7c4f54617aaba056c2b186dd01ae43e441988610c9e550c37189ef239e4f5c34b890e8bbf177c36e88fb0c9e550c807815b218e20bc7ae94552aba27aa0adc61702b6550c36e951d10a327b432789cc8c2f056caa186dd0dc615ec30b875f12ba15c4846944711f6193c4f589f727ae214442e95471eba51044f75447aa861b7430b875f12ba15c478f461782b6177eaa186dd0dc2547422ec9df0c9e27e20add5430672056a219c72108b9056eaa1815b12ba1d542b8856d14761b8c2ef86710e36550c0ad895d0eaa15c42a18d110b9a2864a17843313d9177eaa1815b12ba1d542b8861682b7056ca2385df0dba1d7c30bc6e114a5177eaa995430dc25204531437186e2185c2ef54478672550a0add5430672550c36e875f0dc61b843a9869b285e28dc0ad89f8a81f529444b4eef8d0e503a755c4810a0b046c282445d8aba10ce08d83e1288e1fac42484332245056e2a8832702360f84777815b0fd62124aaf44338d5e14120adc15b00d61a541f0832703ca1c843e288171d56434c1188433037211749354eef82360f84777879d1eba3ab4aafc5050d5e3b7aaaed51d2a87550c4bb552380d650fc2ae9522aab70f2c1d24eab8b9a3aaaa52c721294955661f485310835555e3e28f4caaab193c4fd55538ebe1b72aa8c3391f25553e2958928aa9b13544ae55438dc2550c4ba554b90f63a5c42486ff2a933ecc79b4eab8cea3aaaaa3c9e923ba27b28e2c6b72389551618a8216aa871d6436e55419cda04dc6495151899e4542a9fc32705d154f62ae9414aa77159c3a655398de623f2a9bc12522f607a410d55358a7e1702a99d4ef0742424c8a480df07d9536e24a8cc0a88f0794a2354159f9a149c79c4877a82a1412414c8170865127637c94da880b0f7c292847f0ce60dcc38e85cd2a2a21ec74b8849108e3ecc407887710523cdc20284030d1612740e183bf0106) (ReplayFast.packedGroup 6 0x17542eb85db051e3bd45b68295161202d4070802d2abd0dc62318b9101ee1f743c882bd0586030c14784d501462f249668b08814f118c5c880f701822a3c2e585d50bae1ea43ee80a716ae57245bf81c50152097416186fb0e021de45e783ad1e2102a62318b91018257245bf81c501ee17542eb85db0bb2497c1468195179e2db4018919d178a088c1d2843f1591029e3d487dd0f4e1ec43c780f7038209a406182c3057a001405480a70dda1b243bc817b02fe1fd433a885306e11e6635a8bcf0e264992231c7990f06118c7868b7f1f562cec042916924a21e643c184631e1a2dfc7d58b3b010a45a497b551d827604dc5e693b315914bde5e7926525533e84773525183ba438c1ea8ee6a2d3025c0488aa5159245a401b80509f57118c04d83471776533c32d85b72b7a2f32786cf0d0f321e3c2ea85db1f562a9401f81e728a62d5c5d1826b06a22cec07a80c301423d527d5c7990f0649447d58ac9006e01440f887cf25522d5a7d5d2511f561e64ac18b5706a22cec07a9189255307e4ae0525180fe57527d5c25d24ea2d5c13595c09e1b3eac59d87990f062c8c7868aa524a20d445bf5251810245a47904fab96463c3455287990f0603d495492f722d249445d14f0d96463eac1a88b7f1e1a570c97bc0a50f321e3c061825d04d649d45ab4f0d821e118c04b87990f6203e40768bc916120f4c7868f9f16da07545ab834d174607cc958525186962dfa7d5cb3b16463eac0958ac89f572cec591846324aa207e0978bcc88c746545b6951d16fe088c56491b508c6572c8ca8b6d2a3a2dfc0dc92f7154a45a47d54463aa3a2dfc8ca8b6d0f321ec490881b92b962cec07a8bc725ee088c5648779103e411c213925108c557761ff8056ab9754745bf919516da0d1c1108bbaab870d345d151698baa176c0f881f522d22d5aa8ed5d52a3a2b2409b95deaa3b1e643d8919516da48443c7958316ae0d4459d80f52a3a00f47aa80a12b862e8c13580c2aa3b46545b687990f624844ac18b57154a5474ae0c34b1745560e0ec87990f0617542ed92750326079c12e81f1154a462479080ed16464af4584551d83f24ac2908cbc70baa176c044807d01062dfc5648aa52b86079c9088ba316ae07c495852f7875a4bda3ccc799232b073c438479996da572c58480ed2b0657043ba8799232a2f1a3cccb6d2b962c2407695832b821dd43cc807510060f4c1e383d517922f145e784a50bf6019c1ca951d1591465604480872baa2dfa3cccb6d2b962c2407695830f3257043ba86c10d76175c35a95e1179249a47fa8bc52bba4652af0cb6d2b962c2407695830f3257043ba81132bc2127caed8bcd0b6613aaaf0c0a301da0364aeec29917760d14af08b7eab832c242eb85d9075a4bdcae095dd179e0ed45e283a5087610fc5e6814b159157760ee870f21c557061d686c10d76175c35a8bc9076649a4ae052f78baa175c97b8bc6ab97572c5dd95dd068a2dfaaeed5cb17765774af0c0852bc157765b681b92b962eecaee95e30ee957762ea85d7075a5624aee55e381ea57861a38b3aa5ef0ef494a8bc90e1e4bdaaefc3451775572e18f95cb066625daae5c65b0ea5560e00d81b9037a2dfc5e795832b9557768288bceabb7127c2eb85d90946129c5e4950f178957660de8774ab971e9cae595d586a22ceaae5c15924b60572ae2caeb051e56ac5b686c10bae1ad415c95c903422d5c144826911c555beae595c50572066c36086b52baa1c4cab78bcf0baa175c4ee95d7ab66276aaeac5d50bae402415c85d50bae1ad41eb955caba702b48d555d1807a01d403655cf8c262f3aac4c3ad2b120ed4ae6d5691789572e14883491775572636086b5040a0a1c9534ffb81463feaae2d5c52b8f1becabb83d70e062f22908c03d242157163808bceab8700f479455bd863e56f2ae0cff5178956fe0fc81f6ab7b1d5c3a48976ab7701e40428abeab73441453e55b783a2438aadac2cd2b0d417635a905d0e2556ce3098972ab5356a4094812b156956c614c8b02ab5f107c2a055ad8cc6194c9018032aa3f17542eb86b52a3e1c4aad5c5d70bb607340d7523fa47e2ccaad4cafb027a2ae2ad3c5db0bb20114057801694ff19c453f55a58236152c29187e4ab47090cad0c1e329b9567e76987caab3b175c2ed81d1035d566e475897d0606245aacccaff162e17ec5854b07971e2dac14a8b06a47f48fc597559787ae56562eb85d5201155564f0955512e5564e2d48bc8ab2317542ec86b520660e0aac6d58d17a1562eac58b3ca2c345841e083bf17b545868b08be6ab1f07d47dd52418baa1764920558d97c217ec5b8558b965e17ec5a4558987760f045e455878bae176c90a4b59978a17745ac4adb96ba125456d4a93954a2aac24a8a92a4b3496456c427984f248eaac2c49515ed49b69368b48aa531b4ca944adf95be2e0aac1c5d50bae0f5482855818baa175c828557f96e616a4597557d8bae1754316557b8a660492a54c99529524722abcc3d72aef076c31947cf8baa176c3e75575954a0ffc5e34ba995462e8c1fe8ba8aa5319c4a944af995322cc40fa8b2c956f2be455b8131163155ce1eb8632aae30734438556f86920aba517c597145d55b60e081c5169955ae35a871486ff103c1bf55698bae176425d83a6aacf2d2c2ee8b6caacb0a34157516f8bae))))) (q (q (q (ReplayFast.packedGroup 6 0x24fa27cc4d52015135e29d8bca89ab194c35a846384f21cf21afc0ad25ad05ee0bd8bcb0a76194c35a873d21d20c5c1af43e388264ef21e1c09300ba002c8d5417b82f64e6a1c4c65324550d7e46185d5129e176c46e819702f22d5a0bdc6530a3e48aa027c6630d7e2f340bd8bcb0a2a013c59184f70b1625320fbcbcd028a2b22027c00315d6013c9198aa4809f000c57595a7009e07dc331865302f6108c5648bcb179a196c5e384532aea162421689fc83ef000c57595a715922f340fb809b06bd07de0018aeb03ee0f4c331865302f6013c21195a715922f3432d847308ae55a40a58b0883ef05ec5e58bcd00062bac35f8bc90712161c94f84c5127d05ee5e6800315d605ec0fb9307078507de36086b50d7e511c0bd8bcd00062bac0fb859716750f0e2c78bc88713127c2508371843e2f121afc1391675087e2eb85d928a905ee0bd8bcd00062bac35f929f16121314aed893e82f7000c57586bf0d821ad4983944702f62cec0fbd27b0a76471c29c417b80062bac9838b23025205ea026c109015a013404681628303198c32991ab0a7614e400590e9083e42ec02e417ba53e2c220bbd54d09b102a61868ff680a342cc43840038006118c5c880c1038a07045bf95c916ad000e0018bc708c62e4407b80511612028c0bb8aa502f6030c3c980a90f6602249088b7f16da45bcad5417b88c62e442ea85db04ba09a41338b57174608440cb417780a22c240518003178e118c5c880f7018217542ed80830152030c12e826916ae572492f819716fe4a5406cc1f11f0502a60518bc708c62e4407b85d70bb21e343c987970ef60eb494a83b1178a0e9c24f80d9051e0a54ace8b6c80a3000c5e38463172203dc06086c10bae1ad405481770fbe1e4c0c087750f6201445ab828904d24b740618b23014200140bd817f24622a940fa8b7f11c6571415f95c72b9d01460018bc7030202a42318b9101ee07dc56487750f0605dc3c980c10baa176c2ec95c916fe0d7c12e80c3014200040528017164600fc552805103e23c4c10f435f88c60304ae48b7f0baa0a3410fc22316d907de0018bc7030205dc3c980a908c62e4407b85d50bb607dc5bf821f16ae4af459180a501860974133828d24be065c5d18b6d179e07c410895d9154a1e0c1b8421f82ee1e4c2318b9125ba4af459141f788c62e4406095c916ae4b749d68b22830301d403e808315924ab4552417780062f1c3d98177011248445bf957116d905de0018bc70152118c5c880f70ef502a61d683bd076257345e4400380062c8c0528463172203dc054825d01861e543f080c10d821ad41448287014e175c8d6828f1dea2db494b8bbb02ee0d0c59d417780062c8c0528463172202a412e80a7235a030436086b50512175c1478ef516da0a5458480f701861e543f082c30df61e3c3d395c916fe1e4c042815d0ef6161409783ad09ae2f345e48107097213c2054c003164602a459d812f02562f349d28ac88153000c59180a508c62e4407b80a901861e543f080a702ee55bc5b695ab051e0af20bbc4d516ae000c59180a508c62e4407b80a901861e4c3c38b7f02ee2a940fa837082ef2dfc26a8b570136000c59180a508c62e4407b80a901861e543f087930f1a029c22c865b0baa175c0c088b911c623849de92e500ba172c0bb8413159200d420a8767179601ec46e83e30ef613e4249838906be0f0a0c0c4d516ae000c59180a508c62e4407b80a901861e543f087930f66029c2eb81f1030207dc5b688e30b962f3cadb821f2b39172e2318b9101ee4d3a26ac003164602942318b9101ee02a406187950fc2029c92f8bcf0e020b0a1b8c03901020142054c0031646118c5c880a701ee030435f86c10d7617542eb85db0bb21ad4134826716ae2e8cae4819524be065c1088b7f00622f3c0f88aa501023c843c28779233a56245e2926f1fe5000e2318b91000609741348b5724be1e62001c46301821b0435a80a9154a0dc45ab828900062e8c95b81f91171000e23180c10d821ad41b882890152000c59d834f16ae2a94332865316fe08640fa88b886e3000c59d80a9154a0dc42318b91014e03dc2ea85d70bb6135492f8197179e07c48c4877511c6185447044d589aa2b2423186c101821ad414380031676198c37685cb16111bb604d8103016a058c8fc83090b7a3d4c09245cb82920d0c5dd44d588c61b0406086b5050e2e4407b93b3008a4af47aa8bcd16120284aed80c30f1a1e5c26a80d88153000c59d809b08c6030436086b501520a247ff828686e301dc9008ac88153000c59d809b27522f2c9b290e9092623a45e4852d0b7e237a001c00300f22b249d992bd179a04d4584400388c62e4405385d50bb6000c12e826904ce2d5c5d18195032e084401481f1154a02a402880370dd902a60548784814f17542eb81b503922f3c1ea86308007118c5c880f7014e54745dd815d06e21e142e58003275a2b2409c8131179a2c2497895928007118c06086c10d6a0a245ab8b9101ee2dfc3c8800327ce2a92001c1f500a2462400187890ee91e46332865321d208649d48bcb0a5a23a22e5c463018217542ed95c916fe172c0cb828d114e2db411186eda0c22b222e5c46301822e4407b86c10baa176c35a828709aa0af48d687df01420004051877b10aa2c24ac48aa5179e01440f88cc489ab) (ReplayFast.packedGroup 6 0x2de45a78b6703260814222437f836a175c2ed8b9b038a06ec0e08b8916ee2d8c0d795c9253e45ba000c00103ee2e8c001835f248245840fb807f1f510dc6411846480a71ad438b9264800307dc5d1800306be49048b085d525120dfc9438371172a000490c8bd2800307240fb807f000646743c287750f1e17542ed85d924960e0c01883f900a63eec00081f10186064cab0437183ee000c1af924125120dfc943807f0d6a1c5c5d186bf0bae169c5c9870503920dc427b8bd1233a1e14267841724962b3401892bd10e2131cac68a4e89ef1e64001437183ee000c1af924100fe4aec1b8879917a10dc601c85d50bb246743c2837100a50dfe0fb807f1746000c1af92410baa17649258383243200bc1fc9185257600e4029878506fe46745e985a717a10dfe1bf81c925390d7e00184f706bd18ceab5863296b7071c0df81c516c64a2c5cd4a8f83ba3dda1afc0030baa1764329835f0cc654ea1bfc1c903862e4c9458b5a86bf07dc001837f151e021c0428b6d17ba2f6c5c0835f171e124c5774b8f86fe4b94874957117ba198c35f85d50bae569c28d92192b1a2f2a547cbc7171e2a3c5f38bed09262bda5e5c9710a4e25425e4d51b12d12a3e5e38a8e971f2f248c28bc9019e2f34945800306fe2f1c8b081f724c62e3c5958b27163603f40e18fa8971f2f345e38b8f05aa49925c7c5db0bb22f2c0568b8f002e00f456a4bcd978e07dc2ed85d90d6a1c5c5e69265015a2cac00b803d02562b525e6d26517972d5c0fb4bc9a6f6000a5e3c35f000509be36a826e978b021403f8a9c977703f40778b0e974703f45c8c0fb17292e3e09581f696ff06d44388fbc96db021c95c4b57965604a458b4b3b97ce4afc5ec4b2396ce56c45c74b1591e617844834a5194a24a0c3098a48961717542ed90b303291f764a4852712790dc61fc838283ef1f74001837103ed1e265a485d50bb61ad40c981d516661c4c3c44aa583ba3c5a4a6c28124bd1e26380897286e3000c1b88003154a1e249e8865b0cc61afc2ea85d92b2216c43a8897706be3fc41c192192022130c2268a828f134f442ea85d90f124cb44a64789811a4ab432986630f112c261a182ae95d716944af46ed8dda257a564c10302c52a9627b8002950717542eb95b9220a3e645f28bef0dfe56cc541494d95aa3fc40538ace8fbb1f74001924b079a175c2138f2f0bb21754996894d27a22a3e35a871124c9283632d83490ea525365f0842b17b106062db81808fbb000c27b800300ca196c33187990fb9105e2ea85d909260e0c5ee83f9082e4d34554493f8baa175c35a85bf0c5a414438a48b3854e561a453c57102c521564bb8759126d1e262108788903f0c1439b47dd88a224d20fbd3d103ed1e662ea921882f71afc2638bd502f62f8a3cbc5d50bb24a3a3c6c7152af91e262ea85d907050dfe2ea85d9079a0dfa026c04d17be10ac5eb4761962a1d8425084a316151d865e984a7161d185608190ea8b1302d491844f7879a492a231c09b274d0dc67b6924a86bf17542ec932c83ef492c1e88b4916821ad427c417b97da2c4437f84a514a10136216842f17a1000e0bd804d1646000c9838aea809b0d7c564817b009a07dc2da812b167507de0fb835f82f601341af8b0906e22f342da861486e3118c5e5800315d6569c59184f70ca6198c1b8841b0d7e146c988957512390d7e1b88bc700062bac0bd8463179601342c280ad06be3d545e68035007a2a94aba808300a61e2c4119305178a0f24ab4437180062bacad38b2302f601342df85b3103e2cea0bdcbc908c61afc0018aeb253e2c242c483710cc61d84057851b16462f2c026817b167616dc5e684c523210dc624f84a506e11d860018aeb253e2c248d5861582f62cea2c4c4630b121724026458988c6194c331841b1796000c57586b501661cec7eb446380062bac94f8589164601342318b3b0b622f340a08b088b13118c59d800327a62baa27cc711014f1bfc4b9404f87a613aa026c00315d6118c59d8109009e029c27c850b1646058c049808d009a2b2409e8b088b0f024c0b144f980062bac2318b3b014e198c059446380062bac94f846289af104c2a04463961205ee0018aeb025204c459195a71591029e0bd87890b0e1d140018aeb0ca61ad40c08b3b09ae1cac39e929f04f22c245c880ef014e118c2d48bc9225244ea231c6b512be1d8438a88b322761f7412e82c2830304249d5417b8f12161c0bd865b0ca61ad45e3818117921d4c2d2895f0e2a118c2c490550a79118e0c086b50f122f1c5e485a512be1c540018aeb0cc6194c20d84630a75060630a90e90f12000c57586630ca61ad439d92cb030214e4005925b083e257c02e954709f118560bd86630ca614ec5e5841b0c291e263c4878d0dda2f3a3c8c3d325491e3637d957c8f131bec0018aeb0f122f3c3c68bc907ae4a923c6c6fb0baa175c38185a5172253345e3478980062bac2ea85d70e022e4426a90de8ddb17542eb92728b0f161ca61897689af135c0bd851f07124d6a30ac5271419172e2ea85d72521162ea11805c8b13194c35a8bcb0e764d6a2c3c97312ee161c0018aeb09f245544ae458780062bac2eb85871efa41745b6929f17222c24aa9829511f5161e0018aeb0d7e17542eb86b5179243dc38a8ed920a22c241ea83cb178e2f1426385a5094a)) (q (ReplayFast.packedGroup 6 0x2cfc5c085b517be1d444bb874906922ef23bcc00106de198c3298797083e1de23cbc6bf0b7e16cc55c844509951de626d84dd0002196c2ea86530d6a2cfc5c085b50b7655dc3a8873b17c21e644bb418180e2020c085800106de198c35f85d50ca6175c2ec86b50302131c26285710ade25dc1bf83a51fda107c59f8be10b621cec8358798830301c4040810b000206043bc887113921e5c57d85bd09222c424e4c0010bae2d045c185b70b7a0dc4ab8876117c6457c2008a0090e300041b7865b0cc6194c21184670a6e16f42d7853116621d441b889771fe22a0a3cbc08100ee042c00085d50bae1e5c5988b3d06e255c4252958b14020dcc5234797800216dc2de849117d22b440008797092a569c5794797800205042488b288ef3060403880770106042c32d8663167e2c3456687970b622f7c22687788f2f2f6c000849117b91de603a814120622c920c0c07100ee020c00085d70bb2087c1d58b0d159a2f6c2248bdf02822c94ad3849515dd01c60858a9903022a9c3bc878d155201f40388a908f1b16fc3c64071952a0604553877900e2042c54c800106de196c33185d50ca6175c2ec86b5088a107c5548089153a1e5c1e485bb074e1d4439d84dd12ee55dc5588799942656e23cbc00106de2abc54a8141152e569c549407182162a6403a85b7155201f454892c700e22a5a3c6c21f0f170f1c934477983022a9c2eb85d90ef22abc3c6821f0f160eaa3c6c181154e1de4557924502162a642eb85d91eda0e94934878b88922aa403e8a9080e301d409e8a91089201c23bcc181154e042c54c80750d7e150c3bc93a709891de636086bb0bae1ad47b68ff483032a540c087790f16052c548478b8216480454c477982822a5a0c0c1810002042c54c836f155e1e2c3bc85b515251e2e000836f02222a4a3bcc10b153201d40b14181952a042c54c81090302127c25384a5155e2aac2da8779152201f40278aa88ef3127c0858a9900ea198c35f95a70ef22aa41af80890a362a74506857e8303000454a836f0cc6194c0c0841f155201f454895a7152e1e2c0a08aae8f17022454e95711536042c54c8a9500ea00041af8aad09220fec55585b506a22a7c8b7859f052a27221afc10925b506060858a9906be060454883870cb6198c35f8543085e132c22b8a1886bf042c54c835f152913de084934286bf569c54b814103030604557410b80fe01e4085929315220d7c54a84f702522a5a3bcc445154e127c25384a5155e2aac2d983d3237d13de9d98135155d0d7e03f810b00f22a4495e807f021601e45489293152e4e940978aae8217042cae88b6c8217176c1af85d7246a01e4ae8810b159e13dc565800106be0dc456a85db0baa079c55d85dd0bae1ad455e85fb0ef21c4453c477986e21bfc56a42bb8e0a29e2085c0792ba213dc565800106be0dc456a85db0baa079c55d85dd00ea175c1e9810b156a1de455e85fb109645bc560829513b1042e1e9810b000201e4ae884f715960d741af837115aa176c2ea81e71576177403a8107109600cc56081cd157a17ec0b387fd233e0fe423a416782ce007400d87bd0f6a213c0d192c90576186a085c0792ba213dc1af85db0baa079c55d865b0cc6115c08592ef2ba2176c1af85d503ce01e455d84f7021616242138acb00020dc456a85dd0cca1b042eb878b11660d2c55e8ac505f64ba42fd8803121e1ec4964830127711e2e03c95d1159e00041af837115aa176c2ea81e71576177435a871715821c144b3410b884e01e4565800106be0dc456a85dd0d7e175455a810b07a62b3c26384a51281042e03c8ab500020d7c1b88ad50bba01d42ea85d70f162b3c93484a5148e17ec55e95ab039a12548b7803302162aca3c5c079156a00041af801b00ea1de455e92e90bf6201c3de884b22ea2b023bcd5ab109645ba27bc0792ba20dfc21d84f700f257441e39569159e000424a929f156513de56981351569111621f837e882f00041b78b590bf6559a176c6f304860bb21bfc5d70bb2289a1b8c3d52b290d7e04295bb178a021c5c0835f026a45c42218b8686bf2c042c49255163e04bc5c34003810a0572000c00327a2000c2ea85d9265a00020fbc6b50f1900062eb85db06e206d40008be7037a06b45b9400180060d7c2ea85d9251e0002029c5d50bb62d940f38fbc80030dc402981bd06fe0004001835f248207dc2228b710b4e105a222c371036a21c220bc41716ca2bfc0948b1d02624eb455e4417803e006c0da85d50bb622cc56e8a9b1f7a49d40c9825d03e24cca029c37f06e2007c00d81b50002000c1af924103ee17542ed928915ee105c93a819304ba07c402993331561105e0fb8fbd2b0e0a8c1538bc302662c5a1bfc371000207dc945810b1f7a4614ac382a716ae4a2c7de9587054e070c57e812916350dc6000800306be49048b081f70baa17641bf8bdb010e111420b928f02160e0c555918507f22c9c98c83710f15105e1bf84f717a611140fb800306be49045ed808717ce4abc8ce8416888b000c1af9241248607da1bfc00306be49040fb81592492000c1af924103ee0dfc1af8003248245840fb80fd0ef2105e3d4815d03ed0dfe03a8b6d252600f4992405380061e5c1af400180060d7c2ea85d906fe0004029928f15610dfe33285d50ca6175c2ed81b506fe071c0e481c3037a) (ReplayFast.packedGroup 6 0x2c3420993791621105e2ea85d70d6a076c1a892e32ab90aee028807d00f62c341b88b008303032c085805115f600140c08b0d00fa022455a8b0125ca43a458b85d50bae1ad41a88713048b438437641818196042c0288afb000a0604209914f21d215020c0c0511622032c02ec6530d6a0172065c10b00a22bec00280750cc61afc0c080cb0f1a16dc2de85bf0f161d8428a87dd1621032e0288075000a042c57d818101962c5c000836f0cc6194c35a8b0d00fa2ad4988841b0b7613e4587418180020dbc33186530d6a43a493f80630a6e106a065c10b00a22bec000836f0cc61afc32980cb0b7616d42df8b11083614547eb40cb8216014457d800500020dbc32d86630d7e194c2eb85d9082e2c3403e8ab52622106c2d884c5265611348b840518cc61afc32986b50302032c12280510f1a16dc93f85bd0b7e14543b082bb082f0f5449f42bb8d6a1afc38a84c70fba05ea02ec73b26f1014600280cb00a24ef420992e5082e0aec03a805d0cb61054222c6530d6a1cec9cd4417800a032c02893bd082601d402e800b048a060400085d50bb6079c1b8916f2b564e9c3c591ab043e1e5c5238b97092e2b82028c18100ea4e9c20b90e9048a032c0c080050d8217542ed86b50f16087c028937917c611140f38371050a1c5c93d89c8888b0604028824500ea194c33282170d821ad4a5c8287161501460658417000243a41228181000a0844028939b17c612545798109062a033a028c78b043e1ad433186c1016601447b690b3056618cc1a187150889105e87480cb09ae0012122c2450302043c065800500ea199432984170f324a2c0648279042e002c0ec8ef100bd1e660c080cb082e16dc2df8455868e115220bc075299d09160658005277a104c1c4800501964ef420992e5030209141a8937905772e1403d8ad0848b001406593bd00ea017432d841503021afc35a878d0b6e16fc233846f098e1d4449f89770e222a0a065c181000a01d406582bb048a105c000836f0d7e1994360865300e24c4405f94cf068e0d34aac877985ea049215dc07500020dbc33186bf0ca6106c8a7931122f643a428d8fd717ba01f456842458196060412282bb0b7616c427bc34908ab196c3a8897700020dbc5df874925022f9215dc18100ea0aec0b144458f2e21c44ec8b22857709140c081112a3e07de0fb9508848b001403a92ad0575032e0028181048a032c03a800b0ca6198c000836f00be106c08485d50bae1ad40b185bb0e2a18b4a8440cb82121b042ea85db0d6a01c406582bb03ce0d3c1424245830200141228071082f0d4415dd2a3157e01f45c04245a516060400280750cca002c1a683511df10606002810b048a042c00282bb0302105c03a800b0e561114598807b00da2ae2222c6bf0cc6002c94c851b168600041b785d50bb6079c1b8926d1791105e0858b19000a01c4ad44181800a48c4000810b000a060459f93a9082e2d0a0c0c0050216060215dc0050216091400282bb021600049d48b432462105e057849715b10aee002810b057601c4ad48b1886ff10ec1bf42bb8576042c002807500020dbc35f86650d82194c00580bf00ba4a648748b4308aa111489d83d3082e49b4aca9544888b111400044558216002c94c8b4300ea0174000929b269211162488b40882f17544b442bb82160014122cb3f030301f4ae88ab880e3176c2ec8244800b01c40c08445000a02040858b3100ea52e4040800100330dbc56f40058f3211143c5821f0216175c1b882bb000a0a3cad5835115f62d04ac58b3d094a250a002d57105761e641b884450f16087c0858019003a006c000841706a22d04597958b167a0d74252839308aa201c00292d2882f0aec085835115f50aee3cc8371088a1e2c10f8181021601d48b795ab0576105c35a87170ef22cca20bd16f2b560dc435a87170f16087c27b92670baa175c4ed89dd139e105c59d47798bae2d045a4958b0e0a277227bd5c922de0dc435a87170f16087c93389cf09ee1d8215dd16f2b560dc435a87170f16087c91f8a0105761f3c933895f0ef20a54149834916d51de687485d50bae438458b42bb8d6a1c5c2ea85d7148e2c3c58b95990ef20aea523c6b50e2e27644384a01a2de56ac1a48b2293b300041b785d5052a2dbc5bb9567094a1c14525478b8d7e1e2c26349c98002175456d84952a9a2bdc94285dd149521c65ca829516e51e5e00086b50e2e17542eb8adb10e2457c3cb8be690e3000424a954d250a273a3ccc445030201c4040808302162cfc5868b812ae22dc41a88b9322de0a545c98bdb0ca61ad41a78a0d0e2a1cf44bb870314e6278a222c0710102020c0858445167e2e041a886b510e20f240388083088a02045c0957116e22c342ea8b9322de0a54aca8be10f321c4c38095d690e301c4041844502162cfc0408b8106a2565c038808101062e04ab8958d0f3301c40418081170255c45b88b0d0bae2e4c8b7829511f11e5e2ee89d8888b060403a93a708891de6000836f0bba559c91c829515f911161e98071010201dc085807515722cc422283712ae22cbcac5884b16922bec2eb86b5166645bc38982950e0227720c0c071010201dc041810b00020dbc33186530bae06043bc87970b7e087c2dc85b315f62cc459e8b43168e0dc4ab884a70802562c2118a008f2f0204041810b0cb6))) (q (q (ReplayFast.packedGroup 6 0xcdc80d50a38a661cfa84dc0150022123284ac19305a65412849d09303553b267648352a127073c0e88712880711fc1ef83731f865454812885b0b1a2044201502586e640947e150838e7e1d0435c90b8a0d353548f34dd18a661a7265ac23512ed001e00381a2864300bc852426383ae0774144426186422afa12fc26104be098c6644261996a09846e8506384ee064282ec1d903aa085279bcb77050a09340d54f0f81464aca74bc40f06f931a6040877a96b302242324641890615d480894c489fb191432084fc930f01ac4c347478baa1b6c36245498e8e1524841484596b2211474b4b7784920a1253ec0f5010a1daa4e2c32922692606a8088a88e8f152445791350a9222bc3ae875b12e641544b68b770fda216c35486f30de21d1c53e86d920da524439f868520ba41a412e830d138a1b644c04a7d8d32175c4ef8a53059a3fac7b189cb0c2229f479b8a1522460f944fc8f0f13363c4c4ca8c6913811d1e3ad874712e9272e310877f8db61c4a3a3c71d16ee1d6c3ae89730d4a1bcc3a3877f0d521fb442d86d920da524439f868520ba41a412e898190be0c3430890628eff277c4e5949107c217cc337898103c21dfa831c9a3130626544fa4ec98db2402c38a8bbd06a9302e60581f91ba52dde8318ec90b0a13d45bb50638b0a13d4831853b21230c344885069861a0c5c4d150638fda13d483190690482422e18b88e4a0d30bfc17281e30632232a831c5850a75417617f945a9d93161488d4b779d922dda82ac68b2855178e2e6826b04c24fb42f14b67a4322d9a80ac30d1d7d3f9ea1694108c6f149c1f08ac5282218fc9e4448581fe4b521f8c6991ec60e847f581a903a2404435e848507e2424c22b83d5012200cc023879b1fce19fc31b50119fd63d8c0e881a907421a64a9984c329de037c08383ed1f36115a7ffc337212247d27e4c09708e93e9e01f81209ecb159406b8f651f4d3f0604a823a9f6b3c949f54fb18e3611fc8318fcc9e330cbc78c4fab8d163e9e2b28ee49f3315a42e14f4f8d26221a78cc1a11e9d0fde02583f68d9b1b3478c4f4f939a3d3c8584f8da03a2f120d8c1b1216a074438c4f858b9a1b5411f88829efb1afc35e86b7298d3ce608d832b0fde1cd44434f218d2e06b278bd2c10e79105e1e98f8c831b105c01680310192033c009818d0701180619186009e23153ca9746398e3618e25ebc15b17ad0c46a5783109e1b1c7c8454ef5865a439a278c11109e12a5e33c8a96957f090455f44378aaa10da76dc3271f8139d607d815c9ce31b3ca9e48878de2221a72fc6d1270537563679414979b1b3ca86426f8cea09ba334c669179936f624a80009b771af413e426d860209b240fc679103d361e2ed92068a9b1a442a648638a5a553a346c68d10c5360e2ac90c085370c8414d40c381da030a6a3c0a525650c3e125830e9a33023c0364c858aee459a641c2491f91319e0ad90a298c3056c84d4c0982b6478a142c15b05090a2e0ad828a850f056c14346e582b61b925f2c15b23152f7e193941c97af09249f14311862e0c425e7c6cf29410db600a836c979b19648344bc98e3e36f25e3c71b279d1c1e36a8706978b0ccca6f4a13942600025dec3d703b63e8a061c0a301852e8e5ca86078c0e3fd25cac15b25b12e4e1539058971f081c9d74b83860e23aa4c5c98b28652e0624084b1222a205c4194b778eba1cf436c89728e871b643a14b71825630aa5b7c6510cae11425b6c6b7098d2dae6a3842b1a952d9e233902b089e46d48d04b5990f6474479b4b3d85521b12144c15b05112cbe25c90bc964f0414967918329f1112e75c844b271d2c962118421079a024423b4b23807a4c8258fc3b5227113c67b684f0963b25e4493852912a90af607b826905792c6e0ea86c50bd618da58cc0830eed2c3e1db808701f61dd2586c0c9002600a4018818d03125092167c2cf055d2c2e01580290c692c063888dad03ba425257fc2b5224a0ac257ece5f18fe10ac732427d821a09f2577c225044637d256fcc6718c2088463f430f82b60c3c1424ad982b6093c1454ad1807e4fbc8bd416b8d0a085410d816b03292b3e019884b03b61c4a566c09d1dc6212c3894acb9cca30241fe8e5a958b1b3c2938f3924f92b06328866104392afe368830323b12af6335841e95770cec7da4ab9a39205e4acf4ab586721d4a4c6c6d513192ace0d089cc80a301446428c870852320a557c6d90e792aae36c910e949708fc5254aa78a4e1b3c33b8f3910f5091e1b9852f048d2a7e0ad82d50e252a6e23f86fc952f0c9418295a2848f091c7d88ea8952b1bcc76d4a9186e605e46ea4a79892a39f2539c5572029292e2e68fa6906b120441a90c0948f051409e8d0e940331540a08c1e93bb16b43a849db9b0609ac6c949d99ab643bc68244ffa45213fa14ec49d01ae0a724e7cd871b75272633c95a092870e94265481d84821b5c2978677103924fe0ad82490bf921c61b98ea8903b0c0c7c282e68f3313748994797a69a10ac40e478d811e526238bc1d10796181c31846ed83ea3462319d17725b909f689d815b04f913e60e683490569105e0168031019e03240ad93de8577178447f41818dee464a065c339203501460288e77085639d2028c42f085a39c2002c10b00a22bec00280cb03020aec55a931125ca43a420b8b010112) (ReplayFast.packedGroup 6 0xbfc55582b9059a0cfc03087390fa21eb447d908b0dae25dc465894503c611f454a85cd0b9e2594383896c8f5b3e4c47d829b12d91d9623e86f921e11c1e36c86211ea24214761869920f5096e2ab887a80c3140419f82cd0572100c18b830d05fe2aac36c873b20da194433786830ea6018423d825b14b6216448b88d5120e22f4476890d0e3a1b5c0bc823f0de217343fa87ca880b1bc43fa425b8a020c5c555906d04f21b6439d868300c2282419f866f069a0d2c186872b12ca096c1b98da3080a168c72d44059c1e368c0428ccb01ea1bec0ae87ad10f21d9212dc82912050186280833f0db21cec18b8aab20da1a0c32982cd05ba100c18687230e0e51b4362825b00c21014275895d07a62fcc492852b159510162808aab0db21cec341830d062e0b3439186530e0e1b1416d906d0e1e0cfc32887530cde195c1a6834b05ba0ae420182ff17e22fcc20289e9124220a646b8ab9117d1016362825b00c208f437d88a51f5a10142d98f9b0a2a20a2202c5c50a864dac20248a589ca1b1412d8061047a1bec05e80330a3620a47cd85c50a86101646581e103f625dc4b2840512a520a604f84590b664bd48c88829122e3e344824829a8b6229441487ea97e7140436c873b0d060c34166833f0ca21d4c5f98a5a84b7003412d4bf18ca2182c0b890928e0f140436c873b0ca641b41a682cd05ba0b6c15c8403062e0c34555872322161844362823d21de2fd48ad8bf10e0e23125f8c6d90e761a0c280834d067e2fc25fac6510b920f5482891ad074641c25f9c501067e1b6439d86510ea641b416682b9062e0c3417f8aab10b22fcc46a485991f60c94121896b11a221644754bf3917a23b4486823f10b30dcc42c4bf1a05e36a42d48e6694b723bc4958325120529160688fd9025204c46204a3f9fea43bc1d346ed8dda348a4c5cd6f195209a46b249098876110430748a592660a6c478470785fe422c383895a90b7023c019457f8afe54c42be4811827e343a3f3ca3f22ee29142ac8a5a8f331e645f9808717e11e66041807f196119062f691cc8be32fd4602826917fd05ce0b981ef04b7002c12d4403914a140417f87991d921f4432086d90be240bc12081e30dae24944b2867b02f2446c7e184031da6216c4a982eb1022045c3f38eb1126917c632087d103c61c843cc85851d92140418b830d15561b6439185d50cfa41b42f8907f0a3e14e424185fd108a52cc6c38f571c26003c1b7898b1d6225b42e78925126a25dc33d918b0d223b523e8d0910a011e66280830d1ebe242c2808317061a1e6446a46fd86621bf23ccc4dd0a021b6438a834d1f320cfc80d82b91f6e18443cc8ec90c821b5c2808317061a0bfc55586d90e46245c48488ed0e3a11fc11f86f30e0e243433e85f120fe211448787470b9e423c35885f70fa2524a7afcec90c82140417f86d903c625743cc8fb709ba184438a82b9067e0d3480d8f991f66090438390190a3e090480d895308fe41544958f5f11dd41560f1811b283d40667cc906d064e4f2a7ccc5331f313ece28083172a0e237446988eb08fe3d7a764cec927162572764c6832922147c36c90230c82140418682ff114a254c488824103c6152c08d9477223926160e88032914b422c2804181847e0602422d0ef1eae0df489246419556232a280caab11963b24422850123b21b6480c89251f662442280c6d92032249465a871d20d20b8442285cd0a02460c764898511ca1b540bc88fb034a08fc3798fc310a6216c45287f51022415423e87e712da25143208934930b1b6439f94f50a01211677489648a03254c2808cb50abe261436c884523a12616280906923a23ba465a91e311ed14067749207121a481c865898523a20f7c8ec8ec90db21cf4328873f0a3e3ba48e487ed0ede25ac3a885430a01481e4c291d91d921b6439e866f157226148ec81792196474436c873d0ca254542a18751122d432e4c289111d9247648e487ed0ede47442af887a9f6747243f58fb310e126168e889850abe2aac77488c70db221124c2caab1dd2231c8e886d90e7a194486589850ea2150c42250cba3a20f7c8ec86d90e7a194439f851f155609044ce87510a86448c08d90ca8a03046c28051e38de652b28ecd18311c9152623f85489d8b1b4c76293f0957309041808ab8a3a31b6480c892491e71bcc47951bf812241828d6c46d08d600ca8bbc55f2915302e6698e411ba6302c8bb519f80d620628cec55f0ace24ba8c9c5570ab624b28c8c959127a2374461892f26de2422746c5ab0b523a328c5c45b1269460e16a86d90e7a194c7748aab0e46462c8c89183050d46461268cc52015462e16a8283230709f487b4ec9863e44d41668ec89c93392466484951ca521664c688591d5145de13588b883f307e48b4c5dd118d458601580310475456e1669134886f0e3421b4a3f8aa6153c2a58a3ea29f52143885139865a271e1938333138d44d619688faa0ff1b6433e89cb0c420b3483f512582da17da88dc675209141a636c830d20d13d463108f509cc733542ee8cca9b4b36942d485ab1cc536966d385a51b4943be009801504b5439e67d8131188543866d58d41025235e286fc5dd0776456a6e7cdcf1c3609a466050c1849a064a447cf0d108d01260d0868f065a07941218049111d42e60ad82c70e250fd61f983f4a14b)) (q (ReplayFast.packedGroup 6 0x311c1014c6d87d242da101c687040619b261ec3d70e2518e63678638956f56a455b4c278b560572555c687043527664ec8aaa96e30b541424a4796e2309c0958a46984f30f40948c2698bf309c636829518bd33f60dd8dee97bf12045ef4cdf8696547a64cc20b27c131966eb8c6519bd2b3e0478ace96e33424627813d1ab9291664c8a4516e23f62577c62700652b7e5778adf1b1e3842630cc611f69314e686814918a530be67e8d7b0252350a505ca0b1aca30ba55ec4890be9196632c8abc9b87183c9ea81711dfd36a632986630835108e32986630845368e14390c10505363e1138dde988f1b0435f8c469b134e541434d87815a53826c2d19908a535be1e7939c9acb04d464b4d29806234a26aac02b004e13ba694c02d09dd32665228cf89403041c500420d82d23c820ffc20d03fd2d365a68c991b86070c7064d2582260b7a691c1db10b5347e46f89610606242a68ac97912260c0c4734cfd825a04cc67e4aef95de2b7a1f3d24507cd083e329866504390806100820f0cd9344e3298665043533fe9af805e995f195c86144518ca2527a1f6c3ed08a132b66928e1b0532378a655c6572885276e4ed8cab195a09946574c6584d238aa625d329231a31925bec3ed08992d3664c8c4a95f349b457c88c6953b000410a8a9d16fa2e240fc8b4c99eb12dc3074cb19962388469d82951be132c66588d290522347a658c2930532379a654c293053237a23e8c293053236223e5c7d10f952fce5f98c4e988f02fc7aa4c1d827230725f8c087188d27660428bf08f9727643e58c31029233b2653c29119fd2aae5558bf0993704a409981351af12aae0448aaa9933071c0df81c510ea3732625c875189531962ed86c490eb06d490f8874989707040e48dc6988f0edc7d44c1783e6231a60ac7b102fd304e0e6803284d7304c689826b1a49276e4ed826704d23612609c26704d23452281c4810a052ffe2cb8e8c95732ffc55c494183922502602ccf7026635d2225c7550ea619442254bff97fe04ac0948c1297ff326c09e8c168fa31f2c3e88137026630725fac1d303b20a0a5f9cd09029636ca045c08b00652fc66c78c4718c92cf61e6809700652c3e32a866708412ae660a8ca702623262555c07b189d2a5620792ec94b70f140194a47826233d202bc1f500ad28fe0fa9168941704e40988d54941304e40988ca4940302d4072494187824aaa499c78f161d243626080e88d031a0447bc6db1d8523861a8828503ce081c006931c91b3194c331841e914b056c13a86c48bdf17bc1c2487990f2382c0df8dca90f307040e28dc490eb21d443c81c7037237aa43cc8751bb606f47064875837607240e28de090b3099c1358dc8908b070499d482d8b5e1044190482988fa20963788f648faf312c6ac813d1a051f466798d5b026230ea3e5c7cb028604b409f8c1e8f972764095812918491ce625a8b3c82e71c1c0b98129025e30b2383c70702e62802383cc3119da052c6b146d993fe282c2a38a068cfb092c48844318342158c1c684308ceb18b41e58f2f241119be1938249049617fe19688ec8953120425492f88afb0254a374507861a3b2a280c4dd1f7d0bb608d82ec8933043c04d9316886301ac34a8f7f0c8e1f5c32694c088071974333845087cf198c32d845086f30edca1c846086d302741ea8474862f05a479683d10bda3c4c0fe83e725fd094e8db91f883df04442754181a002074479b41738256291a0b6c02d29a5018639186d91556140417f830d062e100c03082532016417c30887d10e4219d418f833902e6175433e906d139605b4811904528fe2114362847b0a0e1d4434481e5124a06040f786d704820b943f587e912da1c842e790e527fe22ea0f7c8e311b610c446f418191b224cc47886d7030105b60b9906d0a3e018433e86750a020c7c3e886d90e2a1334201831705fe2aac39181ef06f207940b6836f06d2254c23f8499104a3b4c75043698dae422a0b6c5d50bee384c008816d22c907be0b9906d0bfe14e20b9c2530cea0ce4280831f0fa2018480586d90e2a417c2018317061a2aac0f781e50c22133417f86d90c621a5c846854302e61cec33786830afa09041b482e5117e231caa487ea8afb07ec47088db11a6173423e90cc86d3472455c87e9128223dc7c8847d225d07be0fd802d09d6411447d8945093a254a0b9c6d90e461ce44ee8ed709d648bc02387070afa14e41f2866d02e61b143e58369091a004400581ee8f970f9451f863108a20de4205848d0022384a383c5070a121b140b9866c8ceb0184129905f0db21c542018aab0ea61d5432894910b5a3b5c275802d0222549a2ffd06d0cfa1754030825320be100c2808317061a2aac36c8723208a491c42286c5211e426c70944058a6641b2129c5012116101436b87d104821c8438380610806140418b8aab0db223ec4bb88cb128a2594899885f08fa1bc433e906d13961334308851f12da173ca0c880b10ea1fa4430882d239217fc24c831f03360dbc15782531c25101636b87d104821c84201850105fe2aac36c85cd12ee232c4a28675209211f420247078a020c3448885012116100c4a289770df22aac28082ff00c20c3418b90c908fa1b5c192947911521c1c3d6cfab12d91c1e37c86d708fa0c9431d89cb11960c9436c8ab912c901862018501062e) (q (ReplayFast.packedGroup 6 0x3cc07c8ca29d2f3a5c09694609d2f35e409b8c429cb3396464d8cfb027633ca3cdc09d0f3539de38586c49b6716942c78db29ce305040a38d04989f169462742a9816e0aa40744e59825a04a46a04c23825604a46114c05a1a230126e9cdd31aea04ac63e4dd3825a04dc61f4a099412306a2efc3311ed508be2ef822e98a72bfc4ae4817902e314ca3a46a18e321c5436d86a092c325849bf88c49b63258446f83071189330e01690ea8bbf177c248849319850e0e1c2838300624b426cfd3f31cb10b8e1718910902320446b14d9d86523b7a180c91511d20c044674d97922225d418288ca95ff15240308afe979f2f645e74d91a25624425c1c333170523ce37888f297070cb448048d192fa2e0c46842cf813a4e6411d944d039a0b3a6b4c8e512ea0c0c4884d579dc61c6267cc09722f533be1998eb099c3056c8e5494181fe250261bc2cd0e310b2e16582c900652356182830711a90aee48a82bb12f130ce2d48be297fb1734390824127da3aa23e4c249058e52d43e442d997fa36c216bc2d905ad300e0e190de97fb167c2d1859b1b5d2f662cd85a31b392f3e72885a91b3d2c966698e2704d2374a57fc9730eba25da554c9731222544447d42bb857625f2553c3391f262bfca7e82b494ef29dc1108225186529de61d82231ad127cea5489128803000420083fb155126766a994491afd229e0a1814919f1210e6778c370262355a40bc817026604c463f48179a7e04dc61546398c7236440408bfc8c73021403f8c02893700041dd83af17b10bc603082f088972f742d58b4285e32574178844b0cb647d44bb875b1da9112e22582f10cb651ec77d444b85e2049429d939b21ba2ca2178c2f112b90d8e23f849a85e301842a4836305e213841a783410c7247d42bd87550896489425c8d968a9345544bb43638a920bc41a0948106c5152603082ff09c2138c1788549200625d429686cf0eb63ac440b893f1d2d15262a4875b13f629947589003023629da2a4ca8913f2298c7618548902f27ec4ce89e103ca19e412193f68aa3152c2a88a228d171a2c3778ed08ce319c413042d785ae00ca2a3c47f1fd2151a39cc11b12a50bc677d82f10c711b6603580488c7315ec03082ff0a825234501836306160cdc3aa854312ea26243678ec90e6e227c44b881710861b645538ce114450d8e2bd806105fe18e47aa42f19daa3bec2bd806109c63bfc39c91f506160cdc32887552902446425c853b114e0d64387870d1bc60bc49db92e506c5229e4538b250126468239cc57b00c2138431c8577291e4dcca40908d28120ce49668e768c733bfc17f863913e6295c0f28327179d18e60308e71062a1ce431c88fb059a0ce442f87550d7252da39cc0611ce20c54384870f0e7218e447d8339086118e64a990c905fe152c31c86f71eae3d7e7c9896c9eaf0bfc18f95a5122139c62bd82ff063a056c39c861711f6232c367867921aa27ac73889ee9d93264c5158ec914ad3d5653a89f9146e298c0f283270a42046c7f34eaf9d5e2712463c9c9118e53727a8c8d111d624ac123896a918f19c44634f21801a532277fc52d12b93bee4bb91571dab01844ba4ec98cf239c2762c671157d3b0e19489f89d630c9c4fd4a7794ee2a244fd899d0a5a2202750c52114c53a5e4e18a8913f6267433c8abe96af2d5c5a44e8f8c16250a225c7250895365e3e5865f0ca2514c99a8420968b365c5a28d530262324a626c145189932366468b2a9d1b01c455b46558caa199c20f45e1927624dc48285e111e139f61ae83af0725152608d8548983b20041c9470782e61c1c8738135183939de1d28e768e7312e439c87549cef132c241853a9cdb024c9d34dc988863722710c0b5228938562418ec08e731c9408391b70e7203823cbc3b10f2d34b6696939e9c1f40448f94e0d8106577202bc08100ad1526290854882e7045c0b942ed864a0bb2422c0f7108914962928ec49c171574a4b42bd83820af227cc2c909f137c637a93dc9bdf06dc8ba4d7b812635ea1f3c3e71a4137a61e68e9682fb06dc0be4de789ba50a26f1c1d520c508360e5820c9bc3124c9c64ddb8022519a566c3d3159905ee7f8817a8c8f0cb4323479781061e5a6ebc71f29a136e669f8d77028239b25f5c2ef06b10bc6522812505e20bbc2598db91b2e04ec09a8d3e968b04d409c8c2a85e30bc40924a2f8b022fac5178b449b7355046dc4dcd810a021c70a465d8cba199c22b462b8db618ac3894b2587a6026c23b43639b922c9420e8363254133fe98194bb19fd372604893f49a43198c32d8452969b0f241d2487590ea2d32178c72905e1304614982911a4130366068e8f18220ff473e419384223bec0148192943f287c497d193125e158449e4dc78bb2175c331865b2a25303e98893db25c930366e38c0d07f6303a6e3c3ff080239da5e8d21321020aba04fc09f17a12dbe766909705f9106e1f28b6f0835368e0e98da2818f031c1584da39b4606626e2cecd212e0be26c7c1d51a4935ee93891aa9acb02bc8a24c47988e3a026aec2d506b5343649c8527125d325e38088e698af0d243aa4a0b9416315a3bfd2a123021dfa646c12f0256325a623c42f19192f4692e803284eb09d40eb918c8fcb09043f2485d80023ea45f883af17a110c67c9885d15fd005e12b801684070cb4218405980b2) (ReplayFast.packedGroup 6 0x2a660008b4717de2bd45b0810b1b4d006600c956a92c3083c00085d51659107e000836f0cc6194c20f891f12c22ea213bc00106de1afc35d85d50d6a075413b8c4a947f2fb42ce8be691af00042ea8aa316a628fc5dc401991ae00622d1c5a31682166c5a145a38b4630ca549c10b00020dbc45f8fbb152502060858b3101022a62578c491092e2bc25c8c38914052dceac28be6969f13040734add80021754a4a4adb80020dbc32985db03aa4312557c10b167e02245984019a492257435a80190e2927660008fbd0eea4d5c3d88b5d16e64ee45f340198032235e2ea85d70d6a1c447d09050917f2f4c00040198d6a1c547ec80188f33083c000836f0cc6194c20f85d517522d4c49088d702f222fa00ccff10b0a00643298bbf155e17242e390290f3200041b78663083e40bc2eb85d90a7e15a4995885d13b20004ada8add036e2b6a00ccff113b2006401f8653177e2abc360828b1f6a4ebc1a2909d169735a45724019977e199436082fb00322b9436085d50bb6079c1458653155e35a2572c001175a125457240198032276687b925e8033194c5df8bdb0b0a199410b95b500322d2c97289d8969740bc7d49028803300045a5801884c7098cab681bf169d2bee5dd8afa96672ccc5c88b4097b700041db83b917b540be95792b48f33000408592570f312b760008b73092a2b72814c00106de49625dfd0f70d6a1c5491d86b50cb61c5419f82cd0ea62e0c59bc00106de2efa53dc00106de17542eb8b43166e562c936873514f5408e1b88712a03309e4389500b85aa44ea802d58d0b56562a7f4c1d729e50f9e98883e69fcf075c1424b2d965a2cdc54c81f916913f6616a923a89af135c87483e296f3107c7db4b558d6a1c5438886bf16aa130a599c0ff01fa2cca131d56d16f1027e2dc85bb0cca1b042ea86530bae551c318903104c6027c18e4fc38cc6176c2ec8fbf823e4e425aad06b2b012b4e5b0874916a90136026856715a52bee5a080f315f5378e1088de29f6f018429f4fb58cca551c77c4b4b837e06e45a54fb3868e0bd27d3c0b51f4d3eae939895e9f3303cc7c14f1d858a2dda583c20b07c52c0e5818b3301e22bea581c0ef01f62c0a0d9c8fb0bae176c0d99135160d387e67084bd1e39279619e835893c727943ad875d13c534069d794e926c9312604c823a9843114410a8caf0f8e0652421c8431842312409e8d00984304ac0948c209ba7374c1584d9597ca08626c5cd95052a362a70ecd930e06387a6c9c7010dfe38724fbc9f71b2527864f08aa69f1b1ae490e8ea29eff03d49354c3999e204c461c49e186720b244f04f6b8206271a714c6ff0e0638a25e9c3af07722f4a749cc711a6204f46b84aeb8e062baa580c0992971278681e82b68c5f18bc1d249c781c6039c00880b723c10ad667584c5229e2c02110c22105690cbe4f0832f138d34de774816a96b3208c5ac4d2ba7ce41048e14d1b8e061362656c1e9212d327e64f8cad1a620a546f64cfda7123c0438c445d92e65554882845c93cf36b426349e593ce27943af89d6996f072467e4ca98e0a257a64fccad05260a4468d4c11819e03340139330873f32a46088d2a844b327c65b8299197d07b60f6839e844308841124ced8cc633b2607c41d1a6e303c8fe4ceb8d6e131253ccce914f23a4a644cceb1d2a125473f4c4780022bcc24a8be2885b0ef41d88e828853311c214842d191136169d08d848c172bbc30543f18bae0fc2653c4e309c200ca62dc62111ed2bbe3128aee90b3329c680426590b232cc1328cbe844b089462d4ddda1d237727b2c0cf019a44ec8a94f57877a13626eec1e90d0a1144657866c98c7394c2528d38856b37746314171856a0ac40b8903c9a6b49e4066848b1d81223e447900695131d6c4e04a7f8db618a483349fb8942129c69a49e1951229fc4fd8a89138609844f04f55a2f633e46aa85c694971be45254b7da35a2df2786d3990e313bee52e89cb14bd227e2e6889e9c9b1f048e084cd28e10e6e34c839b0c4a18220d3c627034e4bca725c3152006357250dc47d113d27361139114913f1c8412086d722c522563ac8a1a895b2f1c3f5429788fa0e3437a889f113a21847c8945f112a273414b8611205212b2699ce4d1c96128c6994eaf8f8209f481c46818c421a048424ea182b643dc83a8d5d09ce400a72cc8210c35389e24086eb0aaa0e3480284a91092218437f8894841b08341444df7915622a4a448f0c9ba74fa415b4db98dfe1c047114681a0f61a026d9c6f904862212630c72918c1222e1948eaf1115369e07a8c0294db29c44e58a6c9aeb389c6a082951bed357e0ad87129ab31adc3894d0385fa0c72676c7270cae197c1f4804298fb35640a08d0290232044870414d9ce2356c0a68cec873b0e74a7248d980020dbc46c4c2b8a5a3a82288c5110a3506460ea819088ef00bc0138476914f229c63f8d3f027a35da453c8a7188204fc6154c05980a357c6d3813f1a1530fe61f8d751a7a04f463e4d75827e050c6144bff97fe35d26d7cdb9190204fc6164bff97fe36ca6bacbff1b6e164c6d74cf79ba6369c6e98d5f0286314261fcc3f1aea052467b4db9828632026b0c13702863582408ce59102132066408d79027a35026bfcd7f1aa604fc6dc4ed5a0c2113a768c3d113093b261e083bd1d213b0e12482869d63)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb140fb409f883e48cc04f8bdb0b0a006436086bb0baa175c2ed86b5000a2bec22581e70afa45bc14295ab04c6499c0678c11005e07c44ec849f1fea499459d457d813e107c919844b04c617542ed81e7003200041b7865b0bae0d143a98977220a56e45428c2f24d9112e332865303ee4a2c10b92e5156d0cbe360832e883f006400085d50bae18b4209d26516e50cbe1458b4a84f3142c29f409f813e09de46c828084c70064abe409f813e09e40fbc01903ed027e2e38281013e06747fb409f8cca1b0404f820504160d2c1448b98813f0fe48178bdb0b0a00642ea85d70c5a25cc933809f1166014c12fcaaf004a208c2328fa9167d027e35f86c1017e3a32027c3051391006602780191f8a55ac00c804f01364aa2027c09f065e098c027825f04ee006212fc25f04c71374131432f809e027c00c85bb04be09de08886b50e26551c0b1425f8cb6194c35a873d003225741a38a98813f1ad438a800106de258c00c8351013e1ad400c804f0ca61cf432d86650d820d1c16a875305ea49d410b825f0a92107a12fc65b00320d1c3a982d524ea199436082f5059a1ad438886530e7a147c2ea8fb5001648341978b36813f00642d886b50e2256048358b55059a47bc3b08944809f00645df811105e2027c2df804e813f1ad412f809f0e25097e5df82f12a8e097c00c811102c6098e329949100020dbc6d480190cb616d43a88dc704ed097e00c821b8b764e9a0fccaf10001027e1a68018812f00045a985dd1771006604b951f0032402c16a86b50032025c089800106de086c04f8acd1b51027e10d8097254e027c32986b500321cf4387811304be4f84566879903f21cd4200892884bf086c04b92a7013e194c35a80190e7a07643878113041e02549a3849b04be0f4c8ca8faf1f7a29ec8d28263000a16147d4425f8032025c0ec8113013e4a9c1078095268e086c32986b50e7a1c3cada8fbd14f6097c0858113268e1614272885d1f5e098a10dc21b0826025c0ec800106de198c32992030475104e10d80190e1e027c04b92a7041e104c520800106de198c04b86532406076400c811309ca00ca10dc09f0ca61ad400c873d0896086c04b92a7013e194c35a80190e7a1c3cada8fbd0afa25842a0810b059a0064387800106de4a542eb85d90b0a1374a87885d15ea03bc85e8ad68437025c00c821b07a616e48d2421b8032025c38795b503b2044c04f92a7041e02549a38eed0436097e56e85d7200a25b210dc019012e076408986b509ca16b45678faf0e0d025e04f835b0032086c140800106de36a4211809707a63b9a10dc09f06b60b5400c825f0b72044c1e984eb0502104c387809f0cca194c10d8adb0baa2a7446b86b50e7a196c6d8853b28f6152212fc09f00321b0412f8a6b050a17542eb86b51fd21c4a535c2d504bf027c1ad828111b2027c332865324ea085c60886650ca6027c93a821700321c3c35a873d05720a0412f8a418baa2594596895c84bf147c04f801900020dbc32d85d50ca61374aac85ad13ba254c6e3897711ca232c4ba89652326097c72f48638cca194c10b800106de17545d88b8517da2d7ca9f8c1683f300042ea8bed16be07e4556444b8b72150213bc6630d7e14547eb8a1f17d1027e66f809e84c703d40778ad6813f006404f83d304c60bc435a8ae114821c4a04fc2770ca6027c000836f1b52098ca48886284ef2b84131809f17da00041b785d50d6a1c4c22582772a7e29aa431c86315b92b86131801905e20f5c91784ea84c70064131865b0b661d4404f865329222b849838f810bae1764178950f16062d0c5f4812f1651098e1318ae10d6a40624a6d2df1429098e557809f00020dbc6d4801915c24c1c7c085850bae1764178950f0ca61c3c4a6949104c63f5c5a18b9701f6217257ac10b01ea3ea2570c019013e0bc432d8ae10b661d4457a4b038bae3f5c5e587dd08ce287c7e58d0c95eb198c35f851500020a042338a1f17d2125c57a4ae1813e00041b789639b520a0600085d512ca0dcc492409f80320bc435a809f021a09e498380c900160a047948ae1003200041b786630d7e194c2d685b90a3a2de2178c4dd05e10a0604f801922760a0413c8263021a4a7c5818005260e1ad44b18ae1987a13aa4b1c5d70bb2543c32d86630d7e16142d685b913ba371c28e885d143e2d1a04fc6b512c6027c81189630a3e006404f85b90d6a1c4c00c85d50bae53cc0eb8b40813f258c35a809f0e252a8e07a80fb15c1027e4b1951f0032258c5b0851f168200644b1865b2a8e48bc5578b6104c62cc41eb85d70bb2161426e85ad13ba543c6e38aa3143e14c42998fc322f6027a5b0c5d50bae3fa2598cb611662258c360828900c200041b786630ca62eb410595ae975b19943608b99863a0d0417e4b619662076c00c83d700020dbc33186bf09ce16b4ad6851d1f6d2cc64b1851f04c62abc5988b418d820a2432d85d512ba01841ac831f0a9247d44b2897511ca3b144884b3192c6006432d86630d7e175c2ec858509ba16b44ee950f0a3a371c50f8aa3968e2e6457a80f710b9258e00c89630b72196c4ae8061067e2a663a9854892c7006438782770baa175c2ec8a9905e22574a878b2d1546258a596c00106de49b492685dd249d2a6600c870f0cb609dc37d84dd0b5a27746e3897729562a62551d5b52009) (ReplayFast.packedGroup 6 0x64c817895d0a824cd492983f905f655c4572957f032e1f3c0f89029152606f42d48be6832f175c10781971b7a457a0c9c09d032502a601e84d6810300f4063801924ca25749278b48809b01c41a78071040a00f400c80c700020dbc2ea804d069602043c88b3324ce257c4b3926d021616a45f38c0316b9020600c807106960814063800124ca2d245f08b631736493c07d81c117e1013604080a90099064e1e9884a809b031c0c98071160e00f400c86bf0d821aec35a804d1b9254647f94193807a00640638071000249940c98b4917c22ac492788d907fa247a0c9c00128a6081400c926506962bdc5a48be116562d8c5cd92dd038224ca063c071007a0064abb8f6d00e200641b89579007a49244ae40718102064c01e86530d6a098c39e80190ca649940388b4902120d0c5e1834d22522e6c89d8ed924ce2c5c063829311f901c600c926517122d6c0d9879106fe2f9c45f80fd0b5201c20d9c01924ca493c4ae4197921e232418289708327194c35a808103261cf487480190baa194c2eb85db0c5a49941a69129032e48f447241938102194c35a873d010200f420f801921d249142ea86530bae176c316926509362bdc5c48b4901ea0c34894819716c606fc038924f1b923fdc56a812b165502fe00c8a8a810300f400c90a8809b00642098000807b013432986b5007a1cf40c980be807b02fc026803d06e216bc2dc85bd0b0a08141a58b3324ce4a7c1b880190002175c002878b22de087cad587611f7a293ca27915e807b013405f85bd0b7216bc01e80810032175c2ea862d0b0a00041b786530bb61ad40c990e909aa44a45998f65032e21d410f8af9117e3ea20c9c5b90cb616bc3a880190bae17543168977032614c423393871505064e2dc85af0cb6198c35f929f0a7e1e2c28e821f2b4e461422b94fa807b199432983e3007a085c945835a807b0f8c94c803d27520c5476c8706817f01342dc865b0b5e1d444bb81f3012f006488285d70baa18b40008a8516e5016e8828a8480b3236400c800117c22ac41fe8053a20a2852026c2770cb601342d685bb0cc61b042ea85db00b2014c983929f2276016c0f38095050a535c8fb834522e21f2a02dc6650d820bec32986b50e7a196c4ee85bb00320eac1ad4053809a194c35a80590e7a196c4ee897700321b042ea85db00a6079c145805b171a44144e0405b809a196c4ee805900a617542ed81e70d820a2c00c9579012a16b433181d9068a212c69284db23ee175c02d82552461016e00c86bf0d821ad4a239265143e2fba029c059009a16ec32d89dd0ca60d6c00c85d70baa18b435a873d12ee1994360805315b60a2c04b8d6905f641346804053809a01642dd865b13ba194c1ad81130032175c2ea862d0b5a19942ed821724ea07541629215017e064c00c85d70baa196c316805303e200041b7929513ba25dc2d685bb0cc614c402d8033268e136c8fb8aed125e2d1c7bf8b868327162400c865b0d7e1764988917b1eaa34840158e8e817f006433286c105f62aa202cc04d0b5a006435f85d70bb20164086929f22760c54972858b1a4200ac4a18d5480b319943608059040a3264a29820b06820d2c14485371a050166026865b13ba25dc2d685bb0d8217542ed826300b20d6405f81b31a5600fc177819305120c720d9c04d0b5a196c4ee897704c601642dd8585036607ce29b828083671b0435a86bf288e02fc972800106de4a542ea853f07f206cc789878900a62a8c12f41b3803200041b785d50bae4414adc8a85191a49b205fc0190baa175c8748211062a4414542923d13810166026826300020dbc94a865b13ba16b42dd858500321afc2eb85db0bb2378c19f805925ca34849f48b7f017e16249b2802b1d1e355205fc6650d820bf46778b3915ea2b9a02cc04d0cb6277400c90e906160164918845d067e175c164825480b31b0435a86bf009a16b4a23830b21d2044c131800106de4a5432d89dd12ee16ec2c280190cc61aec22e853f05920fe402c805b268e00cc459844d09b6014c576825f125e03d45a3409f86e656e2038c10b1f510136026841f09aa07da026c04d253e02fa026c09f017e4f4c04f85b1009a02fc03886bf098a196c3a889770032199436085d70bb20bec0d981f30f9e0d241a882b1050a09e468a8b1524ce4cac3b042798cb61d44225897683e7196c3a88977003217542eb81f70c5a4a2c1a38a9d0bba2b4c88281f3133506ce0388d13041e4a2c8b78349036502fe04f85b108aa07da026c09f0d82175405f804d065e3b641e188e104f10cbe33280bf0d8201342c482fb0d7e027c08185b100020dbc32985d70bb617641ec931d25ca002c69080e309860e947f68031218a0cba04bc0190baa025cadc444b976a1d245cf43d98cca1b042c482fb0cb61d4427b80190cca194c0fb821724ea0eae162845c809b02fc04f86650d820134a5885310ef20d1c0fb404d813e16c435f84c5017e01341e18109003200041b785d50bae1764316827920060f648da8d21075509e63328653251a07da05fc09f00e30d340fb404d8d7e131432d875112ee1b042eb85d9017e01c469083ab0ec2013400c88951439027e04f844b083d027e04f88d90b8e09e42be45dd91b200041b785d51752025c507457d803217542eb862d003249945ab409f883e027c225ccc71db2)) (q (ReplayFast.packedGroup 6 0x413c92382cd083d111688c825106764d4c7278f931f2a374c66181ac88470e34705441f8db61c645538359063a48b411b89c6882b0e34a91441386663d3a200cdf71dc90fce1a2871887cf06742e343e38cee24921ecc6e72a71080e540820314a50f0e34b8dc2875720849aa4389801e00541f9889a86ff07dc17e4371816a47b4071436f859a1a82197c30918cd0a5e4a3843712dd0a2e51e8a2514c2274c4f882898486080a140cc6b18ba0a54612427991aa22f418188b884ef38a46dc8e6a84c7364c70e8e5484bf0cac443425597ee34241fe8d06819b03344a5855912b103362af8565127901be94f80cf019a49e4013800b091654940378706848b09149fe8139026a30a2122d0a11b6d087e75c8a46829b31f4097813519e1036640880d9029a326c67941e793da260c48781e713d508460f4816c840b081429f8211042f25cca758976842315b42e3414f8dce1bc44a34147827605320a1c2110286051c09d814f1861050e1088e971ac6050c62a42118422085c6268d5a842f04bc09c8c3a84233a5c6d5420f858a3b0a102c5c70a7e147c2b685690ad6067487b89771ad22444195820f1222251410288e4841f245449c894911d2090423e86f121621b5ca78420584823b820fcc691126907de35c871483e707cc4ba8677116a1cdca07893483e724a450789ab1d8a27a20f3c297207506ce000870b164d06be1df8464832f119c6074193822e36ba0bdc5111131044e36a8bfc821714842a340d9825e39c201ec4e10079031e2a784ec818b1be441a40bf8daa178a059c02d161902a632184fc813f1b3c7d840978aaa2e02040c3cb174501763788f3880b7021c61340598aaa12a2026c5630ec900f6675914e80331b4c81240058d2e238a000c03d0002025c02e4001807a00045f68097071200642ea85d70489000604b805b007a2f8c04b805900020dbc33186c10baa194c0408423217601345f680c7235649ec062929f0b160974002831512822384431928b172d0136000836f007a36a402c80190099020601e80590002098c5f680c7253e35ec556808107fa2f743c5821f02f5025e04b8059007a00041b7865b0ca61ad46d485bf0b6e49fc3a880bf12ed025e04b8059007a0064000865b0cc61afc2ea85d7013e16d42df82630a2a1d441c48b1d12ee065c1fd8be10eb22a1204fc03d071200f404b80590cc63f5c05981f8812f016401e800106de198c32985d70bb2098c5f6809f012e36a47bc85b70c5e064a04fc059007a196c2da8751071202a204bc00100b200f404b8aad018e46ac9e980ad16522c4404083fd17ba16dc0a08be8812f01646bd80c680e330743b5405b8032433c038405980b600f404f8059012e111400c803d09d200041b78da90846196c33186bf0a2a10542ba8cfe813f016404b809f003217542eb8fab0a56020204fc09700b6016401e801909d24c0c86780711692027c5f090891d6a2e4204fc5a112b9025e01e8b430216016c02c801900020dbc2749303219e127c04f803307a636a402c80190bae175401e90cf00e22fb47d58bdd0002025c2e5837308b60ff449883e71559027e000803d00e22fb41dd85d70bb603ac0868113020e2bcc5cb8b110146072481b828f052a06bc5ba4097803200042ea892706e6259a038c0192ae5016e01e80590032175c2ea805b0b463eaa02dc263007a01645a48a3f12b9016601e838904c6016404b80d9007a00041b786630ca6175c2ec809f1ef218bc2d9865b0ea225dc00c80010d7e125c02d810d00e24eea02dc0190baa175c02d8af6813f196c2d98751013e25da0cbc01900a5027e00c80010baa027c02940d98cb6025c02c85b30ea202a60548976810300642eb85d5141e56cc5084059807a171413180d9007a00041b78da900b2065c5f083fb1299016604b826301b200f4000836f1b520064331856d1f023d4c4bb8d55010245ec02c84010b95036601e85c5007a2d0c1318bed00022f741db810b0032196c36085d50bb602a44bb89730ae21d4c3808b9722ba278419f834516220e744318b8501de2d9493a80d92129065e00c85d50bae2a14509852f0a4e28120c9c03d17d200642eb85d50c5a2fb45f186bf09862f542508a50818f00f462340bf8032175c2ea862d000202a4248805b17cd02a600c85d70baa18b401e805b17d9025e01e85c30b920dfc32d80970ae2473c20f929f018d025e1bf8977012e4a7c3c580a90032175c2ea862d007a4a7c0bd8fd7017e4fec7c040c7807a00642ea85d70c5a49940bd8b3b0fb902fe01e80190baa175c316817b24ce0202054c03d00020dbc33185d50ca61764a038f7924663e042c14081aa5625e2038d29f0995013685990e2807b013401e865b0ca61ad43a880710e7a02fa038c6530cb6098c01e804d0ea225dc00c80bf21d244a4186926500e21d245f740718baa01c43ae895b118a237c7ed890a80e300642ea8967119a27cc473404d8ca61ad4026873d00e2031c953803d01020d4402680a916022e32063c071010200f400c8653141a44a454540a98032064a040c04d0ca61ad439e8081015200f4063819700321e4400c9508832f01c400c803d0cb60d143a98a8a8153013432986b50e7a00f4038804d00321b0405482872b922e340c9c8df11d21d7c47340a980e2013401e808101520dfc06386650d82) (ReplayFast.packedGroup 6 0x331c8f78286883f39a472e849519a506160c28284882b3dc41e38a271f723f8a208c11b0d9e09041818737158a225c326949c880f1be422a43f39e1a0d6a1d2c1790031091633d88ca83e707cc12283a50a66254c29b851f07e6240c03089270c9e23bc807955101962464491841512350fce488811b241621347c583f303ca0c9c81388e487e701844b9864f190623ea1d2c1f3046a09121c4c8cd10e2259a173c313235e1a140f48f6f1dd63c5c01481d32a6d09160f985370a660b3c4928977048a157c4a942cf8a6e14cc14bd021124a254c65a806112e62594144c55f2a9509164a9806112e62444195811b0dce1b24a0d954b048225948458ee883e70e24122806f040a16bca8b81f305120a5c167853124c253ec07342cf8b5e545c0f98297203a423494f853f081601244a982cf00d615746488c87092a306a167c8f10c9e2412024c93700d6012214bd08d08d615ec970947f22ba039c016863512e638dc4a9855912890a262d79517211a1c948078755052e498429f847108de3b9c1449388809325bc47e8913009225520f9d00f03e50a261d2841f00264d62122c389024a14c410293a90b5e01bc0929517237e0b9c1228f691f2e15eca7d4245aa2e42346428245059e51fc23a83d514161bfc4a3893712de23f4144891285cf46fca8b8f21201e1d543a894fb06d219443308f9707e643dc17343f388a2365c6964389840a01bc2d78f6686df34cc4fd8c62859f2c2c167436986d20fca173c33f063a1c546ca8718852f3df48f780e705521c643a3922c80df01bc4ba425fa8120e22123c333233d07ce80e8706824f24b44789445120901be093829700dd07ae8828a6480df085c037853f09061c9c10285af0a3e379c1e3910d03d6091ca9682cd06b20d6c19a81f70e2a0c7c17f89110e8e1b1c0f9424780de14fc7c3851f040a16bc0f580dd221a379c1e3848307c611b48f59525235a0b4408b81f70e3218ac4c29009055e0c7c16887150d8e097c1ad891105fe1cdc44b8ed3225a0b9a0f5d10d1bce0f1c7c3848303d653ec23a8fc92a5a00a439385011f2e038436d851d00220654655892511962394123896483d73e1c24191eb2a4a02fe05a8f9720b240d2037c127052e085c1f1871b024e08142d78953080e24944a286f10aca11f40f587c1059a0dbc03788e50e2a1c6436d861112ca0dcca9480bf19ad07ae4a2847d0aca1bc449283e308b223ec19880d703d607e4a7d89351e96209407383dd103222b46878065101e1c1c6f09185141107ae492846b08da3b9c6d69525022e3da487b81eb11ca207448844079256101c3e082cd0e2a1c6436d86111ea225ac9c0959b2a51101e4a5847d0d9e24ac1f1871b12021be406b8407127653ec2b183dd01ce353c58990f711d601bc11f8ca5110a20346f044079202252c495846b08da3b9c6d695251ed243dc0f5959b122e0c8ca0542ed856604544c242cf814e282a165c091206107ae38c90f724f204547718beb06b5049e4ba82050b5e147c165846708e2101c2378411024e085c27a90f703d62444167919d05d90b3e27a893b2b36516422b8636824f085c77382cf024e25da167c9770bae0cd416783588baf23cc23f88fb0dfa24d2167c33527020b3a000c0011c3d1756000946a8b97000463045c780023aba2d1c0011ced162600088a484030004100457d800233822bac0012629010e000804283ff00040ff42538002094a18bc001062d15ce0008b2683fb00040fe455580022c6a2a7c0011df9151e0008dba8a57000449f427d800209f2288c0010bf9140600094f889fb0004a2b44f78002376a276c001271d135e0009300817b000405e4271800209c213fc00104fd13560009216898b00048db44a9800246e224dc001228d122e00091bc88bb00048dd440980021022023c001008d116e0008f248897000433641ed80021b120f5c25f00021ca477387191fca4e2420f860315de19b48a981eb03d9107e81a8fc6859713d429f425f84a20cd41658359055e0ac406e8c12840b081412f829687cf0c0c87b88dc867701347a48ab2852f14c44a9425f840a14c412f82970a3e171c2a185730ae224e44a4943f108e21347c88f8b06762454092811b07ce25e426890c721f223fc068833918090f9e48a90f711d20c9c0f290268677171c2b889490ae624e419b833b1f2623fc0268970852f097c2e385710ae6150c10285310a3e0f9c20f86cf024a112c7e688490f8a1b3c22d955106721d4c344806b052e2514713896c88b71a54a91806b070e126c22e8851052d112e496893708b61344225441f84be171c2b885730a8643dc20f86cf08b63f34424884d0f8a3e2c367845b0a3e1a54a91806b070e122c22e849b8d2e3e4c307831f033608c40f289108917241c46d8327224d11761c6890f093a23e222dc905125a127447844578482090c47587c11201097e10285310a3e0f9c22b897d122a1a4c12f85c712fa25e4373851f0a8627144548f5d1d5a22da12fc91508b6097c4a4445b8b8e150c87b850111d224e41209007281a21347c58d9c84bf2454a06825e88af085c1f3851f0b8e25dc2a190f705db24444728d690656046c3f2412792222514176832b023623ec09387c11ad111562e7903f1de9112e19c8cf71e663012222c06b03ca180219dc33b0889107e19c955121ee))) (q (q (ReplayFast.packedGroup 6 0x13c2ee82010e9e523419b804d0bb20d9c1a2828b053a178c63990f507cf1c940ad871307ae13ac086828303fa05b214ec2010a865234a3f90f70e3236b4913851b05b2045c7b48c73060626b422289b085170d2419b833909ea013c0268efe840352343a8865f0a323da429f404d809a473c2b6865f08aa171428a84e70d6e2b32027c4f500c20d9c2ec8243068a0ce419b834904660c7c02782010236079489187eb0fd21fb43e2876f21a60a741f3900f009a3ae4145852728a2150c20443e782362f34a2886f70a86423476e8a28853b3e441f38a2d0af63b74521854305390f9e80783e7099a13746c18a1c87cf403c38a81f30d8e0a2c24e8a1c851713742714201863e0d2419b8339068a0d9c2ec84f5009e0184100828b00ba295a145ca59201e07cc4ee84dd0d2e0a2a100c36703ca0c7c1a285d909ea013c03082430466080452c900f0bfa2892100c31f068a0d9c2ec84f5009e08cc10083e714ae139c272900314462644182950a87cf403c52b4201863e0d241b385d909ea0d1402783e721ee1c5436d8201201e28e44da8a5529961be4181889e840313d41a2871903b61c5436d90f70bb20d9c1a0833906921c94119831f09c20fcc2e185c90e9e0da41ea820087cf08cc2bd83e721ee1384271c5710b85138651089b5080f0c0ca8543e78466137427084e31442400c4c7950a809f018429083e71856013a1f3c06114c5013e29086cf009e090c3908a3b08fa3c4420385cd1df5013e12186cf009e08cc2bd8991144608e411b950b194e0f9a290c54b0236090c89187ed0ede148488945fda1a61f0c756940d1dbd178e85e92cd24c11776a3f8eb88bb715b48468339066e15ec2ed926089eb176427a83668a071be4281440988aa42f45a2421d898a3cea100c6870c620804212900129b2102410e45db89060d2422a84db259a097c4a145d9867223ea1f9c3f30b91175e846869719e90d8e36783628a7f2d1439a8d2c88ab07cc2e14367866e2442100c2390d2e4234392843b1e0654b42b881e706ce41ec10081fd1ddd0c060e6830086273f7c2ba42e786263afc173436387c2149c1b144138dea175a200c0a908010e962e785cd14d90e263908f42841b185c19c8ab5294e0924162930d0419096e1988f3521fd086607480b708a907ee195855f0d15077e0fd8061046a053c19a8cb5202a4084283853303be253ca56892083bf07ec9c08cb5202a44f408b91e703be0cd428385330d26173410c891b1182375c49e4219866a479c65a86930a0e14cc28f81df227a045c80a942f2702018410c84131239086623e85cd0ce62f244aa88dd118613441d241fb8a7e0c4447d902103f632d438e901500c208d40a78219128e239c493896708fa08fc2e68a4b0fea211c429825b0712255429985f2843308644a243119ba20c4210cc4d108fa086465a453f80c208d4554453585c22aa2126c6df206508d64cb82350d2e2ad403089730c9e23ea11ac96d132e08d42e7853f0a6a07c42d786e911f6320c4728d91049a25141938a1a8baf0e342e7872109020f8444192fd23a6204c4e6863a849b2ad434d89352a2e150c06594b312ba254c126867b086516be03089728a6b01844b9853f0b9e265c37488cb11f60c642f9831b2a2e2ad4774851f11ca150c34d8965048224d44478953208a52cc29a895d128a20ac492423190ca1f643b8813d046114fe4cb806109eb193c4b9445792de193c47c424d80c21c7c4b989250236471c47286c908fe14843279113048223ec423833922623d7a0c2c24d03090c068008f36829f053c4a586eb12f509e613c830083cf079c22b951708df16b40f9445780ba441a0a6c14d1ae634e40948da083cf01740f981e70b5a3d9c88341e780ba23ec4b9864f122101760f981e70b5a545c4bb81f309ca139c0f382cd09ba16e4395845709ea14fc02e8729066a4df444483590aea43ac0718c130db63dec00980952542196202ec94512221a4c02e445783ce0b340f984e709ba16b422b833526fa4e04444835921d61e340a1445792a607cc27284e703ce13742d68531128a1b3ca8b8cef0a3e1bc448883e30aca2afc89f88e51152392c3b6881f1195098623e8d83104a20bc322904a83cf07cc2d6804d1ece13744bb8945099a079a10cc6931049079e349847d104a23ea06cc303136501360f985ad009a423427384e509ba147c06c8e4b043101360f984e509ce013480184dd0b5a147c1308755063e079a130c1f309ce1394026900309ba147c10ccb8303cf1cac47d8d97122251144a240d98e5623ec4bb8911128a35a4a32404d809a14c40f984dd0b7216b428f90bd024a036480781e70e0e1d4433086510eaa45c40398aab23620864007833f0efd079e47d8755063e11bc093891112da1b644a940d9809a14c40f985ad024a137485e833d01b101360f984e709ca0134725851f11f60f8c4728261122101360f985ad0e5614fc12f941309ba147c4c4804d08de16bc18f8457201e473c32888fb11ee1c3c0f381e504861b3ca6e45af86ae0d6416a831c88df0bfc6ae8278809b26240f984dd0b5a1cac28f8457201e1d5418f88fb009a0bfc6ae8d68809b1b3c39b889d1f2211bc48789eb009a27b2237c1e50486231a22bc72b08ae0c74a73445785aa27920a3c6b9055d0366408814701b101661c6805888ab) (ReplayFast.packedGroup 6 0x40c03086fb04a20a3c38c8dad26f21d1c38b81ad06e20fb417e819d1d350fb694f85d510f20fb46328e8b1c5626e4269848487db10b41f68f311fa603fc67143ed9b9638bc2d2911086e30dc476341ad859a1c6444481430e5209446d687472a8618140d483351f26038c38b806102c24de49be808d0a7606b40b7844f126906b62c0857f01be0fb20a1d38111120b34a17921326fa038c0818061066a0944a4d8353028600c40e8862b186e0bc430a84eb05fa2dbc2dd866b26ea17620a1d37d01c6040c44482cd066a0944394814305fa328433081ad15de0fcc61b414382062b2430a8fad1fa21c6438a87470e2e2bbc8e290d881c7038c42f86db066a0b341aa8c3705e2165c9be89bf11120d640e69381242601843c685a31f5a02542ed85ad21d6050a2edc25121d60bf474d85d9a35251b47eb85d88b470cd4166835501c630dc178888906b207349c08ed70475038e2cb82cd066a0d549be87290b460bc424580e28bb3259447288cb152224922d1c2cd066a0d644449381039a168c11d45d58a764cd41b845a38e5209441668dad0e8e0cd403095431f26049c2a4895c8b2f2224166833506b24e0401394988a8b041c20b4521986e0b341e98fa306a914665b381968a0314043e88d8a8a0321646824469995a46a2229c2fb068e07da226c14919f510a67308d41094a39a21f8cf5d23f50f9633f9468864322c489f41218b46391205dc349240211446578452802f02ec00b812082df10a474340478a32011ca7781071fd64f1434c8feb1ec6074402394ef020e0fc4384816f1f36197410e416f889a199c28040479fd60f5c7b181d10d321adc35e8047278a00cc178870f02de11342278657159e17541ad416f813a11a423c835a808f12d435e869907e2009c0b7844d089e195c023416f9fba1af435b8feb28420c841f2867f02dd14661f88feb1ec6074434c84dd2056137c4cc91ad089a205432b8e0f20021adc2fb43f19fd63d8c0e88699229240441f8848709be2df214fc68f053d126e343849a853f1bdc0d0829e8a2706942a289ee8a1f1b5ca2e45098d263d2a281c42700e62f1227fcb9503d9104e0f2841289f7046c24082430646140c39784fe89eb16c423742e989f60ba2271cd4d025204c46be93ad191d001e1da85fb000e0e4a23bc30908ed13866bc83431ac510066b68d27027a31aa11fc6d708fe1bcc11f8400898b131484f449d8612092c5b8447785aa0cbc5808352889702d484f44478206331c070824f050d11161ea8027111a11dc4168441089509fe056827f01c91026223907a880f4c0c1788ed687eb09ec90943f3a68e18221f3d30d198e3b6425a857c874b0bc40f7427f896a09fa1d1c3d513090e7621d907a86d3142c057914286cf0774780430596d630b2168ce3104ce33920b7c6991ec6112c7b0816e853b05840af8032851714bc87e421f948a0bbc639420585a203744f342038236243a100c6cf0e6d05ce47f897d129224e478c8970824f08142e4404f80a2337424a8e84809b352c71682951c0100be27a806106ce1764121804f28fe013401791cf0bb61a5c1018a36805f013427a804f28fe177403085d906ce0d1419c834904660c7c017908d0ea2197c34481270bc605cc100887d146a1fac0d09556824f1c646d68611244e14745ff81171f4a29c2017c4f5009e51fc1a2834106720d24392874f0aee049c18985e301d2039c36d871900260044017802d07460e742124127809e15dc02684f528fe177403085d906ce0d141a48233063e049c38a87190d8e1b6c913828b053a290c100806b043e04a46278c50853b51fc2bb87150d8e1b6c1458719244e090c39082330df2035c10f83a508fa079486987710d61087e16c850b043e16942d58d0a851728b450e8a3104ab17347884127809e15dc02684f528fe01842ec836704660c7c093811710fa08043f48a2d143a3e44063420183ca505c43e4127824e0d141a4804f0bba210c02684f528fe01842ec83670e4a08cc18f827d157224e447482672a15049e02785dd09ea0d141a0833906921c940ad90f7043a049c93087070e9e0f9c28783f4824f1c9419c84f521ee056c10e8341068a0c04026804f0bba17641a481270e9e15dc28983e6824f056ca3f8713244e01841008255024e2fcc53a85931a1d049e09c81271a95095662f8127183d08066378295053a317c62281278b5629d2026c4f5009e51fc2ee85d906ce0d141a08339066e0d24392804d0402049c0ad830121ee1c4c10e83d7244e0a2c2859307211a1d446378d2d050640241828b8f031e17b48d88255052a0a7462f8c450b56264a14ec1310296363212ac29d130e095409c8d451a960ff45fd429d983e30b42cb8992851713d409390f7009e08041458349066e0ce402685dd068a0d04930829d0e9e0f9a093c201009e0d2419b833906820d141b384f50bba0da428f947f0bb208cc18f90f52a16049a1b4d47b24c215dc34b80bf206a00f4696900306060c144bf429d8e0e3df428e428b8cbe14243a8420186920cdc19c84f5009e0134a3f85dd0bb20d9c1a08233063e5234100828b18da144c28783f5053a14b429789a9080e27f214ed48d06920cdc19c84f5009a51fc2ee806106ce17641218725063e291418985e30d8e1b6c1b4944b05b2079468f94dc85170d2419c834109ea)) (q (ReplayFast.packedGroup 6 0x2542158b351542169c1fe837881db2a3408383ed01da03e45b482a717163b0c07981c90382071435b80b9096a2edc5a88b7b07ae0a340b4831709de179c62d939681f303b454681bb036e06f407c8b8b16a22edc25a82a109fa0f5c2aa40f9837606f45c59323176d03b6083828f003e174c2e780ed16d2068c3dc80f9166a03fc1398ac300f21dac1d684ef055a2e9c1db83b1077e2e845d29173176d0ab6977827f82722eca139c0ff051e174c2e780ed16d2068c3dd83ed15c617449738b21014a1da410ec03907e503fe14785d30b9e03b45b481a30f7e20242e880fe81f30a3c2e985cf01da2da40d187bf1012174407c80ff893e12e425d8bb3174a0e3c1cb8ba7084e10bc80e8ac281f30a3c2e985cf01da2da40d187bb07da2b8c2e886151642029421640ed87da2b8c083828f003e0a9c15582ad17162e7407c8b3501da03fc1e781ef09de16142da86fb17660b043a487e310da1d8a07fcba1151a03fc35b825281ff03fc2dd8497175d03fe00f8a8d0b9e173427481ef0df611741d682c1176e39643ef40ed81f22cd41538b8b05560fb4571828f003e2a342e885cf093e12d425d81ed174a03fc5d083af072620043b58075092e03b207fc4b5151a0f3c07f8bb708ba17a483b41cb839a3e8a07fc10701d603ec40380750fc200cc15e81cb16a103ee25d8ba5003e03ac1da934081f3041c1568b9d01f204b48758b2081f312e409d8bb281e72a340dd81c903822da45db8b51055613fa076d3a70b762eba075c5d10b9e127c25d8ba5076a0e4a010c1b9037a2dec5de8bb6803f174c2e7801f00422cd407a80fb01de2b8c5c58b0501d60a3c1538ed916d245e417640eb80422cd40778b0501ea2b8c07d8b8b01fa2eac0758a8d04fd008607f802108962c1407693d315c5008607f8021171603dc0788ae3198e2c12010cb210ba617440108ae301f202945d580f30866219c0c6c4110ecd03ce0768b0501f22eac07f8a8d02b60872010c0ff00422a342e885cf074a200c0798b051b0e3b6424f815b04e60e4c26a8ba481e7008400f80eb0ba617442e680f301562eac22782ed0f5e1edc3b387f1007600e45618aa1011a4c441fc837517420f3c8d3818d0065113e1d28869086703fc010801f0b9e17349978619176d0e9600f87b124760bb62e985cd074903fe00f85d30b9e173414782ed175603e407980ff15c62c145c582a716d2068c3dd87b11db20e9612e827b074910b63b48411807600e4203cac307e746d455042ed85da2c140768ae307db2a3413e43a582fe2d42176c28f003e174c2e885cf05da2b0c1d280a1016a02b45908ae3007603dc3b48b8b0f760a9c0d18b68874b0a3c010801f151a174c2e885cf23f2461c24f84b5174a15f41c988070f7a068c1d242ed8042007c54685d10b9e023499c91f9230e127c25a8ba50afa0e4c40387bd05da0e965b482a717163b6407b8ae285db174c2e781a3051e01b40058f3a858f3904698814b18e1051664082c7028a050461242c79876052c679422ba9b638e2000c2c70001080e00c845483bf159c2b1894a835308fc7a981de81970b3411c82371f5a07dc61b80cb07420f540f987150db636b487b80e303524db4759847507d21a1c69a81ff9d82501c7d382ec83530b3411c82371f5a1c5436d8c3701960e84771922d2aa207dc0f985c303523aec48485828353038c1668239046e3eb461b80cb07423b8c09281f30b864e9438a86db245a55441ea86b300c206a47968717040a160c7f7846703fe3f5c1aa82ad1489032e11c82371f5a30dc166871503ee08cc071815f06922bbc7809369055e3dac0cd80cb1bce4e242a1891119de25dc0f286931d3208ac35386a90dde1f0c4a8820311410e867d681f31fc10e161f584f51d390dc6389871503ae139c14e900306b50b9e19383e10aba046c21986ab0d3e1a94356887685a316f40f94127a27649ec09342978a4e1042144c5591d5508fe14b81ada02a06b20fdc55f047d06b665a80611e81067628989ec82d7035c47641439c66381414a8d5081170b44729404782b615d200cc4dd008e006485282168033011c26e84cd196a405418690210032420c3a081170cae3d4c0458967124e14944aa4019808e40841889015196a1374266851f0a660b9c0a188e7119a259c493895502f211fc00c41438a66022e4b2895305122492023c14323aa25dc26d84df033a06b404584dd0286011c0fd408ba21e400c18d83190be61b7c2dd85ad0a660d5c1ad82c9054a04940b5808b0e0d07ee4b986e71222232c49a832903f61a7483688e504df3f6c4b241fb8a3e14cc54d8952835b050c8ea84dd155106760a191d50339011e2b78046828713740a18972833b137410b4049819615ec024414389ba244432788fb0196085c488872112da1ba42e786c90286477429b91c712a641b42f988e508fe259446582410fa9050e488864f11f625b437484db09ba24940a1869d20da17cc47283850c5a25944658d910482184c13783731cfe123c0894143819625dc29981fb12a5011e1d0804681c74df444482cd066a4e040718143033a0d640e685451e19067604d8103074630dc1e985bf0749050e0718889059a0cd49c083532732073429040e3859a0cd4071814302c202641a98407059a0cd4071814301324e04444816108ee484c9be872900ea) (q (ReplayFast.packedGroup 6 0x416c9668f69166a2e2c5d5849f0b4e07141de807f0ef620f2014c029175601ec59a85bf079a42cc7cf407b80522eac0158071a59a2cbc590812f176500a600d8b7b079a01ec0148095020a2e2c0e28b35010a007c0728ac301d22e9403884a1274a2eca074c0e5158601ec59a836122fa463c5d98045025e2c82072c01b16f60f3403d8029012a04145c581c5166a00ac042801f01ca03a424f8071174a0d848be827e80e317442e783b300e1025659a802b00663e5c0488b2102562b0a014c1b5005a00a403d8b3500362dec01585d30ba23e5c07080e7198e2c8400580a1016e2b8c04a8b8b151e2edc1e0806d14fa2b0c01d876680f70f3400d8b7b0056007c2e985d102063e7c225809b036a2c848a6909f198e002c05080b7012a2e2c5478bb7078201b4561807b00763a7a04ac00b036a02545db83a316d2088c06dc06d15850256571800b093e0f3454685d10b9e0f04040886710d220043d883930926037c5d28baf16a213dc20585ee803700ac04a83cd003a2e2c00d8b3502063e7c77181b503a62edc5a880db1756020443487b101be331c57140db81b616fc0f7401b812a00745c5802b0036361c57180eb1756151450081b503a62c840bf8b5081d70254015801b1b0e2b8c0ac801d0b5203ac080c493175d03ae2668b8b081607cc3cd8bb70e3232a200dc095003a2e2c1e680db175616a400d40db813a041c2a28ee3182606d40e98bb716d203ac5a8401d83b207d200dc095079a0404571849f02b2006c03f83c1176e3b8c06d801c80ff133400f8177092607cc5d7401d812a00ac54683b3174a24341b0843d1766103409c84ed1585006e2668095079a040424f801f107e20e441d87b5109e20043d48081176e006c00e815c80372b8c0ac80950ba2173c0db8393003601fc5d280df15420d8454a8b508203127c04e801f0202535c771803318262e2c5db81b503a62da45a880eb175603ce38283c10756020204ac0f3171605f404a81a3093e2cd45d38bab0b4e0ef4043802b198e06de5d58b35003e2b8c2498baf03e605dc41d87a91ce9068e015817d03462b0c074800b1a31068e01580e901cb2cd405a812b164102560be8b3501e62e2c5d3802b151a041c1e78095176e348c56181a301ca122c27741a3897209fa04ac107010e00ac00f85d30ba207241df81a316a2074c019885b012a2b0c55085e5006e03ec3b380a101c9068e0e4802b01f628046c38b2115c605fe31980de82fb03cc5c5802b02fa2eac1e78bbd1f46072c5db8cb703a62da45a890bd01d7173c2e680eb01f6059c403417d8132040c0798b8b174e007c1de817d006606d40ed8bb7010221bc4278025163201f455092ad158505f61de8103005617442e783d1078a2edc5d28081263e219a079c0f306a22cd2079c10500563e5c1a28b21025a2e72076cb2f176500ae0158b6901e604141528b9d02fe2e8407681b5037a06e45db8b7b1eee026404781b7166903b60bf8ba101e604140158b6901da2eac147801f0ba617442e781a30f7e1ee43de880902fa07540ee8b7b03ea2e9c1de85e50eee2a8403a807d14b62b0c9a28ba483eb0f3404e8fae83bb03cc0be81d5051e174c2e7802b16d2068c3dc817f17420a945ce80ed1756007c9df8ba7079a3e7c7d78b35012206de09b8ac282fb0a3c2e985cf00562da40d187bb0f6205fc5d080f3020a03b45d585cd16a205f40db83bd07822e9c5db8ee303ba2dec59e81f5154106de14785d30b9e00ac5b481a30b9a03cc3df886f0f7a05fc5d0810501da2eac00f877700ea2a3c5db86ff0c3505fe0bf929f15c505fe07680ff892a2eaa079c0ed17564a7c57180f301f312545d040f3851e2e2c0158b690376174c2e781a30f7603b45d587bf10de02045db929f15c63b0c3d880df16a20f442f693b1002a0e0206fc5d30b9a09a40bf40b983b63dda040c5cf0b9a1c140e483c10c3500ae1538b8b01da2eac147801f0b9e17340158bb70e0a07241e0861b10de1f8c160402b854e2e2c155828f151a174c2e6802b01f20aac54686b701be03fc05c8b7b005607441538b8b01da2eac147801f076603cc5d3808901022e841b2918116ee2d4476c8ae304d24882079c0ed17560ecc00f83d51f3e2cd40428081174250141b2918107f2103c5a8958f1541037e05c8b7b005607441538b8b01da2eac147801f0ba2173c24f84bf174a0ecc1c9880710021f84784825d1db22b8c53e93bf166a2e9c1ea8f9e817302e406f80dd1dc62e9c0db84bf174a03cc03e8083080d06de01582a717160aac1478a8d0ba6173407c40b980560a9c5c582ab051e2a342e985cd017203e60f6857d172a3b645a88ae304d205fc3d887db057902e61558a8d0d6e02e407c80f301ff2e941e5860681f32a3407c8ba7010e094c59a40f983a20f547cf8b3500fe01e420340f381da2eac1d9802b054e2e2c00f8a8d0ba617340408ba1062e2ddc5a88ed915c61dd41348c14810303b45d583b3051e007c2e885cf258600943ef88090726134424a82bf15c6097476c402b83a20a9c5c582ab01da2eac546801b01e607040e280b916a22dec0b483171e5a2e840db808101fe2e9478a810101f200ac11d41b7817203b45d584bd01ba2ecc7718ba70922163424a8baf12ba2b8c8d581f281ff07f47ad836a81f317442e68ee31a4600cc5d38ac30132) (ReplayFast.packedGroup 6 0x2bc9f58003151a1e9c3c180570b122d4202ac035166a2a845d383ff0b42021c0108ba100362c1400f805b0f4e1eac3c1878f100a383402b80c3035e07c45a8825d0c822eda022c037005201148d94029806a2cd400d8029160900de01a8b3500360154582403580422e840158bab079e2e9c00d8b05003e174c2e88111006a2c8405580371542020c01c87690ece1e040348ac3011a00cc0da8775076203ac98c4069803604f4582403780422e840158bab012a2ebc1e78035164201a46b7946d211e488c28d8a030b6a00da034c021174200ac5d58095175e0f3c01a8b210222106401b85b503de13cc70a8743273500de00d8b0502822eca01ac021174200ac5d583cf00362c1401a849f03de16ec2da8bb3094e2e9490c931b20f619fc75391b5280100d60108ba100562eac1e7801b160a00d499b85bb274e02340308ac3266a052c5d94035974e2ebc01b859f006900de00d8b051766052c9008ac2806b00845d0802b175604441e78ba70ba2173c2da81ef0b0e12dc5508ba501060ffc1d8879707262b0c400937710364c4a015c01b160a00ac59a8035014602ac07c8ae2806b00ac59a8ba7077a006c58285d30ba201ec0488ae3006a2c8407d8ac300fa052c5d985a501d220e441e8767100a01a401b846115420fe4a5840fb974e00ac59a807b006a480459040eb87f24c6c5d2403581222b8c00d8b05027e2e7408083bd00422e8400f85d30ba20d1c5c585a51a3620e43b38035007203aa048c01b160a02445d793d31642050409e8bb3158602341af4091877a00845d0801b160a007c2cc93d3164204f456180fb10723d5c68d809081f7174c2e8821d0ecd01ee0158b3500362c1424f84a300f62ecc561813d02922c845ce933d175e4f4c2498ae280f7006c58284a300f62eca07cd3d3164103b60108ba1006a00dc075d327154103a600f8177092616c45d740918dfe2e2c8d38bb680572e9c1de801b160a169c0748ae30122006c5828159005604c4561807b09262ebc266801f108207cc0bb40e9974e169c1de801b160a04a4098813516422b0c5d98369275a2ebc5bd91b515420ffc5ac802a80f700845d0801b160a127c25292c5174900ee2e885cf094a0e4a010c01b160a17442e6802100762eac1dc849506ea2b8c1fc807b174e0ff455093111af62b0c0988b3480f700ec5d5849515c601ec08480de81cb16445d9407b80762eac2488baf00f6037e0118b3480f716f49d5403b804217442e6807b174e0f4c0728b350b7e00ec1ba83f908f100ee03d8ba707a6039459a8111013600cc0da83ed15c60eec1d7803b176e2e943dd849926161ec45c580df16a1039603d8023174d01ee1f68ae3004217442e683b706ea125c1fc83fd175e2a8404a807b16690256049821a812304d45d9407b80362c14988802880e32cd402ac1291641008e00d8b05025204c409a8b2115864ecc5d9402180362c143fe87f70f7a008459a8055075a008c1dc83b707760ebc5d58ba7176e2e9403d8ae300e20244014407b80362c142e985d101461d9c0988035231e2b0a038c01b160a174c2e7810d154a26145c58e4716d101560108b350fe200ae00d8b05003e04a4098813316422b0c5ce93ad16f6021401281c50372071c0df8b8b16d22edc5a88169054641ca014c131158500860108bab092a2b8c084918500522c82010c7fd0f7a00ec3f987850fe21fdc00d8b05003e174c2e8802b174e01c403a8099011a024c0128b7b15862a8401081c5037e015401b8b6917162d440f8876707ea028c571407180562e9c08887fd0f7a00ec3fb88010ba2173c0388ba50722109c215914b158501c63f887fd003e173c2e683c9268e06d4012807d01122b0c5bd8d231826212c0e98bb716d22e2c0b38b50805704443fe87bd00761fdc400884f00362c142e785cd01360f4c2df803309e607bc0da86fb093e186c73e8bb7174a12644c2802a8077006c58285cf07720edc1dd83af17562e9c5db8ba50222026c1d1849900574c2c5b48b8b1bde2d42014c7f700362c142e985d10156063200dc0290036574c571401b805600a400d8ba10b9e453424f803b100639f45d284bb01fd00ee015802908962c84052801b1742174c2e885cd0ff212545d584bb174a0ebc3b48375007600e41fc8ac316462a82014cb35005600a40388baa805300ac6638ae301f2006e0158029174e025400d8b350b4e16540768baa803701ec590802b198e2b8c00d8b7b151a040c8a6909f0026004400580b701ca2edc0748105171636243d993b10f2603aa072c02b229a127c081809500362dec0148ba7011217442e785cd038e0efc07d86191756219c2c6880117660e4c5a78ba4812b00ac6638029174e006c5bd85cf0b9a0254081914d213e02dc07288210f6604145db81c7077e1862082c00b0022004c5718a8d01d22e2c6c481c501be4ec45a840e58056025484f80b700160044009914d020601ec5908cc715c62a343c980e5176e03a45c58d89276203ae96e8b5081d3121c090827115b1039641e802b012a453424f801b16f600a45d38089003e071c07d8bab0dfe3d5a04ac01b16f6007c59a80950f56000a04ac029174e00ac2e887fb012a42f4597849f09762ecc1c78ba4812b00ac6638bab15c6124c5d7807f83e6257203dc02b198e2b8c00d8b7b00522e9c044801f0896))))) (q (q (q (ReplayFast.packedGroup 6 0x23a449c80ab0ad6074c5c781951fae0a741bd841c802f0d241a88099069e057c02a806500ae16d403490db09ea141c9078f2b0b6e01c4225805b11fe234c183852f0a4e22ec47788f52006005c34383e906ed016e27a80cf045e02e438c805a80e3141c17b82f92a420964234909f00e101a6034805709ea01546b485f31b2101a602b85b509ea057c02a80cf069e0d240348e3f00fb33042498e3c80d3019403d405782be01540678065069e02641a8834900d201843aa807d053a31247d68cfd0e3207dc8a680b91e0218948848ef31ad2015a03ec34900d21d54030815f00aa033c032834f01320d4411b81d3039a076c38c84dd229a01f486d80c901022e0c0558c0b11b61594468408197060b1a03ec279014101a60af8055019e01941a78351069201a403e8083046e074c0e680db0101020e1a48755189201a42f98216802f42747669205002d01f65de8ee30b8101b600c8d2880d30d3c1a480691dd20242034c06d01b601f42dd805500ca0d3c1a8834901061b9410b87251f26131477980688107057c067808281030204041c09b227202da036c09903a64ed40e9829d01b616f403280990692038480d8083213e002c03694ed2aaa140c2f040838692406c0e9829d01b601f42dd805502be02642648ceb14b60e649948eb91e42020a070c1d3069e02641a480e1229601b4688800d1e2e085a070c0db01c23c84032914d06921d54041c0db00ca0d2404140e183a60d3c1a48f170121037ea41823e81b70d243aa80db2906085a06dc3490eaa032e11f821680fb076c03e86b701960d2404840cba21e312203ec1db053a02640af8f0101720154032834f0692032c311823b00fa483c76691090356065412c860f15820db436e407d83b6026406583491f26057c78085bb00ca0d3c89c82171126130c8a6807c80af327c1b789d10666015c20f40cb98ae0d3c3168ee9042d03269b38dc481870bdc12c909e810309e4040901b229a028664f88fa810344e40558e1b192e390a032c081014201540af834f06a20d24067806519de02de47280ab84ca373a040c15f06a20d24392901b0102073427c814704a502861a783510692476c128949b055d026e3aa84f5215d01960af8055069e0d441a481d317a2032c03282170103406c7c989c702e101968878ee90d72559202ac34f06a20d245eb815f069e02641a8834900ca02048c2805518ce04946e880918eaa085a040c15b069e0204391831b189212a45fa408181020d2442b806506a20d3c223815f0132085c02a80c9001601b4041d139028902061a480650ea901c67eb88a680cb0d441a7844702be02640328543022e461402a828718ce08f433e866f024a3b7c2b685691f1655540a7832080cb0d3c0ad84f50e7e16d41a883490466215c03d80810e2a01ec27a854302b2555415d83d9227e1a4c03888ad115e01948a587c50f4615bc116815502d62512040c34f09ea1cfc2da83510692344438a8eb9114e3a4c2008c3f0e6a1c0c4bc407180e21cd4453407d89920334214894480f70c9c2ff406992e601a447d4071a2723a4a034c069226a36e2034c1431c521c0c6f582991a5d016e64f826311f9015e3a4822b1c79015687b8d5f0fa63eb2022c0e101ce121c05b854e807716d42df9512807337d41cf8d3f052a389201bc2f10e2900d617890f68057450429d4029998e15f476c4023854e073c8f88b928043093c142401f85a65414142401b83ae17b49d1400f83a63e8a004c00915c6003c5d58101005200845d083cd08164bac014802117420f3400f8023166a102c04d8473084e003c5d5802b00362c140048ae30146174c2e885cf006a2e941cb88030ed203b406d4035805210ec01a8bb2803f003c5d5800915c600a40118b350b7a0402007c00f006e2b0c80e8028801f00a401b8ac3003e2e940078aa100362c140048ae30146174c2e885cf084e110c5d984a7072e200c3b48039237e2c8201bc02900362c140a58bb30b66008c2318b34803f006c582802900422e841b092fb1766007c0108ba106c200a497d8bb3006a006c582814105962c8201ac01b160a00a421f801f82962b0a007c021174200a46f4800f005200849878ba080130fb401480211742006c582801f175600ac01a8aa100122ebc205939322fe2e9400983b3007646ac4008b35107204a459081f30a7205dc28580e4806b00a40108ba100362c142078d7b19f201c2004c03516a200dc01a8b5100422e845468b8b001201145db91810bda00541b2827517ca07b2022c02b003e03cc2ce91ab166900260108ba10ba6174400980a1015e46045908bb700720024040403784f648ea01ac021174200a41e68035037e07045bd8b8b013a535a01ac0370b3a2cd49e98035164100de015801f006e2edc1e080f31716011441e933e808b00845d08029079a007c3bd8c6900ea535c5bd4037805200845d0801b160a174c2e885cf006e2e2c0228b35013604249e98ed116422da40558039286e37ba022c023005100de014849901bd00d6014801b160a050409e8bb3274a2b0a015c49f005200845d0801b160a128c2528bb3073a2e92014c035166a00ac5d58ba700362c1409a8bb300522ebc2d685ab12b900a60148037006a2cd400d8b05275a2dec0158bab00422e8409a8bb310d601145508ba7003e16841ff805515c6) (ReplayFast.packedGroup 6 0x3434028849719b900ee6a98e07052a38d2018c015012607a4018870f1dce0d1c1e790fb1f1a4c22018c25704b21b0c35c8f6700c24e0400a809303d200c49ec803b09ba13949f285bf06e246d49e693091b0a1a1c50f8fd7133900ee73680148063025400ac1e901422aac07b804f020602ec01d80150b7614f200ac1e9155602848f4821501e200548c68ea300620dc429e401583d21ca417d81ed017a150426e84e5091a0dc400a923681e31c341ad403b807602ec08191e901e2085201dc03b0176040c8d790b3184100ee05d821523d2040c146804f01ee03cc0f48aab014232bc22884dd09ce1394a3680f1053a058482981d70c163f5c7e782fb0b7e17d41d3803b20c205bc50f8c0d13fd03c61ad91af246d02ee9c0804f01ee02846578451042a0fac08e8f3b0176145407880f909ce13940c1829d0b8a3e6c29f897481770fac081804f01ee07a455591e9042a1ca4a36850d017616ec1ad905d232e1c3462540bb88a20284078405d8b760172027c121009e07a48f481290429013e07b80bb009e0d6a05dc215241e426484e8c2103ae5132027c1e901ee07dc17d812b01fe085438c81d723d20b84081815f01760584785819524023ddc78091af034a013c49a412b81fe03dc0f4845123d2085438c81f703ae0bec9c081030176112c14681951fca00549b88f6d084903fe07b80ff0e3208548f481e9024204a67518fb2824303cc09085c318a504860f48aab014207cc2a040ff81e6314c10a8caf03d22aac07b80ff08a9041667482671c6903fe1ea84790932026438a8dad01fe2f92081c0f71aba4fe407b93d32709040642a8a3681ff14548d740fb834a033207ccecf2722143424440f781e6028410b40f388a20cdc3ab40f192ba1d442a440ed9e0e3c1405882f681d741b448888cb04da2592074c30d2af5014e0298a1681cb1c7437989811dc90386a09837d079a170206dc1f30b91033e3ff87cd132a1c044c640c583360c4c15940c38486079434781a11faa08c47d240b99f9e0bea05bc7211b65001e0de800681570c6c69b40a39eb23efa050c7291bb9026e2a385ca813316e4168409187f23f5a040c353001e0d5203bc725145d01a638f80c480cb0c5475040178aa6152c533875f14d1003e00b809915920d24007806511f60d440344065801e005c04c8351069201dc032808081072a244e1408182c6040c15888fa80ef005c86b407193c627549b089d680d313e40b8405791da234c18188fe80733b8c20b8718801f003c0848056801f0d3c1a4800f241e0a3c795800f069e0d241a8801700720cb41978069051e01549078099193e01c403b80ab03a6065477490db15160a04371806b1f261d4c34d8a35214e28a203bc349069e0a3c02a8351193e01c400b809911ce01dc9d3827680ef239c1a4801706a22ef4aa68e2280e3099c47387010e0601c414a8d3d177a350a034c35100ca0d240078017221242cc62440558896030a007c32d002e0d3c04c83510692003c774806102c64e9ca10827712e5003e196828f06a20d2400780551f263bcc6f281a1121e0d247c98351069e386c03b80690ea61a6c75c943d146901a618190a700d226f203bc01714dd0156196800f06a20d241a78e1b002e2a2c0348080801f0cb41478017069e0d441a48233001e015403b824328b61fac3e280910106066c8008f4d01561a4c4e140838132020a048c28f01323e4c77980839592327a03bc28f00ee3e4c77990ab121d01de147809900ee02ac0e99001193e37b4081914d03422a2c4878ca715de1c6203bc9a1134a1d6c4d3400f865a00e41478017069e0d441a4800f00ee0c04223828300d2020c68e81a1121e3e4c545407784ce268a007c01701322b24007828f00ee3bcc1a48f93002e02062a48d1e80ef003c01c826701ee0cb400b809906a20d241198077052a01c478787930f2a1e1c3f082c3108a06d46df80811e9a1f0c756887d047607c41038f231801020634486930ea6270a03bc2670132347403b8d430e02239c9d3871880ef06ec13380f7177a34f438182c30fb61e3c3d88d4719e6480461280771a2e4ac4adf81f126ce2fe203bc1db189207c41038bf900ee4622007c243065a00e41478017069e0d441a48301088e0a0c03480831a3a06ec0078d43177a34f457580811a75003e13380f702b21c0416187db0fbe1e3c6a38edf19e61fb490087a3184a024469e8111001e161c1d6927717f102464af858f02a1020e13380f701460a5403880831bf2072416187db0f1e4aca041cbbd1be62bac6588081a782063c9cc40718e021c0c6fc8bbd1be501a61a88d5f177a43da02ac34f051e0d441a4844700aa327a032c1f70d722ef4389405b95de1c6425d860c807300e40818057802e3bda01cc28f06a20d2401c832d29b2073400b834f06a20d2465f8ca315d203c402a9001015632cc0e080570586239c3ef882100b6333c38c895d0b4a166c2c78ccd19a2334c2228ee280b73e8c5de83cf075a3354731861e80af1c043818cd5177a333a02ac34f06a20c0201cc225007232e414a8ca280730a4c1488c9c802f0d241a88099069e019402b806921b613d49078f2b0b6e01c4225801711f60e7c01c401786920d4404c834f02be015403280570b6a01a486d84f50a0e483c79585b700e2112c02d80cf002e0cb4140806b0e6a)) (q (ReplayFast.packedGroup 6 0x3ff202cc6f500b1024e488895312ea01b447d408b8a56018a00ac30b08aa003c00a4047808e25f2044c2071f81020e193838d00d631e203fcf9304a2393c88c8f9500c2374a03ec833096101b62ac86f90e3613ec396806c80e332240388e7b092e339a038c49300f9018e00c856900e201bc00c85691e4e07cc9308063067a0034040406380de15a479392610906147489c88fb23ae0f6c299851f23ba0bfc488897512ee07e41f1806280df00642b490a501be01fc7938ec707d60d0c037407f803215a422a811d0032427c03f407180e2459a03fc56922cd01f62488cd880e3112c966845480db090c1918481297e0a2424094bc80c722d41c44061a1d600b486c405f832605142268c4280ab4c3410782188087015429d401780861a0c00b912911c9005e02185af008e1d1403080630632017c1948017049a435a02fc05f0085018e02180470e8a018475f90d68087010c492405f835a2442021c0470e8a018486b805f00861b7c4b283730ce617340ad88e50d6e011c38e901f0a6607e449a85f307ba232c754885303c21dca02fc0430dbe259433985cd0b5e056c47286c7008e1b9c38e823f12a624441ef847f048242fc405404380864084021805f080a015202fc5af008e530c48889530b5e010ca5788e504821b2c836851f008e3ba417f85850dce017c03f8019128a155c24080a90fdd017e27a804702b203a42af832b02361382021c04300c6017c887804703f224d44b2891112a6232c2ad83dd1ee61dbc43d405f80aa018c02380430e3a16bc6e8910f11ca09146c888cb03f224d44b2891103c60f742e6824100bd018e186823f2146015202fc0cf0ef9010e023806100863d0418d8dd1062209144b288cb12a624442e681e30d263d12021c0470b5e530c887805f0e7614cc47289650086232a02fc5af11ca011c373865712ca232c1b980430a66407c0d4847b02262442021c047047e254c021891080ab08d403090d680a301ac4f54047846a25da021c5cd06e60f7c33981e308fe1c8443881790226214ca8a874b0ee5010653b8d67044e30d201fc4dd08a900ce0198aa51fcd00f621c83f6805707cc7a9401784de232a006c00d007a44e4015905305aa018401e8017068e0d3401f8d6912ee24442b2856700c625148378934807f35a4720403d869a05841a3800f002e0054064920f00aa0b84015905305aa00f40768191170603ec6054017807e005c0068b82802f010401f84f5068e0d340078d111f26005c03d920f224248549bb8adf0e6a088200bc347069a421c00b404189ea01044ba403f89ea010401f897480830d1c1a690af00c200aa01fc72b00a20d341a384f5021e00fc021872b0b6a05840078e3f1cce38441de8089008e01045478e6f038e029c16682d511ca35a4183805501da3ac47c1404786ce39bc0e380a7059a0b545a788e51a7e0c1c7cc404189ea010420e91b515fa106c49a404189ea38fc5e08925159646d402f917b15fa010417c88a7126a35a42b7804680a31cd41a685b5068e38f40288217014e344480d8f930ada24d44a2896d0d1a254a028c10f0b6a0d1c1a682cd05aa23ec028891100c615a407391df12890146076807c808738ec39a8e6480570d1c10b802b12220b3c283402b8a6a00361a38161069a003c08782cd058a0b2410b802b12220034195897680570584015400d85c2085c77487230572533c75f80510a66018c6c880ab0d0a017c021800d246e4e82031c2e1024a1ce46b8405185c2085c77488e50be6018c07588cb033236446034017858a23941668d112036005c3aa8235128a150c2b6891104820c9c0288d1506061b2c3758bdf12ad01461a68c71009f01ac49a404da3ba15ac1f785310cfe3de4233842106f646d4753403f8b6e4eaa01dca771ad500ae06f92db1d95005e688914a802b00540f48031002e00fc0499309296200ac9079099010248dc53f8ee6805700540f48031002e00fc0499309068e1c640eb82f327a63af46d693812002112ca5891b51ece00ac67680510a2a4ea401d895d0b26163c6a4814b191500ee03088fb009a00ec04585a512b900ee04189b880570d1c38c81d705e64f4c75e90010896024c15a8f6700c246bc5f281950c520a7401587e726f2395c082803b133d00fe22982f8802f07a403680171ece42cc06f8216802f005404981e92612013ca5886870e524e04225803101020cdc80093d3065e00fc008811d1e2e065400b895d02be0a741bd8071019a02545f280bc812b38dc4b9407199d613247809328802f112c2c293790a7616140388017007500fe00a809303d24c24027803f2962020419b80310246405c545805182be3bc429885c0809f4e04087834703aa426416f4031a702005404981e90062013c1a390fb2132363c984404f8062005404981e9009e3be49848ecf00a20be2027c03103d2013c036c2f907d6014619b80ca809f020400a91b52962084c018811101260cdc2c38fc504362af4027801900a2028caac81872541014650f921b2949013e00a81110b0e024c10d85f31f8a4e0419b91b5089600c447d806d00664d1ca7b84db009e035c4a2404f860a0402018c1112702005404981e90e5201847b3803105ea0bec1a3844b20c252c498493d30b0e3f1410d900109ba13947d68abd0306062c95080a309364f6c50f88fb0076) (ReplayFast.packedGroup 6 0x25b44a2893502260162042cd1120363e4c03c407f810a23ec80d87550ada01fc1198d11041a04a449a89531db62442042cf932036344403a407f8eaa15b47c9901b1a2201fc03cc8fb00eb24d44b6833b128901c61ac80618e321c541ea8f4680bb0b3461b950303ee0ac40a381d11ed5011680d88311f26018455d40298176452c0f94021a0b650c482c401780ba540a009c01302c23b5a009c1092972005c272801324f6162c8d5818905ae0c540104013a972005c2dd91ab002616d42df84e51f5a042478d927b016201140708547005101162a3841d161e02cc22e934a805310744a28925181a15642b189531d6624d200bd4b90a8e16ec2da93d30a2e04bc4a295171ece005a012c2d50101008e0f580f0800f011480d40038e221b6c0ad802926ba1c6437d8ed900ea16a400385a901fa127c01280030982008c6fe8e091bbe0ecc0e39356800703f424f84c3243201c465e83c109b220ec3d4800280eb00a42d4871102b63b6436d8029093e1bec00380fd004a01d40dc935728c60ecc03892191d1101d670c83c1037a4d5a012c0851b9a18e465e840f28e5001e01480fd0df6127c38c81d9004a02747d783ad09b220fc3de8711078e008c41c801d02b60d1476c8071019e04dc03a8007027232ea03accdb092a39ca012c7190e22056c1a28ed90db60094260921914f204ec0674025893e00a476480fd0b9205dc41f87bd108220f441c87190e22056c1a28ed90db6008c0128075010e01e47488e81000e37fa012c8051d9203f40128dfd1c1237fc65d8b1f092a37042328dfb07f20e0a012c025037a39bc09b812d192a4eb46c040078336200401483c10e320764388849f070e001c2fd8b6d0c1a0a3c1ca8345084e08ec05f8eb91d9a01ec63f40298e221b6c0ad87190df63a546da80291cf248645b68e831db20ed4671802301ea380c2fd80ab0282385a055c085015500a66da8e950e221b6c0ad86b326ba1c6437d80ef1a9a00a467180f5028204f470b41418e320d1473386b9186e0d2c82d82f71ca20b8c6be40ef8e22056c36d8e951b6a1c6437d80d101de138c70b40ef81de04f61dd813d010a300c9358dd903e243ca09ec1c3037a37641468e02827312546fd40938e36440200bc0170125014e00b80528123005c0484101802e040209ac01702e504ce00b88d0825f005c10b412b802e2a12094c0171ad1049e00b8d968247005c9cd4121802e3e7208ec0171405044e00b8fd6821f005c4674105802e25d2081c017138103fe00b8a5281f3005c4ef40f7802e28da079c01713f103c600b8a6281db005c54040eb802e0c72074c0170a81037e00b896881b3005c29e40cf819e036472d84931995036624a849119a1033e6cf8e6681973a6c650817b1eea0bf2055c1c70c39015ea5581df127501268ae930d1d85011600b801928fa19442b8908d0af61c9419b815f06860d1c19c8f71082a02ac067804519d6419433a82871ad2015a022c0170ae215ec8468019068e0ce40af8f71019e3cbca3e841500c654d48d8838702c20d0c19b800f0cc20c7c068909f008a111c00586e51df217ac024405784c625ca024c0170196018c2b8908d00922444131845704820a7c02b40cf9fca1c6482b909e8197239c4d1864f133d03267d492d51b3102f610f8816817740748a585c88157005c09391ab02b6116a054c01726f1029e32682e8808311f436980b68077010401d4095814200168538585000a0b5416e80950152029c2fc9079211a03a427540a7800a029c85382d5057223ec19381e5017602ac06540bba23e0a6a054d0a7000a0b5419380a711f6025438886110186032c15c824303ca02ac7c990790c4200bc1a3833f0d9e02a405d89b304aa26ea05dc58503ca0c0c78f8bd91b362f3c0ba88c723460852054c0a711f61cac2bd8577015226dc615867114b902ae2a189bd0a5a0c0c7fe944514be15dc5264095a14e001416a86b70155001685380cf017a001438a86c70db602ea002c0bd019e150c19380a711f6032430880c30486429c0f2870901d2025406c80d70df2037c00289bd136e51fc4d7869500d610d483e864681bf029c47d90a7019202f419386110186033c38480e903ca150c04a80d90df2035c26691270fd23e4425784ab070e11ec1e18a5f28fe037c51940d9947651fc06f8a18812b025403680d881d3029c2bd80a901d502f60678543014e23ec0f280bd02b6029c85390f7019e0c9c47d80c90c22030c07580e928fe254a075c577096e12cc1e18a5e81d3429c87b80c9014e23ec49a80df864e1844061824303ca1a54035894512da035c37c864713961a5c313843503360e1cab140cf864e029c47d80c90c22030c065d08d12d903268538a9f0e263564055c6c70db602ac05dc0a711f607942a180bb017b148c1c540bb814e23ec05d8303136e26ec2bb85cd1e2226ca05dc0a711f607947c487e91f163e44451852d0d9a29742bb80c7149102ae05388fb0e561d4432f911f0156147c28a8c2a815707947c48f8b11461b344b240a9864e07942a580950e660c0c17389ae814f161485382cd064e028419c8f930102029c61b885f05e24d449b48107138d029e16683391f26545c39285850862029ca8186db028e550c91683a3130a3db46d240a78e12135a050c72b0a91000639283392a2e000410640958a46))) (q (q (ReplayFast.packedGroup 6 0x45b201ec3d529f600f421d84410f8e109200ac01d025200dc017801518a500de00e8239046e00bc01acfad18a500a604c8eb329f61a1c69a8040804313742b78454803b041405388e4803304349a3401187ae0434801400b83a60222001c00b00060b8401d400b80061d4c34d8f9300f2038c00187530d363e4c014890f13d627b419d88fb00fa0b3402b805d00320d62001c0351f26008400e890f0b9e000ca4087550ea61a6c2a189ef13d6002c00888fb21921bdc04f4035804203cc00ec0292902007400187530d363e4c00888fb006a025453786d9145500d607686d901ed0076078800514ad00469b1807d059a1ae401b400b806a0092001c755097252043a9869b1f2600a44ae8123008601140d8800300b20b6480e805715bd000e3aa84b91f2601140d8948100421c940148043024625743a9869b010243dc82c857305b606cc008800b0db606540398003001e2b7a001c08105b22f3c1ab8003024200744e740458eaa52040148043097201f4014895d1f26016416c82cd00e100860718755008a12e43a986611f2602fc010837e808b00a47c9807500b20bc4a4091190ea61a6c3308651008a015c1858359011a0bf435c86c30e22131c1e5805e811b0bfc01490470246010c05e4075a9021d4c34d86611f2600a4856912105ea411c2fa86c3011a048c021808100ea205a046c7112ab6131a02fc711098e41447978e1280b30bc41a68f6d21663cf401b405798a6015c37d809680af25744b983411f260d2c00787530d36015c1788059154e3bcc47d85010b564f1c65840599f26041c9a889c680af1c54030871905b21b6c0ed95430c6208ec1e8820b236203a2018c9b702062f344d140198012440a009c01909dd002600480190075002600c807b0012038c097400980be00241a18013001e00c403d81610b6a16ec2df80750222016455e808d00ae033476a80a307924d1c1d381a7243502368a688fb12ee177c4a24059a29a0cbc472807b001e032c0668d7f00b2023490988fb12ee0cc46ba408d964a262c2f8813f0dd9017e0048343001e00c403d81610b764d948da909701963dec066914d0b6a017a004c5bb001e00c400980750b6a0b8403d832f01020cd426688e5011a25dc004869301f623ec72b8cc9091e0392046c8e502661a4c04680a7860e232a046c0ff105203e203ac075068e00a4006407598a6029c166808d068e3e4c3aa94a311f615e403a40a789e2023605381111dee0d1c9d3895d011a02a457f8f93290242d40218ade814f0b3404bc95d214e0412043c15903cd00c618585b50061011616a804480bb0ce4166805d06b102162bb951724c2423405f408387264f5440181650ed101ee19b802880db1f5c6118c388077005c4a24001802e2514886895d05aa2bfc01a90f7153e00047ff807b0302244430880950bae03e406180ec802f005c01d404187d24db41669503186e036c6d681f70db60f5423881fe802f0414036812f15fe257424f8017010601041cd807f062a019487b8a9f053a004c3e940839222021447d824312da020ca2f88aa810702143d688fa808301b40978085002e244404388e50082447c36888fb126a020c19290b10c9622ac23e80b68083090424f872101f203dc19290b11156143c07686810082037a043c017062a01b409782d501020cf4042c06d025e005c0368aff12ba01fc166815b062a30243e084e506e101fe2b289110de22394094888a80930924166919b00920aca020c5cd0081005e00b803b80da25da00bc06d18a61bc424f8911002e01fc08289351196049c2b081e30cf2020c47d82cd007622ac454847d1baa3e447568953010a1c9c18f936f05ca239411e806b02b603144484085859a020472680ea80771bc401d4083864a456479f407f80da04ba01dc54d1221005e08280170d26244419481e50de21c84465812712a619e42ab89c511523ab43b6887328b6029c01d401792224414465801729c6119c03f40178d9e0ca454b801711f501fe2b5851f29c64db42e08197009a4a8200bc679157e2204472811702b6005ca1a406d820a01fc4ae80290672244424f88fb00da23ec2b6947f211a01d203fc095122101b6036895280fb0b3404040599186149c08740458612020201dc6a3103d00a67c9901b1a2202143aa856d005203dc07f80ed01e20f8403586f5071a37c421180970336204c06882b71eba094414480f2805300a401d80850eaa15b47c9911904a201146e9403b80523fe43aa4029805202143aa84f50ada1d4c344865100fe3e4c80d8d111c9e00ec2db807d010e020c02c40879a22406c7c980850ea61d542b684f50052393c03f86510d1200ec2db807d0e622444173893480fb19444f78a2300fa0c9c0358409075231fc63d8c7707f6281a01dc03b010e27bc511832729fd021e02c811b1aee3584620408382360c9c6bb4059921e01444f5843713d900ee2a1872d0e6a1cc402c83a900fa00ec487805113d627b43e5838d0dea034404b403b82361f2c01d82a706b101f64f78a3b1446020c52f40598f96034402c86af0d5a1aa404389ef1476288c52f8a0703ca0e345e3807c810f14a448182e713fd016602c89ef1446297c50381e5064e516c2e784ac80b314a448189ff1422104c48d40298eaa13d42b687531f26406c6889171203a00a48d084cd12a6) (ReplayFast.packedGroup 6 0x1b3c24f857b0aa200344f789eb00a211fca2086952a4640344248847109a0e1c1d8845f0f8a21843d285ab0b4a054c0aa83630216029408c80d306ba003c041890e801f06847ea80930452071c7fd400d80020254082400980020014082400780021d7c082400180360064082943b002e25dc00a88fb00221bc400c801d000e0004018400792ba005447d8011002e001c00c80cd12ee0414367800904c2133400680db08aa160c233846d08d63b9c00982ff061229cc4d5400d85c205640b0815f001e045c472867d001a4e1424e830927f21c6401991af0c523312004c9b705aa0c24009800921ed007600a88fb002e25dc00c81fb12a500560828015002e25dc008910501c601fa00dc017025d0056a1780148033006417080148033004400b8977066614244ae801b0ad613d448888af0f4622ac378847d000e03ec08286cf0032032c08b9047126a01ac0ab80d101ae007447d4019802e25dc199850912ba006c2b584f5122222ac7c8847d0d260cd447d80d7208620944b984cd009e22bc3d188a90eda005c00380fb12ee0ccc4ae8157022e00641c2833f1b5a3b04492401d8e362b1c4429105047a4d8a00dc01b003a1c9c4ae8105004a538c00b897706661424454876d000e03ec349895d020a007c010802313d10096298804d0a31008e07191048043005c4bb8105220a0a2c17f85c701c604a200fc117020a23ec7b480d7226e021c6a9401d802e25dc378800701f62574082801b022e411c488801d0a5e008c49a401da08e045c00b897712ba041408f801d05de008401189ff0a62007a011c06b21da021c6494021820a24d4035873518e9007e823804f1925007600b89770a0624d200dc01712ee0ccc28488a90eda25748ff892500331c9c00b897712ba0414882828b05fe0e1409480250b8e0cf200bc95d00f6005600b8011928a001e4ae8105002a0044003875912e6038c886891100322392003c00712ed00460038977003600544ae81050022038c26e82cd2a0630dc09486db12a647742b48de71f0e0074a7186a128963d9422a83cb0e2e03741008e4902c2016c44b81a51d4a3b4c08b9116803b1374a8186db059a07dc61b85691bce115438b8b088037001c4ae808b221a008a00cc11b052e0c0c120863f0c7a0bac3cf927c80270d6c0098080802b25740318953000e04bc082895d00c650ec47d8007221a25dc0fd88e4800f25742b88007040500468828104801f159475b91370f3a19141f8400b805e004c86b8011002a056c1a08345001e05b48b0801d00320cd478e950310be092400f800b159a2b3c288801b004202b41f391870caa100c06c811d00ed008612487c9006a0aca00cc345068200bc00a801d0026435c19e90f70e5209f2009c019002a004c8868011005e0d041a2801f867a015478e8049006a1f2200cc00f002600440b6834506820054125801f0072036c633815b0135004e00880150682003c00980db013a0064125801f04750066007801301b6027400c8011002a0d043a68f1c802700440b69161002500660178aa8802300bc00c9107004e005401790d721ee00bc00a8341068a004400ecec3065e0cf2008c02f21ae005400890b9003a0cf200cc01502b600bc1a083450042006486b80f92172540c0088ec2803308e411b8015068a003c00c806507423eb4030401980420054017831f001e08cc4b980f9008e1b9c19a8c0901e6002c10481e5003211540f98543227e22b445487c51eba434c080856f280615ac07f8053004611f40489012803300bc01080f9066a03cc0f2801506820d1476180470d2647944b986e70b0a08e411b825d063e003c119810d0032004480183ad09b603fc2b285091d3222b4455819b0f8a3e44306822d21f204ac076806701aa067c0644021802a0d041a28185005e003c119828f067a1ca41878c670dc24fe40f48209015e008401380df260e011c3498973150e115406d854308b23b94456886127ae03b48b5810104b619341234027847208dc00a8fad21ed008663390d721ee007698393f8802b0054017812e802b0d041a2800f002a008400e8027005201b40a6808f1d724e9422483a10cd2076c05c803a80530074010803b05520d0419a82fb0422039a013c02f18a500760178c53004200541a2800f003a3da497390eb066a1c646d680db273200a4092401d86824eb40078d2d08de31cc017834524f2009c27384e50b66400c9d788e50076007419a8da32786272c8d7856b07ca538c09a40278e32045477180da804300540178341068a003c013802124f2314c26e80db284e355a010c06d1d7200846294027868a00bc1a0800f004e314c26e80db08aa07dc38c809d07aa13040ed8ee3040a08ec7c7833c804f00bc0078027066a40b4092804b18a613740154027816a0d147e8802f0682003c79d8f9703ee1c64016802718a6036c568803f00c6049401e816c806b272ca43401d93b627dc60c826904d604c462c4015802a007409481e9047208dc0178341068a003c01b803503ee0bec7108d65022a00e406d8c52806f007409481e9066a08e411b802f06820d140078c5307423eb41c2806f008200e200ac01d025207a419a8239046e00bc1a08345001e00dc0fb87191b5a0bec00a8c53074200e401e806f00833da43d08114807b07a417d8729235e17d4a72803d0e8e)) (q (ReplayFast.packedGroup 2 0x5643668f8505fe35744d1400d80060cdca3f8085090615dc642908d0996097c5a64005800e25cc001833911f60cdc0828001001a001408280010a5a1b3c4f6819d13de133c063882f1eba209c3b6887f22a218f432480c10e6e01a417f823d1d7a4322006c00712e6000c19c88fb066e0c7c08280010a5a) (q (ReplayFast.packedGroup 1 0x4296871b000e25cc001831f00160ce419b88fb000a51fc006800913da06744f5805108fa031c37c80d7067620bc41b890f0eda1e94282815513ea) (ReplayFast.packedGroup 0 0x3020a02840004003820a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31559 : (runProg 6 (evenMask 217) (s31559,get4 s31559 0) p31559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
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
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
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
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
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
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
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
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h56 h64 h78 h79 h87 h96 h106 h120 h123
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u2 := (R (R (R (R Z4033 u14 14) u56 56) u78 78) u120 120)
  have u66 := (R (R (R (R Z4034 u14 14) u56 56) u78 78) u120 120)
  have u3 := (R (R (R (R Z4035 u14 14) u56 56) u78 78) u120 120)
  have u67 := (R (R (R (R Z4036 u14 14) u56 56) u78 78) u120 120)
  have u23 := (R (R (R (R (R Z4780 u14 14) u56 56) u78 78) u87 87) u120 120)
  have u42 := (R (R (R (R (R Z4864 u14 14) u56 56) u78 78) u106 106) u120 120)
  have good : Claims4 f s31559 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3642,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1105,Z5675,Z1105,Z1105⟩,⟨Z1942,Z6809,Z1942,Z1942⟩,⟨Z2639,Z7620,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z346 4),Z3833,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1331,(R (R Z5864 u56 56) u120 120),Z1331,Z1331⟩,⟨(R u57 Z2095 57),Z7006,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2786 117),Z7819,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4812 u14 14) u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1505,Z6186,Z1505,Z1505⟩,⟨Z2319,Z7191,Z2319,Z2319⟩,(R u64 Z3070 64)⟩,⟨⟨(R Z890 u2 2),(R (R Z5098 u56 56) u120 120),(R Z890 u2 2),(R Z890 u2 2)⟩,⟨(R (R Z1762 u66 66) u106 106),Z6470,(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,⟨(R Z2451 u79 79),Z7393,(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3372⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3692,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u23 Z1134 23),Z5725,(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨Z1974,Z6906,Z1974,Z1974⟩,⟨Z2694,Z7699,Z2694,Z2694⟩⟩,⟨⟨Z387,Z3878,Z387,Z387⟩,⟨Z1370,Z5989,Z1370,Z1370⟩,⟨Z2194,Z7043,Z2194,Z2194⟩,(R u57 Z2917 57)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4843 u14 14) u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u23 Z1564 23),Z6253,(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨(R u42 Z2349 42),Z7223,(R u42 Z2349 42),(R u42 Z2349 42)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u23 Z935 23),Z5333,(R u23 Z935 23),(R u23 Z935 23)⟩,⟨Z1808,Z6537,Z1808,Z1808⟩,⟨Z2469,Z7450,Z2469,Z2469⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3732,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1242 57),(R (R Z5798 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2011,Z6928,Z2011,Z2011⟩,⟨(R u53 Z2726 53),Z7738,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z440,(R (R Z4759 u14 14) u78 78),Z440,Z440⟩,⟨(R Z1419 u32 32),Z6058,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2233,Z7128,Z2233,Z2233⟩,(R u121 Z2943 121)⟩,⟨⟨(R u15 Z718 15),(R (R Z4870 u14 14) u78 78),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u96 Z1634 96),Z6330,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R (R Z2400 u78 78) u106 106),Z7262,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u4 Z984 4),(R (R Z5413 u56 56) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1838 4),Z6588,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2501 u128 128),Z7497,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3531⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),Z3789,(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨Z1294,Z5830,Z1294,Z1294⟩,⟨Z2052,Z6967,Z2052,Z2052⟩,⟨(R u117 Z2745 117),Z7779,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R (R Z4793 u14 14) u78 78),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1447,Z6126,Z1447,Z1447⟩,⟨Z2276,Z7160,Z2276,Z2276⟩,(R u121 Z2979 121)⟩,⟨⟨(R u96 Z804 96),(R (R Z4887 u14 14) u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u65 Z1689 65),Z6390,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2418,Z7303,Z2418,Z2418⟩,(R u64 (R Z3287 u32 32) 64)⟩,⟨⟨(R u53 (R u23 Z1027 23) 53),(R (R Z5505 u56 56) u120 120),(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨(R u53 Z1885 53),Z6666,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2582,Z7576,Z2582,Z2582⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z3651,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z1115,Z5685,Z1115,Z1115⟩,⟨Z1954,Z6852,Z1954,Z1954⟩,⟨(R Z2660 u123 123),Z7628,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u4 Z353 4),Z3840,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1338,(R (R Z5871 u56 56) u120 120),Z1338,Z1338⟩,⟨(R u121 Z2126 121),Z7018,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2806,Z7828,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4818 u14 14) u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1527 96),Z6202,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2323,Z7196,Z2323,Z2323⟩,Z3092⟩,⟨⟨Z901,(R (R Z5134 u56 56) u120 120),Z901,Z901⟩,⟨Z1768,Z6486,Z1768,Z1768⟩,⟨Z2456,Z7412,Z2456,Z2456⟩,Z3378⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3710,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u23 Z1150 23),Z5733,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1982,Z6912,Z1982,Z1982⟩,⟨Z2706,Z7703,Z2706,Z2706⟩⟩,⟨⟨(R u1 Z396 1),Z3882,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1379,Z6006,Z1379,Z1379⟩,⟨Z2210,Z7065,Z2210,Z2210⟩,(R u57 Z2922 57)⟩,⟨⟨(R u15 Z706 15),(R (R Z4847 u14 14) u78 78),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u23 Z1568 23),Z6278,(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2356,Z7242,Z2356,Z2356⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z958,Z5356,Z958,Z958⟩,⟨(R Z1816 u67 67),Z6546,(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨(R u64 Z2473 64),Z7457,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3738,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1265 121),(R (R Z5803 u56 56) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2021,Z6935,Z2021,Z2021⟩,⟨(R u53 Z2731 53),Z7745,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R (R (R Z488 u66 66) u78 78) u106 106),(R (R Z4763 u14 14) u78 78),(R (R (R Z488 u66 66) u78 78) u106 106),(R (R (R Z488 u66 66) u78 78) u106 106)⟩,⟨(R u96 Z1425 96),Z6070,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R Z2240 u123 123),Z7134,(R Z2240 u123 123),(R Z2240 u123 123)⟩,(R u57 (R u42 Z2949 42) 57)⟩,⟨⟨(R u15 Z722 15),(R (R Z4874 u14 14) u78 78),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u96 Z1640 96),Z6342,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2404,Z7278,Z2404,Z2404⟩,(R u64 Z3221 64)⟩,⟨⟨(R u4 Z990 4),Z5447,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1853 68),Z6610,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2506 u128 128),Z7513,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3550⟩⟩,⟨⟨⟨(R u15 Z296 15),Z3794,(R u15 Z296 15),(R u15 Z296 15)⟩,⟨Z1302,Z5837,Z1302,Z1302⟩,⟨Z2060,Z6982,Z2060,Z2060⟩,⟨(R u117 Z2750 117),Z7788,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R Z4797 u14 14) u78 78),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1471,Z6136,Z1471,Z1471⟩,⟨(R Z2289 u106 106),Z7167,(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u65 Z840 65),(R (R Z4892 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),Z6409,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2428,Z7323,Z2428,Z2428⟩,Z3319⟩,⟨⟨(R u117 Z1058 117),(R (R Z5528 u56 56) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1905 117),Z6690,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2600,Z7584,Z2600,Z2600⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3677,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1119,(R (R Z5698 u56 56) u120 120),Z1119,Z1119⟩,⟨Z1964,Z6878,Z1964,Z1964⟩,⟨Z2666,Z7656,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z367 68),Z3861,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1346,Z5954,Z1346,Z1346⟩,⟨(R u42 Z2147 42),Z7028,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u53 Z2820 53),Z7838,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R (R Z4822 u14 14) u56 56) u78 78) u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1533,Z6218,Z1533,Z1533⟩,⟨Z2334,Z7200,Z2334,Z2334⟩,(R (R Z3099 u123 123) u128 128)⟩,⟨⟨(R Z911 u66 66),(R (R Z5168 u56 56) u120 120),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R Z1788 u3 3),Z6502,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2461,Z7430,Z2461,Z2461⟩,Z3415⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3719,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u23 Z1155 23),Z5741,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1998,Z6917,Z1998,Z1998⟩,⟨(R Z2715 u120 120),Z7724,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u65 Z421 65),Z3886,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1390 u123 123),Z6022,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2215,Z7076,Z2215,Z2215⟩,(R u57 Z2929 57)⟩,⟨⟨(R u15 Z710 15),(R (R Z4853 u14 14) u78 78),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u15 Z1572 15),Z6302,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2376,Z7248,Z2376,Z2376⟩,(R u64 Z3172 64)⟩,⟨⟨(R (R Z968 u67 67) u87 87),Z5383,(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨(R u4 Z1825 4),Z6554,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2484,Z7475,Z2484,Z2484⟩,Z3489⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),Z3763,(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨(R u121 Z1274 121),(R (R Z5811 u56 56) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2026,Z6941,Z2026,Z2026⟩,⟨(R u117 Z2737 117),Z7759,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z493,(R (R Z4767 u14 14) u78 78),Z493,Z493⟩,⟨Z1430,Z6086,Z1430,Z1430⟩,⟨(R u42 Z2245 42),Z7141,(R u42 Z2245 42),(R u42 Z2245 42)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u15 Z728 15),(R (R Z4878 u14 14) u78 78),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u96 Z1649 96),Z6361,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u15 Z2410 15),Z7285,(R u15 Z2410 15),(R u15 Z2410 15)⟩,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u68 Z1006 68),Z5480,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1860 68),Z6630,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7528,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3570⟩⟩,⟨⟨⟨(R (R (R Z332 u67 67) u79 79) u87 87),Z3801,(R (R (R Z332 u67 67) u79 79) u87 87),(R (R (R Z332 u67 67) u79 79) u87 87)⟩,⟨Z1316,Z5845,Z1316,Z1316⟩,⟨Z2071,Z6992,Z2071,Z2071⟩,⟨(R u53 Z2758 53),Z7797,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4802 u14 14) u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1479,Z6150,Z1479,Z1479⟩,⟨Z2293,Z7178,Z2293,Z2293⟩,(R u57 Z3011 57)⟩,⟨⟨(R u65 Z851 65),(R (R Z4896 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u42 Z1726 42),Z6426,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2433,Z7353,Z2433,Z2433⟩,Z3339⟩,⟨⟨Z1076,Z5564,Z1076,Z1076⟩,⟨(R u117 Z1913 117),Z6733,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2607,Z7599,Z2607,Z2607⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z3686,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1125,(R (R Z5721 u56 56) u120 120),Z1125,Z1125⟩,⟨Z1969,Z6891,Z1969,Z1969⟩,⟨(R Z2689 u56 56),Z7683,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u68 Z377 68),Z3874,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1358,Z5970,Z1358,Z1358⟩,⟨(R u42 Z2157 42),Z7037,(R u42 Z2157 42),(R u42 Z2157 42)⟩,(R u117 Z2844 117)⟩,⟨⟨(R u15 Z614 15),(R (R Z4838 u14 14) u78 78),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u96 Z1541 96),Z6234,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2345,Z7212,Z2345,Z2345⟩,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R Z916 u66 66),(R (R Z5187 u56 56) u120 120),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z1796,Z6522,Z1796,Z1796⟩,⟨Z2465,Z7442,Z2465,Z2465⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3725,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1222 96),Z5789,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2005,Z6922,Z2005,Z2005⟩,⟨(R u53 Z2722 53),Z7733,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4752 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1394,Z6042,Z1394,Z1394⟩,⟨Z2222,Z7098,Z2222,Z2222⟩,(R u121 Z2934 121)⟩,⟨⟨(R u15 Z714 15),(R (R Z4857 u14 14) u78 78),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u96 Z1586 96),Z6314,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R (R Z2396 u78 78) u106 106),Z7254,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3204⟩,⟨⟨(R u4 Z976 4),(R (R Z5399 u56 56) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1833 4),Z6562,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2491,Z7483,Z2491,Z2491⟩,Z3498⟩⟩,⟨⟨⟨Z264,Z3780,Z264,Z264⟩,⟨(R u121 Z1280 121),Z5821,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2030,Z6949,Z2030,Z2030⟩,⟨(R u117 Z2741 117),Z7771,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z517 u3 3),(R (R Z4788 u14 14) u78 78),(R Z517 u3 3),(R Z517 u3 3)⟩,⟨Z1436,Z6110,Z1436,Z1436⟩,⟨Z2267,Z7150,Z2267,Z2267⟩,(R u121 Z2973 121)⟩,⟨⟨Z758,(R (R Z4882 u14 14) u78 78),Z758,Z758⟩,⟨(R (R u96 Z1657 96) u128 128),Z6374,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u15 Z2414 15),Z7297,(R u15 Z2414 15),(R u15 Z2414 15)⟩,(R u64 Z3265 64)⟩,⟨⟨(R u68 Z1013 68),Z5494,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1865,Z6646,Z1865,Z1865⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7557,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3579⟩⟩,⟨⟨⟨(R u4 Z339 4),Z3808,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1326,Z5854,Z1326,Z1326⟩,⟨(R Z2082 u120 120),Z7002,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u53 Z2762 53),Z7808,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4808 u14 14) u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1497,Z6170,Z1497,Z1497⟩,⟨Z2302,Z7184,Z2302,Z2302⟩,(R u57 Z3015 57)⟩,⟨⟨Z882,(R (R Z4901 u14 14) u78 78),Z882,Z882⟩,⟨Z1744,Z6450,Z1744,Z1744⟩,⟨Z2441,Z7367,Z2441,Z2441⟩,Z3353⟩,⟨⟨Z1093,(R (R Z5582 u56 56) u120 120),Z1093,Z1093⟩,⟨Z1924,Z6755,Z1924,Z1924⟩,⟨Z2613,Z7603,Z2613,Z2613⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3644,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1110,Z5680,Z1110,Z1110⟩,⟨Z1945,Z6825,Z1945,Z1945⟩,⟨Z2645,Z7623,Z2645,Z2645⟩⟩,⟨⟨(R u4 Z347 4),Z3835,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1335,Z5866,Z1335,Z1335⟩,⟨(R u121 Z2121 121),Z7009,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2787 117),Z7823,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4814 u14 14) u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1507,Z6190,Z1507,Z1507⟩,⟨Z2320,Z7192,Z2320,Z2320⟩,(R u64 Z3071 64)⟩,⟨⟨Z891,(R (R Z5111 u56 56) u120 120),Z891,Z891⟩,⟨(R (R Z1763 u66 66) u106 106),Z6474,(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,⟨(R Z2453 u79 79),Z7400,(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3373⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3696,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u23 Z1135 23),(R (R Z5728 u56 56) u120 120),(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨Z1975,Z6907,Z1975,Z1975⟩,⟨Z2695,Z7700,Z2695,Z2695⟩⟩,⟨⟨(R u1 Z389 1),Z3879,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1372,Z5990,Z1372,Z1372⟩,⟨Z2196,Z7044,Z2196,Z2196⟩,(R u57 Z2918 57)⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4844 u14 14) u78 78),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u15 Z1565 15),Z6262,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2351,Z7235,Z2351,Z2351⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R Z941 u3 3),(R (R Z5336 u56 56) u120 120),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R Z1813 u67 67),Z6538,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u64 Z2470 64),Z7453,(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3733,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1248 57),Z5800,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2012,Z6929,Z2012,Z2012⟩,⟨(R u53 Z2727 53),Z7739,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R (R Z461 u2 2) u14 14),(R (R Z4760 u14 14) u78 78),(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,⟨(R Z1420 u32 32),Z6061,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2236 u123 123),Z7129,(R Z2236 u123 123),(R Z2236 u123 123)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u15 Z719 15),(R (R Z4871 u14 14) u78 78),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u96 Z1635 96),Z6334,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2401,Z7263,Z2401,Z2401⟩,Z3209⟩,⟨⟨(R u4 Z986 4),(R (R Z5414 u56 56) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1839,Z6594,Z1839,Z1839⟩,⟨(R Z2503 u128 128),Z7501,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3538⟩⟩,⟨⟨⟨(R (R Z280 u66 66) u78 78),Z3791,(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨Z1296,(R (R Z5833 u56 56) u120 120),Z1296,Z1296⟩,⟨(R Z2055 u56 56),Z6972,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u117 Z2747 117),Z7782,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R (R Z4794 u14 14) u78 78),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1450,Z6129,Z1450,Z1450⟩,⟨Z2278,Z7163,Z2278,Z2278⟩,(R u121 Z2981 121)⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4889 u14 14) u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u65 Z1692 65),Z6394,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u15 Z2419 15),Z7304,(R u15 Z2419 15),(R u15 Z2419 15)⟩,(R u64 (R (R Z3289 u32 32) u56 56) 64)⟩,⟨⟨(R u53 Z1032 53),Z5506,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1888 53),Z6674,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2585,Z7578,Z2585,Z2585⟩,Z3587⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3652,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1116,(R (R Z5689 u56 56) u120 120),Z1116,Z1116⟩,⟨Z1961,Z6853,Z1961,Z1961⟩,⟨(R Z2661 u123 123),Z7639,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u68 Z361 68),Z3841,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1339,Z5872,Z1339,Z1339⟩,⟨(R u121 Z2128 121),Z7022,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2817 53),Z7833,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4819 u14 14) u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1528 96),Z6206,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2325,Z7197,Z2325,Z2325⟩,Z3093⟩,⟨⟨Z903,(R (R Z5144 u56 56) u120 120),Z903,Z903⟩,⟨Z1777,Z6493,Z1777,Z1777⟩,⟨(R u64 Z2457 64),Z7414,(R u64 Z2457 64),(R u64 Z2457 64)⟩,Z3380⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3712,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u23 Z1151 23),(R (R Z5734 u56 56) u120 120),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1984,Z6913,Z1984,Z1984⟩,⟨Z2707,Z7719,Z2707,Z2707⟩⟩,⟨⟨(R u1 Z398 1),Z3883,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1381,Z6010,Z1381,Z1381⟩,⟨Z2212,Z7068,Z2212,Z2212⟩,(R u57 Z2926 57)⟩,⟨⟨(R u15 Z707 15),(R (R Z4848 u14 14) u78 78),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u15 Z1569 15),Z6286,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u42 Z2359 42),Z7244,(R u42 Z2359 42),(R u42 Z2359 42)⟩,Z3158⟩,⟨⟨(R (R Z964 u67 67) u87 87),(R (R Z5359 u56 56) u120 120),(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨(R Z1817 u67 67),Z6549,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u64 Z2474 64),Z7458,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3739,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1268 121),Z5804,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2023,Z6936,Z2023,Z2023⟩,⟨(R u53 Z2732 53),Z7749,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z490 u66 66) u106 106),(R (R (R (R Z4764 u14 14) u56 56) u78 78) u120 120),(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,⟨(R u96 Z1426 96),Z6074,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2241 u123 123),Z7137,(R Z2241 u123 123),(R Z2241 u123 123)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u15 Z723 15),(R (R Z4875 u14 14) u78 78),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u96 Z1643 96),Z6350,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u15 Z2405 15),Z7280,(R u15 Z2405 15),(R u15 Z2405 15)⟩,Z3228⟩,⟨⟨(R u68 Z999 68),(R (R Z5460 u56 56) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1854 68),Z6614,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2507,Z7518,Z2507,Z2507⟩,Z3563⟩⟩,⟨⟨⟨(R u23 (R u15 Z301 15) 23),Z3797,(R u23 (R u15 Z301 15) 23),(R u23 (R u15 Z301 15) 23)⟩,⟨Z1305,(R (R Z5839 u56 56) u120 120),Z1305,Z1305⟩,⟨Z2061,Z6983,Z2061,Z2061⟩,⟨(R u117 Z2751 117),Z7789,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z546,(R (R Z4798 u14 14) u78 78),Z546,Z546⟩,⟨Z1472,Z6138,Z1472,Z1472⟩,⟨(R Z2290 u106 106),Z7168,(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u65 Z843 65),(R (R Z4893 u14 14) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),Z6414,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2429,Z7334,Z2429,Z2429⟩,Z3325⟩,⟨⟨(R u117 Z1067 117),(R (R Z5538 u56 56) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1907 117),Z6692,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2601,Z7586,Z2601,Z2601⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3682,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1121,(R (R Z5702 u56 56) u120 120),Z1121,Z1121⟩,⟨Z1965,Z6884,Z1965,Z1965⟩,⟨Z2668,Z7663,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z371 68),Z3866,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1347,Z5958,Z1347,Z1347⟩,⟨(R u42 Z2149 42),Z7031,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u53 (R u23 Z2821 23) 53),Z7843,(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4823 u14 14) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1535,Z6221,Z1535,Z1535⟩,⟨Z2336,Z7204,Z2336,Z2336⟩,(R (R Z3100 u123 123) u128 128)⟩,⟨⟨(R Z913 u66 66),(R (R Z5174 u56 56) u120 120),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R Z1789 u3 3),Z6510,(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R u64 Z2462 64),Z7434,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3417⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z3721,(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨Z1182,(R (R Z5743 u56 56) u120 120),Z1182,Z1182⟩,⟨Z2001,Z6919,Z2001,Z2001⟩,⟨Z2716,Z7725,Z2716,Z2716⟩⟩,⟨⟨(R u65 Z422 65),Z3889,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1391 u123 123),Z6030,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2216,Z7086,Z2216,Z2216⟩,(R u121 Z2931 121)⟩,⟨⟨(R u15 Z711 15),(R (R Z4854 u14 14) u78 78),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u23 (R u15 Z1573 15) 23),Z6306,(R u23 (R u15 Z1573 15) 23),(R u23 (R u15 Z1573 15) 23)⟩,⟨Z2377,Z7250,Z2377,Z2377⟩,(R u64 Z3173 64)⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z5386 u56 56) u120 120),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u4 Z1827 4),Z6557,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2485,Z7476,Z2485,Z2485⟩,Z3493⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),Z3775,(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨(R u121 Z1276 121),(R (R Z5812 u56 56) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2027,Z6942,Z2027,Z2027⟩,⟨(R u117 Z2738 117),Z7760,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u15 Z499 15),(R (R Z4784 u14 14) u78 78),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R u96 Z1431 96),Z6090,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u42 Z2253 42),Z7142,(R u42 Z2253 42),(R u42 Z2253 42)⟩,(R u57 (R u42 Z2954 42) 57)⟩,⟨⟨(R u15 Z729 15),(R (R (R (R Z4879 u14 14) u56 56) u78 78) u120 120),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R (R u96 Z1654 96) u128 128),Z6362,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u15 Z2411 15),Z7287,(R u15 Z2411 15),(R u15 Z2411 15)⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u68 Z1008 68),Z5486,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1862 68),Z6634,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7536,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3574⟩⟩,⟨⟨⟨(R (R (R Z333 u67 67) u79 79) u87 87),Z3803,(R (R (R Z333 u67 67) u79 79) u87 87),(R (R (R Z333 u67 67) u79 79) u87 87)⟩,⟨Z1317,(R (R Z5847 u56 56) u120 120),Z1317,Z1317⟩,⟨Z2078,Z6997,Z2078,Z2078⟩,⟨(R u53 Z2759 53),Z7799,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4804 u14 14) u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1485,Z6154,Z1485,Z1485⟩,⟨(R Z2294 u106 106),Z7179,(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u65 Z854 65),(R (R (R (R Z4898 u14 14) u56 56) u78 78) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u42 Z1729 42),Z6430,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2435,Z7359,Z2435,Z2435⟩,Z3341⟩,⟨⟨Z1087,(R (R Z5568 u56 56) u120 120),Z1087,Z1087⟩,⟨(R u117 Z1914 117),Z6742,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2608,Z7600,Z2608,Z2608⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),Z3689,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1126,Z5722,Z1126,Z1126⟩,⟨Z1971,Z6898,Z1971,Z1971⟩,⟨Z2690,Z7688,Z2690,Z2690⟩⟩,⟨⟨(R u68 Z378 68),Z3875,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1363,Z5978,Z1363,Z1363⟩,⟨(R u42 Z2159 42),Z7038,(R u42 Z2159 42),(R u42 Z2159 42)⟩,(R u117 Z2846 117)⟩,⟨⟨(R u15 Z615 15),(R (R Z4840 u14 14) u78 78),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1544,Z6238,Z1544,Z1544⟩,⟨Z2346,Z7217,Z2346,Z2346⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z917,(R (R Z5188 u56 56) u120 120),Z917,Z917⟩,⟨Z1797,Z6526,Z1797,Z1797⟩,⟨(R u64 Z2466 64),Z7447,(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3727,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R Z1231 u87 87) u120 120),(R (R Z5792 u56 56) u120 120),(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨Z2008,Z6923,Z2008,Z2008⟩,⟨(R u53 Z2723 53),Z7735,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4753 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1398,Z6046,Z1398,Z1398⟩,⟨Z2224,Z7103,Z2224,Z2224⟩,(R u121 Z2939 121)⟩,⟨⟨(R u15 Z715 15),(R (R Z4858 u14 14) u78 78),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1592,Z6318,Z1592,Z1592⟩,⟨(R (R Z2397 u78 78) u106 106),Z7259,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u4 Z978 4),(R (R Z5404 u56 56) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1834 4),Z6570,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2493,Z7484,Z2493,Z2493⟩,Z3500⟩⟩,⟨⟨⟨Z270,Z3782,Z270,Z270⟩,⟨Z1282,Z5822,Z1282,Z1282⟩,⟨Z2032,Z6961,Z2032,Z2032⟩,⟨(R u117 Z2742 117),Z7772,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z523,(R (R Z4790 u14 14) u78 78),Z523,Z523⟩,⟨(R u96 Z1438 96),Z6114,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2273,Z7154,Z2273,Z2273⟩,(R u121 Z2974 121)⟩,⟨⟨(R u15 Z765 15),(R (R Z4883 u14 14) u78 78),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R u96 Z1658 96) u128 128),Z6378,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2415,Z7298,Z2415,Z2415⟩,(R u64 Z3267 64)⟩,⟨⟨(R u68 Z1015 68),Z5496,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1871,Z6654,Z1871,Z1871⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7567,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3582⟩⟩,⟨⟨⟨(R u4 Z340 4),Z3809,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1328,Z5855,Z1328,Z1328⟩,⟨Z2083,Z7003,Z2083,Z2083⟩,⟨(R u53 Z2763 53),Z7810,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R (R Z4809 u14 14) u56 56) u78 78) u120 120),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1498,Z6174,Z1498,Z1498⟩,⟨Z2304,Z7185,Z2304,Z2304⟩,Z3052⟩,⟨⟨(R Z885 u2 2),(R (R Z4902 u14 14) u78 78),(R Z885 u2 2),(R Z885 u2 2)⟩,⟨Z1750,Z6453,Z1750,Z1750⟩,⟨Z2444,Z7368,Z2444,Z2444⟩,Z3355⟩,⟨⟨Z1098,(R (R Z5583 u56 56) u120 120),Z1098,Z1098⟩,⟨Z1935,Z6761,Z1935,Z1935⟩,⟨Z2623,Z7608,Z2623,Z2623⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3647,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1113,Z5681,Z1113,Z1113⟩,⟨Z1949,Z6836,Z1949,Z1949⟩,⟨Z2646,Z7625,Z2646,Z2646⟩⟩,⟨⟨(R u4 Z351 4),Z3837,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1336,(R (R Z5869 u56 56) u120 120),Z1336,Z1336⟩,⟨(R u121 Z2123 121),Z7010,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2788 117),Z7824,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4815 u14 14) u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1509,Z6193,Z1509,Z1509⟩,⟨Z2321,Z7193,Z2321,Z2321⟩,Z3072⟩,⟨⟨Z895,Z5114,Z895,Z895⟩,⟨(R (R Z1764 u66 66) u106 106),Z6478,(R (R Z1764 u66 66) u106 106),(R (R Z1764 u66 66) u106 106)⟩,⟨Z2454,Z7401,Z2454,Z2454⟩,Z3375⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z3707,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨(R u23 Z1137 23),Z5730,(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨Z1976,Z6908,Z1976,Z1976⟩,⟨Z2700,Z7701,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z392 1),Z3880,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1373,Z5998,Z1373,Z1373⟩,⟨Z2198,Z7050,Z2198,Z2198⟩,(R u57 Z2920 57)⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R (R (R Z4845 u14 14) u56 56) u78 78) u120 120),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1566,Z6270,Z1566,Z1566⟩,⟨(R u42 Z2353 42),Z7238,(R u42 Z2353 42),(R u42 Z2353 42)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z945,Z5338,Z945,Z945⟩,⟨(R Z1814 u67 67),Z6541,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u64 Z2471 64),Z7455,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3735,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1250 57),Z5801,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2014,Z6933,Z2014,Z2014⟩,⟨(R u53 Z2728 53),Z7743,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z469,(R (R Z4761 u14 14) u78 78),Z469,Z469⟩,⟨(R u96 Z1421 96),Z6062,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R Z2238 u123 123),Z7132,(R Z2238 u123 123),(R Z2238 u123 123)⟩,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R u15 Z720 15),(R (R (R (R Z4872 u14 14) u56 56) u78 78) u120 120),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u96 Z1637 96),Z6336,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2402,Z7269,Z2402,Z2402⟩,Z3211⟩,⟨⟨(R u4 Z987 4),(R (R Z5427 u56 56) u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1848 68),Z6602,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2504 u128 128),Z7508,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3540⟩⟩,⟨⟨⟨Z281,Z3792,Z281,Z281⟩,⟨Z1299,(R (R Z5834 u56 56) u120 120),Z1299,Z1299⟩,⟨(R Z2056 u56 56),Z6976,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u117 Z2748 117),Z7783,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z543 u67 67),(R (R (R (R Z4795 u14 14) u56 56) u78 78) u120 120),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1469,Z6130,Z1469,Z1469⟩,⟨Z2285,Z7164,Z2285,Z2285⟩,(R Z2998 u106 106)⟩,⟨⟨Z811,(R (R (R (R Z4890 u14 14) u56 56) u78 78) u120 120),Z811,Z811⟩,⟨(R u65 Z1694 65),Z6402,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u15 Z2420 15),Z7317,(R u15 Z2420 15),(R u15 Z2420 15)⟩,(R u64 (R (R Z3290 u32 32) u56 56) 64)⟩,⟨⟨(R u53 (R u23 Z1038 23) 53),Z5507,(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨(R u117 Z1900 117),Z6678,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2598,Z7579,Z2598,Z2598⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3674,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1117,Z5691,Z1117,Z1117⟩,⟨Z1962,Z6860,Z1962,Z1962⟩,⟨(R Z2663 u123 123),Z7641,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u68 Z365 68),Z3854,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1340,Z5914,Z1340,Z1340⟩,⟨(R Z2131 u106 106),Z7023,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u53 Z2818 53),Z7834,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4820 u14 14) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1530 96),Z6210,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2328,Z7198,Z2328,Z2328⟩,Z3094⟩,⟨⟨Z905,(R (R Z5161 u56 56) u120 120),Z905,Z905⟩,⟨Z1782,Z6494,Z1782,Z1782⟩,⟨Z2459,Z7420,Z2459,Z2459⟩,Z3412⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3713,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u23 Z1153 23),Z5736,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1986,Z6914,Z1986,Z1986⟩,⟨(R Z2713 u120 120),Z7720,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u65 Z415 65),Z3884,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1384,Z6014,Z1384,Z1384⟩,⟨Z2213,Z7071,Z2213,Z2213⟩,(R u57 Z2927 57)⟩,⟨⟨(R u15 Z708 15),(R (R Z4850 u14 14) u78 78),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u23 (R u15 Z1570 15) 23),Z6294,(R u23 (R u15 Z1570 15) 23),(R u23 (R u15 Z1570 15) 23)⟩,⟨(R u42 Z2360 42),Z7245,(R u42 Z2360 42),(R u42 Z2360 42)⟩,(R u64 Z3170 64)⟩,⟨⟨(R (R Z966 u67 67) u87 87),Z5366,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨Z1818,Z6550,Z1818,Z1818⟩,⟨Z2481,Z7464,Z2481,Z2481⟩,Z3473⟩⟩,⟨⟨⟨Z225,Z3741,Z225,Z225⟩,⟨(R u121 Z1270 121),(R (R Z5807 u56 56) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2024,Z6937,Z2024,Z2024⟩,⟨(R u53 Z2735 53),Z7751,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R (R Z491 u66 66) u78 78) u106 106),(R (R Z4765 u14 14) u78 78),(R (R (R Z491 u66 66) u78 78) u106 106),(R (R (R Z491 u66 66) u78 78) u106 106)⟩,⟨(R u96 Z1427 96),Z6078,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2242,Z7139,Z2242,Z2242⟩,(R u57 Z2951 57)⟩,⟨⟨(R u15 Z724 15),(R (R Z4876 u14 14) u78 78),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u96 Z1644 96),Z6354,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2406,Z7283,Z2406,Z2406⟩,Z3237⟩,⟨⟨(R u68 Z1002 68),(R (R Z5477 u56 56) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1857 68),Z6618,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7520,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3566⟩⟩,⟨⟨⟨(R (R (R Z328 u67 67) u79 79) u87 87),Z3799,(R (R (R Z328 u67 67) u79 79) u87 87),(R (R (R Z328 u67 67) u79 79) u87 87)⟩,⟨Z1310,Z5841,Z1310,Z1310⟩,⟨Z2065,Z6986,Z2065,Z2065⟩,⟨(R u117 Z2752 117),Z7791,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4799 u14 14) u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1473,Z6142,Z1473,Z1473⟩,⟨(R Z2291 u106 106),Z7173,(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R u57 Z3003 57)⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z4894 u14 14) u56 56) u78 78) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,Z6418,Z1706,Z1706⟩,⟨Z2430,Z7344,Z2430,Z2430⟩,Z3331⟩,⟨⟨(R u117 Z1069 117),(R (R Z5555 u56 56) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1909 117),Z6694,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2602,Z7588,Z2602,Z2602⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3683,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1123,(R (R Z5703 u56 56) u120 120),Z1123,Z1123⟩,⟨Z1966,Z6885,Z1966,Z1966⟩,⟨Z2669,Z7674,Z2669,Z2669⟩⟩,⟨⟨(R u68 Z372 68),Z3868,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1349,Z5962,Z1349,Z1349⟩,⟨(R u42 Z2151 42),Z7032,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u53 (R u23 Z2822 23) 53),Z7844,(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩⟩,⟨⟨Z595,(R (R Z4824 u14 14) u78 78),Z595,Z595⟩,⟨(R u96 Z1537 96),Z6222,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2342,Z7205,Z2342,Z2342⟩,(R (R Z3101 u123 123) u128 128)⟩,⟨⟨(R Z914 u66 66),(R (R Z5179 u56 56) u120 120),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R Z1790 u3 3),Z6514,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2463,Z7435,Z2463,Z2463⟩,Z3418⟩⟩,⟨⟨⟨Z175,Z3722,Z175,Z175⟩,⟨(R (R Z1208 u32 32) u56 56),Z5745,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2002,Z6920,Z2002,Z2002⟩,⟨(R Z2717 u120 120),Z7727,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u65 Z424 65),Z3891,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1392 u123 123),Z6034,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2219,Z7092,Z2219,Z2219⟩,(R u121 Z2932 121)⟩,⟨⟨(R u15 Z712 15),(R (R (R (R Z4855 u14 14) u56 56) u78 78) u120 120),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u96 Z1580 96),Z6309,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2382,Z7252,Z2382,Z2382⟩,(R u64 Z3174 64)⟩,⟨⟨Z970,Z5390,Z970,Z970⟩,⟨(R u4 Z1828 4),Z6558,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2487,Z7479,Z2487,Z2487⟩,Z3495⟩⟩,⟨⟨⟨(R Z251 u2 2),Z3776,(R Z251 u2 2),(R Z251 u2 2)⟩,⟨(R u121 Z1277 121),Z5817,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2028,Z6943,Z2028,Z2028⟩,⟨(R u117 Z2739 117),Z7761,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u15 Z500 15),(R (R Z4785 u14 14) u78 78),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u96 Z1433 96),Z6094,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u42 Z2254 42),Z7143,(R u42 Z2254 42),(R u42 Z2254 42)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u15 Z730 15),(R (R Z4880 u14 14) u78 78),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R u96 Z1655 96) u128 128),Z6366,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2412,Z7290,Z2412,Z2412⟩,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u68 Z1010 68),Z5492,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1863 68),Z6638,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7542,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3575⟩⟩,⟨⟨⟨Z334,Z3805,Z334,Z334⟩,⟨Z1322,(R (R Z5848 u56 56) u120 120),Z1322,Z1322⟩,⟨(R Z2079 u120 120),Z6998,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u53 Z2760 53),Z7800,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4805 u14 14) u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1495,Z6158,Z1495,Z1495⟩,⟨Z2295,Z7182,Z2295,Z2295⟩,(R u57 Z3013 57)⟩,⟨⟨Z864,(R (R (R (R Z4899 u14 14) u56 56) u78 78) u120 120),Z864,Z864⟩,⟨(R Z1735 u2 2),Z6434,(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨Z2438,Z7365,Z2438,Z2438⟩,Z3351⟩,⟨⟨Z1088,(R (R Z5573 u56 56) u120 120),Z1088,Z1088⟩,⟨(R u117 Z1917 117),Z6745,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2610,Z7601,Z2610,Z2610⟩,Z3621⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),Z3690,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1127,Z5723,Z1127,Z1127⟩,⟨Z1972,Z6901,Z1972,Z1972⟩,⟨(R Z2691 u56 56),Z7692,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u68 Z379 68),Z3876,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1364,Z5982,Z1364,Z1364⟩,⟨(R u42 Z2161 42),Z7040,(R u42 Z2161 42),(R u42 Z2161 42)⟩,(R u57 Z2914 57)⟩,⟨⟨Z644,(R (R Z4841 u14 14) u78 78),Z644,Z644⟩,⟨(R Z1551 u78 78),Z6242,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2347,Z7218,Z2347,Z2347⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u23 Z922 23),(R (R Z5189 u56 56) u120 120),(R u23 Z922 23),(R u23 Z922 23)⟩,⟨Z1802,Z6533,Z1802,Z1802⟩,⟨Z2467,Z7448,Z2467,Z2467⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3729,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1235,Z5794,Z1235,Z1235⟩,⟨Z2009,Z6926,Z2009,Z2009⟩,⟨(R u53 Z2724 53),Z7736,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4754 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1415 u32 32),Z6050,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2228,Z7114,Z2228,Z2228⟩,(R u121 Z2940 121)⟩,⟨⟨(R u15 Z716 15),(R (R Z4868 u14 14) u78 78),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R (R Z1605 u79 79) u87 87),Z6322,(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨(R Z2398 u78 78),Z7260,(R Z2398 u78 78),(R Z2398 u78 78)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u4 Z980 4),(R (R Z5408 u56 56) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1836 4),Z6578,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2495,Z7486,Z2495,Z2495⟩,Z3505⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),Z3786,(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨Z1288,(R (R Z5824 u56 56) u120 120),Z1288,Z1288⟩,⟨Z2035,Z6962,Z2035,Z2035⟩,⟨(R u117 Z2743 117),Z7773,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z529,(R (R Z4791 u14 14) u78 78),Z529,Z529⟩,⟨(R u96 Z1439 96),Z6118,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2274,Z7155,Z2274,Z2274⟩,(R u121 Z2976 121)⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R (R (R Z4885 u14 14) u56 56) u78 78) u120 120),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u1 Z1663 1),Z6382,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u15 Z2416 15),Z7301,(R u15 Z2416 15),(R u15 Z2416 15)⟩,(R u64 Z3270 64)⟩,⟨⟨(R u68 Z1016 68),Z5500,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1874 53),Z6658,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2576,Z7568,Z2576,Z2576⟩,Z3583⟩⟩,⟨⟨⟨(R u4 Z341 4),Z3823,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1329,(R (R Z5858 u56 56) u120 120),Z1329,Z1329⟩,⟨(R u57 (R u42 Z2086 42) 57),Z7004,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u117 Z2784 117),Z7812,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4810 u14 14) u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1499,Z6178,Z1499,Z1499⟩,⟨Z2316,Z7186,Z2316,Z2316⟩,(R u64 Z3057 64)⟩,⟨⟨(R Z887 u2 2),(R (R Z4903 u14 14) u78 78),(R Z887 u2 2),(R Z887 u2 2)⟩,⟨(R (R Z1760 u66 66) u106 106),Z6454,(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,⟨(R Z2449 u79 79),Z7388,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3357⟩,⟨⟨Z1103,Z5656,Z1103,Z1103⟩,⟨Z1937,Z6789,Z1937,Z1937⟩,⟨Z2634,Z7614,Z2634,Z2634⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3649,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1114,(R (R Z5683 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1952,Z6839,Z1952,Z1952⟩,⟨Z2649,Z7627,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z352 4),Z3839,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1337,(R (R Z5870 u56 56) u120 120),Z1337,Z1337⟩,⟨(R u121 Z2125 121),Z7013,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2789 117),Z7827,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4817 u14 14) u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1518,Z6198,Z1518,Z1518⟩,⟨Z2322,Z7194,Z2322,Z2322⟩,Z3076⟩,⟨⟨Z897,Z5127,Z897,Z897⟩,⟨Z1765,Z6482,Z1765,Z1765⟩,⟨Z2455,Z7407,Z2455,Z2455⟩,Z3376⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3708,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u23 Z1146 23),Z5731,(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨Z1977,Z6911,Z1977,Z1977⟩,⟨Z2701,Z7702,Z2701,Z2701⟩⟩,⟨⟨(R u1 Z395 1),Z3881,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1375,Z6002,Z1375,Z1375⟩,⟨Z2207,Z7053,Z2207,Z2207⟩,(R u57 Z2921 57)⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z4846 u14 14) u78 78),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u23 (R u15 Z1567 15) 23),Z6274,(R u23 (R u15 Z1567 15) 23),(R u23 (R u15 Z1567 15) 23)⟩,⟨(R u42 Z2354 42),Z7239,(R u42 Z2354 42),(R u42 Z2354 42)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z947,Z5339,Z947,Z947⟩,⟨(R Z1815 u67 67),Z6545,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2472,Z7456,Z2472,Z2472⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3737,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1251 57),Z5802,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2020,Z6934,Z2020,Z2020⟩,⟨(R u53 Z2729 53),Z7744,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R (R Z487 u66 66) u78 78),(R (R Z4762 u14 14) u78 78),(R (R Z487 u66 66) u78 78),(R (R Z487 u66 66) u78 78)⟩,⟨Z1424,Z6065,Z1424,Z1424⟩,⟨(R Z2239 u123 123),Z7133,(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z2946⟩,⟨⟨(R u15 Z721 15),(R (R Z4873 u14 14) u78 78),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u96 Z1638 96),Z6338,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2403,Z7275,Z2403,Z2403⟩,(R u64 Z3216 64)⟩,⟨⟨(R u4 Z989 4),Z5430,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1851 68),Z6606,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2505 u128 128),Z7510,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3543⟩⟩,⟨⟨⟨(R u23 (R u15 Z289 15) 23),Z3793,(R u23 (R u15 Z289 15) 23),(R u23 (R u15 Z289 15) 23)⟩,⟨Z1300,Z5836,Z1300,Z1300⟩,⟨Z2058,Z6978,Z2058,Z2058⟩,⟨(R u117 Z2749 117),Z7787,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R (R Z4796 u14 14) u78 78),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1470,Z6134,Z1470,Z1470⟩,⟨Z2287,Z7165,Z2287,Z2287⟩,(R u57 Z3000 57)⟩,⟨⟨(R u1 Z814 1),(R (R Z4891 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),Z6406,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u15 Z2421 15),Z7320,(R u15 Z2421 15),(R u15 Z2421 15)⟩,Z3317⟩,⟨⟨(R u53 (R u23 Z1039 23) 53),Z5508,(R u53 (R u23 Z1039 23) 53),(R u53 (R u23 Z1039 23) 53)⟩,⟨(R u117 Z1903 117),Z6682,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2599,Z7582,Z2599,Z2599⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3675,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1118,(R (R Z5694 u56 56) u120 120),Z1118,Z1118⟩,⟨Z1963,Z6871,Z1963,Z1963⟩,⟨(R Z2665 u123 123),Z7652,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u68 Z366 68),Z3860,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1341,Z5923,Z1341,Z1341⟩,⟨(R u42 Z2143 42),Z7027,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u53 (R u23 Z2819 23) 53),Z7837,(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4821 u14 14) u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1531,Z6214,Z1531,Z1531⟩,⟨Z2332,Z7199,Z2332,Z2332⟩,Z3098⟩,⟨⟨Z908,Z5165,Z908,Z908⟩,⟨(R Z1787 u3 3),Z6498,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u64 Z2460 64),Z7428,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3413⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3718,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u23 Z1154 23),Z5737,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1995,Z6915,Z1995,Z1995⟩,⟨(R Z2714 u120 120),Z7723,(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R u65 Z418 65),Z3885,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1389 u123 123),Z6018,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2214,Z7072,Z2214,Z2214⟩,(R u57 Z2928 57)⟩,⟨⟨(R u15 Z709 15),(R (R Z4851 u14 14) u78 78),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u23 Z1571 23),Z6298,(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨(R u42 Z2365 42),Z7246,(R u42 Z2365 42),(R u42 Z2365 42)⟩,(R u64 Z3171 64)⟩,⟨⟨(R Z967 u67 67),(R (R Z5369 u56 56) u120 120),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R u4 Z1822 4),Z6553,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2482,Z7474,Z2482,Z2482⟩,Z3488⟩⟩,⟨⟨⟨Z228,Z3756,Z228,Z228⟩,⟨(R u121 Z1271 121),Z5808,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2025,Z6940,Z2025,Z2025⟩,⟨(R u53 Z2736 53),Z7754,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R (R (R Z492 u66 66) u78 78) u106 106),(R (R Z4766 u14 14) u78 78),(R (R (R Z492 u66 66) u78 78) u106 106),(R (R (R Z492 u66 66) u78 78) u106 106)⟩,⟨Z1429,Z6082,Z1429,Z1429⟩,⟨(R u42 Z2243 42),Z7140,(R u42 Z2243 42),(R u42 Z2243 42)⟩,(R u57 (R u42 Z2952 42) 57)⟩,⟨⟨(R u15 Z725 15),(R (R Z4877 u14 14) u78 78),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u96 Z1646 96),Z6358,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u15 Z2408 15),Z7284,(R u15 Z2408 15),(R u15 Z2408 15)⟩,Z3257⟩,⟨⟨(R u68 Z1004 68),Z5478,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1859 68),Z6622,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7522,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3568⟩⟩,⟨⟨⟨(R (R Z329 u67 67) u79 79),Z3800,(R (R Z329 u67 67) u79 79),(R (R Z329 u67 67) u79 79)⟩,⟨Z1313,(R (R Z5843 u56 56) u120 120),Z1313,Z1313⟩,⟨Z2067,Z6989,Z2067,Z2067⟩,⟨Z2753,Z7792,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4801 u14 14) u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1476,Z6146,Z1476,Z1476⟩,⟨(R Z2292 u106 106),Z7177,(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u65 Z849 65),(R (R Z4895 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,Z6422,Z1712,Z1712⟩,⟨Z2432,Z7350,Z2432,Z2432⟩,Z3337⟩,⟨⟨(R Z1070 u87 87),(R (R Z5562 u56 56) u120 120),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u117 Z1911 117),Z6702,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2606,Z7595,Z2606,Z2606⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3684,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1124,(R (R Z5704 u56 56) u120 120),Z1124,Z1124⟩,⟨Z1968,Z6886,Z1968,Z1968⟩,⟨Z2680,Z7678,Z2680,Z2680⟩⟩,⟨⟨(R u68 Z373 68),Z3873,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1355,Z5966,Z1355,Z1355⟩,⟨(R u42 Z2154 42),Z7034,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u117 Z2843 117),Z7846,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z599,(R (R Z4825 u14 14) u78 78),Z599,Z599⟩,⟨(R u96 Z1539 96),Z6226,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2344,Z7206,Z2344,Z2344⟩,(R Z3102 u123 123)⟩,⟨⟨(R Z915 u66 66),(R (R Z5183 u56 56) u120 120),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R Z1791 u3 3),Z6518,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u64 Z2464 64),Z7441,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3724,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1219 96),(R (R Z5748 u56 56) u120 120),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2003,Z6921,Z2003,Z2003⟩,⟨(R Z2718 u120 120),Z7730,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R u65 Z427 65),Z3892,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1393 u123 123),Z6038,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2220,Z7096,Z2220,Z2220⟩,(R u121 Z2933 121)⟩,⟨⟨(R u15 Z713 15),(R (R Z4856 u14 14) u78 78),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u96 Z1583 96),Z6310,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2388,Z7253,Z2388,Z2388⟩,Z3183⟩,⟨⟨(R u4 Z973 4),(R (R Z5393 u56 56) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1831 4),Z6561,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2489,Z7480,Z2489,Z2489⟩,Z3496⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),Z3778,(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,⟨(R u121 Z1279 121),(R (R Z5819 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2029,Z6944,Z2029,Z2029⟩,⟨(R u117 Z2740 117),Z7763,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z4787 u14 14) u78 78),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1435,Z6102,Z1435,Z1435⟩,⟨Z2259,Z7149,Z2259,Z2259⟩,(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨(R u15 Z731 15),(R (R Z4881 u14 14) u78 78),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R u96 Z1656 96) u128 128),Z6370,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2413,Z7296,Z2413,Z2413⟩,(R Z3263 u123 123)⟩,⟨⟨(R u68 Z1012 68),Z5493,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1864 68),Z6642,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7553,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3577⟩⟩,⟨⟨⟨(R u4 Z335 4),Z3806,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1325,(R (R Z5849 u56 56) u120 120),Z1325,Z1325⟩,⟨(R Z2081 u120 120),Z7001,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u53 Z2761 53),Z7805,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4807 u14 14) u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1496,Z6162,Z1496,Z1496⟩,⟨Z2299,Z7183,Z2299,Z2299⟩,(R u57 Z3014 57)⟩,⟨⟨Z871,(R (R (R (R Z4900 u14 14) u56 56) u78 78) u120 120),Z871,Z871⟩,⟨Z1739,Z6442,Z1739,Z1739⟩,⟨Z2439,Z7366,Z2439,Z2439⟩,Z3352⟩,⟨⟨Z1091,(R (R Z5577 u56 56) u120 120),Z1091,Z1091⟩,⟨Z1919,Z6749,Z1919,Z1919⟩,⟨Z2611,Z7602,Z2611,Z2611⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u4 Z155 4),Z3691,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1128,Z5724,Z1128,Z1128⟩,⟨Z1973,Z6902,Z1973,Z1973⟩,⟨(R Z2692 u56 56),Z7695,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨Z384,Z3877,Z384,Z384⟩,⟨Z1367,Z5986,Z1367,Z1367⟩,⟨Z2189,Z7042,Z2189,Z2189⟩,(R u57 Z2916 57)⟩,⟨⟨Z645,(R (R Z4842 u14 14) u78 78),Z645,Z645⟩,⟨Z1553,Z6246,Z1553,Z1553⟩,⟨Z2348,Z7221,Z2348,Z2348⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u23 Z924 23),(R (R Z5323 u56 56) u120 120),(R u23 Z924 23),(R u23 Z924 23)⟩,⟨Z1805,Z6534,Z1805,Z1805⟩,⟨(R u64 Z2468 64),Z7449,(R u64 Z2468 64),(R u64 Z2468 64)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3730,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u57 Z1239 57),Z5795,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2010,Z6927,Z2010,Z2010⟩,⟨(R u53 Z2725 53),Z7737,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z436,(R (R Z4756 u14 14) u78 78),Z436,Z436⟩,⟨Z1418,Z6054,Z1418,Z1418⟩,⟨Z2230,Z7119,Z2230,Z2230⟩,(R u121 Z2942 121)⟩,⟨⟨(R u15 Z717 15),(R (R Z4869 u14 14) u78 78),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u96 Z1633 96),Z6326,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R Z2399 u78 78) u106 106),Z7261,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u4 Z982 4),(R (R Z5412 u56 56) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1837 4),Z6582,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2498,Z7492,Z2498,Z2498⟩,Z3506⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),Z3787,(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨Z1293,(R (R Z5828 u56 56) u120 120),Z1293,Z1293⟩,⟨Z2039,Z6965,Z2039,Z2039⟩,⟨(R u117 Z2744 117),Z7778,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z535,(R (R Z4792 u14 14) u78 78),Z535,Z535⟩,⟨Z1444,Z6122,Z1444,Z1444⟩,⟨Z2275,Z7159,Z2275,Z2275⟩,(R u121 Z2977 121)⟩,⟨⟨(R u96 Z803 96),(R (R Z4886 u14 14) u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1680,Z6386,Z1680,Z1680⟩,⟨(R u15 Z2417 15),Z7302,(R u15 Z2417 15),(R u15 Z2417 15)⟩,(R u64 Z3276 64)⟩,⟨⟨Z1023,(R (R Z5504 u56 56) u120 120),Z1023,Z1023⟩,⟨(R u53 Z1879 53),Z6662,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2581,Z7574,Z2581,Z2581⟩,Z3585⟩⟩,⟨⟨⟨(R u4 Z345 4),Z3830,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1330,(R (R Z5859 u56 56) u120 120),Z1330,Z1330⟩,⟨(R u57 (R u42 Z2089 42) 57),Z7005,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u117 Z2785 117),Z7813,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4811 u14 14) u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1500,Z6182,Z1500,Z1500⟩,⟨Z2318,Z7189,Z2318,Z2318⟩,(R u64 Z3069 64)⟩,⟨⟨(R Z888 u2 2),(R (R Z5084 u56 56) u120 120),(R Z888 u2 2),(R Z888 u2 2)⟩,⟨(R Z1761 u66 66),Z6462,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R Z2450 u79 79),Z7392,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3359⟩,⟨⟨Z1104,(R (R Z5659 u56 56) u120 120),Z1104,Z1104⟩,⟨Z1939,Z6803,Z1939,Z1939⟩,⟨Z2635,Z7619,Z2635,Z2635⟩,Z3641⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31559 ok31559)
