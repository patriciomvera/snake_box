import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s19845 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1117010363385823284) (lf 155659) (lf 155659)) (node (lf 12416589993) (lf 6936696424625011425292) (lf 12416589993) (lf 12416589993)) (lf 103971162662587912732344344) (lf 3473717)) (node (node (lf 95668115988614) (lf 16643981408) (lf 95668115988614) (lf 95668115988614)) (node (lf 97318457409704) (lf 6789149498030877360148) (lf 97318457409704) (lf 97318457409704)) (lf 13282196222757233557544) (lf 3219847)) (node (node (lf 32437673631771) (lf 1130491477466808342) (lf 32437673631771) (lf 32437673631771)) (node (lf 9224227824150619963546) (lf 8117414157129253093408) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 2023635) (lf 17046757502)) (node (node (lf 87421577519247) (lf 16845766704) (lf 87421577519247) (lf 87421577519247)) (lf 117661100425350) (lf 2089211) (lf 86867861684254))) (node (node (node (lf 303109) (lf 139650191573046) (lf 303109) (lf 303109)) (node (lf 1417261) (lf 108861046964236) (lf 1417261) (lf 1417261)) (lf 1126020867820175514) (lf 3309887)) (node (node (lf 14161207443) (lf 117654187327572) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 8117423157731438084116) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 811051) (lf 86870478536732)) (node (node (lf 981886983952621706) (lf 1022421579353014298) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 138551150198956) (lf 118758262374436) (lf 138551150198956) (lf 138551150198956)) (lf 7852564533) (lf 1144052852743716988)) (node (node (lf 10805821592) (lf 972880880249536572) (lf 10805821592) (lf 10805821592)) (lf 1663117) (lf 140204511707326) (lf 100067101294636))) (node (node (node (lf 335889) (lf 9298276008120105762874) (lf 335889) (lf 335889)) (node (lf 846773498580123788) (lf 6936696425724523053070) (lf 846773498580123788) (lf 846773498580123788)) (lf 6510321753) (lf 3424599)) (node (node (lf 118207768879251) (lf 1022398488668962828) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076626847213796245654) (lf 8117423158830949711894) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 8523735143) (lf 11678031918)) (node (node (lf 33537319477261) (lf 1022435873407041568) (lf 33537319477261) (lf 33537319477261)) (node (lf 11732696719070832541726) (lf 118759604551736) (lf 11732696719070832541726) (lf 11732696719070832541726)) (lf 17114800375) (lf 786460)) (node (node (lf 1026913085091496068) (lf 1022438076188426328) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 14698569923) (lf 3293449) (lf 102266258800686))) (node (node (node (lf 13624254603) (lf 16912449620) (lf 13624254603) (lf 13624254603)) (node (lf 131404458762415) (lf 5903651739295679725588) (lf 131404458762415) (lf 131404458762415)) (lf 1044961022799544484) (lf 3457383)) (node (node (lf 2214797333) (lf 1022405086275698708) (lf 2214797333) (lf 2214797333)) (node (lf 34638710399003) (lf 7010609509406131847194) (lf 34638710399003) (lf 34638710399003)) (lf 15973810352) (lf 1106004)) (node (node (lf 34636831121431) (lf 1044959919126413348) (lf 34636831121431) (lf 34636831121431)) (lf 9371806279240076607646) (lf 136905775456473) (lf 10603626526)) (node (node (lf 1384489) (lf 6789068428839538032652) (lf 1384489) (lf 1384489)) (lf 12618104419557713788998) (lf 3277089) (lf 12482723892)))) (node (node (node (node (lf 1204357) (lf 102266795671606) (lf 1204357) (lf 1204357)) (node (lf 3154485291) (lf 6789140486433576091660) (lf 3154485291) (lf 3154485291)) (lf 136354006220952) (lf 3424567)) (node (node (lf 3288473613) (lf 136354743648356) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 7010591491709087449108) (lf 3959873587) (lf 3959873587)) (lf 16712016101) (lf 3441021)) (node (node (lf 50031738707979) (lf 1022425977131155478) (lf 50031738707979) (lf 50031738707979)) (node (lf 33539064504365) (lf 108862389141536) (lf 33539064504365) (lf 33539064504365)) (lf 2056371) (lf 136348368306260)) (node (node (lf 720663361889681550) (lf 1022425979412856888) (lf 720663361889681550) (lf 720663361889681550)) (lf 4899528773) (lf 114852565098911132447113276) (lf 1134993975838146590))) (node (node (node (lf 1351813) (lf 117660227125306) (lf 1351813) (lf 1351813)) (node (lf 59926403915789) (lf 8117234003248553295886) (lf 59926403915789) (lf 59926403915789)) (lf 53332555817045) (lf 3260741)) (node (node (lf 46732801187861) (lf 139646433230932) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638441930791) (lf 5903651740395191353366) (lf 34638441930791) (lf 34638441930791)) (lf 2056431) (lf 1105948)) (node (node (lf 18143888236557) (lf 16845586458) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 8560118003799113007142) (lf 1564735) (lf 1564735)) (lf 16980549861) (lf 1144001175226662940)) (node (node (lf 11476967587) (lf 1044959920737026108) (lf 11476967587) (lf 11476967587)) (lf 120959836651660) (lf 8523817057) (lf 119858310889516))) (node (node (node (lf 1106053) (lf 786510) (lf 1106053) (lf 1106053)) (node (lf 34637904994343) (lf 87970459942926) (lf 34637904994343) (lf 34637904994343)) (lf 1859683) (lf 3391835)) (node (node (lf 118208171532435) (lf 1022420478901846028) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772813353) (lf 6493974574551758274586) (lf 31339772813353) (lf 31339772813353)) (lf 8523735087) (lf 1135002772669693998)) (node (node (lf 51129237020685) (lf 15235022880) (lf 51129237020685) (lf 51129237020685)) (node (lf 105015911243935) (lf 120958896275516) (lf 105015911243935) (lf 105015911243935)) (lf 17114783975) (lf 16912449564)) (node (node (lf 56628540203047) (lf 16846094424) (lf 56628540203047) (lf 56628540203047)) (lf 51133264076869) (lf 3326229) (lf 117659421818926))) (node (node (node (lf 11476885643) (lf 126458199326806) (lf 11476885643) (lf 11476885643)) (node (lf 7010555477762724118670) (lf 8117261028144852451348) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 108203214782563847118798886) (lf 3391851)) (node (node (lf 5973155865) (lf 828743701940862996) (lf 5973155865) (lf 5973155865)) (node (lf 94905178115550791936065562) (lf 104463939911706) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 974899) (lf 1106016)) (node (node (lf 34636696870927) (lf 1130506871703568422) (lf 34636696870927) (lf 34636696870927)) (lf 13624729795) (lf 1121531563521933528) (lf 9371765731446508404766)) (node (node (lf 7046766631) (lf 81373255860236) (lf 7046766631) (lf 7046766631)) (lf 1108004270019068102) (lf 3211559) (lf 14362001460)))) (node (node (node (node (lf 1204363) (lf 12214501430) (lf 1204363) (lf 1204363)) (node (lf 12550774955) (lf 8117360102938608271372) (lf 12550774955) (lf 12550774955)) (lf 12765696388745191374874) (lf 3309881)) (node (node (lf 1812127763) (lf 138553901154406) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 8560117993903508357140) (lf 12550824099) (lf 12550824099)) (lf 893027) (lf 3359103)) (node (node (lf 102815008776339) (lf 16845553686) (lf 102815008776339) (lf 102815008776339)) (node (lf 68723570860077) (lf 6789149506826970382372) (lf 68723570860077) (lf 68723570860077)) (lf 9224480056518695862450) (lf 1117010364392734806)) (node (node (lf 53328528793629) (lf 990893079735795768) (lf 53328528793629) (lf 53328528793629)) (lf 1663051) (lf 139104999932092) (lf 9371927861033094037534))) (node (node (node (lf 319495) (lf 126456320278586) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 6936651389728249266190) (lf 97318390292621) (lf 97318390292621)) (lf 51133398294557) (lf 3457359)) (node (node (lf 83572884127876) (lf 9298194958719975735382) (lf 83572884127876) (lf 83572884127876)) (node (lf 93696104730989123407855654) (lf 6936696430122569564182) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1859755) (lf 10604290078)) (node (node (lf 33537051025429) (lf 1022413883174158368) (lf 33537051025429) (lf 33537051025429)) (node (lf 34638576082975) (lf 8117414165925346115632) (lf 34638576082975) (lf 34638576082975)) (lf 8121147479) (lf 426012)) (node (node (lf 8338730055520019054755) (lf 1022438074846249028) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12322920480632667160590) (lf 3195139) (lf 136350985551916))) (node (node (node (lf 1384581) (lf 16912449614) (lf 1384581) (lf 1384581)) (node (lf 91277957943850287122169894) (lf 7010609502809062080526) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1892579) (lf 3539291)) (node (node (lf 7895918115861830975622) (lf 1130524462145044492) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11511308765289616048152) (lf 8117288053041151606810) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 1958063) (lf 12214902838)) (node (node (lf 85837127663781805736280076) (lf 1022413883442593828) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 140200551833775) (lf 118760007204926) (lf 140200551833775) (lf 140200551833775)) (lf 16577781943) (lf 138546787287068)) (node (node (lf 100617059360931) (lf 1044959922884509788) (lf 100617059360931) (lf 100617059360931)) (lf 102762974726248130400632900) (lf 3195163) (lf 126455514972206))) (node (node (node (lf 94567463469188) (lf 14630518874) (lf 94567463469188) (lf 94567463469188)) (node (lf 8781505959783715618958) (lf 6936696429023057936404) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 128108608413863) (lf 3359091)) (node (node (lf 14563877015) (lf 972858890016981012) (lf 14563877015) (lf 14563877015)) (node (lf 103916399648939) (lf 8117315077937450762272) (lf 103916399648939) (lf 103916399648939)) (lf 111830139851395718072385586) (lf 15436144742)) (node (node (lf 10551816850933027094542) (lf 1022435873809694758) (lf 10551816850933027094542) (lf 10551816850933027094542)) (lf 1613893) (lf 1121531562716496056) (lf 10603888670)) (node (node (lf 7046897705) (lf 6493947545257412608012) (lf 7046897705) (lf 7046897705)) (lf 1108004270018969750) (lf 3506479) (lf 15435874356)))) (node (node (node (node (lf 1597587) (lf 125356540198966) (lf 1597587) (lf 1597587)) (node (lf 11745452171) (lf 7010609501709550452748) (lf 11745452171) (lf 11745452171)) (lf 121510733439131) (lf 3473723)) (node (node (lf 12013707411) (lf 139654889193596) (lf 12013707411) (lf 12013707411)) (node (lf 33538930286613) (lf 103364025614356) (lf 33538930286613) (lf 33538930286613)) (lf 1007727) (lf 3506559)) (node (node (lf 120409073901723) (lf 1022408385213284378) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723570810909) (lf 7231952429390097743908) (lf 68723570810909) (lf 68723570810909)) (lf 8389566565) (lf 126452897726560)) (node (node (lf 10625756950164884619280) (lf 1044959920468590648) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 1663115) (lf 14093884496544902529086) (lf 9371981904228622581790))) (node (node (node (lf 1368199) (lf 1116994970222968890) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 5903651735997144842254) (lf 97318390243469) (lf 97318390243469)) (lf 68725987057693) (lf 3424597)) (node (node (lf 47832447049751) (lf 1144039658134208608) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802505339063) (lf 91269531746326) (lf 135802505339063) (lf 135802505339063)) (lf 1126030763894587562) (lf 981871589245796382)) (node (node (lf 51131384569883) (lf 1022424878290599968) (lf 51131384569883) (lf 51131384569883)) (node (lf 69823216672815) (lf 8117414170323392626744) (lf 69823216672815) (lf 69823216672815)) (lf 8523800631) (lf 639004)) (node (node (lf 88255274414894044227608580) (lf 1022438074980466758) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 6107619411) (lf 3383707) (lf 95663954493486))) (node (node (node (lf 1812062219) (lf 786516) (lf 1812062219) (lf 1812062219)) (node (lf 97318524510351) (lf 104463134605326) (lf 97318524510351) (lf 97318524510351)) (lf 57731139018789) (lf 3391845)) (node (node (lf 1253401) (lf 1022420479036063758) (lf 1253401) (lf 1253401)) (node (lf 136351858475176) (lf 6936804518712649908250) (lf 136351858475176) (lf 136351858475176)) (lf 1958121) (lf 1135009369605242938)) (node (node (lf 18144022454295) (lf 1022425978070679588) (lf 18144022454295) (lf 18144022454295)) (lf 1144019321196298414) (lf 8121032793) (lf 1144034160575987740)) (node (node (lf 8486285992611741450374) (lf 6936615359831718608908) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 102762974726248130400518164) (lf 3522845) (lf 1135002771931119662))) (node (node (node (lf 81604190059559036492267526) (lf 138553095848026) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1369121227708629008) (lf 7010501419716539875348) (lf 1369121227708629008) (lf 1369121227708629008)) (lf 9076870067985174806694) (lf 3506547)) (node (node (lf 12416458905) (lf 15234924564) (lf 12416458905) (lf 12416458905)) (node (lf 105015911211163) (lf 7010591498306157215776) (lf 105015911211163) (lf 105015911211163)) (lf 2007251) (lf 16912539772)) (node (node (lf 105014166282395) (lf 1022420481317765168) (lf 105014166282395) (lf 105014166282395)) (lf 125357547602052) (lf 1040507) (lf 126454441230366)) (node (node (lf 15637749927) (lf 8117261023746805940236) (lf 15637749927) (lf 15637749927)) (lf 66526426882133) (lf 3244337) (lf 139646433083444))))) (node (node (node (node (node (lf 548875) (lf 1144034160575987764) (lf 548875) (lf 548875)) (node (lf 15637815465) (lf 7010483400919983849484) (lf 15637815465) (lf 15637815465)) (lf 136903762043033) (lf 3506485)) (node (node (lf 2214731791) (lf 16912449632) (lf 2214731791) (lf 2214731791)) (node (lf 1466419) (lf 7010510426915794632724) (lf 1466419) (lf 1466419)) (lf 15638257893) (lf 3375485)) (node (node (lf 50029859676187) (lf 1022407285433204758) (lf 50029859676187) (lf 50029859676187)) (node (lf 9224218816401005428890) (lf 103364830920736) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 2023603) (lf 9060483150)) (node (node (lf 105014032031895) (lf 1022420481854636088) (lf 105014032031895) (lf 105014032031895)) (lf 126457193447558) (lf 2056411) (lf 1144001175227056158))) (node (node (node (lf 565253) (lf 9298194941127789690934) (lf 565253) (lf 565253)) (node (lf 24741897609229) (lf 8117540246923703418892) (lf 24741897609229) (lf 24741897609229)) (lf 9224362949183415074970) (lf 3350935)) (node (node (lf 12013756563) (lf 119853210615892) (lf 12013756563) (lf 12013756563)) (node (lf 93091568025196665124454420) (lf 104463537258516) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 614443) (lf 229381)) (node (node (lf 981886983751221386) (lf 972862188551864346) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 16912982202) (lf 8117360117232259432486) (lf 16912982202) (lf 16912982202)) (lf 7852433461) (lf 1144052852877934716)) (node (node (lf 1319064) (lf 1022438074309378108) (lf 1319064) (lf 1319064)) (lf 14832722061) (lf 1148555360443678910) (lf 102266124582956))) (node (node (node (lf 598033) (lf 688206) (lf 598033) (lf 598033)) (node (lf 846771849111306380) (lf 7010483402019495477262) (lf 846771849111306380) (lf 846771849111306380)) (lf 53332555800609) (lf 3539287)) (node (node (lf 100615985504407) (lf 1022401787203895308) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651826838) (lf 104463671476246) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7449927759) (lf 11678048302)) (node (node (lf 51129505521677) (lf 1130522264463933472) (lf 51129505521677) (lf 51129505521677)) (node (lf 105015911309487) (lf 120958627840056) (lf 105015911309487) (lf 105015911309487)) (lf 16712130791) (lf 15301640220)) (node (node (lf 1026915284114751620) (lf 14496325720) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 14698569875) (lf 3326217) (lf 9297996778346138517550))) (node (node (node (lf 10403045515) (lf 17046683732) (lf 10403045515) (lf 10403045515)) (node (lf 105015105904783) (lf 6789095454835348815892) (lf 105015105904783) (lf 105015105904783)) (lf 1099004218327990436) (lf 3539303)) (node (node (lf 3825410069) (lf 1130491477332590612) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558541550665770) (lf 8117414153830718210074) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 974965) (lf 14630821978)) (node (node (lf 34636831121423) (lf 1022413883576811558) (lf 34636831121423) (lf 34636831121423)) (lf 4765294659) (lf 136905641238745) (lf 86867861471262)) (node (node (lf 2751782949) (lf 6936642381429482881036) (lf 2751782949) (lf 2751782949)) (lf 12618104419557713788950) (lf 3326241) (lf 1144016568389681204)))) (node (node (node (node (lf 1335429) (lf 9297996782744185028662) (lf 1335429) (lf 1335429)) (node (lf 3959791659) (lf 8117306059743079727116) (lf 3959791659) (lf 3959791659)) (lf 16644776088) (lf 3522871)) (node (node (lf 3288604689) (lf 138553766936676) (lf 3288604689) (lf 3288604689)) (node (lf 12550856883) (lf 7969822183543728963604) (lf 12550856883) (lf 12550856883)) (lf 16712016041) (lf 3473789)) (node (node (lf 85231410240267290920763402) (lf 972859989528608790) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 33539064504349) (lf 8117540257918819696672) (lf 33539064504349) (lf 33539064504349)) (lf 1859795) (lf 117656804655190)) (node (node (lf 855771900802187414) (lf 972878681226281016) (lf 855771900802187414) (lf 855771900802187414)) (lf 7047028807) (lf 139104664395965) (lf 1144001175227105310))) (node (node (node (lf 1613957) (lf 119859250413626) (lf 1613957) (lf 1613957)) (node (lf 90673421238059478307651620) (lf 81373390077966) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 68725987057755) (lf 3342661)) (node (node (lf 83417800140907063963435012) (lf 1117018059967332436) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638441930775) (lf 7010456384819777716246) (lf 34638441930775) (lf 34638441930775)) (lf 1958091) (lf 8926167068)) (node (node (lf 33537319477275) (lf 1044959918455324698) (lf 33537319477275) (lf 33537319477275)) (node (lf 34638576148527) (lf 7010609516003201613862) (lf 34638576148527) (lf 34638576148527)) (lf 2023543) (lf 11543085084)) (node (node (lf 12013838499) (lf 1130531062436134972) (lf 12013838499) (lf 12013838499)) (lf 1504262753983479878) (lf 8389599329) (lf 11543511084))) (node (node (node (lf 1253511) (lf 15301640270) (lf 1253511) (lf 1253511)) (node (lf 26941189316623) (lf 8117315068041846112270) (lf 26941189316623) (lf 26941189316623)) (lf 827491) (lf 3440987)) (node (node (lf 118209782145171) (lf 1022421578413490188) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339772813337) (lf 6789122479731647971354) (lf 31339772813337) (lf 31339772813337)) (lf 7449731119) (lf 1089588)) (node (node (lf 51131384569877) (lf 16845635616) (lf 51131384569877) (lf 51131384569877)) (node (lf 140200551866543) (lf 7969876249829001691198) (lf 140200551866543) (lf 140200551866543)) (lf 17114783959) (lf 17046683676)) (node (node (lf 88858040197222780681601030) (lf 1044959922616074328) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 51133264076821) (lf 3162391) (lf 119858445107246))) (node (node (node (lf 13624369291) (lf 136353804124246) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959783715651750) (lf 84672327663636) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 108203214782563297027211302) (lf 3457387)) (node (node (lf 10268893333) (lf 1022418280415428628) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124557991190806554) (lf 120956614574106) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 811091) (lf 15301910628)) (node (node (lf 34636696838159) (lf 1022421580158320678) (lf 34636696838159) (lf 34636696838159)) (lf 14161600707) (lf 1121531563521933496) (lf 102265185058846)) (node (node (lf 3288670245) (lf 5903633720499123699724) (lf 3288670245) (lf 3288670245)) (lf 972895731106496662) (lf 3309863) (lf 14630469684)))) (node (node (node (node (lf 1335435) (lf 117659958689846) (lf 1335435) (lf 1335435)) (node (lf 11611234443) (lf 7010591487311040937996) (lf 11611234443) (lf 11611234443)) (lf 12765696388745191309338) (lf 3359035)) (node (node (lf 5570224147) (lf 139653412798566) (lf 5570224147) (lf 5570224147)) (node (lf 12550824083) (lf 7010609506107596963860) (lf 12550824083) (lf 12550824083)) (lf 893003) (lf 3383707)) (node (node (lf 120407194820755) (lf 1044959918186889238) (lf 120407194820755) (lf 120407194820755)) (node (lf 68723570860061) (lf 7010510435711887654948) (lf 68723570860061) (lf 68723570860061)) (lf 2007157) (lf 1135026961791287386)) (node (node (lf 10625473221738958618640) (lf 1022438074040942648) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 6107553867) (lf 1139548161054572732) (lf 1134993975838244894))) (node (node (node (lf 581639) (lf 136351925076026) (lf 581639) (lf 581639)) (node (lf 95119232770189) (lf 7010438366023221690382) (lf 95119232770189) (lf 95119232770189)) (lf 68725718605853) (lf 3490127)) (node (node (lf 10000416900) (lf 1135026961187078234) (lf 10000416900) (lf 10000416900)) (node (lf 93696104730988573316399126) (lf 7010483406417541988374) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 2056395) (lf 10604306462)) (node (node (lf 51129237069845) (lf 1022418281220735008) (lf 51129237069845) (lf 51129237069845)) (node (lf 69823216705583) (lf 8117423173124600873008) (lf 69823216705583) (lf 69823216705583)) (lf 8121147447) (lf 12214255644)) (node (node (lf 1351717) (lf 15235317828) (lf 1351717) (lf 1351717)) (lf 1728595) (lf 3416479) (lf 138550008840236))) (node (node (node (lf 1384601) (lf 17046683726) (lf 1384601) (lf 1384601)) (node (lf 91277957943849737030778894) (lf 8117414147233648443406) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1859779) (lf 3318163)) (node (node (lf 7896026202252887867526) (lf 15234859020) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 136901614297257) (lf 87971265249306) (lf 136901614297257) (lf 136901614297257)) (lf 17114718439) (lf 1135007170716205110)) (node (node (lf 85837127663780156267462668) (lf 1022418281489170468) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 140200551833759) (lf 120960775323736) (lf 140200551833759) (lf 140200551833759)) (lf 16577650871) (lf 117654187327516)) (node (node (lf 127005875298467) (lf 15571116136) (lf 127005875298467) (lf 127005875298467)) (lf 102762089264516544363790356) (lf 3375389) (lf 136351119769646))) (node (node (node (lf 1171471) (lf 125358956118106) (lf 1171471) (lf 1171471)) (node (lf 8781505959233624260750) (lf 7010483405318030360596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 131407143297191) (lf 3391859)) (node (node (lf 10805780629) (lf 1022435872601735188) (lf 10805780629) (lf 10805780629)) (node (lf 103916399648923) (lf 91270202834976) (lf 103916399648923) (lf 103916399648923)) (lf 2023669) (lf 16644087928)) (node (node (lf 10551816850382935736334) (lf 1022438072832983078) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 55531042054213) (lf 1121530463204868280) (lf 117658348077086)) (node (node (lf 11342766245) (lf 6789095450437302304780) (lf 11342766245) (lf 11342766245)) (lf 1108003719927611542) (lf 3522863) (lf 16643981364)))) (node (node (node (node (lf 1597603) (lf 126456051843126) (lf 1597603) (lf 1597603)) (node (lf 12550758563) (lf 8117414146134136815628) (lf 12550758563) (lf 12550758563)) (lf 121510733373595) (lf 3506491)) (node (node (lf 14161191059) (lf 6443139150) (lf 14161191059) (lf 14161191059)) (node (lf 31339638464533) (lf 8560136008302017871892) (lf 31339638464533) (lf 31339638464533)) (lf 909387) (lf 3539327)) (node (node (lf 837756402512576650) (lf 1022413882771505178) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 68723570745373) (lf 7969822192339821985828) (lf 68723570745373) (lf 68723570745373)) (lf 8389566549) (lf 1135033558861054054)) (node (node (lf 10805821592) (lf 1022421581634715708) (lf 10805821592) (lf 10805821592)) (lf 14698504387) (lf 140204511772910) (lf 95669054717996))) (node (node (node (lf 1630343) (lf 1135009369000886330) (lf 1630343) (lf 1630343)) (node (lf 103915728511117) (lf 7010456380421731205134) (lf 103915728511117) (lf 103915728511117)) (lf 68725718556701) (lf 3490133)) (node (node (lf 84022336846697872777953286) (lf 1144040757645852768) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7010591510958326464662) (lf 101165136543766) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 8389501029) (lf 11543814188)) (node (node (lf 18143888187405) (lf 1130511269347491872) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823216672799) (lf 103366441533496) (lf 69823216672799) (lf 69823216672799)) (lf 7986798679) (lf 688156)) (node (node (lf 125905692565667) (lf 15235334214) (lf 125905692565667) (lf 125905692565667)) (lf 14698602707) (lf 3178761) (lf 1116988373152989230))) (node (node (node (lf 9597722763) (lf 15301640276) (lf 9597722763) (lf 9597722763)) (node (lf 105015240155303) (lf 8117540248023215046670) (lf 105015240155303) (lf 105015240155303)) (lf 107598678076773038304280612) (lf 3457381)) (node (node (lf 2214797335) (lf 972855591482097678) (lf 2214797335) (lf 2214797335)) (node (lf 136351858475160) (lf 7010591495007622332442) (lf 136351858475160) (lf 136351858475160)) (lf 16040927409) (lf 1135009369739460666)) (node (node (lf 18144022454287) (lf 1022435873675477028) (lf 18144022454287) (lf 18144022454287)) (lf 1144019321196298398) (lf 8121032761) (lf 138546787385372)) (node (node (lf 8486322021408760414342) (lf 8117206980551277395980) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1761367) (lf 3490079) (lf 95663954755630))) (node (node (node (lf 783713206178758790) (lf 139652607492186) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11879702701) (lf 7231862348601457147924) (lf 11879702701) (lf 11879702701)) (lf 1908841) (lf 3252619)) (node (node (lf 14563942553) (lf 16845537300) (lf 14563942553) (lf 14563942553)) (node (lf 102816351084699) (lf 8117396142730743578656) (lf 102816351084699) (lf 102816351084699)) (lf 2007219) (lf 17046683653)) (node (node (lf 88521357582479) (lf 1022435874480783408) (lf 88521357582479) (lf 88521357582479)) (lf 1630279) (lf 1007707) (lf 136350046027806)) (node (node (lf 11879653541) (lf 84671790792716) (lf 11879653541) (lf 11879653541)) (lf 48934106603545) (lf 3309873) (lf 117653516222516))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 139646433230900) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637881001) (lf 8117288045344570212364) (lf 15637881001) (lf 15637881001)) (lf 16644776150) (lf 3359031)) (node (node (lf 3288473615) (lf 17046683744) (lf 3288473615) (lf 3288473615)) (node (lf 3691421747) (lf 6936768486617095995412) (lf 3691421747) (lf 3691421747)) (lf 16712016103) (lf 3391869)) (node (node (lf 50031738724379) (lf 1022408384944848918) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227823600260169882) (lf 8117423164328507850784) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 2056419) (lf 138547391594574)) (node (node (lf 105014032031887) (lf 1022421581366280248) (lf 105014032031887) (lf 105014032031887)) (lf 1035945575395639430) (lf 2056379) (lf 981871586225848350))) (node (node (node (lf 1155205) (lf 12482887738) (lf 1155205) (lf 1155205)) (node (lf 26941055082509) (lf 120955675049996) (lf 26941055082509) (lf 26941055082509)) (lf 1126020317460381850) (lf 3547567)) (node (node (lf 14161240211) (lf 126450683084884) (lf 14161240211) (lf 14161240211)) (node (lf 93091568025198314593222676) (lf 108861583835156) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 109412288176133264657432618) (lf 1089564)) (node (node (lf 8043618172539877081226) (lf 1022438072027676698) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 138551150198956) (lf 7010591501604692099110) (lf 138551150198956) (lf 138551150198956)) (lf 16980582645) (lf 10603446300)) (node (node (lf 2617548835) (lf 15235252284) (lf 2617548835) (lf 2617548835)) (lf 1810629) (lf 8523849849) (lf 11543363628))) (node (node (node (lf 598057) (lf 14362001486) (lf 598057) (lf 598057)) (node (lf 846773498580074636) (lf 7969714093854136991758) (lf 846773498580074636) (lf 846773498580074636)) (lf 6510321697) (lf 3277145)) (node (node (lf 118208171548823) (lf 1022405085738827788) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653868811560468630) (lf 120956346138646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7449927727) (lf 95666437881902)) (node (node (lf 51131384602653) (lf 1022438072430329888) (lf 51131384602653) (lf 51131384602653)) (node (lf 105015911309471) (lf 8117423179721670639676) (lf 105015911309471) (lf 105015911309471)) (lf 16712130775) (lf 15435874332)) (node (node (lf 1026915284316102788) (lf 15235481688) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 981902380672499858) (lf 3162383) (lf 11677581358))) (node (node (node (lf 11476787339) (lf 119861129461846) (lf 11476787339) (lf 11476787339)) (node (lf 105015105872015) (lf 6936669407425293664276) (lf 105015105872015) (lf 105015105872015)) (lf 1892455) (lf 3309929)) (node (node (lf 3825475609) (lf 1022407285298987028) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124558541550665754) (lf 103364428267546) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 958547) (lf 14630838362)) (node (node (lf 17044242358287) (lf 1022418281623388198) (lf 17044242358287) (lf 17044242358287)) (lf 13356277955) (lf 136905641107641) (lf 1144001175226843166)) (node (node (lf 3288670247) (lf 7010429357724455305228) (lf 3288670247) (lf 3288670247)) (lf 119311441748119) (lf 3195173) (lf 639028)))) (node (node (node (node (lf 1138823) (lf 9371783759039157452854) (lf 1138823) (lf 1138823)) (node (lf 3959808043) (lf 8117315066942334484492) (lf 3959808043) (lf 3959808043)) (lf 1794139) (lf 3227961)) (node (node (lf 1204243) (lf 139653278580836) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 8117396136133673811988) (lf 12282388643) (lf 12282388643)) (lf 1117020816129425576) (lf 3506557)) (node (node (lf 85232590957989897477251090) (lf 1022438071759241238) (lf 85232590957989897477251090) (lf 85232590957989897477251090)) (node (lf 68723570860085) (lf 118757993938976) (lf 68723570860085) (lf 68723570860085)) (lf 1859763) (lf 1026938371845161046)) (node (node (lf 855771900802187406) (lf 1022435875017654328) (lf 855771900802187406) (lf 855771900802187406)) (lf 5973286981) (lf 139105000128732) (lf 981871586628550686))) (node (node (node (lf 122887) (lf 12483035194) (lf 122887) (lf 122887)) (node (lf 90673421238057828838834188) (lf 5682272792713718054926) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 53332555816989) (lf 3408207)) (node (node (lf 83418980732527781374738436) (lf 1035945568885276758) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 31339772698647) (lf 8117261029244364079126) (lf 31339772698647) (lf 31339772698647)) (lf 1958059) (lf 8926265372)) (node (node (lf 51129505521691) (lf 1022407286104293408) (lf 51129505521691) (lf 51129505521691)) (node (lf 34638576148511) (lf 8117423167627042734118) (lf 34638576148511) (lf 34638576148511)) (lf 8523817079) (lf 94563637493788)) (node (node (lf 11476983971) (lf 972881979761164350) (lf 11476983971) (lf 11476983971)) (lf 1504262753983479822) (lf 211114689265784) (lf 125355869110316))) (node (node (node (lf 1384583) (lf 15435874382) (lf 1384583) (lf 1384583)) (node (lf 34637904994319) (lf 8117360104038119899150) (lf 34637904994319) (lf 34637904994319)) (lf 843875) (lf 3473755)) (node (node (lf 118209782210711) (lf 1022435872064864268) (lf 118209782210711) (lf 118209782210711)) (node (lf 66524279136309) (lf 6936696432321592819738) (lf 66524279136309) (lf 66524279136309)) (lf 1958119) (lf 1105972)) (node (node (lf 51131384569869) (lf 1044959918857977888) (lf 51131384569869) (lf 51131384569869)) (node (lf 140200551866527) (lf 8117450202418946539582) (lf 140200551866527) (lf 140200551866527)) (lf 17114783927) (lf 139646433083420)) (node (node (lf 88859811084653856798556166) (lf 15235514460) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 48933972254741) (lf 3211543) (lf 11677728814))) (node (node (node (lf 1155085) (lf 138552827412566) (lf 1155085) (lf 1155085)) (node (lf 8781442908838841073806) (lf 6051252713483388846100) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 131407277777095) (lf 3285391)) (node (node (lf 10805780631) (lf 1022420479438716948) (lf 10805780631) (lf 10805780631)) (node (lf 105016045559987) (lf 8117306070738196004896) (lf 105016045559987) (lf 105016045559987)) (lf 811059) (lf 15301927012)) (node (node (lf 10551816850933027127318) (lf 1130507971215212582) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 14161633475) (lf 1121531563521802424) (lf 9371783745845017919518)) (node (node (lf 3825541157) (lf 8117243009348296425484) (lf 3825541157) (lf 3825541157)) (lf 1108004270019068054) (lf 3457325) (lf 786484)))) (node (node (node (node (lf 1597579) (lf 119858981978166) (lf 1597579) (lf 1597579)) (node (lf 11745452195) (lf 8117396131735627300876) (lf 11745452195) (lf 11745452195)) (lf 104576584816600607743361050) (lf 3391803)) (node (node (lf 10134659219) (lf 138555109113976) (lf 10134659219) (lf 10134659219)) (node (lf 837769598262853778) (lf 7969840197942238478356) (lf 837769598262853778) (lf 837769598262853778)) (lf 892971) (lf 3408255)) (node (node (lf 102815008776331) (lf 1022405086678351898) (lf 102815008776331) (lf 102815008776331)) (node (lf 33538661785629) (lf 6936804524210208047140) (lf 33538661785629) (lf 33538661785629)) (lf 8121131093) (lf 125353251864672)) (node (node (lf 10625756950164884652056) (lf 990893081346408504) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 1663171) (lf 2089087) (lf 9371972897029367824414))) (node (node (node (lf 1171591) (lf 138550948364346) (lf 1171591) (lf 1171591)) (node (lf 103915460059277) (lf 8117243010447808053262) (lf 103915460059277) (lf 103915460059277)) (lf 68725987057749) (lf 3375445)) (node (node (lf 10201768068) (lf 8486529214475047567450) (lf 10201768068) (lf 10201768068)) (node (lf 105015777091763) (lf 8117288050842128351254) (lf 105015777091763) (lf 105015777091763)) (lf 2056363) (lf 86870478929950)) (node (node (lf 33537051025421) (lf 1022420480244023328) (lf 33537051025421) (lf 33537051025421)) (node (lf 69823216705567) (lf 7010609525898806263864) (lf 69823216705567) (lf 69823216705567)) (lf 8523800679) (lf 1116992771199516700)) (node (node (lf 55528894341157) (lf 16845930564) (lf 55528894341157) (lf 55528894341157)) (lf 5839167571) (lf 3514795) (lf 139649520484396))) (node (node (node (lf 92369178378372) (lf 14362001492) (lf 92369178378372) (lf 92369178378372)) (node (lf 97318524510375) (lf 103363622961166) (lf 97318524510375) (lf 97318524510375)) (lf 1859747) (lf 3514795)) (node (node (lf 7896026205551489900678) (lf 1044959917515800588) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 136901614297241) (lf 6936768489915630878746) (lf 136901614297241) (lf 136901614297241)) (lf 16040911023) (lf 12483338298)) (node (node (lf 85837127663781805736230924) (lf 1022420480512458788) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 140200551768223) (lf 2039929) (lf 1135024762163740700)) (node (node (lf 127005875364007) (lf 5460875833932270125068) (lf 127005875364007) (lf 127005875364007)) (lf 102762974726248130400632852) (lf 3391773) (lf 138550143057966))) (node (node (node (lf 25840603766799) (lf 126458467762266) (lf 25840603766799) (lf 25840603766799)) (node (lf 1450033) (lf 8117288049742616723476) (lf 1450033) (lf 1450033)) (lf 9076870068535266394310) (lf 3424627)) (node (node (lf 12416393365) (lf 990873288526495764) (lf 12416393365) (lf 12416393365)) (node (lf 103916399583387) (lf 8117360113933724549152) (lf 103916399583387) (lf 103916399583387)) (lf 2056437) (lf 16644104312)) (node (node (lf 88521357615255) (lf 15235072038) (lf 88521357615255) (lf 88521357615255)) (lf 11953868501719538221060) (lf 2056315) (lf 119857371365406)) (node (node (lf 11879653543) (lf 6936669403027247153164) (lf 11879653543) (lf 11879653543)) (lf 1777753) (lf 3178801) (lf 16912449588)))) (node (node (node (node (lf 7158066364012550996100) (lf 136351656640566) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758539) (lf 103363488743436) (lf 12550758539) (lf 12550758539)) (lf 1126020867820241098) (lf 3522875)) (node (node (lf 10403111059) (lf 139646433230926) (lf 10403111059) (lf 10403111059)) (node (lf 33538661720085) (lf 7231979442191768993812) (lf 33538661720085) (lf 33538661720085)) (lf 909355) (lf 3178881)) (node (node (lf 981871590588432522) (lf 1022418280818081818) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 139100906021037) (lf 7010609514903689986084) (lf 139100906021037) (lf 139100906021037)) (lf 8389566517) (lf 1135033558995271782)) (node (node (lf 10805821592) (lf 1022425979681292348) (lf 10805821592) (lf 10805821592)) (lf 14698504331) (lf 1148555360443678910) (lf 11543150636))) (node (node (node (lf 139271) (lf 102261024522298) (lf 139271) (lf 139271)) (node (lf 846773498580123812) (lf 8117261024846317568014) (lf 846773498580123812) (lf 846773498580123812)) (lf 16980353243) (lf 3359063)) (node (node (lf 84023517438318590189256710) (lf 1144052852273938528) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651925158) (lf 7010609507207108591638) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7315693613) (lf 11543830572)) (node (node (lf 33537319477269) (lf 1022425977802244128) (lf 33537319477269) (lf 33537319477269)) (node (lf 69823216607263) (lf 8560136028093227171896) (lf 69823216607263) (lf 69823216607263)) (lf 7986798647) (lf 14362001436)) (node (node (lf 774711505958748292) (lf 16845946950) (lf 774711505958748292) (lf 774711505958748292)) (lf 14430134467) (lf 3227913) (lf 100067235512366))) (node (node (node (lf 10403029131) (lf 15435874388) (lf 10403029131) (lf 10403029131)) (node (lf 97318524477583) (lf 120955809267726) (lf 97318524477583) (lf 97318524477583)) (lf 1099005867797004484) (lf 3408231)) (node (node (lf 3825410071) (lf 15234875406) (lf 3825410071) (lf 3825410071)) (node (lf 136351858360472) (lf 8117396139432208695322) (lf 136351858360472) (lf 136351858360472)) (lf 1958065) (lf 1089614)) (node (node (lf 34636831121435) (lf 1022438072698765348) (lf 34636831121435) (lf 34636831121435)) (lf 1144019321196232862) (lf 8120901689) (lf 1135033558256893980)) (node (node (lf 8486322024707362447494) (lf 5682263784414951669772) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 48934106488855) (lf 3522847) (lf 12214255668))) (node (node (node (lf 86871016292486) (lf 15301640288) (lf 86871016292486) (lf 86871016292486)) (node (lf 11879702697) (lf 7969732111551181389844) (lf 11879702697) (lf 11879702697)) (lf 66527500755045) (lf 3449251)) (node (node (lf 14564139161) (lf 1044959918052671508) (lf 14564139161) (lf 14564139161)) (node (lf 9224227824150620029098) (lf 101165807632416) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 2056439) (lf 17046741118)) (node (node (lf 105014166282391) (lf 1022438073504071728) (lf 105014166282391) (lf 105014166282391)) (lf 56630687948871) (lf 1007675) (lf 138549069316126)) (node (node (lf 12416524453) (lf 6493974566855176880140) (lf 12416524453) (lf 12416524453)) (lf 66526963769431) (lf 3375413) (lf 6443139124))))) (node (node (node (node (node (lf 1138821) (lf 1144040757645852724) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 87970325725196) (lf 1400875) (lf 1400875)) (lf 14564376728) (lf 3408183)) (node (node (lf 2214731789) (lf 126459138850916) (lf 2214731789) (lf 2214731789)) (node (lf 3959857203) (lf 6936804515414115024916) (lf 3959857203) (lf 3959857203)) (lf 15638257833) (lf 3416479)) (node (node (lf 50031738740763) (lf 1022420479572934678) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548349) (lf 104464342564896) (lf 1548349) (lf 1548349)) (lf 2056403) (lf 8926265428)) (node (node (lf 105014031999119) (lf 1022424879901212728) (lf 105014031999119) (lf 105014031999119)) (lf 126458200121478) (lf 2072701) (lf 86867861733406))) (node (node (node (lf 1220741) (lf 12482936890) (lf 1220741) (lf 1220741)) (node (lf 33538124849165) (lf 5903624714399380570126) (lf 33538124849165) (lf 33538124849165)) (lf 1810525) (lf 3195205)) (node (node (lf 7748434236364146507923) (lf 138546787385428) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 120956211920916) (lf 1499191) (lf 1499191)) (lf 1958115) (lf 229383)) (node (node (lf 18143888236565) (lf 15234973722) (lf 18143888236565) (lf 18143888236565)) (node (lf 16912982188) (lf 7231952430489609371686) (lf 16912982188) (lf 16912982188)) (lf 16712114405) (lf 86867861291036)) (node (node (lf 11208532131) (lf 16845865020) (lf 11208532131) (lf 11208532131)) (lf 1810573) (lf 8523849825) (lf 11543412780))) (node (node (node (lf 79791760605869320014184452) (lf 14630469710) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1433647) (lf 8117288046444081840142) (lf 1433647) (lf 1433647)) (lf 6510288929) (lf 3359067)) (node (node (lf 118209782161559) (lf 1022418279878557708) (lf 118209782161559) (lf 118209782161559)) (node (lf 1515577) (lf 6051252716781923729434) (lf 1515577) (lf 1515577)) (lf 8523735119) (lf 1135002772535476270)) (node (node (lf 33537050976269) (lf 1130524463487221792) (lf 33537050976269) (lf 33537050976269)) (node (lf 140200551866551) (lf 108864268189756) (lf 140200551866551) (lf 140200551866551)) (lf 16712130743) (lf 16643981340)) (node (node (lf 1368103) (lf 14496522328) (lf 1368103) (lf 1368103)) (lf 46734814781461) (lf 3277077) (lf 11677630510))) (node (node (node (lf 13624270987) (lf 14362083414) (lf 13624270987) (lf 13624270987)) (node (lf 131404458745999) (lf 7010456383720266088468) (lf 131404458745999) (lf 131404458745999)) (lf 57731273252903) (lf 3359083)) (node (node (lf 5972959257) (lf 1022408384810631188) (lf 5972959257) (lf 5972959257)) (node (lf 94905178124558541550600218) (lf 8117423161029972967450) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 974931) (lf 1089632)) (node (node (lf 34636696870935) (lf 1022420480646676518) (lf 34636696870935) (lf 34636696870935)) (lf 14161584323) (lf 136904835801273) (lf 100066161770526)) (node (node (lf 3825541159) (lf 8117234002149041668108) (lf 3825541159) (lf 3825541159)) (lf 135804250415255) (lf 3260709) (lf 688180)))) (node (node (node (node (lf 1204359) (lf 12214452278) (lf 1204359) (lf 1204359)) (node (lf 11745468587) (lf 6936768482219049484300) (lf 11745468587) (lf 11745468587)) (lf 12765696388745191374922) (lf 3277113)) (node (node (lf 1543675923) (lf 136354877866086) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 101165002326036) (lf 12282388627) (lf 12282388627)) (lf 909421) (lf 3539325)) (node (node (lf 85232590957989897477251082) (lf 15234940950) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 33539064438813) (lf 120957017227296) (lf 33539064438813) (lf 33539064438813)) (lf 1728691) (lf 1035945571099918422)) (node (node (lf 855771900802154638) (lf 972878682836893752) (lf 855771900802154638) (lf 855771900802154638)) (lf 7047028805) (lf 139105000128700) (lf 9298140884738121613342))) (node (node (node (lf 188423) (lf 125356808634426) (lf 188423) (lf 188423)) (node (lf 103915728511147) (lf 5903633721598635327502) (lf 103915728511147) (lf 103915728511147)) (lf 68725718605909) (lf 3440975)) (node (node (lf 83572884127876) (lf 1144031961552781398) (lf 83572884127876) (lf 83572884127876)) (node (lf 34638307581975) (lf 84672461881366) (lf 34638307581975) (lf 34638307581975)) (lf 1859787) (lf 86870478716958)) (node (node (lf 15944730714125) (lf 1022408385615937568) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216705591) (lf 118758396592166) (lf 69823216705591) (lf 69823216705591)) (lf 8121147495) (lf 11677319196)) (node (node (lf 12013887651) (lf 1022435875822960708) (lf 12013887651) (lf 12013887651)) (lf 1504262753983447054) (lf 211114555015264) (lf 126455380754476))) (node (node (node (lf 1253509) (lf 16643981390) (lf 1253509) (lf 1253509)) (node (lf 34637770711055) (lf 101164599672846) (lf 34637770711055) (lf 34637770711055)) (lf 1876195) (lf 3490139)) (node (node (lf 6715326495144419672198) (lf 1022438071088152588) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11511308765289750265880) (lf 7010483408616565243930) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 2089199) (lf 8926265396)) (node (node (lf 85837127663781805736280084) (lf 1022408385884373028) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105015642808479) (lf 8117540274411494113342) (lf 105015642808479) (lf 105015642808479)) (lf 16577781975) (lf 6443139100)) (node (node (lf 127005875314855) (lf 16846127196) (lf 127005875314855) (lf 127005875314855)) (lf 51132995510293) (lf 3293463) (lf 125356003328046))) (node (node (node (lf 24740957921293) (lf 139652339056726) (lf 24740957921293) (lf 24740957921293)) (node (lf 8781505959783715651726) (lf 6789122476433113088020) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 131407277777063) (lf 3482023)) (node (node (lf 12416393367) (lf 1022421578950361108) (lf 12416393367) (lf 12416393367)) (node (lf 105016045559963) (lf 90170691190816) (lf 105016045559963) (lf 105016045559963)) (lf 679987) (lf 15436128358)) (node (node (lf 10551816850933027127310) (lf 1022425978204897318) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 8338874188302428700867) (lf 9187586568371679461560) (lf 10603839518)) (node (node (lf 3825606697) (lf 5903651734897633214476) (lf 3825606697) (lf 3825606697)) (lf 9076770979996205891734) (lf 3457327) (lf 15301640244)))) (node (node (node (node (lf 1335443) (lf 12214599734) (lf 1335443) (lf 1335443)) (node (lf 12550791339) (lf 101164465455116) (lf 12550791339) (lf 12550791339)) (lf 12765696388194831515674) (lf 3440955)) (node (node (lf 10403094675) (lf 139654620758136) (lf 10403094675) (lf 10403094675)) (node (lf 33538930286629) (lf 8117414150532183326740) (lf 33538930286629) (lf 33538930286629)) (lf 909411) (lf 3441023)) (node (node (lf 120407194820747) (lf 1022407285701640218) (lf 120407194820747) (lf 120407194820747)) (node (lf 68723570810925) (lf 7010591500505180471332) (lf 68723570810925) (lf 68723570810925)) (lf 8121131061) (lf 125353386082400)) (node (node (lf 10625756950164884652048) (lf 16845832248) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 1794251) (lf 8523800639) (lf 9298194927933650157598))) (node (node (node (lf 1237127) (lf 139650460008506) (lf 1237127) (lf 1237127)) (node (lf 103915728511141) (lf 82472901722126) (lf 103915728511141) (lf 103915728511141)) (lf 53332555767837) (lf 3391829)) (node (node (lf 1237015) (lf 9372081016405773746266) (lf 1237015) (lf 1237015)) (node (lf 105015777091735) (lf 87970996813846) (lf 105015777091735) (lf 105015777091735)) (lf 1663147) (lf 86870478979102)) (node (node (lf 51129237069837) (lf 1022421579755667488) (lf 51129237069837) (lf 51129237069837)) (node (lf 34638307647519) (lf 7231970454783723536440) (lf 34638307647519) (lf 34638307647519)) (lf 8523800663) (lf 12482723868)) (node (node (lf 88255274414891845003001860) (lf 1022435875957178438) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 6107603027) (lf 3547567) (lf 11677368366))) (node (node (node (lf 1006739467) (lf 14630469716) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155307) (lf 8117423154432903200782) (lf 105015240155307) (lf 105015240155307)) (lf 1876069) (lf 3375461)) (node (node (lf 7896026205551422750854) (lf 1022401787338113038) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717040758936) (lf 8117360110635189665818) (lf 101717040758936) (lf 101717040758936)) (lf 17114718383) (lf 12483354682)) (node (node (lf 1302559) (lf 1022421580024102948) (lf 1302559) (lf 1302559)) (lf 860289795624386718) (lf 66528440164409) (lf 119853210615836)) (node (node (lf 6715398561535624495238) (lf 5903597691702104670220) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 102762974726246480931749908) (lf 3490077) (lf 139649654702126))) (node (node (node (lf 43433863667727) (lf 136354072559706) (lf 43433863667727) (lf 43433863667727)) (node (lf 1369121227842846736) (lf 87970862596116) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 9076870068535266394278) (lf 3473779)) (node (node (lf 14563877013) (lf 1022438071625023508) (lf 14563877013) (lf 14563877013)) (node (lf 105015911276699) (lf 6936804522011184791584) (lf 105015911276699) (lf 105015911276699)) (lf 2007267) (lf 16912523388)) (node (node (lf 88521357615247) (lf 1022418282294476848) (lf 88521357615247) (lf 88521357615247)) (lf 15369543875) (lf 1024123) (lf 10603986974)) (node (node (lf 12416524455) (lf 7010456379322219577356) (lf 12416524455) (lf 12416524455)) (lf 53332287348821) (lf 3211569) (lf 17046683700)))) (node (node (node (node (lf 172037) (lf 138550679928886) (lf 172037) (lf 172037)) (node (lf 6862972516324592599178) (lf 8117423153333391573004) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1126020867820241050) (lf 3162431)) (node (node (lf 12013723795) (lf 1135033558256894030) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337380) (lf 7969849205141493235732) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 811083) (lf 3342721)) (node (node (lf 981886983952621714) (lf 1022420479841370138) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12685099180) (lf 103365099356196) (lf 12685099180) (lf 12685099180)) (lf 7852564565) (lf 1144040758250029158)) (node (node (lf 1319070) (lf 1130512370738184252) (lf 1319070) (lf 1319070)) (lf 1810635) (lf 140204511772862) (lf 1144008871808237612))) (node (node (node (lf 204817) (lf 9371927876426256826426) (lf 204817) (lf 204817)) (node (lf 792728653582860428) (lf 84671925010446) (lf 792728653582860428) (lf 792728653582860428)) (lf 16913244378) (lf 3408215)) (node (node (lf 84023517546404981246148614) (lf 9372063007504822370404) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925142) (lf 103364159832086) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8389500973) (lf 1135001673023848492)) (node (node (lf 51129505521685) (lf 1130512368859136032) (lf 51129505521685) (lf 51129505521685)) (node (lf 11732412989545260630046) (lf 104465953177656) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 7986667575) (lf 14630469660)) (node (node (lf 8412490009117514285188) (lf 990910671921840216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14430134419) (lf 3260681) (lf 819750796135940142))) (node (node (node (lf 11476770955) (lf 16643981396) (lf 11476770955) (lf 11476770955)) (node (lf 105015240155279) (lf 5903633724897170210836) (lf 105015240155279) (lf 105015240155279)) (lf 1099005867797004452) (lf 3424615)) (node (node (lf 5972893719) (lf 1022401787740766228) (lf 5972893719) (lf 5972893719)) (node (lf 1531963) (lf 101165404979226) (lf 1531963) (lf 1531963)) (lf 1908913) (lf 1089620)) (node (node (lf 18144022421519) (lf 15235055652) (lf 18144022421519) (lf 18144022421519)) (lf 1144019320927797406) (lf 66527500640313) (lf 95668115193886)) (node (node (lf 8486322024707295297670) (lf 5903624713299868942348) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 47834326425623) (lf 3178785) (lf 1144014369366392884))) (node (node (node (lf 95667109314694) (lf 15435874400) (lf 95667109314694) (lf 95667109314694)) (node (lf 11879686313) (lf 90169885884436) (lf 11879686313) (lf 11879686313)) (lf 57731273498697) (lf 3187075)) (node (node (lf 1269787) (lf 1022401787874983958) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 7010609512704666730528) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 2023651) (lf 17046683655)) (node (node (lf 105014166282383) (lf 15235153968) (lf 105014166282383) (lf 105014166282383)) (lf 127008023044291) (lf 2072827) (lf 139648580960286)) (node (node (lf 15637749925) (lf 6789122472035066576908) (lf 15637749925) (lf 15637749925)) (lf 66526963769429) (lf 3424565) (lf 136347495596084))))))
set_option maxRecDepth 524288 in
private def p19845 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ca422c8b2689d7133423b44b58a8e15aa22ec44f08b912ce14582bc88bb149c244845c895313d4012802900561414242847b105e160c2c08575096a12cc254858509be08fc1d4842712d2112c38987210db21c6c35f8705041614d426084bd072613ac343862d0cba1a541d684690b3201cc12781c704da1b1a36dc66f0cb519ee07882c08ce70cec40445f98ebe0ccc3b545cb81de015212dc25b03b116f633f85ca8a131a1c33984f089eb20bc28485050b7a137c242848b0bf212d4254867b09fa13d42b6845700aa2e9407c80ef11c6250c36d8379074a251c1e5844106ca24044a1850709fa0fbc49f83dd11411b6e471894312760f342c088630d93169c42c45f989fa13d42de856d09be146425d84850916112c2fc467b806a00e4136899f0de117e62c185810aea12d425485850cf600d401c85f904da267a33dc05505aa1b2433d85a71126208443187f710f620dc29e8289061a0edc2788589174e19c233dc859110a21fc41688710fda205c29a83b7050e0c341978b7c8b7b159c26f8485091616f22fcc71f0b4e1c622dec50709fa16f401b803b00960fcc20345bd8aaa015406c840301f603c407b83870b06265c4c0894b122223ec4de81ef011600bc00f86c9139e0e944da83890b7e011c15382ad0b7a19ec2fc82ab12da091c13b46c9888a21c421788588a131414242848b08f620bc2c085750a1213f425a84a909ea2ffc4d3856d0db61b2402a8403070e26ac44846d381e2033a306c277059e18342fc46c9889600dc01a80390e461c7413682c1098214d436486d303922fec23446db8b02142427e858506521b6c02a80f1057e2ff444c46db8652160428484fd0b0a00dc01c87230db60b1419786d28c1319f430449a78a0a159c242848b1392269a33ac67d0cea13c24e4c04b01de27222e2c67f0b89272628384fd07da0e1c4e48911137a0f7443649ab90a226ac4364bff89be14125fec835065e207a5fdc65f0b312fe6330861893570df44de488b81f60152282c4fd095213d4270856b1116080428286f7134f1be402a45058b0214144b4c6fd0d7b169c373450589ea13f42b5888b0952141427e8b9908ee080402a803b0b0a1b5c378899f04f61af4188832112d1267e2c087010a6a13042c286d70aea1b0c199820d0d9a0c3414382e30c3a189434d8598905f141427e84a90b0a13d45fa89a7105e1224270845d0ad608040158055173200ec23b86f90dae1bc44b4830d0d9925a64d5896908ce267a4d3c88b091220ba445c4fd09ea15a407e856a905f2fd444585850fde20bc18689a697ef22342d3887c8e2f18d41ea47158e2a1c5c02a4bf58b0a0c8a4b6c5810b0a0d640ee896c8c0f1854303464f806a09ca090c5370772104432786550c361a64173849d0b31047e0908011023d2fce105831105cd2fc613d8bef89a209ba5f6c2e717d2105a5f5c29305222f025f4c61d0c4a19425f3c5810a92134c2ce46418cfa1902319c6550c652f9607e820100a92f8e312861c8cc319bc3304be18afa0a2419682e297bf2dcc34146698b0a19a25dcc44d17712f76257850b084519a617e84fb0b1d13ae324866909d517862f0841f883e011a306c67b0c191846329861097b70ee41f1466b8b0a0d2c2d044a58cd612925e1c4cf0b351a162c2850f05220a4c5e184248b6716cc3424bd9851617ca5ebc21709712f5617e85030b45191e349864697a7133c2d04bd180ee292206bc09d01ad2ed62c2828b17692f3e1fb83e2979b1614145834505fd2f2e2c2811905b50fc62a980cd05890fae1f8850107d511ae226846a9793152c2cd4bc786a21672333c45108aa0762275c40f09d612922dcc5b90cce12922dac5b50c9d2f16343864897870e6c00e4bc187320e5400e4b7196e219221b6c06b06da029400e4bbf863a08f232fc65f0d2d2ef6229845500392eb62278bac8be7154c06682be8b6f16dc2f9465f8cfa197a5ddc20d04a12ee61be846a976f1294326866f0cd52ed61a282fc96df2dbc2cc4bb3841a0a241754bb1876a0f825d7c4a7175b14a422f4bab81fa0b725d4c647174f1a4c34145ef8cde17ba2dfc2cf008e183c20fc66d0b7d0ade01481f3034e0702087c2b705ad01c6012823b00e104361dd841e8003043c000810c8137026c04c8510816b009c05a4b578aa22d5a5d2c027174703d402a4ba188a211cc25c4b9f80760da41c04b9d83ea07cc11e4b9b8b0a084425c4b99807207dc02a40af812e02ba5cbc35709ae0d6a5cac09701ea02ba5c9c20f17230e5c25c4b8f807601525c6c23d0bef009403845e58bee1a042f24b8983e62e225c5c0f903412e2601c81a703b52e1e12d8b85807207d40ee4b838aee184c30d85b90b6a1a0c3278411082613942498588970315fc294858e96ff15e429c833b0b312df65be85890d0616e4309867105c612842784b7d8922125427882e316f719d433e861696f302540594b77876a0fdc1f04b758776160c212839b07052dce349861296e316cc34a43c1878210925b7cb6305cd2db606683ec96d7062c12f818896d3113c22e4b678aa614425b2c583072e108a5b1c6950c2b1a1c30a4b61850e0b8a16dc3bb08490b6616d805305b12d7e2bd83b7085e103a5aec3650a4e0de25adc57b020e0b9a5acc6930d210f061e083c300392d5e22884d503aa11e25aac54d0b45) (ReplayFast.packedGroup 6 0x76a60ec3e1183719043254c19842e0bf230ec3350c3a1922417c1b5105d305e031807a982b026c0584c1397521622608c4bf0b1102fe05f85b18b7a16c2607c06300f9303626b8c0b8a82166a601c4d70b412fce21e858c97db18c43264bd583de16fa5e3c5250ad52ece1db8b7d8726103a5bac3d1164b18ac3254b1f813a033a2fdc5bb0bf609e2541c3bb0839252e25d858892030834175462f8c5e19041f048a184121292417c521105d1c8e2be8bec8e3b15dc5be469f806a302a349c44f163d04862be81208783160c1e046878b022f52340c03b16e919fe2268c028cfb15e459246798a02240233bc581114119c62c08bc68cdf04fc541459d8b0a1672336c13d0e3919662be894a84b700e412d46558af21c8a31ec57d17e5043e077810e85cf0cac5d941b783fa0b5a055c57d05cd007e00f80aa804300840db437580460dd205fc02f017d02f601780bc817700bc05d4079805a01e20e6c0310399072e01881ca837300840dc40ad803e02b2234c44d08d1175634385d48c6f1a1c31b463b8d0e19622e0c6930b8118a6349863c8c0b1a4c30246258cda18a22f3c66d0bcd182e312860a8bbb18942ee45d98c4a176231cc6550c75176e32a85da8baf19542eb44a58cde12922ffc67d0bfd18ae33e86388c47188c31546658c461a7a329c6530cc9188632986208bf7194c2fd45eb8ca617aa002c6810009189e34086268ba31a042e8461f8cfe187a278c67909e1170e33b84f08b8319c427840478b86011a2ddc5c1008d16c62dd8046800b16c40024b6f866613242bc8105041a2dba30ec61d0c4a1a6c2cc4649866a041c17284ef0af20b9c25184e9093a166434a86870c92105a171c57d05c50bae2be82ea85cb15f417242e98afa0ba22c4c5770b1116662bc8598882715ec20944178af6105a207c57b081d10462bd8410882b15ec20a445b8896116a1b4c03b06d11b4e01b86d28a0b160428244eb88a213aa254c57f09512fc61078bf097a716045e94bc38b022f0a335c4d70cd52f262c08bc8977f08445df40d7806e035a16dc58305b504362c1810c972b009c5ca40af804e02ba0ebc03903ad076601c81d883b700e40ed41df8072077a1c2c03b07090e0e01d8382870300ec1c0438780760e1a2cfc5810b3d16862c085a08b3716042cd45a38b02168a5aac58116a9077601c81dc837f00a40df44218b061082182c585060910962c18424883b160c20e44238b06108a0d8c45503610dbe229836e8167009c059407f806a01fa23cc45108f12de60138b7881a300dc06840d3806e034a06ac03701a9020601a808080f700d403d407d806a01f2058c0270161033e01b80ce88bf113c22f447788a211da23ac45108e906f601481bc838b00a40e241c1805207020e1c02903850de6015837885fb161417e42ff8b0a0bfa180c58506010c0e2c2830288c3113c2304463889e118a2c9c57f0b2516462bf85908b1f15fc2c7458d8afe16325ffc03517fd2f762c18bdc8ccf00e43334b5d80562d72605c07b00ca302603384b8980f12c410e821b0a2230161de83bf0039300e260846886d30da41c14c0189ee13fc2b44bff80ce01f25fec217068609ba5fdc035007209b249fc45103aa24fa5d3c527089e117c2b581fd13912dee29384890ad12d8625e81b504552ca6145834507e10dae1b5803b07d52c9626285350b312c7e22a84b1038208fa458c5350a6e22c24dec2d5137919ee2a382d50cf615c22b9c54507da13e42b6436b8a8a0fac1f6836b070515c62b884f30ae52c4e50f8aa102762c12588c0fb03452a0e093813b13f1273e07880ef0ad927262b4856b01fa0b5a4dec2d300a926d6448837d10d926ae4d5813f028627a24d5caa7027628924d3c54709160b4c2b5499f940629cc0a48b04932f00dc01c82c493030034007811c92db1df444181910e91030e2a382d501860afa4b4c44d098a14f40e48468920313e41f2856c905f112c32b85fd08b60a7c23d82c70ad51a46228893e8093012436545058a821412024c0490de21bdc35d83170056117437581b5064e184e0148b1e8bdb19bc2f640498d96012434886f700561174254851d09fe15dc37586c10daa12ec18689010b121a0c349861312960ca4199882e920312bc012802b084e0ea2473c39316bd0126365869108a21bbc360804900a2199c02780270052240436882d703922594473829b129d240637b869109fe12a44804943825e245238dc37d13751a4636586f700561174024800b00a21c6c0eb893f128625b437589690da21b0419c85390d2125a60128029060e0c5c35d821104851a4625d86c10a3a13242bb86a512d21624348868292db1654027805105ae012400581d7004e00a41ac86c10daa1b44377833303922c94541829b162525a621c86e6929708345b0494389521bf42a08bc2927f12142a184ea927708bc25c491191f6071c13a8250920322844b446918d261a442cc48fb890a238e26684e091430d1c282482f8a0a1bf2391c3b9082118c633786308e43137c11f471f8e3a28040978acc8e3b049c09d89f48e37151c37b84a90dce2f0c2d386fc8e2715f4106832b05c51c1614f865b8cb619bc30046f1804a00a436cc27b041e08fa363c5ef0c311afe5bd84f08c5b06d44aa459d84b2097c182457584f60c9a282c4cf0b3913d6014802b1622)) (q (ReplayFast.packedGroup 6 0x1b0e11f84ff094e13dc2b588cb19c613fc27b823f0ad2325c2b58703063a0c1c253844f13921bb449b84e1047609ec36189bd087a1b54004800702461b8c082891511be04ec46146c389fe13dc2b582c70a1a1b5c36689970d860a1c29083290cb2185c2ff82a101521b82670c3b9082124de35486a513791bb637686eb13791c2e227845306f108fe3a38ce3047e0c7438548cb84fe0814270470b860e13fc253883319c21c2c2cd88968e171fcc228888f060e14d4260870b0652166434a86150cb21f4c13d8451094e12c422784e1091a07fc356470b88a2223c27f84a7096214342278ce511961384246820503f20af4135881d0e161f4a465c23b04f61f4c1998937124204a44654ce589fe129c286844f08a232c40d1805301da03cc24682bf09c2207411d832f1196248409788ee99c320cc37986f508a2223c67088970a6a33940cf817902ee044c5f8887716de1f4a672c8331292114444785350de61bd425384b1089e06443bd811310ee2dbc3e9827b09c212340fc826b030a09b2651c02719cd27164b088fd053626624ddc0f50169261e34a861505c9233e4e8894d025a04fc38a892b11fa012c057423f910208fc672471b8e36233c09d88f68e3704fc0a188c08e33254c22c89868e2b27440968ce8847f08fc27b867b874e163211fc6e9047e271433d86e70962143422884550e321b3c38d81d90e291c6e27f8bc70cf6271428681f90e2b328c38a46cf81fa015410086ce8e331b9c27f845108aa13dc600856d040a26f40ec871588a221fc3e688170e170ccc0e4896a8e0713fc27b8cb1162215b211fc67b04f6129c258844f047e0adc13546cf83fa08fa33dc6cf0cf5044e08b811317791b3e27f850b08a200dc01d871907e61c2c38d87028cf713dc2c68595063a12c422784550cf60d741ad86cf19e2070413d86ac8d9f1b9c4de467b889e11544dd867b0d8b07f40e0467b8cf613dc2c684b10d5b0e9c11f467b93760ca44e284f7060e13fc286845108aa080412d84df139219ec1a782c7089e26f438a86cf0d5a1b1429082870cb2185c2ff82a101521c1a4ddc4f70b1a165418e84ff0962113c22a8bc719e207044dd8721804a1c82678c4ff09162f1a677c0a910b133b6499892d053623824e2c31d105926ee4dd8693874e1a4a4ddc4ff08a2115427b825b04f60d6402a89cf194d243e4dd89c507ba243a675c27b09c133a649589d1027e050c47e88d519cf025c02e8bbc99cb33844424ce389ee1632670c4ff094e166a66fc65117c60b92322c393082518963128644834f069c0de4ca18772328266ec29104360bf2616c479185a11d266dc46303fe2da266cc0f7015d335e26e84b899ab0f041814cd382320f0418246858a1e1a121e0c4b7043608741e04cd18d2223ec667c1f5050131ee2928c7a999b14942c74a4182d62902665c54b0b3d33262928bf28d0b10941ce868498e7151c6394cc79796046425b830498e716146394cc583b20af2661c28b05f933062678bc8997f0a142e04cbd8c620eaa65dc2c707ea15b265cc20b05c532de0d381d6996b140c181460b92d20724331860b0565158e068835301a51586245804900a903062b185610a21028600b80110182327a04fc0a1013e14422e4c3a3097102b61c48363015a17241ba4cb381e602c20e6c467039911b6236838289b3136425c447188e20e0a658c0f90345188e26b83550b41172631185c8995f154426a81d508ed0b0e1d084b885770b0c28182ba8b8719842e140a381461442656c1ab038132ae034811c8bcb16942d4888284f316ac44c41b9909e21242d48852808b010c02281b90bca09e2654c05b00f9329e28684ff058132960fd81c09947151c15e4ca18a620ff41f046538d7e19622ddc0f505b912062dd86530901327e60283ec993b143c1f64239847206fa187c30f0e611e8e3d1830906161caa3d1c7a3062a1cda64dc3190e55324e1088c9318f532662c2828b16cd325e07b80b4992b08441804c9389f60c0a641c28b190532461498302991f0fdc05483b507a9323607680d4991713242cc4a4382ca290a644c0a90541321e18d8c10990b0ed41f14c118a36304263ac28b068e31d463b4c838686320610b830498ff02a41eb4c7d980e0bf263dc31d0b1d31e604e80d098ef15341a385a298eb12b41824b5b841a2d6a639c28b0a2131c60da852108b531be142867498db0c3432c4c419882163a338c54d09ae19c2635c4950b1131a6107824098cf083c25c4c65881a10fa631c1b5053d31860818c5f876e104262ec39309960ec233ec3390cf9316e603830298b3153c2884c57893e103a62ac6370c7d04860828120985714746154c53898e2dfa1f1c0b907f20f8a628c0eb019d313e226853d0ce9228626588a0989b082c1888be09897170434145e18bc2064a624c05308152f3e05c853f076a2f3a623c39300ee132c1d64b8397060b92622c0f101a9310e0fb81dc833b014c0ce4c4189e613ec2d184ad05f930fe08082e4987b2c0c5838ad318770bbc08f4c3981da033a61bc21105f901ee032807a986b017c2fb4c338a92134c2cd4c318a4619d214ac013052930be2da841086cb0d941c04c2d83f2075a615c3190b11011e1ba8623008d30a6294858c984f027407780ce984b00641c14c2381fa102a610c20105ad307e1378271042a) (q (ReplayFast.packedGroup 6 0x12926b1c53f0e39358609383d488f300e401d84789abf0bbc56f4d39820e34e26a6c44d1a99026e04d80b28433086410a801c9abb18e42784d5b877614426acc28f0039338e3238b7319c5355e2ec814e9aab028c0914add824e2b726a9c617082a127c33a4d5195ba1c645464d4f820a1e426a6c53b0ce9352e1fc83d49a9315f432586510cea2f8c25082ea9a8f0edc2188393082935160148025048931be2998c6e9a87180c2eb81529a83014c1404d3f952e286c09d8b009a7b08041404abf828e05245804a55957e057c52a4d3b82622b2a69cc3b71a6f0e4c20b4a9f87821a1418143cf879e2a7a681c305095a12dc2d185010849285656e8afb02522852589cadb02662a222edc3430bb5267e589899f027e050c4f24baf951a2b740978a1486ff00ec1bf801c932b12ac2124991932a26442e043c5806e00d40c7436780fa09ca0f4c29119360c12063c52919b600ac227851101460db41b384b9078a031c15e81a703d22eba063c5291a0606f416e8baf018e07a41624d3587821a141824cdb88c6336c0de4d3385160d141824d31842e0d241824d2f8b6a104a66ac11919a934b604a80d09a5712ec28c845a9a530e5c2104d27872e2e6a68ac2110479330e268820f04f609ac15b823c99730844661491192221a420b7c4c900ee05bc2cc4ca5848632941204c9b8026005c08e4669842219a2649c287061630fa642c287061232e263ec5210c32185c36d85ff08b6156c14f4c5b8b0a316a200c58518f90e361c68400808f0e2402343e38a7e0f8a603c585180d028602780a08c1714f4305446f8a7e32121eec0371a2907a60fc846e81bf037c1ee41cd83d20732187c309061d321e18b8c9a8cff0c7464945f58876321a11cc1fb04710b9e29a867e84b707d412d42778afa0b9a11fc08504ee08fc2fa46778a9a19da65bc05b0bed07ce0f98cb69a4b03cc0574d23868e330a634c27b18d134862a08bc296d315345e143a589060e945b44d1f83f606f2604c52708bd096603f825918113476256823c9a3708943954d198a8a0fca68bc20300a901a603580690971345607680548c0f0a24159860705c5100620083748cf3135c1aa85a287d30fac2a2867907d109c622984510a1613fc1c183e884d309c4256826899a714943f945db851630620b7c16f0bb61a62459c4fb057d229e18582e48ea301742fb40a5814a10a4216842b0ea11d5e3ab88a3087622ca3adc50f19a50296052875b085e1d3a052c4330862229a051c0a50145344e02981a2839706940e54d11801e002407b80548c4b03ec205446f88de13440ec44018c4a1002687c20500a90ae624484e0856b0ae415a85109a1b32a41a48cf09a1701745c64d098012003c02a4061800e003402a404780660d8c023405f80be018425c41a783e6069a63cc0f118f1341e0128054815b0f3c05643dd87ba02f2682c09d0da5078e00a807e8043078c0d280209a0708140fe845e84b3019412c807e9a0309740ec801300fd01e602c80788cdb19b44ee812b13c533fe29481c0808b13dc022858e919323240a0812b118533f601b8039194d33ee416832f102d33e6472895313060a744754b9d973a076a464c91f0252232267bc44f08aa329267ac0f7081523b6082883291cb33d4476829711c933d614c829b12a933ce679813d0256237a679c8ed024e247a678c05b00fd33a609d88d299cf03b4651c17d03352eae07980b4935f0b944ccc14f0bae186a38cc09701651ab6057804b194508fe2e28078808b113c228823f0aaa01143568719133226bc4a6848d00a602d4356823f008a1c644cc89af129a1a4c67687ec935f1554227845108aa068c02980f3038212344e287ec9333011411f844f08a223ce43f847d10f91c663568cb1047e1554390871912991c862278451040a123238cc555094e15644658bab12811b0e22784550d891ab63568045047e129c22784510e8221f443f847d0d86235411d84e08d8704ec09488fd1256325c5ca86c28d5b08fc2aa844f08a2123427b858d09621a4c10186ac86f3247448b829b11bd011611f8555089e114402283791892123206dc0db01790de60228999047e1554227845508a60de42058c9700a603f40e08719129a156c4994719894e1c6447e89c50e62138409d823b11a91c6625384e10476156c227871911d6339c46345bb811617ea1b9c42d10ad03be00880b0808b266411f8555089e1144229822106f203bc1ff8941135e008c2dd8693091a08140fc820312b6014c0f0898d12e225ec05a80e50062022c47985fb05360dcc02245bb87fe1554227845513961c840e0895b08b2339411d88cd0d8616ec4798ce782761d0a672c4a709c103be11f80ef19ca1c86253872099cb339402980b513321a4c10287e7088e33b2672c053016a23cc67289cb0d2608144ad898d05361f9a672c4a708f61c8613f84e081df114c22783790aaa114422a81c1091a03bc4d7895b1396116442d40ef88a2113c2aa848d07fa1b0c16e80ef0e4221524ccc23f0aaa113c2288cb11622068c029848d0d851c8627f850b07d91b0e36185590ab62632361c9990aba272a11fc6c30d2612c4390823e99c70ba4245c4a3082908fe671823f09161b0a349c44f08aa07fc0e0448b8916137c3494939964a0f5249bc48b00a91bb649c83cd12811b36470844711e5) (ReplayFast.packedGroup 6 0x21fa1ebc171110a1fb40868871076e15e428a8b810b2221f4213844b18de192c1eb410d910a15e40b882770452031c28a85550e821fb416c82cd050a02a40b98307054218042fe866116b21814086840510ce0ed41fc898b197d04361768585065221246298777069204343e6858b0ab62dc443f41739b5205c62f28885099e09dc114834b0f9a0d343bb83290a2a2f24424886700ee0ed41fc80b908de18fc32186370bba05c40b98d610e8109de3a084ed105a15f4114832908d20d543e68c3310fe113413b8c5688d313b441682290652031c3bb8b970202242c30b846892171ddc144857d0a66031c28a8555080a219c1da83f9017219d448580d71245315e660886689db20b44428c4d0e82371443883b709d931362f2888488bf10c46a48d5308bd31061068bde96e311445b84b7396e61962171c0a906160a8213bc20d051214cc28a83b50cea185c13b82e3027204c438b4c1b801e306a5efcbdf05c50c461888c4d17bf2f7c2c4429f8bfe0a7a60fc5151a95306e02580b097b702a45534b718776316257cc4f30b3d232e0fe8d1d11950ac60e486170c120ac220ac43108292b6e279858e832f1a2434186750c8e315a0cac195007e065a509c3bb135b0e5c212455b8a6607244b4855b0561185630a85b318d60b8a334c27717f225a2245c26903f2307a22fc10509160baa114c0c70aaa1b9c3748817045215fc22f86690e821fb416c82cd015226b4509888506760ce43bb87cd0446369c202886709f6140c28683f901362a2a509c5550452117c3a087ed0152031c40b8285059a0b6428a8c4117ce332c183887f080a219c150844d076a0fe46c985fc935b1554114845f0e821fb405480c7102e0b3416c89ad15120c745d5871901662be456d8011025217dc50949ad8aaa117c3a080c7102e1fb416c82cd01522a2438c80b305260bfa334c45f0452031c40b851510e20edc3f682cd050a1d0421880a9135a17f41508307062a19a43d549ad8af6191c62b8cbe8abf02e40818bdb1836104222fc82d018e205c5e98885065e0a242be85330a2a15542af840510ce0ed41fc89ad0cea185c22f87408abf08a42af88710aaf0e5c21e8a8289db031c40b82890afa14cc28a8b7110fe117c30b8675089621f429483a51851117e22f80c7102e0cbc144857d0a661454276855696e3117c0638817051215f42998515089a155e2e085fd0aad157e114882d17a6031c40b8885065e0a24299851510920edc26385990d2a2f146c78bb3060e109c2c845578fda0b34644446999261fb222fc30b0fd9116e0fc81dc8453220c5e985a51109088e08c8685198d07a611182290949031e6e387410862155c1db882d018e0ca41a183451b6e1f343bb88850992040c2968b710b31031e6e3874108620edc28a80c710ce0fe43f680a907aa18d432383d6818f155c4168d650b621eac6e3874108620edc3f680a9062a031c43e84bd036a07a41ebcbb3109107a628a864d0c961b6c31585ff08b60f542af82a4818f370c29687411aca1b9c3748557105a154c3f680a90b620a2c6e38431076e10342bf85150aaa14a46ba8305018e07a459481c7034e074c657845f08c621fc23d837108d2372c1eb4dc38aae370a6e6c0690245155e6e383b70af61d043f68105015210c418585571a8e21222a8c5510135372e31b865c8cb706d4638865b0545301660283ee9b8f371c4384dc9872e10f42114987898e040419a89870b31371e6b28dc5872e10f45f984f90839370e44286771059370629887169b7f0eec64c4dbd80d2046a38bc515076a0fe42e0871696e32dc42084dbb8cea31f6325840e964b0f54592840e86130a1c1848c85036a31f2657c4c909821f34657887e9b732dcc32b4c478c62311a6b2cd65110536de1a3882c9acb16945b488848d7f19341c98d64882b0edc0548515050e04141858557082a128c24f86bf05d10dbe1bb836e9b6b176c66e81d89b6708341744557850e145432586510b6a18ac2ff8be307aa0a841748557094213c26d8c397150534060fa8d009ab3360402a4b5b86622d6a5b6c55307762db2146c28d1ab1043608c810c972f332c5cb8bc89b5f0da41f94dad950612ac5e44d2d81d634b26d5c54f18b5330e1a78cc29b5310f42c84da7823234c26d2c1c908d5368e5e28c569b430e5c08c843d0841363e2be86151b1d35860968d609b3f15442754b938b0613445c94d9d96e22df26cdc18f0316018c03f4bd789a22f5a633c4d118cd36661f683eb077a0e0a6cbccf1031108661f683eb0a0e142c1df83bd007608626cac3290b3d364e4c78cbe8e47041439143538a9a0d4c2cf4d719ae20c12681c34d0232340a6c8c2f50971363e27685088433086425c4d8d94ae2b040af8b048b630c7465c40bd8b6202f26aac0691aa9362e0a389ee985b0dfc6164d8986a617ca6c3c31d186d348e1088d22997f14cc65f4d8588522eca23ac4d308e9360e0228c669b0300ac01484629aff31bc3254d7d850a26426a5c3b51a9535ee06583bf014d32be2418cae9af313441af4d7789fe0a2c1a28d33022a265c0888bbc9aeb154c6034d73895e14426b1c2890a36358a6b8c211064d13b625084ed05c5358e1da8d629adf041c080875886030c9c1804d6d885e317a6b5c12f140935a608c8d329acf150c23a456f89f6140c2b74d658996)))) (q (q (ReplayFast.packedGroup 6 0x211c42187a50e72317c29081b51acd187e07f86bf10ae1cfc3d4861f10e51f3e2238a6c8d7f15e41c98b7d0c9a19442ec86bf0a4222843d3872b0f561e6e0548991088e053a35fc64b0c56193433088870e86216c17380a90a4611ec1ea83f50ad10a9639787cf0f8a1e6c3e387cb0152351c28f81b505491a7610484bd0d7d187e05481b514fd16b619384018dbe154c1458345132e2f640668bcd176a10046ad84f90aca0fba1a0cd5910c60d146a98d59068216c444c43419aa635641a2828b01862ca40ab82a705be069c6b88d73016a1d2c05488990aaa2eb42d6888d0d3a06d430f834114f135ce6ac87b49ae335643fb4bad89122eb26a9cd591aa529466988a5103b135966b882fe9ab7044408a86df16520d145ec81f705ea086c1bf8db49ab30d146654d5390c60d1466587f71aa60a2c4428cc710f6154c429851d0856239c25d888d16f61d2c1fa89909aa70c1c18b8cb90f691b7e6ad85db0dbe161c37883268dbf2ca41a28bd903ee1b7c02782dc8dbf1a941a28bd90aa60a2c4cb8b2903ee354c07f8d5b0bb60c1c6b282c70dee1b2c2d885251ab21bac35d81b50a421b7c2188c5f1acf02a4152c2a50c9535961a2828b198e1b8a6acc04f1ab11c1e2d480c70e0d358621b89909ab70d140668bd91962366a6a9c34517b20334658818a96cf0a345b34d51890a359a1d6cbf100e60eb2681c03700760fca4cac1191a06140c287899482df0cf40b74c518dbe1b8402a4bed812a31425a2cb45143e051c550460d83de1832302c2870c090946262825087e30cbc6b1436787e20d9a1d8c393157e2fb41d84d4b8276286269bc3b91a6d2f7e143851d17bd2ee629d8bb89a93160c6b984249a3b14d42cc42b18a7a0ac2618c3b718611b1e228844f09190946195863703921b1c128429f850e31b4186851d053d2af60ff81be94a30a4410d8304854b17fc15244e794a22bfc0af8abc8827191c5ac84130822126c27385989773130c5dc4ceb8a4602a41514c9181661c646484caf80ba0072649c5831ab52f6e2188bda98e3062c031818e813302644104c61886e3182637c829021a204a635c1910e7d311e0c8873a932b26542d144178662041c1c98c470c32193420b84ef12012f5e03b8bd71765228622588a098bb04041744227844e1ed2116c25d199d08ae1998339101102261168089045531661ff80c6914312f44504c1386261d1a473c8e7085e304a62bc5390b85307e268867497af19343188c5c972f218439d843310ad18ce319843b085e1cfa15cc48905722dec5b2cbe50ad52d7e0818ad293570c8c57149919b0a02a41db893891d30a1429185088027004c00b812284ab07d40d6825503ad1c5e28880a30832048a31cc237034d035606a80cf0a8a027a299c5250b19065e11d8750813326ac44c86391b521d2c431887b086215ec2998555054e026443783f905b2065c3fb828501521c5c4748c9713150266431874b0132145605487f6813321ec43183b70e9610c42bd86390a2a26ac44c8991106e155415382d9032e1fdc04c8cbf0c6a2d7a04cc7010dfa112c22688e9111a224c0598719013214a46d54b5f87aa0ffc442463990c614543a589ab1132264441b85850a661554153830705b2065c3fb8285015232242fe86030c722d9443d857b08620edc2e08c1f16be113422488e910de162c449854f01352d964d58899087a2e5c5b284f917e52e5e4d58899087a218c3fb874b032e02a4153855505b203fc6a8843711092e460e4889288bf0c5422f4b719a6214345f5870496bf14cc2aa82a705b2065c6be87f6957f0ee45be49ab8b5622124c8c10d07ae218a322c105085a1912491c30d0fed232e13f88ca8e0b16145eb46c582762afa33ac5831721028602580a08c8714dc15045dd8afe360a25fc4b11aed124625e8c70835706ac362445f897a31c40da8704882b26ac5878a770292281a158c289056218da1f1c30b0fed065e16687f682db0edc21781970b12124424986750c962d7a086c55502da0a9c16c83e3059a04341ff8cc1080a2d021f1c4bf07c60f5c44c83d71b8a21ea1f1c57d02da14cc20a83d70e9505b625f845f07c6043416f82a70ec21cc45cb832d020206440b687e888bf117c3f58dc50fe9117e299828907c61cc422f832b0c461eda1f1c3d70fed05b61da83e30172190c2ee816c92170ca45e948a78c96194433a8be309420ba225fc5ab018d0c4625f83108e2710a421b873e8c6721e4218874888ef041462f4475890611821d7c4d308ee11d40e3837b04a60ebc31985f08b6f16dc129463785121c4a159c4d119d500c6018802f0565181608288a6853f0a7c30b445f820a15f428a83b708bd18061ac818c8b873674150455b97fe09b2276c20f09a209ec135446f89a209b21ebc5a907ae2162234c49d0b310f5e2d4810c8543131c2cc4173899205ca13bc20f04d908a625584e082e7131c3ec4171889a170c4b440d381d6034a063c0c7102e043611483290a2a09dc086834b0f9a05c418387410fda0b3414280a9054218042fe86610c0a156c2344171909205cc4388171170221f422583d688d330cc43f43d7876e15ec28a874108621fb46bf8bb2821b05c429980c70a2a15544428579021a21c41db87ed05b20b3414283d7060e1d0421880a9054217f465f8991089611342c5887d074a) (ReplayFast.packedGroup 6 0x1e4258850d060a0c8a016c4b1094e119c5fd819300f20c241138451005a0784135826f12422e2425688ee83c30d24191402d8962129c2338bfb032601e41848227089e114422a837916f2099413681db030e014c0f080af123a235c48d892b059600b4193819b11262234110891508fe1bec2dd4265895a2484132863a895b009c22a845300c6025c00e437988ce064c03c8227094e12c4228837917121a4c135832305de12b44954379832601e418488ef06f21b2617783228cb735bc6a787288b8b041c2158b82895b11ec364446788661f5a0c9c045089e01e41838309044e13fc3fb8285111a02643da8521097a2f1c23d84ad0cb5061e228845501d707e40ed407988661b3449880791335033e3fb8997111901e63fb83091306089c228845505920b2c067896703b6077c1328b871712014c46c897919f201e448380eb015e247a075c05902ca08fa03cc09500f1033e18489830596089c2278455055a241c067807900a603ac0e088e4819f0c244c1845108a6025447286931352119c1c1899c80f3033c0ab818302fa061c48f893511b2020c03c85c50bbe064c0588cf29263248c02287f70f6a0c543a549238fee226418c874a8d93089c04c83090d91244e482891308ce242231dc91911fe0ab448e4433844e114422a824703be10cc1ac892312d510ce123822708a2248c228822708aa091c0ef896b06be24c4177822701321144449844f111a0c2427f84f70ad611ec4b4865d0c7616cc21987b509221fda219c44f111a12bc285804511321d2c3fb84bb1856109c219842310f524c6258850d08aa114c181811502221c0437e801c925f24b469843098612089c25384e1040213fc27b89c905b11bb637688e0925b044408a8bbc8133026444b49238fae2e4441046cd88a2224a184c885061211441138455040a076c25384b10d9a137c13546cd8e42159c10284b1094e1144113845503b60c2426f826d17f62e9449184ad0d99248e0bf8b8a91fb24c4223897a91ab20dc195882086131c842b38451044e115410281db05ae03e4442830911be23543eb48df844e208246ac45117210c264b88447125d089e11384ff06121c0437e88d5137a2f1a46ac6fd0e020c244de83090dfa1c0427b84ff0ada2354078893691ab089c27f847b008a1ed4227888d0a1a0afc653832912ba0d0c41b87f7119f12446dc8c848d5b01842fb456192860dfe09d812911bd06fe2278455037d0c261138045089e115444b888d06fe339455e87b5097a1bf427f850d0d8e08140fc82bd06521fdc0da89530612157441b895b097e2c443a5877f110a0644496437f85aa1144227888d172e089c02287b509ee163c38989b085ab080c36342278dfa1c04113856106fe0b5449b437f844e1c842b0422791321bf435684bf0ac21d2c37e837f044e23f45c5894d119e04ec1d388d48d5b20dc1bf8923064626a2113c2270ac20dfc5ca892b004e12fc3bf8b8b16f225340ac8912844f0c8c1bf84b10a1a26a411386ad06061b0e44c8923106d089e1bf85610d8625844d484b111aa090c113462d918a24c4112892c8ac31bf4594856114a218b41bf87f7064612fc3bf8bad16f233b43a5819111092eb627f850d08a2115415f8ca705de0d0c0ec81f9129a244c0ac892a8c5b113c446862d113129465288b2906fe2de45d687f69287250c4704bad89be27122b0c561175a07d452880ed19fa1bf402a4bad8ac2294407684ff0a1a328c15e456199fa13fc2868bad0ac2339c1604561894e138427f844f08a213dc2b081f901f615b42464bad99fa13fc28682bf057a03b42b0c4a7089e114427081f90ac21232463c97712a60894463495183da07bc4a848ef92ae261414d88ee9653129c67b869309c122fe27f84f70ad90dfe27f84f708f622fc2b5837e8c5b12c411e87f70c5a1ed21bfc44f06fe11445cb462d862e18b245fcb2908a22e5c594844f06ff11441bf88be972f224c23e889696531c0402489bc94db06443a54a5189fe14342288455057e096c65349b18fee06d44b04997836a1ed24aec1f90ccd1fbe228845307051c4e2278455046e06fe0fd81be8dbf257422c89b08d9313fc27b856a8b6316c444044ad8e961454431437f912611f444641f7895a13820e9c4d117f907461a281d116522f640fb80cd0aa60b740e9837e8b63031c45444018b52087213cc279189a220213cc279112a169c44b42798bca09e210ec0c710b1074e36f855305160d144cb8bd91652033407e821d022a04440e9437f81fa366210ec34517b203d407e86df165207dc2a9828b132e03341828a511af608740e94341818e22020e9c55303a60dfc60241d185160d1466381d10b62030c05a8341087e18cc200874110e22f6c3f64401868a0d040e885b108021afe2d3874888030a2c1a28cc7068207442d884010d3b169c43c440185160d14663834103a216c41088d3301fe18cc30f8401060e0edc20886510bb2169c3fa88510a461e6a319c6c910c1187e3198b9683a30d141458cc703a216b6152873b06e70dcc42c42a58e261d04218887083a32ca42a9828b068a265c36f84bf0b5a149464c83bd1aea34cc08a83bf003a074c0e883b3018602d45ec81a708020c1c1a08579038e331c5d682a50fca1fb43f887e70fde1e743db87eb1b0a113434e42a581fe0b1c152861f1096)) (q (ReplayFast.packedGroup 6 0x9401086d4804b02fc3758125099e01240058051004a1bbc2758c7703ad009602486c10016014423281d9014e0092092c0490d82002c02885490a9a076437780258da20b34012402180921b042678581024a15242a686ef0da20cac0104125899e16046ca8125004301243608c6d041a02fc37580270052131423e89c5119e1aec25d844b0aee186436d84a51a560e4401084b9045e07da05fc02900561182053c54d068e12ca003c0070ded00960e484f4800f1b2c00380bf014e013c01280290056102c17081e3053a2c6c58c8a09079a051c35542e1809e014416e41e3809e102c05f802700a22a2c3798c5918a102fe053804f004e00a40158297053229ec003840b14fa157405f8708800f001c66640a7800e3334053800703c60a6c30941e3814e001c027802708162a542ae86f2814f001c6668007014e013c01380290056014437582dd166e2c5422c81b500421aec26f8d44824b30cc377400786f21b540f182e107660d4c184858b084e0b841d9854d06f20c1c0048007024a0c7c02284cf0b461ac41a086ca8613002c0288049061207641d9837906ea1b5421184170b1a0b840288049009e0b7427d8d8908221b0220bc2e10a9a014402782dd0012105a211c00b00a201240ec82e10a9a013c16e80091b5a105e1a980d1058213ec2c644118d621b8c20b86dc87670b84619837900a20dd418382e1014e123426784e104ea012436086ef0daa1b44128c20d04a10de6028804f06ea0b74170804900160de42a68c7705160d1c2698cc486f30c741ba80a706121bcc37586ef0d4a1b2c36886bb0a2e11f414282cd08bd0dd669082e08683013c0d0857f0dc61b9c3528191050e0ca40138029020e2b1c1728a610536186c56585b5056a0ecc208433f8a42318a184cc3305c100860108b3d053a2a42170c1cd0df90b160e48bb8839b1af437b85790092013c02880a70d821bac264844b039a1aec10484bd03c6314437186dd0dce0e4c5db8d84839b0124360804f00a2078c62886e30dba0edc1c981cd199a31ec18386d50d4a0ccc1068722855f10c45d9428f8836048a132c4cd11f61a446a8822f073e2e82010c297004109762668d50821300a4015847481b72d642fe404980921bc435d40498212012405386eb0a3e013c013802903c61b8c373842903461a9436e86cb036a02a43e7899080930124379870701b5078e012802b072e10f41d441cd8e0e1bca05fc02700522c841e68a7e805f00bc05f41cb82ca2ada0d2cacf14862aca06dc0db181a1bf20caccdf0821042e53a8d6b15a1036e06d86fc81bf278c538812914c9036e06d80df0213013c0288c5081bf1bcc36a8671021a1b4206dc66b0df9029e2948d80814b00e401b850f0a020b12045c039006a12dc2558272810f04441498d308107078c1c1407184ba3404239825880b71f5c021c3350f8101062bf8bf4807f0a3c053403d86821d3a010c29b1535007e4d6843e800b13dc2c684af0a16107430f4003814a1d5a000c001010e234a000c08311ba0004045805b00fe09ec3a84001806a009402d8bbd011609bc26f8455089e08e401e850d000201fc123859d00061fbc002801f12bd0016046847f095e142c22888ff120624144848913074e06941b181cd1062108c00285e8803f000c02d808b004a0de401088f900b611fc22c8035004a2ef4046826f003e0a7413289a4804301c4679401f807e007c2e385e7004225d2001c0030115001623f8023089e11440d28459000a042445a400180020564493400180b6000403f400389be274a000c4550116113c11c805b006a00945de850b0a1a02dc05383a7139a09bc020824704be000c2e780010bd6246448b85bb0395000e046808b04de00d401f80db01760f6c18482af011a25ac4b782ab01be25944b882011a210006096808b04be091c02d8071006a00945de808d04de115422782390086010423f85cf0b9a16f42e886270bbe0cfc2dd896b12ce0b840ca8001021610a400183748b770094157c2af055a26141008ba2867f18842f585bb067e255c0e5896a8b77259c0e58954867f0b8419f408b811625fa20fc38b083d15d6492812711ed12c6258812d0256268a1bcc03706f112c64928145123d12b6072898c847f012c0d1405780ae08fa23fc70b1365119e470894502922312219c24d047d0de604a8bbc81df03bc2fb430988a2114c1c242a988aa114c0128cae84df07d412e866684cb016c038422790e606d43d44193911216a443e40cf83f21b1a016c22704ca00b4194826f019e1f5c0c988df094e12c4286826b0efe0cb441b857505f9033e137802d0652089c3eb80cf094e12c42288b8919ee09aa067c1931246237c01682270962113c228845506120aa41bc895512ce2e74067437986f2064c19143098326248c1bc83090646260a1bcc26f0fae1bf40f0426f91be00b419484b10a1a0cac19b877f106e1c0437e892d060909960c3826519c9064e22a8045089e00b40e184f711be0c2411384ff0132033c2b5847b12a625841548187129d01e627f84f70ad615b407b8936805b089c41084330fae00b40c9857500f10996228845503ea076a0f0c1e10072129c25883490c9e0782016c02d0fed0786286892e805b064c03c8467005a09940f080ff09fe142c28684f70efe1d2c0818d4910f5099601680ff0326) (q (ReplayFast.packedGroup 6 0xdec40f883510da21840e8842917ae1df20b9c3a503aa1a642b185f102e609d4264820d0b3214e4488882284eb05cc0ea869904ea166429c881e84eb131c13a81d50fb20e9424281d50c360acc3d98c850fe909d60b981d50d32158c30d88230a72166424e82eb0eb905ce1d281d50d32158c0b9859d112105ce0b984c7074a17c4106891107c105ce1d281d50d32158c2f8889f099a1214348893f038e1f640b98bbb04ea13821a1c1d506850f860ea86990ac6186c264859909d22404082875c874b07541f042eb8512041417541d583aa1a642d486030c360e92172c10505c90e9629987470b1a14cc3f9885f185222242898591060e02a43028833063a1ec40da82a309d2104a0eac3a5090e075423cc543099a11a20eac1d50d32158c42e44698a4a121447d8479178e15a407e802685cb1a6430d82e509de11a2243c1d5082f16a442f44138542213a1f0c59504f10e960ea839886cf150c12e848506cd0e662d3886086cf0dec2b483f507c10d0e34c856311210756206843f03aa0d0c07f86990b52180c6668b810b1e13ec2898747020a040c419877b0cfe34c42dd42658a86121447d893f040627220eac3430d3216a42b181d5081a10fc1d2836704ca0e621d2c57f06ce13c41ccc8ed0e8d0d9e41881050e8907561a180ff076e109c34c856306ce0754641884d18ae206a1b3c40d0d3210fc18e83b7084e16a42b186030af20d9c42687f1111e1ebc3a287d11b0a0e4c2e185231ac21934450852b07ea2dec44343678b160e621a1c40d087e1a6427584270ab6168c1b385a90c06162c18e8343073309941d281930a3e16ea1a1c3070d320d0a1b3c1d5060e109c1a1c563109a104c2e983b70ac6170c27187f10f361d120eac58509e20edc21385a9081a16540ea85c30371075621f84d50a5614e429b847910d613542288217090e20741cc841703aa0d0c1b345a38b4e20d434c8563106216a42d188330ac6099441845a3906615fc278c25d0d2224fc47d839f04aa2e82275c55b0b5217c427585a70b4613c42de88410f8612a412e8691099224441cf8207174116f6278855b0b52171a278c6990b5213ac22885a318ca1334666858f0a2613c42de8b810c0616ee3e981930fe61ec42dd87468b7b2e042c2840d042219fc5da85c919363292278c5a9076e33342c78513103a1a642bc85390b32125c26484f1050a1eea2ddc4c9015206d418a859909d20a8a2d1c55b0b5213ac2d383b7084e168c2e185390b7a176c2dd881e8b7b169c2e38841127e202a2d1c6990ab616a420685a30a72166424b85bc8b8f333441945bd8a720edc2bc8c65199a163c28984f1050a1fca2d1c5a70b4610fc2ddc5db199a20722d1c83b199a20e2275c6990ac6169c2754563898234722adc427076e1a6430d8469060e156c24e84c909820bac14382890b4e16a42b184eb89d622422b1c5a90ac6225440f859d927e1f522b1c5a9199a1fca2adc427076e1a6430d8469060e10342cc84e90a6a14b429c82eb1202081c105856308a210fc5c084cd199a121c3d887d3103a075413d8cc30ab5158e21f84eb999a223a234c195015613a423442e38c6a17f429180a905c632ec1ea44878afe133425c428d98e20a320e7c1cf090e367a132c57f0a6633341328cd08407080c0fa84ea8abf013c0c5452f8492148c1da8d5c8a53017408d43ab869a2f4a1c8c339072101e629d837d09860e4c1dc862f0755001e003807883c3001c0f0450d800e24b227ac007126d13960038b6689a7001c69a42b9800e0ae225fc00716e112de0038c2c8967001c54f428d800e0a32111c007044508660038218894b001c25f44a1800e33521eec00707b912360038be488ef001c3ad43c1800e0f0223ac0070e29044e003811288e7001c367446b800e1a12232c00718b5118e0038c9e88c3001c603436d800e0db222fc0071379108e003888a882f001c5f54411800e2f02205c00717310f660038b8e803b001c00e43d38b0a160c08f43c78a0615b21c8c1c90721084e12082130422046a1d9c4cf1af10ebe28c894a87232ee432f864283f3077462181f90ae10de667f858e80ab001c02a40bb81ba02ea0b6c57702d909be2bd8c30834f069c0f9407184de01c2004c28700110c361868bde86eb146c473431b8a7e0c6a124c4370491010e19e804285630cac15842e38a460b8a1a3c34d132905de0bb8c16868315241d7431b8772157a184c43108ed0b8e14382e285c3148c64442bd8a2e32fa023c023008d0496092831b06321e72125c4a3094215ec1db8c3118f909262918c8e848b153c23c41e3807600dc1dd8d1883b3058c0b08a36834f2e2424282b3034d073612e869108a212a447d8255173e335a0e0c48711c506a65ff808100fa019426884b882e3001c6874125990e1cc2084c37d194102fe126824b1659029e5268a4b0492295a028c3df08d5013e00a80190245012635185e080570f6427283d28053091412081a90381009e0038d1716c900962448c088043001c01b85ca80170d3428240098a3a0c3462040078d96073437e8051009e0dd416e80490012002c014802b000e15dc28e86c10de6008423d80250dd604242318c5103b21bbc27984fb004e1b4416082bd1982158a013c52f004e00ac14282cd02e2072459383c715010096379802100a2115c619848c8043) (ReplayFast.packedGroup 6 0xe4c32685b50c6205cc1948333075a1cbc2dd87b68c431f8439b84c9105517d641b83230aae149444288630e9610dc2a2830710f616ec3fb40c1818208a2111c1e30445177e25d83748b4b02a42e3424d89ea138202bc24d00ad13c621d85f5075e1eb20eacb6303a9072e0e587ec89ab13546aa429599f62212130c18f031a0f141f280cd0de20a520d0c035004d03ee07d81a084af095c13084b889d315fc2a284030a4a028c013800d0245132e2a28403004d128e5878ac502be2972115c22b11aa18820e5c82d10e216ec42c4195839613c42514107820e06521caca13087d0bce1e980a3023a046c1798c92843b0874440436f94aa2c0a13ac42904e9072e07f81ca851f177c274406b80d60a3a0fec39506dd06f60fe81bc8683132c1a044b78a9e12da198c3310f261e34217878686631af43c2842b0f1103562d2882080b731cc06a404380b6010c198883680bf017c34546fd84d633c237bc881080216c236ac57f063a1b5409146f393d6052452f46f18b0a0bcc28685108ddf10a445b46d193ae0524513468b8d1617da362cb03161e052c53b41458dde0514096814313f505165698137140d04e6362813915a605145754139825604e458746c596062b940968b4881a71bc406986c514ea04ac53446c58d8a04e453040d38de21b4409e80d28de31bc453886c5152d1bc63688b01024e2b8a2f3c6f10bce2b4c0998a768bcf179c09f8a6a8de32bac5538127161d1bbe5128aeb02522c3a337c7510ccd11d623a894c817f02fc33786ef13de052453046ef826e04cc4ef46eb9452276c0978a3c8c0704cc30146cd8d9a2c3a04acd2d06a60252373c6231b2d1a7e271869e8dc716341914195876e0652358c6b10252049c4f046dd99f21cc236ac04501451b460a586c502662b32367c19119dd1a2e11a84b882db146c0b6466f8cde02fc096814313b9180e0a4814b13e910262928592849f1a8c3458b008217012c20440bf8c06042a053c0bf014e093c59946cd95d6056456246cb82c2058c51846c5827e05140968a648d8310d439d46bd886a10a43c746bb956a05ac52346ab8fc21f9c3ee810d0fe51a8e35186ab143604a4571414d827205344f746a382560514351465f8cbe28a21d4c4af0751093e1278b2281a704c45684095812a034a309c04b080d012635380488833106421f46038cde29a409489e681bf184c06f86031b162982358c9f30276298a2b0c76b032220b21bfc561118a0dfc460812711851aae0a1812d13e91a963a38731059a1cca351c14113f11a2e502813515a11a1655a8b0502ce2b42341c945126a04e448a40bf817e029a339c30b063220d2336c0a305de3732118c2310971199e33986670cda277c0a68a748ce719cc0a0813d028a279a339cd3f027e050c4f1466d82961b14502466794021b14538465f827604fc4ed45a5866a19ca2cbc9b510a106962d281a50b2e28e40b58aa88c9f05640b08ae88c770bb4288462f806a01522d2c5970b4a058c0b08a2c8c4f1dac197877e883f00cc20f462184561f5a30ec5850afe169c2d484a910810a7657881e715f50a6614c829d162d07d60fa81d684eb0edc13a461381be05043364603826204d44ef40df8e3e037a2d2caab159e057c51d45978b2e05a40ae8167145d165e0d2815b02b228ca0e5c4a30396056451b45898e6e1c94083873e89472b4c0e58a4889371d843f681910e61124e3a3810d0e7509961328cd0891f0ee460e8abe8573149c15c44698a4631fa207c54308d10ace2088b9a850710bc28d82830b4e103c32685b50bde1a3434c85891822158c24a848f10fe169c2c3859504f2121448882b30f55103e14183b7085e169428d8bb318be103c07f81070946124c24d85890d161a0c2f78b590ac62dfc427884d12221f144078c8310490a0e2c3859504f2180c28d859702da0a0c19a833b065210bc2ca86130d06191c62f80ff0206188430e8c811011188619e872e8c3b320c39b4613875e2fda301c5270b4e0cec217851b076e117424483710c061eac60886890c560f441fa85690a8e205a301c33d05670acc3e645f1885e35b45d48c108397056c0e5424b8a6e0a1c12582e88a130df4284863f17610ba608282e917d219522f5ca67159e04ec4fb45e98cb61db22f3c12d024e2a9a2efc28705121f7a2e9c12f025229ca2e8c32f05c917362e68a2513d204cc4fd45cd8b9a2bac0a48a6a8b9b04bc09b8aa68b9714d430e45c7832231840818d570ca116f60c88101133231722ddc287076e041467182e285cb04141858d2f05c90a560518511052a048a24bc147028229da1d2c3a514062bfc0a38a72874b125c09e83a48b470ce4397459d943a2a6409d8b0286570ccc19583310ed1156e25e882e8a3f041413a451380c2342409144f1955e057c51f44ef80a6101a275c6970ac513a640682850fc5138e1318bff097113262918d6085372c7459a829b1525127620d811c892f352c549448784de192a0d7c1af097102ae10683330155104e65e864c87c313146d2431b87fa0c6a1d2ca73028227921a1c0a912710bae22e888c846708cc16142a18936125c6dd422b84561ef419787c084eb30bc0b941d58666322a0b9c5a706860e940b981d50faa24fc0ea8699103e14e4150885082e705cc1d281d50d32158c26485990a7214dc448885104ba))))) (q (q (q (ReplayFast.packedGroup 6 0x280409b8acc879f0f3c5a543d1986a0b0a0b3cad302ce2ada1d6c6c5027a2a9a1cec61f13990e6e22389c0873314946394375862e21541ff886a861f1e8c187879c86870c2c3f2431787fa0fdc42f431591061d04176c3190fd906ee0dd8024842b085460f42db85b60bb2092c1250e921ecc18a87f485e70bcc21c843710c10bce360874885e3220c3d583170fd90bb65a98447161d0b6e220844516190afe524816b156d0a464a3812911a1093632f8a468447026440a83d710ed080e1018a77140e04bc5694203840629ac09489e8840704ec09389fa8227044c3be41d389a2122c27041cb83961a120b0c1d302c2057c52b41d39582058c51a41cb839605840ac8ae683972ab40ae8ac0822716ac3bd405b859a0ac2015c5450056142c681805a81f712bc08982da80b700ac25384f70806132c126402b88061514015805b0b060eec15f85251926080c07d831f1b7e0bb414982f11842088c2b586d309b636bc25c40fb83c60302030c4df0ad5016e02d83f501f614cc213885910e21fb43a088490a4602a41c9828c80b700ac201854500c2161415f852500b636fc6498c2105220a4c178856b09b612e41ce839b03c6007202dc061057e00ac20185450a4a068458881d300b62604265405b80c20afc292854500562c4420181a103a6016c1fa819503960afc29284cb0055074e2c285bb03a60f9431d42bf8056018407d8327072e16141178cd6848b030419341cb83961ada07dc02b048a187c21f840301f60bcc193827f018218bc15f42f388060c9c35980c0857f00dc251428d876e2c9202dc58508060f9402d426194ba056c575424580c200ac2018b11064e09fc060862f006e16ea101c4030a8a080c266824500a9074e2c2826080c3348403041cb8d421abc35a84c90d71018601584030a8a0c8c29281a11622072c18f827f04f603041ae8061006e0bcc0d2c1a50d65072e0158403063e03040f1840300560c7c0608037064614945888545034213a40c4416d84fa0152060c27f00a902ae14682be805734840158cc902d900ae015885900560e64431402b82da332406081cb0eee220c442816d060e0fd41cb80ab105a1c143f683270e821f34693843b01520cf4266887f0ac61a5c34a862b0b6600ac1d7837108ba21f2055c33503a602ac5f1869b11f6158c43f40ab8c7a02ac3d58b930f99074e08087408397072c2d38c970182067c3fa896d06ea1d220e5c7f701821dfc0cf8c970e9606441ba416d8182100c0e5816d10ae216447d87710dc21cec42e8843049a0644081853509a205bc3e3416d880603040b681cb060e074c64b819f068621c43ba8c6b14ee1cfc05487ea868714cc21383f5076e0eb41a188fb0a66109c374887f1092093429a84d10b860cf43e64343876e1e043b1872716fa148c1a143ad87ea0eb4299842707a21ce42d287e487a336142da817306520cf435e868a875b0fd43b7872509921d820e9c0c10396074c34e88708507169c3c741d3818205b40e583070b720bac141855b1b0a16d434c817318a60cf440f87d503a6303c64142eb8b4e1df20e5c863060e072c2998c97033e109c44282eb0f221d644018c6b06eb02a453b42eb87ea0bac2fa874d0b4a1fe2175c7290eca13243c141cb90f60fd40e588bd113a10bc28d83b716fa0dd432584bb0c5622e41e8837108b9072e27a83f51132214c28d837508e612ec1b882ea82db0304183816d039623ec1d6883d11461e1c28f88a4875b0eb447d83070ee2209c28f885c839705b40608307039621c447d8777105a21fc28fc4c10b95072e06081cb075b047c4158775033e1cfc635810115a5072e060816d0396100c1db8307075a1dbc2998427104a1ce419a851e875b361432885b517c605cc318864900861b5c1d646318ed61acc19983ad0ebd072e0e58871060e16e644182830eed072e34e83070396156e42882830edd072e6c285b502e6169c3be8335106905b643180c10806214c183877f106e1c0443d8d390ca22f8c5ad83ad0fad03060e5858502da0eec08c8bcb03c611ac060416d8396074420185450c6205b43198843063a15e418384c70c4223ec292881110ae1b843f387a710ba216c1c9824d050a113425e855b0b72134410487c68b8314743fe416d8c62072c0e884030a8a0c1c1fa816d0a4a0c74310867d0af21f94407884710961e9429182850a720edc22585c10ab519f647d8533084e19f440b88710fda21fc29c8bb3050a1134243467d8c4223ec29286ef0dca21d440a87eb0f5221cc12682850ab613445ac867d0f951bbe2bc83931b0a19342da817306521af434583390f42228440c46bd89a21c14045824c8d171cbc26487b682db18c40b688490b4e21420b6c6310396074418388fb0c3e1a2c40b888310e21fb429c828502d91a2e34e8bb30c96169c40f88910fea14e4226828504dd18c64318853110a17d61fa85f48c4312245d345f58e9621ec26487f68b77063c177818889eb10d43774473876e2dd46c241cb88060c1c2fa83230396209c2ab88fb10ba14d439d86e110ae2dbc3e383ad89a209320e5c323075a155c3a08533084e14942a2830703950eb61918557064614cc21385450a4a17d418383ad108e1ce441285bb0fc90eb629984270a8a1494201830707ea0c7c31083ad0dca13d40fb856b074e11ca1d6c4c71b0a) (ReplayFast.packedGroup 6 0xfec339883506a6188c619881f0faa06ec44843fb869a0d1c5f383fb10f226d421d889080a3125402d8003087216ac2358d21099e0d4c40e853f0c461684619832900a1128632586510c562f8c1248605104d11ae1a6834717ce141443b846b111d1256428800300b616ac690884e80b7016c3fa800300b6169c3fb446b86fa10ee26183d4882710b455f420786fa054a02dc2790006016c10385a710da22c42cb815310c10f561c98413157d081e02d800310a621bc449820706fa054c431405b800609741bd82f300b6169c43688610a6e054e1248c5516ed016e2a18003099a0a04437889902a60f541d7405180a21fd42d587f280a319cc02d889510d620743e9888f1066147414284c50392083430384390c2a1c7432e805080b716ac40f88910faa016c41a43e5902a202418583e4881f0a1429743e5885a0ee4143810507c91026435851706ea099442a430f8f460c3c3f043fb887210b443c4111905604443e543f18ce61f8418987f487ab0f5434443e587ca33821eac62b0492218a140c28111310ec61dc83b710a90e463f3885f059a2042096c3910762050c09689f087632b5c0948a1087232b2457a813713f90d1650a8345028604b44f94345868a2b2a1bbc377072204fc0968a6287232b74546437795962bec0998a6e868b04dc4ff43398b2613ec6c342f1857a17f2174c7eb102a0b3443b428186321fda139c11908d61282132c0a90519022e3e3808b0fcd092e1fc8dc111ea325c4df419990ea1344207412186160a1c42184c70afa215c268840f02420ba442e8329092a0662061c30b018508c61a188430fca211c1258844818714c4061420998de2152103c5370a76224a0e6c7cb102a21d40ddc1c9087618da0ccc37d089a0ee45be83b10946193403982070cc212d413941538e020ae4446411181162dbc3f540ef8afa0a1c291865280df0a1c03740c3877204141f8823081170c2c0ea406f81523702001c00300de150410e406f9786000e3a080031109002629985250b0a0d1414584a50a8e030c1d3809b0346080a001c0ef00121024001808b080222040378533084e1494132857910ce1ba443887ab10fe12fc22684c10f9a0e4410488490a8e128c5bd84bd10f901be204800308022204666808b060e14cc213858702ae03fc200886710e21eac3f685af10b20ee432a86650152148c32586510bc618ac2ec83d502a6053c1fd806f0331022e004808b000710240048279000606ec1938bcd022106ee0018409110603fc17888710f5617c442c4003881209e40048211000634cc088c1cd110615e443386e910e21fb440b887f097e0ee428e82850f9a353419c84ea800709e408a811101fe0c5443386e910e2000c32a85b50d1a0a040dd845d06ee0072251c393176e2afa204c0090232128c33f840111021494052826508120e42251c00909460c9c08c85e5110210242518cd1179a0e42251c4090bca22041088d69039a0e463e688671092205c1c8887e88230ce42cc41e1891215c2045cc7b0439021e0f0808706921c1466e808b082110260f08217183d09be34b86951b4609ba052c345094a0e640528476801320b44428867001214dc42c88710fda0a94082830b050e148c2044009910a002421e853308022202171cb7305c510ee5fc8bb888130ee41f2865487e30a1c28b83e58afa229a118c1051a6d04e637184088013220c4168139189a2204004888510b2219c40b843b07e100262bb80ef0272151c2518b7b06462fdc22584bb0012330c49f8231115e22a440288bb076a13c4143853b189508c62518577046221643f68867076a0f942784009886621643f687cd0876002225ac1c71771128e28d85c0891b1ac426543c1814e1f32077c0ef08090c962688cf08503220c1d7887c847715d44a242318a6e14d445641d58666075432c418d84fe144a09cc883062620b2077cd210e82128c58880ef0c2613bc09c8ccd031a13d4140418d8476325c1014139894603bc2778b11031a04e414084d1081e33340cb8cd9070e167209ccccd0a4a15fc13d8c7b008a13bc3098407091a03c425a81391b3612ac2a3866c828b252467488f88273366c177835881df06342518b11046210fc0a281390bce08ec07b80ee846306342518b11087e187c66c8415161e2a9c0cb813d169106363a08b110946184c26d8d2909d20632117c5eb0ba6280c09389e4831b007c2858c9709ba08ba087c18d021e0622117c3970b0619d41e0822f064a30d406f422f845e08c406f44db9b8a156a25ac2811b3624ec1ac84db09691676433884910fe0df45848aa5027628822adc11919b2220c42c882d06260c8c3f6851f81522a6227acb6b01e20152251cb1109461d0420380f708e711cc2f344e9887a34a2265ca6f13fe04bc56544a387ea128c47d886710e221fc03c884889471d046e2811911f60e1c4338883105a212443f831306fa2d1c08c8322892f017436a8750878b0f142ce448b856a063a239c3a704050f1624b8a07027a27a2055c3c5015510ce416888506661f32217c52d16dd059e5708a93025e28620aec16702ba2c1a1ffc42f07fe0fdc400442f8ff60ff43ff416990860fdc422405980b205a4219416782ce05760ae864f155d05760ae8159158502ee15580ba82bf2964561815f160d0f961438c4a82c3058435d8d8c87af)) (q (ReplayFast.packedGroup 6 0x1bc0bc811519ba0bf4281824e80df0fac01d806e80af000c12c854503f2015c015832303ae15b40ba817d05ad015e0fc800304b2015c0bd85450ae615b40ba817d09f60bfa0bdcb1103f1015e1f881f91a2608fc0018259026e055c17280c502ea05ec0be8d07072a015a172c259000607e4171cb110ae507e6001825905c60b94015832303ae1b242b881d105ea04640c08bef087e187c24281f905b60f02184c119087e0c220e9c181030623ec0e9822b074e0e92172c00304b204dc1728db10613187c09042e58006096409b83a707890b8e0018259026e0b861ca85e685af13ec6b242bd864a0b0a12cc003198209e2125c24b07b20fa2118c39501a502fe1ca80be811711442a7808a83bf0e9c16d406b8afe153c266823100d5075e0158572809f013c1c141c183ae07040ef41678252288a099c41907d901be65a82bc80b309640c440578266059c02b805900dd0906588814883e72c4c174842d0275015e02b8b448287084412040878ea2084402e8d0b010e06dc0f980c50d220daa02bcb391662294c50d81ef00ad04fe0a1813f13a90af61f681490a1e119209bc545014101660f780590c06299202cc13700b22762146c451099a0a3209dc88102761fb2152c52d0a722072131c3bb07d60fb42a78680802b2de464b818903160fac3f780a109fa153c1b4838309720054131807e85332de464b8cb3184a0faa14bc5dd17360d62095c12b027a34ea051c0a3151d0a562c28d90851b154c0e88d5483ab07543f6424f87d600ec23141b187da0efc28780691b9a1b5423182f5038a06c20a4c4f309f20fb2099cbaf029204dc09989e0829327cc0a48a62846f033406282d6829b093c351814d07ad02ae0668553015507362a981cc80e308dc03881b082470174091800f0193004c23180c90245054e3df87db050a054a125c40300a908c622884d484131fb414a8885109221c40b4882c840f33c430041bb819a06ec0c541d5861620b20e6c0cd193a17ca0ddc0cd069e365a0dbcc21036e2e320d7c8c9126904ae531812b14dd066614c8a79052e2a220b4c39305c9054e0548d4305c104ee1668816827302a41c84121875a2d22051cafd0276285a035c45100d2028c38b84b700d606ba088c833059a202205acad9150e049c57b40a1816a02cc64b80a082130a941b940a595b62f0a045c0f3182901be5428a0f025e2b52005c0fd080d002626885dd073e14ca001c003001600240378d2110d501be00588450fd200242aa806f068e21942168393081101be005800906a60822028cbe90c89002600580510fd22114437806f10d614cc6668479084e0c1c434844d0a6a022c21e885510ca02a42648d850376111c32882850bb2204c004814e811711e44348535199a0c1c29987e910520c7c0ea87c909a20e7c2ee406f801616a4437405b850e10ea005c00300b60144037800b01161fac209864d0c96198432080a50a8219e43db847906a61fc416287dc814b1fcc08487f10a92167c1a683530d55022e005806f068e34845b486aa801701bc001805b00a2022c0528ccd060e002c2a086790a0a11e41a98329022212842094111839a20aa052c08b00de000c02d8051080a0c5c0618531014a0d342cf8be709e6163421381110992123c1be885c822321d41038856814b0d4c18b80c305b20292061c85f099221da052c5310a2e0f941668285131e262c29788570186209a045c06f0006016c1a38d21080a2f0c18b89c7138614ac2a4854d05b22d041c881530a5e0df4143883080df000c02d808b00de1fdc26380a50fd610b41ea837b06fa09743f840a5814a022e001806f0fee16a43f9406f80b6000c028806f011610141ba8111086e092431a8b59024214dc2d4864302a620cc197833306f60df440e87d316ae223a090c0a90afe00b441b8897013215f4143830b1b82092c22689a111e2224c2c585508223105c431408b80de000c02d8051014a022c1fb8249099218d443d882b0c5214dc1858b7702220df40cc408b90c6215c4138537085a048404540a599920142037c00300b6014403783fd1b42029426485a910c502962d4887a80df000c02d805100de10b41dc84130c9618ac320824910c6217c29b84c70a4a0f541be836710b901be02d800300a201bc44b86f510be21dc12481190c6a2d64321832908ee3722037c00300b60144664887b10ae14dc0a9837b06fa097443a405b800604e442383b9085a15ec052884f07fa1f9428b805b00a2210c03782490152209431a828d0c8e127c67082bd01fe31d440741398006029402d8051068e2094037c7e5050e0d0c2be884f07fa15fc4218405086e02a4125806f021a23c44d0858b0892203c2a6809a814b016c3f2800300a20294423842d0af605a44218523049202a431a828d0c8e127c670830901fe209463a880f0a7e103a052c5410cf21f1429287e5068e167c09c882510860ca42138343076a0b8a02dc1b90006016c423842d10a61f940288843014a08c41248285104a18d4407864719c2002607f800880b706e43f2800300a2016c052c8530a6e15e442181530a5e0dec226825d1099016e1428287101e0294412405180a21fd4001805100b616ac235cd210fe510ee082864517d236ca0ddc48717650146028800310da06ec1fdc5ab10d506ee690805a80a3000c24a805b00a2) (q (ReplayFast.packedGroup 6 0x25444bb40cd919206bc462813512290326001819a818b027429440c391e62202060c58f04f102fe02686c6816b111c47e895b044a2332055c103020220aa053c1291419028e0d681c08137161404d408b8ec21dec1668766810f16a43bf407195f21632035c71b08cd016e02d899f02c605ac379816080b7093409f86d080b304143ba405782261dda020c167161500562a982c08007000c65880148007010402b800300b20054611804080b300ac6664057802a010407e800304b2151409b802b0aca159c11880570cce017402c8c21004e17dc0e881e30319016602e822903ee1d4454181b71196074428940578006010412c80150aca151407e843f0b060eec0f180fb00ae08040d08c21046e122a02bc0031982000c0208259005600542b38137046210fc08c83a703c603ec07e81f700aa307c169835901150106001801500b6080411b83eb0076052404380410afe015c2a2856907da117c28583bb077a3334236805900c61b54310822d036101665b580588083021c001801500b6080411b83eb0076010412c8545026e0fb405f85070a1e0eec031806b049e0324333821b00e20c9a043c003002a016c100823707d6052408780870afe029c2a280a30ad1029e100823702920b642a98b6d051a3662043c01500b608040018237010e0b641a9827881170c8c0bd405b8006005402b81370a8a010402d8035011614942b48205046e0fac1f683bb077a029c0c28063049e032410d846d08e209ac6cd40a78006015c02081370405022e05f818100d6105202dc00300ae151400a805b011615fc2928569040a08dc1f580a387da063c28583bb077a163c177846d1aa9022e02b8003010e033402b8003010e016c09b80410116046421f84148117015c0018183199604dc020832303a6199a043c05b000604dc020806b031e1b24333405b800604dc2a28041002a043c10285690a4a02fa02bc003002a0b642a980cd07da2db40a481d106a609e42c786e3063e0c1c2858507073e319c02d4041802a000c020805d00ae0b64043854500ba06040c2814907d60fb4127856907760ef4009821b19ba11b40cb84710df9021e0018041002a017402b82d90116151407f806d058e0e9c16d8db1062a187c09180870d92065c2dd80c5081609a405381530f71021e02080150006017402b83a10ea20b642a283a71b62048c10885850116187c16d83151346335c043408b8a8a14942c78557092d015e066855303a22db4045404180ae005400181bb05b215140208cb7021e08142b48525064e08c2020c0150006015c0dd82d90146284c1d3853301a6187c11a804104760af2051c003002a015c0dd82d90a8a043c10285690a4a0b82045c013049d01ae2a2813280af26ec00a40518faa1f5c2d387cc809f285c56f812f151d005602b800303aa013c58880571b8a000c00a81d1019a01442af80aa80a3000c00a835303a20ca41a7816d00a1013e0018057002a03341a981d1039a2db40a4834f0b1e0c1c02d4015802a000c045817505c60054045817500ae000c02782410b19013e0458b1100ae37140018015011605e4665805702ea0fac051858b047e013c2868169073e1c12027c06b009d028e2c786250291022e02b800303aa000c660805701160fd46e286f70372026420080c30fe5022e045800300ae00542bf80b5074e1c6413880c10232106c18f8c6706b21aac11580a302722a8a060c39f01821c140b440b585b61bda045c0150e320f1402b83a70b21005602b8003025600542a285250345005600180150116152c6198ccb02fa2c446cc408b8006015c00a80b50256075c588808a83af162c08bcbab0b99022e00a8d1307ba000c02b80150256022c18f858d047e15fc08b8d9907da1144266850f08c20e7c25c41178006098c095808b063e140c69881688117005468983dd00ae19fc001857f002a163404583eb04c6075c6cc84cd073e011410c8297022d075e022857f0a9e0da46338359022d04ae02b80151a26000c2c784f309f22c441ee83ec816b08fc6898b111a0e03140a4867a810704ac05a4015802a2de4239401580ae000c0eb80150142080a00ac00300ae075c279854b0a9e080c64b83eb0b1e06240c58015063e0d2404140158312062c33f835904ce00520ebc189031615fc68686e7040e32dc10780450579022e045829883ab15142928ccd034700ac2b64169837205a404c416d82da075202dc05b037105b60d185a902d9068e3f9830b106505a620081691101030608480c082db0f8c41b405b80a210cc0b6887b0fae1fdc02d883682db16a441983330fa505a626382a50b5205a440e84110fa505a634a8bc50b5221dc157885e80a306e40288881105a1f34442842f10e1014602885a90fe621dc419842d02d1014643d87d70fee20dc0288658822f030411581f2818306e4111809904120e4c2d487f31066174440e40578182000c062803700ae091402b8003018203140d18b79006e05b41398259046210fc08b866682db03045bc8003018a033401b805704b208c40c18ccb022e07e413e824a822f1d4413f824a8183000c02b8259026e075c2b98b11080608c41848231018219bc13f8db10a2503062548545087e0eec08b81e3083603ec1f980c102da33441c1801b043e335a0fcc35902f708ac1d24115912a1fd4166881e80df) (ReplayFast.packedGroup 6 0x2c4569411385be0d740218ae881a70ed4226853b0a11030e27988b281630114089405f841a0c2c14385bc80b732b40d581ff09de15ba021c0430bf21dfa006c00d01a5013600682b8809700340614039801a134a01ac00d09650076006836c801f0074006c00d0b0e05a43808d2102ce003637c800f006a003401c811b02e100e600186a8806f133c04640358d52000c025804d0072017c4c080350d5a10f418e8338806b1aa402f89810072012c00780b1033600d401b86b3087a016a02fc0390096066c01a8037034900e6025819b006a00dc01c8ccd05de04aa01cc04b007200dc02682dd00be0a2c16084f302e20bbc2c741718096066c01a80370255020e18e830280bf013402582dd001e1aa4058819b0afe00d401b83b302e20654045848d01060ddc1d1805e82e326040b6c2f9017d0386070835e82d31be42d386e882cf1bd42d586e882c714f41f0415995fa2aec0ac8ade82c316ac40e415b8fd2204c166886a815b02b42b641418e8203d63a585a90e8d018e031836e800f148c1db8539050a001a072c0f501c904260ca8b79021104f65698ae5027a050453589fb16f232a40ca409f987232342a5809e80a7014c1f38c4482a7027461c41498a8a15b45ae83e8828b07c420f413f85061e4209cc0030e61042e194810a826b000c3a5413386be0ecc136412f856e09da07cc0f9184104ae0ca86b28247189c19d832d106d044e32d883e821f2bcc2238b2e80a7027c3694007800e014a085c0ff04e9042653b8a2b02b629aa082c18903160d5403f40fd86fa123a07dc33b0ee102d605a8bff17e100ee39d873700761d1a067c0b9103d026e0408267019d0006000809a81ef000416140f580020a52078c001042903a600083d081cf00041cc40e5800236f2070c00104ad017e000805e81b3000434f40d380020aca067c00109c503360008232818f00040d440c380021392060c0010e0901a60008068817f000433a40b58002319a056c0010569027e000809e8157000463940a380021362047c0010b91023600084b880fb0004288406b866e2082030c37d0e8901662d1873280ab032c127405384de2dfa013c0270e5d012605580590ed5011e0818c3c805f00bc3b84045820617a201ecb7901661c64008807d032900ee08687328067217c05487f2805f1dec1fc8772805b13ec1e3402786661cda011c33b0f7900860fa81c080170954051400789320a82002c42d0b8d00060138021000a001c0008d130845001e000800b175600844e0847f11ee0f344e883710752001c253844f08aa138411c85590dbe22aa005c0490003009c010800500422514000800b000e101462483db00aa11fc010802d13a20e3c011845108aa036407b80fd01e223dc4c9890d011e07c401782a7055a076c4b9402d800e1b1a005c021000e1144227800b020a030a005c00b0042001c23a894d019a00f2005c021000e11fc228845309be1c840678383020a039c0058881018e229444d802d06c6011c1be8001071a2502016c9b70aba2622013c007017e00ec01b84ff0a16113c2288d030216243c388870d0e1e11f44e940218042001c27f84a709ee166c060402180421c4c01684df004300845d58ce50066001c22786c700a6008467a83a7008a115455e8027004202bc07d4021804200cc02281bf005a001c16a4021894e13840108049800e344c363402d894e13fc2cd802d000e11fc22789d312be11640c94021894e13fc2cd802d074e05140104033800e129c27f859b04f1009e3958741016a18b2010c0070e8e16a43a0400b81d2258c0f78964800f1c0c00384ff09ee0184003802100d613fc27b80fd004d001e003800b004201ac27f84f70ad61a4c64b86dc801700842b38ce4800f001c010802b09fe13dc26f800b0ad5001e25384e1004201ac2b380330d52001a019c021009214cc019845108a600ac1c2806b08fe0dc4309840701b20ea430f8bdd0e820aa4046844511c202b449e4033809225f4010802b128a129c270847f08a2114c1c289b9071200cc000806b0aaa008c2b3899301ca2f540f782a70bc2061c0ab8973188a0ab44864049804200ac024802101ee101a024c4ff09ee03d403084a7181600b427f84f701ea15ac035844f08aa012455e8741008a1afa024c0f5004200ac06984ff09ee15ac23d845108a60e14035855508fe008c22786a70e821d0c3a28731098233b42d3800101c21d2402283a70e56231c0da849112b2195c1c48b5900922dfc2df40e181c2039447540f581ea0082013c6a9004d03d6015800a8043008445f40e983ce07944bb402181d20082066c9d10886272a010c021020a03d2010c06b004203343a0402189fe13dc2b4820500d6129c60580210fde09c4016890f0ea6169c3aa4105820a25042208944820b11141cd40cd808a0e9c03584ff08aa13dc0de856909be23f4066844712b6346c46640cd819a18b439640f580d61d02074cc0101ea306c0b840d381a625440f5895281cf039c2568940819b11fc1b886ec80d703a458880e900d60414066810500d603a41d38cd909621a0a082c0e900d603dc0158406819b336406640e989fe13dc2b689bb09fe13dc2b68cb100d712bc28580e9020a10740358751008a0e72082c3a7028903a61bf83a717ba042411d40e781d2039c49940fb9292249c09488d281a7)))) (q (q (ReplayFast.packedGroup 6 0x2c4143810710b100060138003001233240228871020614940028c7b005e30a421380e70152317c1db80070c96205c3158547000211a453583711936336a022ccc9004e0014001819f01ce000c0048191015229dc4dd8c9703c100be5c08003006600ba002c027000614940198ccd000a00be5f9802e800b01140028ccd060e009c001800900be103403b405f804e000c004804503220014666830708f2067c292805f1992215c40a80a90a8e000453b405f98f614945f9800300120cec1428857044e21d467580db0ac5011642c887d000a31ec3d581b5006622142998427004e000c004852501522fcc4388007102e151c4d38001038a29fa002cccd060e11e40138003001200cc002888510fe20b429a8287130e2122002c033004e000c666831f008a0c1c299842708f2067c00485250afe064402f88371062158c34b86950c56175441380a9000a09240a78155105620a407f806d0a8a00ac1dd80b3015a08ba02fc003001206440198045084e15fc1438101187e186c2eb815100da017c1ae84d10db209ec06c812e80bf00240c8819f160d01162bf8329016a010a013c52517e601140138738808b109c29940278e7e009c5d9873a804f00cc3a587410c9a16d436d866102e6011439e802708f21d12013c545065200cc3a58525199a00ac2b48b7b08f61d0c1738491038e1cac2768c7b004d011626383d508f20112019c02900e234843a3883300060024080888103220c2c143885f006610dc02f89af0fa60ca460140719b8a01c40cf80090052348443b8747020602945e98c3b01022202043c03314ed01de00280e680e300a4001834d0a0a1d1a014c02900ee330400187390e7a1554014821d07fa034c2988077010e000c39b834d068e01c421380fd0e7d034e03b80290006034c1a68be70e89034e01480fb010f00a403b8131000604341a9873280ef00a40018555028100a62aa821d010e045c04384cf001203d428b85551982101439d873d0a620ed409086770ce21cdc39787390afa0a1c03b80d30e8a073c5aa820d033e133c2bf832901b2291446d844501de0d0452d8307061e137c24183a7005104861da82d90d4a1ccc4c7898b11d218fc5e741178aaa33041ba40f5801206440cf8555010e045c5b482d907222bf2043c5a9010e29b42aa80f5033e16a443181178152316453b8c971619042608f804915a502b6056835a81f7000c39b40ad8a8e02b2067cc33111d01ae19e806a8047008c3eb408d80d2127404640cd83be080a05dcbab007902060c88ad280f3033c436406f97fe0304040405980b21d2a017c87b110a00243fb830710c60016054800480131dc43bb8009005e01bc3bf82eb0eed01be690805780ae1dc40048777005f155c21e8cc9005e1014392843716a500263b8800900de1dd43bb876f07261c940cf81370ec2148c05480cd088e29da037c0090ef63304200877e80131dc43bb877307ee1dd4037876f001211e403c877880df1dc43bd876f0ee614c43bb877507ee10a407e87790b5230cc3bf405b84be0202006cb1101f6084418184fb0b1e084405d800d02fa01bc00680bb069a084407d83030516140c13c8d150c42016a05dc21101f60c0c0a185850516003411e83b3017503ee006800f82f2067a006c1430422337464a8c37197203ec02e8d0b0526003400784cd0a1e140c5888d13049e0e1c0fe8cac806f160401b40e580d2127407240e982ae04f408481270255015600880170aa60152053c5a70e8100261ed8d21066203a408b80a704ba0dec1b2845d027e0fdc247853700121e5208bc53b06fa0cc407483f7091e04fa074c7890b4e1e2a066c43104c9031e144820d098a07244b486690c16198c0b285b68083010437540498092162204fc581013d02ee06680e8814f1e5c2d387988123066414d40418082000c654404195d601041488003018d010602085cd01e605fc0cd40418b9a010450f8129160a03cc0644041822e173402089bb0689010608b85cd16f2054c0488121029a0b1c15580dd0176173c308816700820b3c0f381ef025a18e4053829c8083045c02085cc82cf045c2e68b7902a6024409080bb0b9e184406e82ab02ce07b416780418aba325c020416795da04a4505415393da04a455a412196f2072a089c003033d03ee0ba81528163221419e833506761f344168c83102d01861768882808b018439c4009881a03ec3a588630862000c022800902ce1dfa004c003023e0484666831f0012044c05841218d8610fc4d540fb8e96048407d800310c6115c3bf819f0896059c6668479060e2214081843118be19442ec864d000615ec2068191000a2b4c0a880a919361fe43cf880703860e4c26181e915dd059e0818003033e16c40c88ad30e32145453b40fb90c610c40018211033e048418e8c9101f60f12090c863050222642ef885281f70e9c09040e781ce059c20b885881cf059c0988859033e1dc46238ccd060e11e442b873b10ba210c5af8047020614d40b78c9b01f61f1c073881082cf059c43140e78182007407341679a42059a0b4cd410335059e42b816710b6029422587e70cee2044142839110be15ec183831d0f4e330419f83b105e1059e39d885700061dc433b839105b22e040818d5f17a504c6001873a825704c458140b396f2325c0598c2507dd02c60cf8561023e) (q (ReplayFast.packedGroup 6 0xc6459d803f167e01540ac8adf16f2049c547403f902e0cdc19d87cd0cd6026201dc001028100ce33b8010806301843a0401d83b20afa00bc4e70d96007200ac015033e005a00eca411561005e00e80150062001c0048065002e0314654836e802f007400383c5000e019400e8015006200245bc8097002d00c60188015033d00c600380150012008c00e80df195203a200ac003000d004e008800100620044267839100d62f240ad8013002a04ea018c1110d5500060008bc2805304e424d402382ae02ea010c0910e61001601880050a0a00a2002c0050a0a014401880090046010c1458505110a00240cf8a6d10a601c45e840058062141400280210a0a12a405a8217110a1344004874b033e29b4013804b08722c0460c82930119001628284a9016a1ed42688247001215541538547009a2234019883704161fdc143800518ba1d2a018c59500120cd419e833b006220b402888170b0a00ea018c009066a18742d3833b067a16540188051008a00ee05a8033804e176a005c1571952018c005815d1a5a080a005c00b0a0e055c04d402f84c22c3a003c0070e96029c01e4007805e001c5e98b6906ad00be5e983510e66135c39b8c0b0925001e1a9803b0a821cdc017872f0e82001c01e402f89521344017820f01ee0074634402f807a134402687410e6e169c3a587430e5619c433c85190e661c9402f83108003150410e8541099e00bc2a685490a9613cc5e9834b069a015c000845b170a1382000c001103a223c3e980b903922ae404f8c45021d00062d583fd008a00cc01f800103922ae46228b2e805f152c017886680e301c460b8304805f15042a583fb0a9600ba03ac4d1041e03dc36c4071842e01ea036c35b01820d7a000c00100f10186000806080d7000408a406980020a02033c0010249019600083f080a30004028406380020e5202fc00105e501760008d6480ab0004364404b80020c02023c00112d90116000881e807f00043ea403d80021d2201bc001087d00ce00088908063000441a402f800221b2014c0011131009e0008326804b00043fa401f8002218200ec0010645006600c801d169a0f2c54e401d879a0f245504019879e2d3a00bc0630235005600a8435002e304c6b140178022007400c8016803b0c4c39a4019886a087200bcbc30a56146c1da871d050e1fca00ac90b0021004e2d5821c8023000413c400b803e000600c8031000215540058bc309e6163421380030cee330410e80290fd21f7400a831b0011002e018811300322f0c279858d074e006400085550062330410e801103220024311800b04062de4202818900fe005c03380368017006400085550062087400881910012188c5e184f30b1a133c0058dc50afe004c034821f073e00da008c0190002155466080110439006601384010001005e01880cd012a0624032810480230dd400840018062000c0048017000211ac01340178062000c017819f1b8a000401980150fe6334c0818ccd0212020418380471936009419e80ab0f6e007406040159b8a00043f5400b801600c40018c7b00d500462028b0c8017002c00087f2801700a409c802f033e002c10e840507fe2c32005c00b002213ec2c7802f063a017a008ccc1007a0efc00a8011028100562bf805c8023000c017819f007a0efc0088017003237142bf821d008a154c02a80cb009602846248c23007e33fc0618015023e2efc17c8c3b01ce096c1218437099a023c5874045800600bc0cf82d915fa000c10e802f033e3714174808b01322d7c022811e807b002c01e40459b8a0c7461b80e70216011201ec03d008a01ae017805f833e3714084405d8a4a151403e40458422020a01ecdc5023e326c655811d063a0174109824303f60de2019c0010fd900c60008730804701ac011402f8002126a010c1230041009e00087f6804b0cec00087dc80430354004401b960e111c5a8400b800204e2003c5ab0016006c0108cc1000e18dc30c8661109e21ac16280ce800f006c00381608043006c2d58c1280373484005c5a705be161c361824705be001c11585a70dfe1bec410801b02ae16ac10685770c6e186430b8be30bde1984347800b112613140e4853d056209444b4816304a6181c0f7838b010a037424081450a32183c01282d08017026426686910a86002c026888d075e10ac05f887a80370b7c2d38007051e0cac12385870132002436185c510f6006c013820d001220845f086190bde0cac16f824706c2224c26281c90a7a2cac129860703ba01cc05b819d09cd006e10682df0d8620845f086190cc217bc3fb86ff0df602641238321044200bc00d8893098a072415880c704a2058c12982cb05920e2c03a85fa80371a4412e8485004215c400d802b070100be04c8821048e0b1c1588893004f1a44266800b017d00963048287098a08340e4853d05620944627896902c6181c129803103de0b2c049808507be0e2c05e40078b4e2da409a8b69000e169c106824705be161c13c80430a8e1fdc18684bb111a149c24480250ad606cc163829e800f16ac2d38439086a217c690874a800b06d425e85210c32185c2f685ff16c2022419f82a301c61832000c029000222043a38003001206440cf803d010d00066648001000a30a42138b81060e009c001819f001200cc08f80490102000c004882d10e2) (ReplayFast.packedGroup 4 0xc0cf8007026e0bbc002801b10b21fb40548aa28033001400c4017807a029c000874a801f00b40078029076605b400e400f801e337460c8c371a3e350405780170006016401040178012305c58f8016805b003c17b82fb00520024017802d1a0a303c00b402f8022133c34340298232007601b85ad1691003e007801500520a2c07c819f16220eac00e4029802a33746928c19186e333c69e81691a3e0004001817500420aec02c401d805a0042005c20f00ea09ec05a809b08de0d6c0d3800c8003000400a4007802a002c5bc802900e6001c2d68ca9006e01043a0819f05b6002c00e8029005e026c02e402f89f60a2c0294029800e00dc003819f001216b4017401d8b0a001c02489288017001c004819f006e16b43664007872e10941e183bb000e034400a84250a0213e401a8027139e0032003c19f0012065400e8397033e00240ca84210016001a00ec0390b06026a009c01d02bd0036006803b00060024019858500260b6401480c901e603b45478abb0086293c0b5803f167e2cec0a581471686285c1d1800101c1010e654805b0086013a006c03b00060024019858500260b6401480c901e603b40068abb007e293c654804f00aa010e05a8176807f05940b58adf00aa2cfa014c03b00660b64009800300122bf402380290322))) (q (ReplayFast.packedGroup 3 0x1c1e9800d000a002c61b8c170026140c27d8007001a273c58f4005800e019c0028751074900660048011000e00640098ca90e32105200cc007001a2fb46828c2701ae052416d88590062006200dc00b06bd0036003801d00360034001819f0ea20f1200ec00d004d006e38c8006801b0054108800d1922006c00e801f0fda147c42c401f801a000c00a8009033e006c1088c91003a0644581401d8006067c004806100d206442d38a77004a02a400f401b801a348c00a400d8036003400a40078006001a00dc003003a005400382ef033e0c1c004802300de004c0028c791546006c58386cf0fd9007600a802b060e) (q (ReplayFast.packedGroup 2 0x5400383d3001a001400d8011000e00141778067001a0d7c00582f90012004c007813306de34142b8848501d603c464d4013800e00141778067001600240068c2706dd002e0028bff001a01b2002c0070e3200640048011000e0f4c006800505ea01bc0098d05013a309c07285710956028a002c0090022) (ReplayFast.packedGroup 0 0x5c08980030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19845 : (runProg 6 (evenMask 217) (s19845,get4 s19845 0) p19845).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h32 h47 h64 h78 h90 h96 h102 h104 h106 h111 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u120 (R u117 (R u102 Z2782 102) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s19845 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5387 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1013 68),Z6783,(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2264,Z3568⟩,⟨⟨(R (R Z332 u72 72) u103 103),(R (R (R Z5635 u32 32) u96 96) u112 112),(R (R Z332 u72 72) u103 103),(R (R Z332 u72 72) u103 103)⟩,⟨(R (R Z1229 u72 72) u96 96),Z7096,(R (R Z1229 u72 72) u96 96),(R (R Z1229 u72 72) u96 96)⟩,(R Z2692 u56 56),Z3868⟩,⟨⟨Z602,Z6176,Z602,Z602⟩,⟨Z1497,Z7449,Z1497,Z1497⟩,(R u121 Z2937 121),(R (R Z4468 u32 32) u96 96)⟩,⟨⟨Z742,(R (R Z6484 u47 47) u111 111),Z742,Z742⟩,(R (R Z1813 u100 100) u103 103),(R u121 (R u117 Z3142 117) 121),(R (R Z5005 u103 103) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5442 u32 32) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1076,(R (R Z6866 u47 47) u111 111),Z1076,Z1076⟩,(R Z2345 u111 111),Z3611⟩,⟨⟨(R u65 Z428 65),(R (R Z5754 u106 106) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1311,Z7141,Z1311,Z1311⟩,(R u53 Z2732 53),(R Z3976 u78 78)⟩,⟨⟨(R Z649 u78 78),Z6258,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z7558 u47 47) u111 111),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,(R u57 Z2955 57),Z4730⟩,⟨⟨(R (R (R Z809 u72 72) u96 96) u112 112),Z6549,(R (R (R Z809 u72 72) u96 96) u112 112),(R (R (R Z809 u72 72) u96 96) u112 112)⟩,(R u104 (R u102 Z1954 102) 104),(R (R Z3261 u111 111) u128 128),(R (R Z5089 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z5584,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1126 u118 118),Z6936,(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R u64 Z2466 64),Z3719⟩,⟨⟨Z523,Z5958,Z523,Z523⟩,⟨Z1391,Z7261,Z1391,Z1391⟩,(R u53 Z2817 53),(R (R Z4202 u32 32) u96 96)⟩,⟨⟨Z666,Z6330,Z666,Z666⟩,⟨(R Z1576 u32 32),(R (R Z7724 u47 47) u111 111),(R Z1576 u32 32),(R Z1576 u32 32)⟩,(R u121 Z3026 121),(R (R (R (R Z4831 u32 32) u78 78) u96 96) u112 112)⟩,⟨⟨(R Z914 u90 90),Z6674,(R Z914 u90 90),(R Z914 u90 90)⟩,(R u121 Z2126 121),Z3357,(R (R Z5222 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1164,Z7053,Z1164,Z1164⟩,(R Z2609 u118 118),Z3789⟩,⟨⟨(R u4 Z557 4),Z6110,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1450,Z7353,Z1450,Z1450⟩,(R (R u120 (R Z2907 u118 118) 120) u128 128),(R (R (R Z4432 u32 32) u96 96) u106 106)⟩,⟨⟨Z711,Z6394,Z711,Z711⟩,Z1605,Z3086,(R (R (R Z4939 u32 32) u90 90) u96 96)⟩,⟨⟨Z970,Z6737,Z970,Z970⟩,(R Z2210 u47 47),Z3472,(R (R (R Z5327 u32 32) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5418 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1027 53),Z6795,(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R (R Z2293 u100 100) u112 112),Z3575⟩,⟨⟨(R u4 Z346 4),(R (R Z5640 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1248 57),Z7119,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u120 Z2703 120),Z3876⟩,⟨⟨Z619,Z6206,Z619,Z619⟩,⟨Z1505,(R (R Z7471 u47 47) u111 111),Z1505,Z1505⟩,(R u121 Z2941 121),(R Z4578 u106 106)⟩,⟨⟨(R Z753 u111 111),Z6506,(R Z753 u111 111),(R Z753 u111 111)⟩,(R u4 Z1822 4),Z3183,(R Z5019 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5512 u32 32) u96 96),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1095,Z6897,Z1095,Z1095⟩,Z2349,Z3637⟩,⟨⟨Z459,(R (R Z5773 u106 106) u112 112),Z459,Z459⟩,⟨Z1346,Z7173,Z1346,Z1346⟩,(R u117 Z2743 117),(R (R (R Z4000 u32 32) u78 78) u96 96)⟩,⟨⟨Z654,(R (R Z6284 u47 47) u111 111),Z654,Z654⟩,⟨Z1553,Z7586,Z1553,Z1553⟩,(R u121 Z2977 121),(R Z4750 u78 78)⟩,⟨⟨(R u65 Z843 65),Z6562,(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R u102 Z1975 102) u118 118),(R u64 Z3270 64),(R (R Z5119 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R (R (R Z5601 u32 32) u96 96) u103 103) u112 112),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1134,(R (R Z6943 u47 47) u111 111),Z1134,Z1134⟩,Z2507,Z3735⟩,⟨⟨Z532,Z5990,Z532,Z532⟩,⟨Z1396,Z7295,Z1396,Z1396⟩,(R u53 Z2821 53),Z4248⟩,⟨⟨Z670,(R (R Z6338 u47 47) u111 111),Z670,Z670⟩,⟨Z1593,(R (R Z7763 u47 47) u111 111),Z1593,Z1593⟩,(R u121 Z3036 121),(R (R (R Z4836 u32 32) u78 78) u96 96)⟩,⟨⟨Z935,(R (R Z6680 u47 47) u111 111),Z935,Z935⟩,Z2147,Z3420,(R (R Z5238 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z5620 u32 32) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1176,Z7064,Z1176,Z1176⟩,Z2635,Z3803⟩,⟨⟨(R u4 Z566 4),Z6125,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1472,(R (R Z7367 u47 47) u111 111),Z1472,Z1472⟩,(R u57 Z2922 57),(R (R (R Z4444 u32 32) u96 96) u112 112)⟩,⟨⟨Z719,Z6412,Z719,Z719⟩,(R u65 Z1698 65),(R Z3099 u128 128),Z4965⟩,⟨⟨(R u4 Z980 4),(R (R Z6745 u47 47) u111 111),(R u4 Z980 4),(R u4 Z980 4)⟩,(R Z2236 u111 111),Z3500,(R (R (R Z5343 u32 32) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5433 u32 32) u96 96) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1058 117),Z6825,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R Z2318 u47 47),Z3586⟩,⟨⟨(R u1 Z398 1),(R (R Z5645 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),Z7126,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u53 Z2722 53),Z3880⟩,⟨⟨Z637,(R (R Z6224 u47 47) u111 111),Z637,Z637⟩,⟨Z1509,Z7490,Z1509,Z1509⟩,(R u121 Z2945 121),Z4612⟩,⟨⟨Z762,Z6517,Z762,Z762⟩,Z1871,(R (R Z3208 u118 118) u128 128),Z5035⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5516 u32 32) u96 96),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1105,Z6907,Z1105,Z1105⟩,Z2355,Z3684⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z5809,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1363,Z7192,Z1363,Z1363⟩,(R u117 Z2748 117),(R (R Z4070 u32 32) u96 96)⟩,⟨⟨Z658,Z6302,Z658,Z658⟩,⟨Z1567,Z7648,Z1567,Z1567⟩,(R u57 Z3002 57),(R (R (R (R Z4786 u32 32) u78 78) u90 90) u96 96)⟩,⟨⟨Z859,Z6614,Z859,Z859⟩,(R Z2003 u47 47),Z3319,(R (R Z5124 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z5606 u32 32) u96 96) u103 103),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1151,Z6992,Z1151,Z1151⟩,(R u121 (R u117 Z2544 117) 121),Z3741⟩,⟨⟨Z541,Z6016,Z541,Z541⟩,⟨(R Z1420 u32 32),Z7303,(R Z1420 u32 32),(R Z1420 u32 32)⟩,(R u120 (R u117 Z2836 117) 120),(R (R Z4318 u32 32) u96 96)⟩,⟨⟨Z676,Z6354,Z676,Z676⟩,⟨Z1597,(R (R Z7788 u47 47) u111 111),Z1597,Z1597⟩,(R u121 Z3040 121),(R (R Z4866 u78 78) u106 106)⟩,⟨⟨Z954,Z6694,Z954,Z954⟩,Z2157,Z3443,(R (R Z5242 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z275 u72 72) u78 78),(R (R (R Z5625 u32 32) u96 96) u112 112),(R (R Z275 u72 72) u78 78),(R (R Z275 u72 72) u78 78)⟩,⟨Z1180,Z7072,Z1180,Z1180⟩,Z2649,Z3833⟩,⟨⟨(R u68 Z581 68),Z6149,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1478,Z7419,Z1478,Z1478⟩,(R u57 Z2929 57),(R (R Z4452 u32 32) u96 96)⟩,⟨⟨(R Z730 u47 47),Z6430,(R Z730 u47 47),(R Z730 u47 47)⟩,Z1712,(R Z3103 u128 128),(R (R (R Z4981 u32 32) u96 96) u106 106)⟩,⟨⟨(R u4 Z990 4),Z6767,(R u4 Z990 4),(R u4 Z990 4)⟩,(R Z2240 u111 111),Z3542,(R (R (R Z5347 u32 32) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5437 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1065 117),Z6839,(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2328,Z3594⟩,⟨⟨(R u65 Z421 65),(R (R Z5652 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1300,(R (R Z7134 u47 47) u111 111),Z1300,Z1300⟩,(R u53 Z2727 53),Z3885⟩,⟨⟨Z641,Z6242,Z641,Z641⟩,⟨Z1519,Z7514,Z1519,Z1519⟩,(R u57 Z2951 57),(R Z4656 u112 112)⟩,⟨⟨(R Z783 u32 32),Z6526,(R Z783 u32 32),(R Z783 u32 32)⟩,(R u117 (R u102 Z1907 102) 117),(R Z3237 u47 47),Z5050⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5539 u103 103),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1114,Z6917,Z1114,Z1114⟩,Z2364,Z3710⟩,⟨⟨Z512,(R Z5842 u112 112),Z512,Z512⟩,⟨Z1374,(R (R Z7224 u47 47) u111 111),Z1374,Z1374⟩,(R (R u117 Z2752 117) u118 118),Z4092⟩,⟨⟨Z662,Z6318,Z662,Z662⟩,⟨Z1571,Z7693,Z1571,Z1571⟩,(R u57 Z3012 57),(R (R (R (R Z4827 u32 32) u78 78) u96 96) u103 103)⟩,⟨⟨Z890,Z6638,Z890,Z890⟩,(R u57 Z2095 57),Z3341,(R (R Z5201 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1158,(R (R Z7006 u47 47) u111 111),Z1158,Z1158⟩,Z2576,Z3776⟩,⟨⟨Z546,Z6062,Z546,Z546⟩,⟨(R (R Z1442 u90 90) u96 96),Z7343,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,(R u120 (R u104 Z2891 104) 120),Z4414⟩,⟨⟨Z706,Z6374,Z706,Z706⟩,(R Z1601 u96 96),(R u64 Z3069 64),(R Z4882 u78 78)⟩,⟨⟨Z966,Z6721,Z966,Z966⟩,Z2162,Z3458,(R Z5266 u103 103)⟩⟩,⟨⟨⟨Z302,(R (R Z5630 u32 32) u96 96),Z302,Z302⟩,⟨(R (R Z1208 u32 32) u56 56),Z7086,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,Z2665,Z3840⟩,⟨⟨(R u68 Z589 68),(R (R Z6158 u47 47) u111 111),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1487,Z7435,Z1487,Z1487⟩,(R u121 Z2933 121),(R (R Z4464 u32 32) u96 96)⟩,⟨⟨Z734,Z6454,Z734,Z734⟩,(R (R Z1762 u100 100) u106 106),(R u57 (R u53 Z3116 53) 57),(R (R Z4986 u32 32) u96 96)⟩,⟨⟨(R u68 Z1006 68),Z6775,(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2245,Z3547,(R (R Z5372 u90 90) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5396 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1015 68),Z6784,(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2278,Z3569⟩,⟨⟨(R u4 Z339 4),(R (R (R Z5636 u32 32) u96 96) u112 112),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1235,Z7098,Z1235,Z1235⟩,(R u120 Z2693 120),Z3873⟩,⟨⟨Z603,Z6178,Z603,Z603⟩,⟨Z1498,(R (R Z7450 u47 47) u111 111),Z1498,Z1498⟩,(R u121 Z2938 121),(R (R Z4528 u103 103) u112 112)⟩,⟨⟨Z743,Z6494,Z743,Z743⟩,(R (R Z1814 u100 100) u103 103),(R u121 (R u117 Z3148 117) 121),(R Z5011 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5501,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1082,Z6874,Z1082,Z1082⟩,Z2346,Z3613⟩,⟨⟨(R u65 Z430 65),(R (R Z5761 u106 106) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1313,(R (R Z7142 u47 47) u111 111),Z1313,Z1313⟩,(R u53 Z2735 53),(R (R (R Z3997 u32 32) u78 78) u96 96)⟩,⟨⟨(R Z650 u78 78),Z6273,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),Z7574,(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,(R u57 Z2956 57),Z4732⟩,⟨⟨(R (R (R (R Z810 u72 72) u78 78) u96 96) u112 112),Z6554,(R (R (R (R Z810 u72 72) u78 78) u96 96) u112 112),(R (R (R (R Z810 u72 72) u78 78) u96 96) u112 112)⟩,(R u102 Z1959 102),(R Z3263 u111 111),(R (R Z5102 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R (R Z5598 u32 32) u96 96) u103 103) u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1127 u118 118),Z6937,(R Z1127 u118 118),(R Z1127 u118 118)⟩,Z2467,Z3724⟩,⟨⟨Z525,Z5966,Z525,Z525⟩,⟨Z1392,(R (R Z7262 u47 47) u111 111),Z1392,Z1392⟩,(R u53 Z2818 53),(R (R Z4204 u32 32) u96 96)⟩,⟨⟨Z667,Z6332,Z667,Z667⟩,⟨Z1590,(R (R Z7727 u47 47) u111 111),Z1590,Z1590⟩,(R u121 Z3027 121),(R (R (R Z4832 u32 32) u78 78) u96 96)⟩,⟨⟨(R Z915 u90 90),(R (R Z6677 u47 47) u111 111),(R Z915 u90 90),(R Z915 u90 90)⟩,(R u121 Z2128 121),Z3359,Z5233⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1169,Z7057,Z1169,Z1169⟩,(R Z2611 u118 118),Z3792⟩,⟨⟨(R u4 Z560 4),Z6112,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1469,Z7358,Z1469,Z1469⟩,(R u57 Z2914 57),(R (R Z4438 u32 32) u96 96)⟩,⟨⟨Z713,Z6402,Z713,Z713⟩,(R u1 Z1663 1),Z3092,(R (R Z4945 u90 90) u112 112)⟩,⟨⟨(R u4 Z973 4),Z6738,(R u4 Z973 4),(R u4 Z973 4)⟩,(R Z2212 u47 47),Z3475,(R Z5339 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5429,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1032 53),Z6802,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R (R (R Z2294 u100 100) u106 106) u112 112),Z3579⟩,⟨⟨(R u4 Z351 4),(R (R Z5641 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1274 121),Z7123,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u120 Z2710 120),Z3877⟩,⟨⟨Z620,Z6213,Z620,Z620⟩,⟨Z1506,Z7479,Z1506,Z1506⟩,(R u121 Z2942 121),(R Z4596 u112 112)⟩,⟨⟨(R Z754 u111 111),Z6513,(R Z754 u111 111),(R Z754 u111 111)⟩,(R u4 Z1828 4),Z3203,(R Z5020 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5513 u32 32) u96 96),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1098,(R (R Z6898 u47 47) u111 111),Z1098,Z1098⟩,Z2351,Z3641⟩,⟨⟨Z461,(R Z5776 u106 106),Z461,Z461⟩,⟨Z1347,Z7179,Z1347,Z1347⟩,(R u117 Z2744 117),(R (R Z4010 u78 78) u106 106)⟩,⟨⟨Z655,Z6286,Z655,Z655⟩,⟨Z1564,Z7588,Z1564,Z1564⟩,Z2999,(R (R (R Z4755 u32 32) u78 78) u96 96)⟩,⟨⟨(R u65 Z845 65),Z6564,(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R Z1998 u40 40) u47 47),(R u64 Z3276 64),(R (R (R Z5120 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z5602 u32 32) u96 96) u103 103),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1135,Z6967,Z1135,Z1135⟩,(R u57 (R u53 Z2512 53) 57),Z3737⟩,⟨⟨Z535,Z5994,Z535,Z535⟩,⟨Z1397,Z7296,Z1397,Z1397⟩,(R u53 Z2822 53),(R (R (R Z4262 u32 32) u90 90) u96 96)⟩,⟨⟨Z671,(R (R Z6340 u47 47) u111 111),Z671,Z671⟩,⟨Z1594,Z7771,Z1594,Z1594⟩,(R u121 Z3037 121),(R (R (R Z4837 u32 32) u78 78) u96 96)⟩,⟨⟨Z938,Z6682,Z938,Z938⟩,Z2149,Z3422,(R (R Z5239 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z5622 u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1177,(R (R Z7065 u47 47) u111 111),Z1177,Z1177⟩,Z2639,Z3806⟩,⟨⟨(R u68 Z574 68),Z6126,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1473,(R (R Z7392 u47 47) u111 111),Z1473,Z1473⟩,(R u57 Z2926 57),(R (R Z4446 u32 32) u96 96)⟩,⟨⟨Z722,Z6414,Z722,Z722⟩,(R u65 Z1700 65),(R Z3100 u128 128),(R (R Z4966 u32 32) u96 96)⟩,⟨⟨(R u4 Z982 4),Z6749,(R u4 Z982 4),(R u4 Z982 4)⟩,(R Z2237 u111 111),Z3505,(R (R (R Z5344 u32 32) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5434 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1059 117),Z6830,(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R Z2319 u47 47),Z3589⟩,⟨⟨(R u1 Z402 1),(R (R Z5646 u32 32) u96 96),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1280 121),Z7128,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u53 Z2724 53),Z3881⟩,⟨⟨Z638,Z6226,Z638,Z638⟩,⟨Z1510,Z7492,Z1510,Z1510⟩,Z2946,Z4642⟩,⟨⟨(R Z779 u32 32),Z6518,(R Z779 u32 32),(R Z779 u32 32)⟩,(R u53 Z1885 53),(R Z3209 u118 118),(R Z5040 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5518 u32 32) u96 96),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1108,Z6908,Z1108,Z1108⟩,Z2358,Z3686⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z5821 u112 112),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1367,Z7193,Z1367,Z1367⟩,(R u117 Z2749 117),(R (R Z4072 u32 32) u96 96)⟩,⟨⟨Z659,Z6306,Z659,Z659⟩,⟨Z1568,Z7656,Z1568,Z1568⟩,(R u57 Z3003 57),(R (R (R Z4800 u32 32) u78 78) u96 96)⟩,⟨⟨Z864,(R (R Z6618 u47 47) u111 111),Z864,Z864⟩,Z2083,Z3331,(R (R Z5125 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z5607 u32 32) u96 96) u103 103),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1155,Z6997,Z1155,Z1155⟩,(R u121 (R u117 Z2550 117) 121),Z3756⟩,⟨⟨Z543,(R (R Z6018 u47 47) u111 111),Z543,Z543⟩,⟨Z1429,(R (R Z7304 u47 47) u111 111),Z1429,Z1429⟩,(R u117 Z2843 117),Z4364⟩,⟨⟨Z677,Z6358,Z677,Z677⟩,⟨Z1598,(R (R Z7843 u47 47) u111 111),Z1598,Z1598⟩,(R u121 Z3041 121),(R (R Z4869 u78 78) u112 112)⟩,⟨⟨Z958,(R (R Z6702 u47 47) u111 111),Z958,Z958⟩,Z2158,Z3451,(R (R Z5244 u32 32) u96 96)⟩⟩,⟨⟨⟨Z281,(R (R Z5626 u32 32) u96 96),Z281,Z281⟩,⟨Z1181,Z7073,Z1181,Z1181⟩,Z2658,Z3835⟩,⟨⟨(R u68 Z583 68),Z6150,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1479,(R (R Z7420 u47 47) u111 111),Z1479,Z1479⟩,(R u121 Z2930 121),(R (R Z4458 u32 32) u96 96)⟩,⟨⟨(R Z731 u47 47),Z6434,(R Z731 u47 47),(R Z731 u47 47)⟩,Z1726,(R Z3104 u128 128),(R (R Z4982 u32 32) u96 96)⟩,⟨⟨(R u68 Z999 68),Z6768,(R u68 Z999 68),(R u68 Z999 68)⟩,(R Z2241 u111 111),Z3543,(R (R (R Z5349 u32 32) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5438 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1067 117),Z6844,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2330,Z3595⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5710 u103 103) u106 106) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1302,Z7135,Z1302,Z1302⟩,(R u53 Z2728 53),Z3886⟩,⟨⟨(R Z646 u78 78),Z6246,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1520,Z7517,Z1520,Z1520⟩,(R u57 Z2952 57),Z4702⟩,⟨⟨(R (R (R Z805 u72 72) u78 78) u96 96),Z6534,(R (R (R Z805 u72 72) u78 78) u96 96),(R (R (R Z805 u72 72) u78 78) u96 96)⟩,(R u117 Z1914 117),(R (R Z3258 u111 111) u128 128),(R (R Z5060 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5540 u103 103),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1116,Z6923,Z1116,Z1116⟩,Z2367,Z3713⟩,⟨⟨Z514,(R Z5846 u112 112),Z514,Z514⟩,⟨Z1388,(R (R Z7245 u47 47) u111 111),Z1388,Z1388⟩,(R u53 Z2758 53),(R (R Z4138 u32 32) u96 96)⟩,⟨⟨Z663,Z6320,Z663,Z663⟩,⟨Z1572,(R (R Z7694 u47 47) u111 111),Z1572,Z1572⟩,(R u57 Z3013 57),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106)⟩,⟨⟨Z897,(R (R Z6642 u47 47) u111 111),Z897,Z897⟩,(R u121 Z2121 121),Z3351,(R Z5205 u90 90)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z5611 u32 32) u96 96) u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1160,Z7027,Z1160,Z1160⟩,Z2582,Z3780⟩,⟨⟨(R u4 Z551 4),Z6081,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1443 u90 90) u96 96),Z7344,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,(R u120 Z2892 120),Z4416⟩,⟨⟨Z707,Z6382,Z707,Z707⟩,(R Z1602 u96 96),(R u64 Z3070 64),(R (R Z4887 u78 78) u112 112)⟩,⟨⟨Z967,Z6727,Z967,Z967⟩,Z2189,Z3465,(R (R Z5270 u106 106) u112 112)⟩⟩,⟨⟨⟨(R Z328 u72 72),(R (R Z5631 u32 32) u96 96),(R Z328 u72 72),(R Z328 u72 72)⟩,⟨(R u120 Z1212 120),Z7087,(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2666,Z3854⟩,⟨⟨(R u68 Z590 68),(R (R Z6160 u47 47) u111 111),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1490,Z7440,Z1490,Z1490⟩,(R u121 Z2934 121),(R (R Z4465 u32 32) u96 96)⟩,⟨⟨Z736,Z6474,Z736,Z736⟩,Z1765,(R u57 (R u53 Z3122 53) 57),(R (R Z4988 u32 32) u96 96)⟩,⟨⟨(R u68 Z1008 68),(R (R Z6776 u47 47) u111 111),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2246,Z3550,(R (R Z5373 u90 90) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5402 u90 90) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1016 68),Z6789,(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R (R (R Z2289 u100 100) u106 106) u112 112),Z3572⟩,⟨⟨(R u4 Z340 4),(R (R (R Z5637 u32 32) u96 96) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1239 57),Z7108,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u120 Z2697 120),Z3874⟩,⟨⟨Z609,Z6182,Z609,Z609⟩,⟨Z1499,Z7457,Z1499,Z1499⟩,(R u121 Z2939 121),(R Z4546 u103 103)⟩,⟨⟨Z745,Z6498,Z745,Z745⟩,(R Z1815 u100 100),(R u121 (R u117 Z3149 117) 121),(R Z5013 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z5510 u32 32) u96 96) u103 103),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1088,(R (R Z6878 u47 47) u111 111),Z1088,Z1088⟩,(R Z2347 u111 111),Z3620⟩,⟨⟨(R u65 Z431 65),(R (R Z5769 u106 106) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1314,(R (R Z7155 u47 47) u111 111),Z1314,Z1314⟩,(R u53 Z2736 53),(R (R (R Z3998 u32 32) u78 78) u96 96)⟩,⟨⟨Z651,Z6278,Z651,Z651⟩,⟨(R (R Z1550 u78 78) u96 96),Z7579,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,(R u121 Z2973 121),(R (R (R Z4738 u32 32) u78 78) u96 96)⟩,⟨⟨(R u1 Z814 1),(R (R Z6558 u47 47) u111 111),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u104 (R u102 Z1961 102) 104),(R u64 Z3265 64),(R (R (R Z5116 u32 32) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z5599 u32 32) u96 96) u103 103),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1128 u118 118),Z6941,(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R u64 Z2470 64),Z3729⟩,⟨⟨Z526,Z5970,Z526,Z526⟩,⟨Z1393,(R (R Z7287 u47 47) u111 111),Z1393,Z1393⟩,(R u53 Z2819 53),(R Z4226 u112 112)⟩,⟨⟨Z668,Z6334,Z668,Z668⟩,⟨Z1591,Z7737,Z1591,Z1591⟩,(R u121 Z3028 121),(R (R (R Z4833 u32 32) u78 78) u96 96)⟩,⟨⟨(R Z916 u90 90),(R (R Z6678 u47 47) u111 111),(R Z916 u90 90),(R Z916 u90 90)⟩,(R Z2131 u106 106),Z3382,(R (R (R Z5236 u32 32) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5617 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1172,Z7058,Z1172,Z1172⟩,Z2613,Z3799⟩,⟨⟨(R u4 Z563 4),Z6114,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1470,(R (R Z7359 u47 47) u111 111),Z1470,Z1470⟩,(R u57 Z2917 57),(R (R Z4440 u32 32) u96 96)⟩,⟨⟨Z716,Z6406,Z716,Z716⟩,(R u65 Z1689 65),Z3094,(R Z4951 u90 90)⟩,⟨⟨(R u4 Z976 4),Z6739,(R u4 Z976 4),(R u4 Z976 4)⟩,Z2219,Z3489,(R (R (R (R Z5341 u32 32) u90 90) u96 96) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5430,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1038 53),Z6814,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2295,Z3583⟩,⟨⟨Z387,(R (R Z5642 u32 32) u96 96),Z387,Z387⟩,⟨(R u121 Z1276 121),Z7124,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2716 u100 100),Z3878⟩,⟨⟨Z622,Z6218,Z622,Z622⟩,⟨Z1507,(R (R Z7480 u47 47) u111 111),Z1507,Z1507⟩,(R u121 Z2943 121),Z4600⟩,⟨⟨(R Z755 u111 111),Z6514,(R Z755 u111 111),(R Z755 u111 111)⟩,(R u4 Z1833 4),(R (R Z3205 u118 118) u128 128),(R Z5029 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1101,Z6901,Z1101,Z1101⟩,Z2352,Z3682⟩,⟨⟨Z462,(R Z5797 u112 112),Z462,Z462⟩,⟨Z1349,Z7184,Z1349,Z1349⟩,(R u117 Z2745 117),(R (R Z4022 u78 78) u112 112)⟩,⟨⟨Z656,Z6294,Z656,Z656⟩,⟨Z1565,Z7601,Z1565,Z1565⟩,(R u57 Z3000 57),(R (R Z4758 u78 78) u106 106)⟩,⟨⟨(R u65 Z849 65),Z6581,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z2001 u40 40) u47 47),(R u64 (R (R Z3286 u32 32) u56 56) 64),(R (R Z5121 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z5603 u32 32) u96 96) u103 103),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1137,Z6978,Z1137,Z1137⟩,(R u57 (R u53 Z2518 53) 57),Z3738⟩,⟨⟨Z538,Z6010,Z538,Z538⟩,⟨Z1398,Z7297,Z1398,Z1398⟩,(R u120 (R u117 Z2833 117) 120),(R (R (R Z4264 u32 32) u90 90) u96 96)⟩,⟨⟨Z672,Z6342,Z672,Z672⟩,⟨Z1595,Z7772,Z1595,Z1595⟩,(R u121 Z3038 121),(R (R Z4858 u78 78) u103 103)⟩,⟨⟨Z940,(R (R Z6690 u47 47) u111 111),Z940,Z940⟩,Z2151,Z3424,(R (R (R Z5240 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨Z228,(R (R Z5623 u32 32) u96 96),Z228,Z228⟩,⟨Z1178,Z7068,Z1178,Z1178⟩,Z2645,Z3823⟩,⟨⟨(R u68 Z577 68),Z6130,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1474,Z7407,Z1474,Z1474⟩,(R u57 Z2927 57),(R (R Z4448 u32 32) u96 96)⟩,⟨⟨(R Z728 u47 47),Z6416,(R Z728 u47 47),(R Z728 u47 47)⟩,(R u65 Z1703 65),(R Z3101 u128 128),Z4978⟩,⟨⟨(R u4 Z984 4),Z6760,(R u4 Z984 4),(R u4 Z984 4)⟩,(R Z2238 u111 111),Z3531,(R (R (R (R Z5345 u32 32) u90 90) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5435 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1062 117),Z6835,(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2320,Z3591⟩,⟨⟨(R u65 Z415 65),(R (R Z5650 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1282 u90 90),Z7132,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u53 Z2725 53),Z3882⟩,⟨⟨Z639,Z6234,Z639,Z639⟩,⟨Z1517,Z7512,Z1517,Z1517⟩,(R u57 Z2949 57),(R Z4650 u112 112)⟩,⟨⟨(R Z781 u32 32),Z6519,(R Z781 u32 32),(R Z781 u32 32)⟩,(R u117 (R u102 Z1903 102) 117),Z3211,Z5046⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5519 u32 32) u96 96),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1110,Z6913,Z1110,Z1110⟩,Z2360,Z3707⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z5823,(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1368,Z7198,Z1368,Z1368⟩,(R u117 Z2750 117),(R Z4080 u103 103)⟩,⟨⟨Z660,Z6310,Z660,Z660⟩,⟨Z1569,Z7688,Z1569,Z1569⟩,(R u57 Z3010 57),(R Z4810 u78 78)⟩,⟨⟨Z882,(R (R Z6620 u47 47) u111 111),Z882,Z882⟩,(R u57 Z2086 57),Z3337,(R (R Z5126 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u72 72) u100 100),(R (R (R Z5608 u32 32) u96 96) u106 106),(R (R (R u68 Z174 68) u72 72) u100 100),(R (R (R u68 Z174 68) u72 72) u100 100)⟩,⟨Z1156,(R (R Z6998 u47 47) u111 111),Z1156,Z1156⟩,(R u121 (R u117 Z2551 117) 121),Z3763⟩,⟨⟨Z544,Z6022,Z544,Z544⟩,⟨Z1430,Z7333,Z1430,Z1430⟩,(R u117 Z2845 117),(R (R Z4370 u32 32) u96 96)⟩,⟨⟨Z678,Z6362,Z678,Z678⟩,Z1599,Z3052,(R Z4874 u78 78)⟩,⟨⟨Z961,Z6713,Z961,Z961⟩,Z2159,Z3452,(R (R Z5245 u32 32) u96 96)⟩⟩,⟨⟨⟨Z289,(R (R Z5627 u32 32) u96 96),Z289,Z289⟩,⟨Z1182,Z7078,Z1182,Z1182⟩,Z2660,Z3837⟩,⟨⟨(R u68 Z586 68),Z6153,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1481,Z7430,Z1481,Z1481⟩,(R u121 Z2931 121),(R (R Z4460 u32 32) u96 96)⟩,⟨⟨Z732,(R (R Z6438 u47 47) u111 111),Z732,Z732⟩,(R Z1734 u38 38),Z3105,(R (R Z4983 u32 32) u96 96)⟩,⟨⟨(R u68 Z1002 68),Z6769,(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2242,Z3545,(R (R (R Z5350 u32 32) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5440 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1069 117),(R (R Z6845 u47 47) u111 111),(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R Z2342 u111 111),Z3596⟩,⟨⟨(R u65 Z424 65),(R (R Z5737 u103 103) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1305,Z7137,Z1305,Z1305⟩,(R u53 Z2729 53),Z3887⟩,⟨⟨(R Z647 u78 78),Z6250,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1535,Z7522,Z1535,Z1535⟩,(R u57 Z2953 57),Z4704⟩,⟨⟨(R (R (R Z806 u72 72) u78 78) u112 112),Z6542,(R (R (R Z806 u72 72) u78 78) u112 112),(R (R (R Z806 u72 72) u78 78) u112 112)⟩,(R u117 Z1917 117),(R Z3259 u128 128),(R (R (R Z5075 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z5544 u106 106) u112 112),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R Z1124 u118 118),Z6928,(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R u102 Z2382 102),Z3716⟩,⟨⟨Z515,(R Z5852 u112 112),Z515,Z515⟩,⟨Z1389,Z7248,Z1389,Z1389⟩,(R u53 Z2760 53),(R (R Z4140 u32 32) u96 96)⟩,⟨⟨Z664,Z6322,Z664,Z664⟩,⟨Z1573,Z7695,Z1573,Z1573⟩,(R u57 Z3014 57),(R (R (R Z4829 u32 32) u78 78) u96 96)⟩,⟨⟨(R Z911 u90 90),(R (R Z6644 u47 47) u111 111),(R Z911 u90 90),(R Z911 u90 90)⟩,(R u121 Z2123 121),Z3353,(R (R Z5209 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1161,(R (R Z7031 u47 47) u111 111),Z1161,Z1161⟩,(R Z2607 u118 118),Z3786⟩,⟨⟨(R u4 Z554 4),(R (R Z6090 u47 47) u111 111),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1446 u90 90) u96 96),Z7349,(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,(R u120 (R u104 Z2895 104) 120),(R (R (R Z4426 u32 32) u96 96) u103 103)⟩,⟨⟨Z708,Z6386,Z708,Z708⟩,(R Z1603 u96 96),(R u64 Z3071 64),(R Z4896 u78 78)⟩,⟨⟨Z968,Z6732,Z968,Z968⟩,Z2198,Z3467,(R (R (R Z5314 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R (R Z329 u72 72) u103 103),(R (R (R Z5632 u32 32) u96 96) u112 112),(R (R Z329 u72 72) u103 103),(R (R Z329 u72 72) u103 103)⟩,⟨(R u120 Z1215 120),Z7090,(R u120 Z1215 120),(R u120 Z1215 120)⟩,Z2668,Z3861⟩,⟨⟨(R u68 Z592 68),Z6162,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1495,(R (R Z7441 u47 47) u111 111),Z1495,Z1495⟩,(R u121 Z2935 121),(R (R Z4466 u32 32) u96 96)⟩,⟨⟨Z737,Z6478,Z737,Z737⟩,Z1782,(R u57 (R u53 Z3123 53) 57),(R (R Z4989 u32 32) u96 96)⟩,⟨⟨(R u68 Z1010 68),Z6781,(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2248,Z3563,(R (R (R Z5375 u90 90) u106 106) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5411 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R (R Z6790 u47 47) u111 111),Z1023,Z1023⟩,(R (R (R Z2290 u100 100) u106 106) u112 112),Z3574⟩,⟨⟨(R u4 Z345 4),(R (R Z5638 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1242 57),Z7118,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u120 Z2699 120),Z3875⟩,⟨⟨Z615,Z6194,Z615,Z615⟩,⟨Z1500,(R (R Z7458 u47 47) u111 111),Z1500,Z1500⟩,(R u121 Z2940 121),(R (R Z4562 u106 106) u112 112)⟩,⟨⟨Z748,Z6502,Z748,Z748⟩,(R (R Z1816 u100 100) u103 103),Z3158,(R (R Z5014 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1093,Z6886,Z1093,Z1093⟩,Z2348,Z3633⟩,⟨⟨Z436,(R (R Z5772 u106 106) u112 112),Z436,Z436⟩,⟨Z1341,(R (R Z7167 u47 47) u111 111),Z1341,Z1341⟩,(R u117 Z2742 117),(R (R (R Z3999 u32 32) u78 78) u96 96)⟩,⟨⟨Z653,(R (R Z6282 u47 47) u111 111),Z653,Z653⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),Z7580,(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,(R u121 Z2974 121),(R (R Z4744 u78 78) u112 112)⟩,⟨⟨(R u65 Z840 65),(R (R Z6560 u47 47) u111 111),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u104 (R u102 Z1965 102) 104),(R u64 Z3267 64),(R (R (R Z5117 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z5600 u32 32) u96 96) u103 103),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1129,Z6942,Z1129,Z1129⟩,(R u64 Z2473 64),Z3733⟩,⟨⟨Z529,Z5986,Z529,Z529⟩,⟨Z1394,Z7293,Z1394,Z1394⟩,(R u53 Z2820 53),Z4246⟩,⟨⟨Z669,Z6336,Z669,Z669⟩,⟨Z1592,(R (R Z7751 u47 47) u111 111),Z1592,Z1592⟩,(R u121 Z3029 121),(R (R (R Z4835 u32 32) u78 78) u96 96)⟩,⟨⟨Z917,(R (R Z6679 u47 47) u111 111),Z917,Z917⟩,Z2145,Z3417,(R (R (R Z5237 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1175,Z7059,Z1175,Z1175⟩,Z2623,Z3801⟩,⟨⟨(R u4 Z564 4),Z6118,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1471,Z7366,Z1471,Z1471⟩,(R u57 Z2921 57),(R (R (R Z4442 u32 32) u96 96) u112 112)⟩,⟨⟨Z717,Z6410,Z717,Z717⟩,(R u65 Z1694 65),Z3098,(R (R Z4953 u32 32) u96 96)⟩,⟨⟨(R u4 Z978 4),Z6744,(R u4 Z978 4),(R u4 Z978 4)⟩,Z2225,Z3493,(R (R (R (R Z5342 u32 32) u90 90) u96 96) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5432 u32 32) u96 96) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1053 117),Z6819,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R Z2316 u47 47),Z3585⟩,⟨⟨(R u1 Z389 1),(R (R Z5644 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R (R Z7125 u47 47) u111 111),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u53 Z2721 53),Z3879⟩,⟨⟨Z623,(R (R Z6222 u47 47) u111 111),Z623,Z623⟩,⟨Z1508,(R (R Z7483 u47 47) u111 111),Z1508,Z1508⟩,(R u121 Z2944 121),Z4604⟩,⟨⟨(R Z756 u111 111),Z6515,(R Z756 u111 111),(R Z756 u111 111)⟩,(R u4 Z1834 4),(R (R Z3206 u118 118) u128 128),Z5034⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5515 u32 32) u96 96),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1104,Z6902,Z1104,Z1104⟩,Z2354,Z3683⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5801 u112 112),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1358,(R (R Z7185 u47 47) u111 111),Z1358,Z1358⟩,(R u117 Z2747 117),(R Z4060 u90 90)⟩,⟨⟨Z657,Z6298,Z657,Z657⟩,⟨Z1566,(R (R Z7624 u47 47) u111 111),Z1566,Z1566⟩,(R u57 Z3001 57),(R (R (R Z4771 u32 32) u78 78) u96 96)⟩,⟨⟨(R u65 Z854 65),Z6610,(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R Z2002 u40 40) u47 47),(R u64 (R (R Z3290 u32 32) u56 56) 64),(R (R Z5122 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z5605 u32 32) u96 96) u103 103),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1146,(R (R Z6989 u47 47) u111 111),Z1146,Z1146⟩,(R u121 (R u117 Z2538 117) 121),Z3739⟩,⟨⟨Z540,Z6014,Z540,Z540⟩,⟨(R Z1419 u32 32),Z7298,(R Z1419 u32 32),(R Z1419 u32 32)⟩,(R u120 (R u117 Z2834 117) 120),(R (R Z4286 u90 90) u112 112)⟩,⟨⟨Z675,Z6350,Z675,Z675⟩,⟨Z1596,Z7787,Z1596,Z1596⟩,(R u121 Z3039 121),(R (R (R Z4861 u78 78) u106 106) u112 112)⟩,⟨⟨Z952,(R (R Z6692 u47 47) u111 111),Z952,Z952⟩,Z2154,Z3428,(R (R Z5241 u32 32) u96 96)⟩⟩,⟨⟨⟨Z242,(R (R Z5624 u32 32) u96 96),Z242,Z242⟩,⟨Z1179,Z7071,Z1179,Z1179⟩,Z2646,Z3830⟩,⟨⟨(R u68 Z580 68),Z6134,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1476,(R (R Z7408 u47 47) u111 111),Z1476,Z1476⟩,(R u57 Z2928 57),(R (R Z4450 u32 32) u96 96)⟩,⟨⟨(R Z729 u47 47),Z6422,(R Z729 u47 47),(R Z729 u47 47)⟩,Z1706,Z3102,(R (R (R Z4980 u32 32) u96 96) u103 103)⟩,⟨⟨(R u4 Z987 4),Z6764,(R u4 Z987 4),(R u4 Z987 4)⟩,Z2239,Z3540,(R (R (R Z5346 u32 32) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5436 u32 32) u96 96) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1064 117),(R (R Z6836 u47 47) u111 111),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R Z2321 u47 47),Z3593⟩,⟨⟨(R u65 Z418 65),(R (R Z5651 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1299,Z7133,Z1299,Z1299⟩,(R u53 Z2726 53),Z3883⟩,⟨⟨Z640,Z6238,Z640,Z640⟩,⟨Z1518,Z7513,Z1518,Z1518⟩,(R u57 Z2950 57),(R Z4652 u112 112)⟩,⟨⟨(R Z782 u32 32),(R (R Z6524 u47 47) u111 111),(R Z782 u32 32),(R Z782 u32 32)⟩,(R u117 (R u102 Z1905 102) 117),(R u64 Z3218 64),Z5049⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5520 u32 32) u96 96),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1113,(R (R Z6914 u47 47) u111 111),Z1113,Z1113⟩,Z2361,Z3708⟩,⟨⟨Z493,Z5837,Z493,Z493⟩,⟨Z1373,(R (R Z7199 u47 47) u111 111),Z1373,Z1373⟩,(R u117 Z2751 117),(R Z4084 u106 106)⟩,⟨⟨Z661,Z6314,Z661,Z661⟩,⟨Z1570,Z7689,Z1570,Z1570⟩,(R u57 Z3011 57),(R (R (R Z4813 u32 32) u78 78) u96 96)⟩,⟨⟨Z888,Z6634,Z888,Z888⟩,(R u57 Z2089 57),Z3339,(R (R (R Z5195 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1157,Z7005,Z1157,Z1157⟩,Z2560,Z3775⟩,⟨⟨Z545,Z6038,Z545,Z545⟩,⟨(R (R Z1441 u90 90) u96 96),Z7339,(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,(R u117 Z2847 117),(R (R Z4372 u32 32) u96 96)⟩,⟨⟨Z705,Z6366,Z705,Z705⟩,(R Z1600 u96 96),Z3062,(R (R Z4876 u78 78) u112 112)⟩,⟨⟨Z964,Z6716,Z964,Z964⟩,Z2161,Z3456,(R (R Z5246 u32 32) u96 96)⟩⟩,⟨⟨⟨Z301,(R (R Z5629 u32 32) u96 96),Z301,Z301⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z7079 u47 47) u111 111),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,Z2661,Z3839⟩,⟨⟨(R u68 Z587 68),Z6154,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1485,Z7434,Z1485,Z1485⟩,(R u121 Z2932 121),(R (R Z4462 u32 32) u96 96)⟩,⟨⟨Z733,Z6450,Z733,Z733⟩,(R u102 Z1744 102),(R u57 (R u53 Z3110 53) 57),(R (R (R Z4984 u32 32) u96 96) u112 112)⟩,⟨⟨(R u68 Z1004 68),Z6770,(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2243,Z3546,(R (R (R Z5351 u32 32) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5441 u32 32) u96 96),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1070,Z6852,Z1070,Z1070⟩,(R Z2344 u111 111),Z3606⟩,⟨⟨(R u65 Z427 65),(R Z5745 u103 103),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1310,Z7140,Z1310,Z1310⟩,(R u53 Z2731 53),Z3892⟩,⟨⟨(R Z648 u78 78),Z6254,(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R Z7528 u47 47) u111 111),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,(R u57 Z2954 57),Z4708⟩,⟨⟨(R (R (R (R Z808 u72 72) u78 78) u96 96) u112 112),Z6544,(R (R (R (R Z808 u72 72) u78 78) u96 96) u112 112),(R (R (R (R Z808 u72 72) u78 78) u96 96) u112 112)⟩,(R u104 (R u102 Z1952 102) 104),(R (R Z3260 u111 111) u128 128),(R Z5087 u90 90)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z5565,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1125 u118 118),(R (R Z6929 u47 47) u111 111),(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R (R (R Z2397 u78 78) u106 106) u112 112),Z3718⟩,⟨⟨Z517,Z5861,Z517,Z517⟩,⟨Z1390,(R (R Z7254 u47 47) u111 111),Z1390,Z1390⟩,(R u53 Z2762 53),Z4182⟩,⟨⟨Z665,Z6324,Z665,Z665⟩,⟨(R Z1574 u32 32),(R (R Z7702 u47 47) u111 111),(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R u57 Z3015 57),(R (R (R Z4830 u32 32) u78 78) u96 96)⟩,⟨⟨Z913,Z6673,Z913,Z913⟩,(R u121 Z2125 121),Z3355,(R Z5215 u112 112)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R (R Z5614 u32 32) u96 96) u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1163,Z7038,Z1163,Z1163⟩,(R Z2608 u118 118),Z3787⟩,⟨⟨(R u4 Z555 4),Z6106,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1447,(R (R Z7350 u47 47) u111 111),Z1447,Z1447⟩,(R u120 (R u104 Z2904 104) 120),(R (R (R Z4430 u32 32) u96 96) u106 106)⟩,⟨⟨Z710,(R (R Z6390 u47 47) u111 111),Z710,Z710⟩,(R Z1604 u96 96),Z3072,(R (R Z4924 u32 32) u96 96)⟩,⟨⟨Z969,Z6733,Z969,Z969⟩,Z2204,Z3469,(R Z5326 u90 90)⟩⟩,⟨⟨⟨(R (R Z330 u72 72) u103 103),(R (R (R Z5633 u32 32) u96 96) u112 112),(R (R Z330 u72 72) u103 103),(R (R Z330 u72 72) u103 103)⟩,⟨(R u120 Z1221 120),(R (R Z7092 u47 47) u111 111),(R u120 Z1221 120),(R u120 Z1221 120)⟩,Z2669,Z3866⟩,⟨⟨Z599,Z6170,Z599,Z599⟩,⟨Z1496,Z7444,Z1496,Z1496⟩,(R u121 Z2936 121),(R (R Z4467 u32 32) u96 96)⟩,⟨⟨Z739,(R (R Z6482 u47 47) u111 111),Z739,Z739⟩,Z1805,(R u121 (R u117 Z3136 117) 121),(R (R Z4990 u32 32) u96 96)⟩,⟨⟨(R u68 Z1012 68),Z6782,(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2254,Z3566,(R (R Z5379 u90 90) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19845 ok19845)
