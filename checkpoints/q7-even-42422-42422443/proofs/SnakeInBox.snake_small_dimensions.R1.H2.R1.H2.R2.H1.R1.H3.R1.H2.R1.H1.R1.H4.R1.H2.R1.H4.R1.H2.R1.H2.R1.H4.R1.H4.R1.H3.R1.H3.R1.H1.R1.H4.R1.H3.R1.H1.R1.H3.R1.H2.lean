import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s28068 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490135) (lf 155653) (lf 155653)) (node (lf 15503532199) (lf 98962086723612) (lf 15503532199) (lf 15503532199)) (node (lf 5973352521) (lf 1117015860944044108) (lf 5973352521) (lf 5973352521)) (node (lf 1958115) (lf 8560027918612425900046) (lf 1958115) (lf 1958115))) (node (node (lf 1138699) (lf 3473791) (lf 1138699) (lf 1138699)) (node (lf 8707709974640019669132) (lf 1080990361923141660) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1080987069898670280) (lf 1080989262411497562) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1085497268139327664) (lf 6936696432321592819738) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14161191059) (lf 1135002772535476270) (lf 14161191059) (lf 14161191059)) (node (lf 103915996881045) (lf 1008901980485681198) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101272217) (lf 1022431474555158548) (lf 15101272217) (lf 15101272217)) (node (lf 113643491687329514818043960) (lf 114361557975096) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 4093878299) (lf 1135024762163740679) (lf 4093878299) (lf 4093878299)) (node (lf 12685107373) (lf 9150666023434607001652) (lf 12685107373) (lf 12685107373)) (node (lf 9003074083391570215076) (lf 15235334214) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3227927))) (node (node (node (lf 1335435) (lf 3440993) (lf 1335435) (lf 1335435)) (node (lf 7046897705) (lf 1116994970222805020) (lf 7046897705) (lf 7046897705)) (node (lf 6107521091) (lf 8265105228598277226574) (lf 6107521091) (lf 6107521091)) (node (lf 7315693645) (lf 107761669537806) (lf 7315693645) (lf 7315693645))) (node (node (lf 42334217805837) (lf 113258757996572) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403519221927) (lf 9150395803058917769260) (lf 131403519221927) (lf 131403519221927)) (node (lf 14161584277) (lf 8855473106447699329120) (lf 14161584277) (lf 14161584277)) (node (lf 2023651) (lf 103364830920736) (lf 2023651) (lf 2023651))) (node (node (lf 1252047976952643590) (lf 102263507484730) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1107986675349635222) (lf 1144009971320176686) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 6510190621) (lf 1022418280818081818) (lf 6510190621) (lf 6510190621)) (node (lf 2056379) (lf 8560181070686570725444) (lf 2056379) (lf 2056379))) (node (node (lf 14966595727) (lf 1144037459580928096) (lf 14966595727) (lf 14966595727)) (node (lf 12685025441) (lf 927843783860142138) (lf 12685025441) (lf 12685025441)) (node (lf 66528037642343) (lf 6493893502061884063756) (lf 66528037642343) (lf 66528037642343)) (lf 3162407))) (node (node (node (lf 188423) (lf 3457387) (lf 188423) (lf 188423)) (node (lf 11745468587) (lf 1026933971449659420) (lf 11745468587) (lf 11745468587)) (node (lf 12322920481182758551566) (lf 9298239990318203011150) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8523735143) (lf 738671706910261268) (lf 8523735143) (lf 8523735143))) (node (node (lf 13892968591) (lf 138546786828293) (lf 13892968591) (lf 13892968591)) (node (lf 16174686383) (lf 963864884297777196) (lf 16174686383) (lf 16174686383)) (node (lf 12618104419557713788950) (lf 9372081032898448162936) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16980582645) (lf 11006361636) (lf 16980582645) (lf 16980582645))) (node (node (lf 3825475609) (lf 1144016568860000314) (lf 3825475609) (lf 3825475609)) (node (lf 12416622761) (lf 9371783757939645825076) (lf 12416622761) (lf 12416622761)) (node (lf 6510223393) (lf 936838889090973732) (lf 6510223393) (lf 6510223393)) (lf 140204511772894)) (node (node (lf 1297089471455625232) (lf 1135043454465704056) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 11953832472922519257092) (lf 1144016568389943354) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 136905372803303) (lf 6936696424625011425292) (lf 136905372803303) (lf 136905372803303)) (lf 3211577))) (node (node (node (lf 1106053) (lf 3408249) (lf 1106053) (lf 1106053)) (node (lf 33538124849165) (lf 126450683035676) (lf 33538124849165) (lf 33538124849165)) (node (lf 1712209) (lf 9371954913417183887446) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 14899380244) (lf 1974385) (lf 1974385))) (node (node (lf 14026940559) (lf 1135001673023848492) (lf 14026940559) (lf 14026940559)) (node (lf 1466515) (lf 9372080991117006307372) (lf 1466515) (lf 1466515)) (node (lf 9076798002144061571222) (lf 1022399588314824718) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986798679) (lf 7231970450385677025328) (lf 7986798679) (lf 7986798679))) (node (node (lf 50031738707987) (lf 1117005966212005966) (lf 50031738707987) (lf 50031738707987)) (node (lf 1126003273486450842) (lf 9298122882434240004148) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 811043) (lf 1022435875017654328) (lf 811043) (lf 811043)) (lf 3244301)) (node (node (lf 88255274378863047984037892) (lf 1116987273641295900) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118211393151171) (lf 1135020364117164108) (lf 118211393151171) (lf 118211393151171)) (node (lf 909421) (lf 9395748876) (lf 909421) (lf 909421)) (lf 3260741)))) (node (node (node (node (lf 155659) (lf 3277145) (lf 155659) (lf 155659)) (node (lf 15503581351) (lf 1080962874132037660) (lf 15503581351) (lf 15503581351)) (node (lf 14027399367) (lf 1080989262411497548) (lf 14027399367) (lf 14027399367)) (node (lf 1859787) (lf 8560036925811680657422) (lf 1859787) (lf 1859787))) (node (node (lf 9597722763) (lf 138547391594503) (lf 9597722763) (lf 9597722763)) (node (lf 26941189349391) (lf 1135039055815114780) (lf 26941189349391) (lf 26941189349391)) (node (lf 8855446076609906933904) (lf 1117019159478976602) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 974947) (lf 103364428267546) (lf 974947) (lf 974947))) (node (node (lf 12013756563) (lf 927840488210939956) (lf 12013756563) (lf 12013756563)) (node (lf 9002839869819446395028) (lf 9371873826633658515502) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136904298930329) (lf 1022407285433204758) (lf 136904298930329) (lf 136904298930329)) (node (lf 1121531563521933528) (lf 107764756545596) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 33537319477261) (lf 125353386082394) (lf 33537319477261) (lf 33537319477261)) (node (lf 139100906021037) (lf 9372080995515052818484) (lf 139100906021037) (lf 139100906021037)) (node (lf 108203214782563847118798886) (lf 1044959922079203408) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162395))) (node (node (node (lf 1597603) (lf 3424613) (lf 1597603) (lf 1597603)) (node (lf 15637749927) (lf 117653516156956) (lf 15637749927) (lf 15637749927)) (node (lf 113263322349706) (lf 1026933971449757774) (lf 113263322349706) (lf 113263322349706)) (node (lf 7315497005) (lf 14899331086) (lf 7315497005) (lf 7315497005))) (node (node (lf 774698310208405636) (lf 8926216220) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1071953480082833550) (lf 837764094731173932) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16443285653) (lf 9372081019704308629600) (lf 16443285653) (lf 16443285653)) (node (lf 2056371) (lf 114359947362336) (lf 2056371) (lf 2056371))) (node (node (lf 1237139) (lf 102263507599418) (lf 1237139) (lf 1237139)) (node (lf 66524279119913) (lf 8855473078959908634670) (lf 66524279119913) (lf 66524279119913)) (node (lf 123710025162959) (lf 1022435873004388378) (lf 123710025162959) (lf 123710025162959)) (node (lf 1139548161054703804) (lf 14899773508) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14966513807) (lf 1117018059967332359) (lf 14966513807) (lf 14966513807)) (node (lf 12617973920) (lf 9298086856935755857978) (lf 12617973920) (lf 12617973920)) (node (lf 66527500754985) (lf 6493920523659648335884) (lf 66527500754985) (lf 66527500754985)) (lf 3375405))) (node (node (node (lf 1237127) (lf 3408241) (lf 1237127) (lf 1237127)) (node (lf 11745452195) (lf 1135020364117164060) (lf 11745452195) (lf 11745452195)) (node (lf 131405666967751) (lf 9372081009808703979598) (lf 131405666967751) (lf 131405666967751)) (node (lf 8523735087) (lf 828743699457835028) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214731791) (lf 139646903238684) (lf 2214731791) (lf 2214731791)) (node (lf 16174686377) (lf 1008900880974168108) (lf 16174686377) (lf 16174686377)) (node (lf 119311441748119) (lf 1022405085738827788) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549861) (lf 8560226089090658467876) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805780631) (lf 123154228576332) (lf 10805780631) (lf 10805780631)) (node (lf 16711622809) (lf 1080962874132234292) (lf 16711622809) (lf 16711622809)) (node (lf 123710025179297) (lf 124809469263908) (lf 123710025179297) (lf 123710025179297)) (lf 3260675)) (node (node (lf 15100813457) (lf 1144052852743716988) (lf 15100813457) (lf 15100813457)) (node (lf 15369543875) (lf 9371954898024021098554) (lf 15369543875) (lf 15369543875)) (node (lf 136905372803301) (lf 7231862344203410636812) (lf 136905372803301) (lf 136905372803301)) (lf 3326265))) (node (node (node (lf 1646727) (lf 3187075) (lf 1646727) (lf 1646727)) (node (lf 97318390292645) (lf 139646433181724) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192783) (lf 9298239994716249522262) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510992432) (lf 6789194535126662774806) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11879587985) (lf 837765197128482862) (lf 11879587985) (lf 11879587985)) (node (lf 31339638579237) (lf 9150395804158429397038) (lf 31339638579237) (lf 31339638579237)) (node (lf 1777753) (lf 1022413881966198798) (lf 1777753) (lf 1777753)) (node (lf 2040055) (lf 107763951239216) (lf 2040055) (lf 2040055))) (node (node (lf 12550627475) (lf 1144027563976278094) (lf 12550627475) (lf 12550627475)) (node (lf 1548349) (lf 1035926877187555380) (lf 1548349) (lf 1548349)) (node (lf 1859747) (lf 12617277500) (lf 1859747) (lf 1859747)) (lf 3211535)) (node (node (lf 125906229469349) (lf 837765192095219740) (lf 125906229469349) (lf 125906229469349)) (node (lf 7896134315035445444742) (lf 1080981565829988428) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909411) (lf 114358605185036) (lf 909411) (lf 909411)) (lf 3342663)))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 1138821) (lf 1138821)) (node (lf 3288670247) (lf 102259682131996) (lf 3288670247) (lf 3288670247)) (node (lf 14564270277) (lf 1117019159478976588) (lf 14564270277) (lf 14564270277)) (node (lf 1663147) (lf 8560081961807954444302) (lf 1663147) (lf 1663147))) (node (node (lf 10403045515) (lf 95666437472284) (lf 10403045515) (lf 10403045515)) (node (lf 34637770743823) (lf 1144052852273938460) (lf 34637770743823) (lf 34637770743823)) (node (lf 12470404365078690807826) (lf 1135039055815114842) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 679987) (lf 118757591285786) (lf 679987) (lf 679987))) (node (node (lf 10182728842672787832836) (lf 1026919680013271092) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12416606359) (lf 9150548926545760272430) (lf 12416606359) (lf 12416606359)) (node (lf 12765696388194831515674) (lf 1022435872735952918) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1121531562716496056) (lf 1044957171957956668) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1946329101) (lf 136347495645191) (lf 1946329101) (lf 1946329101)) (node (lf 139100905971885) (lf 1008908577555447866) (lf 139100905971885) (lf 139100905971885)) (node (lf 135805189808295) (lf 1044959922616074328) (lf 135805189808295) (lf 135805189808295)) (lf 3178785))) (node (node (node (lf 172037) (lf 3408231) (lf 172037) (lf 172037)) (node (lf 12416589993) (lf 126450682920988) (lf 12416589993) (lf 12416589993)) (node (lf 44535388872717) (lf 1135020364117262414) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484325) (lf 6936669407425293664276) (lf 16980484325) (lf 16980484325))) (node (node (lf 1171471) (lf 125351036682245) (lf 1171471) (lf 1171471)) (node (lf 62125695688749) (lf 9297996777246626889772) (lf 62125695688749) (lf 62125695688749)) (node (lf 1098997070428668052) (lf 9298276031209849946212) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 9224480056518695862450) (lf 6936768495413189017636) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1253401) (lf 1026922978682372154) (lf 1253401) (lf 1253401)) (node (lf 1405189058262794264) (lf 9298276001523035996206) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 17114603743) (lf 1022431475360464928) (lf 17114603743) (lf 17114603743)) (node (lf 2089087) (lf 14899789894) (lf 2089087) (lf 2089087))) (node (node (lf 122056529363086) (lf 1080990363332509798) (lf 122056529363086) (lf 122056529363086)) (node (lf 1597507) (lf 9150548933142830039098) (lf 1597507) (lf 1597507)) (node (lf 66527500738601) (lf 81373255860236) (lf 66527500738601) (lf 66527500738601)) (lf 3522861))) (node (node (node (lf 204807) (lf 3539313) (lf 204807) (lf 204807)) (node (lf 12550758539) (lf 1026938369496236060) (lf 12550758539) (lf 12550758539)) (node (lf 122609439662223) (lf 1080981565830021206) (lf 122609439662223) (lf 122609439662223)) (node (lf 16175194319) (lf 103364025614356) (lf 16175194319) (lf 16175194319))) (node (node (lf 3288473613) (lf 837764097616855084) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 1116987273641672748) (lf 3959857203) (lf 3959857203)) (node (lf 135804250415303) (lf 1022418279878557708) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443547829) (lf 999895885439959078) (lf 16443547829) (lf 16443547829))) (node (node (lf 12416393365) (lf 136348368306252) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124558541550665770) (lf 927840485325258804) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1013431976446263456) (lf 1022431475763118118) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3178761)) (node (node (lf 1335331) (lf 94563100622876) (lf 1335331) (lf 1335331)) (node (lf 56630687899719) (lf 9298276008120105762874) (lf 56630687899719) (lf 56630687899719)) (node (lf 136905372803273) (lf 90169349013516) (lf 136905372803273) (lf 136905372803273)) (lf 3473723))) (node (node (node (lf 1646725) (lf 3416479) (lf 1646725) (lf 1646725)) (node (lf 103915728511117) (lf 1117015860944044060) (lf 103915728511117) (lf 103915728511117)) (node (lf 101553310987325458780586000) (lf 9372081014206750490710) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507057856721) (lf 8560117995003019984918) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1204243) (lf 95666572050478) (lf 1204243) (lf 1204243)) (node (lf 33538661720085) (lf 7896044228741662457902) (lf 33538661720085) (lf 33538661720085)) (node (lf 12691900403601495359512) (lf 1022435872199081998) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16577781975) (lf 118759067680816) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143888236557) (lf 1008923973201428566) (lf 18143888236557) (lf 18143888236557)) (node (lf 33539064438813) (lf 1144013269855060020) (lf 33539064438813) (lf 33539064438813)) (node (lf 107598678076773038304280612) (lf 811070) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3326223)) (node (node (lf 8412526037914533249156) (lf 1026916379263352860) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 123151745499212) (lf 1646665) (lf 1646665)) (node (lf 811051) (lf 81373390077966) (lf 811051) (lf 811051)) (lf 3178833)))) (node (node (node (node (lf 1138823) (lf 3539291) (lf 1138823) (lf 1138823)) (node (lf 3825541157) (lf 1008908577555300380) (lf 3825541157) (lf 3825541157)) (node (lf 15638143177) (lf 1144046255204073548) (lf 15638143177) (lf 15638143177)) (node (lf 8389533805) (lf 8560136005003482988558) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624369291) (lf 102263507337244) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943849737030778894) (lf 7896017206044386557996) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430134467) (lf 1144052852273938522) (lf 14430134467) (lf 14430134467)) (node (lf 2007267) (lf 90170691190816) (lf 2007267) (lf 2007267))) (node (node (lf 810731505810817156) (lf 1116991672560844852) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16577257623) (lf 1026916379263713326) (lf 16577257623) (lf 16577257623)) (node (lf 8389353549) (lf 1022405086678351898) (lf 8389353549) (lf 8389353549)) (node (lf 1007707) (lf 13959299134) (lf 1007707) (lf 1007707))) (node (node (lf 10805797007) (lf 1026943869269082208) (lf 10805797007) (lf 10805797007)) (node (lf 174830805049402) (lf 1116994970222952506) (lf 174830805049402) (lf 174830805049402)) (node (lf 9076870067985174806694) (lf 1859806) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326241))) (node (node (node (lf 1220741) (lf 3342697) (lf 1220741) (lf 1220741)) (node (lf 3154485291) (lf 139646433067036) (lf 3154485291) (lf 3154485291)) (node (lf 1695823) (lf 9298167932724164952142) (lf 1695823) (lf 1695823)) (node (lf 7584211047) (lf 6936696429023057936404) (lf 7584211047) (lf 7584211047))) (node (node (lf 11745239183) (lf 131950321729564) (lf 11745239183) (lf 11745239183)) (node (lf 11879702701) (lf 1026915279751970860) (lf 11879702701) (lf 11879702701)) (node (lf 48934106587207) (lf 9372081023002843512934) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121131061) (lf 101166076067876) (lf 8121131061) (lf 8121131061))) (node (node (lf 5972893719) (lf 1116994970222804999) (lf 5972893719) (lf 5972893719)) (node (lf 1515689) (lf 8264979113515059462196) (lf 1515689) (lf 1515689)) (node (lf 1144037465621446862) (lf 1022408385884373028) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 1720444884832075838) (lf 127557308317776) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1297054836503805968) (lf 1135039055815114757) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 13624713411) (lf 1035930175722438714) (lf 13624713411) (lf 13624713411)) (node (lf 132506789404901) (lf 6936669403027247153164) (lf 132506789404901) (lf 132506789404901)) (lf 3424565))) (node (node (node (lf 204817) (lf 3473779) (lf 204817) (lf 204817)) (node (lf 33538393350181) (lf 1135024762163740700) (lf 33538393350181) (lf 33538393350181)) (node (lf 8781587041621250719886) (lf 8412724221582542372950) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16040911023) (lf 999913476418306068) (lf 16040911023) (lf 16040911023))) (node (node (lf 5436219409) (lf 1026915281966759980) (lf 5436219409) (lf 5436219409)) (node (lf 12550840499) (lf 9298167914032467279916) (lf 12550840499) (lf 12550840499)) (node (lf 122609976533143) (lf 1022431474018287628) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147495) (lf 11140579366) (lf 8121147495) (lf 8121147495))) (node (node (lf 14564139161) (lf 1008919575154917454) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124557991190806554) (lf 963869282344288308) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123709555343520) (lf 1044959919931719728) (lf 123709555343520) (lf 123709555343520)) (lf 3293449)) (node (node (lf 11476983971) (lf 1008900880973791260) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821732469624815622) (lf 1026933971449659468) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8855486620552901755048) (lf 96766418878476) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3350935))) (node (node (node (lf 1384601) (lf 3359103) (lf 1384601) (lf 1384601)) (node (lf 6936768500368374268044) (lf 1080989262411497500) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085573265) (lf 1117015860944044122) (lf 123709085573265) (lf 123709085573265)) (node (lf 1085498367919587504) (lf 114359276273686) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5570256915) (lf 1035923580733145134) (lf 5570256915) (lf 5570256915)) (node (lf 101716973740181) (lf 9371783754641110941742) (lf 101716973740181) (lf 101716973740181)) (node (lf 16711885015) (lf 15234875406) (lf 16711885015) (lf 16711885015)) (node (lf 66527500640313) (lf 103366441533496) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 33537051025429) (lf 1080981567239487574) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570810925) (lf 9150611980239078457396) (lf 68723570810925) (lf 68723570810925)) (node (lf 9003074085041039229124) (lf 1022431477910601798) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3293461)) (node (node (lf 10846892702916925472774) (lf 837768490630152220) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7047028807) (lf 138546787336268) (lf 7047028807) (lf 7047028807)) (node (lf 1941731) (lf 6493974567954688507918) (lf 1941731) (lf 1941731)) (lf 3162451))))) (node (node (node (node (node (lf 90119) (lf 3178841) (lf 90119) (lf 90119)) (node (lf 11745419427) (lf 1008905279020367900) (lf 11745419427) (lf 11745419427)) (node (lf 7047094345) (lf 1135030259721961548) (lf 7047094345) (lf 7047094345)) (node (lf 2056431) (lf 90169483231246) (lf 2056431) (lf 2056431))) (node (node (lf 1006739467) (lf 3506559) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488437388) (lf 1117019159478976540) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1008921229322158224) (lf 1135032458745249882) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 974965) (lf 87971265249306) (lf 974965) (lf 974965))) (node (node (lf 10403111059) (lf 1144009971790233646) (lf 10403111059) (lf 10403111059)) (node (lf 6936804533563976614036) (lf 1116988373153185838) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16711885001) (lf 1022435872601735188) (lf 16711885001) (lf 16711885001)) (node (lf 136905775325369) (lf 1044957171689521208) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 18143888187405) (lf 1144031962022789206) (lf 18143888187405) (lf 18143888187405)) (node (lf 16980091067) (lf 9298239976024551850036) (lf 16980091067) (lf 16980091067)) (node (lf 1892455) (lf 1022435876628267088) (lf 1892455) (lf 1892455)) (lf 3277079))) (node (node (node (lf 1597579) (lf 3514795) (lf 1597579) (lf 1597579)) (node (lf 11342766245) (lf 1135009369000722460) (lf 11342766245) (lf 11342766245)) (node (lf 6107521035) (lf 9150548944137946316878) (lf 6107521035) (lf 6107521035)) (node (lf 7315693613) (lf 108861181181966) (lf 7315693613) (lf 7315693613))) (node (node (lf 80999653353768227677749252) (lf 117653515763717) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 792729753094504590) (lf 9297969755648862617644) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 16443449541) (lf 9298194964217533874272) (lf 16443449541) (lf 16443449541)) (node (lf 2023635) (lf 936836688792502304) (lf 2023635) (lf 2023635))) (node (node (lf 1253527) (lf 102263641702458) (lf 1253527) (lf 1253527)) (node (lf 135252279607446) (lf 8855446057362144362542) (lf 135252279607446) (lf 135252279607446)) (node (lf 8389402653) (lf 1022420479841370138) (lf 8389402653) (lf 8389402653)) (node (lf 2072701) (lf 999913479639531588) (lf 2072701) (lf 2072701))) (node (node (lf 10403111055) (lf 1035953267547095140) (lf 10403111055) (lf 10403111055)) (node (lf 12416589985) (lf 8265069188806141919290) (lf 12416589985) (lf 12416589985)) (node (lf 62129454243913) (lf 78074720927756) (lf 62129454243913) (lf 62129454243913)) (lf 3211559))) (node (node (node (lf 319495) (lf 3506539) (lf 319495) (lf 319495)) (node (lf 11611234467) (lf 1035941170838618140) (lf 11611234467) (lf 11611234467)) (node (lf 12322920480632667160590) (lf 9372026966613175435342) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7449927759) (lf 8560027921910960783380) (lf 7449927759) (lf 7449927759))) (node (node (lf 7600842263877932630150) (lf 138547391594524) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11879686313) (lf 8265105209906579554348) (lf 11879686313) (lf 11879686313)) (node (lf 12618104419557713690646) (lf 1022395190134030348) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16712114405) (lf 7674728330355460833316) (lf 16712114405) (lf 16712114405))) (node (node (lf 5972959257) (lf 113258623778892) (lf 5972959257) (lf 5972959257)) (node (lf 12416622745) (lf 963869282075770932) (lf 12416622745) (lf 12416622745)) (node (lf 53332287299617) (lf 1022431475628900388) (lf 53332287299617) (lf 53332287299617)) (lf 140204511707358)) (node (node (lf 10625756950164750401552) (lf 1144050653720461432) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 97926681079912863791333380) (lf 8412724206189379584058) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789404873) (lf 999887087601975308) (lf 132506789404873) (lf 132506789404873)) (lf 3227961))) (node (node (node (lf 1187975) (lf 3424633) (lf 1187975) (lf 1187975)) (node (lf 90673421238059478307651620) (lf 131948912263196) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 53331750412365) (lf 9371972927815693402198) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722695761) (lf 127553281785876) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10805715085) (lf 1144008872278605868) (lf 10805715085) (lf 10805715085)) (node (lf 12550824099) (lf 7896017207143898185774) (lf 12550824099) (lf 12550824099)) (node (lf 9076770979996205891734) (lf 1022401787338113038) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114800375) (lf 8560136023695180660784) (lf 17114800375) (lf 17114800375))) (node (node (lf 50031738707979) (lf 1135020364117164037) (lf 50031738707979) (lf 50031738707979)) (node (lf 1126003273486385306) (lf 9371909858729212428340) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1876195) (lf 1044959920468590648) (lf 1876195) (lf 1876195)) (lf 3260685)) (node (node (lf 99517413499043) (lf 1135001672419213340) (lf 99517413499043) (lf 99517413499043)) (node (lf 127007486173379) (lf 1144027563506122828) (lf 127007486173379) (lf 127007486173379)) (node (lf 893027) (lf 999906878811570188) (lf 893027) (lf 893027)) (lf 3342661)))) (node (node (node (node (lf 548875) (lf 3293529) (lf 548875) (lf 548875)) (node (lf 8486285992611741450374) (lf 1116991671687872540) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564270279) (lf 1117018059967332428) (lf 14564270279) (lf 14564270279)) (node (lf 1859755) (lf 91268994875406) (lf 1859755) (lf 1859755))) (node (node (lf 10403029131) (lf 94560953008133) (lf 10403029131) (lf 10403029131)) (node (lf 34637904994343) (lf 1144046255204073500) (lf 34637904994343) (lf 34637904994343)) (node (lf 1080987069898621072) (lf 1135033558256894042) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 974931) (lf 10335272986) (lf 974931) (lf 974931))) (node (node (lf 14161240211) (lf 963869285229969460) (lf 14161240211) (lf 14161240211)) (node (lf 9002857884217955877012) (lf 963865983809404974) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9150593986187843141784) (lf 1022408384944848918) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1121531563521933496) (lf 108864268189756) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2214830093) (lf 126452763508826) (lf 2214830093) (lf 2214830093)) (node (lf 12685058221) (lf 927843783054819386) (lf 12685058221) (lf 12685058221)) (node (lf 108203214782563297027211302) (lf 13959454800) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3195163))) (node (node (node (lf 7158066364012550996100) (lf 3457381) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879653541) (lf 6040420380) (lf 11879653541) (lf 11879653541)) (node (lf 5167996997) (lf 1035941170838716494) (lf 5167996997) (lf 5167996997)) (node (lf 16175177957) (lf 127552879132686) (lf 16175177957) (lf 16175177957))) (node (node (lf 79174300680324) (lf 9060433948) (lf 79174300680324) (lf 79174300680324)) (node (lf 1071952929991475342) (lf 8264979109117012951084) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134154915823812) (lf 9150621013826612281444) (lf 134154915823812) (lf 134154915823812)) (node (lf 1859795) (lf 14899478560) (lf 1859795) (lf 1859795))) (node (node (lf 14429642899) (lf 102263641817146) (lf 14429642899) (lf 14429642899)) (node (lf 66524279119897) (lf 9298194936729743179822) (lf 66524279119897) (lf 66524279119897)) (node (lf 15101321431) (lf 124809469181978) (lf 15101321431) (lf 15101321431)) (node (lf 139105000128700) (lf 127556503011396) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 87971266216078) (lf 1135032459349426276) (lf 87971266216078) (lf 87971266216078)) (node (lf 12617908384) (lf 9371873833230728282170) (lf 12617908384) (lf 12617908384)) (node (lf 66528037642341) (lf 6936642381429482881036) (lf 66528037642341) (lf 66528037642341)) (lf 3391789))) (node (node (node (lf 1368199) (lf 3441009) (lf 1368199) (lf 1368199)) (node (lf 12550791339) (lf 1144027563506122780) (lf 12550791339) (lf 12550791339)) (node (lf 114912858267791) (lf 1008923970718351446) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449731119) (lf 101165002326036) (lf 7449731119) (lf 7449731119))) (node (node (lf 3288473615) (lf 139647037456412) (lf 3288473615) (lf 3288473615)) (node (lf 16174686353) (lf 1026915279752085548) (lf 16174686353) (lf 16174686353)) (node (lf 122610110881991) (lf 1022407284762116108) (lf 122610110881991) (lf 122610110881991)) (node (lf 2072821) (lf 114360215797796) (lf 2072821) (lf 2072821))) (node (node (lf 12416393367) (lf 125353251864652) (lf 12416393367) (lf 12416393367)) (node (lf 1531963) (lf 1116991671688069172) (lf 1531963) (lf 1531963)) (node (lf 123710025113761) (lf 1044959919126413348) (lf 123710025113761) (lf 123710025113761)) (lf 3416479)) (node (node (lf 1843361) (lf 783720896249823260) (lf 1843361) (lf 1843361)) (node (lf 15369576645) (lf 8486529196882861523002) (lf 15369576645) (lf 15369576645)) (node (lf 132506789388489) (lf 7674584201973245181964) (lf 132506789388489) (lf 132506789388489)) (lf 3359035))) (node (node (node (lf 1187973) (lf 3219847) (lf 1187973) (lf 1187973)) (node (lf 103915728511141) (lf 1026943867054456860) (lf 103915728511141) (lf 103915728511141)) (node (lf 62127843434513) (lf 9372026971011221946454) (lf 62127843434513) (lf 62127843434513)) (node (lf 111225344864161882050265136) (lf 7674638250666331865110) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 14027071633) (lf 95666437718062) (lf 14027071633) (lf 14027071633)) (node (lf 33538930286629) (lf 9297969756748374245422) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526963769431) (lf 1022425976594284558) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114783975) (lf 108863462883376) (lf 17114783975) (lf 17114783975))) (node (node (lf 12550627467) (lf 1144027563506122759) (lf 12550627467) (lf 12550627467)) (node (lf 33539064504365) (lf 1080962874132348980) (lf 33539064504365) (lf 33539064504365)) (node (lf 1876069) (lf 12617474108) (lf 1876069) (lf 1876069)) (lf 3244303)) (node (node (lf 125906229502117) (lf 95662612267036) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486430125394151096454) (lf 1117010363385823308) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909387) (lf 14899314700) (lf 909387) (lf 909387)) (lf 3408207)))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 1204357) (lf 1204357)) (node (lf 3825541159) (lf 927843783054671900) (lf 3825541159) (lf 3825541159)) (node (lf 15638012101) (lf 1135033558256894028) (lf 15638012101) (lf 15638012101)) (node (lf 9224444023323630321834) (lf 96766553096206) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11476787339) (lf 95666571690012) (lf 11476787339) (lf 11476787339)) (node (lf 34637770711055) (lf 7895990184446622285868) (lf 34637770711055) (lf 34637770711055)) (node (lf 1761491) (lf 1144046255204073562) (lf 1761491) (lf 1761491)) (node (lf 111830139851395718072385586) (lf 14899429402) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10182836929063844724740) (lf 1026919677798285319) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416508055) (lf 9298122879135705120814) (lf 12416508055) (lf 12416508055)) (node (lf 6510305357) (lf 124809469149206) (lf 6510305357) (lf 6510305357)) (node (lf 1121530463204868280) (lf 14899707964) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 4093878293) (lf 138547391594586) (lf 4093878293) (lf 4093878293)) (node (lf 1135011022429913260) (lf 1026922976333365306) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9076870068535266394310) (lf 15235481688) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211553))) (node (node (node (lf 303109) (lf 3424615) (lf 303109) (lf 303109)) (node (lf 15637815465) (lf 131948912148508) (lf 15637815465) (lf 15637815465)) (node (lf 5436448781) (lf 1144027563506221134) (lf 5436448781) (lf 5436448781)) (node (lf 15906676909) (lf 999883789603913748) (lf 15906676909) (lf 15906676909))) (node (node (lf 9961448974183116652550) (lf 125353251864604) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 62125695688721) (lf 9371783753541599313964) (lf 62125695688721) (lf 62125695688721)) (node (lf 134154513055892) (lf 9372081021903331885156) (lf 134154513055892) (lf 134154513055892)) (node (lf 2007157) (lf 8560081973902582349860) (lf 2007157) (lf 2007157))) (node (node (lf 1677910037) (lf 1035930177802911802) (lf 1677910037) (lf 1677910037)) (node (lf 11511308765289616048152) (lf 9372080992216517935150) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14967038159) (lf 1022435873407041568) (lf 14967038159) (lf 14967038159)) (node (lf 1720444884832141422) (lf 999917878491414608) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 122056529330318) (lf 1117019160351539302) (lf 122056529330318) (lf 122056529330318)) (node (lf 4765294659) (lf 9371909862027747311674) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642313) (lf 82472767504396) (lf 66528037642313) (lf 66528037642313)) (lf 3457327))) (node (node (node (lf 335879) (lf 3359091) (lf 335879) (lf 335879)) (node (lf 1417261) (lf 1035945568885194780) (lf 1417261) (lf 1417261)) (node (lf 131405532684431) (lf 1117010363385856086) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194287) (lf 9932619796) (lf 16175194287) (lf 16175194287))) (node (node (lf 5435957261) (lf 94566926090284) (lf 5435957261) (lf 5435957261)) (node (lf 3557187619) (lf 1135001672419590188) (lf 3557187619) (lf 3557187619)) (node (lf 119311441649815) (lf 1022420478901846028) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007221) (lf 96768163708966) (lf 2007221) (lf 2007221))) (node (node (lf 14563877013) (lf 138547391594572) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124558541550665754) (lf 8265069185507607035956) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709958062240) (lf 124809469280294) (lf 123709958062240) (lf 123709958062240)) (lf 3211529)) (node (node (lf 2617548835) (lf 927836086473162780) (lf 2617548835) (lf 2617548835)) (node (lf 56630687948871) (lf 9372080998813587701818) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803241) (lf 6936768482219049484300) (lf 136905372803241) (lf 136905372803241)) (lf 3522875))) (node (node (node (lf 1253521) (lf 3441021) (lf 1253521) (lf 1253521)) (node (lf 130304812916909) (lf 1135030259721961500) (lf 130304812916909) (lf 130304812916909)) (node (lf 101553901350691461164236816) (lf 1026943867054456922) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507057660081) (lf 101165136543766) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1543675923) (lf 1008901982968873006) (lf 1543675923) (lf 1543675923)) (node (lf 93089501971846011145191444) (lf 837765194242801710) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12691900407449987383320) (lf 124809469083662) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2023655) (lf 14899609648) (lf 2023655) (lf 2023655))) (node (node (lf 33537319477275) (lf 1008923970718318599) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723570860077) (lf 8855446060660679245876) (lf 68723570860077) (lf 68723570860077)) (node (lf 107598678076771388835266596) (lf 1022431477776384068) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3178773)) (node (node (lf 8412526040113556504708) (lf 1080959575597105180) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4899528773) (lf 125351037190220) (lf 4899528773) (lf 4899528773)) (node (lf 614443) (lf 7305586271203111387150) (lf 614443) (lf 614443)) (lf 3244369)))) (node (node (node (node (lf 1204359) (lf 3178845) (lf 1204359) (lf 1204359)) (node (lf 7046766629) (lf 1026922976333217820) (lf 7046766629) (lf 7046766629)) (node (lf 5302231115) (lf 1135043453861691468) (lf 5302231115) (lf 5302231115)) (node (lf 7584194637) (lf 103363622961166) (lf 7584194637) (lf 7584194637))) (node (node (lf 7453250302387237781643) (lf 102263641554972) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524510375) (lf 810742496966901804) (lf 97318524510375) (lf 97318524510375)) (node (lf 14430134419) (lf 8486529217773582450784) (lf 14430134419) (lf 14430134419)) (node (lf 2007251) (lf 7674638256163890004000) (lf 2007251) (lf 2007251))) (node (node (lf 1237015) (lf 1116991671687872519) (lf 1237015) (lf 1237015)) (node (lf 101167016493206) (lf 1080959575597465646) (lf 101167016493206) (lf 101167016493206)) (node (lf 6107537437) (lf 1022407285701640218) (lf 6107537437) (lf 6107537437)) (node (lf 1007675) (lf 14496235582) (lf 1007675) (lf 1007675))) (node (node (lf 14966595739) (lf 1035951068523839584) (lf 14966595739) (lf 14966595739)) (node (lf 174830805049390) (lf 1135009369000869946) (lf 174830805049390) (lf 174830805049390)) (node (lf 1908841) (lf 2056414) (lf 1908841) (lf 1908841)) (lf 3178789))) (node (node (node (lf 1351813) (lf 3359083) (lf 1351813) (lf 1351813)) (node (lf 3959791659) (lf 963883575726948380) (lf 3959791659) (lf 3959791659)) (node (lf 44535523106831) (lf 9371954909019137376334) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523751535) (lf 999887088138846228) (lf 8523751535) (lf 8523751535))) (node (node (lf 13892722831) (lf 131950455947292) (lf 13892722831) (lf 13892722831)) (node (lf 132503030849709) (lf 1135001672419475500) (lf 132503030849709) (lf 132503030849709)) (node (lf 48934106488855) (lf 9298276037806919712880) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566565) (lf 846766894060372004) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214797333) (lf 1116994971229945914) (lf 2214797333) (lf 2214797333)) (node (lf 1515673) (lf 8855274923874838855732) (lf 1515673) (lf 1515673)) (node (lf 1843297) (lf 1022420480512458788) (lf 1843297) (lf 1843297)) (node (lf 14093884496544902529086) (lf 14899937368) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10625756950164750401552) (lf 1135039056419192944) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14161600707) (lf 1080966172667232314) (lf 14161600707) (lf 14161600707)) (node (lf 136904835916005) (lf 999883789067042828) (lf 136904835916005) (lf 136904835916005)) (lf 3473717))) (node (node (node (lf 335889) (lf 3506547) (lf 335889) (lf 335889)) (node (lf 26941055082509) (lf 1144031961552699420) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092566125297806) (lf 8486511197877514797142) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718415) (lf 8560226080294565445652) (lf 17114718415) (lf 17114718415))) (node (node (lf 9731956877) (lf 1035922481221517356) (lf 9731956877) (lf 9731956877)) (node (lf 12148170915) (lf 9298194935630231552044) (lf 12148170915) (lf 12148170915)) (node (lf 135804116066455) (lf 1022435872064864268) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147479) (lf 14899527718) (lf 8121147479) (lf 8121147479))) (node (node (lf 7969822190145161576596) (lf 1026933973664432206) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103916399648923) (lf 8265105214304626065460) (lf 103916399648923) (lf 103916399648923)) (node (lf 827491) (lf 11811971120) (lf 827491) (lf 827491)) (lf 3326217)) (node (node (lf 1351717) (lf 1026915279751708700) (lf 1351717) (lf 1351717)) (node (lf 118211393167559) (lf 1035941170838618188) (lf 118211393167559) (lf 118211393167559)) (node (lf 9150634525732254580904) (lf 999900281741705228) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3547567))) (node (node (node (lf 1646745) (lf 3383707) (lf 1646745) (lf 1646745)) (node (lf 8707709976289488486564) (lf 1117018059967332380) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 132505178595473) (lf 1135030259721961562) (lf 132505178595473) (lf 132505178595473)) (node (lf 8892402629997261095088) (lf 118757322850326) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10134659219) (lf 1035923580867362862) (lf 10134659219) (lf 10134659219)) (node (lf 103915996995733) (lf 927837185985052718) (lf 103915996995733) (lf 103915996995733)) (node (lf 14564384921) (lf 16845488142) (lf 14564384921) (lf 14564384921)) (node (lf 13872496543863466164312) (lf 107764488110136) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1946378261) (lf 1117010364258517078) (lf 1946378261) (lf 1946378261)) (node (lf 68723570810909) (lf 9298185932829023305780) (lf 68723570810909) (lf 68723570810909)) (node (lf 9003074085041039229092) (lf 1022435875957178438) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3326229)) (node (node (lf 88859811084653856798556166) (lf 98961147199516) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416069) (lf 139646433181772) (lf 5436416069) (lf 5436416069)) (node (lf 2056429) (lf 7674566188674247294990) (lf 2056429) (lf 2056429)) (lf 3359063))))) (node (node (node (node (node (lf 155655) (lf 3211609) (lf 155655) (lf 155655)) (node (lf 127005338427555) (lf 1026919677798285340) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047159881) (lf 1144037459110920268) (lf 7047159881) (lf 7047159881)) (node (lf 1958091) (lf 7674593210272011567118) (lf 1958091) (lf 1958091))) (node (node (lf 1812045835) (lf 3539327) (lf 1812045835) (lf 1812045835)) (node (lf 1433647) (lf 1135033558256893980) (lf 1433647) (lf 1433647)) (node (lf 1080978823360086160) (lf 1144039658134208602) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 958563) (lf 90170288537626) (lf 958563) (lf 958563))) (node (node (lf 12013723795) (lf 837768495663366196) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 1135002771931103278) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711884953) (lf 1044959918052671508) (lf 16711884953) (lf 16711884953)) (node (lf 136905641238745) (lf 14899675192) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 33537319477269) (lf 123154228576346) (lf 33537319477269) (lf 33537319477269)) (node (lf 103916399665325) (lf 9298276004821570879540) (lf 103916399665325) (lf 103916399665325)) (node (lf 57731273252903) (lf 122059750137936) (lf 57731273252903) (lf 57731273252903)) (lf 3293463))) (node (node (node (lf 1335443) (lf 3375461) (lf 1335443) (lf 1335443)) (node (lf 11879653543) (lf 1144016568389681180) (lf 11879653543) (lf 11879653543)) (node (lf 13893198019) (lf 9298122896727891165262) (lf 13893198019) (lf 13893198019)) (node (lf 8389501005) (lf 114358739402766) (lf 8389501005) (lf 8389501005))) (node (node (lf 81000833945388945089052676) (lf 117656670355484) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1071953480082866342) (lf 837764093791649836) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14564237461) (lf 9298240000213807661152) (lf 14564237461) (lf 14564237461)) (node (lf 2023603) (lf 972865486348337184) (lf 2023603) (lf 2023603))) (node (node (lf 14429659287) (lf 927843786880041018) (lf 14429659287) (lf 14429659287)) (node (lf 135251876954262) (lf 9298167915131978907694) (lf 135251876954262) (lf 135251876954262)) (node (lf 8389238813) (lf 1022425977399590938) (lf 8389238813) (lf 8389238813)) (node (lf 14020088513050675347516) (lf 8560226106682844512324) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14966546583) (lf 1080989263820882020) (lf 14966546583) (lf 14966546583)) (node (lf 103366442483872) (lf 8412643141396086767674) (lf 103366442483872) (lf 103366442483872)) (node (lf 62129454243881) (lf 5682263784414951669772) (lf 62129454243881) (lf 62129454243881)) (lf 3227943))) (node (node (node (lf 581639) (lf 3285391) (lf 581639) (lf 581639)) (node (lf 12550774955) (lf 1080977167783411740) (lf 12550774955) (lf 12550774955)) (node (lf 122609573945547) (lf 9298276019115222040654) (lf 122609573945547) (lf 122609573945547)) (node (lf 7449927727) (lf 90169885884436) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187857) (lf 138546786828295) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 9298122878036193493036) (lf 11879686289) (lf 11879686289)) (node (lf 12618104419007622332438) (lf 1022399588180606988) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2040053) (lf 107763145932836) (lf 2040053) (lf 2040053))) (node (node (lf 5973155865) (lf 117656670355532) (lf 5973155865) (lf 5973155865)) (node (lf 16711622837) (lf 98962086920244) (lf 16711622837) (lf 16711622837)) (node (lf 1585320401054597152) (lf 936838890701586468) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 1148555360443678942)) (node (node (lf 1319065) (lf 1144050653250650119) (lf 1319065) (lf 1319065)) (node (lf 11953940559313576148996) (lf 8855446063959214129210) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132506789404841) (lf 87970325725196) (lf 132506789404841) (lf 132506789404841)) (lf 3277113))) (node (node (node (lf 1253511) (lf 3449251) (lf 1253511) (lf 1253511)) (node (lf 90673421238059478307651596) (lf 136347495645212) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62127843434573) (lf 8855473100950141190230) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129454063665) (lf 87970996813846) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879456909) (lf 810743599364210734) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 810743596478529582) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061472918) (lf 1022407284896333838) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130791) (lf 103365904662576) (lf 16712130791) (lf 16712130791))) (node (node (lf 10404224881745549475850) (lf 1135020364117164039) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 9224218816401005428890) (lf 1008905279020679220) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1892579) (lf 1022431477239513148) (lf 1892579) (lf 1892579)) (lf 3326221)) (node (node (lf 125906229436579) (lf 1144008871808172060) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023044291) (lf 117653784674380) (lf 127008023044291) (lf 127008023044291)) (node (lf 893003) (lf 107761535320076) (lf 893003) (lf 893003)) (lf 3211591)))) (node (node (node (node (lf 286739) (lf 3342681) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 1135006070465789980) (lf 1384489) (lf 1384489)) (node (lf 15638012103) (lf 1135032458745249868) (lf 15638012103) (lf 15638012103)) (node (lf 2056395) (lf 7674638246268285353998) (lf 2056395) (lf 2056395))) (node (node (lf 11476770955) (lf 94566925828124) (lf 11476770955) (lf 11476770955)) (node (lf 26941189316623) (lf 1135043453861691420) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728595) (lf 1144040757645852762) (lf 1728595) (lf 1728595)) (node (lf 974899) (lf 8560226083593100328986) (lf 974899) (lf 974899))) (node (node (lf 1220629) (lf 98964972716084) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 8412679163596036030510) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6107586587) (lf 1022425977131155478) (lf 6107586587) (lf 6107586587)) (node (lf 1121531563521802424) (lf 114361826410556) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 4093911069) (lf 131950321729626) (lf 4093911069) (lf 4093911069)) (node (lf 16980091061) (lf 963872580610654266) (lf 16980091061) (lf 16980091061)) (node (lf 128108608413863) (lf 15235416144) (lf 128108608413863) (lf 128108608413863)) (lf 3244315))) (node (node (node (lf 1089541) (lf 3539301) (lf 1089541) (lf 1089541)) (node (lf 12416524453) (lf 123151745384476) (lf 12416524453) (lf 12416524453)) (node (lf 42336231399437) (lf 1080977167783510094) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980517101) (lf 5903651739295679725588) (lf 16980517101) (lf 16980517101))) (node (node (lf 94567463469188) (lf 123154228576284) (lf 94567463469188) (lf 94567463469188)) (node (lf 1450033) (lf 8855274919476792344620) (lf 1450033) (lf 1450033)) (node (lf 118761350267028) (lf 9298194966416557129828) (lf 118761350267028) (lf 118761350267028)) (node (lf 1859763) (lf 127554087092256) (lf 1859763) (lf 1859763))) (node (node (lf 14429642899) (lf 1008908580172857402) (lf 14429642899) (lf 14429642899)) (node (lf 1405154423310975000) (lf 9298239972726016966702) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 140202833862863) (lf 1044959918455324698) (lf 140202833862863) (lf 140202833862863)) (node (lf 139105000063164) (lf 8560226107782356140102) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 999887088542466190) (lf 1144039658604183652) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 12349472928) (lf 963872580879171642) (lf 12349472928) (lf 12349472928)) (node (lf 62129454227529) (lf 7674512144379207122956) (lf 62129454227529) (lf 62129454227529)) (lf 3440941))) (node (node (node (lf 1630343) (lf 3457393) (lf 1630343) (lf 1630343)) (node (lf 11745452171) (lf 117653784674332) (lf 11745452171) (lf 11745452171)) (node (lf 122609573945487) (lf 1026938369496268886) (lf 122609573945487) (lf 122609573945487)) (node (lf 16175194343) (lf 846758097967349780) (lf 16175194343) (lf 16175194343))) (node (node (lf 5435957263) (lf 783720902088310828) (lf 5435957263) (lf 5435957263)) (node (lf 8855234388183685070992) (lf 1035922479141044268) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 135804653084887) (lf 1022408384273760268) (lf 135804653084887) (lf 135804653084887)) (node (lf 16980549813) (lf 14899511332) (lf 16980549813) (lf 16980549813))) (node (node (lf 14563877015) (lf 126452763508812) (lf 14563877015) (lf 14563877015)) (node (lf 34638710399027) (lf 1135006070465986612) (lf 34638710399027) (lf 34638710399027)) (node (lf 123709622460577) (lf 1022420480646676518) (lf 123709622460577) (lf 123709622460577)) (lf 3514795)) (node (node (lf 15100813465) (lf 810742494416699420) (lf 15100813465) (lf 15100813465)) (node (lf 1026930679425286276) (lf 9150611983537613340730) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789388457) (lf 999889286625263628) (lf 132506789388457) (lf 132506789388457)) (lf 3391803))) (node (node (node (lf 1253509) (lf 3375485) (lf 1253509) (lf 1253509)) (node (lf 97318390243469) (lf 1035951066443415580) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192781) (lf 9298276023513268551766) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510795824) (lf 96767089967126) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14027202705) (lf 963865986829303854) (lf 14027202705) (lf 14027202705)) (node (lf 33538930286613) (lf 9371756733043346669614) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526426882073) (lf 936826794463068174) (lf 66526426882073) (lf 66526426882073)) (node (lf 17114783959) (lf 8560226095687728234544) (lf 17114783959) (lf 17114783959))) (node (node (lf 102264984453258) (lf 117656804606038) (lf 102264984453258) (lf 102264984453258)) (node (lf 33539064504349) (lf 1116991671688183860) (lf 33539064504349) (lf 33539064504349)) (node (lf 57731139018789) (lf 16845865020) (lf 57731139018789) (lf 57731139018789)) (lf 3260687)) (node (node (lf 6641602578041397330052) (lf 95663551791132) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466154191170060422) (lf 1135024762163740748) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909355) (lf 127552744914956) (lf 909355) (lf 909355)) (lf 3457359)))) (node (node (node (node (lf 1335429) (lf 3473755) (lf 1335429) (lf 1335429)) (node (lf 7046766631) (lf 963872580610506780) (lf 7046766631) (lf 7046766631)) (node (lf 14564335817) (lf 1117024657037197388) (lf 14564335817) (lf 14564335817)) (node (lf 1941613) (lf 8560117990604973473806) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 98964972404764) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 783720899202629676) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1728707) (lf 1135043453861691482) (lf 1728707) (lf 1728707)) (node (lf 2023669) (lf 127553684439066) (lf 2023669) (lf 2023669))) (node (node (lf 12147925139) (lf 1035926879268028468) (lf 12147925139) (lf 12147925139)) (node (lf 16577405079) (lf 9371909855430677545006) (lf 16577405079) (lf 16577405079)) (node (lf 8389402715) (lf 1044959918186889238) (lf 8389402715) (lf 8389402715)) (node (lf 1024123) (lf 127555966140476) (lf 1024123) (lf 1024123))) (node (node (lf 4093878285) (lf 138547525812314) (lf 4093878285) (lf 4093878285)) (node (lf 69823216705583) (lf 1035930175722324026) (lf 69823216705583) (lf 69823216705583)) (node (lf 9076870068535266394278) (lf 127558584352872) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3244321))) (node (node (node (lf 565253) (lf 3457383) (lf 565253) (lf 565253)) (node (lf 15637881001) (lf 136347495530524) (lf 15637881001) (lf 15637881001)) (node (lf 5167947789) (lf 8486511193479468286030) (lf 5167947789) (lf 5167947789)) (node (lf 16980484269) (lf 84672327663636) (lf 16980484269) (lf 16980484269))) (node (node (lf 9961593089371192508422) (lf 125353386082332) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 62125695672361) (lf 94564040409132) (lf 62125695672361) (lf 62125695672361)) (node (lf 134154915709076) (lf 9298240003512342544486) (lf 134154915709076) (lf 134154915709076)) (node (lf 8389599349) (lf 96768029491236) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214797335) (lf 1080966174076698682) (lf 2214797335) (lf 2214797335)) (node (lf 1515701) (lf 7896044232040197341236) (lf 1515701) (lf 1515701)) (node (lf 17114587351) (lf 1044959918857977888) (lf 17114587351) (lf 17114587351)) (node (lf 14093884496544902529086) (lf 1044957173300133968) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 122056126677134) (lf 1135033558861054054) (lf 122056126677134) (lf 122056126677134)) (node (lf 5570617411) (lf 1008908577555562554) (lf 5570617411) (lf 5570617411)) (node (lf 66528037642281) (lf 5903651734897633214476) (lf 66528037642281) (lf 66528037642281)) (lf 3178801))) (node (node (node (lf 598023) (lf 3391859) (lf 598023) (lf 598023)) (node (lf 26941055131685) (lf 1080981565829988380) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092566125297862) (lf 1135024762163773526) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718439) (lf 7674728321559367811092) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288604689) (lf 963864887183458348) (lf 3288604689) (lf 3288604689)) (node (lf 3557187603) (lf 1144008871808548908) (lf 3557187603) (lf 3557187603)) (node (lf 135804250415255) (lf 76972458229772) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 103365233573926) (lf 2023543) (lf 2023543))) (node (node (lf 12416458905) (lf 139646903238732) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124558541550600218) (lf 9150512901047276126260) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709957996704) (lf 1044959919260631078) (lf 123709957996704) (lf 123709957996704)) (lf 3227913)) (node (node (lf 11208532131) (lf 963864884028997660) (lf 11208532131) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 113255738097740) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9150666052579048063176) (lf 999895883695128588) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3162431))) (node (node (node (lf 1384593) (lf 3473789) (lf 1384593) (lf 1384593)) (node (lf 130304007577741) (lf 1144037459110920220) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085573321) (lf 1035951066443415642) (lf 123709085573321) (lf 123709085573321)) (node (lf 132506789224625) (lf 103364159832086) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1812111379) (lf 1008901983103090734) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025198314593337380) (lf 8412553062806469427246) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101272279) (lf 1044959917650018318) (lf 15101272279) (lf 15101272279)) (node (lf 2023639) (lf 127555160834096) (lf 2023639) (lf 2023639))) (node (node (lf 2214830107) (lf 1026938371710943318) (lf 2214830107) (lf 2214830107)) (node (lf 68723570860061) (lf 9150593965840568942644) (lf 68723570860061) (lf 68723570860061)) (node (lf 130307766132933) (lf 1044959921273897028) (lf 130307766132933) (lf 130307766132933)) (lf 3195157)) (node (node (lf 8412526040113757855876) (lf 1116988373152940060) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5436416071) (lf 131948912263244) (lf 5436416071) (lf 5436416071)) (node (lf 109412288176133264657432618) (lf 82472901722126) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3260753)))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 3825606697) (lf 1035930175722176540) (lf 3825606697) (lf 3825606697)) (node (lf 6107537483) (lf 1144050653250650188) (lf 6107537483) (lf 6107537483)) (node (lf 7584194605) (lf 1044913185855356942) (lf 7584194605) (lf 7584194605))) (node (node (lf 1155085) (lf 8926101532) (lf 1155085) (lf 1155085)) (node (lf 97318524510351) (lf 8264952087519248678956) (lf 97318524510351) (lf 97318524510351)) (node (lf 14564352197) (lf 8855464099248444571744) (lf 14564352197) (lf 14564352197)) (node (lf 2007219) (lf 96767761055776) (lf 2007219) (lf 2007219))) (node (node (lf 1252013892092182534) (lf 1135006071070359604) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 135252279705766) (lf 1116988373153300526) (lf 135252279705766) (lf 135252279705766)) (node (lf 8389353501) (lf 1022408385213284378) (lf 8389353501) (lf 8389353501)) (node (lf 2072827) (lf 1818686) (lf 2072827) (lf 2072827))) (node (node (lf 10805764239) (lf 1080987064797626464) (lf 10805764239) (lf 10805764239)) (node (lf 12685090993) (lf 1144016568389828666) (lf 12685090993) (lf 12685090993)) (node (lf 62129454243941) (lf 15571116136) (lf 62129454243941) (lf 62129454243941)) (lf 3195173))) (node (node (node (lf 1613957) (lf 3391851) (lf 1613957) (lf 1613957)) (node (lf 3959808043) (lf 113255738097692) (lf 3959808043) (lf 3959808043)) (node (lf 12322920481182758551622) (lf 9298194954321929224270) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7584211023) (lf 87970862596116) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745222795) (lf 136348368306204) (lf 11745222795) (lf 11745222795)) (node (lf 11879702697) (lf 927836087278747692) (lf 11879702697) (lf 11879702697)) (node (lf 65426915254295) (lf 9372063014101892137072) (lf 65426915254295) (lf 65426915254295)) (node (lf 8389566517) (lf 103365099356196) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825410069) (lf 1135009369605242938) (lf 3825410069) (lf 3825410069)) (node (lf 2039993) (lf 9150422829054728552500) (lf 2039993) (lf 2039993)) (node (lf 6510288977) (lf 124805576114212) (lf 6510288977) (lf 6510288977)) (node (lf 1148555360443678942) (lf 15571075176) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1297089471455658008) (lf 1135039055815114759) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 8338874188302428700867) (lf 1116994970223067194) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608659657) (lf 84671790792716) (lf 128108608659657) (lf 128108608659657)) (lf 3522869))) (node (node (node (lf 598033) (lf 3252619) (lf 598033) (lf 598033)) (node (lf 33538393350157) (lf 123151745499164) (lf 33538393350157) (lf 33538393350157)) (node (lf 8781650092566125265038) (lf 8855446079352376918102) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114718383) (lf 114359142055956) (lf 17114718383) (lf 17114718383))) (node (node (lf 10805715087) (lf 1080958477495304236) (lf 10805715087) (lf 10805715087)) (node (lf 1532083) (lf 9298239971626505338924) (lf 1532083) (lf 1532083)) (node (lf 9076798002144061571270) (lf 124809469067276) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800679) (lf 127554489745446) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269787) (lf 1035941172919189582) (lf 1269787) (lf 1269787)) (node (lf 103916399583387) (lf 8855401024664405458996) (lf 103916399583387) (lf 103916399583387)) (node (lf 843875) (lf 16845766704) (lf 843875) (lf 843875)) (lf 3178765)) (node (node (lf 55528894341157) (lf 1035922479140667420) (lf 55528894341157) (lf 55528894341157)) (node (lf 127007486189767) (lf 1080977167783411788) (lf 127007486189767) (lf 127007486189767)) (node (lf 9150666052579047833768) (lf 101164465455116) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3195205))) (node (node (node (lf 1646761) (lf 3408255) (lf 1646761) (lf 1646761)) (node (lf 8707655931444491223180) (lf 1135032458745249820) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 132506252353737) (lf 1144037459110920282) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085498367919390896) (lf 127553416003606) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10403094675) (lf 1080959577006932014) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447573) (lf 963865983540887598) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101272265) (lf 1022401787740766228) (lf 15101272265) (lf 15101272265)) (node (lf 13872496543863466164280) (lf 999913478834225208) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 33537051025421) (lf 1135024762163740677) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570745373) (lf 9150620987438333214772) (lf 68723570745373) (lf 68723570745373)) (node (lf 8707908163813707907236) (lf 124809469542470) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3162391)) (node (node (lf 10847144907794660253702) (lf 927840484519739420) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5973286981) (lf 1026943867054456908) (lf 5973286981) (lf 5973286981)) (node (lf 1941707) (lf 87970459942926) (lf 1941707) (lf 1941707)) (lf 3424599))))) (node (node (node (node (node (lf 548871) (lf 3227993) (lf 548871) (lf 548871)) (node (lf 15503515811) (lf 1035926877187244060) (lf 15503515811) (lf 15503515811)) (node (lf 13490512069) (lf 1035953265466703948) (lf 13490512069) (lf 13490512069)) (node (lf 1958059) (lf 999890386271125518) (lf 1958059) (lf 1958059))) (node (node (lf 1812062219) (lf 136348368306183) (lf 1812062219) (lf 1812062219)) (node (lf 26941189349415) (lf 1117024657037197340) (lf 26941189349415) (lf 26941189349415)) (node (lf 1080987069898670224) (lf 1080990361923141722) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 958515) (lf 96767358402586) (lf 958515) (lf 958515))) (node (node (lf 14161207443) (lf 98964972601396) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 9298086850338686091310) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136904298930377) (lf 1022401787874983958) (lf 136904298930377) (lf 136904298930377)) (node (lf 136904835801273) (lf 12616974396) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2214830101) (lf 125353251864666) (lf 2214830101) (lf 2214830101)) (node (lf 139100906021045) (lf 9372062981116543303732) (lf 139100906021045) (lf 139100906021045)) (node (lf 108203214782563847118798918) (lf 124809469624400) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3326231))) (node (node (node (lf 1597587) (lf 3391845) (lf 1597587) (lf 1597587)) (node (lf 12416524455) (lf 113254932774940) (lf 12416524455) (lf 12416524455)) (node (lf 13893197963) (lf 1008919572671840334) (lf 13893197963) (lf 13893197963)) (node (lf 8389500973) (lf 118756785979406) (lf 8389500973) (lf 8389500973))) (node (node (lf 81000834017446539126980612) (lf 117653515763719) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071953480082866318) (lf 7896044227642150830124) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 16443449493) (lf 9372026976508780085344) (lf 16443449493) (lf 16443449493)) (node (lf 2056403) (lf 10737926176) (lf 2056403) (lf 2056403))) (node (node (lf 14429659287) (lf 963872583899070522) (lf 14429659287) (lf 14429659287)) (node (lf 1515577) (lf 9298185929530488422446) (lf 1515577) (lf 1515577)) (node (lf 1567305452923486236) (lf 1022431474957811738) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 139105000128748) (lf 114362363281476) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 14966546575) (lf 1117018060839911524) (lf 14966546575) (lf 14966546575)) (node (lf 12617973936) (lf 9150512904345811009594) (lf 12617973936) (lf 12617973936)) (node (lf 66527500755017) (lf 5903624713299868942348) (lf 66527500755017) (lf 66527500755017)) (lf 3309863))) (node (node (node (lf 1171591) (lf 3375473) (lf 1171591) (lf 1171591)) (node (lf 11611234443) (lf 1117005965339246620) (lf 11611234443) (lf 11611234443)) (node (lf 122609573945543) (lf 9372062995410194464846) (lf 122609573945543) (lf 122609573945543)) (node (lf 8523735119) (lf 96766955749396) (lf 8523735119) (lf 8523735119))) (node (node (lf 1140973581) (lf 138547525812252) (lf 1140973581) (lf 1140973581)) (node (lf 16174686381) (lf 9371909854331165917228) (lf 16174686381) (lf 16174686381)) (node (lf 122610110882003) (lf 1022401787203895308) (lf 122610110882003) (lf 122610110882003)) (node (lf 16712114357) (lf 999913477492047908) (lf 16712114357) (lf 16712114357))) (node (node (lf 10268893333) (lf 8926216268) (lf 10268893333) (lf 10268893333)) (node (lf 16711622825) (lf 1008905279020564532) (lf 16711622825) (lf 16711622825)) (node (lf 123710025179345) (lf 1022435873675477028) (lf 123710025179345) (lf 123710025179345)) (lf 3195139)) (node (node (lf 1319057) (lf 1144052852273938437) (lf 1319057) (lf 1319057)) (node (lf 11953940561512800755716) (lf 9298167921729048674362) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 136904835915977) (lf 6936714439023520940044) (lf 136904835915977) (lf 136904835915977)) (lf 3309881))) (node (node (node (lf 1384583) (lf 3473785) (lf 1384583) (lf 1384583)) (node (lf 90673421238057828838834188) (lf 138546787336220) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62127843434569) (lf 9298194958719975735382) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312605488510992464) (lf 90170020102166) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14026940557) (lf 810743599498428462) (lf 14026940557) (lf 14026940557)) (node (lf 1482805) (lf 8264952088618760306734) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 1022408384407977998) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130775) (lf 11811668016) (lf 16712130775) (lf 16712130775))) (node (node (lf 10404368996933625331722) (lf 1144027563506122757) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1126002723126591642) (lf 1026919677798596660) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1859779) (lf 1044959920737026108) (lf 1859779) (lf 1859779)) (lf 3162383)) (node (node (lf 125905692598437) (lf 810743593928343580) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023109831) (lf 1008923970718318668) (lf 127008023109831) (lf 127008023109831)) (node (lf 892971) (lf 999913475881435148) (lf 892971) (lf 892971)) (lf 3260743)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 1144013269854748700) (lf 2751782949) (lf 2751782949)) (node (lf 14027399365) (lf 1080990361923141708) (lf 14027399365) (lf 14027399365)) (node (lf 2056363) (lf 999895883829346318) (lf 2056363) (lf 2056363))) (node (node (lf 13624254603) (lf 94567060045852) (lf 13624254603) (lf 13624254603)) (node (lf 34637904994319) (lf 1144050653250650140) (lf 34637904994319) (lf 34637904994319)) (node (lf 6107619411) (lf 1117024657037197402) (lf 6107619411) (lf 6107619411)) (node (lf 811059) (lf 114359544709146) (lf 811059) (lf 811059))) (node (node (lf 83417800140907063963435012) (lf 1008905281503756340) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12416606375) (lf 8855401021365870575662) (lf 12416606375) (lf 12416606375)) (node (lf 6107521051) (lf 1022431474689376278) (lf 6107521051) (lf 6107521051)) (node (lf 9187586568371679461560) (lf 118759872987196) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 33537050976269) (lf 136348368306266) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091053) (lf 102260621803578) (lf 16980091053) (lf 16980091053)) (node (lf 131407143297191) (lf 124809469689944) (lf 131407143297191) (lf 131407143297191)) (lf 3277083))) (node (node (node (lf 106501) (lf 3359079) (lf 106501) (lf 106501)) (node (lf 15637749925) (lf 125351037075484) (lf 15637749925) (lf 15637749925)) (node (lf 5436448837) (lf 1117005965339344974) (lf 5436448837) (lf 5436448837)) (node (lf 16175177901) (lf 6493947549655459119124) (lf 16175177901) (lf 16175177901))) (node (node (lf 94567664820356) (lf 123154362794012) (lf 94567664820356) (lf 94567664820356)) (node (lf 26941189365801) (lf 9150422824656682041388) (lf 26941189365801) (lf 26941189365801)) (node (lf 134154915823764) (lf 9298240002412830916708) (lf 134154915823764) (lf 134154915823764)) (node (lf 1728691) (lf 7674593222366639472676) (lf 1728691) (lf 1728691))) (node (node (lf 1761431) (lf 1026922978548154426) (lf 1761431) (lf 1761431)) (node (lf 11511308765289616048152) (lf 9372026949020989390894) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 15101321423) (lf 1022425977802244128) (lf 15101321423) (lf 15101321423)) (node (lf 1139548161054703804) (lf 114362497499206) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 122056529363094) (lf 1144039658738401380) (lf 122056529363094) (lf 122056529363094)) (node (lf 103366442483872) (lf 8412679170193105797178) (lf 103366442483872) (lf 103366442483872)) (node (lf 62129454227497) (lf 999880490532110348) (lf 62129454227497) (lf 62129454227497)) (lf 3457325))) (node (node (node (lf 139271) (lf 3482023) (lf 139271) (lf 139271)) (node (lf 12550758563) (lf 1008923970718318620) (lf 12550758563) (lf 12550758563)) (node (lf 113813078204559) (lf 1035945568885227606) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114734831) (lf 8560136008302017871892) (lf 17114734831) (lf 17114734831))) (node (node (lf 2214731789) (lf 810742499852582956) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 1080958476085837868) (lf 1466419) (lf 1466419)) (node (lf 122610110881943) (lf 1022413881831981068) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007269) (lf 127554355527716) (lf 2007269) (lf 2007269))) (node (node (lf 10805780629) (lf 131950321729612) (lf 10805780629) (lf 10805780629)) (node (lf 34638710399003) (lf 1144013269854945332) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709958062288) (lf 124805710331942) (lf 123709958062288) (lf 123709958062288)) (lf 3383707)) (node (node (lf 15100813457) (lf 837764092583575580) (lf 15100813457) (lf 15100813457)) (node (lf 1630279) (lf 9298239979323086733370) (lf 1630279) (lf 1630279)) (node (lf 136904835899593) (lf 8560027917512914272268) (lf 136904835899593) (lf 136904835899593)) (lf 3440955))) (node (node (node (lf 1384581) (lf 3391869) (lf 1384581) (lf 1384581)) (node (lf 130304007577765) (lf 1080987063388209180) (lf 130304007577765) (lf 130304007577765)) (node (lf 62127843418129) (lf 9372062999808240975958) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507191877809) (lf 7674674279463350894614) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7674638256168252850316) (lf 95666437832750) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 31339638464533) (lf 837765193303277614) (lf 31339638464533) (lf 31339638464533)) (node (lf 12691792317210438467608) (lf 1022431474152505358) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2089207) (lf 114361021104176) (lf 2089207) (lf 2089207))) (node (node (lf 18143888236565) (lf 1008923970718318597) (lf 18143888236565) (lf 18143888236565)) (node (lf 68723570860085) (lf 1135006070466101300) (lf 68723570860085) (lf 68723570860085)) (node (lf 107598678076773038304280644) (lf 114355853721662) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3293455)) (node (node (lf 8412490009117514285188) (lf 1008901980485435420) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466157489772093574) (lf 1144031961552699468) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 811083) (lf 8559955861018387841038) (lf 811083) (lf 811083)) (lf 3490127)))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 1597573) (lf 1597573)) (node (lf 3288670245) (lf 102260621656092) (lf 3288670245) (lf 3288670245)) (node (lf 15638077641) (lf 1135039055815114828) (lf 15638077641) (lf 15638077641)) (node (lf 7584194661) (lf 101164599672846) (lf 7584194661) (lf 7584194661))) (node (node (lf 11476885643) (lf 98965106622492) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943850287122169870) (lf 6862999537914772619308) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1728659) (lf 1144050653250650202) (lf 1728659) (lf 1728659)) (node (lf 2056437) (lf 999889287967440928) (lf 2056437) (lf 2056437))) (node (node (lf 12147957909) (lf 1080962875541815348) (lf 12147957909) (lf 12147957909)) (node (lf 12013854871) (lf 1008901980485795886) (lf 12013854871) (lf 12013854871)) (node (lf 6510305309) (lf 15234940950) (lf 6510305309) (lf 6510305309)) (node (lf 1040507) (lf 972891874627551294) (lf 1040507) (lf 1040507))) (node (node (lf 10805797015) (lf 139646903238746) (lf 10805797015) (lf 10805797015)) (node (lf 174826577149998) (lf 1080966172667117626) (lf 174826577149998) (lf 174826577149998)) (node (lf 8781695141208057757862) (lf 1818723) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3277089))) (node (node (node (lf 1155205) (lf 3506535) (lf 1155205) (lf 1155205)) (node (lf 1400875) (lf 138546787221532) (lf 1400875) (lf 1400875)) (node (lf 7315496973) (lf 8855446074954330406990) (lf 7315496973) (lf 7315496973)) (node (lf 1957999) (lf 6493974571253223391252) (lf 1957999) (lf 1957999))) (node (node (lf 9961593105863866925062) (lf 126452763508764) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11216124826914795094032) (lf 1008900880974053420) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1761367) (lf 9298276032309361573990) (lf 1761367) (lf 1761367)) (node (lf 8121131109) (lf 828752495550857252) (lf 8121131109) (lf 8121131109))) (node (node (lf 3825410071) (lf 1116994971095728186) (lf 3825410071) (lf 3825410071)) (node (lf 16711622837) (lf 837768492777685044) (lf 16711622837) (lf 16711622837)) (node (lf 17114587343) (lf 15235022880) (lf 17114587343) (lf 17114587343)) (node (lf 1720444884832141374) (lf 14899871824) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1318945) (lf 1144040758115811430) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 1026922976333479994) (lf 13356277955) (lf 13356277955)) (node (lf 108807751456828358694338600) (lf 6493947545257412608012) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3375413))) (node (node (node (lf 139269) (lf 3424627) (lf 139269) (lf 139269)) (node (lf 24741897609229) (lf 1117010363385823260) (lf 24741897609229) (lf 24741897609229)) (node (lf 8191291231262545068174) (lf 1144031961552732246) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040911055) (lf 107762072190996) (lf 16040911055) (lf 16040911055))) (node (node (lf 5436088337) (lf 94566926204972) (lf 5436088337) (lf 5436088337)) (node (lf 1482931) (lf 8855446056262632734764) (lf 1482931) (lf 1482931)) (node (lf 118211661586583) (lf 1022425976460066828) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523817079) (lf 936839987327385638) (lf 8523817079) (lf 8523817079))) (node (node (lf 14563942553) (lf 113258623877198) (lf 14563942553) (lf 14563942553)) (node (lf 94905178115550791936065562) (lf 9298086853637220974644) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1013431976446263456) (lf 846773493613166640) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3260681)) (node (node (lf 11476967587) (lf 94564040146972) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 1008919572671742028) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9150666052579048063144) (lf 8560081960708442816524) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3309887))) (node (node (node (lf 1646737) (lf 3539325) (lf 1646737) (lf 1646737)) (node (lf 103915460010125) (lf 1035953265466703900) (lf 103915460010125) (lf 103915460010125)) (node (lf 132506252353743) (lf 1080987063388209242) (lf 132506252353743) (lf 132506252353743)) (node (lf 1085498367919587536) (lf 10066837526) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1812127763) (lf 1026916381478387758) (lf 1812127763) (lf 1812127763)) (node (lf 93091568025196665124454420) (lf 9150422825756193669166) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14564384969) (lf 9530269710) (lf 14564384969) (lf 14564384969)) (node (lf 2039929) (lf 846777889176649784) (lf 2039929) (lf 2039929))) (node (node (lf 15944730714125) (lf 1035945570965700694) (lf 15944730714125) (lf 15944730714125)) (node (lf 33538661785629) (lf 9298167918430513791028) (lf 33538661785629) (lf 33538661785629)) (node (lf 128108474179749) (lf 15235317828) (lf 128108474179749) (lf 128108474179749)) (lf 3277077)) (node (node (lf 1368103) (lf 1135002771930857500) (lf 1368103) (lf 1368103)) (node (lf 5973286983) (lf 136347495645260) (lf 5973286983) (lf 5973286983)) (node (lf 1958125) (lf 84671925010446) (lf 1958125) (lf 1958125)) (lf 3342673)))) (node (node (node (node (lf 1204363) (lf 3375457) (lf 1204363) (lf 1204363)) (node (lf 7046832169) (lf 1080966172666970140) (lf 7046832169) (lf 7046832169)) (node (lf 6107553867) (lf 1144052852273938508) (lf 6107553867) (lf 6107553867)) (node (lf 8389501029) (lf 9529966606) (lf 8389501029) (lf 8389501029))) (node (node (lf 24740957921293) (lf 9060319260) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318524477583) (lf 8855247897879028072492) (lf 97318524477583) (lf 97318524477583)) (node (lf 14564352149) (lf 9298185957018279116896) (lf 14564352149) (lf 14564352149)) (node (lf 2056439) (lf 101165807632416) (lf 2056439) (lf 2056439))) (node (node (lf 10256777027746147745798) (lf 1144013270325116980) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 135252279705750) (lf 1135002771931217966) (lf 135252279705750) (lf 135252279705750)) (node (lf 8389402701) (lf 1022413882771505178) (lf 8389402701) (lf 8389402701)) (node (lf 2089211) (lf 15570108478) (lf 2089211) (lf 2089211))) (node (node (lf 14966595735) (lf 1135030260326170720) (lf 14966595735) (lf 14966595735)) (node (lf 12685090977) (lf 7896134307331279798330) (lf 12685090977) (lf 12685090977)) (node (lf 66527500755045) (lf 5903597691702104670220) (lf 66527500755045) (lf 66527500755045)) (lf 3260709))) (node (node (node (lf 122887) (lf 3441003) (lf 122887) (lf 122887)) (node (lf 3959775243) (lf 1008919572671741980) (lf 3959775243) (lf 3959775243)) (node (lf 100949364581849158054887438) (lf 9371981930616901648462) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7584210991) (lf 6936714443421567451156) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892706443) (lf 136347495137287) (lf 13892706443) (lf 13892706443)) (node (lf 11879702673) (lf 9298086849239174463532) (lf 11879702673) (lf 11879702673)) (node (lf 12618104419557713788998) (lf 9372081028500401651824) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 7852564533) (lf 936838887815757860) (lf 7852564533) (lf 7852564533))) (node (node (lf 5972893717) (lf 1135009369739460666) (lf 5972893717) (lf 5972893717)) (node (lf 16711622825) (lf 9297996781644673400884) (lf 16711622825) (lf 16711622825)) (node (lf 6510288929) (lf 1022425978070679588) (lf 6510288929) (lf 6510288929)) (lf 140204511772910)) (node (node (lf 1297089471455658000) (lf 1144046255673950320) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 1613893) (lf 1135009369000984634) (lf 1613893) (lf 1613893)) (node (lf 128108608659625) (lf 6493974566855176880140) (lf 128108608659625) (lf 128108608659625)) (lf 3178809))) (node (node (node (lf 79791760605869320014184452) (lf 3375481) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 59926672416781) (lf 125351037190172) (lf 59926672416781) (lf 59926672416781)) (node (lf 8781650092016033906830) (lf 9298167937122211463254) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040714415) (lf 1044957169273602068) (lf 16040714415) (lf 16040714415))) (node (node (lf 11879456911) (lf 1116987274514333740) (lf 11879456911) (lf 11879456911)) (node (lf 1466531) (lf 9298276000423524368428) (lf 1466531) (lf 1466531)) (node (lf 8191327264458147414166) (lf 1044959917515800588) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523800663) (lf 101166881374256) (lf 8523800663) (lf 8523800663))) (node (node (lf 50031738724379) (lf 1080977169192976462) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126003273486450858) (lf 9150548929844295155764) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 811075) (lf 1022431476971077688) (lf 811075) (lf 811075)) (lf 3195149)) (node (node (lf 88253503491431971867082756) (lf 1080958476085461020) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127008023060679) (lf 1117005965339246668) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150666052578913616040) (lf 103363488743436) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3227973))) (node (node (node (lf 7379454317793767374980) (lf 3441023) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709976289488486540) (lf 1144039658134208540) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 132506252353681) (lf 1035953265466703962) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085498367650955440) (lf 6493974574551758274586) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12013707411) (lf 1116988373152940039) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 95663552036910) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711950553) (lf 1022420479438716948) (lf 16711950553) (lf 16711950553)) (node (lf 13872496543863466033208) (lf 8560226100085774745656) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1946378253) (lf 1135024762768031830) (lf 1946378253) (lf 1946378253)) (node (lf 12685107381) (lf 9298194940028278063156) (lf 12685107381) (lf 12685107381)) (node (lf 9003056068993060733092) (lf 1044959921408114758) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3211543)) (node (node (lf 11745435815) (lf 963869282075574300) (lf 11745435815) (lf 11745435815)) (node (lf 7047028805) (lf 1080987063388209228) (lf 7047028805) (lf 7047028805)) (node (lf 1941675) (lf 7674584203072756809742) (lf 1941675) (lf 1941675)) (lf 3473751))))))
set_option maxRecDepth 524288 in
private def p28068 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc827e0c37306de233a7dfc6970d3e0cf43854f858d3e180c34b85d10cee10543844f298a0a1c324c4c989130e01fa5c0c4f30eaf017c3ab8808935f26b44d7807e96fb038403f4b7982b201fa5bac4f909c12d5632486df1f892d2e16582c900fd2a8615d8653054d1fbe1aa87ef0a2112d610b81de895b12b434d84b490770eec1db84aa8ffb1c7c7c247ef8fa61f6c40c47eb8e3e1bac32a873e8e871c747e0452d8a5a3efc59e473990ca1ff2296cb6d16961ce42968b5f0e862d5429487ee8e8714b45af8fc3170a2d2c20e8635154208ec3188b790ab618b45c0871b0c2a17e42fb863d08ca1d0c2fa83cf107621ec42386670b3616745be86f10b2514b67e18b851696107431a8aa1047618c45bc855b0c5a2e0438d8615208a2e1c3f5852d16aa18f4232886f8bea199c7f5883a8a5b185438d8fc3170a18b45c0863116f2156c31a8aa104762d2c20e9045170e1ce429687ef8a262dd23f5c7391f862e145a5841d0c6a2a8411d863116f2156c3168b810e3618542fc85f71232166c2ce8b7d0dd616542c9830d079e1d0c5aa852d088e0f741f18b75079a11b4793856d1d951d0e31e84650bea1fac21e473d90461fba39ccfc3170a2d2c20e8635154208ec3188b790ab618b45c0871b0c2a17ec2fb87390b3a2df43a18b5f208a2e1c375873c8e873f0c5c2862d170218c45bc87390b3a2df42cd85f90bee246437885950b260c341f283df079a3ca42b68ecc8e733f0c5c28b4b083a18d4550823b0c622de42ad862d17021c6c30a85fb0bee1d0c5af886f170e18ec2fa883b108221ec42788471102199c23287388e873f0c5c28b4b083a18d4550823b0c622de42ad862d17021c6c30a90450e862e1a822c63b0dbe3d1a821c0ed00fd41063ed87d2906b213c41a4fc98a623d02574c5f51f921f4239ccb551f7e2cf438b87330e7240e41ca8ae890f321e43e587358e2e1cd43468350a07f3df4436503d8cd240ee15682a48e8717ec2fb87429f9715747e550398dba1904399503784963fca81ac3d30b0d40ce1258f5b8e420e0c7ad47298c5a1ca2818c41300fd1e264348788a05f1e5c41ec75700bd1f0e42e87c28fd720f443887ea9017202c3e3c81d0f8d130624784c09f7f2db43958fbea05b16342ed502b824601fa814c63b0e65409e329867c8e570e0c3955025908217d2395c7210d961caa437c6ed0e791d2e3a5886ea0471194336502185ba3f623a7c74f10da1c9280fc72104960d8a80ec0c108b5402680487fca0371a7435784ae901f21ec40750198e2e1ce2574c6df16fa2ba45af901787ce175a7a6c7211e994056128816b1fe5404e19382ad07493d263908f48a023125424b802aa01f1c841b3500d825e06ba805c6f5025e0c92272c12f09bf139435184dea013219443f4427884e109401550079fae401638b86dd0c821cd22c5c55d0b15400e11482230af53ff63168ffca00315942b4820a9e8f3d1c3994fff8e9e20ec2fa48178bea21b443d883a8e9b1d3440b4ffd8d961c843934ffb90e220427fcc2451eb9121e24388109fef20cc43f4ff58ace15a40154ff38e420b741b34ff18dbe1cca7f7c86f10e221227f6cf3f108d3fae43d88469fd318ec7f3c7170e693f962b186c90c6215ea7f1cea71ca6060c6f04fe190da3f6e3a78fda9fbf03047eec24b054d3f6e43c87329fb31bd4097831e9f873f0c5b64fd79f7a21e27eac31f1fa71abc273483390ca20ca7e8c23d05293f3e11c82b105293d167a285f49f9b0e3c7c14fcb87a6162a3ffc835109e1ffa7dcc73b1f720a527e4c84f10813f1e303860306bd3f1638c823d072a057c7b9cf730e753f0e28e8a0a8be7179c2f9866d05121102399c7170e653f0636587269f7f282c28e8b849f7b21ec4364fbb909e1eca7dcc7b3109e22027dbc6e9067a1c3a3abc8450ead3ed617086b1020e0c7a7d9c3b707d50c3601d822303aa07c2181c3030d3a0c32054c03704e202a27d8c13b01ea043c0de8faf8eea3eb643587928203040407f86b09f570b641af4fa985ae0c7a7d3c03905ae0b8408c45d78de6175a7d2c4c7099a1ac27d1c03902a201fa7d0c1d503dd3e7e36983069f3b012c120824304153e6e025822700fd3e6607e81189f2f08741964f9581fa054408c4f938812111c2444f91809a103403f4ead9d5a19947544f8f8aca1c7c37586b09f1b09dc7c44f8b81fa0bfc08c4f89806e02a23cec86b0f393e1e38f86e31f0b197439f4f838e3a18c4364872886930d1c1a4807e9f03105c03f4f7f8cbe117a7bec87b0f953dee0e281230365121e3a5887c8903120403b84869ef304bc0da4f778e4209141c083629ec31c743658f609eab18a47aa4f7587160e927b9cf5706a93d462ad86bf0c463d427b8c71d0c6a1b2c1c787289edf04bc2704f6d85b20c2a7b5c5630af13da637a86b09ecf106c2fa4f6585ba1ac240fcf3f103d3d8e38e872a9ec318d43944f5f8d7a189c1bc87249ebb1c847adc2dd06bd3d66362870c8bc31c5c39b87390d0617843924f5790fa1f3643887cc9eab02841334f5385a20d427a6c2dd04960d7a643cf4d190d1cbe38e872e9ea307742b94f4f882617727a6c51715013d2e3b388690fe13d2616e83609e8f17d443e8f4590e220f27a1c6b50c4a1c927a0c71f0e853cfe43d88788baf159432c82090b3117562ea807d0bad) (q (ReplayFast.packedGroup 6 0x1347d94fdf8cbe3f7a851c6471fe13eae3908faa9f43088c7d04f9580723e527ccc0391f3142860458f8c8417012c10543ed809a0fb21f5c04d07d50fa602683e887df01341f747418e3e1d0239fc71f0e7d1d1638f874483df00ec0f740ad806e02b2055c03701550ef62b383bc823300e408c40c3808e030a2ccc5650b3102be01b80ae8af7158c2bd457f8ac615fa2cbc5650b2d16562b285948b2715942c941ed807607b20fac03b03e907c601d81f083e700ec0f943cd807a0f321afc72106bd0d86390836086c71c841b143658e420d927afc7151ebd15f62b1857c8b03158c2c0472d8e3a1cb2393c71d0e4d3e7638a8f9c8af318ac2bc50878c5e421a800c04b2001427e12e82591ba1025604a8612a12f0fb42b383bb0d61126624c849b0055424e7508f0d0a863c3a04dc60b0c12026c7fa508f8c82162283ac6990d421c22831c5650412423a830c62303ba098a803c2dd20153e7638c871719313ca63628f289edf1b7436f8c669db314ac7b74b2b9c3e0a3476c49b79d0e05c46ec49ad8dce138434d870c92d31b9c36284f90e1924ce324864116551c4e24984b08e231c4434a871291e7102c20883bc9083141c831482b830e062c6d7433f8dd2174c19f870a8f9715640cd854e8e9f1b1428187088e77194423d867c80c341ac03046978e2a1d3a030c06105821a5c843833d0e751a5e160824b05ba1ba419e8ff3063e065c1d64061a0d61a5c4159097007a15e47c2909500c223944888905123e187c35d823d0c891ece37490788c8b0e5449940618d2e20ac84b8f850c8a018239dc393074d191619e82530726424a030d095212e1c5401e857900c223dc49788d9135a0b1c1ca8649200e3d4c4d187d30dba1f6c442873a80c300dc01d806f00c22334163827d0dd20cf480386071f3a0eb4448867d063a1a74386854d0a4623ca030c55b212a425c01b8061002e00ec03780710f661f2c1ca88e30dd20cf4163907504fa41dc803859b0c0e18447ce89b7064641e4322812f033e067434e83ed13061c3422f899709d225a424790608f97226428e89288f67425484b87cb0f662102848c1cb07593e1601b803b06d23d9c7e0890506f223427b3c2c7050524ce32488798e2a21e245bc039007a4242420c6bd0e2a00f42bc88cd11a223647a9861f0e9d1ece84b803700760b1c13e9007046e181c305867d0f66224429288ea8f671ba438a803d0af221043d9892e9083192438a855b0c3e3e1449988b71ea6148c3e8899b109e11dc420894d1ece25727c2c61f0d7a3e123e5c03d0af226b447182c720ea401c2cd87cb136d425e030806f002a425a3dbc55b104a1edc2b882f50b360c9c385509d8d76187c392c7150e49426e2b2908ea1330b1c122827ca12f1ba416e90790416170483950958dc641ea3d7c84f0f5d424e01c803b1d7a39441778ef8a12313fc2564f53847a3d4a847c5c10dca41c23d9c649007a15e411e82d106a21f443e9884f0fb61ecc4429005134617048389089a00e07dc1568294a10738f46e281771d05401e2e0864d0cf13ef60ee8eb490f31c947de88788fdb213c3f64f8795d237040bb8e8095d305bc0c18db88f97187c2ad86bd0e2a25045748903047a0b441a887cb10f620942b7842b12a91d3e3a787ca9f0b1c54803872495d32504481823d05a20d443228ae8905741cc2e089b50b3600f42bc89ab1f0a194c84388e105823e1c4e490892106190436e87170c46156c35f8571104a20a4415887b10ca213c3e5882f0f5a1eec2c481f7054a08dc125893d05a20dac8484f85a1060cf4374890100de018483985c1002a082c84789b50b3600f42bc89ab0ab61a5c35f831d059e0b7449e871b047a3e14470862306d615c44128829105621ec432884f0f961eb43dd909186ae099c17b817711853e16322803700763e12847d0730b8226d4322803d0af226ac01b803b0d2e1ba419e831d05ae24740ee88e11f0b0b1c13e86070e7e3e12846c2f5211720ac42787baa11307748415087806e00ec15d824104f9421641488650f59420e48e906b8d8e41aa7c2c9c90dba3e12840c6070cf941ae01c803b05ae41aa83fc20f1aa90d9e14e8366a0fb092c155507b8c9e1cfa83cc33d063941de19e83aca0eb00dc01d86790c0e09f2839c6c520d941c63268594a0df194c1608678a0db0cf4374870a8af3158c2bc4f85806e00ec14183690716247413e8717046e091449e83950e760b4443e87cd06a115e636185c90af11a9e427882a8d2f3e1401c803d0d4e1a5c259506b867a0c22834c52f0aad419e32085868eab21743aa805e8f331fdc0dd87d90f3141960a5807e9007200c3bec8690ef9418e284807e9fd705547f5485590e22154349506187a61ffa82fc1bb20a341443c04805900a1dd64358774a0970dbc555504987fa13ca403c80710ba3efe3ca81c29f5b03cc08f4f859f7e174c7c28603209619f419e90488ebf3eb43af505b88fe01fa824c69f0d2e1c34354869f20b64174824807ea0bb03ac1d6505b8d521a7c82cc04900960c9282bc6bf10af219442b8692a0ab217440350538f221d9e4348766a0a321743ca504ba0961a7c34b904f867a1c323ffc6e1097e1ffc2c3504d90d61d7a825cfbf0d3e1aa43838fc51f7e3e1438386a90d3e2d2c824c14d063d411e0ab8feb81d201fa7e2c0490096) (ReplayFast.packedGroup 6 0x2aa3b8c7e90ee146ce32c82a4a36303cc089479981ae1e6423851af821e0cb43e3877883f716140fd51ad8c6615ea8d5c003014946a63be811ca34f060c08851a581ea05bc0884807900e13ba8d1c7070832176c2c08707232218ac2ed51a18fd21e1a22ec3b30781115e22b845ca33f0f043ec8764a33b01e4285519b81da122a8ccc0730a15465e34a86a3095d46560ab850aa327199479e51918e0e17728c7c3f90ea9463616b9160a3171bbc3a04fd38dea04bc7e9900aa3131bcc32c82090b29461e31a9108864708640198041026e20f218dc3230d4a0c6a8c2c23508321c1c2ef5183893a128c35851818896030a084c10901160d6c0b645758aea0f328bfc1090d6145f632b86f30b2945ee0798110a2f30b5c35845778aee177a338c6cf0ce21602188c31506221ac28bbc3170d6145d607a8177022145ce22384d907d145c604580aaa2df0fac2dc8484a2db020c05a80a50ed341343b4516b821e44ec08f516985c200aa8a8d1510ed51cd679f8f7d0e691a2638d8689107e1f4444087348d131a2434791679fce3d5e7ab8350a2cb02348b1c0e701554586374831ca2bf146428e8a2ca06300f4818515d90521bf28adc6db09d612fa8acc68d06a1455e07b811c9d37032c0648e9aa2ab021c05a515381ae03346fc51518f0204728a7c6f30b314536324823d10f1452e2008d88a293126427051478d5e138276cc4071db14516414887ea287074c0ef426d84da07ba8a0c72105ba3da289fc24506c544f607180aea2771dd43bf513981b602ba89bc6491fcd44d6366838705b21cbc2ff8364a267086c41e512785ba449c894513186c20d8c35286070e7d44be125900ea25b2dcc64e81dd15ad44ae1048324a2531bbc39f51278c0e403a892c6350e5d43be37490eea2471b4c35851218c6a447e1c7872e90e31924438511d870617fc7ae511b83b615c288cc6570de20f9c2c9511783ba1afc2b85115866a0b5c7cf511386de216a888c335221f0dfc1d450f98dd243e2886c38121a5442e19e83a8a2131b3439751078dde1ff2882c33d0d821c32881c6d910ad4406366838d0e5d43fe16f820aa1fb090415350fb83ba0bd287cc6c5209d43de2138612a14b1b448524fc78e823d043528fc6a1eb1b8c3a04b298c922ca2879c2b9075543c637186c78d8e43be1a2870ca1db07ac2bd50eb84a20d8a874c59b0b29439e12590c8a05f40bc0dc50e58c2209fa871d0e317060db45e750e386f60dd459d50e1a1c20dec1bb8adca1c32e0c1be8a9e8bd317a439950df892612ba86ec3e300550c1e16c8306a1b707ac86cc6330b01435e11d8354a1ab12cc0ab84110a15434e122835ea1a30b6435850cf848a4322866c24f04a24042865c1e304f543261bf8faaa18f1bac32a8744a18b166c1e785929faf3f5c39250c3876e0fa2349c8010d25430624984aaa17f0f043ec805ea17b1fec42f50bb90aa21f285cc327060941e63189078a16f1b14281870ca16b11e42ab50b382b2142a858c6b70b3e1bf2857c2350bb942b64148812a157054408c50a984960d7a853c101023142960f58304a1331d1c3b450958efa1d22847c6cf1ed541e63648f6aa0cf0afc15e807ea08b0e0c7c150358c621d0a812c4cb0a153fae11581f49f9f1b043854fb9846617627d8c2c5058601fa7d6c4eb0df50d6611e83589f1708cc2ee4f678cb61d127a9c739097d115e30284569db30edc1f64ae99e8a20c23dbc6bf0f6d1fbe38d87ee90f71c5c82245f38c9617ca438c7171f711ffe2ae87fe90d705bc7d848698dc240d2432c55d211d218e37a8ed886cf1c841b3485d830a2ba242dc71b1ea521660208fac90a71574833484f8c5e3d9a426c62f213121161188fea90870b7483c44b5806612d2417c63f1f9d209e0a88f8a86ab1c6c1aa456f8ab615ba087c031021d161e2ae858683c300cc0f041df8066077a1e1c03507850f0601a83c0878b00d41e240a7805e029a051c02f0145029601780a4823f010408f41218082048208ec0410239044e0188112816700fc05940b5807e02d205bc03f016d07ee02181fa83f3010c0fc43c7806a0f1a0fec04303f90446018811087af01141eb43d9808a0f621eac04507a91cde38b87368b1315742c447ab90e21eaa411c871104d1d6e43d875a8ff721ec41747f590f61fea007c845001d1f8642287e08f3f21143cf4763908a1d8a3b6c8450ed91f9e42287f48fbf21143f347db90ba1f7a3d2c85d0f491e0642e87808f7b1f6c3de47b18fb61ec2400c823100120fe42790249073213c426482990ca218a3dcc8650f711f8e43288288fb31f643f1481d8fb220e2406c7d910191fde3ec87f68fd31f643f447d7903a1f5a3d3c81d0f4d1d1e43587468fbb21ac3ee478b90d61e2a248c86909211f5643487d48f4321a43d0469390b61a4a3fcc8590d251d6e42986928beb210c2fa4759907e17d2248c7f90921017e3ad805e8ea71d6402f47518ea6017a3a4c75100bd003e3a4800e8e8f1d1c0074f73872a192438b815f047a3dca3e9c7d30fb622147f3481190fa21c4408851086a31c6c1a843598e360d621a9c71b06a50d5e38d83569e871c547a145118e3214422b8c55b0ae115ce2ad857291e7159c479471f8e3e425283dc71f20f541c62b290709543090455047298e3a1ca2054c0e50151400e2b190029f67))) (q (q (ReplayFast.packedGroup 6 0x225c03f4fb59122224c03f4d939b2636342a18d369e83103c1e64e278d421ab47e2465b8072196a6b1cd4b1a0a0bbc6b14e238ac61594710ca7b150e16745414e1f80be1f641e34e17881e344e073848a99f734d40ba81870f9234b468280651f311f260ba87c8938b1d549204939861a0a9248dc0e70905244e11681f091ff35f46c784bb1a25221e15d8678903b089410547c99a5a061c0c58d0519be196e07e808b1fe916de03d80790bb1164632d85371e81136e31d86d71fcd041e36890ec820b10348164005808200146fa40558eae13ba029c7530f8e3e5a028c5f70bfe0a9a002c0450086388c70584db0b1a163c2c88887000a1c24083870a800b33e467d80431c16011471184db0b22221c2c68005020a014471383170402460c7b5857f0c6648e2028c1050ad6010c70583131c2e011471184db0b1a38ac2c1805100aa014c37c85b7103a1f241984105800a010c70583131c2e33e467d80451c46136c2c88887020a1634715830d1c0623fc71386f9123648ec17781191be123fe0218e0b000a0c347018cf919f6011471184db0b22221c2c68e2b062e1ac48c1849f11fd221e0228e230086382c26d858d1c5616440028cfb19f21a743678313061a385c70188871c4e460c25388ff9c4249146f844db800a010c70580451c46012467d8cf906320c5c1898e1709b6134c26b89691c4e1b3c18688ff1c06221c71544db9c2e010c70580451c463b6471089390d8a1b3c1868e0311fe38ac443856d1c4e244c25384da91ff08a447f4939808a388c76c8e170086382c67d909700fa102c20690b71c4e24e41869239135318cc7b549399c563884701857f135123fe20685da910f1b3c36289a90df2388448d84a909b70bbc6f8414b81f60462002c0431c1601147118cfb19f21b4c8bb86d30086382c0228e2319f633e444380050296053491f8e171c4e163437c8e2a800b221c00284db0da6010c70580451c46012467d8cf906320c5c1898fb5212e1ac470b858d0b1e080410384951c560fa437c8e27093e142c184852f007601fc213847908b5221e002888709b61b4c0218e0b008a388c0248cfb19f20c6418b83131f6a387c84b86b10412081c3f5849511fe00ac4e28395127205ac4c8c37f1e91001626d86d305ce010c70580451c4600140288cfb19f21bdc4c88df102261dec4069243008a388c0288055096e134c2788e2693231b4c92186d309ae0be44b444db8da6010c70580451c46102c91e80431c16136c0228e23081a38ac2058e2705ce014402a80530df20cbc45f87c9101a264428b84f2a05b08a481649a98df215b44d4524585de15b4489524380920c6418b83130e16163484b44db8626385a26bc4d709b61ac28bbc4d709b645da920c795038148fe03d83ed07760c648bb523d86320c4c386523b828e052c6f882ef1c2d48e60ea81eca46f03947c4515b891e456a91ac2dd0de60c7a919c2e3049e0d7a918c581045e3daa917c1531f3115be35b856ea45b012402381b4a457123c28852298cfe0e8c3885227869201fc2e987109fb73f6c42f522589264502911c5650de2448a910d0ab0961442631683872211448e2499122a43f1ba418f521d8c4e486e7eb8732a4331b2c3944681969619fe34085f70cfd21a62ae88688c9f193c894521782ba449a3fdc7fb10d9470e43a88390ccd27de8e189ef0f7b1ef44fb89ed0a3227aa90ac7551f7d484e3748f64a423168437d520f8b561bea906c2eb0ae1470e8e1872b13ed482e0458362a41317048364f658e423d92903c87f10521bea902cf3f2071480e12283811eb9480636881eb23ff0e2c18251fda3a215c28e0c7bd13ed139629984e4a1df0b5c4fac6f5063d1ef636587bc93e71bf44f8c82910951ef63de89f313cf18b43a149cb8b72193433b47bd9ec627ac30d90ef13ea47041b487430c6a18c44e589f10b560e0c4f4823b071a279c16881dd0ae220b43d887bd04c60bd415691fb864e42423fcc1dd0ff21a9c2b851f19ffe1ea285ac83f0ff107260e490b4a38b08bc0fa50ef8e3a13fc3a18f630bf2185431a863106d2272c4f890ef13ce07748e28497895612b4351849721561c328e2c9f123820efc8fc8573095e20b408687bd05ee0b3c8e251c18d6647044f791f113e21adc35f89f513ce13fc87751f98d46125438491f788260f328f8d1f1206a27da8fac3d3214622043f6843ca3e347044f786b513ea13fc35e89e70d6643ba431c49310c547068e089f723e227c435f89e70d6647ce1c68f62a3e347044fb86b30c621c9a8f7c63b0c3611b433351ed84760d428f5c23b139547a62cd82ad0cd1479e20e887aa3c718ec36b85ab23c547963658f62a3c746fc7f351e1839614bc2aa51df84f60a0416280aaa173220443f86a7105215c437e81db217147368e68880a3bb14748edc52515fd47660f5863304f5475e1a287109047208c424515da2ba21fa8eac5ab0ae2474437e51d38926142a2b7c5ab0add47464118860a39f20a4333853d0df5446e353911a90a31ec442851cd907219a28e5c6e9066e3ea28e4c6bd06de1c928e3cfed0e65471637486b0a387148c8e0c51513d943b631990eca37f3fb43334c87990e32828dec5d300c201fa8ddc4810916038422f51b982fe45b28dbc0c90371041e383870306261652082c107020a1ac28dac08901b6) (ReplayFast.packedGroup 6 0x18ec30b84db0b564732980c6210ab6077411c83771ffe1ea47aa503d8cb24624104859b20794226844909aa5ff175c8c492f7881a0fa296dc5f70d2a1cfa8f8c2b1047247c413249f393e619a217ac36b05e9482e05083771b8d0236056808d241521de3d888769faf3f5c7f3505b88fa416a964d1c9207e444a95fc1cb075547b6168836b23d90bd6168823b06a21f443e787af0f721afc0ee906105ea0ab48fcc327074d0cce0a28332a37b17448de4faf82763eba197c137065d127624e91f8a35f04f48d7516f881245ba95ec14525fd417e07b905ea53b1b5c964529b81ee4af293fc0cf2535491e043927ea3eb05c492351b9818e46e28dbc141236d468e32391f490d708d48d14031806221aa949c13926014a0620292f6a3ff0cd48ff527b819a4afa93bc0cd2501499e1ff927aa4a704e493b40a7819a029a8a1c20f2285340e0a18d02a493037c93351a78276469a8b6c0c722d907ee10a81faa32308d48c841c98a5e07228afc51522bd43ce1c090f2a1631b648584575882e15d28c6c38725b545ce0ab929c8aef08bc2bb51538a9a4a4a2b7c6170add35ce0b88d72866f0cdc8c648698c8621a24e5c62b13953a6e204917284db08ac13649f7819a3a6a432c0d922a5216636e886490a704cc42c48438dba214a413c6e910851ed601c8826856f032c15b92490f6927a64fb89e88127037c0494005807e001286dc0db24a51b4636890daa187101c8614fb3880e3eca7d0c03b1f414c3632f80c10555480616b833524014c2e361906c96f308c45bc53098466177a983c0e7015d19c620b90af0ce24a32982c6cf0afd4c0e204844707dd128625084a90d614c0625d80f7023d4bfe37c8330a5fb010409c8754812b037c061809301294bee32f8458827f03d409f817b02214be6317867aa5ef051437c84f2800f00d43ed8755000e0f0297ac0e5259d3d2e7a58470a5e7181c308845ea5e31ddc08952ef8bee181c13d52ed803a0f327c0c2331f014bae04c80970c254ba607682330cea0b32973c0eb09154b9622692e381c2120a868c72121a147fe16b91fea5c31a6c351870ca5bf10241f55199895a12ac3698f98a2a3455407b9150855301dc8cc42a38552181c15152dd8b76462296dcfab0d9a17fc39752cd8dd24b3296cc37314314b5e16e92cc903f40a440f8544a5ab0cd47d452d38d3a0c7a1a9c36d06a54b4607192cf81163e22966c33d063d4b2e30c91c8a5931ad490d52238c9a164a3ffc3d30b3e1ffa3c4c1670f121dca4e2c0f3138945ee099917a9aeb488c08c432f865e35d408e517f87d24a1c1f6410b821645fa963c083018e0292962c1d303f14b0e01a83fb10791d7e3af80a4a583102c03f52bf810e4a0295ec02f01ae04d402092bc993b327464347e98fd2017a937c2ef24dd4af641e82838f06047213cc2790bfe0a0a95dd1511b494ae60ab9186a56f05dc95652b583da26a40f852b381c602aa958c0e31f114abe069843101494ab604280a4a0bf04d482f811ea55708d403f52a9826e088408e83311aeb1f1c3c249c5826627146ba52a78bfa117a952c083018e02d2951c40b07d1070e3c981c2a54310bc1e0529ba09a1f7494d529f893e129c188529d882a1534285529b886a062c1e0800b0149463e022918ea533004c00d807ea52f004400c807ea52b10d40525293882a03ac241529187720f32080c1190d8a0402947c6e70dca0fb2946c2350bb54a2e5fe8c730a32327a944c47910814a1e32b8594a34b04ec8d2528585fa3e52405c08d011e184a199c4f310160cca941c293016548e61119238a50310ec05a527f851a02ca92fc03124bd49f650d8a0506de29f293dc3b30b0a0f5a053c0830862029a93cc49309cd461e01b80e300fd114e35a872487230e448c3444f889e114c30952778976047a93ac213065915de20985768ea71d4c939c7c7065944ce0198139008210148995271826a03dc82f811c900b04fc088880509dd49be10c832ca4db008c061526b892613e436284b0938b44ec088429d81aa2712049c093053a030a7d7c1bb1f5e0442934c40708a2430a7c0c0ed1f01499e14f820b0042030a932c03507fa20f26d2c0870165217642e8da502e636aa92ed25d031205cc663526389763452677c0c919dd447e31a8699223d4986176813d021d41fe0998d7581e60472608c59d182133fe67f8d7507f6362269ccd3920fe352a8a1c2f12285497e41e87770221491692281b8a4bb348c0b88cd2850300ec01b82808f8b20f437c87c49ae7033c04280a28f8b1f141974d398436085469c4cff88060ffc6b94cfd99fe06140b98cfc99ff33fc0b78d22a4b7033c06b8cd8a4b328c42cf8a2ea4af006403180aaa4ab388c696524385fe490a929c08901853f162058fc49b1f361c2a18d8ea48f033c0429246a4a3388c6ce51e3851a33d28bbc61723c5388e2b185651c45340e09a813b1a22052c6814803823e200c2774e239c4645dc927c5a10b5629da926c0c71079492e40484f28297051c0a552498ece02ca923c0a30ebf1d7c0dd5245a3521e42921c5630ad2244a920c5630aca29b42cf8a6a9943327464d85ab194132762cf85a1193948fe09a811ea47b01140208d0ca47702ac00f8118a2ef158c2b290ed9502167c53c50978176116a816c5410a7e360a7e2c5650ace132c1f64897912a)) (q (ReplayFast.packedGroup 6 0x511613892f4a8871b043935441829e3e621b2c0ad264e09441b2525f81e6497aa1fc41d107d4f962b193e4a57b088495e52478196491a8dbc173236d4fbe1c593eea87b1b7ca06458b8dba162a9bec60b26f9445e3119116a32310648c851058dd24412a1dc62d220147467c8807f008e115a85cc6b7217142c603a85dea11b188c88b81dd211938ee311859f222e47448584dc3a71e037c0d9482b905638ec0c88dc2a71b105424151eb847a47aa8f9c6eb271917c6409881910ae41042f883568d9b1b348f951d98c624e128b2c2c7071607ac8ec92ef22ca213aa1cc0c11efd27c62d5920f13e218f42348666a86f18e433354358c6244027b3c5ab14fd1bb63768f66a2d703cc8b55433847a0d42811c61b20450f9e37883e6a8630edc1e6542f8d9e26a2a16c59b020e320a443c62f0ca6221aa15c63b0ccd40be067902ea853186c55d54278c8e4d12a12c5150a3e2ad287bc65121ed200e09c880288d711ac21e4b2785622c9a1a9c15f06a54dce3129372a843156c3109420a847143442b54218e36192411e883e8adf15bc90783bf09d212aa907c6b7241d507e20884b2a65b0904996452989ea14a42a74a9fa83e2a7c1b689dea83f0dac1b88a08a2cb4594990541d81820ae432f90fca8373ecc271541983964ca2a0bcb6f07162b4aa0ac2c12121504e120865305760a922f5c5eb0a2150462d0886887cf0f9c273540f8c5a41baa06c6471fcd502e3248647160d50262e186f10c9a0f7c2c9540785824afa9bcc6fb0cce13a49bc53a78c724e9aa02c37704720ac49a35403a68a2202a00c5b90b254ffe3178678a7fb4fb444053fba66e1662039c07305994fe631d8647186d4fde024804703554fbe15c93eea63720a498d53f59ade20fa9e1d3c309b543161c783aa837f106c33390c5087906f60de8059037d47a612491e8a7e7105c24153f1847a4f029f7c24123b14fb638d823b268b106c9a253eb8dae40a29f4c4871fe14f9e31d8ff0a6970dc411d861d26954f962b285d51b394f8e30b82b1222e4f868429060a6f71bcc9bd53df855a4f7619383aca1170e5426d42f783ba445c84582f6a7b7126427153d986da0dc454e4e3f83ba0ddc71f50278582409a9ebc2d10dae459e1ca8649047a459a9eac61d0c362ada9e9d01d27a3184415347f98dae1c5c2ad85ab0ff14f3e38b855d0c8242d29e6cfa106354f2e05882aaa7930d5c412cf7d10494f1e16b8335063917be2f78510a78b093415553c390fa1f348f653c18c96106c7ff53bf836e0eb29b8c41f26e14ef616082a2a77703040d94f539ea621fa9dcc60704fd4ede324929ca76b18ac7b553b38c5e09f29d8c6470e654d6e2ae935a8b1719042c5464586e608ec3138644a75f0e5489b53ad9e9a48cc10553ab8dde0dfc96a8f49034a3f1a9d4c23d06ad326e2d58c9aa74f16849b090130cd14e9612082b926614e8e30b883ea493089492453a1844a0b325a9cb53168d45a616f9168a73f3c3c78a86f91df12d4e5b9846516a54e768c48a6c861700ec01c830aa73702b499382511fe54e6606082a2a72f090431782bb26594e5679f84daa0e31bcc83853938446082a9c8c63b0c323f5a85ec59f216242f442c538f836606bc04880c2a5d71a6c2734f678a6a1d023f7c15f0fdd0d761ae86128a6f14dc7b3410ba5d6042a6dac18f1b694e3632a8592a70f1bb432e9386a71718c42c053898a6e431a9c3c5350e894e1601e803b0b014e0e2ae8643083e20fa9c0c6f306394dfe2dc9188a2071574881537d8d420b747f9816b20b205a47fa534ba6960d5a9bdc6570b254de62308550a3d308148f453778d8648c29bac6e50b254dce20d883ea6e3192c41f536f809601342cc5367a6ce23da9a0c63926814db60ae900ca6d7075410553698c72168436c8588a6cf18cc2be5365a0a606ea3afc085019e05c43af536381ea043a9b0c5a10db21bf2400c6e10aba107c1e988010be94d462ae9350a6bf1b642c3502b836206bc05c902aa6bb1574321883ea6b7190c7ff500d8a5640329acc747013e1d42991d1892646175a428c8510cd94d5e06b905e8217042c0b6468d8c3a07742d591d50ae21a3484653558fae1e129a9c4650ccd208e41186668bdf17bc42b53518dc2215a874cfbb10720a5433481f721d14d3e3f18758a69b00ec01b8278a6971a3c41f534986d23d329a3c0a10c5209929a2c629107d0e1612282d9070a0d929a1c41f0a21408e31e9022a68316843344cbb997632bc2cf8cb4a67f16ac65b533d907219b28eac61723a94cee40580aa87130e247fc4e3781ca02ba717ce2f030e38da99cc63f0cd139fe02f87f708e138de717817b1cfd38be71781751c6d4cde02683e500554cd616e8fd9200e4cce113820aa66308248d9512b8de644aa997c27f236a0a8a996c27f236a43f2995c049008e06ca801c0a123e13d3e801820a8af715ec7a785809003200426253298a5e03040d852318b0248c40f6501d8cbe4072993c08b01594c967ff8846a23716ac35b8617239a136c1568881223609ea991c235081a177a990c2c70c5e19f2865c24321954c7e35388390ae20964334531d84121bcc8c4831d0b364c6e19386fca3d3196415291e90b294c662cd8668a62f092c7d553158c3e1aec2b853138c2e16ac35388390ade10bc33353118b564c3e8ae84daa39b) (ReplayFast.packedGroup 6 0x218c91293d316e22b546468e3b19094f4e376851d0a2a29d29c7d0210dda516c9019205190e2a0c338937d064e2b845c48cb91c7632cc912c4930d9e4502902cc87150624ec90286ed198148166438a8312761bb454790bd8a3a325a643c67126fa1acc9124c358dba1904615c61924352a0e54186dd0c82401c8108227275a0da449d8c2b10c6203c901873310fa1d2c61a87250c4e509261aca8d0a42306a615ca83200e408419381f70dea04bc61586dd0dfe13a42c583cf0926138a615ca8316fb481442f4acd882a2df2541ca8319162a1428d8c129507321c16e90072042089c9d68369127619c419386f520b204bc9019451073a0e7c566887310da20a479f8a830dae1bf42cd867f20b642f429987ff186a145461550bda17a06ca566c7250c4e2b3428e89dca17b1bfc37e84e90b36137c33f80e1081201fa643c12f0dea4b546439021200e089c9d683691276480c1ce839f247242f49538c8b150a4e3c295851719454e3e56d812f036644e49c3cecd1de6096c6f552a78c76468e30c929ca17b32dc541cc890a3a2a0a643c863190d162e81c8ff70b1540ce74c8dc504b63a727f1c1911b8937f637a8207266e4f6a49fceef1d96096c6f4493b867a4082338c8630ce222a46fe89930a462612338cdfd0ce2218c7f14671820a3d34810839d0ce237f409782dd020a44ac49d801700e21bd43908fdf07d6124c27381a71fba1804891851d123919c60828f4d070237f409782dd020a44ac7a6938720420c9c80381f7067a0e741cf8671215e40cc471893f11bd40ce0ee9032a15f00e401b803b1c8a37440c18e98a06714744d54671807600f40388671215e4c12338c03b007a194c315867d0ce241ba6fed033020b401c81082272002041447788910a3a29c44804105a406041446b888d1bfa14744704105a8b640848038227200201b40358071020a3cc45388f6991860ddc48e4f3186f20df444b4105820a37f68109007044e40045384105a0420cf49018015200e089c105893b025e1bd4798869b10c61b3c85e810509ce066c0d38fe3006e37f47b4839d23333a840c58dde9fc722b44618515115137f601c80371fc60a3c6fe818b1b4542f634d806d00d6004401e91190186466485e938f0996164c32682cd1ed20ac44a7899d0a4222e285ec39f07463c1c70d828f1dc93da601c80371c8e39b46ec8e9d03062712798d0072042089c80092249277408416e812f225e0d841cf806b0022522c49d493f91b242f446d493b818606aa498c4f90e1124ae8b48f68924b17442e9807e8b2f24ac2cb804d008e1b2c49889250e4e17dc9534931925601a44f3859700c601340238439090a24b2495c93f1256248a496cf371e6210ec714492b8a4a226a493c41b23451ffe32393d28b2f165c496892b0a26248a2cbc92b0a5e249427a84ff12760134025806700d213a4493848f292624fc81a89e70e8624c42ef85f70ffe165c50e54938a32248aa3fc6550dd64dbaa1cc40b082a115280ed01d28fe50e29bac5c126e94cd61bd8c7887cf04bc2998ff3049e094499a849907cd524684c80b4a91f1bd416f86b0a91b02ac057862f1015522e29981aea5830134960435385a20d4a86bc37121ad4f2e0fb93caa9070b7481b81a5225532f63458510982b203ca418cbc950f3054543548986e608ec1ca8c8f8c921a0a60acc8f0a363052a43c231059952161bc921aa9071cc43779482a3f30ab41b491f8a9071d0465e5343891e4d0a428c61b0c7e0ac44289346a00b4014a40cff710b151fe20483eca8cf0e2ca334fcb8dc23f2a9d1c2b120453d5e2ad93a2902f156c30f881721391a5e34b835690f315942b185da8d0721e434186871ead1a0e7f3868310f151f63f5820a98f3186439242e387921b3c0f69231260a17f431585dd081a0ef2127c2e3049e403a600c2dd0da60cd41bf8304901f203c63c4a718d964892407ca710a3630022f5cf3f101e123c2f58ff09f97190c7e5547b8dbe486aa3cc1dd1b8d51de045802a8fa71a4434583950fa60d62a3ac1af012206ca184c6d3007600e4184545f9f421664a2f8594a8b70b5ca2d47ff8c861ffaa39cc4126d230f29f8c55b27e2211c9a94fad8db63eb29a9c63d26a551c620683eaa7e31c6c9f8546f9dd215b475a53538b564d4aa36c395239949ce9398784a8d71acc34e931ca8d30cd41d4515989d211842ac405381b2014a8a2c6d727d6451490750198dbe295a2f6d0190e6e17b48ac446f847a4dc2159c2b308de19b2a33c335074d519631d9018a8c71674434546181da121286ec657040e116c22a80bf21b9517e206822f0bbd517602280430b150f861f084e6a8b70cd47ec5459872a3f423a0c5310e81457636b915d27d5515e31e863f161151562d0859d19613d6627f8f58a557102c1f651bf8c7646fc8144bb98bee1cfa5cac417255528765dc8b950a3628727e4c7430bee3f22a29c53123155146091833b063d5136060901d1efe11d41f653d38dae1cca7bcc38f0e51139627c9104812f04bc37a85330cbe03047bc81b327a6513410181ff289e452427284e1012e0f6c35782a7108a0c7aa27c15700fe102c20a8456a89b14cc7e9900b261a0f841269168a7a7030432f80eb01d24f4a24dc49b02d9218e27a886296eb124c5ba544b804200940b65449a28a3fc2a23c0830165)))) (q (q (q (ReplayFast.packedGroup 6 0x531e0c68d22a4ab531c92a51df803e52cc300860b0ac617e42b4867b015209b48ef9236a99305d43f854c79c46497e3f88d770aca345492f905f096e3b62a5fd4bf1aed492e3f881b71aee00f467d94c502ea34a468d924b1a0d53160ba925085ef1afc17b54b1a962343aa60d35719be336c66581430a7e086c02a4ccf81aa033c66754bd828604d468854b79b1210cc66f54b588664b1a6b0c143028235829abc033005e332a800c03f0fe235dc2b2926303760a143c887970ece455421c8fb3200220f40198d4324f634fa800c20d200234e2931d3651b4933be06b8ceea4bf34b46c48d1526ae36449318d7ea4a334a469686f91a4141d65148bed1b0314745f24d3781ee200a697d49920e91fc63f88d371a5e33e2650cca1101d34be0d08d988fe334bc3f88d770ac6159c6c083cd0aca10e47d9841324a2497ca618e22a4bf1a843a752519b1210ec6bf4d338ac6159c699516b826645aa83ac6a10d5a0c9249dc6010bf224ec1d186789b0352cc6bb47f19a5e1fc46bb85630ace3d046bb8d811a3334646bb4d8181621804304907508b235fc30085630bf215945218d81148141d630086090bf215947d9845b1f8a19dc83a92508fe334bc0588d770c0218242b18565079e1fc468c94b308b236245218a410b3a530c522511f8266497a3b7c7a70edd34662b1856723ed22862b185650cea3ee23f8c3cf07ea34bc6bb87f11a322282806c6ab0ac6159c34c900d0799346630483cf0c0202c423084591aee158c2fc85650ace29045218d19079a289c209843319be36062ce86771489346630483cf0c0202c4230845901c6332651e8a27015e146488f8a489143182430080b108c211642b185671a323324450865b296a34ce20883cc999303342b1856719920f340418433014a10443b28d330fee14f423847f18c120f3c30080b108c211643f88d810a2a28f26c0c609079e1804058846108b236023f8c609079e1804058846108b21fc46c090218a3228f23f8c3f5019a11c43f8876724f536062fc86990e4e2922697cd77296e360481094b31a6202c430086090ac6159c1e68077080e02bc22c8d2f223e5312810cd1902fe33226c0d4b71aee3604058803d0aca52f47d994c100d20fc420784112042026c07880fb299214ec2fc86990e4e531c0bf8cc519ae336c25d8802a9931aac35084e30bf21a6439394c702fe457c6628cd719b612eca5054c79a4a349ca62c43b17c1530e30085f90ced53062b18567079952fe2b1856700f60f32a5ec0b10c0218242b18567297a3d0422c54bd8ac6159ca5e4d819aee158c2b38d81297b101c1e64d819b0235daa5dd4bd184e147461c4d818c1252cc30080b108b23604a5d54bd8a46145c61854bb81c602bc88f8be1a9762f8428e8bd4a977146c2928c309b0352cc6c6856508723ecc21d8d8090f318042b185f90aca175443c867ca96f52dc6cc54b99b0e10ec6be54778092040ca3b54b7833634daa5ac6ab0d3212baa59c5630ace3d025ebcbd70a36309a3b4c769014552c625d905ea49744cc92542b7851e0adaa57c153295710542854ca18ac6159465054a981f63fd28afd15f295652a292cc5630aca4962a56c541031628b2a55c5170a36300aa54d15f14e6144c51b54a785ce052aa52ca670a3e28aaa51c5210a462fe2a50cc4b293f29342918c54a93b1aac34c84aaa927011ca49549b958602845f354778ad2159c01b9476a933089414f900090c3218437d526f827a49ba49dc2350e0e24eaa4bc0d70375489613b9138a283022405441f9842607e2674c0c901aa33a2713c6010bf2489471391410cf1389e71385f920de409c114893a9c4f0b042fc8699067a0eb43938e26a92b167c2ce8a869fdf19a47f78c78a92700e42b48567012203f401554718f2206e2a12d3e317122d041ba8a0ea7c74f8c1bd836d17a54f8e548836f14494f6e6858d150b0a34329e9d3ad13c9452e8a584050806360a8a5d14b1b214eb69d68bd306fa28929d6c37306e22a429c7c6990bf21c9a412d117104a47b299bc41910f308cc43c528b8452082a8ded1170fc621cc7af4e279c4e1a84356831f063a052430085630bf2159433e8679082e03ac11491bd0bb548962b2856924490f9e16083e6a44b0b24160820aa40b105c99051af85de46ba8f1c6390c7a30fa8c8c6a10d5a0c7a8a0c229200141662b2856728e140ce11581ee9003123c40050218d561a64806c411095d401e00491a69fc7207418e4fdd883217626fed1e31aa937d61bd929c990f08e49f1493b882e21e2346c5ff0c0e19e2338c0cf0276060c0dc44a38bba464420b855687cf194c7ee4227a02a401ca2d92032472089c5388c8705ba04bc895893b0ce24df481083270dea41642518361201e0f9c1b4839d073e17fc303900d035644e406180e10cfa489434689e993d23a0c0bf8dc493d305d40c58dbc8d1b1a344f490330a8224fa4f4d42513c51a364078a6f2516280c34689d8894719c49be9007044e081c37a82dd20b212648a0945b240604bc8959021069605a47ca8dfd266e00ac273819b034e128c1de86111eba4c9c1ce8a8313d238ec4e28e771cda0a3c6fa4e3b9ca6391c1478df095072a0c71e818b1b612a0e0c38fe294e319c49be8a70844f401c8108227275a0e0c9028c8715064084338937d064e480ca2d86ed271e) (ReplayFast.packedGroup 6 0xfaa227c29f089e49242c780948f3f00bc01f924c8f3703349614779844a0c6a355c1352489196e82881b8893f127c25386b0889b113450c460b9446113628a8a1684db0bbc72740598b5618ec30f86d700b240a20fdc52b0aa507863658a2300bb285c28c8a1080b3220494e915d0d4e4832027c333077e5272018c05d018a0ccc06780c90f9200c492d8cc31142526466f8ccd03f6335c1d98585009e331402c8cc701ee07841ec91a1247d07860fd8cd70976337466d844d0a8e4e3202cc1a719b9013e01880cf0192330c0d48cdc80631f2406b805906660efc2b185650ad21a6401b826d009e33bc8a08d43008e0224a4c8d651fea354407881e10ada3624355865b1a4e1e6c690860b1a021de417887c7006249d40d48d5f10d6363a32dc5690ac609b46a1865b1a02450c12992f48f37013c3e48d2f19dd1aae06b804f0ad21f242b1826d1a8633bc023803701123fd4078914100b21e6c3cf87770c1646a4687460b9aca00dc35541e181ae15a43e4856304da013c6a18cef29323544023803701123fd407891411aca01640f0879b0f3e1ddc3058d0f0d5751dc6908cfd1a020bc4087460b80b246a20f0c1d300b60784129923686cf1e743e0832c809f03240278cf883f7112c47f404f809e1a6419983bf008e196c35584b2809f011c01b80891fea1f24a4c88a10ad2158c136804f018a1ab43eb860b01860a141b388bf11fe04a407883330aca341c6848d0b1a1a4f6c0e983b303f628743f287a291ff15942b392de917f1f2404480c50c16030c14287d7008e00dc7fa80f1293222842b4856304da016402d8d151aaa34b46a58d211a0a05bc45f810f0ee61e84962460b808e00dc0448ff501e21f2445085690ac609b421c844d0896182a45fcd050ad2158c1368d4b05e2358c1ce8d668fcb0ccc01a85630aca074c2b6874702c631fa305c6ad0f9252640278333006a182c2b185651aa635246958d7d1b2a074c1d9856d0b0a499c63f87e50e8e403c0b18bca9143105c45047d78f92022402380371fea526406287d7018610e4226844b1aa603c402c811d0f9201743c187df1afa046c19983b307aa499c47f8d95082a2282404c3b307a91f5e2b487c90ac609b40448047006e3fd4a4c805b050a20243c287d70f4e34749628d1a901303c43f8c05902391f5e3e48285011202a4a4c85690ac609b402d87850fae1e9c40487f11a7a4b146a748099a9a4b1469d47f1869e0e5a3e4cccf236a33a23a8d04d0eea1d42199cd771a660cca3ccc0f51f5d1d5e1fa883c87f30fe441e4751a00e02922a8c17125590cce6bb94b30eae1fc40db8cc90666336c219855929590cce3f88cc901ae35dc2b185670eae0f34203841307e201ec806902d02860ccc27790550f2a525c0c58175031a335c6638cd3008a3e6418094c086671fc40a18cc91aee158c2b38757079a101c20983f100fa01a4806902d007a159419987c91afe52dc51883d30f310cce35086990666088410d85510ea21c3c0c5843324b228d23a8d2431a7234fc25d83131a111546665924319a10cce3a8902d0ac615a42a8802f26ae490c0f88cd105ce1be41994751808a48f466b8bd70296062c8eb88be8aa3050c06b902d107a1d44404904d09e615445eb84bb19b24974a6282fd0296345a66cd02d036e15649204bd799ae062c21992588aa3524c2a88cd717ae33aa2a8d02d036e12ec2a881a5198a33845ebc18b29691546304860108b2154467994b917ae4902664cd770ac6159c3ab83cd080e104c1f88069201a1fc4816803d1b0633646c48d79028600bc0c580cf008a332467280550976338c6878d87034a026a672c2210436357c9218d4299c712ec68781a91b0d332607e80fb2962349a3abc7f11aee52cc3ab91b519dd1d5e3558699095e1d5c92b865a8eaf52fc6bb94b31a32452c3f8902d0eae490c6648d03029604648ef8ce524aa1bdc6738ce31a59339e6bb94b322961fc467a8fbf20aa13cc6888d47008200cc10d875499cb1fc4681914b205a06dc6bb803d19f605d4671c5651a52346c68380330436010402a84b709763b646924cc98eae1fc417e8cc902ea531a664c5f90eae490c3048d77296634648a587f1205a00f43008d230cf608c40728ce319ca050ca5e8d83009234847d18089080e33c422c8d7b08763322672c6010bf235dca59867b24861fc48008d611a7246d46728d5919cd3586a4c831324e23382671cd2d1a52346c0a180330436356468e949919c600fc90a4d5980663582691cd191ab2348c6964d61808648526acc757248635dca598d190fe240b467a8d23a3ae388a690c049295133d66bb94b322961fc401e85690ace364492f8143009203ec800802b011233d23abcd77296634648a587f1205a00f435085630aca15a42b386990e1e358492587571a424954711804901f634b4015808919ea498c800828504da35649c98dfc9a4335dca5986010d5a158c2fc85690d3234823abd24b1a3235dca5986010d5a158c2fc85690d321d5c690c67b04da0c1468fc2711c6d1d5e3f8817524961fc46b086a11a321a643878d772966452c8168d2d1a52349c6909251031a08845438d230cca0c0468f8d1b015200cc0448ce3007e1d5c940524b8fe235843508d190d321c3ca5f8d772966452c81685630ad2052c08c91df24aa492ca6481f304ee)) (q (ReplayFast.packedGroup 6 0x40e4310889d0c764f9c46a82412079227612b9063274a2372310c7fd11b625dc84393e7136115e612b803d007249ac3fe86210af240e44bb86df0e66253428c898a8af300f412b803924d6188431386c520d61ff401d888110fa20d441c874b1ebe242c48a86df0c82227448893050af216042cd89170bee17fc2c48669114b07dc81d489d8c4e095c83586bb213a4d244c946218c4e095c83587fd20c64b748c4859b0c42220443e874b1ebe245c488863b0d764c7c84e46218c4246f448b93e7121518864d293e712e915ae4c48257116e15ac4a489470a2e22722b5c257116e00f401c926b20d601ac038856b12e2242c3108979091611b4452803d04ae00e493588a911fe2352454c037007607740508dca8c4300f412b803924d600dc01d908711aa07744cc88a48ad7095c45b86210ad62612310c7fd0dbe188412b906b0a2624344c58733110220e4454898d08da199c2cd859d133922a601b803b210e235c0ee88a9133302846e8498b84ae1ff431d8641131a418c4c5498998fe095c036806b00de01c44c4894b116e144c4cc495783ee426a4a2c03d135615e44dd430984ae00ec01e83090af2160431988dc915b010488f45db916e095a2b5c51b1159123631d8c2a8613338c46c4257806e00ec2b58257091a094c18486d30d9e255c68889ab03ba176c49e836b128a0e4c6e349458142230a2edc48d0612255c68886cf04ae26ac0ee89450ad600dc01d806f00e2230c0508dcd290626d42ed859f1b9d264e7af872506e624124abc9570ad6256629288a88613095c184856b1326146c4614309891a25142b586b50a320c247af8bcb121a0dcc87389288613256424687fd128a1b5c01c803d10ea21cc43686a710523cfc37d86fd09d20c9c25886af0612243488b898727d633bc4c64959807a00ec2cd9305128a2564685898692b300f401d859b260a095c4a2856b0a323412246c48d210e235c12b848d210e23844abc5190ad5123612b856b007600f424686cf0b0218cc47087f98a32235a246c94504ae123446b8cc50716261c35b87fd1326263402c890c891b095c2b587f9091a14644d547f98a3226ea246c7fd128a00e401e8cf884af25143fe8039007a31fc4f384ad09d2095c7b888dd228a236212bc2570ffa25142b58629007a00e436584b3091a12b44f38c7f0d9a1cac4ab8987131a243449486b705a21fe24abc4e912ae451428d88b292af269448b88b903ba028467549458ad6263c28d88bc8ad7254412b87fd007600f42b5894b18fe4c1467789530b36253c35a863b12871b5c01c803d095a330c274894528921bea3facf3f1fe115ae12b86b70ab61ff436b8d1709d213d42b5885f10da483c37f894f064e421c4f388d312a63d7c67089068ad725143fe87171e7e1fd44a3848f098240e43ad811b129a0b3c89542578ffa00e401e806f00e2095c2b58cf30dae255c4ac859b0bb6266c3ff8943095a01b40388d1492b3255c12b8cf30ffa1b5c8c4894d0b3e266c81c495799e6095c4ac89570b36342e2cf899da312262a4abc9590ffa33cc36b8257133626744ab4cfb806e00f46f68f2b08623ce24cec99d12b21ff467986d704ae341c4c6899b2072262c1048d0a933b25644c2499b8d6e00e401e887f105233ea4acc2570c4233cc35b87fd0dae156c38b8011002e10742898d1709d234642148959228a191c3ff8519133a220443f899f0ca618b441f88290e3a08dc37d86130b3e15944cd4d1980da01c412b8cf30a26345c28584e90d6e1ff436b8d190df6217c79f8d1b202e266a68dd0390ff934662cd859f2232266a68bc039007a12b268ad0170a15344636986cb1239343e12582092619342e06093bc9a0f188431d85ab1a1533ce407895119b2147c4e04cd98d9633ca12bcd070ffa1c5c0358037007600f40388cd9101e269c4a886cf0b0233bc30a8633150e122c12b88de99b33364687899899b33364687c6cf19e5095e31d846d1bd23b2c7938d8b0cce10b412b932499b3341c3fe894b1a1e421c46c80370026004428f89ab0d961ca44c388b307060284497816d19b1343e4a589a51a1b18ec30d8d0b88da199c684c8471e7e4faa683c03b007a166c98289a71a1226942d08d069a1300f401d93051332252c28f940f1355341e8c489a29a0b26ac2cf8d03a31226d2680c647243533f61bc929c99f71bec27484ac92af1ffc4ab4cf9895a33d627491448ffb1ff467a895499e701b401c803d00e233ca67ac7fd132e146c46449af80da01ac01d803d00de01c42cd85ab260a26ba678c9c919e22552679c4ad23a612ca678c519132d33be01d803d0d9e18ac2c04ceb806e00ec01e8dc91b9a10bc2a38dca99d3144c4d04ce78ab6415a672c1dd2415338e84389a48ffb337c3fe4ce1807200f436983090d5e12ca66fc039007a337634a86a30965336e36190d899b3057c6de4cd79b5638e40b88e3099a70304979930c99a309844674ccf925e31fc49e47698106031c3b49446999b01448134ccb8ab63ffc3d490609993462410487070635331e88b836b27c1331615c934c998700e401e84f5095931fe36491d897af0b5c19a830891ff0e3c47f4bcb9e86251a185c6d305ae0c2a47fc2410c6a0a0245fc6f524f1228606f93a08fcb08a4206858d0bb11f5e20394308f9305a4172912e8f470384204844b24da) (ReplayFast.packedGroup 6 0x1bc2c082cd0da209f44dd9203127a1cd642d9041110a5192368c27d12411ace1768295867a0a522c0c42d00c200ec75a442d84fa00b44dd88ef007200f415682b111c24d341b4838111fd018613e802d137623bc01c803d00c20ab4483425f82ee3a1a030c27d04be09f4477842d11c2018411e890c80c309f401689bb00c210b447083091356185c01c803d0b021acc423856b0ada395c17882ef1e120e7477d46b391de192413e833d240624f41ca873505d60a522c0c27d005a26ec030842d11c20c244d5861711de192401c803b007a391c9a6946f05e20e04334893d108e0e5439a442d80c209f401689bb11de192438b825700d600dc01e806f04a608e430e81dd059a26ac7748dd91ab61b0c444884912a610b47a2406184fa00b44dd88ef0c9200e401d803d13821b5c2c08e4711b601844708bd7123a1ae417781dd13e626ac2cd930480c309f44e0934d11ee01822c0c27d005a26ec477825700d601bc1668581125226aa2c0c06b005a095c03782cd0dae09f44dd88ef007600f431986d10b0215f448e86b30b36480c49e83950f5a0bac987492984fa4734490c395121b480c49e4907856223849a6838b06d20e0448e88ff927a23dc3d689c10dbe49ac4bf48db84fa00b44dd88998c36254a444c03b007a4e142bf8615263121363698f6c84bf2f5c48e4061870224f2016c27d00c200b45eb891d04be00b413e88c3007200dc01d8e450322374212fc1dd109900b6016806111de09f401b943b0616097c12d8ddf070622640ee8889199d22664778037120a22261ca8de084bf0184016830b287623bc11c80370076374475e825f0706213c48283951d81213e01d8ebd070631fc4778649002622cc44c884f072a0b4439a87ad0d821b543db4013870600dc01d8dd100723914009801102ee05b4742484f91de22649eb88bc861700dc01d909e852b00e401d8eb905e2392a016c02d06d24864016836904fa0a54185891c852b09f4016806105ce3da2016c27d052a00b4426ccef13551eb61689166805b09f414a8bd7123a22244778061047200e401b802d0076077483087ad0fc63d4488b83ff109a3ad47228dd1073a0e8475c90af1d3204f4110902e909b00ec75e4295a43223bc324806104722f5c63f827d070621344888ccf072a47b416887d122ce3eec36b86dd052a269c4ab89a2909b1c5c477864900c208e45eb8383006e00ec01e8623109e21340ee8ccb1ba210b4762484d91de08e43248895120a21349a3484f91de08e4324890712424184426c3950e6a1ea2030c27d00c2486401b803b109e2382030c27d11b62384317884d00c22702426c27d006e00ec47b884d127923de36b836911de09f48b382d10716247246dc38f287618b41b488ef0c92233c1c188d1072a08f4168885b22ce1f4436b86dd1f76237c84488da91df095c035807100de01b4474cfb511de146c47548a5871e4d32136c2eb04d92246360912090ef0dbc3fc48179ebe21dca0247f9872a2292322c38104f109f6322827d0a32147c4c2464584fa252428a894684fb00e401e84ad09d2191445b827d0c7600ec4a886b5128645142cd93051295191628c895884fb09f432287f58a32263213eccef0c8a095c448827d0c8a1fe45eb88f70c8a189401c803d102e1fd41bc88e90dae1b7c4d3926b12e923a6324921a902f01b4035806f00e23cc411c86490c8a1c5c036806b00de01c484e881710ea1a9c47480a1085a3d4444b48e9a13a21d43d786450472192438b8817083a189413381dd121909f65eb862f0c8a189413e88e911ee23fc1a58f85229923fe01b803b11fe0da442748ff91ee23a4324827d0c5e191431287231fae1b5c36f88ff00c225ea47fc039006e00ec01e884d24d624da47bc6bb0d7a1fd2474c64504ae2246292889084fb191412b827d072a224428d88ee84fb095c01b803b04fa2134474427d99de23dc3178717006e00ec32488ff058e3e1413e8237102e1074494464584ae00dc01d864517ae253c475890711a625141ca892e928b33bc4a5861f04ae23ac01b803b259224be426892091ff00dc01d884c91ef095c01b803b11ee0e54426892e91cb19349ba48a9848a0a02452c23d191d19165eb86448d070dcc34146458c8a22941bc862704ae25449db88ea914b189c12b806d00d601bc03888e512321924798929c8c8b191435d86bd129e1fd667789108c8b095c01c803d0c8a23f4452926b0c9221b43fa89788c8b095c00a806f11d61b1432292091242082c41348a584ae23f401d86451ebe24d460089168ffb10b441f4621825e0c6a2edc6d3068a1c2a2bcc8e118fe23622b5c63b0cd10c2601d803d19b5095e12b87fd007200f42b5926b0d8a0c244bf86df0af2220441c86210bb6267c45288e1210e26ec31d86171152166c2ce8d029153199c2368952914b2204353825720d6247488b859b20d9188618487fd007a095c01c926b12fe1b7c2bc8881107220d4362803b1356251498285810b7618ec2cd85f70bfe18544da8669114a21622bcc2570ffa40e439989b50c76418c4dd430991fe095c2bc86c50612186401e8257007249ac2bc862120d61ba419e8f5911521c9435e890f0a2a243247fc57904ae00f401c926b20d6187c310909d11530da47a68cc51f82234244ed18904121c1c8b046218ffa21d443688391e7e))) (q (q (ReplayFast.packedGroup 6 0x5401e806f00e217642ee8287051100e678f82931db9005e00987eb00da00dc4a6859d12950046008806b04ae09b40618e1d002a01bc12b80130fd6082c008806b04da030c00b8039007638247008def05160bc41778e111c320e7470a406d806e09f44a7403784da00dc13e895f00d601c4242801300de1fac4ae806d052225842ee85a119f50a4613e80130fd60a1c00a803d05131b8c5dc9376850f00ec01e806f00e20c2431985dd0af901b6136803712ba09f44af806b00e2121403785d912b6167467d403780d601c413e826d090a095c01b803b00de0a1c47e846500da0b3449f88cc80db095c13e828711fa119431e806d1202189420d806b00e209b42428013002e005401d806f052a0a2443a87ed107210f433383cf0b360a448f9820b11f216147574295807a3c9a144c6250d7a1c9421a82888523095c01d803d0b3615b49b34287850e09f403687f513750a1e035807104fa09b4242801104ae030c01d8465050e0a546a08d451bfe3afc30d828f0522408c9e08846852b00e472e801705de3c0400b82f11e1a01b401b839f118637a40c18ea8850f119430d806b00e209f41368485002e00e401d803d0e2a1af41438725051210d476182f11ca90a2601c8037007636b41788dca850f119430d864b083601ac038827d04da1214009801104ae030c00a806f10ea21b43f688390cda199c2cd8289087e33b41e793c123e60a1c1058e048513119430d828f051235bc9e0401380da004c4e4842d002609f44df8017052a21cc414806d0026272435e8013007200f445b8cc3095a270c4c184e9135e1b6c37d4295802609f44df806d1392005c35e9335119109b600982570b22240c14a8941047a01b44e4801706de0b4413e89bf0c32232413691c8852b004c13e8591137e0a54185442d9342147c4aa42958026095c48182ad05620a54471430b802616444aa801304fa16444df80170616480c009827d137e01b44e486190e2a095c481863f002e01ac01b803d00de0b34471837904723d7c6ab8ee11ba61ff443a430b80da004c4e4825712060e04471881711910a5601b803b0c890a06371873e802f09f448b8013123e01ac00b8071052a0a04487830b121614dc3f5848912120fa448a846907a63cba185c0130dda247a140c281052b004c377891e8503004c3a0891e84fb01b4009864f19e109b64368f7d06ae057c4cb42378c2e4fc20c7c6bf21f501b6036818f0d8231fc03780710e3e1fac2ec906c80db01b466c418f8026265c4aa8ce900db22dc63f806d130e22cc28d894a80db095c036806b00de01c447489e7031e004c2ad853b182a185c31f898f0e3222f43a191e512a218d41b4841d2006237a0c7c01313ce063c4df86cb23ca1b342d5912106d2247c64388e2831f1d0c66f85f70a621d12082c623199501861ca823d0fdd00b61ca885a802701840098891020a2f5c48c838f0c6a0a041228937005a0db445e402d91de01840098891020a0e3c31a8281048a24dc1ca8c7f134e00b454386170c0e08dc9a682ad17ae246432487ad10b61b5436e87d121d226ca009c10517ae018401688ef04fa10b413688dd11be004c0c7838311a20e5439a418f80d600dc01e80711bbe3c2446984311e1a22dc24540138026041413688df11de00b45eb827d085a0bac14a401384da00e401b803b1c8a37440098ebd031e2232009c06104da004c446426d91de00b45eb827d085a018413682390c460774185884e885b245c15888ce84fb00b45eb806b04ae01bc1668039006e09f47238dd90322225213ec06b005a095c03782cd020a00e401d827d11be3ad472382ef067a3b7a13ec8ef005a01845eb826d00d6095c03782cd00763ef2136c06b04ae01bc1668c7f007200dc01d89a511b224441588eb51c8e37642bc82ef1dca3b7c1cf88b303063a72082c06104da0e0c082863511510416082806104da0e0c037802d00e231fc37b85df0dae2f5c477864904ae01ac01d82cd04fa10b446c89110b023ac41bb88b28b0309b403088ef0c922f5c36b806f005a01c463f86f70bbe0e0c082806b04ae0b3413e842d122223647728579807200dc13082f11b5110b601b803b0d6e185c2d58eb313e6375c77182eb19a109f6016806107062f5c13e410580c209b41c1802d17ae0ab4452810504fb245c46e806118fe00b44d281dd007200dc01d88b906ee38fc0c88dc6820b018415688a504da23bc13e8257056215e42ad86171eb608dc08288d511ae21ec20e88d284db01bc016807100c231fc37b85df0dae2f5c477827d007200ec216826d055a0ac4452857911a2233c35b85ab072a1eb498782eb05da390a216c6d7005a23bc49a89170f5a0db445c426d80c231fc36b8bd711de09f4216838f04da333c48887ad06da22ca136c06f005a01c40308c7f0dee177c36b88ef0c9200e435b86170b56473433489f3072a212c48287e304da15c2216c02d11de09f412b806b00de0b34216857928da2342216c06f005a01c40308c7f0dee177c477827d085a333c4888395278510b601d85ab239a3acc1ca81dd120901865eb827d123a10b4030802d04ae01ac01d806f0b020b3475a458184fa16044e0842d005a26ec4778649007600f4368892909b626ac4408633107215f42cd88990cd116060308039007616043598e448b0323bc035802d04ae) (ReplayFast.packedGroup 6 0x17dc495499d890203ba4cdc4f909261b9c0a5810116ea138c299905884cf0b44133499981ba037c1d64997a5d241724c9c04900960c6a4c5d22d036a06bc06e807e868f47941c6889103ea47141a38fce92eb012c114807e88f306641d5447588f211d403f492397aa30a45a88ce5157920b629c81a10e691f06236846314891ede5378a2d08ca28fa15ac2d105691ec603b807d05991c267438e8f0cca3a52130c2610ed1188e38482b59316279c36086e920da166c81a82b50c46187460442b5856a2ffc4c98bf4856b099c5f98bfd0a2e28ba133c23b06d61bdc0ee88bd0f6e445c17b87f5056a3df4416813d06ae1ec419882670f821dd48ba47099316279c36089990e120da41c18b9720da166c64389968e1325d449186e90e1126664cc897515dd26664cd89988e130cf4384499b870628445c88517171d2666173898b11221b043978f830bee17fc4cc89751726077475e83771421266691c81f5057a0a924cbd0351725264e28b8a32931f145c5fd498d8a2e2bfa4c5c891156e224455a88910a2e27424c4d297253205b24c3c1dd222e42147aa498586da1eb24c1c31b199208a42ec497f838a071c487497b9d763bdc1778e4c91c7436c0d542db85b607ba0e7c9db12f62b2a0e6c1cf039a238c48785070a9a1a02471c1cf039a238c487847d245125ee28d8ab892f30da48f244b98db620cc41491030b0e12e437d42e585ca05a41b049778d6e1f8c41485710dfa076c19383048e131c241d34851847221424bac3830d8244743974971a67a22024b0c61b08da50da4afd01d0c22109c101930c926324c483b4249841209224aed41f095d256e320863b1651256607a91ae92af010494983f7212925560e09051119d24468af8bf10b3a1494488495381a64ada1a8c36f06a1254631d8ff1262622024a7d2af0862467a4a6c5630d861ac24a5c2d70609252606393651149092632b914f07c60304155824d049223fc01581292255251e1d3822b0609112e204844b25c51d3e0af90d68b8f1b942e3874e8e131b047e7870d021e0ea22e0c6e511ca17041e7870909d212fa4a2c38d1411250e0a2875283cb07947a7494184464daa49fc2b1117924f6a288f7b017e23fa49bd47511fd11ee23d9096926b08042e290709263514446c492f8d9612c2495c455082e46ea494c417091502f609785d70412196489583e511fe02f49e24925838e071403f492185624ce248fc719287d0ef646b83bc923b484c4708f5c923321a47fb90a281cb039416649178dd20cf4386869d0e22072c83b945111d2155a48ac4ff21f1059607b81648fe303dc3b3877d0fe23692488d15f117231ea008c0111599243e0088924921b0044960490b802224aa484c01121b91a060088680920f0044a27490580224742481c01121ed240600893fa91ff00448b448fd80224df247cc011205523de008905a91df00445bc48eb80224a22474c0111f01238e008922691c3004486648df8022452224cc0110931237600890668137004404d48db80223ec2420c01110812116008884491b300445a544278022109a46bc011202123560088f9a885300447c8402b802200aa03fc01100fd0d26008834884b7377c12d8ebc8133026421440978022025a469d10728f9234600884152085233e09b811c919b14bca2648018c862002427c63f109d1d060228740889f52642274751819e1d42355c0f70d55232621994ac9187185c9a9446f8e3211ba17bc62305ed15fe0b7857e84db1194136479b807e1e6a45ec23b198d22e628b94a28ad315a4a4748b78d7a4cd23e9c6490fa51d1635b8744802704cc009480987e62022450c29f1141083e10792c4916703246d248a98c76515a452c0c7288d0c1e369830691331b4c86848958da647fa182c6d306091c7e249871e911b0af40ff82a291131b4c85c487b8e364d2a42dc241265d213e30e91f0902f1b749e7446b8c7a11aa405c71526e51ff638b94268feb1afc84647ef8e324dc23ccc6b723a91d5e36b930e8e8b1b5c988449d8d361272087c011083208cc823401381e6043a001c431000e1d8405280030016004a3a0c0d70ead0a26218828886a31d2c3e682d12392179c1a8465d8cba43f239fcfa7093d1cd62fb85fd08b11c7e026804909f21b9c27146e38286050437f46d5828605d429f81ba8da314ac7e946b3802245a4805458185ae1602322c011172916768af8a5c8b031bd4891457f81921e622bec0c924c5005600a8a8d192a146c60d4015802a149428c8a648af31db43ef80b500160f5210bc21705164b122a8c3b307e60f1229bc11d26aa0e5a21fd307015609d4405442d8dea04bc271440387a6456a185c31b21fe0c7a184c0c10cbe41f214ac6d70dba3222148c6c5095d0a260678550850f0fec2018f2084fb185c36d84eb13e106fe31e88390fda11940df426d883618f421e405581b20152131c6e70d8a24c212bc61d04720ac413141859ca2060c6ef40718046009c0b6406f81c24602036c3fd078101ae0c29260807b04e408f403b84960a9201cc63504f209fc0eb81f0806f00440768f8116f21c2a00bc0110092419200aca350a3a2fda009c03508620fec85f401197ae00dc009825700d6005400b801111d5005601d803d0afe4b6c2be401180d60054037825700261fac1058039002101ae00987eb04fa)) (q (ReplayFast.packedGroup 6 0x281a682d1e519b5340e25382fa99f737646f686651bd133e603480650a1533b66768e4699e714c466d8cf18d961c9c2fb912899df05641d64ced9cc6199472e4ceb8bf2510c66d4ce9a8de3bd2671c4150915338600e8cda82df391c0b78e8699bf3ab474e4cdb9172062266cc187031a05d47184cd785b20d92488c18d1221265e8c48cc890bb1d440e142db85b63e7a181d23305ca217216dc2db060506268af94a514b90116020804482fb06244cb817d1b6a38b2668c07d233924460c581751b710bee24f82fb198922e645c8910999f280c539836f1431332e5468a2106de282a22ccfc508b121862fe90e4832317dc9dc4185830a06440c981951b4d215635c885510c106160c68184832337040c88e38980f16ac2d08c069993198466447c18cc21edc3e08469144d33269278e20998f102c1f74cc582a6429a661c6330af532b630b86b723fa483a655c63b23c5326e36791ac877b0ef40154c299d92396c77f8eed18523a32146c0b3051a0a3c76b4c8f8c321874a144b27964e073a63fc6192386168a4edd455267e32b22d1c6bd18f10a1e2d182871e5a0fcc7924045808a276a614c21d12b1305621384548b67305409a81411cd219947384007886a001a2d6c40b20490a1e1fa82868b4716b42d985a31955305609a81411cdd3006377830a8f8b021c3e24bd7a47250bc18645dd8bba1754117938a90cb03544324a0790ca03645034007800e2f5c005c0350eaa1d8421a9295001642fa5ebc761235515b6019856d07fe387a5e5c04b044a01fa271d2a522aa36da26ec1a51d0d10c626e84e2800710c495780030ec216bc3ed83c683f308840fc4b4b9696203a4a7c3fb129d0a267438dd905123ba25dcc04b00fd0cbe07b832e92bb12cc4ae92ed00fd2e56115823106052de62138f7e96532ca46fc80c71b7d176e37485da929304d44a44b75808e036c03f49f78a823c62432c9f710ca38325a5c5a119352ca606780c91b412b8e20c850a959b15047774acb8c321ad47f7457f9c263a74723857f1d0d26864d08f36957319649b74a07819637ea203c04d080e01fa4f8c13b0371276e01f8df29393032c0688d9e8ed30a3c3b447c5816a1d9ca3843f9808a0fe20fcc4050f89003600681f8938718cc3618f6a938341bc1608050937f142c25b89bb90a626d689d917a9367102c269814d0a151aa601a90be8d3f1aa434f831e93631df483f49478682251a4d7c4e7067224323b8c43b24f61dc4404474981a61d243aa87670ec24a9423180a493570bb41788eb6934f06e482980b289bb069426e49a5966a2d8c1ca8ae2934704cc939907e90bb43ac0154189932e062442e49a1950e11b42348bde933f1bc427148258b5620924ccc5d725fe430c0149230917b0b441b588bd27be1fd20bec17902fa369a4cbcf8719ad261e0b8816f1b61260e09c9150913b2274219842f1bc9227679384351bd12246709843b1dd520ae10c821d1d69096e84f825a84bf097c6ec42918a0e0a4217cc2f91f29201e0ca8dc48fcb05ec71e47b38da6159437991788c8b055407586448d07090434146c18b4212e2341c5630c66184a311c23b0d05176631394888a0b124c27b84b08023011c0084113826e03cc176811283af075c0f644e5880234da24ec3b325411166304860108b10f5e21d927b0ee20f5a209c0e7081e053c8b1930724ae01fc01181e71e810d1e073840f09050ad60a1880680e701e403942918a120a0646e909084cf4c9c077401da3ca0e34133903509fe0a0400e849d0e220a441cf90ab0ab2009c7a0426789ca47941c6838313ce2244360871d220a1ba419e906d13261414281801d206a099c39385f70bf217f4894810109661abc3d987e50452176403f889d1332071c4cb845920ee14e471b882b14220ad44fd4267a3ca0e3437486c120da00741338891067a40d41a391050a0614144c984e513ce1c7439385f70bf217f4894810109661abc3d987e50452176403f889d1332071c4cb907708b238dc29c882b1342283a133c891206a099c2098ac90a42275a209c8910a26104a133c6c123ca0e341b489e70c4608ec836859b0dd2099c4c18c8116d6261c53149838a26146c53742679306144c133851b14d5099e31482670a36280a4c1c629130631cc1338b64930747bc42585210fc6280488b8a5e8c4747941c18623142e14845da4623a3ca0e0c289851b143112be03d811912b9125e2a18e8e8827276428d8ac885031b0427f8496803b47941c689e70d8240d48fb849d004e0cf400e84ff1eb212bc37285b7023100768f28383206a47dc03882811122188c27289e70d824414282872723ee00743eb84130636260c11490311332265c39a853913150a0636087270bee0a02495c1c502b52006a3a816c8c470efc199841313ce1b0438e8623033e40d43eb91050dd241dc8c18fb90e4e0c5c2fb85988c47139449590c323ca0e340a5811b077e0ccc209838313ce2244360871d220a1ba419e8915230640d42408727059e0c5c1a391f70bee17fc30a802300e216640568fb9054a267c31189a113f2280450389ff13fa47ac38d8800934326844d189a505de10cc72c49a588663bf24d1c4331d8d26866d78ddb05de3732311d1e5071a188c4fd499f933e36bc0bd8dba933f05fc0c88e329257104c4f386c1122a40d439387d72522) (ReplayFast.packedGroup 6 0x318636d8c609af7280c1bc89d89af32b64539837716ed35de37492d69adf35dc6b78379209535de5bb8b3906e62a726b7cad906d62f1a6b3c2d10d2d35967b080ae89571a8c2554359872a0d626b1ca23141a0dac4f14d61943e2a241b989de900f06344034a9f953e287a6afc69525a52cee54f8aad06ee2cea6adc6190c3a278a6acc5d913a9355e8718a0915120dbc50f4d5581ce45c26a9c07721613546374830a9a93082418d4c9b993614f429f8ea29a471b4c8bc41f9828a07e267dc3350749338e1638d2299bf4f8c5074c9b9e2e15047524c7d86760ce403f4a9786fa2a5a614c37306f227e25bac6d71fb61bf2443c88713b12cae5da851b1721281e31d93e90a21268e30f921a92bb3c6c29f8ea68f8b03243e248119022503249bceab0a7e3cea490c3d31915240663e851d14e9023e89c80ad260e023c22d48d5955202845c748c993f6144c5004871946a144c53240d58dae21c205cc2c701720352443cac90a362ada43ccc050a3631f2432c62d0e4d214e28b852117e9207630085f910f219da06ac241110e194c06a47798832105433f4751825e07fc18d470986720eb2378c047009a115a304c207005515a64c988d889a324dc18f438788364c0217dc7170dba42ec81c40b98ca602e487e409b870e17f439d400999b60024330856919b6026c30486cb092613dc3938d490bee17f417d84d108a9026e66d80090cc2026c2b4c6cb09f613e427b84cb099a133c263871d073a40d439393090bee264c2b4831b0b26237440e4665a27206aa04dccdb0d96182400483a11a3e026c37a82fa81372a0c04d460d9e6e150475546098012198420a919a8c071a7418e45df85de3ad22bccb2b05160a3c70544d39dbe39b44d18e4687af0fd41eb425f84be391a259c20106350fce1d983f307b1128e89c92cf036911ee42985790f05117e47f831e88b31c649c143878ca211ea171c61d12410a3619c8778835b04cc8d8418988b2182201bc415006d03c611a84a281df125417140598d72016200bc6f11201002e5038f188013002c004839f05fa129c0a59285035e1334269400980160e7c330800b09ee00240ac8017230a08d481a8b750311005e0058009002e13e427b815919da337c0c38d4719da26fc26781ad1cd9005e33080e119c50026005839f08be2194004838700161984146808b19be33b40c389f10f261dd464d80f1044e05b2004c45f001613dc07780090366005c11a8d468013056427b80ef11aa13e433084cf00120a368c28183a06a336a004c8650306337c6768cfb0ce226fc3c887930ece1dd43a891a708660024712828d1cd5117e3308cdb092640d43658727090212cc2fb85fd0a661f5c22f45dd83664cac081802a89a7336c17dc71d271e0bea245c19f1de5002e1d6800b01c603ec66d41ad99da351c4df84cf0cc903ee1c780ae81371f0479b400b99b6002c245809b094a129c27c84f70cc21c743939035271e17dc2fe82fb0de2133426885dd08aa1c2204dc48b0016198420a92e719c6120403180e10a6606b426a80fb09a6026c25382fb0c06183422f448b99b6198400583ad038e122c27c84f709261b2c81a86cd071e1c9c259812f0bfe1f5c1e68023005207cc46481a11a9249e42ef86f10e131c2466487c11e69232624986cb206a04bc27d895d09f213dc464831b12ea08043848cc90f8230a2245c4f70915352636590350e4e12cc94885f70fae11524c6c98d1602146c58b498d8a422632464c53308ae134c0da45b381d612221c3c1ab099e06c2005c00b03320eb2143c69525d503564ba82a48017002c0848fd8808b39846a48f048017336c38e86cb206a1c9c2fb85f90bfa0114005853308bd002e66d871d0d9640d439385f9008a002c0cb819b117d011624984d10fae0bec259400b81aa336c36587270bf240d438e84f909ee13ec330848101de354407e84a51f320bec1c386f1099a134426a816d0baa011494b8cdf19f60a1c10685b3031623240058f229aa313dc66d90350d96124c25983cd070601c20c4ca8303111826304860108b5353e34e8fd88003000491f4d4d8d8a1c2a6a5c541292d35261778ecc9a8f3cdc8c98ef29a8b0c6c4ba906c99bb3a1c0bd8e469817197c9e892fa90474a3c1db8cdc8ae3208c2b845df8bbe175403a82292366030a603cc071815350e7f48fed0ad535063eb85bf1db134fe3d9814a9a7b34f46f1842f1bcd34f621984351e4534ee2fb85ff0549342e47f9380993704ec08841e783ce326a66ccd3b1a1633640c08e2c9a77342c66c8e3889871b7c3999009098534e607e922f05b205b2699d2f5030934be0a581aa9a5b3d944708ff29a57471c3364d298c2e18740e74c119f4e0c7a605cc111815349e07e816c9a4b155466d4485882a1212384ccfb02fe1c22691c345075d0c8634e83209a432f1c1b68b769a2b033406c8e1299e733cc8c540d181a2034c77741838306337a4c3d083130e345471a448581c21212594c6190c3628da06ac0d51651347609d81411c9519963328e7c9a37441c105418399f6060c6764d19938a391a68bc3a9288a0eb2685c19319b205ec74047e58fca05e40ba8e349393342c77a40d581aa27223f2c18702f31f94741417782ee05e46ef4d15830636f2688ce7d1cda19963328e789a173b4c2c28eea940f199478f486590ca))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3dc402a47cf989631d4a088c2680ab4f64443823b00aa2d1c28d8b6480ab208c16886b919521c6c31d93d5131a057c1ab87d10f9e410441a8839105222147f88054931b18ec6258c750b4212e44bfc87f27d50a9e66d86cb03120aa4153435382be4d0a154c6f30bae462455c8249081a20ec1f442a7854e0e544c642a799c2203c41182a706a60aa44c649318b4224621a9cfe910fa1f343d68353162d1746374833d0e1a1c444c9869d0ba225fc498496f8aba25bc20d8ae892e70b1ca33496f85823f2c43481f70b3634ec837492d8dbe268a47ec6f304124f1a2e1c64d0de6170c97c84092445162e1e9858a91e746242cd946b0dfa12c4193814b1a9123960c490f8905b147458b40538df608440a282d107a2014a02ac96f12e6316c2d0936126d24d04421942b0df6084c0a283f700a9123635a848c8d830b4436043af8a3a2ed2138c6ef11fa34b20c4ccf304e2338466d86cb14ea203c411882d03123ff4a1d87291432280c1b487ad11ca0b044f74271905a09c490c88b885533dcc5b24271831233841d788f313d209c415448f3905a33840c488e485530aa405748238dae31821d7c82d104648644118ce105520ebc9678cf9031224b40b4816b246600ac46b8185245e054c864850b0c2223ca411c82d13ce338415483af259e0624496837f10450ebe4168ce103120ebc1c78381105a0b1c4968ce103121de428581530fc924b667082a9125a4b3c4168189150652bc2528153113a142c6028b9118062adc3bc85d905822c021d7c2c70ef242cc1d7492d99c220b40c482c711cb1de4677850a905b33844078cdb105a29d4483838309d233844078cdb105a29d4483836914de18ec36b8a19071a280c35c87ad13de1ccc472887e920f3e0c6bc48e590521bec2cd85a1273920b66708cdb0d960aa40c4882d11c903ee07d8d6491cb27a43938635015d20b666d8ce1055206248b886cd104748bc54147359d4e3c1c0ba818703163a2c7298de1250a345a340c9b71d39181628e8b648bfb312c28e8c5e89a34cac26842a794de31744838ca6831333cc0ab82a715c606248b983a30cfe0e7c8ca8411081617f40cd8f490a7220b4396908f066a4dec59c88231e2917f6153917302ae2b8c0c483a30cfe351c66742a7867a06261539173082a1b1407581570e6a062219fc9c112ea4e620c4c5fd054e45cc20a86c5031203ac0ab922d067e01fa2fec2a7082a4b9a281c28f05263b421dec8d724250d7e32886f10a0650e434042a786be06240ab85fd0c0a065c1538d7715c50a9e0e3835f0bfa0624302816902d6055c33f850307420b24919890d054e465467c8411077918160ab922d0c0a25fc571460582ae19fc281868107420c0c6c583608bfb0d7c0c482a7232a1de41d082c71e26486455545038bfa181433b42a786be071c0ab85030332065c15381570cfe2704164890d11ca3542281c35f038e06240ab922d121e140c3404907978a31dc5aa8b228e6b065c6a2435f99e60d7c0ab8ce115c50d7e0e3818906be1bc439a892d232a33444838199033a03047bb8991049e128c3d881ed1a8e4e1c56b492d8e6a2e8c00e818917860e84605473583120d7c37881c720e6203c8ca8cd1120e0674060873506d20e846a38ca714de2f145918c770dae3dca39ac41108160e9c3d8942f1ec24dec64e831a86bf062439a8bc9125a0b94919816b1842465467c840b08220ef42fe86110c0a423c1af8fab0d4a34e42c98b5298432f244968ba3832e35da496cbc903321cd40c49073232a102c8f2892c96a7208c79a8e5f1e223c0c1768b52925b203c4968a3f184230ec5d18c3718721b6c9fc83750d6a30aa6c5c6af11e53626652851d18ed2f2639a8bc39e921cd40c4907323ca13a44078f131d263c7459c8aab069e041c5e48bc5228a2f0a39ac3a1038e062439a8c0b9a8e31dc537851d19491cd61d0801d071a0e3c8ca8cd1082203ec6a3907917fe29bc8968ad703ea02846e64189831245cc075819f02ae302a382c427077906260c481a102ae362438285ad0e6a1cb466d4d8999e614e264ec20b1046078c59c8f148313067c0ab818922e603ac605c4151b112d2e60585389047203c5a58c9c8e0b071c0cf87048017002c77347058dd2055c6a682a78e0a10646a2418999e6362c0c48539074206841518157181616b42058823038e36520c4c1a119e60e840ab81890a72197c60582a70b5a183c6c74189831214e26c5ccf30a72362c67981a10312336c0ab871d003a340c2d68695105a1c9a6c7c6e91a05362e6798539033e36446c5815719c216b457185931b1d365685b89751a99364632b8d8b1b1f3384668830a9b171ba4351869521a936263628d4492730b1c9ff422d845a0c6a341c7d703ce101a24bc4971d05173634182411271172e2e685cb00fd35f604280871b450ade04382b69af70b7c90f43218dd20c84386467b8bfe181c33d478981ea1e249b14d79949e29ac537895114592a766bc8a9d1af5349e0a581ae9a43022c693456f90fe20a444086a70b562224357856e999f29bc654cc770a362ffa54ecd7906f60df454e4aab9afa32a41be8375155532a656c8371178d2ce66678d21199e0dd41bd8b38922324446c44901920232a26c4cdc102fe3a026c3c59b16e9078e19a81e31295360e19a93cd129535f653992d913b1) (ReplayFast.packedGroup 6 0x20d47fd85f106da0dc4302835319162dbc569891928c650b2302c36d06d2072ca348b568be31b7c399887d1ff6220441a85f106a6322c48c94630b364c2c64145f18dbe30c47b98325160d09b604686c704da2a1c28e8bbb185a0dd4323929d0c4a2fd2136ccab04da28742f8860484db18641ba851d1082428c94e888119121fb41e9826d17ed210636f848d185d17c648c85a10be11b1e48a8054864b1ba40e5833d221641dc4c982bd057e0ae442086c70725023602a808d064a20de63888318a3a315a192c325105f315428d9074864b0c94416c51d18a10c9619286e58a3a2eb2192c6e50c320dd43fc87cf0c761bcc8c482090b36147462986d70d6a2b2c39282ad10e6072c9e393a51a7620a4192946b13311b9630c83750ff21b943e7c51d16151b9610483370dc9023604680548dcb13fc36286e525fe175c7ac80270776430c91046eb970e168c543465596de261458f45f18a3a2ef2138c48f02be17c41a9408d922a0234138865518922f4c65f86f3278e0824599823d193218f438d815f083e0d4c40a88191eae4104659887b24022b8232ac5ef0dbe072c32a86eb2146220443e8fbb1ff60d4c64886f3278e08240fb833505ce072c58f8395047a035441782ad0e1b505c1d246eb98821bcc9e383350c7607dc1048b07072a3f9c4408fbb1fa220bc1568f75157d195662290a310fa0a9e7fd8353192909c6046891504e231245e98b8919824f8c35c82d10db63264247815f054d09c613885ef977e146c5cd42a7854e0d4a138c5ef1882191c13845ef8c7609c636f81cb0e6621fc43e88291ff606241a98b6f192a261458f832528d609c20c4c6df0e2e2d5c6188c450d720b44247815f0bdd023648a808d0312195234bc51d1925195628e861f8a4a2fea2b7c2e307162b520c4c6df03121814851851d177a0b5c19a8bbb0da6186431d929d06d20df42b78305155207ac5db46058a3a2e820c4c6df06ea062454386b50a3a30b4323921b0c4e187c1d7cacf240232020c4c3750c321fe447e91dc811b24540468189046f14745e04189922a023448a81cb03121b3c138851d06ea2dc46498b210d7a0b4430c823d0d2e05743f289e90296238a0c4c3250a3a324c6198c85192e2c8411b8bfa811b023428e818917764a9c5de408d839614741ba86df011a1b3c2fe83af04e34bfc2eb93a50046009c03883bb0726266405685fb04e205f22fec375130a1fe430c8b6a875f2c6c9538b1c811b14740468325a5fe46249d293231a92008c0388d530726052c7c4817c811b0dd436f808d130a1fe430f8b66811b1b7c58d8ae5163218ec046418986f60dd459b408d86ea1af44d1405580aa164402a864f011a28fc5278a6f064a29b40c483d3003a203ca088837145a1cf41364189811a0c945278189075d114ea0887fb08a50ebe5378a6d147e43e453986190c7a203c35a94110b4220c441988350e96212c43387250cd247e49b0408d80aa33c404643258fd60152138cd3f215635220dfc55b109d023602a86ef011a41ec02a408d9b120c9404681bf04e2328c407805518be164461c941110623fec90b8ac284e306fc192880f00aa09c404642a985622b2a138c6190d6a164430287250a3a0da41be8ff9159106fe192880f00aa02348639389055231ec9c48c39083e18f438c85650dd651fc1d78b7705ba40549019483153a2b6459282b10472041464f86cf1f1e09c40df88d6875f432447088988553186435a86eb0caa480c9d58a9d0e4a0aa443a4325811a015487a8d77034a449a0dfd0c7040e0694192408d811a01541d78bc70bfa203c63d815f194a317c2c886ef18722b0c40a88352822328c32a81bf1805181643a88350e190ebe30280550f9e0dd41d747cf901e1ad46c486190e4a21d441a86ef0b221c3432a82a98a3a0aa4613470d8a3a1f3a302c08d0bfb01540c490f0811b0154472880f16721c346c48b3900aa164441680550b222ce40c486b518f21814439808d10524bfc2eb8495218623cc36d85fc8e1b203c2c88d890e1a20b662f8bc716ee31ec36d848f05a21ae40af82a715851c364168605075e1ad463c886d1efa21d441a86ef05a24ea40af87cf184e1954154c1bf17e1023645b88750fda17f4a5d851d18ea0f4c1368bf080ab1c3402a808d14ea0aa400e90451af2203a154c2a90e1b279c04642a980aa02341548a75003a0e34483880e855301545018a7514de18ec0468a4f0dbe2974399848f10fe0074046805514ea293c36f8a1905a21c5c6738a6b0d92062440786b926a23e0c536836905521eb44f7459d8d4a1c32046c59d00ab0154395808d12012b5e1458fca9587317c63d934318712aae43e8ffb0a2205747f9408d811a01547fe8cda910f03347a59154811b015466d918d110e015466d838916b62b0c1bb8383208a48cc0468c5903e6526ca3c488780aa221c66d838915ae2dcc1c190452466023489681f324162ffa4c6c377190d221e4c68cdb00aa18ec00e8383208a48cc407808d03e6221c5558ff111021a9c28d8b4717fa2ade2d5911695572d945f88ce518e526369018054837f186c0df492788ca249a442c24912bd015602a8b2a90f305d4288405580aa279c66d48238582409c2eb820908960a8a2f8c2d10d720a9a02ac05510f10a9e38d85f080ab336c3668ce1101e336c7b893d9054e)) (q (ReplayFast.packedGroup 6 0x2aa438b841b037d09be5d38bab173e2e2c4a88ba4805b005402a8fc9005901862d58cac80a7157417d402d802a279c01680531926146c60c405393ce007454390350e8618d402987ff0c8e220443e8ffb00c20d4c28d8be880c32fd45678c810ab64fb2029cc2d0a362f72016c055002a00b40e5801d0d9a47947b8903506d209bc029806118c62b1c1088b6280c3146c030426f992e32145b8821115a900b602a8015005a279c0e5801d0d9a3dc43a1826f070e09c436b842798a6146c5f5438793ce072c3a1826f1ee21b3436f8271a06a34a43a1863b0e66220441c827106ab27a43f291b51a5d09c60d3932700a22a0c156922f0cda11843e5426f8aa6155427e9461090a0142136c46510a108fe11e83950d1100b64f381cb003a1b348f28f71206a1d0c1b4802d150e08fc6218b2f1832192c136423f8dae08fc5878f7318a108fe36b823f0a362c6c3d68b6a847f2f745a4827117e900b6454802d00a608fc58a826d17dd08fe45486db00c209b45848aed04e208fa136c71b0a3630cc5b88ad5070e3212030c6db17c62fec1388b4e80a7307428d8c96805b00b40298735072a269458682111525014e6118beb1622014c629841b0d160182016c6df00a600b439a83950a3608fe5728a95163208462d588bc805b08fc851887d1ff61f341a98aff005a2d12029c52d0f5a2c0c28d8b1c802b08442f780530b2201540298211002909a66608cb90b4232fa124c9db197507ae1b683711545005600a852f039650649dd932b289601c40818427049223320e4c3dd18fa09b200ac915097e07240e5801506be11ac24389331ede0e540af823d08de3f9c19a887d0f9a1d3c1aa83690a360e944a58c17157607ac134826f22363032235cc991922322c14a8bf908d60e5430d85a105ce0cd46a182ad05621c320e4c1c9097f2c7c28d8b04839300540e4846b08de121e28d8c1e88df1b5c4c2851b169911ae64c8c5516de1b7c4c2421180a6164410844678d6a1bea108c053042201541afc4770a5e072c2ab86f109fa140446c835f01361c2448243d18dae1b7c5d8421184220f4205cc6f301710ebe36c86390b424da42c381f7079e334a108c05304221b1c1d7421180aa014c37980b90d8e072c0e4821108de166c1ba846718de31ac58a8c5716c61ad430c823d02be359a233c69708ce0dd431f846b0d6a1b6c5658c79055a21cc98d83ac88df072c379865726de14bc943859304020f8c49e845588ea1552108c05503921bcc05c821108de1152108c1c90de602e436f821108df1bcc05c83750c321fe48ee43af80aa072c23783af10621a5c233861906ea121c85e86b518f221d443988391052147464685a10ade4e9a243c63f06ea1c5423586b518f221cc28e8c8d0d822dc2235c3750dd62e1c64b886d05a2057c7be93a8875f0ebc41683750c321fe43e743af92b60dd436f851d08d62a1c58d86b5125a17641d785fc88d718643fc846a88df14bc0e5932b28324eec038810312bd11ae36f848d1639119e28e8b2088ab2c3c5438b5d08a71b5c4c243258cae4dec22a859b08c231fa136c0bb017e1bcc1f183dd127a342c100807e83931bcc29781cb26560b5c9e392d528a2081c10081c8842314742fe8b1a839311d4094842712110626374865726de13fc7ac85c703920d2206ac1f7066d02e655c824880a7014c327805300aa0354a0a82c1280e194c0c48335067601a405c839281ab0c942f7832500aa014c06a8b3318e2312464c81cb04220da41b69469171108460af8353103241041368cc10db6205413893a917121a3c4b9846f15c218a460f40d580a6015406a815f04da08446128b1318da107c1ca87d30dae2042108d40b0dbe084458386051ee5035602a8c5518622c7c36f865508a603541b481cb28d1035664a86df275e21f43e6887f0e720e5411e94330d221b7c19a9091055a03540fb831b278e046c37989210989114e618845306d20dc456981cb19c5114e36f93af10fa1f3443f8739110220d4369839528661a442ed85c10b3621a4645432580aa0c941e8c51d0a4a2e3a192c51d0c3e14748ed839506ea072c39a426d8396174419e90770a12141c2b4423f8dbe2f547b98afa8313072c384833506760e4c47b93208167166c2ed408d8dae44da029c05528a6014c41b8053105e014c046805503121b94059882d06ea147462982378d6a30d20c4c6e506ea06246288c650dba3dcc1928b0e83130dd430c87f9064a1f3a059c51d189d014e046818900a632e462489c717a632fc64c83d30c861b842ae848f083e0d4c40a88130fda20d439c8443087a11ac43484bf098a198c23385a525fa11bc22c876b047e02ca029c189011a015434b823706ea2454029826d054f186428e8453192d09b628e8c8c80a718646558715187e25ac4b38c470dc21ad42d08acb0e4a21d44398835107220a425c93690b0e199c0299360831309b40c48c410c8e2f3c6488211a7d20d4a0c4c26d011a01542f88189175228744988bd083130154046826d0be232ac0c482112146246443e85a1054d08466458cb706a6121c9f541898dbe25944b18c45186230f42d093eb091e057c440887f10fa20d441c87391ff6146ca398587031214440fb83d10bca0cd49a0942b06360364108811b1cfe13b4260484f85a221522f8c5ef19561b7c399888110fa) (ReplayFast.packedGroup 6 0x23c00a835f0142480c7ce818902f204a404f816881e303c41d687b11f1505a6499820482530d7c0bc9203202a0b7429781cb2656195c379945102d20914a2f8d531f1204a46578b8315ba07746e6818b1d2d04a6901812916c22e145758aa316f61b7c35b81c88253480c694863b0a5e072c99582dd0de651440b4859b04aa1b5c094886710be1a9c41c8f3f0cd24f9c5938ab7158909565988adf131a32c2122c52f03964cac122409f813e2d845c28aeb16fe2a8c9f385a104a9027e4998f6f0872095c4c0897d18da2c4c1c38ac518ce1ae430e8239056215742d0856b13e6212c4248329065620cc41487ab1e8a210c37d826f08420fdc1ea809f0fd1095e28d8b0527ce146c440883918362aec30e82b12682304a102cc55192232545b78b1f19162b4c35c85a106ee0b8c102884b0d2212e212acfed05c504a635c81288313062405dcd0f017506261af8cbf24062b8430e835303122e2429781cb166618fc158825504d21554230866b183e21243d59404840b0ac431f861d0d721b6c4f9866910962124102935084ab480c57082dd0a5e072c99586f328a205a42cd8c87196609162df8454840b1eac174825683930b7429781cb26561bcc094945110ce05a441c83d083130d7c0bcd2030a5e072c9958291122e41dc0c488270a0e0894450820b11d6115c056c02907d9028602a8015011e0d7c0bc9203122a028454390e10d6a1b5c1028873105204a405d851d04aa2daa050c055002a023c48a920306be05e405081c9015a31e443988290a3a480c05681c918a62d6436b812901760952050c055002a023c1af8179122a480c36f80a10a3a09c405d8255091a2db205dc52f03964cac05d41798d8e005402a808f0a5e072c99582dd2406091405c86f328a205a42cd8179162a31ac63780ad158e18fc1544179802a480c02a808f01422a1c87086b50db605e41024245802a015429781cb2656091405dc7c901823f7c32f895f057a3dec212847508b50286047801500aa02ec050425592b60a547f08484848b005428e871518ae324c64b8c8d16e22c8435a86390b420dec45b8acb10e60ac425c8ad5059e4432102c6b50e4a14743138ace83931ad435e8b5e817714bc0e5932b0f9203041849329040a05ac2ee83e316f1028602a808f002a480c050851d017505e64398829025314bc0e5932b0cae0b74379945102d2166c37e8327063a0c7c10082070b1a04a423a8c14817709c430c86b50e4a21cc414887510721b6c29781cb2656195c16e86f328a205a42cd86fd01760c9c590831d063e50ac103858d0252118460a40bb8a5e072c99582dd0de651440b4859b0c321ad43928875107218fc17180ba82d31bcc80a937b250e05e41ee820102d204a44c540bb8a5e072c9958a9b048a3fcc0d88611017607241924245a02a186435a872510e620a443a88390db614bc0e5932b02d205e42cd937882f31bcc9bd928707c61822050c51d163a2db445b88750f5e480c568940517ed023e02a9453002a015423780a1011e121c050808f02f2146c5f64179811e005402a8be1048a072c20f848f214621f47fd851110f205740bc89e902961992122c48f048a11ac5f040ad86f60df454c40a18a3a023e00a8055054e11bc0e5826d21e6265462a8291206e40545b78ad306ee092c64c8c310c8e3e745fc80ad014218a40478c910ca60b041f382a52662069c91c8c8b1baa373412a896e811f023ca418dea84db31545b78c3117f2106c58f8c990c8e26547ce82dd202a480c48a80ad15a60ddc9808239014218a464184c104da1314645855d26b61d643d4883315ae4d1a262c6f3126a272ca2888f684db2c7c569823904d91306323943d19aa500a25fc64307a61fb441a844327963f2a153c055002a0a9c237c1cb22210a9e30f801517c2480c23782a6852340dc6bb81a5052111be851887d0e9611ba242cf5f0b462b3a237c525168a3d7c55a4291867a0a4448b446ba146107c55543bd8d8a0ef21e8c59b05c50d4e5c4837715c109c61be837b153509b6136827106a6428c64c837d15a90d4e440883906a62b4c58f8bf9274632421a9c37d0a4a2ad2138cc3106fa2af2136c353115209b41388c8f0dbe2f84851921b253a2204342880b17ed0e1e5b0837715890d4e5438acf1922324c61686db0d6a189c680426d964230cc5fd826d15a90a9e62a852517c9023e65582a70dc2023a153ccab011e0a9c64c8c31124e2fe2153c353054e30ca1a9c48d1082249c5fb427195a62c7c618826d17f1023e6448c8d16d237d46454015805a005402a852f0e8617dc31a808f0d9a14bc0e58553037f2a0c91789e8805b005402a8fc9005a00540df805484df1874158823904c906fe4f381bf172e146c5dd41bf803a1b347b890350e861854137835323ca0da40e589e7070e06fc235846f17660f44138446f803a1b347b890350e8618541a986db08de146c5ce446f9ee21b340e5827088d7146c5cc43538c7a2e3c5de8bb7166e2aa423286bf03ba16ac2b841bf84de22a41a981bf15f22bc457b8aef12a22bd20dfc41f0e3211ac23781bf171a2a9c5d79301166906fe20f8719091e146c288817f154a06fc5c9446f902a1d343d7888327d62e745a09405156511ae5cc8bcd167a4c0455743878aa6155424293070366052c541435397822bcc5c788d5176e))) (q (q (ReplayFast.packedGroup 6 0xe4c0be819f038e06d20a8c02d004e0814039815104c6266c38e839301de35b2013c02d044e01cc013807b048a0e7c0bb802d00e6071c855801b09ee31f2122c02700f6261c03d8205005a09141324027804e09cc039839f00f605da0c9c493052a24ba0bbc19302ed009e139802d0a5601cc0e3839f074606848558493004e009400d801f18fa10b435983df2666014439688b884e701ec4c3802d044e00b403984932156009c00d801f04e61b2c38e85330a5609f4240890b27ca364c650427d9216389c3594273840a01ec132c393071101ee0398273073e099403d4273805a04bc102866484cb081489c8073029642ac00f92b10355094619e8072840b3dc4016852b117100e67c18038836b1c7c0da85c7069106d6373849324d613e4a0d41958dea117a0c9c195032636c203dc07b0302064c71a407b9d1205ec728407380e60814016807b038a071c09786f506360a9c27b8bca80f70c74039c25104ca0e3c1c18205074200b429981b50926347c097831b114206ac0388a8306361bd41228c11085a01ec039820907d509460168205044e09941c982c504e60e84097831b044a3f64357869d05c2264c299827d04a20a1a13ec12f0d3e464437a85330232340c03d827d053a06aa132c205005a04bc18d82251fb21a744c98533075207140e3826512490a961778e66840b06d41d681cb005a0e9c152800904090a9601682a9074e0eb4192802d039600240da8204850f01fc132c4f704c909c61b68eee848b1c74253938f0611061e72381871d3906d6016812f036907ae8cb8430836b09c401682a5057a0b2416581b5038a0e843948245121a0a1a0dac271036a07ac01642978c920a5a15ec2a5005a424413883ad038e06d41d383832882124c15e837b06ee08a431042a5836a00b4152922f07a20134205835304a223621e8c02d04e222fa1c3c5791dce3b4c1498e12854b09c4154802c84e306d401681a503360eb41d482c9059609c41c182a5245e0dee12884f713110a960da819b075a00b41d4827107060b2c16082c9034a0dec0da802d04e218b438e8f9909261b2c152437b92560f444c44271836a066c1d682c704e20ea21aec4f9135906d6016835d05920b0416382cb06f6011c89c83d5074207140d0819d124a06d41ed9219070d0f6e08c84f7003e137c1ed80c287ab0d741bd82c7227227a21c4c0ef12210dee1ae82cb05820b24016837b038a0e240978bcb07a3502416a43898c4200b21c3c0ef02ed0dee137802c86bb00b41ae835286ef18b433f86790ca24e34241840f125d0db67758e131dd21dc4743435d9a9e21921a9c3ad039622e219fc5ff21010c9601683ad038e0714299819f1fb21a74132417989a605e472341eb844e07aa18ec02d044e1bd409781af00e21342185c58d2515086e10d856c8613133466242bd848a437a128c4fb125506d61b086a506c6094480f922d036a0af406142fb8df24aa2085c5650c9a042a174cfb308590b5637a830a85a71c841ae410b8dea089c08542bda4660b94015849907c10a4626f804d11bd091634a869b09c1000602087910f2a1df4000875483d701c409786f509a104ae995812f0dea51d409540ef83d60914148407780ee01d407783ea85531bd4153412ba896237c095816c854f04bc8a38fd8854b01ec14ec1a50a661bd4113831b232210b408580710b1e0faa14ac3390676101c216427d81260c6c227842c84cb124c37a842d182209942584271805a089c1c9426f825e06aa134c9ab1c820bac72442659f6612cc20342578a861392102c853195105de0bb8e888317053c853417782ee3942050c653272d023e41e8783119d00b604780a103161cac016418b831614840e4c51717c9062e6798205011e00740c581c90a76028429c8481134214ec29c801d04de145c27585210db614ec2408bf508d209f4799881f17e6095c0c38e5884af054c2528ae320f108164f3808e83e7145c5fb41c999e6062c28b80a116a2023c36581c9003a062c05085211ee221945f18bdf17162f7436f86b909d626148a293e715f62f6443f8631133220a49088bda8393023c0509045070648cc1c481f32736248a0c5c0bb011f02840c5808e8143164412b8205039209c413282690141099615280a11ffa0a7428b862d12da0a5413242a5814209a415280a1054e0aa428b8c5104ca2f9405c8c4f0b423432154c51718a50a9e153904507064e6c91981f30a2e2f946728c4c854f145c56042a581420a762908bee84e3028412a81c9840a09c40e489e70142148428b8bf709d640d428b852110a645145f942958182503c1609399204e105c114873b067e249419d83ac85230dd454b4271814209be290898e84db1b2c7bc42698a2e2d62132cbad1616114c62942579ee2072212ac517293d07ae12281eb167d09161bb836d06f62ac2102c01d039302840c5c53b19b506262748fb682f3177c76f41698d86173c4e184110e1d04a630b857081e3123c50340a1814202ee39580148143027c2c8808e813f015400a846f011e005402a80bb00aa023c00a80a1240606241af8179039614bc0948f6f126603c404f8a87170626e44de8c6919222b7459690e1196a08e42ae848f0d723fc417d8f3d1d56220443f887d05aa0b4c2d385a90f5e20a47fd86e310f20a742f2842308424d64132409f80aa) (ReplayFast.packedGroup 6 0x1f3444087ed10fe191c36b871b23923d0c2f385e30bca0d5c42b844301f20ed428684911036149a262c71b164a2b9c58b91c905a20dbc2f385e328460d5a260c34b16721ffc43e874b0dae1eb45bb8f43168d12ce3238027069635bc36b8a73243a2762258d45b0a5614d4250c02714e9126629586b50d721264a2d8b7689331ae42958499004e280a237c659041216548a78d49046a1034422815508520374151424b88de027a0e4c4b10392092c2508f5b17d9072651481c90a760052258cafd09662d0c2508bed003a2fac258872b171912c62588bef0dae261451444b389421b345f644b1a8a60722250cd811451127e35a86d72721072651481c917cd126e2ad85ab10dd126638e83f8892f27b43de89ef0a2627aa006c13724ea0a4c3df877d0f4200344674385866a09121a9c335004d0d161c2835281230d1404844878492009c298825122120dda242ca750a2629a2199c6270e490a0636f8ff1091e3d4a05dc28109ea14ec05d42818d961c9c2fb91290d961c9c31a86150bfe3d8c81a89e709fa140427f84f509d21cac1c681cb05022a3c54589e514fe28941088a0e85030e3423a83690e46121c19988bb14c629544a28a3313be287c20e848f0d720b443d6823b102e4704540932305010cce24c8497090a0ccc4a88a1a892f27544ff849714a112664eb8a0114be125e0ee8060866718ec38b848f083a25447f8823f140a22048e083331072123681e8a76890f1c5c5438a5713c228d453d8a651442282c31d855b091e107411d82d10d7e42d2242d145145d03c620e815d01e111e620f80f088eb0c9452d86db151d11be0139135002911ae31d8cfc88bf218c00a436d86da358a22ec8dd0759116e8c48a6088a75054229902688af11dc83444558c3618a44ef445388fe11f463e444f8572431221fd395108d02461638f74806300c40484177806205da169c03105a50c260188308831700c40c543bd80620ef2218c0310e7d10960188d22884700c499d4421806224721fcc0310b010f9e018843e862300c418843e18062127a1eec03129190f6e018929e87b300c4250409580620252080c03102010f5601884d687a300c47d243c980621ac21a1c61928550d061a0834311ed0a46096829081ab035442c43bf87660f621cbc6190c4a28ca1c4c5ff0c0e19da1c2c37506fa2aba1bdc3c903dd0dde29d852b013d0c1e1bf830686db30a44e7836f13990d5650a836f13fd00ae919802a86a72f441b88ade866715742d0884e864b1b5c80c431d870a335a181c63b0c8e2912170c69d0b3909d613a8e36832b264c0ca423f8c9208fa162cf291b290af609a8954854f05c48b641e38716078a14ec03f0e91000e1fd800284fb03244d342738272255a131cd3b10b508666998cd883b3189c311404f84322562018c1d9009e09cc01886ad04c60a748b9427383b209f4a6141d9a71e09f413982630ac615946ce81d91c450a7649d8fd884fb09cc027803102ae098c35685630aca1064571928d1fb109ce01883330c0217e4027854d053a19dc139827c853b098c2b285630baa00c42a68419103900c6018938f19b500c602780310a8e366213ec263053a4f92018c04f0aca159c153827d066618042fc80311a6a34c42178677053b098c2b28563180e3024a4a8c0e806300c413e833304e614ec30085f90cee0ccc1df8cff04c6158c2b28d9d1b1a301c13183330ac61594217829d1812303c3f994950fb611746bf427d84c609f402742a789ea4aaa13ec6010ac617e42b2933704f90a76217847283f30b9c0fc429b8e52175214ac0ed082a23ba143ca1d13ba0dcc542427d8cfa1752139c42f1b19087610e894284c7098c6754265845e0c12131c4ff0d421a6482742518a7614ac00a4249836a51a40134247a8b6009a122cfa912960c6c379939283cb360c19a862b0da6360c4a592d506361bcc0f24205866a252a0eccca10a4609220dfc6ef1f5106d6013838d1171064e16586070bfe23642e58677081e4ed20c2c60f044a0a6c0ec87b3041505f607482cc82ef194430984450cf905ae0758f9282a30c6c91a820a8213201c8cc40df8faa0e5a06dc4971d2102460108019003e091c481408b9e1e14f47864077804207b2039c07500f248ea016cc0100f23042013c077038e009a015c30302d600aa013c07302aa009c016812f0dea0ce4044c49324f224342704077805a01cc013807701120564118812f0dea089c0d781b328ea037c486849b09cd0226016812f00ee06fc045804700e601dc0ac8027005a44e406d8089012211e4084910d2896126437a89ae8123009c0d7408b804e06ca03bc02d004e022c03b80910255022e0458987004e349a045c027005a0d54045812b825e1bd4113812a80ef00b401380768257512c1484077844e04ac1374027805a089c128802d0a5614cc03b807302b2081401381a703363e5427b9327067226240a8899d073a06120a8c02d00ee13dc0398159004e0ce44c4820503360b2c1d589e70725042e10a83f880ef00b4039852b0a66009c7ca819b034e0814993817707260e7403b899d032501de0398177040a0e4c0168533004e512c316871d1f2a124c0c986cb02a210b4085807682ef01cc102802703364c9c7ca818482a3124c03dc92f0fae10b2013c02d044e0544013807b040a00b42998073003a)) (q (ReplayFast.packedGroup 6 0x684779407780f201f407589751da6122c736807701ee03cc7438e47033251047098ee705ce003203bc48b1cda01e403e80eb12ea3b4c1178eb503a600bc09b820d008204743c2877f0f4e1f1c107926f065a0a1472382e728820464743801f010a3b9c3a382930766384c0378eea808709e40c888610b99000e29d80031cda010c06880e71de2050c0a28e9d1dbe3b9c03b8313033a514c7698e130546092c14987bc81cf010c1ea8e9d02823b7c0018e6d0276391c6ae83da81a3000c0bb401380263a72021c0d11d3a068c0218ef101fa034474e818d00863bc40018e6d0a763bbc2aa80d71a96133c3c887930f2e1d9c3ee87e701ce10e40d48ee71c2622446d292a321860a14149802907623ba4769842f0f360fec1e1830b08e616bc77a40e781a23a740c68eef1a961e443b3853b053a376406b91550291034602183d51de1010e0e58042814b44bc24b4077800604bc73640439d3a14ec0c680031cda13a42a981df03761e543e180431c8e15640a381a503523a1c7738e13027e15f46ec829301ce3b4c1898edf257a3bd402fc41712e9010e27480031cda14ec08680431d3a154c0c381df1f5e03d426e40439de6000c0cf8e6c8007090c29d811306120f54778854f0086391c0018eef080234dc74340039dde100409c8e87096e12ec775805f1bb203440bf8085086602943ae87650ece1fdc1ec847108e63ba421c894f00060ec497b8ef480bf12ec77584b7029e3a1c07181a11c26345402f842f015e0f44774405f89763bac25e84b7080204e40a78041110e10e48618ee900ee10a477a821b1d6a017c11082151dbe3b4c17f8bd680bf010409c821b006a100497e805f17021fcc3ec86f908e61e641e3407780fa08341f483b10d51010e1848e8702f604cc07b81131dde14ec08887730eee1d9c3b183d51de2153c2008805096e12ec77583d91dd210bc4a98dd901c6068468a807700850f6693490c31c26345421c915487ab152477943d1880e350434143ab85ce009a184c19b1de5090e1848e9d031a14ec1218e130192004c9388e8684870eac2a38ef11d3a069c743813f04850eae2a980fd0aa90c2674e81a31d3a063477780d70a7649c20d1c0131d0d04fe0a1853f031a033c0dd879303463ba43ba87910efa04fc0428e47061239b407b905f24a612dc7758365888e430a184c14303761e443b38d5d1dce06a470992831da60c6418b83d883470ff493f40139de60694736845900262b3477981a3034a14ec9df81591aba1b4c16b83d1239652aa07ec5471de5004e0d18309277e063407e8ef3034a151c0d38e6d1dde384c09a8d4b0f2641343ba94b5002637647238d21250a0be4869836481fb357450180550da612dc07e8e4722d639b426484d505ae0f2207ec1591aba03f43da82f91aea1294435930519d229aa0d1cef3034639b4778853f02860c249df818d036e069c70980c903761e4c3ba80131c8e4a141d541a39de214fc184818d036e357423784b709221b4c16b83d51dd60fdc778853f031a068c70980c9056912462488a0282ef05dc7364309a77e063424c8e6d277e0b9c18444998626068c7738ed31c260a8c1498496892306942a9446f834a154c02a4459a77e0c267ca8e4720fe391c4da818d836e061c0c681751dca3a1c94283ac848746d46ec423388020fd41fd8ef11dd63ba422884cb2185077e06481a91c2506b61db8e9a82ef06947794149a36a384a08acd5d01ce0f7203bc0771dde044e2a58ef280ef01e40a48157029e055409880e31de2391c2008d151dbe39b408a8eb500ee26c43b94077835a044c1738ee51f1a09dc03b411581e60c8c17792f0808704cc07988ad022208343bb877b0852101c3f0880d1dea3ba41e385b1209100c60ba815d046608d476f8141045e3ad401982291da6010c1068075036e02c4064846f006202bc22c403182ea08cc11a8edf028208bc75a82291da6074c6ae807900ea019c12981770a7614fc01889291de23bcc08a890f094e0c245714177841a47d40dd8dd90f2601cc3ce82e703bd00c61198d5d00ea019c29d853f27e624a47788ef30c5e00c42528177088e090c382446f9c263a1c0438e470afe0bbc289878888b3376421a8ee9094a3bc429f86d508b21e447758767076e1f5c271843922dd11661fb92148643049c37a84fb09c10736440887f107220a433391590df501260e684ff067a01240258320853b10cc3af4165869e059201fc083007e033c017829d24290db6147827c81df03bc1b644438a0213f446c43b5888e4b7a187cf29216e2362174c53500a9062e1b587ac81f314ac29a818b01f21c741fc84a08317091c295853328b628fc2958a0314ba107c3ff88810c8e1b5c07c852b0a661b2c38d818b092e0e5411e87ad06d21ca451687b7090229bc30d93f4831714ac45780f90a661b2c249871d0dea0f24097830f034211bc0c5888d124a141427b82e8861f0ed44ec838f05720e941878262876b0b4420f887d0f9a22043f6823b06d60d5c0ae81ab0162110c1e785d714da28b4314845881f314ac299945b004e28fc258852b28b6009c24c87ff10fa1d2c07c83b514e631e453743b586962ce207cc52b28b612c436b834b004e126425987ff10fa1d2c3e6887f096e13042628aa101620ed459c80f914050ed60138a7281f30b443ff887d0e96) (ReplayFast.packedGroup 6 0x5cc17e8ee4801f003c0028e9d11661d9c3c880c906263b7c0a0818d0371003e05882a31da6001474e88b30ed61e941078eb5092e05740028e9d004e05bc0b983011dc9001e09a9156800b122c7368ef3033606847438e131dce03dc0038ed305460a4c002876b0f021e94467907f041e3b7c7238eb505fe009c24b4005891639b477981a103363a1c7738005000e3b4c0078ef102ae384c14982a3096e021c00080031b4a229405b80c51a2a376421c890d1dde3bac20a848929560f4c95c909b11f5003e7098293096e04e425d91571dd61e143c187a70eda369402d8d1503fa3bbc2c19302800f001c142804b000a12dc2458e6d1de6066c74380f70342384c0008003001e00c477881570a164ae46ec88a50ed61e044678edf0e0600fa018c00f000e001425b848b1cda3bcc0cd8e8701ee068409c84bb1dd6082408e83ef0f061db4018400f800e0a14002848b1cda3bcc0cd8e8701ee0684709800f1de204e425d8eeb08123bbc68a92ba801f3bcc0d08007220e001425b8003082a102c5a540079de60684709819b1d0e00040038ef10066082c2c186f3007e1054208840b001d00fe0ab8005096e122c73680031aba142c8e5804c8067001c7788157000a12dc2458e6d1de6066c74380f70342384c02080031aba00a40e881d51d6a00cc10392ab1dd600fc28591cb0dd2013608080271a3100fe043841508223bbc774927b07664262007ceeb1dde3ba41d983d6800f3bcc0cd8e87091639b407b81390506001425b848b1cda12ec77580071dea3bcc0cd8e8703420004001876d0062003c2048eef1a2a44cc75a81d5007d003e007803f91a614e2018ce130872111c8aa8d151ddd003e014820707d9001e206830b0b1a02b2002c0011de6066c743848b1cda03dc0038ef1007a1e0c3b681a11c260014777927b1dd6013468a8ee7010e4a0c7698da5050a003c492840d07be3bd44a091331d69003e779819b1d0e122c73680f7000e3bc401e877f000a3bbc27281a11c261e0c3b680871a2a02d42318469087249ec77587dd02720f64774879b001e103477a867f044229541a98ede801f3ba477883e9076201b2002cef31dce06847098031001e012c002400f801e0004492400f8062122c7368ef303363a1c07b80071de200f43c187df0342384c04380410002000c1f88417081e10247748eeb006a0ecc40483bf001e10e42c189c903a2346c29c4031800e00c42048493085900c677980eb091639b40cd8e8701ee001c77881391dce06847098001038a24945dc8ed305460a4c478889302be14da003c48b1cda3bcc0cd8e8701ee3b9c0d08e13036e00040018d5d09d2055c003803108c203ac03f8bb91da60a8c14988f511da1fc40908545099a131c3b989932016089c212878510420c9c1678597004e239c3d387b9069e45ec10782f280633bcc0cd81a1000e0004018804d124900c677981a11dde34542458e6d0336384c775827101fa0fd423d8114800f1054208840b04e1001676982a3052623b2000c0011d0e0c249ee8076800300c403b807500fa000c0688e13000a000424184471de5000674e80c902820574106807500fa3bbc07d8007000210e48aa87670f22039a003ce9d1bb21a0401f40019d3a02bc055802307d212dc0008e6d09b23bca000c0c9028203dc91f80010f0646dc1918ee504ee3ad2002c0d11c2600140188077041a01e403a807d000635742458e6d026e03dc0038dd9227a02ac011808f1dde345407d810d07d212dc08f878325860c8c7748eb5045e1a0a086ceef1a2a01dc2458e6d026e384c21c9150811f344c48d844907b9001e03b8007018e00bc03b848b1cda04dc018820d011e03ee00183fb1dd2060c3eb40d181f6034474e40fb8062000c2258eef236a37641068ef3035239b4119929a806301dc03a807d0006357477580131d0e00c474e848b1cda03dc07d87830eda04346ec8ef30342384c93d8eef1a26246c32883dc821b3bcc01780771dd600c474e80131d0e122c73680f701f61e0c3b6820d0342384c063915524f609cc21c8eef22a63bc207dc48b119e39b2018c0fb1bb2033c017801300ee05047438eeb041a01d403e8003021a384c08c8eef090610e415391550ed6463c0188ef4821b03ec6ec80cf00263a1c4db810d0d5639b208cc0e720a649ea07dc07501f6000c66d40138612004a08ac4a51c8d044e709810d83523bca003c0071ddd03f6068889081cf06346a5409d80060d1c70b8651022901de19c8ede801b3a1c0d38ef2800f08342458327000e376400692d1074e09dc1c08d2102f100360038dd9001a122c7368e8701ee04dc106811d0f0a1f1c19682e700e500362458e6d1c8e33744e24007800e00bc2458e6d026e083403c807d01d6010400180771dea08bc4ba8eb51da6074c0068e8701ee021408e87850efe1f1c3c58747065a49bc1d882e71c8e15d401384a90e4e457c0b3400d864e122c73681991c263b9c0bc800d05ce510203bc02f064e08342458e6d00ee3a1c0cc8e13018e027472384d30756271204ec48b1cda0104252944103f23bc203bc09d091639b407b815d05f6233c778877f094a1dd4723825f22f5001e1068ee900ee3bd41ff8007004e0b9c073817f1d0d039e017848b1cda04dc02081991c26031c3a9400787fe08342458e6d026e001c0638e1301a3)))) (q (q (q (ReplayFast.packedGroup 6 0x28540e4806314a2156c35d8049092e02344ea8373066621d441a82c100320cf483183a714a60e4c05980d480330b0411d8373066621d43fe8a3b10e620a452b832502de19045299331049a0062046c06114aa07240248497057618bc329806328262a8499681ff040646d41c581f102d90126312806114aa28542ec887713aa27fc0468a570122012428f8a4e811b189450a887713fe17644ea839500c6294435d808d112a22040ed86a7284210ac2b9406380c2295403186490c82125c9bf8a5280c718940308a55142a018c2cd85c90b72295c1928a5302e2125c2ec887713aa45944ff41718c4a05bc4ea93ef282627fc0fb91c90ff616220b7c62506e64a72031c62b00c641bc24b40638bb221dc4ea810713fd018603089ff142a018c24b816f14b225e43d6801d064905be0308063092e285430c83550ff101860318497142a1b340308d5914b1018e031817114ad018e0b9817713fe05bc5278063142a072c0bc8a59089e275445e903514a105e631d861906aa4a720bbc17302de293c0318a150c761b340308a5913aa0dcc19a8acb03960ab41d6417382e6480c4ea4173a1ce27fc3958a590c3211aa094c6b90b560774094402b85ca00aa031c59b0b424624529406182e2295c398847507160b5c9008a510c2e01842d5806282e305bc48a8a4e80c31b3452c861905ce18ec39888a3114e295c23a85ab112a0d0c33481db01b201843cc8401043905be0e48513149905b615d82412765059e097948a82af11a436e91be82932bcc24b851b15dd014e2478052827f197c15c932c8267088c116412da40a24e208fc6170b561b5c16b888927d503ce19f80fd0d1902de5be8fac815f20e49bc407f9aee209c19e86e905ba480c390807f016e0eb411280af0e224b84974808f0cea253410485b6816f0cf437480eb058901fe03f81c7104e0cf437482c480ff0cf43748d4d023e209c19e83ad044a35dc87c84f9083201fc05b85bb0416093c0d284ff0c1a015205bc33d075a047c87c9015104e089405b8fdd040e03ca05bc2cb016d047e19e86e91e5102be0a680d08033175c98e83e3015d003e00c800e8233006418741158032110a089c01908a5043e00c834080570064015410d80320a52080c019032503f600c864481f7006449240f380320ef2073c0190b95038600c8c7c81bf006421040d780322212068c01911a102f600c810e806f006401b40b78032243a04bc019012d02be00c88fe815b006447b40ab803223ba04ec019230d023e00c88e880ff006446e40798032236a03bc019108901d600c88d880d3006403f406780320d22032ce7b1cca150c73c406392ee212a02dc9f71d4d012e013804b231a0942025c53106ed006600c8335132500660138018808f18ec695401b92e2136a00cc01b003201d4023816d27ed011e031806900ca019c03a805b118e33c44c98335112e232c44d804b008e0e8c1cf82a31f06125c45a839505ea3dc4447407580b61cac463406b8d7a521202dc8ab0a32227a026c6d7240e136a01fc801035d00ce3b68da480633f0c5c2852d0e85005e53185131465004e02a88af0e3a0074678880f14ea1b5c3658493224227645388a1900261a941fc8a0306d6005c188833906761eb44f780f9012e02f42709279011213dc1f581c700e223e200bca7114320074365912113b21c746788a7507f2280c1b580130d4a124c40786d7115e1eb44f780f9025e1d4419084e124f2243427b81c708b9004e24986f50791004606f8790801f1bd481e82090bae19648f4824d07ca005c47f812d225500360ba905e800f1a54255400585fe48e2001c7eb198d00060078e13001a003c70980111dde001474e80071bb2033c0008ef1007e39b409a800301ee05c42258eeb0cb6494a008c007002241340008ef1007e39b40078e13000a3a740098e870512095c25b84bb1de649a4775400780023bc40028e9d000e3bbc2a18030800f003c709800700023bc401f8e6d09763bac001844a8063000c0198007800e1e1c40680011de2001474e803f1cda04d40098e8704ae3bbc04e8ee907fa14fc27740118efe001e0028e9d007e39b40078e13000e0032000c031000a3a7456680051d3a00fc736800f1c260004008815302b2391c76f80f320fe1e143bf877d0f8e1dd43c8926f00d619c475a8ee5244a3762018c03f1cda003c709800100623bbc008815302b2391c83f803f1cda391c0798edf001e384c07080051d3a1dfc3ba806b1dca013402d80cf1bb201d48d28e8680eb00fc8508178809b00fc73680f3000a0af474e40319de600fc7368031000a3a7406b800f1c26069c7438e2f24e100c60028e9d01ae00fc736800f1c26000c77981a71d0e03dc15e8edf006200cc82f403f8226003e00780131d0d00ce25b8054801f003c0ae80b1000a3a7477381ab05263b4c1898edf028206340028e9d0192021c0ae80b1036206ac0078ee705263b4c02687910ece02d421c87d500063b7c019812f0a721cc41cc4033800a3a74064803f02ba02c40d5800f1dce0a4c769804d0f2a1f0c3c9904d069e3b94019882b294e0cb2026c0051d3a0c4c76f8141037100fe0ae80051d3a03247238e2f007e1dd43c989f0807f391c00291a51d39003e0028e9d11661dac3c0800f000e39b2019c3012472094c13b8d731bb100c60028e9d004e) (ReplayFast.packedGroup 6 0x104c6ef4003807a003401b8e7501063a2400180c501d2037407180011c36377c02a8f0f02721004042843908763c2c8618f0901161dfc3c1904d0eda1e7c05382af1b49022e0418e8900aa3c3c01b8e750272455a042c037130639d202ac0831d12003400180dd01c635f46ef8e1b08c200f42528f09113a46e40bf84390876253c78583b12545000e7898055001a15242528f0907f6021470d80cd01063a2401b8e7501ee053c00191550ed61e043ed849d1e16233c2d6840b00ce3be2001c00d00aa15240428e1b007a10e421d853900063c2a042c00d03423c4a02acf0f080200dc73a813901063a24230800d029e010404580551bbe00bc0bf843301a64ab43b0876520aa1d543fb820d08e601a427784f3097616d4785840d1e290156006814f00aa1b4c91d4055801a053c91d8461011600f400680550a9e00dc73a8f0f0272020c744804105ce0c7400a852f0342018c70d84bb019a3c2c41d90c325ee3c2478a842f04363af417f8ef9273e08841974083801a01b60cd8f12807b00340418085007a510436990c0807b3c4c0418f09010a3c3c1fe803d0a76032201ece89007a3c2c01b8e7501ee020c78480851e1e0ff425b800d029e200c04580eb081205ac03481a10cc20b241068e1b1e0e0adc000403d9d12020c78483b3006e39d407b80851e1e0ff409c84b7001a00f440181290efe1e0c3c387dd0fbe203403683c5101213c42cf843908c63c5478680eb27e502162538f6309ea336a041c4a51e26020c6ef8f0f096e003405a80371cea03dc042803d0f061db4006814f0342386c78380c7114a4a0c1478ed51dca03a41128bb9080e103c78592771e19020e78780830146032625b800d006e39d469b80b583363a22051c53b011614cc1a34083801a038c0a783f1080210141fb817700d23c3478a8f0b076a152c2e28e16801b341478980371cea3a8409a853b019204146ef8109001a12942a38f091e1a0fec93f81c2801b3a84064853b006e39d409a8f0f0ab2118404181a71d1200343af84b7097610d478583651e11020e01b8e751d4204d46b58d691c36252404181bb0f221e4c3b3904d016a4b1c051841b0c9610dc11c85f50e7a10f41fb84bb056904160828f0d0ab21294784842f09ea13f475080c90a763c4c01b8e75026a04dc1d883b31e1614bc1f4413787f60f043ee8793038104160828d551d11041675080c90a7600dc73a817524e1032606780c90306377a01bcf13033e3a840a180370a7e3c3a01bc1a9034a3a2475081371c36021c01b8f0b0282394409d81051e0e0db4772810d1e1a10ec3e24105806e3c2c0d28e891c36053409b81051e0d00de0a1853b031a35b44d986c502f23be48098ee50dd21b140a681431d4200dc2a08f0c82f3102c383870306260c441dd917e82873a8409b8d6d075206947448f07028606a470d817902760f6c72841798afa0a4c0bc41439d420ea40d28e891e0e061c09b8f0f028606ec3c887670352386c043928302f105060d28e89029a04dc6b681a91e0e386c0828315086104160438ea11df205043e2827d06da10ec1498ee51e1a041476a418d9d42061c09b84b7099e3c3c26c8f0b07ee14fc15a4187819206a470d41379d4206940ba8e88826304c409b806906723be20c1d1b51c3505ee06980c71e1a4b9470d417986263b520bbc3f707fa3c2c1db8f0882e7477458f417180520dea0b6c5610abe5242094d253234212ec1f94105844a0342030c31907c1004e0098cda803705b400d800f19e60184082812902df1464534412982da006c0078cf300c2041428c8a650252125c0b783430b36168422d416f82de2992094c01b02da003c6798061020a1464532812902df211c79f87fe8253146430d88c306864e8c52f859b13ae041c9018a0110ee285a082c41b0c7a186c5488a8d14ce1b5c9d8804711021fb441c84410cce02cc24b828f0be635c43f740b38b3616840594061922a336c007d1e50d960da400e801b083618f40b68cf107060e3c1c6800f0e4e40d42ff80d500c2273c4fc81291435018620d863d0c36041411f8061092d041638d89e5141e29fc11d855b269e2ada030c1cb00c22794507821114fd018620d863d0c361b5c030823b039e1adc2d581cd2761018638d863d09362814168806110724d7424640618fa22054440835726da018206aca2113c200c453d871b04760b447ab81050f760ab48fd818e801f0074009887100260e3c1c18cf10cc212041b4801b0c7a05b406a8539083618f430d84850a261c5c3ff89d7142e220411f823b1072125c9ae800f14c103566c284850a261ffc4eb93fd142d006e8108a4902de4084524816d02e6292c0bc8a130036274c06a8497072a45dc7e68a4081ab006c4e9817314964084524816d0c3605c4a15884b10660e3c15c93a502ee098a00dc17302f2284c52580d502da186c00d849702e23424a15401b872a0ac400d4179a0421cac524417783ee4da45214173a04233c452440d5a042292431d80d482e3166c2d09189148505b60b68465204105b62328a4902da05be00e8a4682db119452487c108c205b40e590350ab233d4520416d88ca03566788a4a80c3428c31d8061206e05745268733083e32f2059d189150902468c48a30811b166c4cb4063803233cc52d40498c92125a00cc06114aa279c52c806114aa)) (q (ReplayFast.packedGroup 6 0x2746ab863b016a1ae41938d870dae0374901805914460e7c001833500520ce404e8d57016a1ae4193802500e629f4319915d0166125c1ca800b081e423a039c5ab0f320bc4731402581ba480c02c8a23073e000c19a8029067202746ab832721565104012807324fa1d142d5834f1d29016606e9203073e000c19a8029067202746ab80b50d720c9c0e3810501c242ac074802500e6016204ec39f00020554079862f01d609ec04e812d0b8619443298941092e436c2bc41058dae03749018335016a0e7c001836f03c21ae40148327038e03840748105081e26a402cc05924f9041605a836f03c233b4178879924fa0f2c4d440e98c76361a06ec0e90052000419c8369066a02d407781051eba3d2406e8f4d03ae066424b8e3b051e0bc4701410580060ce419a92031eba03740eb8e5305e23b02080c2a3070e125a07fc027016903f66d882ef1ba103ae1cf819127fe03f499040e9873e000a021c24104fe17ec02140e7945628e451384791465037e66490ed150d03767ca90ab01fe0d8200ac029004e03741ce910f01ce50ec06f801505922a0c0a980d11a49039e128824881bf0b1c71b40dd802a00a4163821902a601d490c84fd19b500560148487005224dc06e802706fe516c00a40dd8052154c68240d789f613dc03a401f803e009437a829081a704bc8778026819b1bd47ea40c985c6125a063d3e7003102d650080b513f6006c5048519018d02d605a89f901921cac50640b5919227ec00980d3141a0334504861b1402107405a8a0f0c761c5c00e8f71206a00c44e68a050476254424d89ff08c214a2069c519140103364f38a0d0193280428c89fa818f279c50640b5816a16444fe40b58c9e282421c801b13f5029e51b801b1511028e366802680cf0e4c033403d807a028c05385d10ef203ea053c03d20ed028e19e86e90ba63532045c33d010500e61c88038810f1b3c063407380fa01ca042c53105d1020e1d38029075100b6377802c80ef025c06b40558d8a037a01ec33d0dd20462014c029074600f48c5819f037d00f60148cf10742021c3f58003074603bc8c591070586067c600402981160e8400183a3055a071401480270da601dc18d92d521de472c10281f70d461bcc0c2894105820ae414f82a1014e0d1401e8055010628742d093691066212c43f856b27ce187430c8ac481070dd41b88ac515b64f9c7fb936880ef1b4c1d083a32466439c86790c905b2251c182817d020240ca014c08b0742000c1d1828d1abe0c6c04280291f0600743978729224a020c6c1830d04ea228454f82851a9201dc6648ecf1c5609846f64085a4663d340a8402981160a3407d83a30636072c00983a10006028c05a82c70192337c6ab802904161bcc18f8085199603340478062819b13ac8a2927d0b7a01ca014cd570636357c01480211af6081c0ea81951996018c2759145198649f2064c1e3048902d614683a101d203bc0f282cc8147022c1d1831b03ee0e8400182ad05820ae46a48d6101de4f4c1438d5b21de472c36e806327ce011c440846d106a4da451a408b8396028c0098197033e0e84001808b016a3a4c78e834f0c15031e1e580e7276902d61d081971e91022e0518197033e0e8c1d080b501163e0c06382b91fd602f2063c0b507460e840458f83018e08ac18680570105031e05180b5032e067c1d180bc818b3d9c54740bd9d263984782804f1d9902d61d0819d02961b4c88083910bee17fc10280a787423e0c1158fa10556020a045cb950115028e1d08003032e067c0c08e92811f124c27b83df133d022e7c1839105b5021e7e3819b22610216170869d0d4a02f4385408387424484394817c80ef3e0c14d40738d9e0f2c95a930480db09a44bd406781de000a02bc6950c0501569d68ab306ea2b82020cb3b153d00f601e837506e22b7201ecaad06fa2f3a01bc41912e900d67d389f48047084c0e982eb06ce12d2001c0030046445401340238006394401b89c51ce9003652c85152941000e006800300da3a22001c0371cea03dc00680031e1a03ac0118035082a04c408e4035801a000c78680eb006e39d478792531e263c2c2a58409088e120a011c7850f8e008c787800d00063c34075814f082a01a410680371cea04c401e91730dee019c1988ef880471dfc01b8e750272008c70d80551e120ff43c3880d0fba03dc0018f0d006a105c2048f151e1612ec09485510b3e13c201ac0371cea04e40118e1b00aa3c241fe8073006a1e0c00680031e1a03ac0a7804100d2015c106883c80e7000c786800d0a963c4a02bc057236a377a02bc17b1e2501560018f0d001a103c789854b25c9008e01b8e7501ee00340018f0d01d6053c043805500ae031c0658ddf1dca023c03b8f09081e458c034913d00e6008c08383cc80ef000c786800d029e023c78a87850f8e1dfc01b8e7501063b540428f0b081201dc95e8ef8810b16140944083801a000c78680eb029e00dc73a80411ada2f2c11284091e160ecc09487470b06074410582a107cd015604380371cea04e43c1876d0efe03dc00680031e1a03ac0a780411b4a0a1402a8ee5011e3c548998ebd045601a420784091e123c2c01a83b30252042c3a385831daa07441054055806e39d409c876d001a000c78680eb029e01049238ed500be3c54202821f226649943cf8ebd1e12) (ReplayFast.packedGroup 6 0x43c05a402392fe168430c863b0dae1ad43f1883310524da49af945d08ce4d8410983f7028a0c9c0888119093e0764019836906de008c06c80b5262a250c16b888b214a22c208cc6b510524d84193883326d207dc2d0834b0c761c5c18d812f00c612e41a6823682231ad44149361064e20cc9b481f70b4218641a586d70c761c5c6a18acb069a0c6c25c812f0031043e1b4801682170d4443e836f0bda40fc2f040f593ae02e428c89d080fb00941d2406b80d633cc129807d01ea041c0da8002820f14ec123809e80fb01ac084802680d701f431f8cf3020e02f42ec8a21044e11d4035803102130cd41bf808280d702f430e806a820f33cc547407d80fa125c28e8b1c820b109c52b410194c6023428c8a3281ff147c7af89d081f714545314069845609ac0f6824f00e5019e20c815900d100260048066814f002405340f580120d12077c00901dd03ce004828681d70024a1240e980122ca204fc009013d038e0048d5681bb00246ad40d5801235ba069c00919b503360048cca819700249f140c58012230205ec009151902ee0048a66817300244f140b380122962051c009144502760048a8481230024524408f801228da046c0091511022600488c4810f0024548407d80122cc203dc009192101ce004839280c3002460b405f801229f202cc50109fa01e2006c00904aa0032028c16903e1007600e8a86808b123c36d855d0d26100a01ac7171e7e17a43ad40338c7610fc333401d803628d200bc3350105003e31f82b280131b34013801d092e003c00480170dae00cca1d80b5006a2744395818b142100d61368033801e00cc7b889d08067003c5198009006616ac517801d092e005c3958a11072a4f0ca1a89fa8067002400b800f1466007424b86d71ee22744158861d1a860e543958a10803b003c00b8009003a27441c78635274a0ae409f8263014228c451381f714661684a4087fe803b005c0078009006602d435c801d002600d4316940f0582208c2cd8a310c8202dc0e48005075a00de1938b74806b003c0048033016a005c35c801d00261b5c519863b0c3a00d49f5887f1a12473a01ac59b0b420242019d43b071a002400b800f1466047c7c18a2e803b1b3400480b500661ae400781cb14663dc481a8009002e1b5c00e8d290c764fac04681cc806718b4089400f8d9640d401a872b2242219400b800f00120c0c5228a79143e11544ef841b006500d6366872b006e02d401a80130a26002435c80170dae298c50b921906d21eb424b80b9281e025c530859b016e293201bc009002e00d40098d07006a004c2898a5e806b02ec0e5852f0aa500ce11d855b0dae1c5c7a34017a06a1cac0518cf1144a002436680b50066007400b8f7113c9005e53f80c505a20dac4128017127e0bdc3fa80f5065604443b987d5073500ce3658865014633c4545401785a22adc11d836b2791002e002816680130074005800910e2203a005c01d0012203c290801d001207cc40740098d9a009c8f28369003a279c54390350d9a1cac365912119e228d4547863b14ca107406a40058012020c00b800900061bb4002945b004e089c7b0800a800b091c01b80170012000c01480010dda12dc01281c7020200d412c8051033600149588081008a3b047338e031d0a059414780cb00661e3a002c25d213e36cc91c800505ce45ac6d8405180020404251909f008b516c91c4037838a00dc03e81a1004a071c37a80888017332c0059424806f071c070403593ca002c4f04017811600261cf89690396336c00480fb008a068402f839f004a00a40e281c7071a0e3c0809239002e023c16a401780b2014400b849309ee00d403d40179fca1b242de857a801301140d0853300be00240e381c5005201f40e5810112ea120c33f400980fa01140d085330396017c009839f004a00a40e281c70b6600240808975002e298c28a8a88802f12dc68889bb006a33b2004c0450a6600241cf8025038a1b2c2498621006a08042168fb30e2500260e5805f0026002400b80450a660e7c01481c5038e188401b91530cfd01160e28025073e01841c6838f01fe188401a9239008901861cf802506ba072c02f84b7005207140e3800128b6089c1548621006a033407f8393006e102c48681330ea208040f3849700c20a3c03989bb054a39ca039cdf11cc61e8c33f80de80c339dc4df8e5280bf0e7c06940598546017c4e04025833a00a4030819f00b20094039819700023b6c7148e931d9a032c6d2876f042d01ce0ce802900c20a8c02c819f004a125c013833500e60c04041407380c2067401482a3033e01640128497004e065c4c88149222a0e34749815f02e5017e02f8ccc80c301840a5802700e60e7c02c819d032e067c01480011c5202f491c827704a61da46f54061833e366c039839f032e067c02c819d00520b9c0008e29051e0c5c7828e291d26032c6d2876b0f863e5c0a2813d1e76018473040738626020a02cc19f1e3901060f4808700d100e6041810f1a0900962818e070516383a010c23504c9002e005839f2432002c0148335016a1ae41cf8f8300020c9c19c80250c76008401c913d04b6073c2d58b7480731c7431a803925de038c2114021873e3e0c0fa891300720084959402580160cd41cf80030e563d84020400b867203ec06e9203073e000c19a80290672))) (q (q (ReplayFast.packedGroup 6 0x47840728f490006057400e84a502e2029c42680b506f203d200ec89d01ce072200bc009002a020c0038029002e004c2ac80ed290e443489f82f92035005e29d8d04801300540418029001600cc00980030012016c086895c801300b40048496802b020c01482bf0572005401582e521524c5c24a90ab0d3a406c25780aa802b000ca3480ee80130e54a3480ea800f0b1c164802900120e7406981150ab219cc33780ad002a154c00381a502b5001e2ac8553022e01cc1ad82d30046001ca2840158012034c1648029022a156405684770cde19cc16382c1002a045c0a380730e4202540d5401585820054014800901a604542ac866f059202b42a98675073a056c2569197203606b42c980170016093c7f14017824e056a004c049008a005c014804d003a01d4092948b01260d8c1638008803b012416080450596013406b8493096e005c16380150052502402780252916024c0618363010210b43d1801d01b6424c64d806502ca03dc3c687810241013e0978044809b0124022802904dd012602480290752011400b80d7058e3e54004802b076e12b2024c04500520ea406b8493002e3e540f54045859600a40228d050ab2020c23e80e0808b0054005802907520b241658067021a0e247ae4043809e3a62002c005001500fe29d845e804b14ac0d74023888a0ee404c401f813e03d2005c00b00c5007606a8002801f002ca2d8062801733cc02286df007e00b4005803d067a003c00e82cf05ae02d41b79167092e0ae4a0e909106060dbc35e80130a2a51ec30c8a62803b002c01f802d003a0e549668497004a0ae483b401d801e002c374833d0dbe00fc01687370216220405a8fbb07160cdc0fb92d5004a0e9415c80490039003e005803f005a003c05a86e9067a1b7c00f91610636015c16f811b0246052c0128023092e0e543d68369074a01b4161805100f1008e01e808d0c7650749d28091013a24641e9859b0312130a00fc0b505a21b7c0fb808b06d2459c0118496803b0ab415c9459092d003e00e803e801700fc00e801f0dbe00b40058497072a19247f3887d0f9a00fc05a87ad22260da4066800f011a0b1c95f401f8dbe00b40058497072a19247f3887d0f9a00fc00980430c5e0b1c02680b52226007a026c38b21960cd403e838480871b7c0058497007e007401680b50f5a038c00780cc803b0e2c00b400b807e002c00e80b50716028200ec04300160074009803f005a50749d28515147a1af428a836f0ca6090436f90a31a0222042f284bf14c1010e01f800b282607dc011d41d01224e942c5809c80170074009803f005a50741818ff110fa1d2c01180b500864e940054043a59603ea011c03f0572519a005c08d001602f200ec03f005a5074021830303960ae4053801d072e4e9494e802306d233ec07140438c5e044a01fc05d007e013401680430bb2125c16080d300120cd4848404380a600fe02e80d3007e0d7c048403f817200b4069804d00ba023c314823b0e36191c851803f083622042308043107d017602e808f00ba023406e802d01a6013407a823b003602ec8f3852f1b2d017607a8101009a00b42ec84970dbe18ec02e862706e608ec38d87332436220443e86850d0e1f3441f83570a1e28aa02ec0d30396006c060852f283206cc038810300ed014e4e8851913ad0136679804594d2021c28c8a38807f191c36f802d0e3602e4047823b007e18a420d88810fda4d149ae843d0ab602741e7805f0c9a1bcca004043a6ba156c04e89cb00bd00fe01693af092e5054a03833500e500de009801f803e02ea019c4f503f500b602e80a2803305bc51c400f801e0dbc02e400f81460b9c0778019013a1bdc1b482d1005a4e9424b8087211621f43e68359110220e431d8661011e03a400780a70872023c7dd80a3092e0e5411e8089018a02ec0b18161123e00cc0b68cf68067195c37980b1052e0a6415681f7236a45f405f82790b3215dc03784511a7900b605d94530026007e289808e80330b9c07783690b06168400c800b019600b419382eb05da007c15c8043236a197200fc0bb28a6004c05182d10e36160c35c801f0b2204bc0488045016500b62c180190016032c35c936110ce20e42d0945300262584047401986de0064a29844c803f3004016831b026608a472140198d72032c00c8369064e020a00cc5a122b9002e04e80190016028c00f82270165007e00580a30b4218ec48c80b70122004c29780bb1fe2014c44082cf106a20e488683af019202e200cc6b9016a516c059808f0032264407880ba80331ae405a86b700be0274900945b0166023c05c80dd0aba028c11d91e70175002e074834b0b42007c00980b70032055c048812f000a025c299800b28ea125c095839509d2013200fc03301ba185c02f9201016a0b4400f83690b420d2c31d8717006e125c845839510fe1d5c80284b9064e07dc3108018806f072c15c80370749007e29d85a106961b5c019861701ba017c90080b50f5a125c0e5941d0122246400c812f01f213d400f803e80670d2c0e5897f0b421b5c31d883310524da49af81f7079e1b44031886901221ccc29780af1101008e1a586d70cc2186435a802300660364392886d1e7e1fe424b8d011486025c06340d986961bdc1b4836f01e602d490082d701be25dc53b40338c321ad443992cb0e4a) (ReplayFast.packedGroup 5 0xec1048a42801f009c0059203000221f43a5800f016a0cd400b400f804e002c901800901fe004a004c009004e002c90180f480130004013800b00560c9c001805306d2007c0e59111004a0c94313805510e621b44148f3f0012293453290a3001e1bfa004c0010006009c005805306d2072c8888627003e01544368f3f10e620a40158327004a0c949d88011020a28ec00486fe80233cfc013800b0006123c2f58ff1006a057432482cf0149003e51e800989d2013a001c001007e0062000c0d319e6000400180270016007c901800f001214bc00880010aa64e6c274837f016a0e741b482ad00be03746798475092e18fc29d834b00a2017478e8eab1e0a37ac0de8329065600bc3c887970faa0e6402387410501000600f80110001003e00f80110052000600092bf06d2009c005920301ba33cc24b805f00b60082004c0270016072c00a80270016072c00f9203003614ec05a80090022003c1ce801d00ae01a4020814b202a06a40548061009a3a0c74f80431c7901360de8d1d0f264134026406181fa3772026d2c70ebe37da020c1cb00ae14ec013800b2406003c0d5804106350076013800b2406017c05a801b0a763aac6e18f05029640541958e61015200746f54011804e002c0e5853b06960a140268f1d1d5600440de401f804e01fc005400f892e009c67980010562007a004c009257d00160078004804f089c013405f80d62782026c00b206e14bc679815d0099017606e8a690176299423589d680b70ac49db89e480af015c2ac945309ea016c297800102ba0134003405b80ae514c0ae81a70a5e01340059203055a00ac2ac802d04ce008a02bc15d009614ec042852f0a56013402c40318062015a02cc0310066015e070802a80ab00943924053800e4afa028c1050166468c52d404d803601340e44027a8b600160138005001614ac0694005804e002c002812f035e51d409584f501a5008624b82b10171005e0108016809f115c00b404d8cc2039a01ec03d002d001e003801680930cfc00b40458136005a020c661114100fe3278016805700ac00b403988ee005a019c47f002d00c623e8016805b19fc00b40258d6a1af4018402186fe0b648648007004a19ec0109233060e0e94182814f038e01040f7400d8a760032015c007212100961bf8038804708d4033401d819e217200bc01d002e1474080401586fe0cd400a401d8046298c084803f0039008e0138a62803b31dc00b851f17e9005e046807b0a36018200ac3a5001333cc001c0091ff2001c0018083002e056400480150f620154113850a8007020c00b815904620344004802b002a001c014803300b2)) (q (ReplayFast.packedGroup 2 0x1ae4004808710c602cc0158327064a001c2cd800f006601242ac8ff309d2057438090ad2455003e00581cb000200ac01180310ab10036000800b0056072c003852f0072013c02280230059002e00180368013000401f4003804e0024009800d004e002c00080070006003c7f89039214618dc32484971fbe) (ReplayFast.packedGroup 1 0x2034c001918b020d000e02580d280030014000800b000e000c02c802c8007000c00580bb001a024420f8001007a02f40e59111016a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28068 : (runProg 6 (evenMask 217) (s28068,get4 s28068 0) p28068).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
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
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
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
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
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
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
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
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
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
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h46 h47 h64 h78 h79 h91 h95 h96 h102 h106 h109 h128
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28068 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3722,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z952 91),(R (R Z4791 u78 78) u109 109),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u4 Z1836 4),(R Z5690 u102 102),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2742 117),Z6957,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z175,Z3884,Z175,Z175⟩,⟨Z1127,(R Z4894 u78 78),Z1127,Z1127⟩,⟨(R Z2077 u102 102),(R Z5824 u109 109),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R Z2911 u128 128),Z7297,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4246,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1331,(R Z5251 u102 102),Z1331,Z1331⟩,⟨(R u106 Z2281 106),Z6146,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3076,(R (R Z7722 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R u46 Z662 46),Z4615,(R u46 Z662 46),(R u46 Z662 46)⟩,⟨(R u96 Z1528 96),Z5412,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2611,(R (R Z6650 u64 64) u128 128),Z2611,Z2611⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3760,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z990 4),(R Z4823 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1888 53),Z5718,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2759 53),(R (R Z7015 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z248,(R Z4008 u78 78),Z248,Z248⟩,⟨Z1162,Z5085,Z1162,Z1162⟩,⟨(R u106 Z2171 106),Z5843,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2936 121),(R (R Z7452 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z4374 u102 102),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R u91 Z1391 91),(R Z5291 u109 109),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u46 Z2363 46),Z6250,(R u46 Z2363 46),(R u46 Z2363 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7801,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z740 79),Z4670,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u96 Z1646 96),(R Z5534 u109 109),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2671,Z6719,Z2671,Z2671⟩,Z3498⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3806,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1053 117),(R Z4853 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z2001 u47 47),Z5748,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2817 53),(R Z7086 u95 95),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u79 Z327 79),(R Z4041 u78 78),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u96 Z1217 96),(R Z5157 u109 109),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2212 u47 47),Z5872,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2973 121),(R (R (R Z7538 u64 64) u95 95) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4418,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1431 96),Z5339,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u46 Z2469 46),Z6377,(R u46 Z2469 46),(R u46 Z2469 46)⟩,(R (R Z3260 u95 95) u128 128)⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4722,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R Z1734 u42 42),(R Z5565 u109 109),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2697,Z6783,Z2697,Z2697⟩,Z3582⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3859,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1093,(R (R Z4878 u78 78) u109 109),Z1093,Z1093⟩,⟨Z2030,Z5801,Z2030,Z2030⟩,⟨Z2859,(R (R (R Z7171 u47 47) u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z367 68),Z4182,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5192,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2238,Z6034,Z2238,Z2238⟩,⟨(R u57 Z3013 57),Z7644,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z618,Z4542,Z618,Z618⟩,⟨(R Z1496 u95 95),Z5388,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6514,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3375⟩,⟨⟨Z887,(R Z4765 u78 78),Z887,Z887⟩,⟨Z1802,(R Z5661 u102 102),Z1802,Z1802⟩,⟨(R u53 Z2721 53),(R (R (R Z6855 u64 64) u95 95) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3729,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u91 Z961 91),(R Z4795 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1851 68),(R Z5694 u102 102),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2747 117),Z6969,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3967,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1132,(R Z4899 u78 78),Z1132,Z1132⟩,⟨Z2081,(R Z5829 u109 109),Z2081,Z2081⟩,⟨(R u57 Z2920 57),(R (R Z7361 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4270,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1338,Z5267,Z1338,Z1338⟩,⟨Z2287,Z6178,Z2287,Z2287⟩,⟨(R Z3099 u128 128),(R (R Z7747 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z666,(R Z4628 u109 109),Z666,Z666⟩,⟨Z1535,Z5417,Z1535,Z1535⟩,⟨Z2635,Z6666,Z2635,Z2635⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3778,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1006 68),(R (R Z4840 u78 78) u102 102),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5726 u109 109),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u53 Z2763 53),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4018 u78 78) u109 109),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1180 u95 95),(R Z5107 u109 109),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u106 Z2182 106),Z5852,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2941 121),(R (R Z7478 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z4390 u109 109),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨Z1409,Z5303,Z1409,Z1409⟩,⟨Z2432,Z6274,Z2432,Z2432⟩,⟨(R Z3206 u128 128),(R (R (R Z7816 u47 47) u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u79 Z749 79),Z4683,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5540,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2675,Z6736,Z2675,Z2675⟩,Z3527⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3827,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1062 117),(R Z4857 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2009,Z5752,Z2009,Z2009⟩,⟨(R u53 Z2821 53),(R Z7119 u95 95),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4046 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1226 96),(R Z5165 u109 109),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2219,Z5970,Z2219,Z2219⟩,⟨(R u121 Z2977 121),Z7555,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4486 u102 102),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1439 96),(R Z5359 u102 102),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2487,(R Z6390 u47 47),Z2487,Z2487⟩,Z3323⟩,⟨⟨(R u79 Z793 79),Z4730,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u106 Z1746 106),Z5571,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2703,Z6798,Z2703,Z2703⟩,Z3587⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3866,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1103,(R (R Z4882 u78 78) u109 109),Z1103,Z1103⟩,⟨Z2038,Z5812,Z2038,Z2038⟩,⟨(R Z2881 u64 64),Z7227,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z377 68),Z4198,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1290,Z5205,Z1290,Z1290⟩,⟨Z2242,Z6054,Z2242,Z2242⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7666 u64 64) u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u79 Z637 79),Z4550,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1500,(R Z5392 u109 109),Z1500,Z1500⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6565 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3384⟩,⟨⟨Z905,(R Z4770 u78 78),Z905,Z905⟩,⟨Z1813,(R Z5676 u102 102),Z1813,Z1813⟩,⟨(R u53 Z2726 53),(R (R Z6873 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z976 4),(R (R Z4814 u78 78) u102 102),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1859 68),(R Z5699 u102 102),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2751 117),Z6980,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z3982 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1143,(R Z4903 u78 78),Z1143,Z1143⟩,⟨(R Z2105 u42 42),(R Z5833 u109 109),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u57 Z2928 57),(R (R Z7391 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z462 u42 42),Z4290,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u91 Z1370 91),Z5282,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2321 u47 47),Z6214,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R Z3103 u128 128),(R Z7766 u47 47),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u46 Z670 46),(R Z4639 u109 109),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1544,(R Z5525 u102 102),Z1544,Z1544⟩,⟨Z2659,Z6682,Z2659,Z2659⟩,Z3469⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3786,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z4844 u78 78) u102 102),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1937,(R Z5730 u109 109),Z1937,Z1937⟩,⟨(R u117 Z2784 117),Z7058,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z281,(R Z4025 u78 78),Z281,Z281⟩,⟨Z1186,Z5113,Z1186,Z1186⟩,⟨(R u106 Z2186 106),Z5860,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2945 121),Z7502,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z546,Z4400,Z546,Z546⟩,⟨(R (R Z1419 u27 27) u32 32),Z5310,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u79 Z2437 79),Z6326,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3211,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),Z4694,(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨Z1659,Z5556,Z1659,Z1659⟩,⟨Z2681,(R (R Z6747 u64 64) u128 128),Z2681,Z2681⟩,Z3534⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3832,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1069 117),(R Z4870 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2021,(R Z5792 u109 109),Z2021,Z2021⟩,⟨(R u117 Z2835 117),(R (R Z7136 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4134,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1242 57),(R Z5169 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2223,Z5986,Z2223,Z2223⟩,⟨(R u121 Z2981 121),(R Z7575 u47 47),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4502 u102 102),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1469,(R Z5365 u109 109),Z1469,Z1469⟩,⟨(R Z2502 u110 110),Z6426,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3351⟩,⟨⟨Z811,(R (R Z4756 u78 78) u102 102),Z811,Z811⟩,⟨Z1773,Z5584,Z1773,Z1773⟩,⟨Z2709,(R (R Z6805 u64 64) u128 128),Z2709,Z2709⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3875,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1116,(R Z4886 u78 78),Z1116,Z1116⟩,⟨Z2052,Z5816,Z2052,Z2052⟩,⟨Z2897,Z7246,Z2897,Z2897⟩⟩,⟨⟨Z387,(R Z4224 u109 109),Z387,Z387⟩,⟨Z1305,Z5226,Z1305,Z1305⟩,⟨(R Z2266 u42 42),Z6082,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z3039 121),(R (R Z7681 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z654,Z4594,Z654,Z654⟩,⟨Z1508,(R Z5396 u109 109),Z1508,Z1508⟩,⟨Z2582,(R (R (R Z6597 u64 64) u95 95) u128 128),Z2582,Z2582⟩,Z3390⟩,⟨⟨Z914,(R Z4778 u78 78),Z914,Z914⟩,⟨Z1818,(R (R Z5680 u102 102) u109 109),Z1818,Z1818⟩,⟨(R u53 Z2732 53),(R (R Z6900 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3741,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z984 4),(R Z4819 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1864 68),(R Z5704 u102 102),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2755 53),Z6999,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z3994 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1155,Z5079,Z1155,Z1155⟩,⟨(R u121 Z2123 121),(R Z5837 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2932 121),(R (R Z7410 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4302,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1387 91),(R Z5286 u109 109),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u46 Z2356 46),Z6234,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R (R Z7786 u64 64) u95 95) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z733 79),Z4650,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R (R (R Z1576 u15 15) u27 27) u32 32),(R Z5529 u102 102),(R (R (R Z1576 u15 15) u27 27) u32 32),(R (R (R Z1576 u15 15) u27 27) u32 32)⟩,⟨Z2665,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2665,Z2665⟩,Z3475⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3800,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z4848 u78 78) u102 102),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1977,Z5736,Z1977,Z1977⟩,⟨(R u53 Z2807 53),Z7072,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4034 u78 78),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u96 Z1210 96),(R Z5132 u102 102),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2191,Z5868,Z2191,Z2191⟩,⟨(R u57 Z2950 57),(R (R Z7521 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4411,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5333,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R Z2448 u109 109),Z6350,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7842 u64 64) u128 128),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4713,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u65 Z1692 65),(R Z5561 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2693,Z6769,Z2693,Z2693⟩,Z3566⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3839,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1087,(R Z4874 u78 78),Z1087,Z1087⟩,⟨Z2026,Z5796,Z2026,Z2026⟩,⟨(R u117 Z2845 117),(R Z7160 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4166,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1268 121),Z5176,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2233,Z6006,Z2233,Z2233⟩,⟨(R u57 Z3001 57),(R (R (R Z7604 u64 64) u95 95) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4526,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1473,(R Z5382 u109 109),Z1473,Z1473⟩,⟨(R (R Z2506 u110 110) u128 128),Z6486,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3357⟩,⟨⟨(R u65 Z849 65),(R Z4761 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1789,(R Z5657 u102 102),Z1789,Z1789⟩,⟨Z2715,(R (R Z6828 u64 64) u128 128),Z2715,Z2715⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3880,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1123,(R Z4890 u78 78),Z1123,Z1123⟩,⟨Z2065,(R Z5820 u109 109),Z2065,Z2065⟩,⟨(R Z2907 u128 128),(R (R Z7282 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u1 Z405 1),Z4234,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1317,Z5234,Z1317,Z1317⟩,⟨(R u106 Z2271 106),(R (R Z6098 u64 64) u128 128),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3072,(R (R Z7696 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨Z658,Z4606,Z658,Z658⟩,⟨Z1518,Z5405,Z1518,Z1518⟩,⟨Z2607,Z6630,Z2607,Z2607⟩,Z3418⟩,⟨⟨(R Z938 u27 27),(R Z4785 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1828 4),(R (R Z5685 u102 102) u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2738 117),Z6934,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3725,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z954 91),(R Z4792 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u4 Z1837 4),(R Z5691 u102 102),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2743 117),(R (R Z6958 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3885,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1128,(R Z4895 u78 78),Z1128,Z1128⟩,⟨(R Z2078 u102 102),(R Z5826 u109 109),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z2914 57),(R (R Z7306 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4250,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1335,(R Z5255 u102 102),Z1335,Z1335⟩,⟨(R u106 Z2282 106),Z6150,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3088,(R Z7730 u47 47),Z3088,Z3088⟩⟩,⟨⟨Z663,Z4618,Z663,Z663⟩,⟨(R u96 Z1530 96),Z5413,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2613,Z6654,Z2613,Z2613⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z999 68),(R Z4824 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1891 53),Z5722,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2760 53),(R (R Z7021 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z249,(R Z4013 u78 78),Z249,Z249⟩,⟨(R Z1176 u95 95),Z5086,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u106 Z2176 106),Z5845,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2937 121),(R Z7455 u95 95),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z4376 u102 102),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R (R u91 Z1392 91) u95 95),Z5294,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨(R u46 Z2364 46),Z6254,(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨Z3158,(R Z7805 u47 47),Z3158,Z3158⟩⟩,⟨⟨(R u79 Z742 79),Z4674,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u96 Z1649 96),Z5535,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2672,(R (R Z6730 u64 64) u128 128),Z2672,Z2672⟩,Z3500⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3808,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1056 117),(R Z4854 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2003 u47 47),Z5749,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2818 53),Z7093,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z330,(R Z4042 u78 78),Z330,Z330⟩,⟨(R u96 Z1219 96),Z5158,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2214 u47 47),Z5954,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z2974 121),Z7540,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4470 u102 102),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1432 96),(R Z5354 u102 102),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2472,Z6378,Z2472,Z2472⟩,(R (R Z3261 u95 95) u128 128)⟩,⟨⟨(R Z784 u32 32),Z4726,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1735,Z5566,Z1735,Z1735⟩,⟨Z2698,(R Z6790 u47 47),Z2698,Z2698⟩,Z3583⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3860,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1098,(R (R Z4879 u78 78) u109 109),Z1098,Z1098⟩,⟨Z2032,Z5806,Z2032,Z2032⟩,⟨Z2871,(R (R Z7172 u64 64) u128 128),Z2871,Z2871⟩⟩,⟨⟨(R u68 Z371 68),Z4186,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1279 121),Z5199,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2239,Z6038,Z2239,Z2239⟩,⟨(R u121 Z3026 121),Z7650,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z619,Z4545,Z619,Z619⟩,⟨(R Z1497 u95 95),Z5389,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6526,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3376⟩,⟨⟨Z895,(R Z4766 u78 78),Z895,Z895⟩,⟨Z1803,(R Z5662 u102 102),Z1803,Z1803⟩,⟨(R u53 Z2722 53),(R Z6860 u47 47),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3730,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z966,(R Z4796 u78 78),Z966,Z966⟩,⟨(R u68 Z1853 68),(R Z5695 u102 102),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2748 117),(R (R Z6970 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z3977 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1134,(R Z4900 u78 78),Z1134,Z1134⟩,⟨(R Z2082 u102 102),(R Z5830 u109 109),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u57 Z2921 57),(R (R (R Z7369 u64 64) u95 95) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4278,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1339,(R Z5277 u109 109),Z1339,Z1339⟩,⟨Z2293,Z6182,Z2293,Z2293⟩,⟨(R Z3100 u128 128),(R (R Z7753 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u46 Z667 46),(R Z4630 u109 109),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u96 Z1537 96),(R Z5521 u102 102),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2639,(R (R Z6669 u64 64) u128 128),Z2639,Z2639⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3780,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1008 68),(R (R (R Z4841 u78 78) u102 102) u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u46 Z1929 46),(R Z5727 u109 109),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u117 Z2780 117),(R (R Z7036 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R (R Z4020 u78 78) u109 109),(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨(R Z1181 u95 95),Z5108,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R (R u106 Z2183 106) u110 110),Z5854,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u121 Z2942 121),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4392 u109 109),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1410,Z5305,Z1410,Z1410⟩,⟨(R u79 Z2434 79),(R Z6282 u47 47),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R (R Z3207 u110 110) u128 128),(R (R Z7817 u64 64) u128 128),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z4686,(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z5541,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2677,Z6738,Z2677,Z2677⟩,Z3528⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3828,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1064 117),(R Z4858 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2010,(R Z5789 u109 109),Z2010,Z2010⟩,⟨(R u53 Z2822 53),(R (R Z7127 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4048 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1228 96),(R Z5166 u109 109),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2220,Z5974,Z2220,Z2220⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7556 u64 64) u128 128),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4490 u102 102),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1447,(R Z5360 u102 102),Z1447,Z1447⟩,⟨Z2489,Z6394,Z2489,Z2489⟩,Z3331⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4751 u78 78),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u106 Z1752 106),Z5572,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2704,Z6800,Z2704,Z2704⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3868,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1113,(R Z4883 u78 78),Z1113,Z1113⟩,⟨Z2040,Z5813,Z2040,Z2040⟩,⟨Z2882,Z7232,Z2882,Z2882⟩⟩,⟨⟨(R u68 Z378 68),(R Z4206 u102 102),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1299,Z5206,Z1299,Z1299⟩,⟨Z2248,Z6074,Z2248,Z2248⟩,⟨(R u121 Z3036 121),(R (R Z7672 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 Z639 79),Z4551,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1505,(R Z5393 u109 109),Z1505,Z1505⟩,⟨Z2560,(R (R Z6567 u64 64) u128 128),Z2560,Z2560⟩,Z3385⟩,⟨⟨Z908,(R (R Z4772 u78 78) u102 102),Z908,Z908⟩,⟨Z1814,(R Z5677 u102 102),Z1814,Z1814⟩,⟨(R u53 Z2728 53),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z978 4),(R Z4815 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1860 68),(R Z5700 u102 102),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2752 117),(R (R Z6981 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z3984 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1146,Z5064,Z1146,Z1146⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5834 u109 109),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2929 57),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4291,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u91 Z1375 91),Z5283,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u46 Z2350 46),(R Z6222 u47 47),(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R Z3104 u128 128),(R (R (R Z7767 u47 47) u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u46 Z671 46),(R Z4642 u109 109),(R u46 Z671 46),(R u46 Z671 46)⟩,⟨(R Z1551 u78 78),(R Z5526 u102 102),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2660,(R (R Z6686 u64 64) u128 128),Z2660,Z2660⟩,Z3470⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3787,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z4845 u78 78) u102 102),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u46 Z1939 46),(R Z5731 u109 109),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2786 117),(R Z7065 u47 47),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4026 u78 78),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1192,Z5114,Z1192,Z1192⟩,⟨(R (R u106 Z2187 106) u110 110),Z5862,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z2946,Z7510,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z548 4),Z4402,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1420 u32 32),Z5312,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u79 Z2445 79),Z6330,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7834 u47 47),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),Z4698,(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨(R u1 Z1663 1),Z5558,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2683,(R (R Z6763 u64 64) u128 128),Z2683,Z2683⟩,Z3540⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3833,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1076,(R Z4871 u78 78),Z1076,Z1076⟩,⟨Z2022,(R Z5793 u109 109),Z2022,Z2022⟩,⟨(R u117 Z2836 117),(R (R (R Z7144 u64 64) u95 95) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4142 u102 102),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1244 57),(R Z5170 u109 109),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2224,Z5990,Z2224,Z2224⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z7577 u64 64) u128 128),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4506 u102 102),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1470,Z5366,Z1470,Z1470⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z6438 u47 47),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3352⟩,⟨⟨(R u1 Z814 1),(R Z4757 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1782,Z5586,Z1782,Z1782⟩,⟨Z2710,Z6819,Z2710,Z2710⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3876,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1117,(R Z4887 u78 78),Z1117,Z1117⟩,⟨Z2056,(R Z5817 u109 109),Z2056,Z2056⟩,⟨Z2901,(R (R Z7247 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u1 Z389 1),Z4226,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1309,(R Z5227 u109 109),Z1309,Z1309⟩,⟨(R Z2268 u42 42),(R Z6090 u47 47),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z655,Z4595,Z655,Z655⟩,⟨Z1509,Z5399,Z1509,Z1509⟩,⟨Z2585,Z6606,Z2585,Z2585⟩,Z3412⟩,⟨⟨Z915,(R Z4780 u78 78),Z915,Z915⟩,⟨(R u4 Z1822 4),(R (R Z5681 u102 102) u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2735 53),Z6910,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3742,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z986 4),(R Z4820 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1874 53),(R Z5705 u102 102),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2756 53),(R (R Z7000 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z225,(R Z3996 u78 78),Z225,Z225⟩,⟨Z1156,(R Z5080 u109 109),Z1156,Z1156⟩,⟨(R u121 Z2125 121),Z5838,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2933 121),Z7428,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z493,Z4303,Z493,Z493⟩,⟨(R (R u91 Z1388 91) u95 95),(R Z5288 u109 109),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨(R u46 Z2357 46),Z6238,(R u46 Z2357 46),(R u46 Z2357 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R (R Z7790 u64 64) u95 95) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z735 79),Z4654,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),(R Z5530 u102 102),(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨Z2666,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2666,Z2666⟩,Z3488⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3801,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4850 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1984,Z5737,Z1984,Z1984⟩,⟨(R u53 Z2808 53),(R Z7079 u47 47),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u79 Z316 79),(R Z4036 u78 78),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1212,(R Z5136 u102 102),Z1212,Z1212⟩,⟨Z2198,Z5869,Z2198,Z2198⟩,⟨(R u57 Z2951 57),(R Z7522 u95 95),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4412,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5336,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2454,Z6362,Z2454,Z2454⟩,⟨(R Z3237 u47 47),(R (R (R Z7847 u47 47) u64 64) u128 128),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R Z780 u15 15),Z4714,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u65 Z1700 65),(R Z5562 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2694,(R Z6776 u47 47),Z2694,Z2694⟩,Z3568⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3840,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1088,(R Z4875 u78 78),Z1088,Z1088⟩,⟨Z2027,Z5797,Z2027,Z2027⟩,⟨(R u117 Z2846 117),Z7161,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4170,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1270 121),Z5185,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2235,Z6010,Z2235,Z2235⟩,⟨(R u57 Z3002 57),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z595,Z4530,Z595,Z595⟩,⟨Z1479,Z5383,Z1479,Z1479⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6489 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3359⟩,⟨⟨Z864,(R Z4762 u78 78),Z864,Z864⟩,⟨Z1796,(R Z5658 u102 102),Z1796,Z1796⟩,⟨Z2716,(R Z6836 u47 47),Z2716,Z2716⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3881,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1124,(R Z4891 u78 78),Z1124,Z1124⟩,⟨Z2066,(R Z5821 u109 109),Z2066,Z2066⟩,⟨Z2908,(R (R Z7286 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z415 65),Z4236,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1320,(R Z5247 u102 102),Z1320,Z1320⟩,⟨(R u106 Z2272 106),(R (R Z6100 u64 64) u128 128),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3073 u64 64),(R (R Z7711 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u46 Z659 46),Z4610,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1519,Z5406,Z1519,Z1519⟩,⟨Z2608,Z6634,Z2608,Z2608⟩,Z3420⟩,⟨⟨Z940,(R (R Z4787 u78 78) u102 102),Z940,Z940⟩,⟨(R u4 Z1831 4),(R (R Z5686 u102 102) u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2739 117),Z6940,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3726,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z956,(R Z4793 u78 78),Z956,Z956⟩,⟨(R u4 Z1838 4),(R Z5692 u102 102),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2744 117),Z6965,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3886,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1129,(R Z4896 u78 78),Z1129,Z1129⟩,⟨(R Z2079 u102 102),(R Z5827 u109 109),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u57 Z2916 57),(R (R Z7319 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4258,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1336,(R Z5256 u102 102),Z1336,Z1336⟩,⟨(R u106 Z2284 106),Z6162,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3092,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨Z664,(R Z4622 u109 109),Z664,Z664⟩,⟨Z1531,Z5415,Z1531,Z1531⟩,⟨Z2623,(R Z6661 u47 47),Z2623,Z2623⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3775,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1002 68),(R Z4825 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1909 117),Z5723,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2761 53),(R (R Z7026 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z250,(R Z4014 u78 78),Z250,Z250⟩,⟨(R Z1177 u95 95),(R Z5103 u102 102),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u106 Z2177 106),Z5848,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2938 121),(R Z7456 u95 95),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u79 Z526 79),Z4380,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R (R u91 Z1393 91) u95 95),Z5296,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R u46 Z2368 46),Z6266,(R u46 Z2368 46),(R u46 Z2368 46)⟩,⟨(R Z3180 u64 64),Z7806,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u79 Z744 79),Z4678,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5536,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2673,Z6732,Z2673,Z2673⟩,Z3501⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3823,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1058 117),(R Z4855 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2005,Z5750,Z2005,Z2005⟩,⟨(R u53 Z2819 53),(R (R Z7094 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z334,(R Z4043 u78 78),Z334,Z334⟩,⟨(R u96 Z1222 96),Z5163,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2215 u47 47),Z5962,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z7545 u64 64) u128 128),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4478 u102 102),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1433 96),(R (R Z5355 u102 102) u109 109),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6379,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,(R Z3263 u95 95)⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4727,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R Z1736 u42 42),Z5568,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2699,(R (R Z6792 u64 64) u128 128),Z2699,Z2699⟩,Z3585⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3861,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1100,(R (R Z4880 u78 78) u109 109),Z1100,Z1100⟩,⟨Z2033,Z5807,Z2033,Z2033⟩,⟨Z2878,(R (R Z7201 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z372 68),Z4190,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1280 121),(R Z5200 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2240,Z6046,Z2240,Z2240⟩,⟨(R u121 Z3027 121),(R (R Z7651 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z620 u15 15),Z4547,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1498,(R Z5390 u109 109),Z1498,Z1498⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6546,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3380⟩,⟨⟨Z899,(R Z4767 u78 78),Z899,Z899⟩,⟨Z1805,(R (R Z5672 u102 102) u109 109),Z1805,Z1805⟩,⟨(R u53 Z2724 53),(R (R Z6862 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3732,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z970,(R Z4797 u78 78),Z970,Z970⟩,⟨(R u68 Z1854 68),(R Z5696 u102 102),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2749 117),Z6976,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z3978 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1135,(R Z4901 u78 78),Z1135,Z1135⟩,⟨Z2083,(R Z5831 u109 109),Z2083,Z2083⟩,⟨(R u57 Z2922 57),Z7386,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z440,(R Z4282 u109 109),Z440,Z440⟩,⟨Z1340,Z5279,Z1340,Z1340⟩,⟨(R u46 Z2302 46),Z6206,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R Z3101 u128 128),(R (R Z7758 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u46 Z668 46),(R Z4634 u109 109),(R u46 Z668 46),(R u46 Z668 46)⟩,⟨(R u96 Z1539 96),(R Z5523 u102 102),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2649,(R (R Z6670 u64 64) u128 128),Z2649,Z2649⟩,Z3445⟩⟩,⟨⟨⟨Z35,Z3783,Z35,Z35⟩,⟨(R u68 Z1010 68),(R (R Z4842 u78 78) u102 102),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1931,(R Z5728 u109 109),Z1931,Z1931⟩,⟨(R u117 Z2781 117),Z7053,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R Z4022 u78 78),(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨Z1182,Z5111,Z1182,Z1182⟩,⟨(R (R u106 Z2184 106) u110 110),Z5855,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u121 Z2943 121),(R (R Z7488 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z535 91),Z4396,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5308,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2435,Z6286,Z2435,Z2435⟩,⟨(R (R Z3208 u110 110) u128 128),Z7821,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨(R u79 Z753 79),Z4690,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z5551 u109 109),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2678,Z6742,Z2678,Z2678⟩,Z3530⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3829,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z4868 u78 78) u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2012,(R Z5790 u109 109),Z2012,Z2012⟩,⟨(R u117 Z2833 117),(R Z7128 u95 95),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4122,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1231,(R Z5167 u109 109),Z1231,Z1231⟩,⟨Z2221,Z5978,Z2221,Z2221⟩,⟨(R u121 Z2979 121),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4494 u102 102),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1448,(R Z5361 u102 102),Z1448,Z1448⟩,⟨Z2498,Z6410,Z2498,Z2498⟩,Z3337⟩,⟨⟨(R u96 Z803 96),(R Z4752 u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R Z1761 u102 102),Z5574,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2705,(R Z6803 u47 47),Z2705,Z2705⟩,Z3591⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3873,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1114,(R Z4884 u78 78),Z1114,Z1114⟩,⟨Z2044,Z5814,Z2044,Z2044⟩,⟨(R Z2883 u64 64),(R (R Z7237 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),Z4220,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1300,Z5207,Z1300,Z1300⟩,⟨Z2252,Z6077,Z2252,Z2252⟩,⟨(R u121 Z3037 121),Z7676,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4592 u109 109),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1506,(R Z5394 u109 109),Z1506,Z1506⟩,⟨Z2576,(R (R Z6568 u64 64) u128 128),Z2576,Z2576⟩,Z3386⟩,⟨⟨Z911,(R (R Z4776 u78 78) u109 109),Z911,Z911⟩,⟨Z1815,(R Z5678 u102 102),Z1815,Z1815⟩,⟨(R u53 Z2729 53),(R (R Z6883 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3738,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z980 4),(R Z4817 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1862 68),(R Z5702 u102 102),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2753,Z6990,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z214 65),(R Z3986 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1151,(R Z5065 u109 109),Z1151,Z1151⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5835 u109 109),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2930 121),(R (R Z7397 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u106 Z476 106),Z4294,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u91 Z1377 91),Z5284,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u46 Z2351 46),Z6226,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7768 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u46 Z672 46),(R Z4644 u109 109),(R u46 Z672 46),(R u46 Z672 46)⟩,⟨Z1568,(R Z5527 u102 102),Z1568,Z1568⟩,⟨Z2661,(R Z6702 u47 47),Z2661,Z2661⟩,Z3471⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3789,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z4846 u78 78) u102 102),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u46 Z1942 46),Z5733,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2788 117),(R (R Z7067 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4028 u78 78),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1195,(R (R Z5130 u102 102) u109 109),Z1195,Z1195⟩,⟨(R (R u106 Z2188 106) u110 110),Z5864,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u57 Z2947 57),(R (R Z7511 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4406,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5331,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R u79 Z2446 79),Z6342,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨(R Z3233 u64 64),(R Z7840 u47 47),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4702,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u1 Z1674 1),(R Z5559 u109 109),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2684,Z6764,Z2684,Z2684⟩,Z3545⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3835,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1077,(R Z4872 u78 78),Z1077,Z1077⟩,⟨Z2024,(R Z5794 u109 109),Z2024,Z2024⟩,⟨(R u117 Z2843 117),Z7146,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4154,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1245 57),(R Z5171 u109 109),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2225,(R Z5993 u95 95),Z2225,Z2225⟩,⟨Z2999,(R (R Z7596 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z589 68),(R Z4510 u102 102),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1471,Z5370,Z1471,Z1471⟩,⟨(R (R Z2504 u110 110) u128 128),Z6442,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3353⟩,⟨⟨(R u65 Z840 65),(R Z4759 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1787,(R (R Z5655 u102 102) u109 109),Z1787,Z1787⟩,⟨Z2713,(R Z6826 u47 47),Z2713,Z2713⟩,Z3606⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3877,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1118,(R Z4888 u78 78),Z1118,Z1118⟩,⟨Z2061,(R Z5818 u109 109),Z2061,Z2061⟩,⟨Z2904,(R (R Z7256 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u1 Z392 1),Z4228,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1310,Z5229,Z1310,Z1310⟩,⟨(R u106 Z2269 106),Z6094,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7687 u64 64) u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u46 Z656 46),Z4598,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1510,Z5400,Z1510,Z1510⟩,⟨Z2598,Z6622,Z2598,Z2598⟩,Z3413⟩,⟨⟨Z916,(R Z4781 u78 78),Z916,Z916⟩,⟨(R u4 Z1825 4),(R (R Z5683 u102 102) u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2736 53),(R (R Z6916 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z987 4),(R Z4821 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1879 53),(R Z5706 u102 102),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2757 53),(R Z7007 u95 95),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z228,(R (R Z4002 u78 78) u102 102),Z228,Z228⟩,⟨Z1158,Z5081,Z1158,Z1158⟩,⟨(R u106 Z2164 106),Z5839,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2934 121),(R (R Z7433 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4306,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R (R u91 Z1389 91) u95 95),(R Z5289 u109 109),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R u46 Z2358 46),Z6242,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z736 79),Z4658,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u96 Z1643 96),(R Z5531 u102 102),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2667,(R (R Z6710 u64 64) u128 128),Z2667,Z2667⟩,Z3489⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3803,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z4851 u78 78) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1998 u47 47),Z5745,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2809 53),(R (R Z7081 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4038 u78 78),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u96 Z1213 96),(R Z5140 u109 109),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2199,Z5870,Z2199,Z2199⟩,⟨(R u57 Z2953 57),(R (R Z7530 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4414,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5337,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R u46 Z2465 46),(R Z6366 u95 95),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨(R Z3258 u128 128),(R (R (R Z7852 u47 47) u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4715,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1706,(R Z5563 u109 109),Z1706,Z1706⟩,⟨Z2695,(R (R Z6778 u64 64) u128 128),Z2695,Z2695⟩,Z3570⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3854,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1090,(R (R Z4876 u78 78) u109 109),Z1090,Z1090⟩,⟨Z2028,Z5798,Z2028,Z2028⟩,⟨(R u117 Z2847 117),(R (R Z7162 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4174,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5188,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2236,(R Z6018 u47 47),Z2236,Z2236⟩,⟨(R u57 Z3010 57),(R (R Z7632 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z599,Z4534,Z599,Z599⟩,⟨Z1481,Z5386,Z1481,Z1481⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6492 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3372⟩,⟨⟨Z882,(R Z4763 u78 78),Z882,Z882⟩,⟨Z1797,(R Z5659 u102 102),Z1797,Z1797⟩,⟨Z2717,(R (R Z6838 u64 64) u128 128),Z2717,Z2717⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3882,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1125,(R Z4892 u78 78),Z1125,Z1125⟩,⟨Z2073,(R Z5822 u109 109),Z2073,Z2073⟩,⟨(R Z2909 u128 128),(R (R Z7292 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4238,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1326,(R Z5249 u102 102),Z1326,Z1326⟩,⟨(R u106 Z2279 106),Z6106,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3074 u64 64),(R Z7720 u47 47),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z660,Z4613,Z660,Z660⟩,⟨Z1520,Z5409,Z1520,Z1520⟩,⟨Z2609,(R Z6642 u47 47),Z2609,Z2609⟩,Z3422⟩,⟨⟨(R Z942 u27 27),(R Z4788 u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u4 Z1833 4),(R Z5687 u102 102),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2740 117),(R (R Z6945 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3727,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z958 91),(R Z4794 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1848 68),(R Z5693 u102 102),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2745 117),(R Z6968 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3963,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1130,(R Z4898 u78 78),Z1130,Z1130⟩,⟨(R Z2080 u102 102),(R Z5828 u109 109),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u57 Z2918 57),(R (R Z7342 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4266 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1337,Z5266,Z1337,Z1337⟩,⟨Z2285,Z6170,Z2285,Z2285⟩,⟨Z3098,(R (R (R Z7740 u64 64) u95 95) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u46 Z665 46),(R Z4626 u109 109),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1533,Z5416,Z1533,Z1533⟩,⟨Z2634,(R Z6662 u47 47),Z2634,Z2634⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3776,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1004 68),(R (R Z4838 u78 78) u102 102),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1913 117),(R Z5725 u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2762 53),(R (R Z7030 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z251,(R Z4015 u78 78),Z251,Z251⟩,⟨(R Z1179 u95 95),Z5106,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u106 Z2178 106),Z5849,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2940 121),(R (R (R Z7460 u64 64) u95 95) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z529 91),Z4388,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1394,Z5301,Z1394,Z1394⟩,⟨(R u46 (R Z2370 u42 42) 46),Z6270,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨(R (R Z3205 u110 110) u128 128),(R (R Z7807 u64 64) u128 128),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R u79 Z746 79),Z4682,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z5539,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2674,Z6733,Z2674,Z2674⟩,Z3505⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3826,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1059 117),(R Z4856 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2008,Z5751,Z2008,Z2008⟩,⟨(R u53 Z2820 53),(R (R Z7117 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4044 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 Z1223 96),Z5164,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2216,Z5966,Z2216,Z2216⟩,⟨(R u121 Z2976 121),(R Z7554 u47 47),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4482 u102 102) u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1438 96),(R Z5356 u102 102),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2485,Z6382,Z2485,Z2485⟩,Z3319⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4729,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R Z1738 u42 42),Z5570,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2700,Z6796,Z2700,Z2700⟩,Z3586⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3862,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1101,(R (R Z4881 u78 78) u109 109),Z1101,Z1101⟩,⟨Z2036,Z5809,Z2036,Z2036⟩,⟨(R Z2880 u64 64),(R (R Z7214 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z373 68),Z4192,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1288,Z5201,Z1288,Z1288⟩,⟨Z2241,Z6050,Z2241,Z2241⟩,⟨(R u121 Z3028 121),(R (R (R Z7659 u64 64) u95 95) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z621 u15 15),Z4549,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R Z1499 u95 95),(R Z5391 u109 109),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6562,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3382⟩,⟨⟨Z903,(R Z4768 u78 78),Z903,Z903⟩,⟨Z1808,(R Z5673 u102 102),Z1808,Z1808⟩,⟨(R u53 Z2725 53),(R Z6871 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z973 4),(R Z4798 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1857 68),(R Z5698 u102 102),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2750 117),(R Z6979 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z3980 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1137,(R Z4902 u78 78),Z1137,Z1137⟩,⟨(R u57 Z2095 57),(R Z5832 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2927 57),(R (R Z7387 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z461,Z4286,Z461,Z461⟩,⟨(R u91 Z1369 91),Z5281,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u46 Z2304 46),Z6210,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3102,(R (R Z7762 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨Z669,(R Z4638 u109 109),Z669,Z669⟩,⟨(R u96 Z1541 96),(R (R Z5524 u102 102) u109 109),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2658,(R Z6678 u47 47),Z2658,Z2658⟩,Z3446⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3784,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z4843 u78 78) u102 102),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u46 Z1935 46),(R Z5729 u109 109),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2783 117),Z7056,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),(R Z4024 u78 78),(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨Z1183,Z5112,Z1183,Z1183⟩,⟨(R (R u106 Z2185 106) u110 110),Z5858,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u121 Z2944 121),Z7495,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z4398,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R Z1418 u27 27),Z5309,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u79 Z2436 79),Z6322,(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨(R Z3209 u110 110),(R (R Z7822 u64 64) u128 128),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),Z4692,(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5553,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2679,(R Z6745 u47 47),Z2679,Z2679⟩,Z3531⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3830,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1067 117),(R Z4869 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2016,(R Z5791 u109 109),Z2016,Z2016⟩,⟨(R u117 Z2834 117),Z7135,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4126,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1235,(R Z5168 u109 109),Z1235,Z1235⟩,⟨Z2222,Z5982,Z2222,Z2222⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7566 u64 64) u128 128),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4498 u102 102),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1450,(R Z5362 u102 102),Z1450,Z1450⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z6414 u95 95),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3341⟩,⟨⟨(R u96 Z804 96),(R Z4754 u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1765,Z5582,Z1765,Z1765⟩,⟨Z2706,Z6804,Z2706,Z2706⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3874,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1115,(R Z4885 u78 78),Z1115,Z1115⟩,⟨Z2046,Z5815,Z2046,Z2046⟩,⟨Z2895,Z7242,Z2895,Z2895⟩⟩,⟨⟨Z384,(R Z4222 u109 109),Z384,Z384⟩,⟨Z1302,(R Z5223 u102 102),Z1302,Z1302⟩,⟨(R Z2264 u42 42),Z6078,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7677 u64 64) u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z653,Z4593,Z653,Z653⟩,⟨Z1507,(R Z5395 u109 109),Z1507,Z1507⟩,⟨Z2581,(R Z6577 u95 95),Z2581,Z2581⟩,Z3388⟩,⟨⟨Z913,(R Z4777 u78 78),Z913,Z913⟩,⟨Z1816,(R Z5679 u102 102),Z1816,Z1816⟩,⟨(R u53 Z2731 53),Z6899,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z982 4),(R (R Z4818 u78 78) u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1863 68),(R Z5703 u102 102),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2754 53),(R (R Z6991 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z3988 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1153,Z5074,Z1153,Z1153⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5836 u109 109),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2931 121),(R Z7408 u47 47),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u106 Z482 106),Z4298,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u91 Z1381 91),(R Z5285 u109 109),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u46 Z2352 46),(R (R Z6230 u64 64) u128 128),(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7782 u95 95),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4646 u109 109),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),(R Z5528 u102 102),(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨Z2662,(R (R (R Z6705 u47 47) u64 64) u128 128),Z2662,Z2662⟩,Z3472⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3791,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,(R (R Z4847 u78 78) u102 102),Z1023,Z1023⟩,⟨(R u46 Z1944 46),Z5734,(R u46 Z1944 46),(R u46 Z1944 46)⟩,⟨Z2806,Z7070,Z2806,Z2806⟩⟩,⟨⟨(R Z307 u15 15),(R Z4030 u78 78),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨(R Z1207 u32 32),(R Z5131 u102 102),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2189,Z5866,Z2189,Z2189⟩,⟨(R u57 Z2948 57),(R Z7513 u95 95),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4410,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1424 91),(R Z5332 u109 109),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u79 Z2447 79),(R (R Z6346 u64 64) u128 128),(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R (R Z7841 u47 47) u64 64) u128 128),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z758,Z4706,Z758,Z758⟩,⟨(R u65 Z1689 65),(R Z5560 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2690,Z6767,Z2690,Z2690⟩,Z3563⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3837,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1082,(R Z4873 u78 78),Z1082,Z1082⟩,⟨Z2025,(R Z5795 u109 109),Z2025,Z2025⟩,⟨(R u117 Z2844 117),(R (R Z7151 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4158 u109 109),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5174,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2230,Z6002,Z2230,Z2230⟩,⟨(R u57 Z3000 57),(R Z7599 u95 95),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4522 u109 109),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1472,Z5371,Z1472,Z1472⟩,⟨(R Z2505 u128 128),Z6453,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3355⟩,⟨⟨(R u65 Z843 65),(R (R Z4760 u78 78) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,(R Z5656 u102 102),Z1788,Z1788⟩,⟨Z2714,Z6827,Z2714,Z2714⟩,Z3611⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3879,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1119,(R Z4889 u78 78),Z1119,Z1119⟩,⟨Z2064,(R Z5819 u109 109),Z2064,Z2064⟩,⟨(R Z2906 u128 128),(R (R (R Z7264 u64 64) u95 95) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4230,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1313,Z5232,Z1313,Z1313⟩,⟨(R u106 Z2270 106),(R (R Z6097 u64 64) u128 128),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3052,(R Z7688 u95 95),Z3052,Z3052⟩⟩,⟨⟨Z657,Z4602,Z657,Z657⟩,⟨Z1517,Z5401,Z1517,Z1517⟩,⟨Z2602,(R (R Z6626 u64 64) u128 128),Z2602,Z2602⟩,Z3417⟩,⟨⟨Z917,(R Z4782 u78 78),Z917,Z917⟩,⟨(R u4 Z1827 4),(R (R Z5684 u102 102) u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2737 117),(R (R Z6931 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3758,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z989 4),(R Z4822 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1885 53),(R Z5707 u102 102),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2758 53),(R (R (R Z7008 u64 64) u95 95) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z242,(R (R Z4004 u78 78) u102 102),Z242,Z242⟩,⟨Z1161,Z5084,Z1161,Z1161⟩,⟨(R u106 Z2166 106),Z5841,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2935 121),(R (R Z7443 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4310,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R u91 Z1390 91) u95 95),(R Z5290 u109 109),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨(R u46 Z2362 46),Z6246,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R (R Z7796 u64 64) u95 95) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z738 79),Z4666,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u96 Z1644 96),Z5533,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2668,Z6716,Z2668,Z2668⟩,Z3493⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3805,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1043 53),(R Z4852 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2000,Z5746,Z2000,Z2000⟩,⟨(R u53 Z2810 53),Z7085,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u79 Z322 79),(R Z4039 u78 78),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u96 Z1216 96),Z5146,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2210 u47 47),Z5871,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2955 57),(R Z7533 u95 95),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4416,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1429 91),Z5338,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u46 Z2467 46),Z6374,(R u46 Z2467 46),(R u46 Z2467 46)⟩,(R (R Z3259 u95 95) u128 128)⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z4718,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1712,(R Z5564 u109 109),Z1712,Z1712⟩,⟨Z2696,Z6781,Z2696,Z2696⟩,Z3581⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3858,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1092,(R (R Z4877 u78 78) u109 109),Z1092,Z1092⟩,⟨Z2029,Z5800,Z2029,Z2029⟩,⟨(R u117 Z2848 117),(R Z7170 u47 47),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4178,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5190,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2237,Z6022,Z2237,Z2237⟩,⟨(R u57 Z3011 57),(R (R Z7642 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z609,Z4538,Z609,Z609⟩,⟨(R Z1495 u95 95),Z5387,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6510,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3373⟩,⟨⟨Z885,(R Z4764 u78 78),Z885,Z885⟩,⟨Z1799,(R Z5660 u102 102),Z1799,Z1799⟩,⟨Z2718,(R (R Z6847 u64 64) u128 128),Z2718,Z2718⟩,Z3635⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3883,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1126,(R Z4893 u78 78),Z1126,Z1126⟩,⟨Z2076,(R Z5823 u109 109),Z2076,Z2076⟩,⟨(R Z2910 u128 128),Z7295,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4243,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1328,(R (R Z5250 u102 102) u109 109),Z1328,Z1328⟩,⟨(R u106 Z2280 106),Z6130,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R Z3075 u64 64),Z7721,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u46 Z661 46),Z4614,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u96 Z1527 96),Z5410,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2610,Z6646,Z2610,Z2610⟩,Z3424⟩,⟨⟨(R u91 Z948 91),(R Z4790 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u4 Z1834 4),(R Z5689 u102 102),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2741 117),Z6953,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3721⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28068 ok28068)
