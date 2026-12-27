import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s14708 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8322236446) (lf 155653) (lf 155653)) (node (lf 12349390998) (lf 972891879459455056) (lf 12349390998) (lf 12349390998)) (lf 131407277777095) (lf 927837185984806919)) (node (node (lf 80999653353768227677749252) (lf 139646433361972) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 1441187619047702576) (lf 974947) (lf 8926462042)) (node (node (lf 50031738724379) (lf 117655798153302) (lf 50031738724379) (lf 50031738724379)) (lf 44535523106831) (lf 3227943) (lf 95663954444316)) (node (node (lf 3154485291) (lf 7674584203072756809742) (lf 3154485291) (lf 3154485291)) (lf 53332287348761) (lf 3506557) (lf 139646433230876))) (node (node (node (lf 1335443) (lf 8053981214) (lf 1335443) (lf 1335443)) (node (lf 104466222637226) (lf 8560118003799113007142) (lf 104466222637226) (lf 104466222637226)) (lf 15638003880) (lf 112159112134708)) (node (node (lf 927837190347636870) (lf 102262903668794) (lf 927837190347636870) (lf 927837190347636870)) (lf 4899528773) (lf 1007675) (lf 9060679780)) (node (node (lf 10478164998020038606860) (lf 8053882976) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 131405532684431) (lf 3547567) (lf 8053489692)) (node (node (lf 103915460010125) (lf 127552879132686) (lf 103915460010125) (lf 103915460010125)) (lf 51133398229021) (lf 112159246352412) (lf 95663551791134))) (node (node (node (lf 1237127) (lf 1144008871808729132) (lf 1237127) (lf 1237127)) (node (lf 68723839311925) (lf 127556503011396) (lf 68723839311925) (lf 68723839311925)) (lf 7584194661) (lf 927853682350473292)) (node (node (lf 14027202705) (lf 126450683117632) (lf 14027202705) (lf 14027202705)) (lf 15638077641) (lf 140203706269886) (lf 9060712568)) (node (node (lf 93469629776035) (lf 139646433427568) (lf 93469629776035) (lf 93469629776035)) (lf 101553901283135817486237712) (lf 3318163) (lf 7516717084)) (node (node (lf 105015240155303) (lf 122055723565076) (lf 105015240155303) (lf 105015240155303)) (lf 53332689936415) (lf 8926003230) (lf 1035930175722176542))) (node (node (node (lf 1646745) (lf 102262634922036) (lf 1646745) (lf 1646745)) (lf 69823350956079) (lf 7449927727) (lf 113258624057422)) (node (node (lf 1677910037) (lf 112158508318796) (lf 1677910037) (lf 1677910037)) (lf 121509793849485) (lf 3162383) (lf 8053309468)) (node (node (lf 3825541159) (lf 936836692819181580) (lf 3825541159) (lf 3825541159)) (lf 1613973) (lf 3441009) (lf 117654187327516)) (node (node (lf 97318457409704) (lf 11007164452) (lf 97318457409704) (lf 97318457409704)) (lf 53332690018385) (lf 9060712478) (lf 112158508154910)))) (node (node (node (node (lf 548875) (lf 7516979230) (lf 548875) (lf 548875)) (node (lf 66524279119913) (lf 14496825432) (lf 66524279119913) (lf 66524279119913)) (lf 127558852591782) (lf 95666437881902)) (node (node (lf 774698310208405636) (lf 1035930175722225722) (lf 774698310208405636) (lf 774698310208405636)) (lf 111063963566275) (lf 8523817079) (lf 9060515936)) (node (node (lf 12483518602) (lf 7516979290) (lf 12483518602) (lf 12483518602)) (lf 100949364581849158054887438) (lf 3457327) (lf 95665565057052)) (node (node (lf 11611234467) (lf 7674638246268285353998) (lf 11611234467) (lf 11611234467)) (lf 119311374549144) (lf 3408255) (lf 8322318364))) (node (node (node (lf 303109) (lf 139646433427486) (lf 303109) (lf 303109)) (node (lf 1548349) (lf 103365904662576) (lf 1548349) (lf 1548349)) (lf 909387) (lf 8926396468)) (node (node (lf 5435957263) (lf 1144016568390123578) (lf 5435957263) (lf 5435957263)) (lf 5973286981) (lf 14020088513050138345532) (lf 139647037456484)) (node (node (lf 34636696838159) (lf 139646433362016) (lf 34636696838159) (lf 34636696838159)) (lf 8781587041621250719886) (lf 3260743) (lf 927843783054671900)) (node (node (lf 8707709976289488486540) (lf 846764700808478740) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 68725987057693) (lf 8926265372) (lf 1144009971319816222))) (node (node (node (lf 1187975) (lf 95665833639982) (lf 1187975) (lf 1187975)) (node (lf 33538661785629) (lf 120959567364166) (lf 33538661785629) (lf 33538661785629)) (lf 8389501029) (lf 112159246516300)) (node (node (lf 10403111059) (lf 126451891093568) (lf 10403111059) (lf 10403111059)) (lf 6107537483) (lf 3547567) (lf 95660598870044)) (node (node (lf 88255274378863047984037892) (lf 936838889090973732) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 114912791167120) (lf 3490145) (lf 112156226453532)) (node (node (lf 8781442908838841073806) (lf 10738647062) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 52232909938719) (lf 117656804573214) (lf 117653516058654))) (node (node (node (lf 1006739467) (lf 8053588020) (lf 1006739467) (lf 1006739467)) (lf 69823216705567) (lf 17114718439) (lf 1144027564110495822)) (node (node (lf 5973155865) (lf 113257214591054) (lf 5973155865) (lf 5973155865)) (lf 121510062301325) (lf 3195157) (lf 837764092583575580)) (node (node (lf 7046832169) (lf 7674584201973245181964) (lf 7046832169) (lf 7046832169)) (lf 48934106488855) (lf 3375481) (lf 6443188252)) (node (node (lf 3959857203) (lf 972878685319921720) (lf 3959857203) (lf 3959857203)) (lf 1585320401457348688) (lf 94566925991980) (lf 113257751363614)))) (node (node (node (node (lf 1204357) (lf 126450683117598) (lf 1204357) (lf 1204357)) (node (lf 94905178124558541550665770) (lf 15570567272) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 66527500755045) (lf 1035923580733145134)) (node (node (lf 43433863667727) (lf 927843785336537146) (lf 43433863667727) (lf 43433863667727)) (lf 56630687948871) (lf 8523800663) (lf 9060712544)) (node (node (lf 33537051025421) (lf 7517012058) (lf 33537051025421) (lf 33537051025421)) (lf 131405666967751) (lf 3391803) (lf 4295393308)) (node (node (lf 12550758563) (lf 7674728318260832927758) (lf 12550758563) (lf 12550758563)) (lf 104576584825608357357895706) (lf 3539327) (lf 8322416668))) (node (node (node (lf 1351813) (lf 94562295382060) (lf 1351813) (lf 1351813)) (node (lf 68723839311931) (lf 103366441533496) (lf 68723839311931) (lf 68723839311931)) (lf 1958125) (lf 102263507779642)) (node (node (lf 9731956877) (lf 6443188288) (lf 9731956877) (lf 9731956877)) (lf 7047159881) (lf 14093884496544902529086) (lf 126452897906790)) (node (node (lf 10551960982613777399822) (lf 8322416740) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 1712209) (lf 3244369) (lf 102261292744732)) (node (node (lf 26941189349415) (lf 999887088139354132) (lf 26941189349415) (lf 26941189349415)) (lf 53332690034775) (lf 9060614172) (lf 6442876958))) (node (node (node (lf 1187973) (lf 95665028546606) (lf 1187973) (lf 1187973)) (node (lf 1548474) (lf 8191345275000580702288) (lf 1548474) (lf 1548474)) (lf 15906480301) (lf 112159112527948)) (node (node (lf 10182728842672787832836) (lf 7896134317226884448332) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 13758980235) (lf 3227913) (lf 112155286552604)) (node (node (lf 56628003282983) (lf 720654015100207116) (lf 56628003282983) (lf 56628003282983)) (lf 14832836805) (lf 3359079) (lf 963883575726948380)) (node (node (lf 35737416622125) (lf 846764701211131930) (lf 35737416622125) (lf 35737416622125)) (lf 69825364418591) (lf 8926298142) (lf 7516717086))) (node (node (node (lf 10403029131) (lf 8053801012) (lf 10403029131) (lf 10403029131)) (lf 140200551866543) (lf 17114718383) (lf 117656670634070)) (node (node (lf 12416393365) (lf 113258020077646) (lf 12416393365) (lf 12416393365)) (lf 8707854109071898132676) (lf 3227927) (lf 94565516541980)) (node (node (lf 12416524455) (lf 81373390077966) (lf 12416524455) (lf 12416524455)) (lf 119311441649815) (lf 3473785) (lf 8053800988)) (node (node (lf 33538661720085) (lf 999902482107449404) (lf 33538661720085) (lf 33538661720085)) (lf 843875) (lf 94566926385196) (lf 117654187327518)))) (node (node (node (node (lf 1204359) (lf 126451354222622) (lf 1204359) (lf 1204359)) (node (lf 94905178124557991190806554) (lf 7674728330355460833316) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 15638249672) (lf 95666438111278)) (node (node (lf 783705509597364358) (lf 102262098313274) (lf 783705509597364358) (lf 783705509597364358)) (lf 127008023109831) (lf 1693419988264484920) (lf 8926396516)) (node (node (lf 51129237020685) (lf 139646433362010) (lf 51129237020685) (lf 51129237020685)) (lf 131405666967695) (lf 3375425) (lf 6442876956)) (node (node (lf 97318390292621) (lf 118756785979406) (lf 97318390292621) (lf 97318390292621)) (lf 53332555817037) (lf 9060122652) (lf 94562295316510))) (node (node (node (lf 188423) (lf 94566322012204) (lf 188423) (lf 188423)) (node (lf 68723570860077) (lf 7969930296323065118788) (lf 68723570860077) (lf 68723570860077)) (lf 1958059) (lf 8926298176)) (node (node (lf 11879456909) (lf 7516979264) (lf 11879456909) (lf 11879456909)) (lf 15638012103) (lf 140203773386943) (lf 139646433361925)) (node (node (lf 10805772432) (lf 126452159610982) (lf 10805772432) (lf 10805772432)) (lf 53331750412305) (lf 3440987) (lf 102262903357468)) (node (node (lf 34637904994319) (lf 7674638249566820237332) (lf 34637904994319) (lf 34637904994319)) (lf 53332690001999) (lf 139647037456412) (lf 139646432870430))) (node (node (node (lf 1253521) (lf 1144009971320356910) (lf 1253521) (lf 1253521)) (node (lf 35738356244527) (lf 127557308317776) (lf 35738356244527) (lf 35738356244527)) (lf 7584211023) (lf 113258758144078)) (node (node (lf 84023517438318590189256710) (lf 963882478765523020) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 44535388872717) (lf 3178765) (lf 6442696732)) (node (node (lf 15503581351) (lf 7674512144379207122956) (lf 15503581351) (lf 15503581351)) (lf 14564237461) (lf 3457387) (lf 113257214492700)) (node (node (lf 62126769446953) (lf 107762474844186) (lf 62126769446953) (lf 62126769446953)) (lf 17047478486) (lf 9060614174) (lf 927853678659469342))) (node (node (node (lf 11476787339) (lf 7517012020) (lf 11476787339) (lf 11476787339)) (lf 35738356228145) (lf 13577312605488510992432) (lf 9060515930)) (node (node (lf 14564139161) (lf 117656066408534) (lf 14564139161) (lf 14564139161)) (lf 8707854107422429315212) (lf 3522847) (lf 95661806960668)) (node (node (lf 15637749925) (lf 990879888481943566) (lf 15637749925) (lf 15637749925)) (lf 122060220711062) (lf 3391869) (lf 126450683084828)) (node (node (lf 12416508055) (lf 936857584882286662) (lf 12416508055) (lf 12416508055)) (lf 57731273252903) (lf 95666437619758) (lf 6443188254))))) (node (node (node (node (node (lf 548869) (lf 139646433181726) (lf 548869) (lf 548869)) (node (lf 12752044182) (lf 990906277968969808) (lf 12752044182) (lf 12752044182)) (lf 128108608413863) (lf 963865986695086126)) (node (node (lf 81000833945388945089052676) (lf 8322482228) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 1441187618913452080) (lf 974931) (lf 9060679770)) (node (node (lf 50031738740763) (lf 117656066588758) (lf 50031738740763) (lf 50031738740763)) (lf 52232238784527) (lf 3260711) (lf 95664222879772)) (node (node (lf 3959791659) (lf 90169483231246) (lf 3959791659) (lf 3959791659)) (lf 66526963769369) (lf 3539325) (lf 126450683117596))) (node (node (node (lf 7158066364012550996100) (lf 8322416670) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 104466222637210) (lf 8560280133385698639910) (lf 104466222637210) (lf 104466222637210)) (lf 909421) (lf 8926216244)) (node (node (lf 1187857) (lf 102262098395194) (lf 1187857) (lf 1187857)) (lf 5436416071) (lf 1711436586065690716) (lf 8926494820)) (node (node (lf 17044242358287) (lf 126451354222688) (lf 17044242358287) (lf 17044242358287)) (lf 131406606491791) (lf 3195205) (lf 8321925148)) (node (node (lf 130304812884109) (lf 720658413683654676) (lf 130304812884109) (lf 130304812884109)) (lf 68725718605853) (lf 113258757996572) (lf 95663954444318))) (node (node (node (lf 1368199) (lf 95665565106222) (lf 1368199) (lf 1368199)) (node (lf 35738221912093) (lf 114362497499206) (lf 35738221912093) (lf 35738221912093)) (lf 8389533805) (lf 112159112249420)) (node (node (lf 1543675923) (lf 7517012032) (lf 1543675923) (lf 1543675923)) (lf 15638143177) (lf 140203706269886) (lf 139646903238776)) (node (node (lf 1351717) (lf 139646433460336) (lf 1351717) (lf 1351717)) (lf 114912791199944) (lf 3375457) (lf 8322023452)) (node (node (lf 105015240155279) (lf 127553281785876) (lf 105015240155279) (lf 105015240155279)) (lf 69825498701855) (lf 9060220958) (lf 102262098051102))) (node (node (node (lf 1646761) (lf 102262903357492) (lf 1646761) (lf 1646761)) (lf 69823350956063) (lf 8523735119) (lf 113258758275150)) (node (node (lf 3825410071) (lf 1144026463994773580) (lf 3825410071) (lf 3825410071)) (lf 130306155323589) (lf 3211535) (lf 8321744924)) (node (node (lf 7046766631) (lf 990879888347725836) (lf 7046766631) (lf 7046766631)) (lf 120960776175764) (lf 3457393) (lf 117655261069340)) (node (node (lf 97318457409680) (lf 11141382182) (lf 97318457409680) (lf 97318457409680)) (lf 53332555800657) (lf 139646903238686) (lf 113255738097694)))) (node (node (node (node (lf 286739) (lf 8053850142) (lf 286739) (lf 286739)) (node (lf 11511056563710483300376) (lf 999920074293493852) (lf 11511056563710483300376) (lf 11511056563710483300376)) (lf 130857387475110) (lf 95666572099630)) (node (node (lf 918813498284261508) (lf 102262098100282) (lf 918813498284261508) (lf 918813498284261508)) (lf 1613893) (lf 8121147495) (lf 126452897726560)) (node (node (lf 15944730714125) (lf 8053850202) (lf 15944730714125) (lf 15944730714125)) (lf 100949364644900102929465358) (lf 3424565) (lf 95665833492508)) (node (node (lf 12550774955) (lf 96766553096206) (lf 12550774955) (lf 12550774955)) (lf 52232909840411) (lf 3441023) (lf 126451354222620))) (node (node (node (lf 565253) (lf 139646433460254) (lf 565253) (lf 565253)) (node (lf 35738222026805) (lf 107763951239216) (lf 35738222026805) (lf 35738222026805)) (lf 909355) (lf 8053489671)) (node (node (lf 3288473613) (lf 963882476215304256) (lf 3288473613) (lf 3288473613)) (lf 7047028805) (lf 14020088513050138345532) (lf 126452763656294)) (node (node (lf 52228882882575) (lf 8322482272) (lf 52228882882575) (lf 52228882882575)) (lf 8781650092566125297806) (lf 3342663) (lf 963872580610506780)) (node (node (lf 8707709974640019669132) (lf 936836693356052500) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 68725718491165) (lf 8926298140) (lf 102258474123294))) (node (node (node (lf 1253511) (lf 7896125293534955274286) (lf 1253511) (lf 1253511)) (node (lf 68723570810925) (lf 122059079008326) (lf 68723570810925) (lf 68723570810925)) (lf 7315693613) (lf 112159112331340)) (node (node (lf 84672462880915) (lf 8053981248) (lf 84672462880915) (lf 84672462880915)) (lf 6107553867) (lf 3383707) (lf 3489906716)) (node (node (lf 92370051022980) (lf 936839988602601510) (lf 92370051022980) (lf 92370051022980)) (lf 114912656949392) (lf 3514795) (lf 112156629106716)) (node (node (lf 8781505959783715651726) (lf 8560280124589605617686) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 69825364451407) (lf 9060433950) (lf 6040322078))) (node (node (node (lf 1812045835) (lf 8322023476) (lf 1812045835) (lf 1812045835)) (lf 69823216607263) (lf 16040911055) (lf 117656670470230)) (node (node (lf 10268893333) (lf 1144027563506221134) (lf 10268893333) (lf 10268893333)) (lf 130306155323533) (lf 3227925) (lf 94562295316508)) (node (node (lf 7046897705) (lf 107761535320076) (lf 7046897705) (lf 7046897705)) (lf 103367511432038939215151174) (lf 3408249) (lf 6711623708)) (node (node (lf 33538930286629) (lf 12349341752) (lf 33538930286629) (lf 33538930286629)) (lf 1585320401457315920) (lf 927836090164428844) (lf 113258019799070)))) (node (node (node (node (lf 1335429) (lf 7517011998) (lf 1335429) (lf 1335429)) (node (lf 94905178124558541550665754) (lf 7674593222366639472676) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 66528037642343) (lf 95666438012974)) (node (node (lf 81604190059559036492267526) (lf 963872582355566650) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 98530627489893313900199942) (lf 7986798679) (lf 139647037456480)) (node (node (lf 51129237069837) (lf 126451354222682) (lf 51129237069837) (lf 51129237069837)) (lf 114912858267791) (lf 3506491) (lf 113254932578332)) (node (node (lf 1417261) (lf 107761669537806) (lf 1417261) (lf 1417261)) (lf 104576584816600607743361050) (lf 9060614149) (lf 139646433361948))) (node (node (node (lf 1613957) (lf 94566321913900) (lf 1613957) (lf 1613957)) (node (lf 33539064504365) (lf 127555697705016) (lf 33539064504365) (lf 33539064504365)) (lf 1941707) (lf 112159112134720)) (node (node (lf 11879456911) (lf 7516930112) (lf 11879456911) (lf 11879456911)) (lf 13490512069) (lf 14093884496544902398014) (lf 1144040758115811430)) (node (node (lf 10805772432) (lf 139646433362020) (lf 10805772432) (lf 10805772432)) (lf 53331750412365) (lf 3424599) (lf 1035930175722176540)) (node (node (lf 34637904994347) (lf 10738630676) (lf 34637904994347) (lf 34637904994347)) (lf 53332690034767) (lf 8926461980) (lf 7516618782))) (node (node (node (lf 1253509) (lf 95665565466670) (lf 1253509) (lf 1253509)) (node (lf 12685099180) (lf 8560280156475442823248) (lf 12685099180) (lf 12685099180)) (lf 1957999) (lf 963883579015348302)) (node (node (lf 10182836929063844724740) (lf 963882476886474828) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 13893198019) (lf 3260681) (lf 113254932398108)) (node (node (lf 10846892702916925472774) (lf 7674485122781442850828) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1810649) (lf 3457383) (lf 113255738097692)) (node (node (lf 62125695688749) (lf 990879889287249946) (lf 62125695688749) (lf 62125695688749)) (lf 69825364353055) (lf 9060515870) (lf 8053587998))) (node (node (node (lf 11476770955) (lf 8053850164) (lf 11476770955) (lf 11476770955)) (lf 17114325167) (lf 16040714415) (lf 8926265434)) (node (node (lf 14563877013) (lf 113258020143182) (lf 14563877013) (lf 14563877013)) (lf 8117504253868195217548) (lf 3277079) (lf 94566053412892)) (node (node (lf 15637749927) (lf 82472901722126) (lf 15637749927) (lf 15637749927)) (lf 122060287959238) (lf 3187075) (lf 8322236444)) (node (node (lf 11363464596172608782372) (lf 12617777212) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 57731139018789) (lf 94566926483500) (lf 117655261069342)))) (node (node (node (node (lf 1335431) (lf 126451891093534) (lf 1335431) (lf 1335431)) (node (lf 105016045559963) (lf 127554355527716) (lf 105016045559963) (lf 105016045559963)) (lf 15638249640) (lf 95666572329006)) (node (node (lf 927820697673220230) (lf 102262903619642) (lf 927820697673220230) (lf 927820697673220230)) (lf 8486430125394151096454) (lf 1024123) (lf 9060614244)) (node (node (lf 51131384569877) (lf 139646433427546) (lf 51131384569877) (lf 51131384569877)) (lf 113813078204559) (lf 3408193) (lf 6711312412)) (node (node (lf 103915460059277) (lf 8191345238716696985614) (lf 103915460059277) (lf 103915460059277)) (lf 68725987057755) (lf 102263641554972) (lf 95661806960670))) (node (node (node (lf 319495) (lf 94565516918828) (lf 319495) (lf 319495)) (node (lf 68723570860061) (lf 8560226106682844512324) (lf 68723570860061) (lf 68723570860061)) (lf 1663147) (lf 8926396480)) (node (node (lf 14026940557) (lf 8053850176) (lf 14026940557) (lf 14026940557)) (lf 14027399365) (lf 17114710238) (lf 139646903238768)) (node (node (lf 10805772432) (lf 1144040757645934694) (lf 10805772432) (lf 10805772432)) (lf 62128917192781) (lf 3473755) (lf 117653516058652)) (node (node (lf 91277957943850287122169894) (lf 7674728321559367811092) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 69825498701911) (lf 95666437472286) (lf 102258876825630))) (node (node (node (lf 1384593) (lf 95665834098734) (lf 1384593) (lf 1384593)) (node (lf 35738356244511) (lf 120960775323736) (lf 35738356244511) (lf 35738356244511)) (lf 7584210991) (lf 113258623959118)) (node (node (lf 10256777027746147745798) (lf 9371909871923351961676) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 51132458639373) (lf 3195149) (lf 6711132188)) (node (node (lf 8486285992611741450374) (lf 720660612170072076) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1777813) (lf 3285391) (lf 113258019799068)) (node (node (lf 62126769446929) (lf 114359544709146) (lf 62126769446929) (lf 62126769446929)) (lf 17047478478) (lf 9060679710) (lf 963882476215304222))) (node (node (node (lf 13624369291) (lf 126451354222644) (lf 13624369291) (lf 13624369291)) (lf 35738222010417) (lf 13577312605488510795824) (lf 126452897726554)) (node (node (lf 1269787) (lf 1144031961552732246) (lf 1269787) (lf 1269787)) (lf 8707854109071898083468) (lf 3195173) (lf 927837185984806940)) (node (node (lf 12416589993) (lf 999887087736700942) (lf 12416589993) (lf 12416589993)) (lf 1777753) (lf 3416479) (lf 7516979228)) (node (node (lf 12819161239) (lf 972886381901316166) (lf 12819161239) (lf 12819161239)) (lf 108203214782563847118798918) (lf 918829990421299246) (lf 126450683035678))))) (node (node (node (node (node (lf 155659) (lf 6711672862) (lf 155659) (lf 155659)) (node (lf 1515577) (lf 999913477223727184) (lf 1515577) (lf 1515577)) (lf 130857454854342) (lf 95666437832750)) (node (node (lf 81000834017446539126980612) (lf 139646433427508) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 4765294659) (lf 974899) (lf 139647037456474)) (node (node (lf 10403070090) (lf 117656066654294) (lf 10403070090) (lf 10403070090)) (lf 52232104501263) (lf 3309863) (lf 1035923578652311580)) (node (node (lf 3959808043) (lf 7674593210272011567118) (lf 3959808043) (lf 3959808043)) (lf 14564384969) (lf 3359103) (lf 7517011996))) (node (node (node (lf 106501) (lf 139646433361950) (lf 106501) (lf 106501)) (node (lf 103366643761306) (lf 7674674293757002055728) (lf 103366643761306) (lf 103366643761306)) (lf 893003) (lf 8926265396)) (node (node (lf 1140973581) (lf 102262635364410) (lf 1140973581) (lf 1140973581)) (lf 5973286983) (lf 1711436586065690684) (lf 9060712548)) (node (node (lf 52228882915351) (lf 8053981280) (lf 52228882915351) (lf 52228882915351)) (lf 8781650092566125297862) (lf 3211591) (lf 139646432870428)) (node (node (lf 6936768500368374268044) (lf 720660612706942996) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 68725987057741) (lf 8926216220) (lf 95665028186142))) (node (node (node (lf 1630343) (lf 837765195719196718) (lf 1630343) (lf 1630343)) (node (lf 68723839311917) (lf 8191345269503022563398) (lf 68723839311917) (lf 68723839311917)) (lf 7584194637) (lf 112159246467148)) (node (node (lf 10134659219) (lf 8053882944) (lf 10134659219) (lf 10134659219)) (lf 1663051) (lf 3416479) (lf 139646903238780)) (node (node (lf 29140078370853) (lf 936826794463068174) (lf 29140078370853) (lf 29140078370853)) (lf 941365585509941392) (lf 3408225) (lf 139646432968732)) (node (node (lf 131403519221903) (lf 828750302433181718) (lf 131403519221903) (lf 131403519221903)) (lf 52232909938767) (lf 112159246352414) (lf 102262903357470))) (node (node (node (lf 7379454317793767374980) (lf 6442975284) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 34638576082975) (lf 8523735087) (lf 113258624122958)) (node (node (lf 3825410069) (lf 963883577471844430) (lf 3825410069) (lf 3825410069)) (lf 114912724033677) (lf 3244303) (lf 139646432690204)) (node (node (lf 3825541157) (lf 999887087602483212) (lf 3825541157) (lf 3825541157)) (lf 1761367) (lf 3482023) (lf 117656066375708)) (node (node (lf 97318457376912) (lf 936845490254381104) (lf 97318457376912) (lf 97318457376912)) (lf 12986944728738600517712) (lf 139647037456414) (lf 113256140750878)))) (node (node (node (node (lf 548883) (lf 8322285598) (lf 548883) (lf 548883)) (node (lf 12416516248) (lf 14765260892) (lf 12416516248) (lf 12416516248)) (lf 1908841) (lf 95666437914670)) (node (node (lf 918828891648401540) (lf 102262903406650) (lf 918828891648401540) (lf 918828891648401540)) (lf 11953832472922519257092) (lf 8121147479) (lf 8926396512)) (node (node (lf 33537051025429) (lf 8322285658) (lf 33537051025429) (lf 33537051025429)) (lf 122609573945547) (lf 3211577) (lf 1144009971319816220)) (node (node (lf 11611234443) (lf 101164599672846) (lf 11611234443) (lf 11611234443)) (lf 104576584825608357357961290) (lf 3473791) (lf 126451891093532))) (node (node (node (lf 1155205) (lf 783720901484331052) (lf 1155205) (lf 1155205)) (node (lf 35738222026797) (lf 108863462883376) (lf 35738222026797) (lf 35738222026797)) (lf 614443) (lf 139646903238708)) (node (node (lf 5435957261) (lf 113257214492736) (lf 5435957261) (lf 5435957261)) (lf 5973352521) (lf 2089087) (lf 126452897874022)) (node (node (lf 52231030431767) (lf 139646433427552) (lf 52231030431767) (lf 52231030431767)) (lf 8781650092566125265038) (lf 3359055) (lf 102260621656092)) (node (node (lf 8707709976289488437388) (lf 972865490375082004) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1810636) (lf 126452897726492) (lf 4295393310))) (node (node (node (lf 1384583) (lf 7896134300734210031662) (lf 1384583) (lf 1384583)) (node (lf 68723570810909) (lf 127556637229126) (lf 68723570810909) (lf 68723570810909)) (lf 8389501005) (lf 112159112429644)) (node (node (lf 1220629) (lf 8322416704) (lf 1220629) (lf 1220629)) (lf 13893214411) (lf 3178761) (lf 102258473943068)) (node (node (lf 94569074278532) (lf 936849884207251512) (lf 94569074278532) (lf 94569074278532)) (lf 6107619411) (lf 3375461) (lf 112157702848540)) (node (node (lf 8781505959233624260750) (lf 120956346138646) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 52232909873183) (lf 8926265374) (lf 6442975262))) (node (node (node (lf 1812062219) (lf 963882476215304244) (lf 1812062219) (lf 1812062219)) (lf 12819325103) (lf 16040911023) (lf 1035945571099918422)) (node (node (lf 12416393367) (lf 1144027563506270286) (lf 12416393367) (lf 12416393367)) (lf 121509793800333) (lf 3277077) (lf 963864884028997660)) (node (node (lf 11342766245) (lf 114358605185036) (lf 11342766245) (lf 11342766245)) (lf 122610110881991) (lf 3424633) (lf 126450683035676)) (node (node (lf 33538930286613) (lf 855787294031331388) (lf 33538930286613) (lf 33538930286613)) (lf 1585320401323098192) (lf 94566926254124) (lf 1144027563506122782)))) (node (node (node (node (lf 1597573) (lf 8053882910) (lf 1597573) (lf 1597573)) (node (lf 94905178124558541550600218) (lf 6936768495413189017636) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 66528037642341) (lf 95666572230702)) (node (node (lf 81605370651179753903570950) (lf 102261024571450) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 98531217821735768226848774) (lf 66527500640313) (lf 126452763508836)) (node (node (lf 51131384569883) (lf 8053981274) (lf 51131384569883) (lf 51131384569883)) (lf 131406606508239) (lf 3522875) (lf 117653515960348)) (node (node (lf 90673421238059478307651620) (lf 108861181181966) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 104576584825607806998102042) (lf 9059942428) (lf 139646433460252))) (node (node (node (lf 1105927) (lf 837764092986343468) (lf 1105927) (lf 1105927)) (node (lf 33539064504349) (lf 127555966140476) (lf 33539064504349) (lf 33539064504349)) (lf 1941675) (lf 113258623778880)) (node (node (lf 14026940559) (lf 8322236480) (lf 14026940559) (lf 14026940559)) (lf 14027399367) (lf 14093884496544365527102) (lf 8926494832)) (node (node (lf 1319064) (lf 8322482276) (lf 1319064) (lf 1319064)) (lf 62127843434573) (lf 3359067) (lf 102262098051100)) (node (node (lf 26941189349391) (lf 7231862348601457147924) (lf 26941189349391) (lf 26941189349391)) (lf 69825498701915) (lf 9060679708) (lf 8053489694))) (node (node (node (lf 1384581) (lf 95665565597742) (lf 1384581) (lf 1384581)) (node (lf 1548460) (lf 120960238452816) (lf 1548460) (lf 1548460)) (lf 7584211047) (lf 113258758094926)) (node (node (lf 83572884127876) (lf 963882477960216652) (lf 83572884127876) (lf 83572884127876)) (lf 13893197963) (lf 3293449) (lf 117653515780124)) (node (node (lf 10847144904496058220550) (lf 720657313635139596) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 14832836757) (lf 3309929) (lf 113256140750876)) (node (node (lf 62126769446959) (lf 999887088542007322) (lf 62126769446959) (lf 62126769446959)) (lf 140202699579599) (lf 126452897726494) (lf 8322023454))) (node (node (node (lf 13624254603) (lf 8322285620) (lf 13624254603) (lf 13624254603)) (lf 35738356260921) (lf 62129454063665) (lf 9060483162)) (node (node (lf 12416458905) (lf 117654187360342) (lf 12416458905) (lf 12416458905)) (lf 8707800064226900869260) (lf 3490077) (lf 94566321848348)) (node (node (lf 11879653541) (lf 792721504877281294) (lf 11879653541) (lf 11879653541)) (lf 118761685827734) (lf 3219847) (lf 139646433181724)) (node (node (lf 12819308711) (lf 12751994942) (lf 12819308711) (lf 12819308711)) (lf 13134568226422340206660) (lf 95666437521454) (lf 117656066375710)))) (node (node (node (node (lf 1204363) (lf 126452159528990) (lf 1204363) (lf 1204363)) (node (lf 103916399583387) (lf 6789194543922755797030) (lf 103916399583387) (lf 103916399583387)) (lf 128108541313192) (lf 1144009971790233646)) (node (node (lf 7600842263877932630150) (lf 102262098362426) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 8486466154191170060422) (lf 1040507) (lf 8926462052)) (node (node (lf 51131384569869) (lf 139646433460314) (lf 51131384569869) (lf 51131384569869)) (lf 122609439694991) (lf 3473729) (lf 126450682724380)) (node (node (lf 103915728511117) (lf 8560280120191559106574) (lf 103915728511117) (lf 103915728511117)) (lf 53332555816989) (lf 8926003228) (lf 927837185984806942))) (node (node (node (lf 581639) (lf 94565517000748) (lf 581639) (lf 581639)) (node (lf 35738221977645) (lf 114362363281476) (lf 35738221977645) (lf 35738221977645)) (lf 130857723052202) (lf 8926494784)) (node (node (lf 11879587985) (lf 8322285632) (lf 11879587985) (lf 11879587985)) (lf 15638012101) (lf 17114710206) (lf 139646433361927)) (node (node (lf 2617548835) (lf 126452159676518) (lf 2617548835) (lf 2617548835)) (lf 62128917192777) (lf 3490139) (lf 6040322076)) (node (node (lf 91277957943850287122169870) (lf 107762072190996) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 53332690001951) (lf 95666571690014) (lf 927843783054671902))) (node (node (node (lf 1646737) (lf 102258876825652) (lf 1646737) (lf 1646737)) (node (lf 69823350956091) (lf 127558113624156) (lf 69823350956091) (lf 69823350956091)) (lf 8523735143) (lf 1035941172919189582)) (node (node (lf 14429642899) (lf 112156629221452) (lf 14429642899) (lf 14429642899)) (lf 121510062301387) (lf 3244301) (lf 126450682544156)) (node (node (lf 1384489) (lf 792721504743063564) (lf 1384489) (lf 1384489)) (lf 1810629) (lf 3375473) (lf 1144027563506122780)) (node (node (lf 97318524526761) (lf 122056126218266) (lf 97318524526761) (lf 97318524526761)) (lf 53332690051161) (lf 8321744901) (lf 112156226453534))) (node (node (node (lf 1155085) (lf 126451891093556) (lf 1155085) (lf 1155085)) (lf 11806208975238779568176) (lf 13577312605488242360368) (lf 8926396506)) (node (node (lf 32437673631771) (lf 1144031961552781398) (lf 32437673631771) (lf 32437673631771)) (lf 1695823) (lf 3227941) (lf 963865983540641820)) (node (node (lf 15637815465) (lf 10738581518) (lf 15637815465) (lf 15637815465)) (lf 53332287348809) (lf 3441021) (lf 8053850140)) (node (node (lf 12752191654) (lf 999907979665588294) (lf 12752191654) (lf 12752191654)) (lf 108203214782563847118798886) (lf 927837185984806917) (lf 7516930078))))) (node (node (node (node (node (lf 286731) (lf 126450683084830) (lf 286731) (lf 286731)) (node (lf 66524816023605) (lf 13959954512) (lf 66524816023605) (lf 66524816023605)) (lf 130857454854310) (lf 95666572050478)) (node (node (lf 112711552835723) (lf 102261024358458) (lf 112711552835723) (lf 112711552835723)) (lf 13356277955) (lf 679987) (lf 8926298208)) (node (node (lf 12483518610) (lf 1144031961553010774) (lf 12483518610) (lf 12483518610)) (lf 100949364644900102929465414) (lf 3522861) (lf 95665028186140)) (node (node (lf 11745468587) (lf 91268994875406) (lf 11745468587) (lf 11745468587)) (lf 14564384921) (lf 3383707) (lf 8053882908))) (node (node (node (lf 172037) (lf 8322482206) (lf 172037) (lf 172037)) (node (lf 104466155389082) (lf 8560118009296671146032) (lf 104466155389082) (lf 104466155389082)) (lf 892971) (lf 6711312391)) (node (node (lf 3288473615) (lf 102262903799866) (lf 3288473615) (lf 3288473615)) (lf 5436416069) (lf 1711436586065559612) (lf 139646903238756)) (node (node (lf 52228882915343) (lf 8322416736) (lf 52228882915343) (lf 52228882915343)) (lf 8191291231262545068174) (lf 3227975) (lf 102258876825628)) (node (node (lf 8707655931444491223180) (lf 828750302298963988) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 53332555702301) (lf 9060433948) (lf 95665833492510))) (node (node (node (lf 79791760605869320014184452) (lf 95665028333614) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 68723839311901) (lf 8560280150977884684358) (lf 68723839311901) (lf 68723839311901)) (lf 7584194605) (lf 112159112298572)) (node (node (lf 10403094675) (lf 126451354222656) (lf 10403094675) (lf 10403094675)) (lf 5302231115) (lf 3514795) (lf 94560953024540)) (node (node (lf 55528894341157) (lf 936830092997951508) (lf 55528894341157) (lf 55528894341157)) (lf 114912791199888) (lf 3473761) (lf 963882476215304220)) (node (node (lf 8781505959783715651750) (lf 990879889018814486) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 69825364451415) (lf 113258757996574) (lf 113254932676638))) (node (node (node (lf 1138699) (lf 7516717108) (lf 1138699) (lf 1138699)) (lf 69823216705583) (lf 7449731119) (lf 113258624155726)) (node (node (lf 5972893717) (lf 113256140849230) (lf 5972893717) (lf 5972893717)) (lf 130306960662733) (lf 3260687) (lf 94561490010140)) (node (node (lf 3825606697) (lf 10738565132) (lf 3825606697) (lf 3825606697)) (lf 52232775721031) (lf 3252619) (lf 1144031961552699420)) (node (node (lf 97318323159184) (lf 11812470832) (lf 97318323159184) (lf 97318323159184)) (lf 1585320401457348696) (lf 783720902088310828) (lf 113257214492702)))) (node (node (node (node (lf 1138821) (lf 139646433230878) (lf 1138821) (lf 1138821)) (node (lf 1531963) (lf 14899478622) (lf 1531963) (lf 1531963)) (lf 62129454243941) (lf 95666572132398)) (node (node (lf 1171471) (lf 7896125300132025040954) (lf 1171471) (lf 1171471)) (lf 1630279) (lf 8523800679) (lf 9060614240)) (node (node (lf 51129237069845) (lf 139646433230938) (lf 51129237069845) (lf 51129237069845)) (lf 122609573945543) (lf 3359035) (lf 102258474123292)) (node (node (lf 12550791339) (lf 7674701296663068655630) (lf 12550791339) (lf 12550791339)) (lf 104576584825608357357961242) (lf 3506559) (lf 8053981212))) (node (node (node (lf 1220741) (lf 837764092583641132) (lf 1220741) (lf 1220741)) (node (lf 35738222026781) (lf 7010609525898806263864) (lf 35738222026781) (lf 35738222026781)) (lf 109412288176133264657432618) (lf 102263507386426)) (node (node (lf 5436219409) (lf 117655261069376) (lf 5436219409) (lf 5436219409)) (lf 7047094345) (lf 14093884496544902529118) (lf 126452763689062)) (node (node (lf 52231030431759) (lf 126452159529060) (lf 52231030431759) (lf 52231030431759)) (lf 8781650092016033906830) (lf 3457359) (lf 102261024309276)) (node (node (lf 1433647) (lf 990879888884596756) (lf 1433647) (lf 1433647)) (lf 1826911) (lf 8926396444) (lf 113254932578334))) (node (node (node (lf 1646727) (lf 927837188266770478) (lf 1646727) (lf 1646727)) (node (lf 68723570745373) (lf 8560262142076933308496) (lf 68723570745373) (lf 68723570745373)) (lf 8389500973) (lf 112159112495180)) (node (node (lf 83417800140907063963435012) (lf 139646433361984) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 13758980291) (lf 3211529) (lf 4295213084)) (node (node (lf 1368103) (lf 936853182742134846) (lf 1368103) (lf 1368103)) (lf 6107586579) (lf 3457381) (lf 112158508154908)) (node (node (lf 1450033) (lf 127553416003606) (lf 1450033) (lf 1450033)) (lf 69825364451359) (lf 9060483102) (lf 126450682822686))) (node (node (node (lf 9597722763) (lf 7516930100) (lf 9597722763) (lf 9597722763)) (lf 17114325179) (lf 17114718415) (lf 117656670568534)) (node (node (lf 14563877015) (lf 113257751642190) (lf 14563877015) (lf 14563877015)) (lf 130306960629901) (lf 3211543) (lf 94564040146972)) (node (node (lf 11879653543) (lf 127552744914956) (lf 11879653543) (lf 11879653543)) (lf 122610110881943) (lf 3449251) (lf 7516930076)) (node (node (lf 31339638464533) (lf 990895282852692028) (lf 31339638464533) (lf 31339638464533)) (lf 827491) (lf 94566926286892) (lf 117653784674334)))) (node (node (node (node (lf 1138823) (lf 8322318366) (lf 1138823) (lf 1138823)) (node (lf 94905178115550791936065562) (lf 96768029491236) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 108807751488355205353373736) (lf 95666572296238)) (node (node (lf 81605370723237347941498886) (lf 1035930175722438714) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 118211393151171) (lf 1693419988264484952) (lf 126452897726564)) (node (node (lf 33537050976269) (lf 8322416730) (lf 33537050976269) (lf 33537050976269)) (lf 122609573945487) (lf 3350935) (lf 6040223772)) (node (node (lf 103915728511147) (lf 114358739402766) (lf 103915728511147) (lf 103915728511147)) (lf 1810525) (lf 94567060045852) (lf 783720896249823262))) (node (node (node (lf 122887) (lf 837764097012875308) (lf 122887) (lf 122887)) (node (lf 68723570860085) (lf 8191345265104976052286) (lf 68723570860085) (lf 68723570860085)) (lf 1958091) (lf 8926265408)) (node (node (lf 10805715085) (lf 6711672896) (lf 10805715085) (lf 10805715085)) (lf 14564270279) (lf 115457101795695841518534718) (lf 9060712560)) (node (node (lf 1319056) (lf 126451891175526) (lf 1319056) (lf 1319056)) (lf 62128917192783) (lf 3391835) (lf 102262634922012)) (node (node (lf 26941189316623) (lf 8117306064141126238228) (lf 26941189316623) (lf 26941189316623)) (lf 53332690034719) (lf 9060712476) (lf 8321925150))) (node (node (node (lf 1646725) (lf 95665834033198) (lf 1646725) (lf 1646725)) (node (lf 1564735) (lf 122059750096976) (lf 1564735) (lf 1564735)) (lf 8523751535) (lf 113258623926350)) (node (node (lf 10256524826167014998022) (lf 963882478497087564) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1679437) (lf 3326217) (lf 6040043548)) (node (node (lf 15503515811) (lf 6051198665889813790732) (lf 15503515811) (lf 15503515811)) (lf 1777861) (lf 3359083) (lf 1035941170838618140)) (node (node (lf 62126769446957) (lf 10738679834) (lf 62126769446957) (lf 62126769446957)) (lf 14967029966) (lf 8926396446) (lf 139646432968734))) (node (node (node (lf 10403045515) (lf 126450683117620) (lf 10403045515) (lf 10403045515)) (lf 35738356260913) (lf 13577312605488510992464) (lf 8926298202)) (node (node (lf 14563942553) (lf 117655261102166) (lf 14563942553) (lf 14563942553)) (lf 8707854109071898132620) (lf 3522845) (lf 837765192095219740)) (node (node (lf 12416524453) (lf 936836692953399310) (lf 12416524453) (lf 12416524453)) (lf 999917878962077846) (lf 3375485) (lf 6711672860)) (node (node (lf 12819308695) (lf 13154648132) (lf 12819308695) (lf 12819308695)) (lf 13134568226422340206628) (lf 837765197128482862) (lf 1144031961552699422)))) (node (node (node (node (lf 1335435) (lf 1144040757645852702) (lf 1335435) (lf 1335435)) (node (lf 105015911211163) (lf 8560081975002093977638) (lf 105015911211163) (lf 105015911211163)) (lf 128108541313192) (lf 8926003252)) (node (node (lf 927837190414786694) (lf 102262635233338) (lf 927837190414786694) (lf 927837190414786694)) (lf 8486466157489772093574) (lf 1007707) (lf 8053882887)) (node (node (lf 10478164998020038606868) (lf 126450683117664) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 131406606491847) (lf 3522881) (lf 7516618780)) (node (node (lf 130304812916909) (lf 122055320911886) (lf 130304812916909) (lf 130304812916909)) (lf 68725718605901) (lf 9060220956) (lf 963865983540641822))) (node (node (node (lf 1171591) (lf 94566322405420) (lf 1171591) (lf 1171591)) (node (lf 35738221977629) (lf 8560262135479863541828) (lf 35738221977629) (lf 35738221977629)) (lf 1941613) (lf 139646903238720)) (node (node (lf 14027071633) (lf 139646433230912) (lf 14027071633) (lf 14027071633)) (lf 14564335817) (lf 17114579134) (lf 8926494840)) (node (node (lf 11208532131) (lf 8322482288) (lf 11208532131) (lf 11208532131)) (lf 62128917192721) (lf 3539291) (lf 6442975260)) (node (node (lf 97318524510351) (lf 114359142055956) (lf 97318524510351) (lf 97318524510351)) (lf 69825498701903) (lf 9060122654) (lf 102261024309278))) (node (node (node (lf 1384601) (lf 1035930175722176564) (lf 1384601) (lf 1384601)) (node (lf 35738356146207) (lf 127558247841886) (lf 35738356146207) (lf 35738356146207)) (lf 7449927759) (lf 1035941173053407310)) (node (node (lf 963853893275631750) (lf 112158508269644) (lf 963853893275631750) (lf 963853893275631750)) (lf 114912724082829) (lf 3260685) (lf 7516438556)) (node (node (lf 3288670247) (lf 846764700271607820) (lf 3288670247) (lf 3288670247)) (lf 1810581) (lf 3408241) (lf 117653784674332)) (node (node (lf 97318524526737) (lf 846766900637040676) (lf 97318524526737) (lf 97318524526737)) (lf 53332690051153) (lf 8926494750) (lf 112156629106718))) (node (node (node (lf 24740957921293) (lf 8322416692) (lf 24740957921293) (lf 24740957921293)) (lf 1441187619047702584) (lf 13577312604388730732592) (lf 9060614234)) (node (node (lf 50029859676187) (lf 1035945570093285462) (lf 50029859676187) (lf 50029859676187)) (lf 52232238784583) (lf 3162407) (lf 95663551791132)) (node (node (lf 15637881001) (lf 6493992582353198022670) (lf 15637881001) (lf 15637881001)) (lf 66526963769431) (lf 3473789) (lf 8322285596)) (node (node (lf 12752191638) (lf 13288865862) (lf 12752191638) (lf 12752191638)) (lf 108203214782563297027211302) (lf 927837189676056622) (lf 8053800990))))))
set_option maxRecDepth 524288 in
private def p14708 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb2c1c6456d85920e422b3c185043115960be841e864f11bc25d409f8166027a14ec437064d0a1e143829c893b128456941bb893a06ea076cad901d9158e24d8a6c8ab7124c55c455588862a3a28fc3cb0a3d15462508a7888c31274230454b848a2b6a2a0c4a114e5036601c80d8893f127457043f5893e2b1a10ac4a104290fbe1f783f4819f009c06743fb87e20fea0a4c02902910a36015828c810b00940424081804a0202041c0250105036e01c80da81af00e406b40d3804e034a049c0370125025e01b8096812b00dc04a4155807605520a9c03b02a5034601380d0852700f41494295807a0a52259c49d096514a62c385508a07156c28144df8ab6137a273c55b09cd149e2ad85288a03159c28044f18ace13c2275c56709d514862b385268a0f148428344f98a4213e227bc52109ed13d62a584f4885f159421745378aca158a295c56f0ad9142e2b7850a8a2f145c29545238a821552282c5410a0913fe2ba852289af15cc27f404789ae011a26ac4d5008d133e2678046899b133402343fd88aa0fc41fe4395879e09a40818213090e127410a842d090a10ac25b85890af614dc1ca4a81893a2ab2108c4a10421086625082188427128410942178942085a251c49b094512a624d84a894d3126c53444b7893a12da1c8c49f07210e5624f8394871b127c1c6438f893e0e3a1c9c49f07250fde1f783f694ff00fc55d458588e2161253bc02f14fd21260178a8082b7010c0ad429d808a0a7214dc04505350a7e022829e811700b404540d5805e035204ec03f0139028601f80a081bf010406f409f807e027a04cc03f0131026e01f809a811b00b4046414b8062052a0a6c031029920fe24d8a76905b20fc416884903a620e2416c1d503ae20b241fc8cd10ae074441f41958896051c0ca4aeb95d60f0c1da880095d724341e7880c938f01141bb446188c2123c25b413b81ee04ea4bcc9d3138e048c4bc4ae9802e0064082450f8936143a560cabd0a9b298c2a643ed87da15e6560857895cf1124252c49b09492b960c581a6954b098c5524a6594ca09fa253c49b094d29ce0c28a72832f065c21e4ae39366259c08589d695c30d341e3838e8a5f15942974ab7878e12ba4afc95f02162742287cab70a1d2a9624d8aa50949146653d85188a9f15942a744d18ace13440234ad595aa011a56fc5530a752a661cd8a9895bb2b6c41a823710612b6e11c824b10b913a62ba84e881b3030c06c4ad98082010c1014833847e090c41944e18ae6138226dc57509b52b5e26d857509dd19e633c867700c91a26343868900c902fe05f813a95ab13442b3853089fb159c27e46a98d4e1aa40324109816a0192083c0f900c90076084801d020d2b4e10a8515072903b610181fd019203b406f4ad187520fa2567c0bf027201841a44a9d88e22a7228ac5150a4214fa566c469097914ce2b78532959703040324ac98a4214522a9c5650aa512c624e84b1090a0842561ca7b0aed29f6250825b02062b0c109842d14f92b1e1a683b107192b162508103076e0e420f3c06303cd2b0e12d8a66958315ec2a24abf8aee14b62c3852c87ff0fc41ff4abd891e11742574abb8166026a55cc29107f52a562a48a9495130b34178416d82da011a2c2c2710981156622b84ae885f156421744c5898a15e2265c585099615dc5444ab7899615dc2524ab5831e10f229ac49f0a922a5429a84cb0aee128a559c5870a692a5624f8391071e10a454a44b5893a12d2558c33b07d12abe14c8136955b118c25a4aab8936113c12281d109522aa61408aa78af215ec28d4549893616142c484cb098a15dc29b8aa6898f131c2a44aa78722109425141e3819204120f0c1e300b6078216ac26f09850b4e16a82d300452a964fc8aa3893a123c22e84b0954311ac14c840a953f0b345434a9d84e212f254dc2730979155e2658557085d14f6263853c95330f2c24e84a30aee132c29a85850a3d2a5e2bd8536859f0b441678022868f0d1c29b41c1838207921fec40f07f92a5624184ae952715e42bd855e9523298c2ae4a8788a22a1a547c49d0b0a132c2bb839f09452a3622b8a8b893a12c24fcc9f90b090ffe14883fe89a7040c4ea41bb896e134c0dd4a89893e0e8c25344af893a12ba500c18503aa06ea4fdc53513f3161c2bb45098aca1422269c5090aca16320b6c55b09a504fe018816d027e052a152c2a513f60a8c50042a5854a0ab44fc4a87831610f2542c46b059a10f2541c04302e20192540c0c701a929fe06380f101a90c3e15a830f069111d65088475140d0226016808889f715d427d40f581ea04e2255c49b0a1e144c26584c70aee14f41c88425095529f6243839285830b040324a7b8b0e143a1a3c4c50b110d0e1a1805d068d24ee49d881894c30744530451f893a118c16584af09060e32264c4c90a3d29e60818218927724ec49b4a77889e092c2524a758b1214462bd851094e707a4108493b927624e2538c18f044129be103827e927724ec1d4878a94db085421384a4927724ec24483c3093a29b42bb84cb0b0a12cc13188c694db24ec24e84a70f16091c4634a6b893a14d429b84cb098a15dc2c484a3084612ba534c44d0949299e24f81030429299628c8a638b0e1612530c243050104de2368159081504d609a8059026d106e02c805f03cd106620c80630835) (q (ReplayFast.packedGroup 6 0x16c1a44155951e0c9c0aa8a6114cd05565478aab02aa0cfc1ef4155951e2aac266815506760f7a266c33707bf2b3c5034155951e2aac25f8155159e0a565078a0707be28320aacacf141e281c56781e103260d9419e83e1141205540f280b90166259c4be8025006e01a404284dd09b214842708095012e04ac4e4837113fe07dc0fd829513d6278c0a8835509a105560ae817b02fa05d40b789eb142227844f18029027a00ec1aa84cf099a13ec26b81498292103c0aa435581ca0d544d94acf817a2c6c0f24aab826a279a05bc0b70275299e56789e694c303041a4806303c927962218241094923de2368159080d1d2e16f82eb087903460bf81f28187030c06840cf819e0014040409780d2025a28bc06f0162026a258ca6314f612c21cfca8b14ea0842023c39f07461d2a006c16d008e13cc28b80db001a0a4a456c86b107208cc446487f8a5612622b8c3c716210dae246837f07620daa2b4c489093215c42b4854f14c60fbc2118a8a8a47121410844d5814e2792036c06d0129105e0548974856713542918416850f0acc14348358a56162a417c82f045608cc11a86ea905f20bc374823f106920be124823d0e4d152e56e854b046209044174859848a1c42427c24d04821baa41dc44f095113be4fc84a6897311ac0ab840a826f13a427740a180e2041203fc07f01422164427857714c604da168c33311a90286050807f11ee242442c8397109e16042638b031229028603f8859026a1dbc42783ad0b0613241ea88e9153a214412f809113ea29844be84b9107602841688a8690b301fc459413792320f641ed8263157a12d44898465053204dc428484f922e1dbc12384ed95ce244226fc4df09d916460f4822b0425151e02c81e48a1709b40c7822689d71224259434f8a8e0fa210cc4910965034e06480de80ff0d3c1cb84eb00fe249c06988a70206096c562838f085a10a41658483090e0d3410c88f112062b241ea8591096e250a069c34f00fe034c4a18263026a1e4407f8b3b13e608fc43f40d380fe13ac5978397071e2c84456407f89d601fc069807f09d60d3c1cb8b2b16620e44243834d05962c8c592407f89d60d3c42783db00fe03ec285825704c6097c113818f10b1142e1a784eb109e0f6c03f80ff0a15238e24184290719142e1cb8b3d0f1e1e1427ac48908922cd203fc2fd072e0e4421282c505922a5425188e30afa160428584f5098e2cf412f885908e62a1c03f484f869e0e5c137884f01f603fc113818b031e1bc4383825f1555213e275834f072e0e441658a6704be22bc35e846f109d299e1cb8b3909d70e5c1a7853d09d6163c256826307b20f6c5938abd096a24e42328a66964f163c2c08881896a108c25144eb8a7a16042758943072e22043c944eb89d62cac58f4b238462096c5914b1f826a00744eb44eb89d6211e1eb884188de1af613784bc89d714f42c084eb0d7303ec298c26f097a10e411344eb953a0f541a7839704de2cfc478885704be2c7a1a7c8cd108e233c1cb834e8707122459a434f8e8203fc54a853d0b022ca443343418a7e14f4564858f168d06ee23281ba841311ac14c840483e70b0c2104145828e0fda069cb31090e0e5c5958a950f262c9c454407f8d721af43c989411252210407f8ad1049e0e3c1f382ad023e0484243834f070601fc1a0853109d613440698209028a07ca5a3c269096a12cc215848504312d161358a9a95a708dc2a04a9b88ca12d2533c299026e215a423c847119922be2388a9a915b0e5c1c882cb11e1211e569888b020622bc25e846f08e2211c13288ac915f2b4c445810304ae09cc4238185115a0f54457834d166214fc5648a66915b211c1cb8b1f1159072e0c381ca9687061c21e4a6794ce08ec3a04b418206085a59fc4a7094608a4110818b10792b4e13784bd087211bc1138a9d15a6211c4568135012225f241ec449089e20f259ec8cf0f2604d407f8b3c96730e44165838f069a04d459c8b3b967627d259ccb3907aa22b459b8758967b091c4fa89d7043627ca59dc21b13ad2ce64578763166f091c4f94b35894627e42594b27847604042558217164e129a585c46b16152cce22784a296630e5c595838e965f03fc3c84b2d94d62a52440cb2911012cae08180ff0e692c965928890965309342534b278aee10b45598390964b0f544494b238956084a590c34d07aa240a58fc2cb01220e4409884f989f214fa58ec2cd07ad2c6e02f813294170e745054b1980ba04e258bc21b00392c56239843c9627062c1104ad595aa0d02588c48916092c3e22484a2961b01cc0444b0b85320c92584c46909752c1e227824509492c16535838d084a10a425189f9095d2c0e1bf83e69603298c1c68429095d2bfe29e838e95fb27e42524575874a29cc19985750b012bee561821295f311a4205840502e6108257bca0713fe0c044be4af58b02128a579ca9707192bc612684a88a5314a42b44aef941227fc1b489c895db01dc04c456b898a15aa570c41109312b6e0bf841e8a0b135428281528a730dac299853895b3058c2684ad380ee0282563ca11141212544f54abb80ee29fa55cc07701352ab61cc82c907e92a3e23884ba94f311c42604a73874a29b622684a28b0f27ec2534573889a0e7c2b989fb094515ee1b683888aeb131c1f24573869a0e7c164838c8adf) (ReplayFast.packedGroup 6 0x98c1e784b490f713f41a683c715e616220fec15911ee07f42068205093113060ea84c087ef11241fb44e988b613a2427c45105f121361e783a301fe2a5214ec01f053920f61f781f88a0f1a7c0bfc17f0841130622b844103f21054260439f8d7a10e41cf40db8aee10ac06d449d879e040c25a84b3085610a4241849c803f007c010810489c7138c23c424b849606040e9883f032b06542838582899f2bf4545423386ce2b0c569408583d208cc267403981760212000c03900011496221852489d3110c27444b1845a12c22adc4890ab5025e16180968a530f04294407f875e01fa023c39b008d1e7e125884e82db05e40b640f7888203da1f8c45f07e1135605484d4882f02bc20b46f7888620f206cc0e101b101e61a186f6807b02cc03c4037806e00f213ec22b03aa09f21cfc26f044109f612c827d0e95041e5648583094d036e53d821080c704041c8400d8846109c1cf400382f6041a000c00d0006000406d405d80c601740f2478d816a0c5c55c478788e60ca23c1c0b909b51de60598aec8bc72be420c42c182fa0b02045c0bb011515ae120820715ce15ac570452583ae2c1c27fca9308f513a60ea84788147017405141bd88b606f226dc07101110b960a38a148187038406140db89e6036a045c2e5011506b605d84e8834b0c4c04d4083834a10d40d6406b821601ac041432587aa0c92261c5e50bc60192067c2bf071101d626d80ce80e701cc03a843c81a70dbc07780d285431b4c36b83cb0dc90a3615f834a850b0a841428293051a13fc292432588de130a037c175059a0c940ed847300dd1d2e11582590a8112c612e818309610af60df81c5087905b615e84208007149c0b68003052501e603c81bf01390b0606082c08e0b104c46040b1816201be0378098835700c401681aa89d30ba404540cf89d2033a381c05b00b2083234fc06100c6083219ec441067918ae20788c88c4f104c20a878281d721e4208887a818b03ac0624601876217f61a6838e8ac31e1c3c7840f0f19102615f80a306910aee15d80bb05ca0d2a201c779081e1dea1b0c0ff11290a1e060834883f3115c2448a8a807b00e44b9803d132a00ec4c38287080626840fc813f131a260c1b0899906ae0d6c4c9840912e10a1e01d8987007a26540fc898d050e0dc44cc813f0ac2260c1b089a0850f263401d8987007a26541438993027e260c2b089a106c20fcc4cc862706b617f22b0c173057210721b0c561092a264c31583610bfb07bc4b840c5818a03522b0c49507e61a7a204c1ef07e6189a09dc16f02fa1022079c0f3109102f605e813a86870d0c383454789220d342a3455b95fa12ba2a3c39b16090fc61f8855a89bb078409a84dc8a430f5419343438dfe148437e834d0e16110c1a185468a672c1c54984e0892f12341cd837f06d7128c2b5849686870d0c38686ff05961bec237870b0e12148437e848d08860d34380839b06fe128c2be85330a560dac24b828f081a104c20287048a8f1c041d8839b094627ec1c645218dfe0d0c3868521075e0f5438086fb0e1614a619b84430736128c2c084c707d114861a1870d0a3309bc25f4505882a1c0a27ec491156d0d0e1a18700899b105424b41eb83d60fda1a1c34309121c221a1c457099a12bc2c484c506861c2a27dc4970a520fea271c4990a561582270c44703ae11e226ec1d713cd13661d68a0c89af04d4268c01d0206275a13ec51904f9133e0c18210899b0ed437f433d88ae122420a833d1515130620f858c8687110c1a183a909450fbe43f858a8687110c1a184a281ef10541f740bf81ee02fa20fc53708f10d9e11b84a486ab131c1f3434387361bfa19eca9108ed0cb649d892285f701bc05880890116145c04c82f7859a11cc0ec42f388da071a15ac431086e0bd214fc2fb08660bca14ec1910449066621a843b05ed05d614e832c80cf04d40338a0e81bf22bc0f2409781be107a033c09700ce07544578327067a0f0419e83b90f3d019e09a8067115e05d2033c06705fa025c584829f03320d2406080b5145a0c144c5419980ce0cdc09a8a0680cf04d403382d7067622bc0ba8a0702ba279a0bac05d00c607944f3415d81820d2a051c0590711019e09a80970146019a0a4c0bb0691028e4f380b90146281c1f08a09115e0794093c06301bf017c1c440a3915e02e40f081e514c20664031846f010b1d2c1a54067826a025c584806701460cfc4f38967140e02944be834303ca2984031805f02fa05bc0bd8313071228444f189eb13fe0ad45044067826a025c555806712ce25f404281270256275c4e480c9115e037c09ec05f0a8d021603480848017035c0058152810b025427184db010a064c45781e080cf04d44b380b3068607940b7817502fa05740f08193026a28444f089e3027a13740428067013104f627e8501027a05221a1c4710386130219ec84d077a1e7215ac367092a0fe447f415581ee2c640aa41db886210dc17b41d988a22d0a0aac0f70711025e09a8155151e0c9c04b82b503b607640ea8a07141e0a5423a8337067a0f840bf817302f217f43008a0913d6278c4f0813d06aa141215ac09702aa2c245038a0f08ea0f8450482c3083d025e0aa81d703b60754193834305ae283c15a8349016a02ec4be896700d2021426c84e101260f0404b42b5856a0afc1b943df80c6))) (q (q (ReplayFast.packedGroup 6 0x1afc34e844901b6199454c86808d53015402b842100a601440998a108c5b00bc018805500ae22bc36186bb0d521a9c21086b30d8a18b44e18a1b03e207bc43f8ae68d6722bc361848b11ee1aca354c05300a2015402b84150d51190e22186988c4b11c425e4623888612a227dcac5085a13ea2f7c231167114364d7896313a5141e224844f0bdd10ee32383b50c8510de3168625076a188a1f7c043007e10ec21b81cc87a70fbc1e783d30ca90fbe2e383cb0b95082e39a87370e1e1c9c103873104a21ce420a8241146a141c51841eb882a115c22484890ab216342ad83ef0a9e07aa0a9c50d0415035e0a980d6921702cc48548e185fa0efc473474f847212a2358c059069119ee33d868b07361ac2023c0470e9e0e741d088e08e9f011c3bf83990e9d1d263b983a50e91237e1d383a911bd242e0e18aec92031044207877c91df11e4549892c8ad7122c2b541078596041a299c4550a65232e15f83489177275c0898966914b22944d94109857e042243fc87f0af9229608c896684472bcc111489f8062278242ac1d103ae184a41ec231095115c61a68570904329444cd83011489138e4cb8305860a290a24cca5714960c044cf441f92da276c08589be84ef11a428142758886115c2448499083e09d413b84e2883f12642218457091207e441e858d04f6107a24cc44309321292405c20715851ffe21d8435164d1e3e3c787ff0786246a3c7c3b5076e20a23bec91507ff036c3c7839d11960ffc4a0877d0b121314583893e87ff036c1ff83b710410ffe40583ff1196227c42a88a4913f036c3c7839d020208bc53f84ab127d2156298839f01f604d459d43ff87fe202e457885487ff202c46540f58e0603d21fac2cb07ea2b7c1ff480b84be20823bec0db076a1df413188208efb12d42598aa315021194248893711de2154557890087a312441e884b687ff124c1ff40db81b6242a203c48f096d036e06d892a820f0f341c840db9016101c44f88bb04621df429e80db020e29f2287c50f042d1df6203889f124a22ec117877c924b24942c0892b125b110c25249218a7a163c29f8ac910e7097429143ff88be0ffa203c4071241214e09a89f2881707544c38582880f24ac224877d10e6242c1d18af10aee2acc4058135080e213449644079176101c13789f4880f097c20340db87461df2006c487090608c412e800d1656036c2524407915e214a0bcc40b02f2101a3cbc1d70f2d231e20a8411118d13ee0818b41090e0e3a246c48d0522117c27d44a189422c922bcc57907d128ae51583f3142d23ae1e088ea8af315e458744fb882213ea24cc457091215fc2be85770a6e14ac5318479093209e40fc4a8b88ca2a2a41acab316011336244849f106a133254dc26115352c2e1e18b4489730a6459a8b0b097203741694523896a12cc2158522969b04d45a5c3b713a92bd6207881a95bb27e45734aa788ae12d24c5cadd08ed24d619b8af8857327ec5834179857205e42104897954e2b0a1b5c48b0886104c1b5487b859621ea098c25f02612226117898a87df12241f7849e90bf104c20789348e671ccc44b47c1862a10f2399c85f0f821ccc07f801d111208fc09a825113a129961318a6509d5137e26f80c28a93152454a84b50a7a108c57a4b4984c60f4c5404b47840e126243dc46310f52d0e22b887a8a030eec248855889e30e6c58741db83b60d4415a400b89e214040054b15833a1e0a460c18f162915be1a683c50add0e5613483948a8f064446044c184c21302225c3b50a8d0516225814490f3104c2088878967f116419b8476967b20742098822945b116419b8a2c95f708c457d84a6967308bc115872295c30cdc23d433d83f2162c295833d07c61332217c44d15c10be621b82f8830b12842328185085d29d623981ca893b0dfc1f24395872a29d424e48f987a223e259ac29906f107260c381c8966304444b34b2b801a133a594c44309452c9e019802d05f12c960c2855687f7104c1fd449f891215621a3c49f068e13f2545c26b1515155e23382c70aad10e625e84bf08de0f5a0d4c43903512c8e1e387f0923f105448f4541846e1502132c26504652c861308b1a91eb0f4447a4b1b88ca2a2a588c4570886133a583c247094d23b658382470e5d239e58888ed07a60f3c47348ed921e0f344764b1988ae156a2a0c1070a8113be2328261048e13bc5454b11901e1fe41e587e4956b11c455a49878992261a583c22b045e1c62579caf3044d2c1610e843c842b096c10a42f5859a0bd257ec11712b5101623484049277075449d4af983aa2be213ec20704f92be622d847a95e7062c12a49638216258a570c2c7085d2b7617f83fa8a07010c022840a82a7054c28184f2850307541404ad381f6142a561c24704fd2ade209848b093129fe12c81850429262e0c28259131529c61c9842d0429299e030805f084128b6220841508ed285623484069333075c1404993806200b4041498b81fa262c4c3498d81fa040c3b9498b8a36144410a498784be0a02098c091079a04c24c1c82303aa1e9a49cc46f05a924c649f8931082224e24b9c415127902e60c58224811b02e40464971886210dc178493b88b611e2491c26d14e123fe41482070f710b9611e82e482e305c40ad44db8176136a179c15905e523260e38a7f0399230600f8226912b) (ReplayFast.packedGroup 6 0x26602b8045007e0b34194846b0f0e022c04c867b091e012c024804d009e056c1cd867f0c0e19e4099868282b7186c35286b70d8204ce135833c81171a4c342808b0bca02760258049007e01040998ae912f1025621884330651015e1ed805707a6025432c80918122026e0258049027102662e5839b0bc102561e9804b009204e404a80910ca902561e980911416168a048c045007e28144bd830113f9015e1ed86930d0a19a41d9805701170e742dc4057808a00fc410405586460c7421e405385fa238447383b3100501460598aed01360b3415e40338f3e2164373400989ce149c04a8009052500c604581ad06c500be4fa827913d500b6228818d010e069a00ac513159214f42c18393002710942544011956629ec53e400f8c5a0144007803100aa169404c809d0022079400a86190d6a199c328863d0026075435185f3028e014c4bf40158022005404c86410c9a18cc31685fb088616944f2857f0a6e2be419b8646802b18b404c85a50026141c00a85f10bce17a42f589e50afe14dc49a85ec802b18b404c80150c2617fc2fc84590a4a0cdc30440158b4a0054016824b0c7100b62d2801508b60264292824b0cb60cdc3434015802618b4028805503ca1694018863b0d32215412a82e4802718b4028805503ca060421d40118132004431a80990c5a00442ff866108b6199c22685a513ca07542bf853708f60cec32b40118c5a00bc309833508b2186422682c700a2015c04c82d7068a00442d280130062015400a83af006600b42bf852f0a6e0c1c23b828f081a0244202815b0c220fe45094033806628f2016c44d094a128c16d802c812318b41f9860c802b18b40178613066a014402b809905ae0d14008801516120a6c048830514ad0246316800f00a2026404e8996805f00bc04883330d19024601786b5089a126c233805100ae026416b83450022003c316809d00aa02444a281b114da15fc2bb842f09420794318898904de06cc4c74091805e02442eb402f80a2015c04c82d7068a003c316809d00620cd40ca802f1302014e04885de805f014c3168051005e01540f2863d03aa26e2029c5a50c5a014402a81ef00a6079431e81d51449014e02980550419065619a844500a2015c04c82d7068a169401780310066126c0ca84a5094600b416d8a1903e226ea016c02f005a00c44ac81f112d106c6016803313220b6c4a94195866a111423382c700a2015c04c82d7068a0044007862d013a169400980550afe15dc297853708f611dc2068195061225141478557080a06c40ad8984832b0cd4222802f006206e40da81b70aae252c4a78947129207d40f7894c81330264008c0110c7e1aec362862d0c3a16944f2857f0a6e13a400886bb0c7e18b430e81d500a201540f28031006628ac35340998b4a18b42678233013218642dd86090bf2065412089e50aee2acc53d82d9064a180c302839b155a29f42fd81810bed0b663168099046617e426781cf005a00c40ca808304cb09bc1284099899e08cc0e981d5001e18b40288099039e11bc2d2802d0062015c31e85c10bd2110c04186370452129413285810c5e131c0c082d90c660d2c219859d06760cac1d78ad08467133c0e785a50c5a1ad43be85a90c76215412082070be208cc31881810c9a16bc44b8a688467169435a862d0c2600b401882330a8210fc2268397034e1ffc32645a98c7618b42d48612899f18b402884ce8b53097c2eb45a58c5a014431485f50c3e0754267c05503ca014c09c89e6899b0cdc1488a42887709444c942d9805a00c457241958c5a21540ea85e68023004435f863d00221ad40ca84c10d45065631680110c3106063168051005a00c402a8451031607940d34011832a15dc55980110ce616a442685cc802306542bb8a63030200442d283b5093e16ca008c05500ae108416c805300a200440078133020a227c33783f314210b660ca8577156619dc2d5884d0ba106560ca8397165206020cac18100a6014402a8057032a0b5c1a5842105b210dc26780da886f0e9419d8a54832b06540c0864f0c42192c21d81ea832b060422b84ad00a60144016803300aa015c14f8331069206542108437099a199433584cf882a1a22266c443005e00c423b89c31436157c0f881ab898a24b20cac05100ae00cc016829f06920bf4017836306f6014c02a838908420d940ca8a5f14820c3c1428a4c832b0604029805100aa015c332866b099a1a220c0c1810d1a29cc2bb8a630c5a184c3be85d709122a2a0c0c1810c9a18a42f884510d3211240d5819509121df20d5c62d0c26098431d41958c5a184c2328233099e18c4114818b0355060631686130c5218ec0c08241107e07440ca86988ab31564340c9f91651148e53d8a63078609a4291467d88ae11e2179c18f04da0bca338c45709c119be017802d006626f44b5810b13b10b66016803312de290416c8a5881db142c557815901d9197655787328c870ed424f462d8c5a1aa420686650c861a8c20888f70d5d190e31686a90cca190c34384150d19190e31686a90cca19ac338862d081a190c2248411153223dc32e46438c5a196c3218a988cd7199420684ad0ce20e6c2b8866f0cd61a6410484130d2919be2068415082219bc104832c8ce319f420a86768ccb103406d869d0d7e199448086ab041219c422586808ccb)) (q (ReplayFast.packedGroup 6 0xbac06580388223017c15f838901de0cac1eb831702aa0b3423781890222048c36586cf0dc609044f94189834a095202fc32b07ae055402f813d05ee079a01cc03900e62c340c48288842f085c4eb40e181c20b4a13cc43105f108d611a8278867b0b4c50842b7856e0eac15b83a110010cd60e1809e823b04744f943338dc61b4421b86d8824f04d408440df824e028c06f432d809e012c1c4432b875a0caa02fc05f02110cae0aa82bd808e2832046c19d01190a4e14982bc861f2294506430983c22a741294305844e094a084c47513cd011e084804686070d4c16742ff882a1b82178c39b0dad0ade3f083a30fb908d61178247048620da070c0e107520b020e9c6e30db21b4c2ba86d0833f00cc37a823d0e45011e02387490ed104ce0ea81d30dd50426099810907560e8c46e410d821a274a056c0ad056e0cd43f24197833e065a0dbc24d047e08d44464111836e044457e89a485cb0b04070844307da12a20d2ca8704a105f60be81a485b7258408c8a0285b31b7436d86d50da6123437041a9886206a2169c6270ac10b3e1ab829e827b04f402e8388858f21e420a887685130a2401142c190be25cc49740e386da028c18740818102268c07189a6856f02b43ef405f858610842f1805f056d0a6e14d87051189079e20d80a303ce0e2215ec79b03a61e62151c2a3102a104c40842b7856e15ea151c41515e90a6e20a862a852707543cb40a7853602bc0534129825227d2070c29301b5020607280e1138901a64be896700d202020d2c03f034902964ba80a512b902a605482a2815b0cec19b87d8815302b405489508547258405289768247275c4be812313910a6e26a841713110a4e209891e851b11fc211847c8517110c477408192ce26cc04089c8814f029c4bb416b814e02ac4a840c39386030c4e7416981760d2a09bc3bb07621dd2061c38906ca036409b80c282cf0adc1b880ef071105861db88ea82bf05840b3816902be28820b3c161143a058c513416182c205ac0b38a1e84f320bc38786e7045a1c42088c10d022225520dbc95f135100160db800484d31b6436f80670d9d020626f8080849f126418182ff132905960b28167142d092e1da875e846727e45994219866e1164165839b060e2afc594411d941a04744b34217941a043c4d94213869a14e42b74211832a2a1a0fac34d07920e3a074c0c70141039e07380e9134d07c6123883503df15dc25341cb8ec20f1c3b441a58166019207ec0fd06c21cba07ec0fd02061da20c7c18f034a203c47e83c9121d06d6166846b065106ce08b89b0834b069447a87f8834b0f3c591418f831e0f0c1de83b711f5063e0c7880307621fda0c7c3bb076a1fba0c0c101068d04c609883b507861f8a031c511152e0404031838f085a06d20bdc2690786040c2a441778aee20f20acc46d031e09b40ac850b01da232403b81cc82af1a0428040d782f605dc041409989120ed42574063873a018a045c237011500ae01583b515fd024e244848f1035002e24183a30301001e1da802b096612d429e88e2800b057c00584e50126001400380d680570ed42c784b3076a163c25a8491076a163c553802b095a0cb423181b301320e743ac8aaf0ec502660d98463085612141da858f154e12b40ab851301321f9c1ed8551146e09b44484099876a10a40d9858f00562a9c256832d08c6119424880ed013206920d9c3b50b1e2a9c0d9846510ad06ce2c78581076a0e6c4404099876a02640d941b9890e084a0abc3b50b1e08641da858f09d60e5c2c0802b150212d421184650946055c49e41b38f4a1fcc55787e6834b21144488aaf1125055e482885b155e23ca015c45d080d00a612c839b0462009a007c209154205cc0ab829908d6140c0d98373166a037407781a5001e0cba013c44303aa2aa42544025804a00a40158027136e255c17689b4836b121c10b4109808e04cc486400f801e04220d9c00f0971000e00780028363003c16041a5801e0b4a0cac00f059d06360078a828047003c0114065801e01920c0c587071d056e051828c82a3003c15f8aca825325f409489c88273113c3a74133873a237a098c4ad11c104be05a81a481db09b407640f781fe04c204ec9f5141e04bc4be40338066093c123824d1061022e262851103d20d9c213821080af09cc23881ca800300fc022805702ea0f64000808b013a17142e58399009601242ec81390676280a04ec08b000203dc32285a7074e027207bc08b000202741cc839d0b41026608183411589022e00080570116173c324868f0cea00fc0228175075e115c07b84730f0e0fbc12b85030d16123c04c84b681ef19d4021860b01ee2a8434540f784d6118404cc5550d21000602b82cd0132011401f832908d6114c04a82f105161e1c0458175075e0bf400085d30bb217542ed8ac101ed00061b280010266185c307849f0a9a03da099c04f009a10745a2858d0a9e04cc34b80f70d5904ce5a2858d0a6e154c01f848f02a204cc35041518882103c1fe8479036e2672099c41314b90006027804d083a0114021803f008219fc30a832d0d360ffc1358411148e26745298a23139615a415180a902a2038c000409980ae011401f82cd065211ac04a82f105161e1c0458175075e02642e7868f0c161a2c13584610b1a153c0258049009a013c34480f701b5) (ReplayFast.packedGroup 6 0x282450783e1140d04463d687d5046e1eea085c80d07461fe2018c071006103e6135838281df0b8c3e040e380b6052a070ca5b139a0da452440df84ce159a06cc111141903061168998817f1f1411587b6816b02d450640b18162283205ec0330e8620e4124886a812f08d404b40b594120f8c50340b18162283a059c3d9141d02c61ee8a08815302a439f40ad815a23b4443823710c902b64508875045622f2054c8b1074622f2052c3a9073a245a051c9b112ca042c4ea4081810207fa046c7b10f9a2034402856b100d020607c87030d3e0634101400587860012037c03f008a05d2009c39b002501ae03583b7078223a2035c7fd07661f9a034c39b00c9004e006825d076a001c4908589071a13140094065894e15dc5598a630a3d018e031825d007b16240034005876a1ff2001c005007a0e141c3806b007e000c191831d00ca01a2001c005070e0e14035803f000601943bc4003807a00141c3838500d602cc01f808d000601bc18d832100d206fc054406f800a02f4040806f057901ae046803d0a42001405e822900d60ebc1b7836d025204641ad80a3014a0c3a051c0bd01030bf41b2835101020eb2046c03d070e0e1400280bd011a070c485817d016208241ad80be811b00f42908005017a08a403583af06de2c5c1ad812302320d4c10b406b807a001405e800302ea0dc414c80df016901a60cb81e080470a5c011403d800a0e141c3803d01b20dbc00280bd000601ac094808d162a0d6c05183ad00d1028e58a8302811b0ebc1bd808d07b612f405181da80d72c5c06c836f075e001405e800306f6048c035808d811a02b40e9835b083d01ae06c836f000a02f4001836505ae0f6c051835b00d500f601f8335007a2aec06040d9800a02f408d8005017a000c06c819d04a903660ed84bb06a60a544738a0e80cb019412a409f838a027a060c09f01530194182406b824602a403540bf94222b8c16940a5962a085a034c0ad049e0cca02fc4430a69000e0528005057e0a1c06083310452036419280bf01c20ebc034812900060e5c02f838702320c3c42480ce81c3001415f828701b20294070831306f1038605f82bf050e057416680e101be05545084003839e0dec08a85e1000607fa070c29908d60cba06cc0bf000a0afc14380c102de2a84198822906f6037c50880e105c902d609580e2814b0014077804102a20dc409d81b1057e057405f80d9016a029413c40d9817e0014077804102a20dc409d81b1066208a41bd839701b1045622184a90afe160429b84c708f60f9422b880e821f0a640da406b9366259c4eb806b139100161a9800481b30b9450840bb967a209a004c0d9001213ca035c0d915ae01aa02fc0bb029205a417582cd062a017a05bc1c102c102d60b3838506ca0aec0a4816905fa020616b81ca80d30c5c05a4005834a00141b78069059e02dc0848081018602dc28b816703ce031410b87550da606240988a0e81870324050406980d202fc15e406985ae00140b382bf017e0d9403482bb02920bf40e54069800a0dbc06280a5050a01a2052c0410192007c0ca8357109e0952034c0bf142204f41048b09021d00161ad81a5026a01a40028109010307cc0528418800b01a4002801d0436049c06881fe800b04d408481f301a205cc0408255022a145c09180a7000901a61ad8135057a0a141448387057e01a400e829f0252030c18782df0292056c188831506f10a7e05a8319153e0952061c6db05fe030a144c285162e01a2142c41903e60f7c052c173154101a609a8217057e01a40a48209067901a609a821713ce28441698209016a283403480a4821f04d40874279827a2842125c24b0eaa0f343b4424b876e0f043a941c182621e041e7876882630edc1e1877480a7014c47381310fd905be0b781c082f70e6c0bd41df88862cfa0eec3b709f5058636b86e5076a1b62039c8e70262058202fc07300bd072e4ff828513ed071e20c833c821f279c08780b5038e2834052806906de283a017c02f13cd02d605a88ca838f071c0e5875d076a1d4a0e5c3b3077e1dd20e3c7810eaa0f2c3b440a58e7e022639e839b0e8501a605281d700d1017e02f808883332a34548867c826f10c421a81c6822b114414f819902da069a032c1df03ba0192086c10d0f0204dc3b3410d839604dc12540cb84f2032c4d781151349032e13c80cb021909e64d480cb13dd046637186e50dc2044e2218b18821f1434087895b02322692087c113021e2552127c2db1355056e02f84da824b275c4e48125141d04f616980cf9176283204bc54b115900e61ad88af027a00e407780cf012d037e161856480730d4c01c832701be093c01c827902b604aa13cc039064e102404b424f80720c9c01c80df16120dec127801d141a09e410d84be84f3044416c424f9612085c16c40df816e037a0f3c24f09c61262088c1111365037e01c80df09760d5c1a9827882572724507812b12f9056e19a8a79013d055604e82a281bf037c0ad809780722c240aa8097021105ae22184ff125902960b580a4834b011c0cdc1351419062616185e2807300e4423801c8237011c26c4111823627ca002c9e712fa272400289e281c70a8c50840cb8236043c4e840a3833a0c2202fc451033610f201cc35b065a028c19583d7059a11bc02f82bf01c60e2407781110576)))) (q (q (ReplayFast.packedGroup 6 0x1c843da886911060e8c077877c80cb1c8403288af110901964418869048e21c426587b5079e0e5443087b5168a2af4421815910f900de53d820f017e12b436786d7006e059c4398aa30da6043400acaaf01a1003600680090db100363e687f9002a1f9400686d9101a019440782d508d2023200ac00d0db224e4407817f0fe21fe400a880c82ff003c046c08d01b500360bf880f0db21efc006880c82ff1efc54787a301b6202413e87b0801b042c00687f882fb20b4555417783ca2aaa01dc03b15b101ce11b872680a701cc029412782020e742fe40bd817a090c11e80330e45028e0518b17024d05b62f7874282d708ec118859e82d3097c140408f8082271a02bc08f00ad059e53d8a6304620f2c439414b89122c420a4c39b03b903d607a813511a6236c3ed83c3016503d607a88af1095018e1da806281eb05240a587db04de03d20a5c14911aa116c45581d511a608a446c816b108205f20a4c8d51156223c0ea87db11121d1a07ac8ab029221b43a3823f01ea27b20a4c25b04be223c491884a81eb22ac46b886d040e03d451740798df21bfc0a0870d0e0201e4009870a82831c1c37f87010282148437d86c90a521c2a0a0c6ff0dfa1c24380870b0886141424b411d8fae1ea40ea882482230444092411384ce06142408a8c82232bb4095410f818a2b8a084c0ff02021f1207bc0ff020d03ce0ac834281df091c205814081d301fc41140b9846202e2068c6dd079e1db2053c0a701a1039e07f898d1135034e1e780d281b3041c27c80f681a71224535884c81a3241c1e4891c819f1fd41e3880081971fec0ac87a08143122c05040b9802205da006c101001902a654e8342814f0f3c47c40a188aa0fea040c19f017901ee36586e304821b3a01bc6cf04ba1b32006c2310019004e1188012805f116c01740278462009a018c3c5042500be12c8a00804b098413586ce801705a40544009801200bc08780b9031a214a004c009005e14c40874009805e043c111802f026a002c17d80090062095c1ed80c5072e0ebc0da83d8801304d4018800b006e0ba4017810f05f609540ce80a705c22a1c1cb850b004a1a7c0fb812301e6042456d80d108020022012c02f001609540ce813504ae0bec0d08024806f0eb4018c031005e002c17d81350196031401b4031821e00bc298802f04aa002c08782fb006204d411483af07b6085c54f80c5062a25c40918359016a033a018c00b005e0bec09a8217018a048c15b8a0c805f043c03d839f00f6002c01780a10192043c1d682e105de0e5c09a82fb07b623040188129162603cc0c682930f06059a018c21f087a0d4c018407b8016043c01783ad0142032400f82e105de086c582808100622ad423480c680630f6c07383d8805f04d4005802f01d20362017c135001601c408782fb043602040178031016a036c5668135011a078c094402f8016043c0408b15043608a409a83af006202d406780db026a01ec01782050d3e05fc0848a65125101ee43281b1117900c6005810f010209540d1807b022221240184081821e086c0698080806300c400540cf8226036a005c00b026a033c1af80ee81e71df441188250fa21e9424484ee81df04d457140598296020a005c059001604d41af813a818f05240ff407b861a0c54582400b821e086c02c83ad001601ec063810f00b20eb4005807b04aa11441ae82f480f7065c18a83db08e22982005c25500b20eb4228810f04360874114801f034e01ec00580c783220f6a005c059075a114409a80fb021e2a7c17a846f02da0424005407b832e0c541ef814a80b304d408e810f043a04d418780f3018e212453b805900c301ec082405980b2018412a813501de02d406d8a67158d06c645f88b703d622e20cbc2e705ba2c120c8c1910979059658e832880170e5c1d7807f0ffa208c0058824822720244068113101d043e128816110a50026577800881df0d241a580ef109d00b60a5802c81cf0c7c1ba40af836227ca01bc12302162832012c9eb02ca279c10b83ad05d2281c0578397004a0b5c17683db05fa0f641d78037036e043c1b7841901ce04240cb8ad4836f048c0858a0d036b048c1d682e9021e106450882a302aa1df441284f51025042e08581b3873a0ea44004009854a26cc4be89c915ee00244ff41b19662275a09dc13b13e501be052892707462422011c06f004605d20cbc1b1032e293c1558a3883630ab40d840e781ce27a407289ac83630a9c1578a3e832f0aa41588a3a831b02f4019883282c306dc0c68160832b0ecc10c419186ba0ad2075c0eb0ef90636117824710c5018e117806283130964140417d82fa234419d88e482fb0cdc168417387720cdc24e417188262ca454981de82df0e742b7400b80162cb20b4c3a9073a22d20b3c2551451058642e823b10d5057622c84131315056e22b8ad3068d03ce18780f3019d05561608930802b12441d183c7069a07c2006c00d04ba00542b189fb02a9019612383a300c905461d182b902a105560dc8a7082a304041d18151084a0e420a8c4a50aee2acc08083a307220e3c21684870a1d009e12c8026829305c41014145882a05120a0c2470c4504f6209828a827726cc08b8966824f27c40d98964823706440a041198536230c463877c8223018435840bf822202fc11882410f55035e06b820c822b) (q (ReplayFast.packedGroup 6 0x12b4396877104da1224599857d0aee14ac53181fd0eda02dc55e409b801e2ccc2bb8a631616009204cc2330131021637786f30dd20ed42448a6b152a03ec28580250dee03e403c40158f221bd400a8742800f003c04d87730dea0e5c05480070b12144404280928153026c12e874281370e5c04d800f0dde08e441d85770a460092049c7230e2e1c7c049872501521c4c2218a99001d02a6007871f0e2e024c3928723073602a4247849116521c7438a8577004a2abc5318b0b00f102a638f80930e4a1c8c38b83b50736156204dc00f02f60092049c7110e3e026c049800f07ae019a04dc46f004a1af409a870f09a21c5a049c00f0a421c7c38b87130e460cdc1d9839b0af21c6a048c1e102f9023e457803583c22aac03c810d024e00d2044c0ff01b101ee0c980bc80cb0e8c0694021804203240634063848e054202bc0f101ad014603b8050809f039c0848800809b00343e5839b0fa9012e0078009097e09bc132800d01fa007409a80ad13a1003e00780ad0e321cbc3bd877f001a24b42bb8a7b0e7e096c07e8590801f003c3c080a90efe1cfc3bd800f0f021c644f2857f0a6e13a41378acd08061dda007c77b0e7e1dfc007871880930e740314035821a1d02007c9e513f2115c0128263169222541e8875f0ea6115c0128263096a0ebc551800f01a1005600a819309b9005600a840d11ee0b4a00ac44703ae19f42ae8a63002a2d2401240158096013422381d70cfa1574531803503322a9c55184910092005439481590ead013622381d70cfa15745318079153612b405b404b84c6009200dc76300921cac3b387610eca1cec025801b07361d7a013c46f153d006e3b28443009e20f4013852d0afe160c0a0853709921d84026801b0dd9013654783af08e20bdc0ec8751058a116419b81330616073c02b404b8eca01342c084c701ea012c0138141151e0ebc5588760809703d40258764809f15dc026c9e50e29012e1d28760803700a400d40498ec200941e184ad026a02ca002c045000a2422022c3b5079e0032021c39b094d010607f83a303e900fe1e18a0e80730b1c03240378f4a1ecc3a587c2806b115c0b04031846206aa014c25b0181009600d86e50dc600c42bb8a630dbe00a403c86e1004a07e2014c029081a00da014c01b0dca1b8c018857f0a6e1b7c01a86c708ae00a201bc03f0dc600c42bb8a6300361b9401c8abc806b00d403c80410d9a1b8c018857714c6006c01b86e4806b010436680350dc600c42bb8a7b14c615fc00d86e504ce1b7c22181131636121406f838b0dad010636f80450dc600c42bb8a6300361b9402082f3008601e2020c04500821b3c0c586e3006215dc531857f0aa6153c00d86e50dba024c5518b2104ae01e436d840f07fa0fdc0a78143026e069a022c6e300361b940e780450dba117403d86df027a1b82022c0f30dc600c42bb8a630036010c372404180361b94371804100f200c42bb8a6300871b3c5908093006a006c37286e3006215dc53186cf1642124436a857f0a6e1b7c274840d04120a82020c2fb006a1b8c018857f0a6e154c00d86e502b209b449186dd0126067436f8a7508861b4c0ae86e0806b1b8c018857714f6298c00d86e5006a1b3436780bf10e500d6371801b0dca00c42bb8a63006a01e454d86ce806b1b8c00d86e5006215dc5318abd006900fe47b86dc8073006c05b403582b21b72018c00d05e22c3c36d402989c21b3a00dc6e3003611bc00686d70d9e00c41668035150e0bdc366807900521b7a01ac01b08de00c401a81350072094c4f940399082006a01ac6cf0dc602fc1228a9f0d8d00c6134801b0dc60f5436a86d7075e15cc368401b8da61b8c36d800d0dae1b84278857f0a6e28b436f400180020842005c00b011100661bf8354802f0e041f340018082003400c8017003609dc01f8045015e00040ba80410b92171c2f085d5077203540b380310121006e00c80170082012c024804d009e17242f084c301aa055a00cc0410bb10006020800d003209dc2ea801b0b8e11bc000401b8082005c2e485d9015e01142664019802e0f62000c0410bc2000400b80af006a0eb2000c043002e010400683a90bb2172405780010072038200bc0af0086011400c8017003600fc04d80090046023c00181e70cc5026e04d80410086058c2f040d580820592057cae90136005c02180d5035a048c12880ae81ab010c10b804b00320352091c331008216fc02085c30bb217844f284430afe14dc57c850b0b79010604d80170032041401f80410245059602183a30b95058e59b85c281c3011402080e0806b011401f816507ad00c6148849308be0b2c01a839b07ea15bc018853b0a7a0e041be852f0aa6160418383f1161e0cdc19c81630b260aca0b3cb290b02131c0b3866d02e2194a0b3c37f02e60dac32f41618962157433840918b960f0404840438b6e167c2d88161008616e42ca8263154e162426289e50b3105862ca80430b720f3c2d340438b62167c021816100f1010e2da82770b5a104c2cf85330b2e1154021803f08e2061c0e481cd039e09c409e816b0b350586024804d035e07540bb413388b22b82093c1d10de10436099807881df0b34228843c811b0ec4093407382c201cc0b6807302c21ce2039c16100e60904118870e80e7058403981610e21019643880651086) (ReplayFast.packedGroup 6 0x4401b888b0956129c2bb8ab3029222e2008c01300ba00ac1d1800500620054008802b0892228a00ac01300ba03fc01583a3002a001400e8031017212a42bb8ab30082016c449889107aa2d3444e4015800a0054009805d0056233c4548793007a017a002c05d0056005401387930746004c0028135033601fc50740278062004c02e802b026a01940218741001e14c41db80fb007e009c29e858115ce1e12013c01300ba15b4083874d0eb2009c12a4043805601740328013009600c407f83b7008613dc090807d023e033409a8a0d0026017407f813500fe2754051808280cb0e6c1d1800e807b00540158449126500c6018802b00aa1d0201bc01300ba0edc45c40318056093402a8866802b01740158013002a01943be401580561e1400a801300ba0f3c3a080550062023c55284a50eb21e2c2bb80ed14c62d1403c4013801a01bc00980050a4201aa009c02b00ba00341cd806f0112010c56480190026095c01e882504de09cc01b40138056017404c85890032004c0318069104a0b2c0218ac907361ecc253857715660e4407d85310f861d2c31287a4802701740158325104a004c55e8a9b0f86206407687a48113022c015406f8fe6003404480250f8600ac02e839b047601ba044c02b00ba00343f9808908962092044c7f3001a00ac02e839b07620d3440984f10aee2acc35c838e80df161c046405d8ffa22cc02e88990112146c015805510de1df412d8a6e80bb00ac45980550efa24443fe886f00de15ac2c189130992056402e880b0edd02260158055098a13b2037c4ed005500fe0158055013601fc4f8402b922e1e4446689270056250c02488a700de208c09a819b01d200fa015c09f153a00ac3c888cd00de245c42b882301121484478409f8f22229c48b8101124e208c09a801d00122d2a015c0a1122e02a40158841128500ae46688230f22240c1a6809f01f6098c49380a5005502a648b88f11206249c1dc8791073a05bc559854316061df2050c01d013f245c411809f128614c426b88a6813f240c25689270776208c48b83d9165e2772036c10b00490176459825f10a100a64858028800b001448c806d1049015e017882a802300440f7404f80aa214a017c057003202a428488230f4e013c20680bb142a11a40a7802f0d7a1f12027c04f015214dc02b80191306208c1468aab00ba209c2a9846f08d2027c031881d0aca028418089a0809f1af402b801913062aac5678025003a013c4eb40a9801a02a428e87c500ae1e9c4118019017e0622054c82301520cec3f0833700c6015c0138090815302a41d7880107660c9c03140a9869e06cc01240578152015c2c240a9817e0094128801d026a013c4e8406380c602a41378057097d02a63f387eb001a1f8c1cd8b290aee298c3f686430fd1018e00c80a90fda1fac3de80ab04b21e7454787e3075e018c01240ab8f7a1fac00687e307361ebc0f48afb02020092054c7eb0f7a003400987e28117015400c403d80aa026401e4083813a01de03b81050192020c4fa40438b06010a03dc33f07d101d612a885280ab090412380928063001c1058025131a2c7a00ac44300f5001e0078031000e082c11880a7004a096c03a801500f2061c17b80550ea60cdc045851b0a8a157c13f83eb03be12543b8408b8116024a053c3ad034900c6012820b046201d43b74015846200c428d8168800f003c129820b0462001c00a809b826a27ba03ac39b00e902662628042802b0ea400a40978f2a1d14120809280db0edc4944015801e0e6c00a4055801e04c4036824a80a300740038547026a0144094802480a30eb4228801d03160bec02a80511572038c0d3408f88c62b7444a4085831e02ca036c46f01dd014e1ed8053141d00ee036803b09c901d608183b700e9019e00c80db00ce009409a80090f1e283a033c0db00ae019a041ca0f025a272203dc4490f09000600f800080eb12ac10a84270171017e1d180b880b70e8c07b40598f1a01dc0978376809b031410b40198fa21f4c3ea87cb00be15fc2bb853700b6003402680590f8e148400c87c880b31f2c0ca81df02e20a3c206805880bf1f5422187cb09460e8c012405b8fae1f2c5318045093d016620287ce80af0024012403991fe1f5a019c05b00b100a601c8083005204fc0628200805300e40d48083032604fc0bc841902be00a40aa803300be0462014caab10a628cc4b789c30052015c055811701ca01d40a9405f8482214a02bc85303da270a01cc135031608840fb8057124604ec0128703022100ce01c80ea80532aac13d8a328037029c067882a802b1dcc3b8876f0dde00542bf854f012605143b54015907e024a003c015000e023c3ba4015802a09540198852803316041d88018802b005404986f500f6095409a829d029a1e240a389de802b003c02f801b002a1ce437a8397004a040c300853f09921e44014874280bf005439c80070f2a003c02f875b07aa009400e8135076e134a02fc097002a003c16587390dea060c1cb809303d200945628515168100561058397002a003c0128239076e040c25581490a7a160409c40158dd2009400e8103012e094c09a89d0800f0054003800f072e021404d807901520ed404c87370a1603ec02f877c8133113c54c83b5091215c404c8b2d08ba03ec28587290cba006a054c09b00f2))) (q (q (ReplayFast.packedGroup 4 0xd7400083150569006e05a8a0d062a2a1c0234019801a014409480590169005e0068061063a0324094401384a2004a00ac2e90759004e0398852800f001c03a400d801a0012008c00b026a0212006c00d00320154008800b00261ee44f28583099215f4295882900722adc40f8159023a0a0a009c00d00320154221845700ce156c008814b04c209d420980450195004600c8011001b015c00988270912003457584ae801b001400687c5002e056400a40178f4e015c41380190982205a009c01300ae1194231845d0f4e018c557881c802b00642c5852b00ae209c24480bb168e1eda006c0191002015c01280490019004e40080570fea01b40098015085a109421482c909fa0d1c3f0858d0a12001401788010fea0d3402b8491003620d42ae854310f6018c00c85dd001a005c03d82f70f4e260c130893b15f206ec0de82af0075005603687f51002015c5a180048027024402b88010fea01b400a87c50026001200ac15b0009004e02b84570fea0604012401184a2013a005c26f153a002c03c8009097d002e005826f0871002e29081af04de14c428c8acd003e04d4010810500120094007803500e2002c50683ad03220f7c530802c801727d412f800a800f063404040058056001400880070e81004600280310026017401583a301fe) (ReplayFast.packedGroup 3 0x9b417d890b00662bb2001c00d0012003c09a818b044a005c05a80030009005e0068009026a062c00ac3ad08a2001454281c6801b04d4000800d0316005c112812503f6037400c800f009a043c1d681a105f6021c00a811b0045006600b818b044a04d400c8005000602c41d6837306222a7a00cc29506a6045200bc1350002003400b812b018a030c000800b026a003400b812b03ee086c429813b012e27ac049800f03da0f0c4e0401784360bec0144001801a062c1138001001204d403b800d026a002404e4001801e002c0c58227001a04d404181350316089c11083d907b6005c002800300320324061801b075a)) (q (ReplayFast.packedGroup 1 0x2c000813500a50006008818b001a000418a80ef014d00060068009001e04d40c58003003e000400a80b506da283404a804706ae2a22000c0010436) (ReplayFast.packedGroup 0 0x13000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14708 : (runProg 6 (evenMask 217) (s14708,get4 s14708 0) p14708).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h64 h78 h79 h91 h96 h106 h109 h112 h120 h122
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u128 := (R (R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124) u126 126)
  have good : Claims4 f s14708 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5034 u79 79) u109 109) u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u123 123),(R Z7474 u16 16),(R (R u91 (R Z1391 u89 89) 91) u123 123),(R (R u91 (R Z1391 u89 89) 91) u123 123)⟩,Z2645,Z4211⟩,⟨⟨Z249,(R (R Z5414 u90 90) u120 120),Z249,Z249⟩,(R (R Z1630 u16 16) u64 64),(R u57 Z2920 57),(R (R Z4638 u109 109) u124 124)⟩,⟨⟨Z609,(R (R Z5811 u120 120) u124 124),Z609,Z609⟩,Z1984,Z3501,(R (R Z4777 u78 78) u112 112)⟩,⟨⟨(R u53 Z1027 53),Z6953,(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2249,Z3878,(R (R Z4888 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5051 u79 79) u120 120) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1495 u89 89) u125 125),Z7586,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,(R (R (R Z2718 u114 114) u120 120) u124 124),(R Z4266 u90 90)⟩,⟨⟨(R Z333 u79 79),(R (R Z5570 u112 112) u126 126),(R Z333 u79 79),(R Z333 u79 79)⟩,(R u4 Z1822 4),(R u57 (R u53 Z3123 53) 57),(R (R Z4684 u114 114) u124 124)⟩,⟨⟨(R Z676 u16 16),(R (R (R Z5840 u112 112) u114 114) u124 124),(R Z676 u16 16),(R Z676 u16 16)⟩,Z2022,Z3620,(R (R (R Z4796 u78 78) u90 90) u124 124)⟩,⟨⟨Z1119,(R (R Z7036 u64 64) u128 128),Z1119,Z1119⟩,Z2357,(R Z4004 u78 78),(R (R Z4929 u79 79) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5189 u120 120),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1513,(R (R Z7817 u64 64) u128 128),Z1513,Z1513⟩,(R u53 Z2754 53),Z4470⟩,⟨⟨(R u68 Z379 68),(R (R Z5638 u96 96) u114 114),(R u68 Z379 68),(R u68 Z379 68)⟩,(R u68 Z1863 68),(R (R Z3261 u125 125) u128 128),(R (R Z4724 u124 124) u126 126)⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R (R Z5870 u120 120) u124 124),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z2053,Z3756,(R (R (R Z4834 u78 78) u96 96) u120 120)⟩,⟨⟨Z1160,(R (R Z7171 u64 64) u128 128),Z1160,Z1160⟩,Z2410,(R (R Z4070 u79 79) u96 96),(R Z4974 u79 79)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5337 u90 90) u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,Z1562,(R u53 Z2819 53),(R Z4538 u120 120)⟩,⟨⟨(R u4 Z548 4),(R (R Z5691 u112 112) u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,Z1959,Z3382,(R (R (R Z4748 u78 78) u79 79) u124 124)⟩,⟨⟨(R u4 Z978 4),(R Z6787 u16 16),(R u4 Z978 4),(R u4 Z978 4)⟩,(R u122 (R u106 Z2182 106) 122),Z3828,(R (R Z4869 u78 78) u112 112)⟩,⟨⟨(R (R Z1230 u96 96) u120 120),(R (R (R Z7410 u16 16) u64 64) u128 128),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,Z2459,(R (R Z4116 u79 79) u126 126),(R (R Z5000 u79 79) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5038 u79 79) u112 112) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1409,(R (R (R Z7482 u16 16) u64 64) u128 128),Z1409,Z1409⟩,(R (R Z2663 u113 113) u123 123),(R Z4226 u112 112)⟩,⟨⟨(R Z275 u78 78),(R Z5516 u96 96),(R Z275 u78 78),(R Z275 u78 78)⟩,(R (R Z1706 u105 105) u113 113),(R u57 Z3000 57),(R (R Z4652 u112 112) u114 114)⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z5819 u109 109) u112 112) u120 120),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,Z2000,Z3540,(R (R Z4781 u78 78) u124 124)⟩,⟨⟨(R u117 Z1056 117),Z6976,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R (R Z2293 u112 112) u124 124),Z3882,(R (R (R Z4892 u78 78) u114 114) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5055 u79 79) u124 124),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1500,(R (R Z7651 u64 64) u128 128),Z1500,Z1500⟩,(R u53 Z2728 53),(R (R Z4298 u90 90) u120 120)⟩,⟨⟨(R u4 Z341 4),(R Z5583 u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,(R u4 Z1833 4),(R Z3182 u64 64),(R Z4692 u114 114)⟩,⟨⟨Z722,(R (R Z5849 u112 112) u120 120),Z722,Z722⟩,Z2026,Z3647,(R Z4815 u78 78)⟩,⟨⟨Z1126,(R Z7072 u16 16),Z1126,Z1126⟩,Z2364,(R (R Z4022 u78 78) u112 112),(R Z4936 u79 79)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5245 u96 96) u126 126),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1517,(R (R Z7829 u64 64) u128 128),Z1517,Z1517⟩,(R u53 Z2758 53),(R Z4488 u112 112)⟩,⟨⟨(R u65 Z424 65),(R (R Z5644 u96 96) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u53 Z1879 53),Z3339,(R (R Z4734 u78 78) u79 79)⟩,⟨⟨Z887,Z6377,Z887,Z887⟩,(R (R Z2081 u112 112) u120 120),Z3762,(R (R Z4841 u78 78) u109 109)⟩,⟨⟨Z1178,(R (R (R Z7201 u16 16) u64 64) u128 128),Z1178,Z1178⟩,Z2414,(R Z4088 u79 79),(R (R Z4982 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z5349 u90 90) u96 96) u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,Z1569,(R u117 Z2843 117),Z4552⟩,⟨⟨(R u4 Z566 4),(R (R Z5728 u109 109) u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,Z1965,Z3413,(R Z4754 u78 78)⟩,⟨⟨(R u4 Z989 4),Z6800,(R u4 Z989 4),(R u4 Z989 4)⟩,Z2198,Z3858,(R (R (R Z4876 u78 78) u109 109) u112 112)⟩,⟨⟨(R u57 Z1242 57),(R Z7439 u16 16),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2478 u16 16) u64 64),(R Z4138 u96 96),(R (R Z5009 u79 79) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5042 u79 79) u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1469,(R (R (R Z7488 u16 16) u64 64) u128 128),Z1469,Z1469⟩,Z2668,Z4234⟩,⟨⟨Z301,(R Z5538 u120 120),Z301,Z301⟩,Z1782,(R u57 Z3011 57),(R (R Z4668 u112 112) u126 126)⟩,⟨⟨Z660,(R (R (R Z5824 u109 109) u114 114) u120 120),Z660,Z660⟩,Z2009,Z3591,(R (R (R Z4786 u78 78) u90 90) u96 96)⟩,⟨⟨(R u117 Z1067 117),Z7010,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2319,Z3886,(R (R (R Z4899 u78 78) u120 120) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5075 u90 90) u96 96),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1504,(R (R Z7696 u64 64) u128 128),Z1504,Z1504⟩,(R u117 Z2737 117),(R Z4406 u120 120)⟩,⟨⟨(R u68 Z361 68),(R (R (R Z5625 u96 96) u109 109) u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,(R u4 Z1838 4),(R Z3233 u64 64),(R Z4704 u126 126)⟩,⟨⟨(R Z729 u16 16),(R (R (R Z5858 u114 114) u120 120) u126 126),(R Z729 u16 16),(R Z729 u16 16)⟩,Z2030,Z3691,(R (R Z4820 u78 78) u114 114)⟩,⟨⟨Z1130,(R Z7079 u16 16),Z1130,Z1130⟩,Z2402,(R (R Z4036 u78 78) u120 120),(R (R (R Z4945 u79 79) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5288 u109 109) u120 120),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),Z7837,(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126)⟩,(R u117 Z2789 117),(R Z4506 u126 126)⟩,⟨⟨(R Z462 u42 42),Z5654,(R Z462 u42 42),(R Z462 u42 42)⟩,(R u117 Z1907 117),Z3353,(R (R Z4739 u78 78) u79 79)⟩,⟨⟨Z924,(R Z6716 u16 16),Z924,Z924⟩,(R u106 Z2173 106),Z3784,(R Z4850 u78 78)⟩,⟨⟨Z1184,(R Z7297 u16 16),Z1184,Z1184⟩,Z2420,(R (R Z4098 u79 79) u114 114),(R (R (R Z4987 u79 79) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R (R Z5394 u90 90) u109 109) u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,Z1594,(R u117 Z2847 117),(R Z4610 u124 124)⟩,⟨⟨(R u68 Z586 68),(R (R Z5748 u120 120) u126 126),(R u68 Z586 68),(R u68 Z586 68)⟩,Z1971,Z3425,(R (R Z4764 u78 78) u120 120)⟩,⟨⟨(R u68 Z1004 68),(R (R Z6900 u64 64) u128 128),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2224,Z3862,(R (R (R Z4880 u78 78) u109 109) u124 124)⟩,⟨⟨Z1305,(R Z7450 u16 16),Z1305,Z1305⟩,(R u57 (R u53 Z2518 53) 57),(R Z4174 u120 120),(R (R Z5022 u79 79) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5047 u79 79) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1473,Z7540,Z1473,Z1473⟩,(R (R (R Z2713 u114 114) u120 120) u124 124),(R Z4246 u126 126)⟩,⟨⟨(R Z328 u79 79),(R (R Z5562 u109 109) u120 120),(R Z328 u79 79),(R Z328 u79 79)⟩,Z1808,(R (R Z3074 u58 58) u64 64),(R (R Z4678 u114 114) u120 120)⟩,⟨⟨Z670,(R (R Z5834 u109 109) u120 120),Z670,Z670⟩,Z2013,Z3614,(R (R (R Z4792 u78 78) u90 90) u112 112)⟩,⟨⟨Z1105,(R (R Z7030 u64 64) u128 128),Z1105,Z1105⟩,Z2350,(R (R Z3988 u78 78) u90 90),(R (R Z4908 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5125 u96 96) u126 126),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1509,Z7803,Z1509,Z1509⟩,(R u117 Z2745 117),(R (R Z4446 u96 96) u114 114)⟩,⟨⟨(R u68 Z372 68),(R (R (R Z5634 u96 96) u112 112) u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,(R u68 Z1854 68),Z3257,(R Z4717 u120 120)⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R (R Z5864 u120 120) u126 126),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,Z2039,Z3737,(R (R Z4824 u78 78) u126 126)⟩,⟨⟨Z1137,Z7112,Z1137,Z1137⟩,Z2406,(R Z4048 u78 78),(R (R Z4951 u79 79) u90 90)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5309 u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1555,(R (R Z7842 u64 64) u128 128),Z1555,Z1555⟩,(R u53 Z2809 53),(R Z4528 u112 112)⟩,⟨⟨Z515,(R Z5678 u126 126),Z515,Z515⟩,Z1937,Z3372,(R (R (R Z4744 u78 78) u79 79) u112 112)⟩,⟨⟨(R u91 Z961 91),Z6742,(R u91 Z961 91),(R u91 Z961 91)⟩,(R u106 Z2177 106),Z3806,(R (R Z4855 u78 78) u120 120)⟩,⟨⟨Z1200,(R (R Z7376 u64 64) u128 128),Z1200,Z1200⟩,(R (R (R Z2450 u79 79) u109 109) u112 112),(R (R Z4108 u79 79) u120 120),(R Z4991 u79 79)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R (R Z5404 u90 90) u114 114) u120 120),(R u65 Z213 65),(R u65 Z213 65)⟩,Z1611,(R Z2881 u64 64),(R (R Z4628 u109 109) u114 114)⟩,⟨⟨(R u68 Z592 68),(R (R Z5794 u109 109) u126 126),(R u68 Z592 68),(R u68 Z592 68)⟩,Z1975,Z3467,(R (R Z4771 u78 78) u96 96)⟩,⟨⟨(R u68 Z1012 68),(R Z6942 u16 16),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R (R Z2241 u105 105) u123 123),Z3874,(R (R Z4884 u78 78) u112 112)⟩,⟨⟨(R u91 Z1375 91),(R Z7468 u16 16),(R u91 Z1375 91),(R u91 Z1375 91)⟩,Z2623,(R Z4202 u96 96),(R (R (R Z5029 u79 79) u109 109) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5035 u79 79) u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z7475 u16 16),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2649,Z4218⟩,⟨⟨Z250,(R (R (R Z5415 u90 90) u124 124) u126 126),Z250,Z250⟩,(R (R Z1632 u16 16) u64 64),(R u57 Z2921 57),(R (R Z4640 u109 109) u124 124)⟩,⟨⟨Z615,(R (R Z5812 u120 120) u126 126),Z615,Z615⟩,Z1986,Z3503,(R (R Z4778 u78 78) u114 114)⟩,⟨⟨(R u53 Z1032 53),(R (R Z6958 u64 64) u128 128),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2261,Z3879,(R (R Z4889 u78 78) u114 114)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5052 u79 79) u120 120) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1496 u89 89) u125 125),Z7628,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,(R u53 Z2721 53),(R (R Z4282 u90 90) u109 109)⟩,⟨⟨Z334,(R (R Z5573 u114 114) u120 120),Z334,Z334⟩,(R u4 Z1825 4),(R (R Z3179 u58 58) u64 64),(R (R Z4686 u114 114) u126 126)⟩,⟨⟨Z716,(R (R Z5843 u112 112) u120 120),Z716,Z716⟩,Z2023,Z3633,(R (R (R Z4797 u78 78) u90 90) u126 126)⟩,⟨⟨Z1122,(R Z7038 u16 16),Z1122,Z1122⟩,Z2358,(R Z4008 u78 78),(R (R Z4930 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5205 u90 90) u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1514,(R (R Z7822 u64 64) u128 128),Z1514,Z1514⟩,(R u53 Z2755 53),(R Z4482 u109 109)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5639 u96 96) u114 114) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u68 Z1864 68),(R (R Z3263 u123 123) u125 125),(R Z4726 u124 124)⟩,⟨⟨Z864,(R (R Z5871 u120 120) u126 126),Z864,Z864⟩,(R (R Z2077 u112 112) u120 120),Z3758,(R (R (R Z4836 u78 78) u96 96) u126 126)⟩,⟨⟨Z1163,(R (R Z7172 u64 64) u128 128),Z1163,Z1163⟩,Z2411,(R (R Z4072 u79 79) u96 96),(R (R Z4975 u79 79) u120 120)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5338 u90 90) u126 126),(R u68 Z173 68),(R u68 Z173 68)⟩,Z1563,(R u53 Z2820 53),(R Z4540 u120 120)⟩,⟨⟨(R u4 Z554 4),(R Z5704 u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,Z1962,Z3384,(R (R (R Z4749 u78 78) u79 79) u126 126)⟩,⟨⟨(R u4 Z980 4),(R Z6789 u16 16),(R u4 Z980 4),(R u4 Z980 4)⟩,(R u106 (R Z2184 u105 105) 106),Z3829,(R (R Z4872 u78 78) u120 120)⟩,⟨⟨(R (R Z1232 u96 96) u120 120),(R (R (R Z7422 u16 16) u64 64) u128 128),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,Z2465,(R Z4118 u79 79),(R (R Z5004 u79 79) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5039 u79 79) u112 112) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1415 u27 27),(R Z7483 u16 16),(R Z1415 u27 27),(R Z1415 u27 27)⟩,(R (R Z2665 u113 113) u123 123),(R Z4228 u112 112)⟩,⟨⟨(R Z276 u78 78),(R (R Z5517 u96 96) u120 120),(R Z276 u78 78),(R Z276 u78 78)⟩,Z1712,(R u57 Z3001 57),(R Z4656 u112 112)⟩,⟨⟨Z657,(R (R (R Z5820 u109 109) u112 112) u124 124),Z657,Z657⟩,Z2001,Z3566,(R (R Z4782 u78 78) u126 126)⟩,⟨⟨(R u117 Z1058 117),(R (R Z6981 u64 64) u128 128),(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2310,Z3883,(R (R Z4894 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5056 u79 79) u126 126),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1501,(R (R Z7666 u64 64) u128 128),Z1501,Z1501⟩,(R u53 Z2729 53),(R (R Z4303 u90 90) u124 124)⟩,⟨⟨(R u4 Z346 4),(R Z5589 u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,(R u4 Z1834 4),(R Z3183 u58 58),(R Z4698 u124 124)⟩,⟨⟨Z723,(R (R (R Z5850 u112 112) u124 124) u126 126),Z723,Z723⟩,Z2027,Z3651,(R Z4817 u78 78)⟩,⟨⟨Z1127,(R Z7076 u16 16),Z1127,Z1127⟩,Z2368,(R (R Z4026 u78 78) u114 114),(R (R Z4938 u79 79) u90 90)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z5249,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1518,(R (R Z7831 u64 64) u128 128),Z1518,Z1518⟩,(R u53 Z2760 53),(R Z4490 u114 114)⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R (R Z5647 u96 96) u120 120) u124 124),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u53 Z1885 53),Z3341,(R (R (R Z4735 u78 78) u79 79) u90 90)⟩,⟨⟨(R (R Z914 u90 90) u114 114),Z6425,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,(R (R Z2082 u112 112) u120 120),Z3763,(R (R Z4842 u78 78) u112 112)⟩,⟨⟨Z1179,Z7288,Z1179,Z1179⟩,Z2415,(R (R Z4092 u79 79) u109 109),(R (R (R Z4983 u79 79) u96 96) u109 109)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z5350 u90 90) u96 96) u126 126),(R u1 Z180 1),(R u1 Z180 1)⟩,Z1573,(R u117 Z2844 117),(R Z4598 u114 114)⟩,⟨⟨(R u68 Z574 68),(R Z5731 u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,Z1966,Z3415,(R (R Z4755 u78 78) u96 96)⟩,⟨⟨(R u4 Z990 4),(R (R Z6862 u64 64) u128 128),(R u4 Z990 4),(R u4 Z990 4)⟩,Z2210,Z3859,(R (R (R Z4877 u78 78) u109 109) u114 114)⟩,⟨⟨Z1299,(R (R (R Z7443 u16 16) u64 64) u128 128),Z1299,Z1299⟩,(R (R Z2479 u16 16) u64 64),Z4146,(R (R Z5010 u79 79) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5043 u79 79) u114 114) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1470,Z7495,Z1470,Z1470⟩,Z2671,(R Z4238 u120 120)⟩,⟨⟨Z302,(R Z5555 u120 120),Z302,Z302⟩,Z1787,(R u57 Z3013 57),(R Z4672 u112 112)⟩,⟨⟨Z661,(R (R Z5828 u109 109) u120 120),Z661,Z661⟩,Z2010,Z3595,(R (R Z4788 u78 78) u90 90)⟩,⟨⟨Z1076,(R (R Z7015 u64 64) u128 128),Z1076,Z1076⟩,Z2320,(R Z3958 u120 120),(R (R Z4900 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5086 u90 90) u126 126),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1505,(R (R Z7732 u64 64) u128 128),Z1505,Z1505⟩,(R u117 Z2740 117),(R Z4422 u96 96)⟩,⟨⟨(R u68 Z366 68),(R (R (R Z5628 u96 96) u109 109) u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,(R u68 Z1848 68),(R Z3234 u64 64),Z4706⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R (R Z5859 u114 114) u120 120),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,Z2032,Z3719,(R Z4821 u78 78)⟩,⟨⟨Z1131,(R (R (R Z7081 u16 16) u64 64) u128 128),Z1131,Z1131⟩,Z2403,(R (R Z4038 u78 78) u124 124),(R (R (R Z4948 u79 79) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5295 u112 112) u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R (R (R Z1550 u78 78) u96 96) u126 126),Z7838,(R (R (R Z1550 u78 78) u96 96) u126 126),(R (R (R Z1550 u78 78) u96 96) u126 126)⟩,Z2806,Z4520⟩,⟨⟨(R Z464 u42 42),(R Z5673 u112 112),(R Z464 u42 42),(R Z464 u42 42)⟩,(R u117 Z1909 117),Z3355,(R (R Z4740 u78 78) u79 79)⟩,⟨⟨(R Z938 u27 27),Z6725,(R Z938 u27 27),(R Z938 u27 27)⟩,(R u122 (R u106 Z2174 106) 122),Z3789,(R (R Z4851 u78 78) u109 109)⟩,⟨⟨Z1186,(R Z7303 u16 16),Z1186,Z1186⟩,Z2421,(R (R Z4100 u79 79) u114 114),(R (R (R Z4988 u79 79) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R (R Z5400 u90 90) u112 112) u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,(R u91 Z1597 91),(R u117 Z2848 117),(R (R Z4622 u109 109) u112 112)⟩,⟨⟨(R u68 Z587 68),(R (R Z5750 u124 124) u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,Z1972,Z3427,(R (R Z4765 u78 78) u124 124)⟩,⟨⟨(R u68 Z1006 68),(R (R Z6916 u64 64) u128 128),(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R (R Z2236 u105 105) u123 123),Z3866,(R (R (R Z4881 u78 78) u109 109) u126 126)⟩,⟨⟨(R Z1310 u58 58),(R (R (R Z7452 u16 16) u64 64) u128 128),(R Z1310 u58 58),(R Z1310 u58 58)⟩,Z2576,(R Z4182 u126 126),(R (R Z5025 u79 79) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5048 u79 79) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1476,(R (R Z7566 u64 64) u128 128),Z1476,Z1476⟩,(R (R (R Z2714 u114 114) u120 120) u124 124),(R Z4248 u126 126)⟩,⟨⟨(R Z329 u79 79),(R (R Z5564 u109 109) u126 126),(R Z329 u79 79),(R Z329 u79 79)⟩,Z1814,(R u57 (R u53 Z3110 53) 57),(R (R Z4680 u114 114) u120 120)⟩,⟨⟨Z671,(R (R Z5836 u109 109) u124 124),Z671,Z671⟩,Z2016,Z3615,(R (R (R Z4793 u78 78) u90 90) u114 114)⟩,⟨⟨Z1110,Z7031,Z1110,Z1110⟩,Z2351,(R Z3996 u78 78),(R (R Z4924 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5168 u109 109) u120 120),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1510,Z7806,Z1510,Z1510⟩,(R u117 Z2751 117),(R (R Z4454 u96 96) u120 120)⟩,⟨⟨(R u68 Z373 68),(R (R (R Z5635 u96 96) u112 112) u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,(R u68 Z1857 68),(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z4718 u120 120)⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z5865 u120 120),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,Z2044,Z3738,(R (R Z4829 u78 78) u96 96)⟩,⟨⟨Z1151,Z7146,Z1151,Z1151⟩,Z2407,(R Z4054 u79 79),(R (R Z4966 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5310 u124 124) u126 126),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1556,(R (R Z7845 u64 64) u128 128),Z1556,Z1556⟩,(R u53 Z2810 53),(R Z4530 u114 114)⟩,⟨⟨(R Z517 u27 27),Z5679,(R Z517 u27 27),(R Z517 u27 27)⟩,Z1942,Z3373,(R (R (R Z4745 u78 78) u79 79) u114 114)⟩,⟨⟨Z966,(R Z6764 u16 16),Z966,Z966⟩,(R u122 (R u106 Z2178 106) 122),Z3823,(R (R Z4857 u78 78) u126 126)⟩,⟨⟨Z1202,(R (R Z7387 u64 64) u128 128),Z1202,Z1202⟩,(R (R (R Z2451 u79 79) u109 109) u112 112),(R (R Z4112 u79 79) u124 124),(R Z4993 u79 79)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z5408 u90 90) u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,Z1617,(R Z2883 u64 64),(R Z4632 u109 109)⟩,⟨⟨Z599,(R Z5795 u109 109),Z599,Z599⟩,Z1976,Z3489,(R Z4773 u78 78)⟩,⟨⟨(R u68 Z1013 68),(R Z6943 u16 16),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2242,Z3875,(R (R (R Z4885 u78 78) u112 112) u120 120)⟩,⟨⟨(R u91 Z1384 91),(R Z7469 u16 16),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2634,Z4206,(R (R Z5031 u79 79) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5036 u79 79) u112 112) u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1394,(R Z7476 u16 16),Z1394,Z1394⟩,(R (R Z2660 u113 113) u123 123),(R Z4222 u109 109)⟩,⟨⟨Z251,(R (R Z5416 u90 90) u124 124),Z251,Z251⟩,(R u1 Z1663 1),(R u57 Z2922 57),(R Z4648 u109 109)⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R Z5814 u124 124) u126 126),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,Z1995,Z3505,(R Z4779 u78 78)⟩,⟨⟨(R u53 Z1038 53),Z6965,(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u106 Z2270 106),Z3880,(R (R (R Z4890 u78 78) u114 114) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5053 u79 79) u120 120),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z1498 u89 89) u125 125),Z7637,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,(R u53 Z2724 53),(R (R Z4286 u90 90) u112 112)⟩,⟨⟨(R u4 Z335 4),(R (R Z5581 u120 120) u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,(R u4 Z1827 4),(R (R Z3180 u58 58) u64 64),(R (R Z4688 u114 114) u126 126)⟩,⟨⟨Z718,(R (R (R Z5847 u112 112) u120 120) u124 124),Z718,Z718⟩,Z2024,Z3644,(R (R Z4798 u78 78) u90 90)⟩,⟨⟨Z1123,(R Z7053 u16 16),Z1123,Z1123⟩,Z2362,(R (R Z4018 u78 78) u109 109),(R (R Z4933 u79 79) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5231 u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1515,Z7827,Z1515,Z1515⟩,(R u53 Z2756 53),(R Z4484 u109 109)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5640 u96 96) u114 114) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1871,Z3331,(R Z4730 u126 126)⟩,⟨⟨Z875,Z6077,Z875,Z875⟩,(R Z2079 u120 120),Z3759,(R (R Z4837 u78 78) u96 96)⟩,⟨⟨Z1165,(R Z7191 u16 16),Z1165,Z1165⟩,Z2412,(R Z4076 u79 79),(R (R Z4977 u79 79) u126 126)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z5345 u90 90) u96 96) u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,Z1567,(R u53 Z2821 53),(R Z4542 u124 124)⟩,⟨⟨(R u4 Z560 4),(R Z5721 u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,Z1963,Z3385,(R (R Z4750 u78 78) u79 79)⟩,⟨⟨(R u4 Z984 4),(R Z6790 u16 16),(R u4 Z984 4),(R u4 Z984 4)⟩,Z2189,Z3830,(R (R Z4874 u78 78) u126 126)⟩,⟨⟨(R (R Z1233 u96 96) u120 120),(R Z7428 u16 16),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,(R Z2475 u64 64),(R Z4120 u79 79),(R (R Z5005 u79 79) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5040 u79 79) u112 112) u126 126),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R (R Z7485 u16 16) u64 64) u128 128),(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R (R Z1446 u90 90) u96 96) u124 124)⟩,Z2666,(R Z4230 u114 114)⟩,⟨⟨(R Z280 u78 78),(R (R Z5519 u96 96) u126 126),(R Z280 u78 78),(R Z280 u78 78)⟩,(R Z1734 u42 42),(R u57 Z3002 57),(R (R Z4658 u112 112) u120 120)⟩,⟨⟨Z658,(R (R (R Z5821 u109 109) u112 112) u126 126),Z658,Z658⟩,Z2005,Z3582,(R Z4783 u78 78)⟩,⟨⟨(R u117 Z1059 117),(R (R Z6991 u64 64) u128 128),(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z2316,Z3884,(R (R Z4895 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5071 u126 126),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1502,(R (R Z7672 u64 64) u128 128),Z1502,Z1502⟩,(R u53 Z2735 53),(R Z4310 u90 90)⟩,⟨⟨(R u4 Z347 4),(R (R Z5604 u96 96) u120 120),(R u4 Z347 4),(R u4 Z347 4)⟩,(R u4 Z1836 4),Z3211,(R Z4700 u124 124)⟩,⟨⟨Z724,(R (R Z5851 u112 112) u124 124),Z724,Z724⟩,Z2028,Z3680,(R (R Z4818 u78 78) u109 109)⟩,⟨⟨Z1128,(R Z7077 u16 16),Z1128,Z1128⟩,(R (R (R (R Z2398 u78 78) u109 109) u112 112) u126 126),(R Z4032 u78 78),(R (R (R Z4939 u79 79) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z5259,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1519,(R (R Z7832 u64 64) u128 128),Z1519,Z1519⟩,(R u53 Z2761 53),(R Z4498 u120 120)⟩,⟨⟨Z440,(R (R (R Z5648 u96 96) u120 120) u126 126),Z440,Z440⟩,(R u117 Z1900 117),Z3351,(R (R Z4737 u78 78) u79 79)⟩,⟨⟨(R (R Z915 u90 90) u114 114),Z6509,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,(R u57 Z2095 57),Z3775,(R (R Z4845 u78 78) u120 120)⟩,⟨⟨Z1181,(R (R Z7289 u64 64) u128 128),Z1181,Z1181⟩,Z2416,(R (R Z4094 u79 79) u112 112),(R (R (R Z4984 u79 79) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5354 u90 90),(R u1 Z186 1),(R u1 Z186 1)⟩,(R u91 Z1590 91),(R u117 Z2845 117),Z4604⟩,⟨⟨(R u68 Z580 68),(R Z5737 u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,Z1968,Z3417,(R Z4759 u78 78)⟩,⟨⟨(R u68 Z999 68),(R (R Z6873 u64 64) u128 128),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2220,Z3860,(R (R Z4878 u78 78) u109 109)⟩,⟨⟨Z1300,(R Z7444 u16 16),Z1300,Z1300⟩,(R (R Z2480 u16 16) u64 64),(R Z4162 u112 112),(R Z5011 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5044 u79 79) u114 114) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1471,Z7502,Z1471,Z1471⟩,Z2677,(R Z4240 u120 120)⟩,⟨⟨Z303,(R (R Z5559 u109 109) u112 112),Z303,Z303⟩,Z1790,Z3072,(R Z4674 u114 114)⟩,⟨⟨Z662,(R (R (R Z5832 u109 109) u120 120) u124 124),Z662,Z662⟩,Z2011,Z3596,(R (R Z4790 u78 78) u90 90)⟩,⟨⟨Z1098,(R (R Z7021 u64 64) u128 128),Z1098,Z1098⟩,Z2321,(R (R Z3976 u78 78) u79 79),(R (R Z4903 u78 78) u126 126)⟩⟩,⟨⟨⟨Z88,(R Z5102 u96 96),Z88,Z88⟩,⟨Z1506,(R (R Z7768 u64 64) u128 128),Z1506,Z1506⟩,(R u117 Z2741 117),(R Z4426 u96 96)⟩,⟨⟨(R u68 Z367 68),(R (R (R Z5630 u96 96) u109 109) u126 126),(R u68 Z367 68),(R u68 Z367 68)⟩,(R u68 Z1851 68),(R Z3235 u64 64),(R (R Z4714 u120 120) u126 126)⟩,⟨⟨(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R (R (R Z5860 u114 114) u124 124) u126 126),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112)⟩,Z2033,Z3733,(R (R Z4822 u78 78) u120 120)⟩,⟨⟨Z1132,Z7087,Z1132,Z1132⟩,Z2404,(R (R Z4040 u78 78) u124 124),(R (R (R Z4949 u79 79) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5307 u120 120) u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),(R (R Z7839 u64 64) u128 128),(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126)⟩,(R u53 Z2807 53),(R Z4524 u109 109)⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5676 u120 120),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,(R u117 Z1913 117),Z3357,(R (R Z4742 u78 78) u79 79)⟩,⟨⟨(R Z941 u27 27),(R Z6733 u16 16),(R Z941 u27 27),(R Z941 u27 27)⟩,(R u106 Z2175 106),Z3799,(R (R Z4852 u78 78) u112 112)⟩,⟨⟨Z1191,(R Z7304 u16 16),Z1191,Z1191⟩,Z2444,(R Z4104 u79 79),(R (R (R Z4989 u79 79) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R (R Z5401 u90 90) u112 112) u126 126),(R u65 Z208 65),(R u65 Z208 65)⟩,Z1607,Z2878,(R (R Z4624 u109 109) u112 112)⟩,⟨⟨(R u68 Z589 68),(R (R Z5789 u109 109) u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,Z1973,Z3456,(R (R Z4766 u78 78) u126 126)⟩,⟨⟨(R u68 Z1008 68),(R Z6934 u16 16),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R (R Z2239 u105 105) u123 123),Z3868,(R (R Z4882 u78 78) u109 109)⟩,⟨⟨(R u91 Z1372 91),(R (R (R Z7460 u16 16) u64 64) u128 128),(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R Z2581 u58 58),(R Z4190 u90 90),(R (R Z5027 u79 79) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5049 u79 79) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1481,Z7567,Z1481,Z1481⟩,(R (R Z2716 u114 114) u124 124),Z4250⟩,⟨⟨Z330,(R (R Z5568 u112 112) u120 120),Z330,Z330⟩,Z1815,(R u57 (R u53 Z3116 53) 57),(R (R Z4682 u114 114) u124 124)⟩,⟨⟨Z672,(R (R Z5837 u109 109) u126 126),Z672,Z672⟩,Z2018,Z3617,(R (R Z4794 u78 78) u90 90)⟩,⟨⟨Z1116,Z7032,Z1116,Z1116⟩,Z2352,(R (R Z3998 u78 78) u96 96),(R Z4926 u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5179 u114 114) u120 120),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1511,(R (R Z7807 u64 64) u128 128),Z1511,Z1511⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R Z4462 u96 96) u126 126)⟩,⟨⟨(R u68 Z377 68),(R (R (R Z5636 u96 96) u112 112) u126 126),(R u68 Z377 68),(R u68 Z377 68)⟩,(R u68 Z1860 68),(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4719 u120 120)⟩,⟨⟨(R u1 Z814 1),(R (R Z5866 u124 124) u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2047,Z3739,(R (R (R Z4830 u78 78) u96 96) u109 109)⟩,⟨⟨Z1153,(R (R Z7151 u64 64) u128 128),Z1153,Z1153⟩,Z2408,(R Z4056 u79 79),(R Z4968 u79 79)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5327 u90 90) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1557,(R (R Z7851 u64 64) u128 128),Z1557,Z1557⟩,(R u53 Z2817 53),Z4534⟩,⟨⟨(R u91 Z535 91),(R (R Z5680 u109 109) u112 112),(R u91 Z535 91),(R u91 Z535 91)⟩,Z1952,Z3375,(R (R Z4746 u78 78) u79 79)⟩,⟨⟨Z970,(R Z6781 u16 16),Z970,Z970⟩,(R u122 (R u106 Z2179 106) 122),Z3826,(R Z4858 u78 78)⟩,⟨⟨Z1209,(R (R Z7396 u64 64) u128 128),Z1209,Z1209⟩,Z2455,(R (R Z4113 u79 79) u126 126),(R (R Z4994 u79 79) u109 109)⟩⟩,⟨⟨⟨Z228,(R (R Z5409 u90 90) u124 124),Z228,Z228⟩,(R Z1628 u64 64),(R Z2884 u64 64),(R (R Z4634 u109 109) u120 120)⟩,⟨⟨Z602,(R Z5801 u112 112),Z602,Z602⟩,Z1977,Z3491,(R Z4775 u78 78)⟩,⟨⟨(R u68 Z1015 68),(R (R (R Z6945 u16 16) u64 64) u128 128),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2247,Z3876,(R (R (R Z4886 u78 78) u112 112) u124 124)⟩,⟨⟨(R (R u91 (R Z1389 u89 89) 91) u123 123),(R Z7471 u16 16),(R (R u91 (R Z1389 u89 89) 91) u123 123),(R (R u91 (R Z1389 u89 89) 91) u123 123)⟩,Z2635,Z4209,(R (R (R Z5032 u79 79) u109 109) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5037 u79 79) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1407,(R (R (R Z7478 u16 16) u64 64) u128 128),Z1407,Z1407⟩,(R (R Z2661 u113 113) u123 123),(R Z4224 u109 109)⟩,⟨⟨Z264,(R (R Z5514 u96 96) u112 112),Z264,Z264⟩,(R u65 Z1689 65),(R u57 Z2928 57),(R (R Z4650 u112 112) u114 114)⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z5816 u126 126),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,Z1998,Z3534,(R (R Z4780 u78 78) u120 120)⟩,⟨⟨(R u117 Z1053 117),(R (R Z6970 u64 64) u128 128),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u106 Z2272 106),Z3881,(R (R (R Z4891 u78 78) u114 114) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z5054 u79 79) u124 124) u126 126),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z1499 u89 89) u125 125),Z7641,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,(R u53 Z2725 53),(R (R Z4291 u90 90) u114 114)⟩,⟨⟨(R u4 Z340 4),(R (R Z5582 u120 120) u126 126),(R u4 Z340 4),(R u4 Z340 4)⟩,(R u4 Z1831 4),(R (R Z3181 u58 58) u64 64),(R Z4690 u114 114)⟩,⟨⟨Z720,(R (R (R Z5848 u112 112) u120 120) u126 126),Z720,Z720⟩,Z2025,Z3645,(R (R Z4813 u78 78) u96 96)⟩,⟨⟨Z1125,(R Z7071 u16 16),Z1125,Z1125⟩,Z2363,(R (R Z4020 u78 78) u109 109),(R (R Z4935 u79 79) u126 126)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5243 u96 96) u120 120),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1516,Z7828,Z1516,Z1516⟩,(R u53 Z2757 53),(R Z4486 u112 112)⟩,⟨⟨(R u65 Z418 65),(R (R Z5643 u96 96) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u53 Z1874 53),Z3337,(R (R Z4733 u78 78) u79 79)⟩,⟨⟨Z882,Z6145,Z882,Z882⟩,(R (R Z2080 u112 112) u120 120),Z3761,(R Z4840 u78 78)⟩,⟨⟨Z1177,(R Z7198 u16 16),Z1177,Z1177⟩,Z2413,(R Z4080 u79 79),(R (R Z4980 u79 79) u96 96)⟩⟩,⟨⟨⟨Z175,(R (R (R Z5348 u90 90) u96 96) u120 120),Z175,Z175⟩,Z1568,(R u53 Z2822 53),(R Z4546 u126 126)⟩,⟨⟨(R u4 Z561 4),(R (R Z5725 u109 109) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,Z1964,Z3386,(R (R Z4752 u78 78) u90 90)⟩,⟨⟨(R u4 Z987 4),(R (R (R Z6792 u16 16) u64 64) u128 128),(R u4 Z987 4),(R u4 Z987 4)⟩,Z2194,Z3854,(R Z4875 u78 78)⟩,⟨⟨(R (R Z1234 u96 96) u120 120),(R (R (R Z7433 u16 16) u64 64) u128 128),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,(R (R Z2477 u16 16) u64 64),Z4122,(R (R Z5008 u79 79) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5041 u79 79) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1447,(R (R (R Z7487 u16 16) u64 64) u128 128),Z1447,Z1447⟩,Z2667,(R Z4232 u114 114)⟩,⟨⟨Z281,Z5523,Z281,Z281⟩,Z1765,(R u57 Z3010 57),(R (R Z4660 u112 112) u120 120)⟩,⟨⟨Z659,(R (R Z5822 u109 109) u112 112),Z659,Z659⟩,Z2008,Z3589,(R (R Z4785 u78 78) u90 90)⟩,⟨⟨(R u117 Z1064 117),Z7003,(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2318,Z3885,(R (R (R Z4898 u78 78) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5074 u90 90),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1503,Z7688,Z1503,Z1503⟩,(R u53 Z2736 53),(R Z4370 u96 96)⟩,⟨⟨(R u4 Z353 4),(R (R Z5621 u96 96) u120 120),(R u4 Z353 4),(R u4 Z353 4)⟩,(R u4 Z1837 4),(R Z3232 u64 64),(R Z4702 u126 126)⟩,⟨⟨Z725,(R (R Z5855 u114 114) u126 126),Z725,Z725⟩,Z2029,Z3684,(R (R Z4819 u78 78) u112 112)⟩,⟨⟨Z1129,(R Z7078 u16 16),Z1129,Z1129⟩,Z2401,(R (R Z4034 u78 78) u120 120),(R (R Z4941 u79 79) u90 90)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5264 u120 120),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1520,Z7835,Z1520,Z1520⟩,(R u53 Z2762 53),(R Z4502 u124 124)⟩,⟨⟨Z461,(R (R Z5649 u96 96) u120 120),Z461,Z461⟩,(R u117 Z1903 117),Z3352,(R (R (R Z4738 u78 78) u79 79) u96 96)⟩,⟨⟨Z917,Z6577,Z917,Z917⟩,(R u57 Z2102 57),Z3780,(R (R Z4847 u78 78) u126 126)⟩,⟨⟨Z1182,(R (R Z7292 u64 64) u128 128),Z1182,Z1182⟩,Z2417,(R (R Z4096 u79 79) u112 112),(R (R Z4986 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z5393 u90 90) u109 109) u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,(R u91 Z1592 91),(R u117 Z2846 117),(R Z4606 u120 120)⟩,⟨⟨(R u68 Z581 68),(R (R Z5747 u120 120) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,Z1970,Z3424,(R (R Z4760 u78 78) u109 109)⟩,⟨⟨(R u68 Z1002 68),(R (R Z6883 u64 64) u128 128),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2222,Z3861,(R (R (R Z4879 u78 78) u109 109) u120 120)⟩,⟨⟨Z1302,(R Z7449 u16 16),Z1302,Z1302⟩,(R u57 (R u53 Z2512 53) 57),(R Z4166 u114 114),(R (R Z5021 u79 79) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5045 u79 79) u114 114) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1472,(R (R Z7511 u64 64) u128 128),Z1472,Z1472⟩,Z2692,(R Z4244 u124 124)⟩,⟨⟨Z304,(R Z5561 u109 109),Z304,Z304⟩,Z1802,(R (R Z3073 u58 58) u64 64),(R Z4676 u114 114)⟩,⟨⟨Z669,(R (R (R Z5833 u109 109) u120 120) u126 126),Z669,Z669⟩,Z2012,Z3613,(R (R (R Z4791 u78 78) u90 90) u109 109)⟩,⟨⟨Z1104,(R (R Z7026 u64 64) u128 128),Z1104,Z1104⟩,Z2348,(R Z3980 u78 78),(R Z4904 u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5113 u126 126),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1507,Z7791,Z1507,Z1507⟩,(R u117 Z2744 117),(R (R Z4442 u96 96) u112 112)⟩,⟨⟨(R u68 Z371 68),(R (R (R Z5632 u96 96) u112 112) u114 114),(R u68 Z371 68),(R u68 Z371 68)⟩,(R u68 Z1853 68),Z3237,(R (R Z4716 u120 120) u126 126)⟩,⟨⟨(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R (R Z5863 u120 120) u124 124),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112)⟩,Z2038,Z3735,(R (R Z4823 u78 78) u124 124)⟩,⟨⟨Z1135,Z7091,Z1135,Z1135⟩,Z2405,(R (R Z4044 u78 78) u126 126),(R (R (R Z4950 u79 79) u90 90) u126 126)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5308 u120 120) u126 126),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1553,(R (R Z7841 u64 64) u128 128),Z1553,Z1553⟩,(R u53 Z2808 53),(R Z4526 u112 112)⟩,⟨⟨(R Z514 u27 27),(R Z5677 u124 124),(R Z514 u27 27),(R Z514 u27 27)⟩,Z1924,Z3359,(R (R (R Z4743 u78 78) u79 79) u109 109)⟩,⟨⟨(R u91 Z958 91),Z6734,(R u91 Z958 91),(R u91 Z958 91)⟩,(R u122 (R u106 Z2176 106) 122),Z3801,(R Z4854 u78 78)⟩,⟨⟨Z1197,(R (R (R Z7306 u16 16) u64 64) u128 128),Z1197,Z1197⟩,(R (R (R Z2449 u79 79) u109 109) u112 112),(R (R Z4106 u79 79) u120 120),(R (R Z4990 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5403 u90 90) u114 114),(R u65 Z212 65),(R u65 Z212 65)⟩,Z1608,(R Z2880 u64 64),(R (R Z4626 u109 109) u114 114)⟩,⟨⟨(R u68 Z590 68),(R (R Z5792 u109 109) u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,Z1974,Z3458,(R Z4770 u78 78)⟩,⟨⟨(R u68 Z1010 68),(R Z6940 u16 16),(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R Z2240 u123 123),Z3873,(R (R (R Z4883 u78 78) u112 112) u114 114)⟩,⟨⟨(R u91 Z1373 91),(R (R (R Z7467 u16 16) u64 64) u128 128),(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R Z2582 u58 58),Z4198,(R Z5028 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5050 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1487,Z7576,Z1487,Z1487⟩,(R (R Z2717 u120 120) u124 124),(R (R Z4262 u90 90) u96 96)⟩,⟨⟨(R Z332 u79 79),(R (R Z5569 u112 112) u124 124),(R Z332 u79 79),(R Z332 u79 79)⟩,Z1816,(R u57 (R u53 Z3122 53) 57),(R (R Z4683 u114 114) u124 124)⟩,⟨⟨(R Z675 u16 16),(R (R Z5838 u112 112) u114 114),(R Z675 u16 16),(R Z675 u16 16)⟩,Z2020,Z3619,(R (R (R Z4795 u78 78) u90 90) u120 120)⟩,⟨⟨Z1117,(R (R Z7035 u64 64) u128 128),Z1117,Z1117⟩,Z2356,(R (R Z4000 u78 78) u96 96),(R Z4928 u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5188 u120 120) u126 126),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1512,Z7810,Z1512,Z1512⟩,Z2753,(R Z4466 u96 96)⟩,⟨⟨(R u68 Z378 68),(R (R Z5637 u96 96) u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,(R u68 Z1862 68),(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R Z4722 u124 124) u126 126)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5869 u120 120) u124 124) u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2050,Z3741,(R (R (R Z4831 u78 78) u96 96) u112 112)⟩,⟨⟨Z1158,(R (R Z7162 u64 64) u128 128),Z1158,Z1158⟩,Z2409,(R (R Z4060 u79 79) u90 90),(R (R Z4972 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5335 u90 90),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1561,(R (R Z7852 u64 64) u128 128),Z1561,Z1561⟩,(R u53 Z2818 53),Z4536⟩,⟨⟨(R Z541 u79 79),(R (R Z5685 u109 109) u126 126),(R Z541 u79 79),(R Z541 u79 79)⟩,Z1954,Z3376,(R (R (R Z4747 u78 78) u79 79) u120 120)⟩,⟨⟨(R u4 Z976 4),(R Z6783 u16 16),(R u4 Z976 4),(R u4 Z976 4)⟩,(R u122 (R u106 Z2181 106) 122),Z3827,(R (R Z4868 u78 78) u109 109)⟩,⟨⟨Z1211,(R Z7401 u16 16),Z1211,Z1211⟩,Z2456,(R (R Z4114 u79 79) u126 126),(R (R Z4995 u79 79) u112 112)⟩⟩,⟨⟨⟨Z242,(R (R (R Z5413 u90 90) u120 120) u126 126),Z242,Z242⟩,(R (R Z1629 u16 16) u64 64),(R Z2885 u64 64),(R (R Z4636 u109 109) u120 120)⟩,⟨⟨Z603,(R Z5808 u124 124),Z603,Z603⟩,Z1982,Z3498,(R (R Z4776 u78 78) u109 109)⟩,⟨⟨(R u68 Z1016 68),Z6947,(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2248,Z3877,(R (R (R Z4887 u78 78) u112 112) u126 126)⟩,⟨⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R (R Z7473 u16 16) u64 64) u128 128),(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩,Z2639,Z4210,(R (R (R Z5033 u79 79) u109 109) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14708 ok14708)
