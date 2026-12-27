import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s31032 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375377) (lf 57349) (lf 57349)) (node (lf 1351843) (lf 954868685058244672) (lf 1351843) (lf 1351843)) (node (lf 35738356244511) (lf 8265042167208377647162) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056395) (lf 846768000148668454) (lf 2056395) (lf 2056395))) (node (node (lf 9731907719) (lf 3309881) (lf 9731907719) (lf 9731907719)) (node (lf 837764100167843978) (lf 7084387473004291375120) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8412670170696942895236) (lf 129756533358700) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 7674638258362913259556) (lf 16443580645) (lf 16443580645))) (node (node (lf 88520417992841) (lf 3178857) (lf 88520417992841) (lf 88520417992841)) (node (lf 1450129) (lf 7822338305145354944536) (lf 1450129) (lf 1450129)) (node (lf 8707854109071898132676) (lf 828750301493657608) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315497005) (lf 8707709976285125509168) (lf 7315497005) (lf 7315497005))) (node (node (lf 7969822186296669536392) (lf 1116999920173121560) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1405158271937331224) (lf 9150422824656682041388) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 134704738771141) (lf 8707601871202370748430) (lf 134704738771141) (lf 134704738771141)) (lf 2023607))) (node (node (node (lf 1204363) (lf 3473689) (lf 1204363) (lf 1204363)) (node (lf 56628540203047) (lf 954875282128011340) (lf 56628540203047) (lf 56628540203047)) (node (lf 12819325111) (lf 7822347334334842257472) (lf 12819325111) (lf 12819325111)) (node (lf 1810637) (lf 1071950180540858410) (lf 1810637) (lf 1810637))) (node (node (lf 10403045515) (lf 3227973) (lf 10403045515) (lf 10403045515)) (node (lf 11068532865974057410602) (lf 7822338300747308433424) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 40136939708425) (lf 950373881993625642) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 9003074047650059616292) (lf 16040927463) (lf 16040927463))) (node (node (lf 12013707411) (lf 3342709) (lf 12013707411) (lf 12013707411)) (node (lf 12685090995) (lf 864777994169073694) (lf 12685090995) (lf 12685090995)) (node (lf 1071971074416656526) (lf 6789167505832317108232) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1958095) (lf 7674728343549600366652) (lf 1958095) (lf 1958095))) (node (node (lf 1269909) (lf 864785690750451747) (lf 1269909) (lf 1269909)) (node (lf 1515673) (lf 8265096202707324796972) (lf 1515673) (lf 1515673)) (node (lf 1777863) (lf 7231952417295469838350) (lf 1777863) (lf 1777863)) (lf 1121530463204868280))) (node (node (node (lf 13221568645) (lf 3211559) (lf 13221568645) (lf 13221568645)) (node (lf 11879637129) (lf 7084234350616960499728) (lf 11879637129) (lf 11879637129)) (node (lf 106115691421857) (lf 8265096220299510841420) (lf 106115691421857) (lf 106115691421857)) (node (lf 876647) (lf 1062947379332612146) (lf 876647) (lf 876647))) (node (node (lf 17043571204107) (lf 3457359) (lf 17043571204107) (lf 17043571204107)) (node (lf 26941189316623) (lf 7084324427007554584600) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107132035209) (lf 1062965522885083192) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908967) (lf 7010555475006696325162) (lf 1908967) (lf 1908967))) (node (node (lf 14295441557) (lf 3244417) (lf 14295441557) (lf 14295441557)) (node (lf 16443220117) (lf 7527172388865490616350) (lf 16443220117) (lf 16443220117)) (node (lf 12396644407632502259728) (lf 7231970428395444469768) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 129757943038128)) (node (node (lf 86441664369572064459407374) (lf 105564055535662) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 103916399648939) (lf 1008911876090232878) (lf 103916399648939) (lf 103916399648939)) (node (lf 8120967257) (lf 792721505279934484) (lf 8120967257) (lf 8120967257)) (lf 14020074998952721350716))) (node (node (node (lf 11208351879) (lf 3178801) (lf 11208351879) (lf 11208351879)) (node (lf 1044936280432230564) (lf 7600833256674315042832) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1630403) (lf 950356287928270862) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 1044949473497514064) (lf 1990851) (lf 1990851))) (node (node (lf 927828394321764490) (lf 3490135) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 91277957943850287122169870) (lf 7379535382582227583000) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535388921925) (lf 1099008065611399276) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742763) (lf 8707718980185845383210) (lf 7315742763) (lf 7315742763))) (node (node (lf 12282224791) (lf 954870333050617872) (lf 12282224791) (lf 12282224791)) (node (lf 105015777091735) (lf 927836086473179180) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101206673) (lf 738678309348737038) (lf 15101206673) (lf 15101206673)) (lf 16443662549)) (node (node (lf 106113677910169) (lf 878307492936286266) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362575931) (lf 7822284278442500816950) (lf 4362575931) (lf 4362575931)) (node (lf 778333) (lf 747687708834709540) (lf 778333) (lf 778333)) (lf 3195139)))) (node (node (node (node (lf 155659) (lf 3490065) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 1008911876090257472) (lf 1351717) (lf 1351717)) (node (lf 34638576148527) (lf 9150512904345811009594) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810525) (lf 1044926383753330726) (lf 1810525) (lf 1810525))) (node (node (lf 9731907717) (lf 3522875) (lf 9731907717) (lf 9731907717)) (node (lf 1053944578863022218) (lf 9150422809263519252496) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6912860231) (lf 950362886474530852) (lf 6912860231) (lf 6912860231)) (node (lf 15906676933) (lf 8560118002699601379364) (lf 15906676933) (lf 15906676933))) (node (node (lf 10805715081) (lf 3309929) (lf 10805715081) (lf 10805715081)) (node (lf 63225878470707) (lf 9150539907251877609496) (lf 63225878470707) (lf 63225878470707)) (node (lf 100949364644900102929465414) (lf 936836692550746120) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906676941) (lf 7674692312553558081592) (lf 15906676941) (lf 15906676941))) (node (node (lf 3959676955) (lf 878304192522305566) (lf 3959676955) (lf 3959676955)) (node (lf 12953526455) (lf 7822284272944942678060) (lf 12953526455) (lf 12953526455)) (node (lf 8117540287063797563540) (lf 6494019603950962294798) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8121147449))) (node (node (node (lf 1597587) (lf 3408159) (lf 1597587) (lf 1597587)) (node (lf 10847144907794593103878) (lf 954876383787122766) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1581121) (lf 9150539929242110165056) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 846773497706807344) (lf 1843297) (lf 1843297))) (node (node (lf 13624500363) (lf 3293511) (lf 13624500363) (lf 13624500363)) (node (lf 130303739125925) (lf 9150512881256066826256) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259970569) (lf 1098994318964588586) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 7010555472807673069606) (lf 15503777959) (lf 15503777959))) (node (node (lf 46730922074131) (lf 3424633) (lf 46730922074131) (lf 46730922074131)) (node (lf 16443220147) (lf 7084369466302363254814) (lf 16443220147) (lf 16443220147)) (node (lf 44535523156041) (lf 7674611221371986198536) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040927441) (lf 8560226102284798001212) (lf 16040927441) (lf 16040927441))) (node (node (lf 1548449) (lf 900814494413422636) (lf 1548449) (lf 1548449)) (node (lf 136902151184537) (lf 864791188308672558) (lf 136902151184537) (lf 136902151184537)) (node (lf 2023635) (lf 7231970431693979353102) (lf 2023635) (lf 2023635)) (lf 2056427))) (node (node (node (lf 13221666949) (lf 3326247) (lf 13221666949) (lf 13221666949)) (node (lf 15637733513) (lf 7822104113566684741648) (lf 15637733513) (lf 15637733513)) (node (lf 106115557105825) (lf 9150593980134220103758) (lf 106115557105825) (lf 106115557105825)) (node (lf 1892581) (lf 1044936279357980728) (lf 1892581) (lf 1892581))) (node (node (lf 25840603766799) (lf 3244369) (lf 25840603766799) (lf 25840603766799)) (node (lf 61026184060943) (lf 8264916047727113371672) (lf 61026184060943) (lf 61026184060943)) (node (lf 8560262138234951729288) (lf 1044938474622967868) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16712016101) (lf 6936777505910978658346) (lf 16712016101) (lf 16712016101))) (node (node (lf 1237015) (lf 878288798419763216) (lf 1237015) (lf 1237015)) (node (lf 1098981675520901268) (lf 7822338308443889827870) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 14027448521) (lf 8781496930589865377800) (lf 14027448521) (lf 14027448521)) (lf 16577896691)) (node (node (lf 105014032031887) (lf 113260637044782) (lf 105014032031887) (lf 105014032031887)) (node (lf 138001528610995) (lf 1117002666804314158) (lf 138001528610995) (lf 138001528610995)) (node (lf 8120901657) (lf 936836693356052500) (lf 8120901657) (lf 8120901657)) (lf 16779231470))) (node (node (node (lf 7305658333200028598407) (lf 3326257) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1044936280432214152) (lf 819734300642885648) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 46734143692805) (lf 950352989795991572) (lf 46734143692805) (lf 46734143692805)) (node (lf 1876069) (lf 1099008062188847212) (lf 1876069) (lf 1876069))) (node (node (lf 26939175854089) (lf 3539291) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416622097) (lf 8264979098121896673304) (lf 35737416622097) (lf 35737416622097)) (node (lf 12249052440094493458500) (lf 6493893499862860808200) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 15906726091) (lf 9003056036550084984874) (lf 15906726091) (lf 15906726091))) (node (node (lf 13745439023113) (lf 878288798956634136) (lf 13745439023113) (lf 13745439023113)) (node (lf 100617327796375) (lf 6863008545114027376684) (lf 100617327796375) (lf 100617327796375)) (node (lf 942163) (lf 828750301896310798) (lf 942163) (lf 942163)) (lf 16443547861)) (node (node (lf 12953329817) (lf 954870335869190202) (lf 12953329817) (lf 12953329817)) (node (lf 12953559227) (lf 9150485880549023481910) (lf 12953559227) (lf 12953559227)) (node (lf 680011) (lf 828752502127525924) (lf 680011) (lf 680011)) (lf 3293443)))) (node (node (node (node (lf 1138821) (lf 3195157) (lf 1138821) (lf 1138821)) (node (lf 1315106069256880132) (lf 918844288233209928) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 11732417495893935570990) (lf 7600959383852160712768) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 6241820749) (lf 801734202898137130) (lf 6241820749) (lf 6241820749))) (node (node (lf 13490135177) (lf 3350935) (lf 13490135177) (lf 13490135177)) (node (lf 59926672416811) (lf 7822284257551779889168) (lf 59926672416811) (lf 59926672416811)) (node (lf 15503794375) (lf 950362886608748582) (lf 15503794375) (lf 15503794375)) (node (lf 15369543845) (lf 7674692301558441803812) (lf 15369543845) (lf 15369543845))) (node (node (lf 14027071633) (lf 3162479) (lf 14027071633) (lf 14027071633)) (node (lf 11289920813158002606098) (lf 7379472335485979164702) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 100949364644899552838074382) (lf 6272631650169745866760) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1957999) (lf 9002857885863061717048) (lf 1957999) (lf 1957999))) (node (node (lf 1269899) (lf 918841536971112478) (lf 1269899) (lf 1269899)) (node (lf 12953526455) (lf 7600959372857044434988) (lf 12953526455) (lf 12953526455)) (node (lf 778329) (lf 6789194530728616263694) (lf 778329) (lf 778329)) (lf 66528306077753))) (node (node (node (lf 2483101701) (lf 3522847) (lf 2483101701) (lf 2483101701)) (node (lf 15503646887) (lf 1117009268907638868) (lf 15503646887) (lf 15503646887)) (node (lf 4362592313) (lf 9150503904843137646664) (lf 4362592313) (lf 4362592313)) (node (lf 123709622460577) (lf 1044931881311469616) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1187973) (lf 3457353) (lf 1187973) (lf 1187973)) (node (lf 15906250925) (lf 6346391613663047041048) (lf 15906250925) (lf 15906250925)) (node (lf 99135754527527676485877768) (lf 950367285326413872) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13282196222757368004680) (lf 7231970444888118886438) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1243039678052057092) (lf 3187075) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12685090981) (lf 8264979101420431556638) (lf 12685090981) (lf 12685090981)) (node (lf 44535523123217) (lf 6789194527430081380360) (lf 44535523123217) (lf 44535523123217)) (node (lf 15906709681) (lf 8781695117560772362300) (lf 15906709681) (lf 15906709681))) (node (node (lf 1810581) (lf 1008900880973791267) (lf 1810581) (lf 1810581)) (node (lf 34638710399019) (lf 864793387331960878) (lf 34638710399019) (lf 34638710399019)) (node (lf 2023575) (lf 8781496933888400261134) (lf 2023575) (lf 2023575)) (lf 1007725))) (node (node (node (lf 2617319431) (lf 3326251) (lf 2617319431) (lf 2617319431)) (node (lf 12416491657) (lf 7084261372214724771856) (lf 12416491657) (lf 12416491657)) (node (lf 869299194305118368) (lf 950356287525617672) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1876131) (lf 936852087324147772) (lf 1876131) (lf 1876131))) (node (node (lf 43432789794823) (lf 3424597) (lf 43432789794823) (lf 43432789794823)) (node (lf 34637770743823) (lf 1008889885857529880) (lf 34637770743823) (lf 34637770743823)) (node (lf 5302231115) (lf 1071972722408276028) (lf 5302231115) (lf 5302231115)) (node (lf 16712016101) (lf 9002839863767970807850) (lf 16712016101) (lf 16712016101))) (node (node (lf 3691241495) (lf 107212047761424) (lf 3691241495) (lf 3691241495)) (node (lf 1499191) (lf 8265096195010743402526) (lf 1499191) (lf 1499191)) (node (lf 123709085556937) (lf 9002893888271801679880) (lf 123709085556937) (lf 123709085556937)) (lf 16577880243)) (node (node (lf 855771900802187406) (lf 136350381572142) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 138001260109995) (lf 1117009263874179118) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564368537) (lf 6494019607249497178132) (lf 14564368537) (lf 14564368537)) (lf 137455464202430))) (node (node (node (lf 40133852209159) (lf 3277107) (lf 40133852209159) (lf 40133852209159)) (node (lf 58827831894059) (lf 927820693310390288) (lf 58827831894059) (lf 58827831894059)) (node (lf 97926681115943859833552900) (lf 1098994317488193556) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258149) (lf 6936741473815424745508) (lf 7047258149) (lf 7047258149))) (node (node (lf 1225023080250851336) (lf 3440993) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1369121227842879504) (lf 7600923333064909127704) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14027432139) (lf 7674485120582419595272) (lf 14027432139) (lf 14027432139)) (node (lf 16040943787) (lf 7010591507102250238000) (lf 16040943787) (lf 16040943787))) (node (node (lf 84628054252196339615170568) (lf 837759151089598488) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 9076626847213796245654) (lf 8264961094718503436332) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1990867) (lf 936836692953399310) (lf 1990867) (lf 1990867)) (lf 7986896951)) (node (node (lf 15101075617) (lf 1116999922454822970) (lf 15101075617) (lf 15101075617)) (node (lf 1548475) (lf 9150593966940080570422) (lf 1548475) (lf 1548475)) (node (lf 104576584825608356753915930) (lf 936838893184614436) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3514795)))) (node (node (node (node (lf 1138823) (lf 3326229) (lf 1138823) (lf 1138823)) (node (lf 1876133) (lf 1008916278633300040) (lf 1876133) (lf 1876133)) (node (lf 12953575611) (lf 7600977398250670227520) (lf 12953575611) (lf 12953575611)) (node (lf 15101305037) (lf 882798996190953514) (lf 15101305037) (lf 15101305037))) (node (node (lf 1171595) (lf 3473729) (lf 1171595) (lf 1171595)) (node (lf 33538393350181) (lf 7600959357463881646096) (lf 33538393350181) (lf 33538393350181)) (node (lf 8486430125394151096454) (lf 950357389318963242) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7986815079) (lf 9002857874867945439268) (lf 7986815079) (lf 7986815079))) (node (node (lf 3422724115) (lf 3482023) (lf 3422724115) (lf 3422724115)) (node (lf 16308953267) (lf 8264916051025648255006) (lf 16308953267) (lf 16308953267)) (node (lf 131405666967695) (lf 8707601867903835865096) (lf 131405666967695) (lf 131405666967695)) (node (lf 1958123) (lf 9003074058645175894072) (lf 1958123) (lf 1958123))) (node (node (lf 12550660251) (lf 1116999920575774750) (lf 12550660251) (lf 12550660251)) (node (lf 136901614297241) (lf 9150503889449974857772) (lf 136901614297241) (lf 136901614297241)) (node (lf 679959) (lf 6936777490517815869454) (lf 679959) (lf 679959)) (lf 1121531563521933496))) (node (node (node (lf 4630814725) (lf 3260709) (lf 4630814725) (lf 4630814725)) (node (lf 12416508069) (lf 6346364587667236257808) (lf 12416508069) (lf 12416508069)) (node (lf 4362575921) (lf 9150593976835685220424) (lf 4362575921) (lf 4362575921)) (node (lf 123709823778976) (lf 828760198708920370) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 1679493) (lf 3490125) (lf 1679493) (lf 1679493)) (node (lf 34637904994347) (lf 9150296712871999160344) (lf 34637904994347) (lf 34637904994347)) (node (lf 128107132035269) (lf 1098994319367241776) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621361843598311496) (lf 8781496947082539794470) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 14295408787) (lf 3416479) (lf 14295408787) (lf 14295408787)) (node (lf 16443187365) (lf 7600923336363444011038) (lf 16443187365) (lf 16443187365)) (node (lf 53331750395921) (lf 8707655911099364409352) (lf 53331750395921) (lf 53331750395921)) (node (lf 130857723297968) (lf 8707908145663846449220) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 10551960965571011592206) (lf 1116987276527599660) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 94905178124558541550665770) (lf 900825483422728238) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 5973385289) (lf 7674728318260832927758) (lf 5973385289) (lf 5973385289)) (lf 893021))) (node (node (node (lf 10134560903) (lf 3506477) (lf 10134560903) (lf 10134560903)) (node (lf 15637881009) (lf 6715389541134645952528) (lf 15637881009) (lf 15637881009)) (node (lf 1597507) (lf 1062965519663857672) (lf 1597507) (lf 1597507)) (node (lf 1892515) (lf 1098981673909780540) (lf 1892515) (lf 1892515))) (node (node (lf 113810124972175) (lf 3359063) (lf 113810124972175) (lf 113810124972175)) (node (lf 61027123585063) (lf 7379517368183718068248) (lf 61027123585063) (lf 61027123585063)) (node (lf 15772278987) (lf 1062965524495695952) (lf 15772278987) (lf 15772278987)) (node (lf 1908937) (lf 8560136020396645777450) (lf 1908937) (lf 1908937))) (node (node (lf 12282175639) (lf 900827137522073616) (lf 12282175639) (lf 12282175639)) (node (lf 34638441930775) (lf 837764092583591980) (lf 34638441930775) (lf 34638441930775)) (node (lf 14027432081) (lf 9002947931467330224136) (lf 14027432081) (lf 14027432081)) (lf 8121131093)) (node (node (lf 10805829777) (lf 927848737836482614) (lf 10805829777) (lf 10805829777)) (node (lf 9224227824150619963546) (lf 9150422830154240180278) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16711885001) (lf 6936768486617095995412) (lf 16711885001) (lf 16711885001)) (lf 8120967233))) (node (node (node (lf 9740205138888510980100) (lf 3506487) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90068884478223274941366282) (lf 7084369458605781860368) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 125908377247941) (lf 116010289201200) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564549) (lf 8707628904894762926116) (lf 7852564549) (lf 7852564549))) (node (node (lf 9731956873) (lf 3162467) (lf 9731956873) (lf 9731956873)) (node (lf 1450157) (lf 7527172385566955733016) (lf 1450157) (lf 1450157)) (node (lf 15906513101) (lf 747685508200841224) (lf 15906513101) (lf 15906513101)) (node (lf 1941613) (lf 7010609521500759752752) (lf 1941613) (lf 1941613))) (node (node (lf 101715631349897) (lf 900827138058944536) (lf 101715631349897) (lf 101715631349897)) (node (lf 35737953558553) (lf 7527109346167288709164) (lf 35737953558553) (lf 35737953558553)) (node (lf 102762974726248130400632900) (lf 1098966279539032078) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16712130743)) (node (node (lf 303139) (lf 900827140743299136) (lf 303139) (lf 303139)) (node (lf 1548461) (lf 7822284280641524072506) (lf 1548461) (lf 1548461)) (node (lf 1810587) (lf 1098968479770247204) (lf 1810587) (lf 1810587)) (lf 3227913))))) (node (node (node (node (node (lf 90119) (lf 3408145) (lf 90119) (lf 90119)) (node (lf 1368227) (lf 954870336271843392) (lf 1368227) (lf 1368227)) (node (lf 35738356211759) (lf 9150485882748046737466) (lf 35738356211759) (lf 35738356211759)) (node (lf 1663131) (lf 855775199403425830) (lf 1663131) (lf 1663131))) (node (node (lf 110510650499207) (lf 3359035) (lf 110510650499207) (lf 110510650499207)) (node (lf 1053944578930204834) (lf 7527109330774125920272) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8412670172895966150788) (lf 134154579869812) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241477) (lf 8560081973902582349860) (lf 15638241477) (lf 15638241477))) (node (node (lf 114908697059465) (lf 3211625) (lf 114908697059465) (lf 114908697059465)) (node (lf 12953460881) (lf 9150503878454858579992) (lf 12953460881) (lf 12953460881)) (node (lf 1695823) (lf 846764700003172360) (lf 1695823) (lf 1695823)) (node (lf 13429720636300764741676) (lf 8781496952580097933360) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7969822190145161576584) (lf 774708756708950046) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1405189058732695606) (lf 7379562415175108132908) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 134705007206549) (lf 6789149494732342476814) (lf 134705007206549) (lf 134705007206549)) (lf 16577781943))) (node (node (node (lf 1335435) (lf 3490073) (lf 1335435) (lf 1335435)) (node (lf 56628540137479) (lf 954875284275494988) (lf 56628540137479) (lf 56628540137479)) (node (lf 12819325087) (lf 8265069192104676802624) (lf 12819325087) (lf 12819325087)) (node (lf 794719) (lf 1098971778305130538) (lf 794719) (lf 794719))) (node (node (lf 11476787339) (lf 3260741) (lf 11476787339) (lf 11476787339)) (node (lf 11879686315) (lf 9150503874056812068880) (lf 11879686315) (lf 11879686315)) (node (lf 57729259986953) (lf 1044951123436044330) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 6936741474914936373286) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013723795) (lf 3252619) (lf 12013723795) (lf 12013723795)) (node (lf 12416606373) (lf 1008893184392413214) (lf 12416606373) (lf 12416606373)) (node (lf 1071971074416623758) (lf 6936741458422261956616) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16040960233) (lf 8560172059089269456956) (lf 16040960233) (lf 16040960233))) (node (node (lf 1548443) (lf 864785697394393132) (lf 1548443) (lf 1548443)) (node (lf 2039993) (lf 9150539918246993887276) (lf 2039993) (lf 2039993)) (node (lf 2023641) (lf 7674674275065304383502) (lf 2023641) (lf 2023641)) (lf 2056315))) (node (node (node (lf 1220741) (lf 3227943) (lf 1220741) (lf 1220741)) (node (lf 15637815463) (lf 7379382255796850196496) (lf 15637815463) (lf 15637815463)) (node (lf 106115691389105) (lf 9150539935839179931724) (lf 106115691389105) (lf 106115691389105)) (node (lf 942183) (lf 846777895753318456) (lf 942183) (lf 942183))) (node (node (lf 43431850270731) (lf 3490127) (lf 43431850270731) (lf 43431850270731)) (node (lf 61026184060967) (lf 7379472332187444281368) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560262142083443769540) (lf 1071972722139840568) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835915977) (lf 7674638261661448142890) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1220741) (lf 136352529055779) (lf 1220741) (lf 1220741)) (node (lf 16443023509) (lf 8265042151815214858270) (lf 16443023509) (lf 16443023509)) (node (lf 12396644407632368042000) (lf 7674692286165279014920) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 1990771)) (node (node (lf 105014166282395) (lf 107215269134382) (lf 105014166282395) (lf 105014166282395)) (node (lf 103916399648923) (lf 1116998268757737518) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510288921) (lf 801728704534691860) (lf 6510288921) (lf 6510288921)) (lf 16846348479))) (node (node (node (lf 13355835527) (lf 3211569) (lf 13355835527) (lf 13355835527)) (node (lf 1044931881714614408) (lf 7822194185559232315408) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1663171) (lf 950362884998135822) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 1098992669026058320) (lf 1990819) (lf 1990819))) (node (node (lf 927828394321764486) (lf 3539287) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1450033) (lf 7527109335172172431384) (lf 1450033) (lf 1450033)) (node (lf 59928551710789) (lf 1099009165123027054) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449960491) (lf 8560172049193664806954) (lf 7449960491) (lf 7449960491))) (node (node (lf 12282159239) (lf 1008895936393117712) (lf 12282159239) (lf 12282159239)) (node (lf 135802505339063) (lf 954857684640055340) (lf 135802505339063) (lf 135802505339063)) (node (lf 8265082710607389065360) (lf 747685508603494414) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 136905641205973)) (node (node (lf 106113677910161) (lf 900827140340645946) (lf 106113677910161) (lf 106113677910161)) (node (lf 4094124077) (lf 8265006136212335362102) (lf 4094124077) (lf 4094124077)) (node (lf 761931) (lf 765702107344224292) (lf 761931) (lf 761931)) (lf 3219847)))) (node (node (node (node (lf 548875) (lf 3522833) (lf 548875) (lf 548875)) (node (lf 1315075282931302404) (lf 1008913531800387648) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 34638576148511) (lf 9150539925943575281722) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321749) (lf 1071947981517602854) (lf 6510321749) (lf 6510321749))) (node (node (lf 10268844169) (lf 3244349) (lf 10268844169) (lf 10268844169)) (node (lf 1417261) (lf 7379562399781945344016) (lf 1417261) (lf 1417261)) (node (lf 6912794631) (lf 1062965521542905892) (lf 6912794631) (lf 6912794631)) (node (lf 15906676901) (lf 9002839860469435924516) (lf 15906676901) (lf 15906676901))) (node (node (lf 11879456905) (lf 3342697) (lf 11879456905) (lf 11879456905)) (node (lf 63225610002451) (lf 9150593950447406153752) (lf 63225610002451) (lf 63225610002451)) (node (lf 100948774286038799349235726) (lf 1044923083607834632) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906676909) (lf 8560136028093227171896) (lf 15906676909) (lf 15906676909))) (node (node (lf 3959644171) (lf 864780749256523806) (lf 3959644171) (lf 3959644171)) (node (lf 1515703) (lf 8265006130714777223212) (lf 1515703) (lf 1515703)) (node (lf 9003002018649834406036) (lf 6789167509130851991566) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 66528440295481))) (node (node (node (lf 7158066364012550996100) (lf 3440927) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144912192639614982) (lf 1008919579315667022) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 35738356260921) (lf 9150593972437638709312) (lf 35738356260921) (lf 35738356260921)) (node (lf 6510288977) (lf 855780696961564720) (lf 6510288977) (lf 6510288977))) (node (node (lf 1187979) (lf 3375433) (lf 1187979) (lf 1187979)) (node (lf 15906218155) (lf 8265096187314162008080) (lf 15906218155) (lf 15906218155)) (node (lf 57729796874249) (lf 950357389721616432) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266164902) (lf 6936804525309719674918) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46730922074117) (lf 3449251) (lf 46730922074117) (lf 46730922074117)) (node (lf 12013838485) (lf 8264961087021922041886) (lf 12013838485) (lf 12013838485)) (node (lf 53331750412365) (lf 8560054936911655288840) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040927409) (lf 8707800054874742849596) (lf 16040927409) (lf 16040927409))) (node (node (lf 1810593) (lf 900827139401121836) (lf 1810593) (lf 1810593)) (node (lf 16711622809) (lf 927841584031383598) (lf 16711622809) (lf 16711622809)) (node (lf 1728663) (lf 7674692289463813898254) (lf 1728663) (lf 1728663)) (lf 2056379))) (node (node (node (lf 13221798021) (lf 3162411) (lf 13221798021) (lf 13221798021)) (node (lf 12416589989) (lf 8264825971336519286800) (lf 12416589989) (lf 12416589989)) (node (lf 106115288670369) (lf 9150593983432754987092) (lf 106115288670369) (lf 106115288670369)) (node (lf 1925349) (lf 1062950677867495480) (lf 1925349) (lf 1925349))) (node (node (lf 43432789811215) (lf 3293521) (lf 43432789811215) (lf 43432789811215)) (node (lf 34637770743847) (lf 9150359763266782461976) (lf 34637770743847) (lf 34637770743847)) (node (lf 8560262142083443769480) (lf 1044951124644003900) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241481) (lf 6936804527508742930474) (lf 15638241481) (lf 15638241481))) (node (node (lf 2080579607) (lf 774708755769425936) (lf 2080579607) (lf 2080579607)) (node (lf 1098979476094877844) (lf 9150503881753393463326) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 114912858284177) (lf 7674701293364533772296) (lf 114912858284177) (lf 114912858284177)) (lf 16846332147)) (node (node (lf 105014031999119) (lf 113262784528430) (lf 105014031999119) (lf 105014031999119)) (node (lf 105015911211163) (lf 954875276826345518) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272277) (lf 1044923084413141012) (lf 15101272277) (lf 15101272277)) (lf 16779231422))) (node (node (node (lf 1122313) (lf 3162419) (lf 1122313) (lf 1122313)) (node (lf 32438747504683) (lf 864770297587679248) (lf 32438747504683) (lf 32438747504683)) (node (lf 55531042086981) (lf 950356288330924052) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315726437) (lf 6936723459416915230756) (lf 7315726437) (lf 7315726437))) (node (node (lf 44531361898505) (lf 3318163) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737416605713) (lf 9150422813661565763608) (lf 35737416605713) (lf 35737416605713)) (node (lf 12249124497688531386436) (lf 6789041405042750504968) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906726059) (lf 9003074050948594499626) (lf 15906726059) (lf 15906726059))) (node (node (lf 31337759285257) (lf 774708756306296856) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015642742935) (lf 7084369473998944649260) (lf 105015642742935) (lf 105015642742935)) (node (lf 679955) (lf 846764700405825550) (lf 679955) (lf 679955)) (lf 1117027414004498644)) (node (node (lf 15100813465) (lf 1008908582051905594) (lf 15100813465) (lf 15100813465)) (node (lf 106115557187757) (lf 9150503894947532996662) (lf 106115557187757) (lf 106115557187757)) (node (lf 679963) (lf 846766900637040676) (lf 679963) (lf 679963)) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3227925) (lf 1204357) (lf 1204357)) (node (lf 1417381) (lf 927851485340483656) (lf 1417381) (lf 1417381)) (node (lf 11732412989545260630046) (lf 7822320312737077985344) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 761941) (lf 828755800662409258) (lf 761941) (lf 761941))) (node (node (lf 7379382255801213173892) (lf 3375425) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 33538124898341) (lf 8265006115321614434320) (lf 33538124898341) (lf 33538124898341)) (node (lf 13490512007) (lf 1062965521677123622) (lf 13490512007) (lf 13490512007)) (node (lf 9003074085041038983332) (lf 8560136017098110894116) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 14027202705) (lf 3244399) (lf 14027202705) (lf 14027202705)) (node (lf 11289920815357025861650) (lf 7527046288075924013086) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 131405666967755) (lf 6493992579054663139336) (lf 131405666967755) (lf 131405666967755)) (node (lf 1648378493627318350) (lf 7674728341350577111096) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 1532059) (lf 927848736225869854) (lf 1532059) (lf 1532059)) (node (lf 136902151184567) (lf 7822320301741961707564) (lf 136902151184567) (lf 136902151184567)) (node (lf 729159) (lf 6936768483318561112078) (lf 729159) (lf 729159)) (lf 8121032761))) (node (node (node (lf 4630585349) (lf 3178789) (lf 4630585349) (lf 4630585349)) (node (lf 15503515783) (lf 1117015863829921888) (lf 15503515783) (lf 15503515783)) (node (lf 4362592305) (lf 8265069196502723313736) (lf 4362592305) (lf 4362592305)) (node (lf 123709823844560) (lf 1062946279820984368) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 1417361) (lf 3375437) (lf 1417361) (lf 1417361)) (node (lf 15906218149) (lf 711652307095502872) (lf 15906218149) (lf 15906218149)) (node (lf 99135754527527676485861384) (lf 1044951123838697520) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1621361843598311524) (lf 7674692302657953431590) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1243039678253408260) (lf 3219847) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 12685090965) (lf 9150422816960100646942) (lf 12685090965) (lf 12685090965)) (node (lf 53331750412305) (lf 6936768480020026228744) (lf 53331750412305) (lf 53331750412305)) (node (lf 15906513073) (lf 9003056046445689634876) (lf 15906513073) (lf 15906513073))) (node (node (lf 1810621) (lf 1008900885470511148) (lf 1810621) (lf 1810621)) (node (lf 33539064487979) (lf 927843783054671918) (lf 33539064487979) (lf 33539064487979)) (node (lf 1108004269683425430) (lf 9002857862773317533710) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 1007677))) (node (node (node (lf 4764803079) (lf 3375405) (lf 4764803079) (lf 4764803079)) (node (lf 15637880997) (lf 7822131135164449013776) (lf 15637880997) (lf 15637880997)) (node (lf 869299194305052832) (lf 950360685572194312) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1925351) (lf 1044938478381236284) (lf 1925351) (lf 1925351))) (node (node (lf 43433863667727) (lf 3473749) (lf 43433863667727) (lf 43433863667727)) (node (lf 61027123585067) (lf 1116976278525034520) (lf 61027123585067) (lf 61027123585067)) (node (lf 5302214667) (lf 1098994320172548156) (lf 5302214667) (lf 5302214667)) (node (lf 15638241481) (lf 7010609518202224869418) (lf 15638241481) (lf 15638241481))) (node (node (lf 3691175943) (lf 878304191582781456) (lf 3691175943) (lf 3691175943)) (node (lf 31339772796967) (lf 9150539910550412492830) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027432137) (lf 8560226073697495678984) (lf 14027432137) (lf 14027432137)) (lf 16846315699)) (node (node (lf 855771900802154638) (lf 136352529055790) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 7010609527555859234970) (lf 1117015860944044078) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101272265) (lf 6789167512429386874900) (lf 15101272265) (lf 15101272265)) (lf 991329))) (node (node (node (lf 13745036271621) (lf 3359031) (lf 13745036271621) (lf 13745036271621)) (node (lf 58827026554891) (lf 954842291477266448) (lf 58827026554891) (lf 58827026554891)) (node (lf 117111747322053) (lf 116009483894820) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852630117) (lf 7010528450110397169700) (lf 7852630117) (lf 7852630117))) (node (node (lf 1225023082331250702) (lf 3473761) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 1369129474381430800) (lf 7822284261949826400280) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 13758980293) (lf 720657313366704136) (lf 13758980293) (lf 13758980293)) (node (lf 16846250155) (lf 7231952435987167510576) (lf 16846250155) (lf 16846250155))) (node (node (lf 10330573028832560988168) (lf 878304192119652376) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9076653869361651826838) (lf 9150404810258172526636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728659) (lf 1044923084010487822) (lf 1728659) (lf 1728659)) (lf 7986798647)) (node (node (lf 106113677861009) (lf 900825483422728227) (lf 106113677861009) (lf 106113677861009)) (node (lf 12953559213) (lf 7379562422871689527354) (lf 12953559213) (lf 12953559213)) (node (lf 1810643) (lf 1044925284241702948) (lf 1810643) (lf 1810643)) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3375385) (lf 1204359) (lf 1204359)) (node (lf 15369347237) (lf 1008916280780783688) (lf 15369347237) (lf 15369347237)) (node (lf 106115691372703) (lf 7822338327135587500096) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843421) (lf 936842191719497770) (lf 1843421) (lf 1843421))) (node (node (lf 1269899) (lf 3547567) (lf 1269899) (lf 1269899)) (node (lf 59926672416805) (lf 7822320286348798918672) (lf 59926672416805) (lf 59926672416805)) (node (lf 1646665) (lf 950360687853895722) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 8707718976887310499876) (lf 7047274567) (lf 7047274567))) (node (node (lf 82814444134824463330082835) (lf 3178869) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12550824083) (lf 9150359766565317345310) (lf 12550824083) (lf 12550824083)) (node (lf 131405532717199) (lf 6936723444023752441864) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943823) (lf 7674701321951836094524) (lf 16040943823) (lf 16040943823))) (node (node (lf 12550627475) (lf 94568939110444) (lf 12550627475) (lf 12550627475)) (node (lf 1581241) (lf 7822347323339725979692) (lf 1581241) (lf 1581241)) (node (lf 581655) (lf 7010564466812788293646) (lf 581655) (lf 581655)) (lf 1121531563521802424))) (node (node (node (lf 1122437) (lf 3309861) (lf 1122437) (lf 1122437)) (node (lf 11208532105) (lf 684626311284719632) (lf 11208532105) (lf 11208532105)) (node (lf 4362543153) (lf 7822347340931912024140) (lf 4362543153) (lf 4362543153)) (node (lf 123709555343520) (lf 846774597218435122) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 1679533) (lf 3359055) (lf 1679533) (lf 1679533)) (node (lf 26941189349391) (lf 774702701878804504) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912455598217) (lf 950362887414054962) (lf 114912455598217) (lf 114912455598217)) (node (lf 1621361843598295112) (lf 9002857875967457067046) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 10268876933) (lf 3473789) (lf 10268876933) (lf 10268876933)) (node (lf 16443187349) (lf 7822284265248361283614) (lf 16443187349) (lf 16443187349)) (node (lf 53331750363153) (lf 7674647250169005228040) (lf 53331750363153) (lf 53331750363153)) (node (lf 1071986469257216176) (lf 9003074085033454960744) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 10551960982613777399830) (lf 1116999921515298860) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 94905178124558541550600218) (lf 918839882200645678) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8120901717) (lf 738678309751390228) (lf 8120901717) (lf 8120901717)) (lf 892989))) (node (node (node (lf 11208302727) (lf 3408175) (lf 11208302727) (lf 11208302727)) (node (lf 15637815433) (lf 6862963493724590800912) (lf 15637815433) (lf 15637815433)) (node (lf 565315) (lf 1098994316682887176) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 936856485370658884) (lf 1990891) (lf 1990891))) (node (node (lf 711647915559436422) (lf 3408215) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 61026049777679) (lf 8264961083723387158552) (lf 61026049777679) (lf 61026049777679)) (node (lf 13893197963) (lf 1098994321514725456) (lf 13893197963) (lf 13893197963)) (node (lf 16712016073) (lf 8707709972986590625834) (lf 16712016073) (lf 16712016073))) (node (node (lf 10671546515) (lf 918841536031588368) (lf 10671546515) (lf 10671546515)) (node (lf 93696104730989123407855638) (lf 864785690750468140) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101206729) (lf 8707908112678497615880) (lf 15101206729) (lf 15101206729)) (lf 13724918087124272316500)) (node (node (lf 12953329823) (lf 1008913531129298998) (lf 12953329823) (lf 12953329823)) (node (lf 9224218816401005428890) (lf 7379562420672666271798) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14564270233) (lf 8707655917696434176020) (lf 14564270233) (lf 14564270233)) (lf 211114286383168))) (node (node (node (lf 9740205143286557491204) (lf 3178809) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 90068884532266470469812234) (lf 7822239221555506102288) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8412670172896167502018) (lf 116010423418930) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564517) (lf 9002776810074652622884) (lf 7852564517) (lf 7852564517))) (node (node (lf 10805715087) (lf 3260771) (lf 10805715087) (lf 10805715087)) (node (lf 106114751766673) (lf 7600959361861928157208) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832738501) (lf 765699906710355976) (lf 14832738501) (lf 14832738501)) (node (lf 7315742797) (lf 7231970450385677025328) (lf 7315742797) (lf 7315742797))) (node (node (lf 6789122479188201341064) (lf 918841536568459288) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 66524816023607) (lf 7600896322462261133356) (lf 66524816023607) (lf 66524816023607)) (node (lf 102762089264516544363790356) (lf 6272631653468280750094) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2023667)) (node (node (lf 319523) (lf 918841539252813888) (lf 319523) (lf 319523)) (node (lf 1564735) (lf 8265006138411358617658) (lf 1564735) (lf 1564735)) (node (lf 1728715) (lf 765703206855852070) (lf 1728715) (lf 1728715)) (lf 3260681))))) (node (node (node (node (node (lf 155655) (lf 3440913) (lf 155655) (lf 155655)) (node (lf 1400995) (lf 1008911876090232867) (lf 1400995) (lf 1400995)) (node (lf 35738356211743) (lf 7822338323837052616762) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056347) (lf 882796797167697958) (lf 2056347) (lf 2056347))) (node (node (lf 10268778631) (lf 3391803) (lf 10268778631) (lf 10268778631)) (node (lf 1053936882281627786) (lf 7822257235954015617040) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1630279) (lf 950352990869733412) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 8707655926492527198244) (lf 15638241445) (lf 15638241445))) (node (node (lf 97317584773263) (lf 3228009) (lf 97317584773263) (lf 97317584773263)) (node (lf 1466419) (lf 9150512885654113337368) (lf 1466419) (lf 1466419)) (node (lf 61028331806791) (lf 855771899257929736) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906726093) (lf 9002857881465015205936) (lf 15906726093) (lf 15906726093))) (node (node (lf 7969822190145161560200) (lf 878296495940796446) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1405189058262908952) (lf 7527136367765052981292) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 134704470204565) (lf 6936723447322287325198) (lf 134704470204565) (lf 134704470204565)) (lf 2039929))) (node (node (node (lf 1597579) (lf 3522841) (lf 1597579) (lf 1597579)) (node (lf 10846928735012479320070) (lf 1008918479804039244) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12819292319) (lf 9150512907644345892928) (lf 12819292319) (lf 12819292319)) (node (lf 778319) (lf 801737501433020464) (lf 778319) (lf 778319))) (node (node (lf 13624270987) (lf 3293509) (lf 13624270987) (lf 13624270987)) (node (lf 103915460059301) (lf 7822347307946563190800) (lf 103915460059301) (lf 103915460059301)) (node (lf 57729796874309) (lf 1062965521945559082) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 6789194543922755797030) (lf 16040911015) (lf 16040911015))) (node (node (lf 7748434236364146507923) (lf 3375481) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16443187379) (lf 1116979577059917854) (lf 16443187379) (lf 16443187379)) (node (lf 1071970524325265550) (lf 7010528434717234380808) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16040960209) (lf 8707746011679214305340) (lf 16040960209) (lf 16040960209))) (node (node (lf 1319061) (lf 864785690951942188) (lf 1319061) (lf 1319061)) (node (lf 16711622809) (lf 9150593961442522431532) (lf 16711622809) (lf 16711622809)) (node (lf 1777815) (lf 8560117990604973473806) (lf 1777815) (lf 1777815)) (lf 1007675))) (node (node (node (lf 1351813) (lf 3260711) (lf 1351813) (lf 1351813)) (node (lf 12416508041) (lf 7526956208386795044880) (lf 12416508041) (lf 12416508041)) (node (lf 106115691389089) (lf 9150593979034708475980) (lf 106115691389089) (lf 106115691389089)) (node (lf 942187) (lf 882806692772347960) (lf 942187) (lf 942187))) (node (node (lf 17043571204103) (lf 3539279) (lf 17043571204103) (lf 17043571204103)) (node (lf 34637904994319) (lf 7600833261072361553944) (lf 34637904994319) (lf 34637904994319)) (node (lf 7969930299079227113608) (lf 950367286131720252) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16712016103) (lf 8560081977201117233194) (lf 16712016103) (lf 16712016103))) (node (node (lf 14295408773) (lf 734170311808974864) (lf 14295408773) (lf 14295408773)) (node (lf 846777896962130068) (lf 9150485867354883948574) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 114912858317001) (lf 8560136001704948105224) (lf 114912858317001) (lf 114912858317001)) (lf 7986913395)) (node (node (lf 105014166282391) (lf 109964249595950) (lf 105014166282391) (lf 105014166282391)) (node (lf 105015911276715) (lf 927851479636181038) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120901705) (lf 828750302298963988) (lf 8120901705) (lf 8120901705)) (lf 16846282943))) (node (node (node (lf 11208417415) (lf 3244337) (lf 11208417415) (lf 11208417415)) (node (lf 1044936279761125512) (lf 8264916043329066860560) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1613893) (lf 1098994317085540366) (lf 1613893) (lf 1613893)) (node (lf 1597603) (lf 1062977066146562152) (lf 1597603) (lf 1597603))) (node (node (lf 927828394254614662) (lf 3359067) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 35737416622125) (lf 7600896311467144855576) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928820162629) (lf 720654014831771656) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 8707800044979138199594) (lf 16040960235) (lf 16040960235))) (node (node (lf 6715326495144419672198) (lf 1008913528579162128) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015642841255) (lf 1008900880973807660) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728595) (lf 765699907113009166) (lf 1728595) (lf 1728595)) (lf 16712114405)) (node (node (lf 123708011454623) (lf 918841538850160698) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362575917) (lf 9150449851752004452406) (lf 4362575917) (lf 4362575917)) (node (lf 761883) (lf 792723705108496420) (lf 761883) (lf 761883)) (lf 3252619)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3358995) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1315106069726666786) (lf 1116998271643877440) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 34638576082975) (lf 9150593969139103825978) (lf 34638576082975) (lf 34638576082975)) (node (lf 6510321741) (lf 1098969579281874982) (lf 6510321741) (lf 6510321741))) (node (node (lf 110511187435657) (lf 3277117) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055131685) (lf 7527136352371890192400) (lf 26941055131685) (lf 26941055131685)) (node (lf 98531217785703672605851654) (lf 950352991003951142) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547845) (lf 7010609514903689986084) (lf 16443547845) (lf 16443547845))) (node (node (lf 14026940553) (lf 3195245) (lf 14026940553) (lf 14026940553)) (node (lf 11289668611578869858322) (lf 774706000413687838) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 100949364644900102929465358) (lf 1062937482117349384) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906480301) (lf 8707709980683172020280) (lf 15906480301) (lf 15906480301))) (node (node (lf 1302683) (lf 878307491057238046) (lf 1302683) (lf 1302683)) (node (lf 12416639129) (lf 9150449846254446313516) (lf 12416639129) (lf 12416639129)) (node (lf 9003002017000365523092) (lf 6936741461720796839950) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8121131113))) (node (node (node (lf 1089541) (lf 3473695) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 1117005970372755534) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592317) (lf 7822338331533634011208) (lf 4362592317) (lf 4362592317)) (node (lf 12986944728738600517712) (lf 882802294725836848) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1417355) (lf 3408201) (lf 1417355) (lf 1417355)) (node (lf 11879686309) (lf 9150539902853831098384) (lf 11879686309) (lf 11879686309)) (node (lf 99135754527527676485877828) (lf 950360688256548912) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1908841) (lf 8560118003799113007142) (lf 1908841) (lf 1908841))) (node (node (lf 1243006692703223812) (lf 3506553) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16443138213) (lf 7084387480700872769566) (lf 16443138213) (lf 16443138213)) (node (lf 44535523155985) (lf 8707628889501600137224) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040730801) (lf 8781587031169715273788) (lf 16040730801) (lf 16040730801))) (node (node (lf 14832607393) (lf 927848737165393964) (lf 14832607393) (lf 14832607393)) (node (lf 1531963) (lf 1008906378532012078) (lf 1531963) (lf 1531963)) (node (lf 2023623) (lf 8560136005003482988558) (lf 2023623) (lf 2023623)) (lf 16846315707))) (node (node (node (lf 1105927) (lf 3195179) (lf 1105927) (lf 1105927)) (node (lf 11879620745) (lf 9150269686876188377104) (lf 11879620745) (lf 11879620745)) (node (lf 7121298999747529801888) (lf 116009886015530) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1990885) (lf 1098979474886524984) (lf 1990885) (lf 1990885))) (node (node (lf 43433863553039) (lf 3375445) (lf 43433863553039) (lf 43433863553039)) (node (lf 25841409253391) (lf 864774695634190360) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560262142083443753096) (lf 1062952873400885308) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1908965) (lf 8560118005998136262698) (lf 1908965) (lf 1908965))) (node (node (lf 1677910023) (lf 878296495001272336) (lf 1677910023) (lf 1677910023)) (node (lf 1098981675118133396) (lf 8265069173412979130398) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 15101206735) (lf 7674728314962298044424) (lf 15101206735) (lf 15101206735)) (lf 16443662515)) (node (node (lf 720663361889681550) (lf 123156241842222) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 138001528610987) (lf 1117004865827602478) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564368585) (lf 1062937482922655764) (lf 14564368585) (lf 14564368585)) (lf 16779165886))) (node (node (node (lf 13745036271623) (lf 3195187) (lf 13745036271623) (lf 13745036271623)) (node (lf 25841543503883) (lf 900799095143514128) (lf 25841543503883) (lf 25841543503883)) (node (lf 97926681079912863791333380) (lf 950362885400789012) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 6494019616045590200356) (lf 7852597349) (lf 7852597349))) (node (node (lf 44533509398543) (lf 3375457) (lf 44533509398543) (lf 44533509398543)) (node (lf 11215908654132681342992) (lf 7379562404179991855128) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12249124504285802504266) (lf 6936615357632695353352) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16846282987) (lf 6936777509209513541680) (lf 16846282987) (lf 16846282987))) (node (node (lf 10330573011789929414664) (lf 878296495538143256) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 135802505322663) (lf 7379517379178834346028) (lf 135802505322663) (lf 135802505322663)) (node (lf 1745107) (lf 855771899660582926) (lf 1745107) (lf 1745107)) (lf 2023543)) (node (node (lf 12953329809) (lf 1008913531397734458) (lf 12953329809) (lf 12953329809)) (node (lf 12953559227) (lf 8265069186607118663734) (lf 12953559227) (lf 12953559227)) (node (lf 614427) (lf 855774099891798052) (lf 614427) (lf 614427)) (lf 3326211)))) (node (node (node (node (lf 1335429) (lf 3277077) (lf 1335429) (lf 1335429)) (node (lf 15369347237) (lf 927851487487967304) (lf 15369347237) (lf 15369347237)) (node (lf 106115691405495) (lf 8265042170506912530496) (lf 106115691405495) (lf 106115691405495)) (node (lf 761933) (lf 846770199171924010) (lf 761933) (lf 761933))) (node (node (lf 1138699) (lf 3408193) (lf 1138699) (lf 1138699)) (node (lf 59926403964965) (lf 9150449830861283524624) (lf 59926403964965) (lf 59926403964965)) (node (lf 15503843527) (lf 1098994318696153126) (lf 15503843527) (lf 15503843527)) (node (lf 1892455) (lf 8707709969688055742500) (lf 1892455) (lf 1892455))) (node (node (lf 7674638256168252850312) (lf 3285391) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12550856883) (lf 7600833264370896437278) (lf 12550856883) (lf 12550856883)) (node (lf 114912858300559) (lf 6936714436824497684488) (lf 114912858300559) (lf 114912858300559)) (node (lf 1648378493627318318) (lf 8560226100085774745656) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 10671579283) (lf 954870333990141982) (lf 10671579283) (lf 10671579283)) (node (lf 12416639129) (lf 8265042159511796252716) (lf 12416639129) (lf 12416639129)) (node (lf 729111) (lf 7010555459613533536270) (lf 729111) (lf 729111)) (lf 113643491687329514818043960))) (node (node (node (lf 2483200005) (lf 3195173) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981061849222) (lf 1117015865977405536) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 35738222010417) (lf 9150512912042392404040) (lf 35738222010417) (lf 35738222010417)) (node (lf 1013430876934635680) (lf 1071953479075741744) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 1679505) (lf 3391821) (lf 1679505) (lf 1679505)) (node (lf 8707709976289488486564) (lf 7084261376612771282968) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912455614601) (lf 1062965522348212272) (lf 114912455614601) (lf 114912455614601)) (node (lf 1621353597059760200) (lf 8560136018197622521894) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10268876947) (lf 3375485) (lf 10268876947) (lf 10268876947)) (node (lf 16443220153) (lf 7379562407478526738462) (lf 16443220153) (lf 16443220153)) (node (lf 53331750395977) (lf 7010555456314998652936) (lf 53331750395977) (lf 53331750395977)) (node (lf 15638077617) (lf 8781713131959281877052) (lf 15638077617) (lf 15638077617))) (node (node (lf 990895282853200020) (lf 1008900880973979692) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 34638576115755) (lf 1008908577555300398) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777753) (lf 8560145012202737745934) (lf 1777753) (lf 1777753)) (lf 958573))) (node (node (node (lf 2617368583) (lf 3391789) (lf 2617368583) (lf 2617368583)) (node (lf 15637717129) (lf 9150296708473952649232) (lf 15637717129) (lf 15637717129)) (node (lf 869299194036617376) (lf 950362884595482632) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1990887) (lf 1062952876890751036) (lf 1990887) (lf 1990887))) (node (node (lf 87420906365067) (lf 3490133) (lf 87420906365067) (lf 87420906365067)) (node (lf 61026049810447) (lf 6863008534118911098904) (lf 61026049810447) (lf 61026049810447)) (node (lf 13893214411) (lf 1062965523690389572) (lf 13893214411) (lf 13893214411)) (node (lf 16712016073) (lf 7231970447087142141994) (lf 16712016073) (lf 16712016073))) (node (node (lf 10268893331) (lf 864780748316999696) (lf 10268893331) (lf 10268893331)) (node (lf 65424767508531) (lf 9150593953745941037086) (lf 65424767508531) (lf 65424767508531)) (node (lf 15101206733) (lf 8707800026287440527368) (lf 15101206733) (lf 15101206733)) (lf 9224480056519836713138)) (node (node (lf 855771350710796430) (lf 878304194132918326) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9224227824150620029098) (lf 7084387493895012302902) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16711950553) (lf 6936741465019331723284) (lf 16711950553) (lf 16711950553)) (lf 991297))) (node (node (node (lf 40133852274697) (lf 3408183) (lf 40133852274697) (lf 40133852274697)) (node (lf 90067113590792198824411146) (lf 1008885487811018768) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 125907840344261) (lf 93469226459178) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693637) (lf 7674611236765148987428) (lf 7315693637) (lf 7315693637))) (node (node (lf 10035389090457605750792) (lf 3514795) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1369129474381414416) (lf 8265006119719660945432) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 15906480331) (lf 7674512142180183867400) (lf 15906480331) (lf 15906480331)) (node (lf 15772246187) (lf 8560118009296671146032) (lf 15772246187) (lf 15772246187))) (node (node (lf 101715631349909) (lf 864780748853870616) (lf 101715631349909) (lf 101715631349909)) (node (lf 9076653868811560468630) (lf 7084387488397454164012) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1744981) (lf 1062937482520002574) (lf 1744981) (lf 1744981)) (lf 2040055)) (node (node (lf 123705863905425) (lf 900825489529700416) (lf 123705863905425) (lf 123705863905425)) (node (lf 1581245) (lf 7527136375461634375738) (lf 1581245) (lf 1581245)) (node (lf 1810635) (lf 1062939682751217700) (lf 1810635) (lf 1810635)) (lf 3178761)))) (node (node (node (node (lf 1335431) (lf 3408153) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 1117002671837872200) (lf 1368103) (lf 1368103)) (node (lf 12953575607) (lf 8265060184905422045248) (lf 12953575607) (lf 12953575607)) (node (lf 14832804045) (lf 1044928582776586282) (lf 14832804045) (lf 14832804045))) (node (node (lf 1400971) (lf 3178821) (lf 1400971) (lf 1400971)) (node (lf 59927477755949) (lf 8265042144118633463824) (lf 59927477755949) (lf 59927477755949)) (node (lf 44535120453701) (lf 950362886877184042) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274535) (lf 8707800041680603316260) (lf 7047274535) (lf 7047274535))) (node (node (lf 10134659219) (lf 3277173) (lf 10134659219) (lf 10134659219)) (node (lf 16308986035) (lf 819741997224280094) (lf 16308986035) (lf 16308986035)) (node (lf 1071971074416656582) (lf 7674593206973476683784) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1958119) (lf 8707718990081450033212) (lf 1958119) (lf 1958119))) (node (node (lf 12550627467) (lf 107213926809644) (lf 12550627467) (lf 12550627467)) (node (lf 12953526425) (lf 8265069181109560524844) (lf 12953526425) (lf 12953526425)) (node (lf 103367511432038938879508502) (lf 6936804512115580141582) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 9187586568371679461560))) (node (node (node (lf 10000343173) (lf 3326245) (lf 10000343173) (lf 10000343173)) (node (lf 15637733541) (lf 6715299469142098378768) (lf 15637733541) (lf 15637733541)) (node (lf 11806208975238779568176) (lf 8265069198701746569292) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 843877) (lf 936846589766008882) (lf 843877) (lf 843877))) (node (node (lf 918828891648376964) (lf 3408207) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 61026184060971) (lf 6715389545532692463640) (lf 61026184060971) (lf 61026184060971)) (node (lf 128106595131529) (lf 1062965522482430002) (lf 128106595131529) (lf 128106595131529)) (node (lf 16712016103) (lf 6789194546121779052586) (lf 16712016103) (lf 16712016103))) (node (node (lf 1253525) (lf 3506557) (lf 1253525) (lf 1253525)) (node (lf 12684927125) (lf 8265006123018195828766) (lf 12684927125) (lf 12684927125)) (node (lf 12396644407632502292552) (lf 6936804508817045258248) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 130857723101360)) (node (node (lf 10551960982613777399822) (lf 107214597963822) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 105016045559987) (lf 927847081589604398) (lf 105016045559987) (lf 105016045559987)) (node (lf 5973385241) (lf 747685509006147604) (lf 5973385241) (lf 5973385241)) (lf 761917))) (node (node (node (lf 13355786375) (lf 3457327) (lf 13355786375) (lf 13355786375)) (node (lf 15637880969) (lf 7084324422609508073488) (lf 15637880969) (lf 15637880969)) (node (lf 581699) (lf 116009215311886) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 1062957274937262148) (lf 1925315) (lf 1925315))) (node (node (lf 7600770206283894702214) (lf 3424599) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 61027123585039) (lf 9150404799263056248856) (lf 61027123585039) (lf 61027123585039)) (node (lf 8634004080183119200394) (lf 1062977069569114216) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925227) (lf 8781496949281563050026) (lf 1925227) (lf 1925227))) (node (node (lf 12282159251) (lf 927848735286345744) (lf 12282159251) (lf 12282159251)) (node (lf 93696104730989123407757334) (lf 900814488306303020) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709085524113) (lf 6789068429939049660430) (lf 123709085524113) (lf 123709085524113)) (lf 136905641320661)) (node (node (lf 15100813471) (lf 1116999922186387510) (lf 15100813471) (lf 15100813471)) (node (lf 9224227823600260169882) (lf 7527136373262611120182) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16711884953) (lf 7231970434992514236436) (lf 16711884953) (lf 16711884953)) (lf 3162371))) (node (node (node (lf 9740205143287027277830) (lf 3211577) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 90068884532267569981440010) (lf 8264961079325340647440) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7822338331541218279556) (lf 116011094507580) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778560549) (lf 6936768495413189017636) (lf 6778560549) (lf 6778560549))) (node (node (lf 11879456911) (lf 3309923) (lf 11879456911) (lf 11879456911)) (node (lf 12953460909) (lf 7822320290746845429784) (lf 12953460909) (lf 12953460909)) (node (lf 15906480325) (lf 792721504474628104) (lf 15906480325) (lf 15906480325)) (node (lf 7315742765) (lf 7674692308155511570480) (lf 7315742765) (lf 7315742765))) (node (node (lf 7969714099905612644488) (lf 927848735823216664) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 66524279136281) (lf 7822257251347178405932) (lf 66524279136281) (lf 66524279136281)) (node (lf 102762974726248130400632852) (lf 6936714440123032567822) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16577880247)) (node (node (lf 352291) (lf 927847087293972544) (lf 352291) (lf 352291)) (node (lf 35738356244535) (lf 9150449853951027707962) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056403) (lf 792724804620124198) (lf 2056403) (lf 2056403)) (lf 3293449))))) (node (node (node (node (node (lf 548871) (lf 3457297) (lf 548871) (lf 548871)) (node (lf 1466531) (lf 1008911880586788928) (lf 1466531) (lf 1466531)) (node (lf 35738356146207) (lf 9150503897146556252218) (lf 35738356146207) (lf 35738356146207)) (node (lf 1126020867216195738) (lf 936839992696242214) (lf 1126020867216195738) (lf 1126020867216195738))) (node (node (lf 13490004103) (lf 3506491) (lf 13490004103) (lf 13490004103)) (node (lf 8633913990596238000266) (lf 8264979093723850162192) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5302198343) (lf 950356289404665892) (lf 5302198343) (lf 5302198343)) (node (lf 16443613413) (lf 6936804524210208047140) (lf 16443613413) (lf 16443613413))) (node (node (lf 114909770817679) (lf 3260777) (lf 114909770817679) (lf 114909770817679)) (node (lf 32439284424723) (lf 8265096191712208519192) (lf 32439284424723) (lf 32439284424723)) (node (lf 61028331806735) (lf 882793497022201864) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906726061) (lf 7231970454783723536440) (lf 15906726061) (lf 15906726061))) (node (node (lf 1269787) (lf 107212987285534) (lf 1269787) (lf 1269787)) (node (lf 1405189058732695576) (lf 7600923344060025405484) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 9003002018649834406084) (lf 7010510423617259749390) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8121147497))) (node (node (node (lf 1335443) (lf 3359007) (lf 1335443) (lf 1335443)) (node (lf 10847144912193109418018) (lf 1117004870861127756) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 864796144299327646) (lf 8265096213702441074752) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 778271) (lf 828759099197292592) (lf 778271) (lf 778271))) (node (node (lf 11476885643) (lf 3342661) (lf 11476885643) (lf 11476885643)) (node (lf 11611234469) (lf 8265069165716397735952) (lf 11611234469) (lf 11611234469)) (node (lf 44535120437257) (lf 1071972721200316458) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 6936768496512700645414) (lf 16577781927) (lf 16577781927))) (node (node (lf 1220629) (lf 3408249) (lf 1220629) (lf 1220629)) (node (lf 12685041829) (lf 6863008537417445982238) (lf 12685041829) (lf 12685041829)) (node (lf 1712209) (lf 7231889363602151653384) (lf 1712209) (lf 1712209)) (node (lf 16040960177) (lf 8781532987974186729532) (lf 16040960177) (lf 16040960177))) (node (node (lf 14832378005) (lf 878307491996762156) (lf 14832378005) (lf 14832378005)) (node (lf 16711688377) (lf 837769590141796398) (lf 16711688377) (lf 16711688377)) (node (lf 1728711) (lf 7010609502809062080526) (lf 1728711) (lf 1728711)) (lf 2056435))) (node (node (node (lf 1613957) (lf 3309863) (lf 1613957) (lf 1613957)) (node (lf 15637880999) (lf 7600743184681767469072) (lf 15637880999) (lf 15637880999)) (node (lf 106115691323553) (lf 9150539936938691559502) (lf 106115691323553) (lf 106115691323553)) (node (lf 106994141370981130044981282) (lf 936849888300892216) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 43431850270727) (lf 3211601) (lf 43431850270727) (lf 43431850270727)) (node (lf 61027123601455) (lf 7822194189957278826520) (lf 61027123601455) (lf 61027123601455)) (node (lf 8560226109437932765320) (lf 950373883201585212) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257865) (lf 8707655929791062081578) (lf 15638257865) (lf 15638257865))) (node (node (lf 1745045) (lf 878285499884830736) (lf 1745045) (lf 1745045)) (node (lf 1098981675520901284) (lf 7600977379558972555294) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 14027448525) (lf 8707709954294892953608) (lf 14027448525) (lf 14027448525)) (lf 7852679219)) (node (node (lf 105014166282383) (lf 112163272884270) (lf 105014166282383) (lf 105014166282383)) (node (lf 105015911276699) (lf 1008916274136809518) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973286937) (lf 846764700808478740) (lf 5973286937) (lf 5973286937)) (lf 16577847487))) (node (node (node (lf 13356032135) (lf 3309873) (lf 13356032135) (lf 13356032135)) (node (lf 1044936280432230536) (lf 9150359758868735950864) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 46734412161093) (lf 116009215361044) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 1099005863165591656) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1187857) (lf 3391835) (lf 1187857) (lf 1187857)) (node (lf 26941189365777) (lf 7822257240352062128152) (lf 26941189365777) (lf 26941189365777)) (node (lf 100344827939109294114947140) (lf 6272532570977943535624) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846266603) (lf 8707908131370195288106) (lf 16846266603) (lf 16846266603))) (node (node (lf 1253401) (lf 1116999919636250640) (lf 1253401) (lf 1253401)) (node (lf 105015642841239) (lf 1116987273641312300) (lf 105015642841239) (lf 105015642841239)) (node (lf 696403) (lf 792721504877281294) (lf 696403) (lf 696403)) (lf 16712114389)) (node (node (lf 10805780625) (lf 927848738104918074) (lf 10805780625) (lf 10805780625)) (node (lf 1423172670715281452) (lf 8265042165009354391606) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 778267) (lf 801730904363253796) (lf 778267) (lf 778267)) (lf 3285391)))) (node (node (node (node (lf 1106053) (lf 3178773) (lf 1106053) (lf 1106053)) (node (lf 10773348923200854310916) (lf 1116999922857476160) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 34638307647519) (lf 7527172407557188288576) (lf 34638307647519) (lf 34638307647519)) (node (lf 794717) (lf 792727003643379754) (lf 794717) (lf 794717))) (node (node (lf 13490069641) (lf 3162431) (lf 13490069641) (lf 13490069641)) (node (lf 33538393350187) (lf 7600923328666862616592) (lf 33538393350187) (lf 33538393350187)) (node (lf 13893181639) (lf 950356289538883622) (lf 13893181639) (lf 13893181639)) (node (lf 16443547813) (lf 7231970443788607258660) (lf 16443547813) (lf 16443547813))) (node (node (lf 11879587985) (lf 3244397) (lf 11879587985) (lf 11879587985)) (node (lf 11289920815357227327522) (lf 7084324430306089467934) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 100949364644900102929432590) (lf 1098966279136378888) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1067481769849749676) (lf 8781496956978144444472) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1269907) (lf 900827138461597726) (lf 1269907) (lf 1269907)) (node (lf 16711622839) (lf 7527172396562072010796) (lf 16711622839) (lf 16711622839)) (node (lf 729171) (lf 8707628892800135020558) (lf 729171) (lf 729171)) (lf 8121131065))) (node (node (node (lf 1409359877) (lf 3490079) (lf 1409359877) (lf 1409359877)) (node (lf 12282290311) (lf 1008922877850550356) (lf 12282290311) (lf 12282290311)) (node (lf 35738356228145) (lf 8265060189303468556360) (lf 35738356228145) (lf 35738356228145)) (node (lf 123709890896033) (lf 936845490254381104) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1679499) (lf 3424585) (lf 1679499) (lf 1679499)) (node (lf 12685025453) (lf 9150593946049359642640) (lf 12685025453) (lf 12685025453)) (node (lf 99135164195684672269221896) (lf 950362887279837232) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66527500755017) (lf 7010609516003201613862) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10182981044251920580612) (lf 3539321) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16443138197) (lf 7527109338470707314718) (lf 16443138197) (lf 16443138197)) (node (lf 53331750412361) (lf 9002776794681489833992) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906709713) (lf 8707908141265799938108) (lf 15906709713) (lf 15906709713))) (node (node (lf 1548437) (lf 954870334929666092) (lf 1548437) (lf 1548437)) (node (lf 34638710399027) (lf 1116992771199516718) (lf 34638710399027) (lf 34638710399027)) (node (lf 1630359) (lf 8707709957593427836942) (lf 1630359) (lf 1630359)) (lf 16846250171))) (node (node (node (lf 1006706695) (lf 3244331) (lf 1006706695) (lf 1006706695)) (node (lf 15637815461) (lf 6346391609265000529936) (lf 15637815461) (lf 15637815461)) (node (lf 869299194305118384) (lf 950352988990685192) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876163) (lf 882808891795603516) (lf 1876163) (lf 1876163))) (node (node (lf 43432789794827) (lf 3391829) (lf 43432789794827) (lf 43432789794827)) (node (lf 61026049810471) (lf 927825091356901400) (lf 61026049810471) (lf 61026049810471)) (node (lf 1663051) (lf 1062965523153518652) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 8707691958588081111082) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3691192343) (lf 89619861717008) (lf 3691192343) (lf 3691192343)) (node (lf 1098981675520786580) (lf 9150512888952648220702) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 14027448465) (lf 8707745983091911983112) (lf 14027448465) (lf 14027448465)) (lf 16846348531)) (node (node (lf 855771900802187414) (lf 123158389325870) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 102816351084699) (lf 1117005965339246638) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711885013) (lf 6936714443421567451156) (lf 16711885013) (lf 16711885013)) (lf 16510730430))) (node (node (node (lf 40133315338247) (lf 3227955) (lf 40133315338247) (lf 40133315338247)) (node (lf 58827831877675) (lf 918813493921431568) (lf 58827831877675) (lf 58827831877675)) (node (lf 97926681115941660810297348) (lf 1062965520469164052) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 6789167521225479897124) (lf 7047258181) (lf 7047258181))) (node (node (lf 44533509398537) (lf 3408225) (lf 44533509398537) (lf 44533509398537)) (node (lf 1369129474381430828) (lf 7527136356769936703512) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 12249124504285802504260) (lf 7010402333927667777544) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 16040943819) (lf 6936804530807277813808) (lf 16040943819) (lf 16040943819))) (node (node (lf 10330573028832560988180) (lf 107212584632344) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9076653869361651925142) (lf 7822239236948668891180) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728707) (lf 882793497424855054) (lf 1728707) (lf 1728707)) (lf 8121147447)) (node (node (lf 15100813457) (lf 1116994973108994106) (lf 15100813457) (lf 15100813457)) (node (lf 12685107373) (lf 9150512902146787754038) (lf 12685107373) (lf 12685107373)) (node (lf 1007643) (lf 882795697656070180) (lf 1007643) (lf 1007643)) (lf 3350935)))) (node (node (node (node (lf 1597573) (lf 3293461) (lf 1597573) (lf 1597573)) (node (lf 1351813) (lf 954873085252239432) (lf 1351813) (lf 1351813)) (node (lf 106115691405471) (lf 9150485886046581620800) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101305045) (lf 855777398426681386) (lf 15101305045) (lf 15101305045))) (node (node (lf 2885804043) (lf 3440961) (lf 2885804043) (lf 2885804043)) (node (lf 59927477723179) (lf 7527172381168909221904) (lf 59927477723179) (lf 59927477723179)) (node (lf 13893165191) (lf 950356289807319082) (lf 13893165191) (lf 13893165191)) (node (lf 7449944167) (lf 8781496945983028166692) (lf 7449944167) (lf 7449944167))) (node (node (lf 1204243) (lf 3342703) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 7822194193255813709854) (lf 12282388627) (lf 12282388627)) (node (lf 114912858267791) (lf 7674584199774221926408) (lf 114912858267791) (lf 114912858267791)) (node (lf 13503516619794991923246) (lf 8707908139066776682552) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10671579275) (lf 1008913529518686238) (lf 10671579275) (lf 10671579275)) (node (lf 16711622839) (lf 9150485875051465343020) (lf 16711622839) (lf 16711622839)) (node (lf 680007) (lf 8707655914397899292686) (lf 680007) (lf 680007)) (lf 1121531563521933528))) (node (node (node (lf 4630683653) (lf 3227941) (lf 4630683653) (lf 4630683653)) (node (lf 11879637157) (lf 5829855753602429288464) (lf 11879637157) (lf 11879637157)) (node (lf 4362575929) (lf 9150539933640156676168) (lf 4362575929) (lf 4362575929)) (node (lf 123709823844512) (lf 1098975076840013872) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 1417349) (lf 3457357) (lf 1417349) (lf 1417349)) (node (lf 26941189349415) (lf 7600770210677578252312) (lf 26941189349415) (lf 26941189349415)) (node (lf 119311039013061) (lf 1071972721602969648) (lf 119311039013061) (lf 119311039013061)) (node (lf 13282196222757368004680) (lf 8707709970787567370278) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1220755) (lf 3391869) (lf 1220755) (lf 1220755)) (node (lf 12416491669) (lf 7527136360068471586846) (lf 12416491669) (lf 12416491669)) (node (lf 44535388905489) (lf 7674638242969750470664) (lf 44535388905489) (lf 44535388905489)) (node (lf 130857723298000) (lf 9003074060844199149628) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1302559) (lf 1008913530458210348) (lf 1302559) (lf 1302559)) (node (lf 94902964506261946789871642) (lf 1116994970222805038) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6510288981) (lf 9002866869972572291086) (lf 6510288981) (lf 6510288981)) (lf 958525))) (node (node (node (lf 9597689991) (lf 3457325) (lf 9597689991) (lf 9597689991)) (node (lf 12416589961) (lf 774698303832293392) (lf 12416589961) (lf 12416589961)) (node (lf 869298094524989600) (lf 950373879711924232) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1892547) (lf 1071960076145508412) (lf 1892547) (lf 1892547))) (node (node (lf 87420906365063) (lf 3539285) (lf 87420906365063) (lf 87420906365063)) (node (lf 34637770711055) (lf 7084369463003828371480) (lf 34637770711055) (lf 34637770711055)) (node (lf 15772262603) (lf 1098994320709419076) (lf 15772262603) (lf 15772262603)) (node (lf 2040041) (lf 7674692304856976687146) (lf 2040041) (lf 2040041))) (node (node (lf 10671562903) (lf 878307490117713936) (lf 10671562903) (lf 10671562903)) (node (lf 34638441930791) (lf 819749693805674540) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709085556881) (lf 8781587002582412951560) (lf 123709085556881) (lf 123709085556881)) (lf 2007157)) (node (node (lf 10805829785) (lf 878307492667850806) (lf 10805829785) (lf 10805829785)) (node (lf 9224227824150620029082) (lf 8264979114614571089974) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101272217) (lf 8707628896098669903892) (lf 15101272217) (lf 15101272217)) (lf 794689))) (node (node (node (lf 9739988966106397196292) (lf 3424567) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90068884532267570048622626) (lf 1116971880478523408) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 117111478853765) (lf 116009886548010) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693605) (lf 8560054952304818077732) (lf 7315693605) (lf 7315693605))) (node (node (lf 1225023082331250696) (lf 3539297) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 12953460909) (lf 9150449835259330035736) (lf 12953460909) (lf 12953460909)) (node (lf 14027432133) (lf 738678308946083848) (lf 14027432133) (lf 14027432133)) (node (lf 9224444023324234301610) (lf 8707691961886615994416) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 119307280490633) (lf 878307490654584856) (lf 119307280490633) (lf 119307280490633)) (node (lf 1515577) (lf 7379535393577343860780) (lf 1515577) (lf 1515577)) (node (lf 64327135043605) (lf 1071944681774759950) (lf 64327135043605) (lf 64327135043605)) (lf 16712130791)) (node (node (lf 8265006124671624741008) (lf 900825483422752832) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12953559213) (lf 7600923351756606799930) (lf 12953559213) (lf 12953559213)) (node (lf 2056413) (lf 1071946882005975076) (lf 2056413) (lf 2056413)) (lf 3211529)))) (node (node (node (node (lf 1597575) (lf 3424537) (lf 1597575) (lf 1597575)) (node (lf 30239724199943) (lf 927853686511222860) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953575583) (lf 9150503900445091135552) (lf 12953575583) (lf 12953575583)) (node (lf 1810645) (lf 1062942981286101034) (lf 1810645) (lf 1810645))) (node (node (lf 1663115) (lf 3195205) (lf 1663115) (lf 1663115)) (node (lf 59927477723173) (lf 9150485859658302554128) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729259987013) (lf 950367284923760682) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927719) (lf 8707908128071660404772) (lf 7449927719) (lf 7449927719))) (node (node (lf 10403094675) (lf 3309941) (lf 10403094675) (lf 10403094675)) (node (lf 8929061901273685835922) (lf 837756396002197534) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 936862535504150670) (lf 6494019600652427411464) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16040911055) (lf 8781505966376422457404) (lf 16040911055) (lf 16040911055))) (node (node (lf 1319067) (lf 878304193461829676) (lf 1319067) (lf 1319067)) (node (lf 16711688377) (lf 9150512896649229615148) (lf 16711688377) (lf 16711688377)) (node (lf 1777875) (lf 7010591488410552565774) (lf 1777875) (lf 1777875)) (lf 1121531562716496056))) (node (node (node (lf 11074084997) (lf 3162407) (lf 11074084997) (lf 11074084997)) (node (lf 12416589991) (lf 6862873421732043227152) (lf 12416589991) (lf 12416589991)) (node (lf 106115691421873) (lf 9150512914241415659596) (lf 106115691421873) (lf 106115691421873)) (node (lf 876645) (lf 1044932980823097394) (lf 876645) (lf 876645))) (node (node (lf 1171471) (lf 3440975) (lf 1171471) (lf 1171471)) (node (lf 34637904994343) (lf 6862963498122637312024) (lf 34637904994343) (lf 34637904994343)) (node (lf 119311039013001) (lf 950362887816708152) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638257865) (lf 6936768498711723900970) (lf 15638257865) (lf 15638257865))) (node (node (lf 14295441557) (lf 3383707) (lf 14295441557) (lf 14295441557)) (node (lf 16443220133) (lf 9150449838557864919070) (lf 16443220133) (lf 16443220133)) (node (lf 12396576851988690042896) (lf 7674674271766769500168) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 130857454665904)) (node (node (lf 10551960982613777367054) (lf 107214866432046) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 105016045559979) (lf 954868679756480558) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510288969) (lf 765699907515662356) (lf 6510288969) (lf 6510288969)) (lf 7852630077))) (node (node (node (lf 10134610055) (lf 3506479) (lf 10134610055) (lf 10134610055)) (node (lf 828759099600830600) (lf 7379472327789397770256) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1614019) (lf 950352989393338382) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 1098986071956291652) (lf 1925283) (lf 1925283))) (node (node (lf 927820697673220230) (lf 3473751) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 91276186993368266130636814) (lf 7084387477402337886232) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1679437) (lf 1099005866588143720) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 9002857878166480322602) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671546503) (lf 954852740864573456) (lf 10671546503) (lf 10671546503)) (node (lf 105015777091763) (lf 918828887084220460) (lf 105015777091763) (lf 105015777091763)) (node (lf 14027399313) (lf 6936642382528994508814) (lf 14027399313) (lf 14027399313)) (lf 16712114419)) (node (node (lf 88521357598865) (lf 864793393975787578) (lf 88521357598865) (lf 88521357598865)) (node (lf 1548349) (lf 7600923349557583544374) (lf 1548349) (lf 1548349)) (node (lf 9150593986187708924056) (lf 8781496937186935144468) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3187075))) (node (node (node (lf 9740205143287027277828) (lf 3277113) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 129205167038635) (lf 9150404794865009737744) (lf 129205167038635) (lf 129205167038635)) (node (lf 8412634141899923931268) (lf 116011631378500) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906709733) (lf 7010555471708161441828) (lf 15906709733) (lf 15906709733))) (node (node (lf 14026940559) (lf 3342691) (lf 14026940559) (lf 14026940559)) (node (lf 1581233) (lf 9150485864056349065240) (lf 1581233) (lf 1581233)) (node (lf 15906611405) (lf 801728703729385480) (lf 15906611405) (lf 15906611405)) (node (lf 7315693613) (lf 8560136023695180660784) (lf 7315693613) (lf 7315693613))) (node (node (lf 7969822190145161576596) (lf 1008913529116033048) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 66524816023577) (lf 8264979109117012951084) (lf 66524816023577) (lf 66524816023577)) (node (lf 102762974708232082422267924) (lf 7010501416418004992014) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 2023655)) (node (node (lf 417827) (lf 927848738507571264) (lf 417827) (lf 417827)) (node (lf 35738356244527) (lf 7600959380553625829434) (lf 35738356244527) (lf 35738356244527)) (node (lf 1728667) (lf 828753601639153702) (lf 1728667) (lf 1728667)) (lf 3326217))))))
set_option maxRecDepth 524288 in
private def p31032 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34fc21a8f911a3a001c7b58d2903fa212c42687df0fc621ec4208383044a000c47d8d3b065a1e3c6ac4f919a7e34741a98d3b064e350c1968f6d8f6e3562152c3ad054923ee00382731ed6347469481fd1fb61904321869d04f2354c426884f04a61f8c3f28d3f108221bc1a98f9704491f761888f9f04491cee3ee800c877f001c69482731a6e0cc41918d431eda34ea003c0071a7e09cc69b873b085e352c21a8d43077e084c10087e7813a0a0239dc09d0fce347411e821304e6080414286eb0de21cea3f3c7e71a96084c0038d3f040223ec1a98d3b078a0a043f38d4b000e34fc47d83531a760f141a882130402008418f865b050523ee04e87e71a96084c7ed82731a6e080414082850de2355c1618b5b082a2d5a438c4cd1aa9209603082850ca608d23f3c09d0fce1f7c41f882504263f62412c0071a7e09cc69b86eb0de2355c39d82c7047a34740fd83570d3e089a3f3c2131fb609cc69b820110c2027417782c71f711f8616382ee861f07ec1a9830e800f1f8437880068fc3094c13980070dd61cea003c00704260eb41008282866f1f840064007904a001c15242a9838e3422152c2391a3a07ec19c83371ab233d43a381190625001e11c8d1d04e634dc100800705820b0c6788d5701461bc41098284800f3e4411c8d1d10da1f8c42081fb04a6354c34e822900aa33c4051800710e21f9c47d82010cda1d1c32386dd050a0a941548d431fbb1efc6aa4fdb851609cc69b82011fa2350c147829d1a52355404e84cc9fb308041424fd78de6181a7eac09b013e06cc3038fd38dce1c3a7e8c1a91a113f3e22f848389fa120a7e6c45b0cf215dc2384fcb867e35627e4c7df10d60c427e3c93110d520961918d3a8fe71fcc4124fc588be120a7e1c0670b653f063d38754923b228c48a891c9f7f1a1434587409f7b04643a381ff113a228c3ef87e710d6205448e83110eb60df40974fbb9266218a7dbcd5719e2028c4634fb5926220fa421c7e5108523fe32387ef11fd3ece37386e90c0d3ea66948d371ed60ae41b28d4a9f4f0bbc41f893110c13e861e08fa89f3724cc4264273846e09ca7c5c3b1076a3e9c69d44cd8dd60a12139cfa11ab209cc7da430d82320c321d7c2cb1f1634a2139c2731a963e846ac84cd075e0cb469d44cd855a09cc7db8d291f4235647dd8d1d049634fc1398d4b06ae3e846ac81fb1f3633d40518cf1049e0cb402a8d531a76133408c8fb29f7708041ef82811ec60cb40c983d69f170b6416b8f8a9f730a143788d569f6f092c69f82731a9634741ab8fa11ab207ec7cd8cf505960ec4127832d1aa634ec34e8119044e3ece7cf830c84e73e846ac8fb3067e350c6aa8fb71a520a5c3708d1d03f63e6c67a824b1a7e093c1968d531a761a74335811906a60ecc186886d10de1f8c3f28841109e089c139827a9f6f3e846ac8d1d1f360ab41258d3f04020114127832d1aa634ec1a9809d19ea34ec08c869d03f6315c14282810cba1bd437883ad0796355c186886d0fc6210411384cd05b60134678802b024a16bc0e5851d01c93ece7d08d591f663ed619f8d429f670f7c7d08d590d1e0ab41258d3f0402315c3988d531efa1e4c7d98d290dd60a0c14283cb079a02a430386210e1d3ece7d08d591a3a07ec7cd8cf5049634fc1968d3b02320d4c1d9830d07063ec6435893110f53e8668e8fa11a760c9c3db8d429f5f117c025869108fd3eb62ba85771a9a3eae22f804b0d2212027d4c6eb050d3e9e1938d429f4b20fc3ef881792021aca3f5c7eb102d3e8e498884a9f43092c69f835303f61d1c7cd8cf502320c4443587df1202093c6a9866d0f221a743594f9f90823e76499886c9f3307fc1a98f989f3706946844f99899a3e5e00283109f2b00641424f938b9a243630f858a9143248c4504273812e33c407e82ad012a011405e84df0d3a0b3c1398d570e4e3554381890d0fc6240c35987930f1a34fc7c8c3391ab1243e4878f8f924620da7c6c6f501520a1a7c5ccf11aae028c7c4c6f105093e1e30b85cb0c693e161fd87ce9f0707f402a82cd04513e060658c249eeb168c2d08f749eff2004071c93f104d0386070801901c53df66a184371a7d3dee028869d045134d62cf81911a4b02a43034d1f8e9a1a043b54ce999d2347c69282bb19dd347e16282b919cd33a669a8ce905a2347a7bcc0a50c0d3dde05186eb05113dd63188f738f923dc6300851c9edf167c3034f6d851e0ecc5ac48b1923222c27b5cd1d1a6e0adc6944f698ba6157431a40d781ae3d927b3c5d50c6d3d960c681cc9ec71bcc142474f8b66181c3a787a90ccd3d861ed87af8f5e1eb43334f499e9207547afc1970055133634e822a898f13342d084c69ebb117c2c2868d09053d6e22f84f70d22051c2414ab781922ada7acc6ef0dda181a7abc5db03012ade55980cd156d3d560c7819100553d4e47786bb9272233a35cc6bb0c7a1ae2274c4d109d13d4626d85249e9f08041018264918716cc3e186068fe31fc44614f4d8f561f327a5c4d50a01231e3788288830b0a0414281930de61bd4303417b830a16940bd43d5894e11b42a1889f1266231a1e9c3d50c0a0f4a7a4c15b032a07527a3c199039d3d162d685a3012213222f0c3a1030116462b385910bc215f27a1c18d039d3d0604d809f0c0d3cfe0fe82d3076209da79ec1f9041d) (ReplayFast.packedGroup 6 0x315c27f82dd04ea025404b83af19e10b7662b822d07920f1c27f83c51a523eb410382dd0032026467882d5059a355c68e86a506ca08d216ec3af05ba33c21d7c0fd1e7e02f216ec2d5109908b616e80071a2e3f446a182931a5208b416e8fad040e001c68b83c1013a350c14f887085bb0b74214822d075a0fa46a18315877e00b216ec22d075a352c7d68207000e345c0fc82dd1a520c5468e83af1fb2191218ac243000e345c6a9867105ba34a41168fad062a0eb46a58207000e345c0fc83c3046a1a946ab86e305a620da1e1cd4b0f4234fc030806519e20b445ad8b57085610146a18b0d0786075216ec22d1a963eb43d08d3f040e0f041e88d4308560c545b583571a3a2d6c1b48d570fa20b743538fca86d31a943788f95046908b66a58fad0f4234fc1038007045a09947e88d430856241417f8b75134e0ec4694828305022d6c43680190022028c20683691e922c3a6acc6e709fd18f63758282845b3eb43d08d3f040e001c68b82431a3a0d5c1d7863d045a350c2188d59070508b61038fad075e1e8469f8357000e345c0fc8905005a20cc498883f045a089c694869f1aae1bc41414fdb9fa2350a7ecc931106600b27e5c2a519e1241600389051a2d35663c783291ab118f60fc887b10fe24c448a883f1072089c112863d000208427e4c3510f220e127d6c2af1f590d9e0ab8367084d3eb66a182b11a9b1eec6aa486b8dc60b5404b8278855308d4030802d106624c4425865504621a946ab86e310d6352c6a680210551353610380071a2e07e418f83ad04f60254154484d8e4e355a016c0071a2e07e401647df80aa0b340fc87df045218f4320820d1a9a3eb23efc1f9107e2104498893310662134106863f1f5900b610687df041619dc6ac802d1aa9223648a888c9f7307e43388793041a0e0c41a893310f93eb604b82cd04f13e46167869f1f213e8634f87149f3f185c2c54f6d81460a12116c83f109608b27aec1b31e813cfe00782a98552036a6a6cfa31065229647588a499eb3ed441944ff89ea13fc303492189e6181a48dc69d0d6d2416149829f1a52355404e86eb111508b616583b104ee09d43208003045923ee27d860691170a8c143486f88b615dc237483784ee213c4918837041921b610386530cb608d400d831e90d71b8c79f47ef906a3eec17747e5840e1f92139c20704e61f9600c8021046a195418f4273840e1f9411a801b00c20c7c678865b057609ca3f2c6530d4a0a246ab82bd1a51120e10380071a2e0a2c146829b1a52355404e8fa0805b1a1c0038d17005a00e401a8d4d19ea117c2c284828fbf07e433d820c8f430c841928f6d1a851916425883f04ee09d4320800304510efe41b892311160f9a139c2891a5109c62e685b280171c1c333400980923d72003c2130016190400482391a7e001c69482731a6e1e8413882b9077e352c1a88fa91a763ee46a184350c891e86004823d1aa608e469f8fdb0fbe350c19f8d590f221e823f1c7ef12411f7e1398d37001208e469f84350012002c320863f047a354c11c8d3f1fb609cc69b82ef10ca1f943c989050d65002e004823d1aa6002c34b8d570fbe350c436886f065a352c47d8365075a0efc3f147df8016190c31e8009047a354c11c8d3f000e34a40fe8327067a0cfc69d8cf51ab204643c88f9f077e0d44188886b0fbe240448d8fad0d713e7e00482391a7e08f46a9833f1ab21e447ed87a196ce1e663cc85a30f41002e7cf8d43064e34ec00583bf06a23ee60038d2903fa0cf419f8cf51ab204643a38fc91f71002e7cf8d43064e34ec004823d1aa6001c69481fd1fb60cf419f8cf51ab21d1c3368fb90fbe212c47c82790016191a7dcc009047234fc11e8d530f2219b4480891b0d6e3eb63ad849b1f593e7e004823d1aa608e469f8fdb04e634dc21a886d065a3564336879110de352c1b283bf1f2f0bbc35988651f17248c48248fb80120d941df82391a7e08f46a98d590f223f6c10086a516ce08d400d831f0ea21e621dfc009000e34a41398d3704020efa437c0071a5209cc69b82b91f161f8a436c2731a6e002411c8d3f086a0f7c0038d291a760ecc3f182b90c8a352a3f1c2731a6e002411c8d3f086a001c69481fd1fb61f7613b8f971095191610c8217001208f40038d291fb609cc69b8201057a0aec6ab8cf10d4a018411a836d0c8a1d047ed899f00121a9410c823d1aa608e469f82010dca199c3c98b810ebe1e62322c415134e3d840cdc19d033600aa1dfc2bd0576355c187ccf10d4a0a96030823480130c3c1918d3b0426002442787e510de0c3c00382731ed60a941df40099a3a0c3c1298d530d3a001c1398f6b1a523f6c00483b30662350a004c1fd04ee09d43228003001208a47cf8312861f001c1398f6b1a3a34a40fe8fdb1a7e1f7447d8d3b06a6089c42087e3109a21b47dc8d4307660c3c32282769f73001c69481fd067a33d408c83110e8e3f2a47dc3271a860cb46ac8fdd04e6099c3918d5704e634dc0038f6b1a7e23ec7ed8d291a3a1f743718f911f2f1f7c43082ee9f2307f441f884b0452000c13c48fb84e610ec69b47dd8426190c13980071ed6347469481fd1f223e5c6a18327067a34ec67a88fb0232000c3ee4f979f2209cc3208d3f000e3dac69481fd1fb634dc21a8f9704ee3e2c6a58b5b083a2d5a7cbc2731a6e)) (q (ReplayFast.packedGroup 6 0xc7a7c8c77b1f210b1e10282c69f1b08147c64fe58c3607bc7f2504f83ba413c0b950578d5a1e6282ac7cb0f9e1ea43d3871d0822315c3cc50538bb21b54828c7750f3d413e0a58b0e8b17173c2c55037a06e05ba2c5c61f0ada051c2c5504d8bee06d2825c0b5170941262a78559170e2e142438467095d411e015815b1ec941160dc85ed0a15152e247854b0995162e3b3858aa0872dac7dbc14f077f170c31181731f6e0efa820c6d50f2d1b2621286c8a07f053c1ae41398c3e06d40a28139207b02ac015475d8b9e268c4d387750f361e7c3ae8410a077221441450398aee32e281bc14f16d540d649e88b991ea22e2819c7570f311f7624384e9095e1f7445a50318eea0e94817c79b0f3e1d7c208502d82ae3f82815c7d3171540a6313814b0375409e40f8172915f24ac457417d82ae077c046817ca04b1de41cc879ea0471c843e487cd20431e04213501f884a09ca80ec72101b21f242d68fdaa03722ec455457b8ace15ea80cc4870961405e45d8800a02b121c5c350138eea1e6a3f4c00d11d61fa2808c14b02dd3f9e29385330a722e1c7f38b84a01f123c7d448d591ea2352806c0f71017226c4054805903e201245dc93f1175133610284cc912f207c44b4b9b94c614cc5cd45878ada161a1d7c56d075d402e3ba87ca90bb246442e4fdf8ada3f7a804c19903a9401e25a85b2a00b17dc2fc83d6a007159c3ac857ca00305842128f429fff05641c6813d02fd3ff628c80e09ff70c0c22b4f938ada3e4a442c93911093fe62b384670af121ce49f88729fef175c31b483f8c3e20fa7fac7250f913fce24388d9927e23642ce4ff18ef61dfc33348ad83b622b420f85b10f9524362b6890c9fdf156c7f6c5d30c65230648c88c09fd701d40b94fe9873a05ea7f3c721091e135428e4fe58ac218e27f1c41f0f563f043e54fe188463d1a7efc1410b153f762b886069fb7153c2914fd98c3215543194fd188ce396a7e5c5bf0a7618b27e0c5b11f77105c7a34f9f8ada3e7a418c89b106121de49588769f6f23c440fc92b103d3eb626a8fa98e4214727d0c41f039e18143e541978c46062431688ed127e052c2068196915b107c7a14827915a209a7cac7a90f4e199a7c8c5711f813e2616a8f029ed71eac21187d09e9315b430e858a9e7f15b42c5458788e6161a6abce351c1e0b3c6fe4d5580d605ca364c1610d91354e2b685869a9b07bc31b4d4b8296208a364c1d91e85104636484109a6f02fc07a4d2986ee1e7a68ec71918af1d7c3b28666926f1d7c3b288d0920b1f24468c7190e3a199a467c5dd02fd22b649f88ec832f209c0dd40d782be035a06ac19701aa0732447c1eb106d19162de85670c8921c62ec884d8daa1e7a425c5d504e920fe09f81b484eb07c43f7413b884209d209ac13b026a00aa41bc61b1ecd20be49c89369047189c200818903751fbe30d86368fcf233c3eec93911591e8649588d08c8b15f40b78641919e24e440e44838f561dd4215c4190f95104e4678939105110463ba86bd0cce1ea438c87c887a305640bf43c991ea20ba1e3c827127e224a1e1c7750ece0f062e7879a877f170c316420f8072083a1d8c5cd0c3e16221d7c61d08e6162218ac09d1f110ae635486a70b6509d63d582738f021f2a116c8f5104500b61398315005a1e8469f822d1a6e09d47b58277906a24cc431843b05dd09d613a8cf104e6347413b8315005a20cc4988911045a34dc10380a30512231c36e8d5704f70b0c7d0427584e6347413b8315005a20cc498883f000e345c1168d37040e07e416087df00aa34a4114869f1aae0274463427384ee0c5401688351266240c4198931109608b469b87a1040e001c68b81f904ea352c1b2827310da1f9413d828919e234a404b886b04f20ebc6ab427b854a09a213acfdb04f634a41168d3704ee0ae41a88273062a00b4419893110961e8410380071a2e07e41d8827504d2025c1528cf0862b08b469b80071a2e0a642418d42858f1bac04e82ab050d0ae61168d3704f634a415c87a11a7e10bc0038d17051a00b44198931111e10441d88fda84f71e8469f822d1a6e10bc13d809d04ee08b469b820705020a2c3f7802c858b3eec41a427b84ee08b469b8207058e0b147db42778f4234fc0038d17045a34dc1d682771a9610bc13d8d290782350c14c8314854b1a8c152427b8f4234fc1168d3704ee352c21783ad000e345c10381f9051a0ae413d802d106620d449889331096223c322886304ea34741768095012e1a940738cf100c208d406d8351036e104a13dc2771a9608b469b82b9000e345c14687a11a7e10bc1d681f91aae1b8c3ee4277875a001c68b822d1a6e07e41e28d29051a00b44198931109609ec6ab82bd0dc609da13dc0071a2e08b469b8d29051a00b441a8933120620cc498884b04f60ebe31f86410dc235543d08d3f0e46354c187c7930d6509ee1168d37000e345c694828d040e07e413d8277012e3dac7d4830e85bb029c303422d840e0b7411689051fb508b61038fad05ba1f9c694822d1fb50aa61948798845b1eec6aa802d106624c41168207075e03f43938d570dc63e4468e836500c20aa21d7c7bb1aaa00b441989311096001c68b81f919e221ac42642dd845a0ef46a18d4d045a0f1469480071a2e0ef46a18293075a00b4419893110960f1c1e48fad03f2) (ReplayFast.packedGroup 6 0x2b042e1800914ba14e431688ef116a24cc8219050926701ac49984cb08ca123c2748b86a0931b5c3078ac10b86002452e8b850a7218b447786bb074641245c18467206615e2824c00914ba2e1429c83a30dae2b042ec860f0b8618b447786bb0f321d5c2bc84651f96130a80ecb8b0012297480e8fe78a763f9c5c1501d971640748115047829e0df40b9501d801207dc0038b891716183c5608a5d203a1d765c180750eba410e5608377072e410a80ec5cf034a0eba003cb8b204618840c680068f3b121c285400787461b5c3078ac10b8618b447b880b001229744d189a70f3a2e0c03a8799000e1d7c3b2877511a240bc39f87c90b4209043558f94800f002452e800704d23f4617180f68f3b1b5c47786bb0c1e2b042e185d91346269c3ba879d0eae15e423284c30b4e12443b28c571f2a244626b860680133f94004416382c624422a5c5d50c650026004852717160c0405a8b850a6a14ac5c18b87011e1b642a584c70b9a011c7e286890e81396e45b88d281a3035c07f80ab0162411a004c0090ac20342722c1470ed535362ea89398c363532491c15b005503468158b8b171a034449149318b4a3d92491c009021a248c1d18ac10b86182c31688ef0d7615f42bd875708ca24c45c18467209524c62ec86db203a1322068cb8b171a248c5608b8d01a205ac2e180090c1618b447888af0abe41245c140d1924600240688ac10c160e8c4988d01077e040c0a4814b1eca2c3a498c3a30aea01ac00480d1016a1b5c2af83011c922e0c49884a91c8902260c38193031a2dd4587840b0375002606880891f0e2e247e88dc920e62e3449c8619170a1d6473180091cb6119c5c190378ba618ea49cc0d10c72022604480d11b9224e4837408992722e24560906101a2268c4d3812702d634240408089011e41d41be8b6b1eaa40dc2d280ab00560c5e18b8124a0eb0344560906102d6049c684808f011224e45c48b8d0b9e40de30f85891e7e02d449fc68d08fd24e65c58ac10b863f4449c90610c1618b447786bb206d24e65c58b8d12723f443058ac10b8641841bb80d11a1218b404788ef11e22e0c35d88af103e15f40b687570b3624fa49ccb8d1716182c56085c30c5a01ac49c8fd18aea41840688ac102d63424044808f170602d45c2847d1fa141ce2ea863aa0c3034483090718c3618e2837c147171141b679e82c505e941ae268850aa0d317b4285506197164184811506782b60492832c7e7095d418e3528234927323bc35d857b1272412a830c0d10746391a82fc7e911c1415e341847e8c8319040b650458c2e172c31950378f1e15f2818c60f20b114262688508a0471f4c5c640d181a22e340f7902aa03b16b43ce500f95820ddc1cb90369f9716b43cf4f5b8e7621ea49fd057096124e62328467170624ce36d84c681a304440684931874624a413486db12571a0c23d49298432085c7e240d181a2162c56081ef1716170c0ec8b0f02962e243059059077e23c41bb881f02da049c084802d000e0d145ad83f1032e2dd2068c1ef1716076458786d706020344491c58b171103460358ac10b86182c82c88ed11de038c45d86bb01a202d45c18b8508ce15ec0b583a31e263ebc13440d180d62b040a580e7134a268424d85d90db6152c26584c7170e121423288fd0af6033c0688337805e04a403c83370fed246624784c2922f185c31b491588f2354a488c15d0055242e2738509117622ca47ec62520890f5622d83d491f3177481848f5a03a408a0c2c2050309065e2e1819691d71a5c38a48e9808a3d6a44dc549201d222e3118fca841f19f41074825840a209231ec2050c790da6102888a861b08141b441ff83fe0c320dec627037908960fd8224862307fc188431383fe0c4a114c1fb0451089e0fd822684f307f413c427d83fa09f2236c45b08d911be22d846e88e3116c238457f8ace15fa106c1f90419142e312850a8afb159c2be45798ace15e20e0c627038106e631381b8837f189c0df45118c4a1442287c6250a1d142631285088a1b1894286421183f20842105c1f90415222644d8888901b23d4406480991ea2022409c92310251fe649187f8866f24cc19b489f9266227a408c933102120d64998834916f246445b48579232215a403c919100d22a649588a891cf24ac49448dd9272237245ac9391169215649c885491bf24fc46f411b927e046a441c93f11052246448891691cb224448548a79122229a246c8eb0919232e47588ca8ffb23ac3fe487f922a21fa40ac9151029191e49886468e7724c439d48e392622442323c8f90c8d238647e86468be323a42f848df91ca17c246ec8e70be1167646f859c91b7238c2ce48a991ba1672406c8e10b391fb646d859c891b22a4246411b901a046a006c7ed0019417634e822b83f608aa82dc1510377189c0dd50598b8618b6311862c8b0f173430e8586a04b1774812417d8bb605f21d8c56d07613f3601b8fcc854b080c152486b83fa21aa7b6c2051ed90c5610283149eef08147bb4f63840a3d8a463c205118d11ee22f847a8903117c24047558ae21d52092c573024908d6101823485030814140458d8ada16322c4c56d0b11137623184dc88fb117c23e447f88be11fa24cc46109310a261028288850708141414287840a0a1a142c2050509345e0038d169a7700b469d431f840e))) (q (q (ReplayFast.packedGroup 6 0x7b44a589a916e22db45b4860b0a762d5a5acc3f5089d2966305862c9353001c241839f0ace189c52c852716b2062452e8829135226dc4d98b9520ca184c3d285310b4223745ce84cf1f5126a6293853b0a7214cc4d589a9171e2e4483284d521892d665bb853b16fd2966003848314b2297407188ed105a201c309862d172a01d45b280c901e129665bb8b7f0c26222c47680e316b1253607188ed1115252e2b3862709061dd44d1894b129a296452f8a5b0c161e940c48a5d1052038c46e88ed099e18b4293852f073e298481790c58e42168428e50c38eea43061cf88708da31b443cc50bf94ba120c55f4fd19fa2113a5acc14b16b22da45abc19716ad2d6685e8a5d16b125b62d881d492d725b44b5877509062afc52e8abd083a0e4c3e587cf20261e7c3d487a70d421a0433350bd881e42ee06481bea1733e543e450b7831242d620681bc9ab3429c5b98b810312102c81446d38fa63562363c6c70da6199a859c68721631b9433350af832e2d8a470c8e1114a11b2856c6d308ea130a855c7ab07ad42a60648b64934b032c4d2850ca14f076c58d50a5819606e2851c6210c0d428620e8f950f9528e60f68a389ab307b453344d789ae1884280819f1ab129660f68a58949f07b40ed8a4ea13f427c56385c31741427e2de85b71591268e0f68a648fdf07b453140079346001c2eb87ef000e07ac4d1509d8d1211fa848c7c90f961c441fd90910a1d426e24c85b2a133032c3ce50978af2396c27750958c2213a472d8578a1271e9446f5091918a20c40de4b0f961e06e2847c68d08f542363d587d0a117123c28e50898b5a421e39087c8a10b134446f5083808e11f25c6c5b102fd2e2e02389a78d1a12024d1cb8b000e268c4d387d311f22e32840c4870a1141fe2ee86d720fb0eac3cf507b80c208d283ac48720e93d2e2a38f4aa0cb1dd48175037904e18b2045c08b02f503560ab80d501ae04d2819c7750f91408e2d085af0301403e36886669fcf1a447e24f858a7218b268fc0cb01e12e2638887ce970f0d1468f834e970b23044794b7596ea15f25c1c57b16eb1aec477862c961f166c2854ac1808e3f1252ec40b0312416a4d2c5ed0371245e2e589169343016c13047878b5a149224ec425039d11a636b87988013011c23f4007800e149c24e800920e22e2a004c0091fce2972003c49d1582001c2da85bd0b862e2448b8b8a800f12740038b890c3e403c5c585cb0c6d031e0a580cb02da030e40f904a8113026405e4007a066184c24e9037018e2e0c003861b0c7215542a68b85170e119c24390650af1001e0638b832066022458790370c26002452e8ac1134a26845c5862d11de23dc35d880b0af215f4234846702522e140618006818f127406343178b62073a044d0330c26159c24e800914ba2b04313814b206e02245c5861b1eb63d9c5c18b8d0c7215542a68b85170e119c24380cb062e412c3c388a881132b043099033029640dc320812b0252049c31688ef0d7615e4044902292671524499408991ee202c47680e31582052c30983bf06ee268c4d387850dae41ec5c18467170a188404483f116ea1e640c4875f0eca1dd44688f85205141ee36b8ac10296184c1df837720c3176482850378eae1d645c6902b8dae40aa819c49d0012297456080751706031e7ad80c6a0570e8c3cc4f5b8ab640da062c4870196031482546418c8215f2062c8af0961030645784ae81132b040a5849d001229744d289a1036a02240788383018203147ad48678ba618da3bec1610f0210941b7449d9582219c5c185c70012297403a849d0a4e1df45c4861f20562e2c318854d03ba2e1c58784870196052c82588af103e12bc0b68465024e1622815c77d1712403e2c590228efb184c3be8b8d0eb240ac56088671706171c24e8527001229742aa854d03ba2e145c38b0f08ce121c065814b0af21e84825477d8efa403c5c5477d8dae159c56088671706171c24e852700122974318854d03ba1df45c38b0f0eda189424380cb02964182807c6d70c262b044338b830b8e002452e8075093a149c4d289a10c5a0e8c47788f111ee1e6435d900f10161d5c094812b0af2119c5c280c38a8e030c5c3478384621e0c3554867893a156c063cb8b2046176436c904e818703c407b80c70186033417787e910cd403e56085bd103e1e8480790330af941e602b8092a0ef052c83ac0cb11f941ce211906f8f561f2a827c7750ef940563e587c907f61c440df850d1f5b23044164b6b89f202f23c4cfcb09911df61d1879e86331df418c87548ebb3d0405e471b8b3a22c425844b389b21c6c28e449d8eba002452e8ac10c36152c5c685c920de2e0c03a849d170a14dc30a86330b962e243ac8467062e15e43c988d70fe6413a24ecac1001229748378b8300ea1d7430d854b171a17240ee8b0f0296189c31985a10b9612cc5c485670c261d647d68b6b02762dd40c481b9105220ac41686bb103e201c2bc81730f1222a424e80f09f5b17240a586270ede411c40d88d91f5a4052837c75d16b7186c7f747e78caa1daa259c0c916b50c5e25987e70af105760ae8316a0c322a4825c82b117e23f2824c61b0a95410e7f887c8a03b00ec05e80190125146e7ac851b09b924ce247851e8ebb2e2c8118b8b0c1e2b040048a5d203a2e1429c90491712173c3ae86d70c1e) (ReplayFast.packedGroup 6 0x20ea88ecb3b08ce2cd288dc6e104f1446619183d6a22f2ef40658a6aa22b05043b55113809e01e2888ccf521fd443e2df8c12a21b014487d510b80a208aa884c0e701c1441e0d28344a20b14e429685371865440e33886971f360832880c6970d6943fe02a82db21f543f61cd8260a1f71a7c11450f98132037287bc0a3118d29662db8a58a1eb1ad4879c8e5109143c62ee879ea1df00c479e50ed921e1c0a020cfaf08fe010413450eb89763eba874c4870a5e142a873c5b10f921f2c352836b04691c7e38f84950a39439630e84d50a8e1c2423c8500897b12f434180410901347e2968d1e925f16e4497411f8cfe1a1c3cb40a1823e028401550e3813a0a22870c0410d0612f423f4ec5827e16225c7c303171d3a0e7418ed91d260a3477f4e839d060a3c14c8e769d073a0c1498ec4a1bf1c842b18740a1bb0d3c090c121063d39fe7608e7f05263be25bac5b716e9436e1cd844ea1b3202c47b50d783c2073a413c5b7104d43563788282a1a70a546e650d184d6103470b507b8d4a41ea867c50d219b178c31650cb8f9a1f3c3bf8f9488ef1b6423b45e98bd222a2864c9090d69431e101820104c54316390854f0e7d404e2a39012a17f20b4460882b0c4e032c24388a90bd2142a0b7c5c902dd42be36c84caa1570ae411a43af8b9a0eba854c6e909b9429e2e684caa13f0aec1648e20a12f0b047055075883e114a833c043008e16227afc67f04c504e67aa813897372e6c0e981d102be3d7a82acff10f9d40f604c80dea0271c8426a873f0a3a1b043668ff38b5a42e27e8c5491f731c8439f442b8f5610aa7cdc6b51cb7239441e4db5831a18840da4d7f8db21cfa6bcc19903a135662d285af0991164604785909a7702c481e4195832a419a5cdc15b1e852e4e0c681b4971f07b42294b7b8d6a01e45bbc7fd12112dbe268850c96db18043e6492382be248a2abc6190aad2da618b86370b4616947d043178bf217dc20f831716af107c3e54b178c4a3fca55fc619157d15762e9855d0c751c6e31284870e35155e2ab8638960f0f2443c49b193620702497c61108ce425a2e0c0e91af1164636c855f098d15fe146829b05323b6a251c293052a3c02250c5c1160d127e2b3849f119a235c35d88d90fe6249c0b884a30f29127e2b385910afe12840b8881b0fe62364497849e8943128425488d9124a1e52583c5bb0b922c1a58ac6110af92c4e58485c318952c4630884ed1cb615f2586c78d0d7115ee233857a958f119c84a4ac58a9a18e2561c2ab09992afe2aa8638891f3e6c4314477891e152426543b1832642aa0a2c477028a0ec2413c82714b12af62ec86d509852ac63ba905494c31a8c11a4a5f8022024a51cc39f20250036453800c904b028c412406d91fe01b400649b58de20a12029c00703e2014a4d8cfad0a1d26a636c874093470274142481d8a8e1482369c4630c0d134e347876a87270e6c13340538726001c02987ef0f02001c20e835103da076c26989b7174226cc4d18b19174a1d6409d87cb0f9e2dfc3d3872111a22e745b280e1019610346db868f0d020e246bf8db51f72367a269c781083a07b40ed84d3162e183c09d87cf16fa1c845cd90ae89a7134c369860b0f02107409d87cf0e421f4c40e492d8722252a40ecb9f17022d9c299819680a7014c3f7cac90fa62b2a029c1db00a62c64269c7d3214d014e84f86270296014c2698ba113462dc45ca8ba50ace184c1be876f00ea1d640b9881b103a08b446c86bb125a15e424fc49f0f29134e029814b213e134c3f78ba317262dbc30789b089a707b436984d3135126c629d807506fa0efa4d4ca390a761f4c5cb44d382960fb40c984190f563d343e583d907ae1c6439085a9060a0a1400c80110152024c30386210ac6297c52c8d3b11da01d40718b6d217a2d72029c14b0c4e07b40ed909f093626a44d889b51742268c5b88ba50ace184c1be876f0eb21914095812914c22dfc0c487a514ba20a441586bb11ba239c40f88a90af2133c3ca817300a6226c337869b173a1ad426988e5001929861fa819308321eac7a683d70e4203845b290a9081e367c1928db6935326a4527c7d3174526a636989a9149d296e26a889a949f28e4293853305fe1b6439f87210fa62e7a51cca5911da038c3e98d5893530fb420c896b8736252e17f844e8727001c0ed909f07262b1c5648a391562182c3ba8483157e06243d2894b217e25ac55e85d9083a2b0c3e7853b11161c4439088ed158a22ec24380cb0a1d252e30586230ace20a407188dd11da133c52c888b0a662b0c44d8ac48727001c0ed909f0eea252c1c9841d0f9e1c444c189a916322c5c5278b110c1614ec445872111da2c5458688bb090e033428749a9890626a45d087ef17262df4307853b215d26a63ba87cb0f4e1f3c24181ed1352298452d8a5f8a7614cc52f4a5b94b62962530c9b71366234420887650f31296e0a587cf11da23dc071880b14b606240dc80cb14be01d41fa8fd094bf1c845c84a5b9176038c5bb90750e422dea4d4c9a314be296c305872114c2295c297819693071dd41c988709297001c0ed909f2186252c58c8b17149e260c4c28b110c16222c1d388ef05fe1b5c35d87990eae1d7c3b2857911a2119c39f873909f22c4a4a5c0070906252c5d087ef17262dbc5be860f129a29724a5c0070906)) (q (ReplayFast.packedGroup 6 0x163292bc6910901495644888489e7f162449f8f3e811704f4045525382a210140df5251840e080c1ba51038532440a927c207040a0f4a926c4870a5212ba925c7c9230e23428fac5ad0b461b648fa52498a56034c5b75247883a4722922c7610631490e81d83baa483015c015523f8062084291ec4f721053dfe7bf80f4a4770ba407a52398c3e45fa2c6c407174d11e63b484790b190f460a38f92871b0e341e8523787e2064c0da52359e821372919c06101b53dd67ba87210a9a17d42fb851d246316b43e450818a524202801c613200548be2398ec4a45b169c30340c1818223c2915c6071eb21372914c8bb1349489e2af8740a0d714ac835522588ce488e2dd86110af148869098606a43f3b14023919aa43b024423b521b854e472a90cc7810842423223dc68908f50e560ac83950301485e21387caa42b03240658acea4271eac8d583d924231bd426e520f8a5a13a2906c7af0c0d166606584d10c2a189c0c484010f4a06f48ff88290b322372905c52d0a15426629b84d1213148262d487c89f3f172c7cf52078a6e03da902c80101e9480e40080f2a0cf11942f745e38b96419c2f14163815a058a7bac7210a9a2b147ba8632a3ff189c8ff52018f021f228ffc4d1019614b48c781b90b2e47f646e88289a4b34940c251fb869e1a1c8c047e98fd2211a8fcc8a508dd47de46384930322181a8fac08f0995237e46088d28a13134445d88df0b2e14228e2c721238947ce11a84950d4a14928f8c25f054a09a28f7c09901b647b600780bca3d702648f4c05701b5477e1cd91dea3cf201407a50dda1ba0d1a8f2c09901b5478e4d0808704d1178e2e58f9f127e17ba277c1a10c0d124e054828884e3124c13844eb89d6178c27751ad89b2181a82bc419235a18da25cc4b920ad400e2dd9002a3c3064c3d583d8a3bf0bf422b51dd8b4616941b750c98b4a168c1b8919921914766065850a9c97476472551db8c96196c3b551d99b9a05ac68651d78546472a560c68d158147560a590a4a34f187c19c91a6a3a71e043e751d18d0e1a242c651cf87c62ba2849c6272125473624984ca971f0fb420c8b8ea397027405e51c9860611528e3c81f02e147162a78520a387187c8d3cf93234d4706071856aa37f1a1c3b546cb8e421b2a8dec119062546ee30f8606a3731d6449750c9845e00aa22ec45d2191410e30f858c8d97226c7e8860109b21b2c82151b788323d324d0c9a104d144962069124a36b107422749a19342024a86fd0df0e7105760c7815ca367106422851b1883a11428d7c70109d942ee0a590ba82fb106422740d581aa05f20afc18d1e86074404c815ea35b168c837444d83d204f47f44373889a09041b951ab8f5634941ec51a988320fb40c987ab07b207a409e839d171a113404e908d054626d28d3cfaf0b1946961008344a31b17448c651a382d603c28d0c26b0775467e007801101b5463e26880cb03723eb428551798c36172c8bc4eeb8d821b347ca4ec79d0a128c7634ea19dd63cdc1498ea09b1f04f48c74d819b5e36041498d8ea33b11842b785b2a3373b142e8893f23192e362d18b8ca333081c1018370a32f3bec78285771bb1465626584c50d063f128c9c18f040e0c7c3308f5480ff159c30888dc80fb01f4000807ea1270624849408b8742022a8c8c34f068a1d3418f518f812205ee1d0817aa31b04fc486518b827a0e840bf51898c3e064c1f8917f828e06d28b2c61b0b96051c79f457b8c2215ea0afc15f023a00aa068c11101a103560ec80d4814b17d405250bd8b9245fa823c3a722c92dd63058b7489470a342514b1389422c4a2b5c151217912362e49046823715ac08d445d88ba12321dcc68d0771435e0ab90d6a1cf0194873449d81460a02107c161093907e60fc820e970716dc3058b829f77055c7dd4f698c363da22f7c5cb0bdd2da60f5913c83cb07945b440d783b2035a8c3c31d1f2146160c681d703693eee0f08fbaa3071dfc3bd8f9511a21f32138c56d04e1146e30380a5814a146a7b4c1ef1ed1242e268890aa3030d3c1a2874d0ed545fe3b7837d0f2945f60cc81cca2f7117c30f9179828e16228bbc4d121d145d63eb87d3141d45ce2b784610bba1dd42d949bd881610344de517183da0fd409e817b0216115a762c61f1d8945be18f8348a2db172c30b8d52a2d70fcc22b51698b72171451851678abe45428b2c2ff0dae099a8b1c39b22c30bfc22b515f8796181a8aec537125d456e87182b4a2b315bc23088278f02209a8abcefb1b520aec76a5155a2aa14ac29a8a14a2ab287c2978a109d8b17447625153831a181a8a8c45f08c202342ed84c4a29f153c8a6c46308c23ea255ec45f08c22af28a5c967016a289a8a4c61f0b11451e2ee856f08c21de4413c1590b6506ee41381baa28b05841b95143881a273a8a0c3f508a1403e4fd846714050da614d82951dde3b2c04e83689233152448c45ef8c2e16221dcc58509010ede1dc85ef076d1b16362900ea27f1a843768666a27b186c7fb513b801e006405e4fcf808e1a247e751398a6e305289bc6f11ed944d609b802a958702745615133840e08141ed51318dee199a7bdc1fb1ef544be4088902a25b0274140512b9f8e0c4a894c10501c1449e3a38312a24b06248144e5b806a1acc72d8210a24720ec3fe8076a24320443fb511f8ffa) (ReplayFast.packedGroup 6 0x3d24367876303d21f5c5fb46cf8fae032c2f287750ec617740f489ef03121b3c83481bd11da4ac442e8a590e221f242c58a031402304c361907c8d9f27bc0c480cb0bca1dd41fd86cf0f9e1c443a749ef8ec607a47a486cf14b22fe491789ef17e51b3e2f28775104623b2361c6cf0d863e52567cc21245e27bc6084595837e06f42ca926e92e322ec07192728ec717940b680e70c5206dc0fb87630a6614ec56747639e9205b42f2876315ca18a40db80e703ee183c4b8888b159f430c57d497191da038c85a8ace8ec718a40db80e703ee1dd441188ed14b2032c0b68f490c421d8c4b88189037a4ac42c590c315f925c6573860f11164afc57047638eea0fec3e587cf0f4e1c443b181890e9f21740dc85950e9d217641690cf1182164c287476394b225cc4b88ae70ec62342411c0cb01c622ec83483fb0f9e1c448d145e590ba07a43e985e50a66208a2f2c85d03d21f4c2f288238fae30922f2c5e5031221740f487d30196208c83481bd11da4ac452c87d72569208e2f2885d03d21f4c200860f1046296444592b4904710042058be50f020fec06588ed01c622ec411859b1712143a2f2c85d03d23d243e98bfd181214cc0658bc520d223b452c8c0b245e300c44592b10bca06f25e2c407176d208e0c481b910463e0242ec16d0fa62c140b687d30c1e14cc7a48aeb15a6103483488ed14b2222c584926515fd121600e802301b505b60b38629036e039c0fb848510ba05b248ad00d11ed1d8e3b185cf122912160b384849767064c8c940a58c0602925d5c5b7251515ee2dc857a89271bd42494b9186ca0f143f2886d0511127e2e3849e942714c485f4139816204e24d2c781214119062de86408fbb14a43ee43d580660f5242ec7751f524a5c39090870b42118424b87cf0f4e036c222802308221e7a0b6c1b70c52039c0fb84850b863d24861816d105a21744d28bab0a4e14cc29d8a13142a2e4422284470dae1e6449b873e97232f1406487750f9e1c4493480bb17212eae2e1816d01c623b43a749a581c623b495e874f8c1e18b20b6c0e7036e18a40fb848521861dd40a58f4902da062485a8a5d0372032c9408baa82db170c95e874f17fe2ecc3078075111603240b6474f8296032c0dc81bf0bca0fec82c87cf11da1c449144485836e18a407381f724c21f4c242874f01c623b4416885d134a170c0db862901ce07dc2a9860f0c5a14cc5e792b91afe0bfc36c87110e8249a43868b9e8e9f052c3a749a5890a06dc31480e703ee1f4c930814b0e9e038c47689a5186a27be307888a934b038c476853320611d3e0c492b9037112162e181b70c52039c0fb8f490fa6183c95d874f1812121429990368e9f27c44f7926a890b27c44f785c30296188460480cb0a6606e40df862d030e0fec47688bb20ee269424287110f9a1f3c2fe86010b4616c43bf874f0aa642b295dcf490fa6300c95d853b111623dc40580f101922eda3c3c7870f9d4ac62df853b01964ac2960c6db09913f2e2d08fcaa57f173c2a986d508e6130c2d683a70f3d4af6299853b17fd4aee601807515d54ae606580c9179d4ade2028407175d4ad6614922f182d43963d59032a05f1dd483f4f498c42064c3d5922d0da63d240f481e70fa6183c3eb813b205e4392959c7cb07f6032c299920d0b2a164c80a85ed1361439654a8c2517ca2f0c2998151081e41a487288ed14b230a2817c7750bba0fc409e83a5234a40ba872c1930c4215d491790e52556305a958c48721994abe2999068a55b034c90652ab8a66032c2df888b090e23b486688bb11f94aa636b879ea54f024c13352a58dae09a2872ca0d18524394612529d81a64a727a4c0b50c5206dc7a481f6a383470452c4f498f56106494887cc82e7173c7a4416d829623dc40588f1103e05b40b950699176038c06581bf037a166c83452a3829606fa943c3a1250d4a861d080910db2356294fc045243535662ed8d5903014a7620381bea53710345ea508d8f56064c1ec8d25062a16a48465299811e09a2369c56f0da54a5e390881ca52b0bac07944d389a60d12949c53318213cde79b8edf05223c12948c193035202ec18a83d8a34b081c8d2528f84aa1d0256ac37f15a94a3640a88a2a517182c2bc52898ae615c418f528781223d5a942c06b03014a0e36c84c2903b135440e50e58ada13542a3871f21c94a0620e927f87ea25aa93ec2fd050949ee17e817ca4f313e427a851ca4ef227c48152758356181a939c0cb2345057609b815ca34726942cd850e82db468c0b650b5831242d2845c4d50a8a422a938c07501e9433641680e3118223b4866850a9aff0bfc6bf51c1a38223b2934c40d24d148363e487cb0e220fec86781bd0bca17b43168b850a193e163068f84a1cb43949064fdd8cce1ebc7ee526f8bca18b2583c35b160e06fa916c4d5245a3ea2936c781083a1f3a587c0cb161d49ae39086cb1136111c5b6526985ce09ac17052678d5a42f2930cfa90b5a49848435265828e0eba931c0cb0372433e41680e3118223b486752618a8e180439085211f5245343e78063088e036c39f80231dd53ea626a85471f5142d606490b4a3eb157c8fa525f8a9e3ea27c8cf9111a1460e8c187caa4bb1a247e25133832644ca92dc2951c294966018867704212b6e33b820c87730dec1bf8ada809301241dc458d880a)))) (q (q (q (ReplayFast.packedGroup 6 0x134446f4083810634ea5b6c77520dd28e62e7876714711e1e5b6878696bf1b6c5af4db98eea41ca0efc15703be45f2563c5c50eb22b1a678c3772509333685a8539206d332603a8feb087603d21d2c1d707491bbe37784dc9763119c5d4c7011cb92d9681d8b8496c707c49644b618b4a4b8a5afc5d9099528063378a0096bb06643d5842307b12c9e76c8eb5059a36b258fc1d71ec92c767d28228957733c42548db8955b383c71482931bc92aae96f8736954b14d452c45e9905a23044158627090e034c2f4851082b307a40ac4aa1803a008c06f4a9b840e08141ee4a918cb60c7a542c615235d16362c68a85164e0ffc58e4a8587fa100c58f498b831a26344c58f5494f7119c60b458d8802163233dc67b247d29ce5d88b2108162ea252bcf590a2613724cec721206518ee31d8b649337064c1e68d248c7718ec5b385d5133a266c1d190648c7718ec0f888b18faa001a31dcabf14e6245c5b18b5f1eb62d74233913d157616f43ac9225119a234c45d88b114f617dc52b863b0b461f24388872121022d8252bc54d14ad29ee48b8b6316be3d6c5ae8467227a2aec2de8639158a295e2b08b6114ae01d49264a73906e2d9a251c13b1f0243543e4444da10216fc3068a7a86e70dcc2bf84a31d7d0dce73e8e95052239c20acc159073a3ffc22685a306e5298e09e844d049a0d12529c7930f1e3cca524c5fd0f9526c62438531019626c24b0c1df2059257e39492de920f071c8944385870a3ec495e48db886a1acc1c3887f120d1e2e017866d095215dc237871ba4ee1ada367c2c30e2d177e2e28531115e207c80c878b1fd50fce24385c90e36236c3c987f31fd50fa61f986cf152210641f986cf15220fa42ef839b08a1177e3678a9112be177c52448cf83b611422efc6cf1522120c1f9c6cf1522233c1f991df0d9e2a442ef895f83e22aaa467ca630bbe2aac54286cf15221e941f188cf155a0794529862703120fd40f8861b1eb62afc562863915362a8455285270e021854268895f117a20bc46e87c1199a1e343978cc892bf1344243850b01a629ca467c5df15561b3c4258a9083c340d43e041d3883e0fd40ed818d062e06d40afc14302bd00f620f81e102ae435c0e98fa10b4600f22efc5df119e29222efc6cf15220e6c4b0895f0c1e1f4c2ef90651559177e2d185df10e229263e98aac8bbf16845248629150a1b3c548896112be2a6c2ef8ab114e6107c52981970a5e4b6a5c2c7a507c6468253dcb850c591b3e96e92e914a6189c53d81890f4a1f5455685d525c23f643888721154229cc552861501a613443678829105a237446085970a21152e2a6854a94f72a1497387ab25d2294c2ea8775140604ec5398a7b02a23f643908aa1154a034c26890150a4e412257dc627117e2314454883115f524464888666a5d34b94973c7d515594b8e30d92e2a5b3109496c52e58c361754971c1dd0c6d0f1e201843d078e4ad2970c95f12c24b7c96e85d5209d4b7e20887a720654b763eb8aaaa5b714d45528fa91541233e4b0895f11f10e960ab813d074a233a96cc161159d25b64b687d0a5af17543ba87968bc316ac2cf85e0a5ab1c2433340c18b7e121c29780c10c594b4e3b2867f0f31238622d88e0a5a30bbc432884321fd4b3e3ba87cea59b26e44dd90caa26315bc2b885fb0bfa44c2965c6830901247627284a708d914fe2bb886f123a1d6a283c5070a7d4b261fa8452a3f320ec2bb91f8a58f45d4962ca0b0faa28d2888d11117a61f545e051118fae1f4c5e15097a22208426bbd2c51c6a425c6bb52c5a58a0b2416d8dfca58b359c1618d62a27344e454952c3982a14c46114ddda58600d401c8ddca587373c01b8e8e8ea31d243a8834ca57f046409752bd8e8e0c428c9c67b006a084288fc033223e01e2428c671042109e61a99192800721244288229000609e25ffc16117fe4aee30281d4a56b034c0dfc151037d4a5e3908ff121713fae2e38feaa517183429c905891bf15ec46f850aa4e702fc8e2527180ae40f2937c1d91ec949ae0c681d49a0f137c2ba84672106341a934c12f251a11c2932c1190259124624884c8a4c3009400b80bca45f008c00a80bca453136429252218036008406f51fd89a247f288fd11f03f13fa60518288811b07cc0468fe8a1b3436407951a384d2098402d8234a333108c0cc906f1e9a16c489b81d4a3273ed47e3910b0c860c42050c1e102ae1dd47d0403d830605fc02b803d014145860c48151081607020afc1a502bd433e335869d09561ad285fcdeb051a3852856c0570126004406f50a18f56488228dc51b12d93f7e2e88fdea1370fd40da438987121142843c18d0112073283ec61b0c65125e28e8521092e036a3cdc5dd0f3541de02a82c1045107460c681d0a06337e46dd85771bdd403615c909a9f031bcc1414b0f9176038c5874f438a7649c2605c539206e15aa5ffc7810fa12f1609d878105121bcc3e44b898b5e073257dc5eb03812b9e0ee8f5a90bb14cc957885d15cb23b42ca4acf83ba3d0a501c7ab0f912806254846c93fb0f1446349ef874e45823b1c3a921e11d3e37a828489a7134c1a446cf831210040de439982b21de41cc45e58bca1d8c36785330fae07a44ff89fd11f11b3e3eb86ce87330e648cc46cf8e9e1b3c3b181e913de23b452c8ace93df038c85a8bbc8e9f) (ReplayFast.packedGroup 6 0x36fc711886f067e388c2bb8327066238447de8e128627383c14e8e15035e01646f180451c1e0a7470a833f1c4619cc1ab8cfb1b7e00bc1b38e1924ae15d419383311c22384c08c874702d604bc407881904f21f8c6fd875b047a0c4a1b3c02f00b2378c707829d1c2a0cfc71186730aee0d9c4528909155a384c7de83271c212ab611c82531bf6387434e84a90d690d9e02c8de31c1e0a7470a833f1cca388a1abc0591bc61be401f82551c3a19ac1ab8e0f053a385419f8e23047609446fd8e130d3a1e44359890112063ed444f90771aca03e402b826f012646340d784df24ae36fc7e68e1886af01641268de286673f3401b85770915016614d82951c1e0ccc67d8257052a1be45e88059006a2ab202cc2950df22f4455682091bd20a541998cfb0536383c33b86f917a208444198839107a3ed440a88e51b9a31ec02c849b18fe1ad202cc10b007609046fd83670126013402b805920ba3d941f883f506a20d5c2138e1686cf09046fd803b02ce0214720809b0132359402a905d06a20d4c1ab8e111c2e0ef421f8367039a109a720c3f124ca04b47088117000a081c015905d0cc20d4418f4dcd852a0a6c707833304b633ea641c4df08d931fe34e82411bf5213625d884d01250cce10483331bd21be47208c8300620a5414d8e0f0cee496441c883b102a22943fe891d1c3631fc50087351c3931fe0188bd1035e31fc0b5812d02660014233807a86671be41048e4119062f4419a83331b9a31fc8c9883b114a39963808fcc9c830a5437c8bd11c8206bc63f816b1c261ed419a8e229cbb04648934e41852a1be45e88aad052a19dc37c80470062084441c883b102a1ff471a849b026615d4965847d18f6204e27b88129c6b01ec002812c9907320c6f74de99bd20a547094e2d9bc637d414b8dea9b9b388c14a8e689907397414a8e1898ff434c6df4c7b9c3a0a547324c678d0611fe023847f1f263f125e8cbd1053e496a5e8ce1f05263952586c69d16392ab60d78dbe91b70cd46fc48138956386a357c6b716ee01ea33dd0f30d6d12c670e87931c250c4e3c88e1c844749dc35c40958cb61c3a037c26f051601bc04a8313096206cc0d182231f661c3a258caad051e42fa111c1b304450c4e63c828d18e5088e0d783130d12088c6f7828d1c590c4e6e0828d1b75088e343867f0cd20a2c01b82231c6e3794718831319fa19ec25491f8862700ec05e80190626464a245d28d02650c4e2bb8037107220ec40a88a5026621bc0b3827d8936024a111c6870cfe19a41468df31bf209f467b803b044509f601b84a910de22944848b0c84470a2c0d791d10d121a1c146903107d20b9c6fc867f1be619a405e80991ac203b46f887251bee1e3437186970d6624040c8c8e30e290256037828b04de31dc7078de3053238540d781b3034636fc01a8fb30e1e19a433f86870d1238747118e190aee084441c883b102a2294099886f02ce126c254901d19f501be145826f008a1a2c05e819100de31dc7ea80951c3248e47e2409580de0a2c13780450d1602f463b8fd51c2a02646b28e0f032202541a183391b7e06d4709870f0c3e1b948ed8e210f0a1b5c70e866f0d2e1acc46d890102d63ed467d90ff047637ea04ac06f1c460a2c02280bd01323594707826f24c248bc04a8e1106560c8c6df91c31c2615dc1f482e701d233ec12a8e1d0f321e4c5e840959c460f7c63b809f03221a2c14583050e1e194c3738f610c0e187c0d88dbf069215dc189406f8516011405e826f0d1601bc0d781b104460a3c63c809484471a2c1458c7d012b3f4c7a0406f83fa0a2c02280bd0132064404a826f0d161c3c36e86e70dca01bc19f832d036a187c56091db0f0a1b5c245845b04fa088c6b58e571c76394c01b81190cde1a5c35989011f6a1cec87f804f1c0208ec681427d851e359c71a8e251c620b541d9866f0d2e09f43598f8b109d122e716828f1c9d01be137828b0d16011405e870f0dca1b9c36e91c31fce01bc7168c7f051e3d040d98e4e80df026404a806f09160a3c11186af1ad638ec1918e431cb215dc1f482eb01d212c2357c1b3064e31ec7a044b19a06095452984570f3230a2245cd671b8238d471b8e25006e0b542bb8327064638a4713848b109e0f8c13e448b9086204c87f81331bfa05ac11d8cfc80df0644182806f18f2370471b8f410aee06cc1ed8e2906920c4e1f283e307362fe2037c095051e088c0378c831eba3962111c09f0322319c6e381b30c0d01be3a3867908b607f401b81190aee04c41f4880f10320b9c7d18fc70e76191c45387e304fa0c440a982230ee6122c7e6886f0eb60ed42e2806f0a6e1abc25888ab10e61e3c1ae426f851640dc86b8e1f03fa0a3c1468e551bea06bc0228dcd017a0cfc04c8e6923860c9c6ba8fe71c82397408c874708b619e42bb803707d204c4074880f103234347e388a70fc60954189886f0eb6399413786af0c8d435e14e829b0522378c70a8045035e36fc19f91c31c4619cc1938e110e020cc47098fe71c3215dc01b8fbd1f9940de7078e33052a0a5c6f28e29067e1ed471b503580ea48ea816c0d71a75225e44b843c909b466c23e47898bb21e22039c5d90ef20e5c426406d80e601b280cc03b01253ec603a853101e113ae38084ea9f4b121c298850e9f4313448d74f33995a32ac1a98c8e91bf)) (q (ReplayFast.packedGroup 6 0x44c27b8fe7017a23a430f809b03690c2e08d804905220a5c02c86f905160c2c716824b1c510c2e19883570cd637946f780470a7a0c2c6f884f7017a06cc0d7809f013235841b3823f1bc21a741668f7b109223942ce85e789361ad22cec47d127e3e7c79f85630b421cb4292430b861614f4639866b095606cc0d1826f047e37842b490cf1bee24047da8f7b05961f146f645698d2e1ad44808fb5059e3dea29ec66b021603f40898df119ee35842558471047e3782238c69d0d6a43cc7c143578662379412c8df284df011c490875c8237016433d811b06621ed446d411b84de046c33d804900b20d5c6f48df308e236ec0b582911bca00cc27183291bce046413cc279101e04b213cc24304f23782271c7b51bf1122e1218de088e306bc33d445d83fa025c027873a86af09bc08d867b08ba06bc19f8e671c9200cc6e5816b06ae0c9c71f43578aee19d41ab445d84de19ec0248291067a00cc33a833f049e0c9c7138dc11c6e38940b5857706af0464380926884df046c33d8049052201641b3826f06ae33f41278d0a86af0954724833f1cce0cf41938dcb06ae38fa137c05900920a4408d8de519ee096c6f9411b8cf601241488059023612a40d7826f06cf0cc46f2830b84ae33da137c11b09520124148805904de36ec679824d1b8109be08d84a50952126c33d846508b601241488059006e09bc6f28de906160d9c6f383291bf240c43c88cf700760a446f28037051615a42388d6108ba015c26f80931f9a059c24544718d3a19d4166805516390d9e67b803b03fa04641b3926502ce024c2b4804d00ae1a746b08f83012e1fa21b3c80f03ff3f1c7da85690d3a0d4c113826b03fd09be08d84a90cf60124148833f04de38dc1268d0e84df046c2548049052209bc680824d1c4d09be33d8327023612a41378357049a33fa1abc577006e19d47de870108e10c2e08581131a1109be2bb803702361294254867500920a4437c8cfd1c5e38940868fbd04de137c238411b8cf6012402c811b006600dc3b8830b052209341b3430b85220c2c67e411b8cf60124148805902361a74271811b0d3a19ec02c856906ae016402482910cf6046c29e869d0ad2013c34b86751bc237dc11f8de90b3a24743968df08b3b229c3ff807b02d61dc229ec6970d3a19d42ce85690bce35846f08df701fa018481e85030a3237c4272891d114a228448488c90d721f4c29e45e78d3a0d5e12582371bfe0cfc1ab8e0c8b3b1a74271cde5061637f41b38239067e389c1ab8e36823719ec024829100b2138c08d859d1bca0c2c6fe836704720cfc7138e370f221e2c0d78dc08b3b138c08d867b0cea0a2c2f382370b3a358c35b8045013203f448180bd113e320a2f3c05909c6046c33a80490dc235846f080fd00c208fc6f4903d0bce11b445289090f261ada2f3c5031ac219d42728df10d6a14644808df711c61c4a271c4e30cf619d422d804903fa016404b8f830fc624044818909113e1ff4237846d09be179c2b4804f00f61cec0948647046e1dc60d78dba8c8f06bc6de45e780920a4402c8de51bfa01bc11d80e7222633f22cec24b046e37fc3c8833f1c1915a62b48cf9046e33da2b4c241049a3782271c67521e9046e08d853f0cf619d4024829100b20a2c1b3830b049a095c22e8de909be11b40d7889d114622946dd8fb5102a242411482270d6e00141be812c86173794128833f1c4e06bc71b830b1b81046e33d867500921b8414881fd00b20a2c13682cd059e046c1b386b51206227c23684df09ca1174037810d1c5d11761268d610076042c044436799ee33f41258d01067e06bc6878cf306171e441b3411b8cea116c02887e31202240c4848fb50c8e1cec44f87fd221615a448e8a0108de01ec03c814f06161dc427185bd025203cc40088071176046c28685e708ba16723f1c6750d6919ee33a804905220a5c02c86f9051638b471480450496093412782371c86340c7298e01006612a4028869d0a7e0b346b5809901fa02f426f8a01113a22944538fb512121ffc88586b706fa01ea29fc69d095219d487a8f7a86cf00dc33a81730a7e229432189090d610d5e3c886750066088c380846c82e700dc43740498092126c02c8de306ae384c0b98cfb04aa093411d8e1d1c1e37ec335869d053a1ad470a8901067e0c9c7da8fc71c4638443a38f9882e70d5c70980591bc6012424d81731c460d0c19f832d1b7e3854708802f02d60a7408c8e0f046e37ec02887e286af01646f1824b0662383c14e8e1482e701646f18049093605cc6fd8237047a383c70e829d0f22385435c833d120624246df88110ffa00bc0b58e3482e719cc02c8de30092126c02881731b7e00bc0b5807b0fea1ffc47283131c220c9c70a829d1c1e093c70e879112350c4e08c827882e719cc02c8de30092126c19e832b1c2a384414e83531c1e093c70e87910d3a19ec82e404980b2378c1ab8cfb0626093c11b824b1c3a37ec70983671c3201247118173067a1efc70a417380961a440248e230f2212047d7861d1fbe36fc0b9816b10262bfa024c04b0d2212042ba8049065a36fc708802f02d6046495f8279101d0d9e18980591bc6093c70e82371bf60d5c67d80510cd6092c709803309520d9c70a87bf1c460d0c1968dbf1c2205ac08c87e380f609e43fa436799f612a4019833d067e) (ReplayFast.packedGroup 6 0xe162978535173e404c5cc408d807a014c3f787d3064e183c0a08b1b16ce170c003808d01922e0485b819701c623b41c24141800e06cc20f82ff0143076c22a40538142014c3eb82ff000d014e0a0876700a50ed600f802902ca4672029c03d01421f5c00381b300a5050605087d7000e06cc01e87750782014e0298430814306cc23480a1136e26cc49b40a1936e26cc050863b007a2b240a08a65259e1dd45018b7f036626cc4db903303e62e5403a86050bee0fec3ab86bd0f3e16842e78ba10c260ed417483e109722c642128b71029e18ae1bc858f912e3faa25cc429036e1e0c21343b597422b240038053083e2c640a58641024e426a0f9c7750bb21b0c3cf41418282194c32486bd0e3a0c0425c4141936e26cc050c7651f2a3474819403d814200f44db89b311f10286193800703d20c9c00381b305fe10c2046c0c9027610647a683b50e221c84207885d173d00f605087d3091606cc3eb800708fe00f458d8b67011a050407188ed0b1e2e0420c8f4d03e61c845338533173d163e31587d30fae001c30781b3070a45c4533443187ea115a1c2cccd0a66222c1c241f383e647220a0c48b036611fc01e8b1b2352191c5c0408d811a1f4c3eb80070142122c0d9847f007a2c6c5b3860f231a10c42b38a5911da038c0a08b9f01a642dc5c0813b076a138620792b48283038c39091b7170210340c490b5212606f453384cf24e502363e987d7000e028424581b308fe00f458d860f0c4613843b481410ec223448db92cd17020fec20e87a503120ed482d882901c623b4046862d0b1e16fc46e8b97099e0ebc44d8b9909a22e7a046c1410a4e1ac45cf871b173214e429a808c8e3713547d4871f1fe51ac6297852b172e0ebc5cc44e18fa61f5c00380a1091611fc5b3843109c246a45c044e18fa61f5c00381b3007a2c6c206818909c206ec52c815111da2dcc071841d23a606f439080d3173d13863e981b30fae001c01e8b1b09c220a4323d0b514ba299c5b981f3248d138629381890f4a16dc2b391db0eae183c31186bb11ba15f45d584cf024e11942708b990cf61a1c7f886468cf718842804647a3b61dac32a874b252e1f245cf87110a5e4acc046cb97011a299a050c7d7000e06cc05088f9027a0fd48d240a18fae001c3ba80a103661e6c2ee848322b245cc4c2899f137a0524438818913561d9c4d781bb0a4e14bc8a689ac8b3b3a9c6c982cd1d7d14f623387dc89c702fc06480d314ca2e7439091c51fb6180491844b9816a1c3c39c448b93661f4c4dc447f936e1f4c4dd4431949e2e821f9c18d210e010c0da43b596e61f4c5b84385972e2e6452d8b9e86971f545cf433d8faa2c6a0d9c39b074606cc19e83a10716001c3ea834a86af1894298807507e50d2e003837716e62b2c0a7861b1fca299c1748fef172e01d47f5881b1042038c403856b16360774971818d0c7216940e685271a6d0cf61d18007064f1f5c3ea8ba4861701d47f582e9019a479a13cc5f7206507fe306862c836718ec3eb87d3000e0e9c5b341a3809e12a403c8b770d7104be33784a50e3611b208dc49701c1016627b84b880930164024812f023637bc1858de90522379437c8e2d05160c9c6f881a3021603f467b8d61009e039c0d780b51b7605ac0178077035e36ec017816b0fee1ffc40888e524ca379c1948df918ce37cc3c884ab0d71068e02c8049025e046c6f7830b1bd20a446f286f91c5a0a2c0ff832718e606cc0d181af07ea09bc3c98df30d060d2c19482790e5637da13cc27906790d2e3c78df8867b1e141a5874b0ed63e1c8884279859e122a0ffc12f00b20a2c37c8e2d00920a446f2830b1bd2046c6f783271be2117c639833d1bce09e46f9866b0366068c0d783f507e209bc6dd83571bee1a5c0ff84ab02d600bc358912f24c90d5e3e28ded08620ed45fe89df156107fe34b81fe84f30164024830b025e1be47168de90522379419e8de7035e09e412d8cf684f336ec08c82911bca05ac0178278867b0ca42714327808e31cc08984f7097202f46f981b3035e0fc4010809f01323d046dd859d1ac2126c25d8cf702d600bc027807b0fee1fec408887f026649942ba8de715821d4c6fc8fc9063d04be08d8357025e0cfc3da8e5e825f0d5c185804905220164025833d067e0c9c1c28e271c6e370471286730e8e046423f8e2f0a7a38c412a823d19fa37f40b5802f062601443fa880f00f604bc24d857524ad14f608c87470ce61e4429e8cfd047637f434e83530d660c447ce89028a7b1e4408c84ab02d600bc35c8903102204b223fc04b09ee12e47d78fe721d601bc718849b0aea33f407387910eb605ac03e87fd123d0e163488327067e0cf4126824f046e14f423f8e611c8e38f47318d171b92381c1a9879102d604641c2447f89ee11fa29ec237049e0934193833f067a14f46e58e671c7e342c7248e0902d600bc08c831306a6203c1c28759025d14f611b824d064e0cfc19e853d0f6a383229ec66b0d3a14f46808cf31a1e33fc3c881ff83fe205a29ec69d09560144867890112123ed47e387fd1ef608ac135853d06a6371472e8e4c8a7b38e41b38dc286af0c2c08d804905220a5c1458e4f1c52390c126824f046e340c7298e010d3a01441ab8e510956433c48089091f6a1ff411583531c760cac6e3836782d600bc03d4357808a))) (q (q (ReplayFast.packedGroup 6 0x40bc4a3808d004a007c44b8949083e076c06f81d0912f25943ba85c310e225444ac912501a6121c29790cc90df14240f683f5073e3fea284c03d12ae02d40a4803d141627ec306808d103227e4297902f12ee18943d2886f131a062482c88ed01c61424814871107f64b3a437c03d0292282c4fd860d011a20644fc852f075a19740128657003e1b240ec89c3051208d443787010166001a437c9fb090e117c2c5900f121638641678e04902723b40ff44d382ae009400f881282932da401e814910964b944c64149807a02340a4884b09a5219e29488b089a706244bb87a50c2a0e946a68956874b052c8ff4149807a206c42589fa807b225c2ea83a510de00f404688cf029207063ba83b48293062420084d30292206c433897b12f225bc26884870a52034c2858fad0381233e5b48896916318542b384670b72424c45988cd09ce22ae3da8578912f00f43eb902f12fd0e963eb803d074a4b944bf486f8fae265c01e8b6912d120860ab9172807b1f5c41092e5007a162c517477981be3d9201ec08d10424b943bc89db06f2053c97287750cba273c1d6802505120f84185803d14350c2e1d18870807b117c185896503b202d451284671c9e38641fc826b00790c2e298830a90cf156c55e48218fae20844cb877502ce175427183b490431f5c04688671042149c55e8a1b0a6214a44b280b5144920863eb808d10ce352c4168807118220ac40f882903121e940b38429004a007c4378a25016a03744b281f7019620846b88553143521be31284d10c2a23742cb850b01a6273a433cd4b105a201c415881f105206243d286250baa186c82489390a4e21bc268807f10cd21be437882110363fbc508486f9036256a433c5990b160fa20ffc52b03fd20860a580cb1991206e2ea8fd89033157c55e467b88be118c33d4779884a009400f81610d92037c93546318c36064c36944d38ef22062046c08d13fe134c3eb8a2a89a702344ff84d30faa28b2269c4d30052007c2ea8775233a4b8c271816489a7206c04687d713fd0e260cc86d2811b023451683890fa628aa1c4c389093f07c43184389811a28b43e98a2b071207944c9439d87ea117c330839d1d8a04f42694389811a28b422f917914521d64330861b03e20e244ec81510c4e0fd43b78029063e2da44be886706fa285424f81270736134a1c4c389145602343e98a2c871310741c4481b96d228aa40cc5d52339204e06f8b1e811b0234409481797a238b2046c3f5073e205c0468992902f0eb44258a2b07ea0e7c51c8a290cc200a40c48775102e276418f840b103207a45318456903327640a881b7076a17640dd8a1522aa14ec05a895c902f212c5158a391452182c2db83f5073e107422881ed12ba179450f8ccd1395204e24189e6901f149c8a891548b6717f42d947fb8dd63db23f7d0d90c59002e385800a8fc7113c22b81010f37071c8f447978b4a09d23c1c3390f2d1dc604c91ed20791d9e243846709a2493480d850a8e8f1b5c39c41fb83f61a7c47f46c384be2984134463b8c0e13c43ae44e38ef20e5c27146338ef21b5c1cb879e871307c41fa83888c63186c82b408b83ce022a2f5c3a304cd143e06c926e89c71754954415987ea05621a5c157163d0cf603a85c5029603143c980c28367284c45485eb2149031e01e80c71fca1d9a063c7e3007a138c0d980070f063fbc31480c70c763dd41a580cd0e222e5c24385310a1e23144058b69206a1e6a063c4e30366001c01e8f7506961e0c7f780c70c7218cc2d185d70f361d1c3b387e3172e14c403a81dd067a032c061882308764812063c03d0366001c3c185270ac215543b387710fde18c43ea80c6895f10948e940c789c600f436184e30366001c01e8f7506963fbc5cb84870b8e01d4257846508ce2e8c2c48127018e4b8c19e44af80ea171c27181b3000e00f47ba834b090e12bc45588bb2132077419e47ef89c606cc003803d1eea0d2c2aa877109a215843b385270f063fbc48b8ff70c6e168c2d285b514061e6c3f18ba3172e2e04233848700ea1664257833d11563d9445d80bf24151f8e0d988b08f3706cc00384e30faa2b2a3c1c61b00791dc60d9800709c61da63ea8b988ecf06cc00384e30faa299a3adc8d9119a4892061c0cb0a62121c0a580c31fd51d1e7f2803c8e37174c13a41b385fe00f40f881b308611b0e5b48aca8d631e4c6b946479d5a36941668ecc8c83080c100826089c700f42ea81b30eea4aa225ccd930917071c070447f9f86403222ac0cb25624abc57244418eee1af43cf43bb86060e160f68456864f253485a416f921e07e20a0c60d181502860198a0080a71c6437b403d80a60c9c00382ff0079023620f88ce807b014c04681b3007a2c641938007083e028201ec08d0c76014c1938007007a1fbc0d984e3029605045bf87a5081a06240e0882910562214473881f10ee05bc1fa91b482df2dfc20687ef02962e940d98b710ede0df41ae835b043a0c141c2848d02de01ac093826706921ab43ab90bc870b062420683df07760adc77884411c4d05060298327000e06cc1f6817c811b014c19380070fa602345338141171e2e020a0c03d00a60c9c23f848b0fa602345338b670c1e1fbc0a08b1b070a065a1e0c41d23a61c744d243858a4e001c1818385172e1b642c88d7f0e821c6434484fd0e1d) (ReplayFast.packedGroup 6 0x7d203fc711011a120c3ba906f07f6217403f436f86de0e26872898886df183c87281f58a6627943ba882311da4a2c3eb888b12e627844f186d50ec505a60388169007a36e40fa43598bb213220fac7d713c1077e01e8953090604a63eb8956819f032c3bc40c580e2030405a803d12a6005c00f80c513c61f5c4f080cf12e6024c03a812902d3076c4744129807a254c0468025003e03744c480cb0bca3392067c08d007a254c299845f004a007c1d484d31d8a07a406e898913d2032c22a860b228e35a4955835913a903162a98abc80ff1f5c4c6407180e202d403f40c18f56118c2b78193214501c60388a2700fe00f44f8808d018a28d48b38a1d0a5203044b08998818301fc0fa808d007a27c44e980c1004a007c0db80e50ac235c2062c08d007a27c403f807113a60304513845f004a007c407896101ca3b140f38a311ade119c0628a1c818302fc06981df133101c6513808d007a27c403f836f146a01c450e80c103da45d2060c98122ea0234295803d13e20304062c99900fe0234012801f13a60394069855f1ae1030620b8fc11af202fc06287111ed501c60388a312312121c513836f146a14ac4c085c303b207fc4cc88ed0296038c45d88fd01a6274a038c487144e0dbc51a852b0c1a26042e184d11286189422c856708ce0e240ec8b8303fe03044cc812b025223b447788f100e205a407188bb116a1aec45788a911fa42042738bab095a1d1434c80cf0dbe19cc82f4389944e119c22f865d0c9e02cc4dd870f17510dbe513845f0cba193c05981ef1ed2172c4dd870f143a2ec4518407f80fe00f44f881b98f5618c203fc967011a01fc06689d280ff009400f80df00fd0316307905911da22ec0dc407f818a26644b3807f130228d40468533007a27c4307905911da22ec0ac871103732dbc51386210f560e220acc1990f56108c4b640c580fe023401e89f1146a259c4c081930a661eac369860920b223b44b892af0e2248644ee840f13a501fe4b3803d13e2023422f807f1332032c5b48a350a663b145188a5911da038c4b880c513ba494c8d48a0e818b1c4490c407f807a27c40ab8199004a007c21183b4807b01fc062803d02b2242c4cc415980fe00f41b78a35018a023422f818903722604762891b02b228c44ee840b02a206ea0dcc03d00fe0dbc51a860f011a170c0dc89dd14ba038c476862d03fe14cc8a541b9829601fc01e836f146a023406281b7004a007c20e926d13a60394388840d01a606e46b681ed12cd0dbe5b4807f007a260406281f10c3601fc01e808d104e3f947f78abf06de287248dc5330a5e259c8b38a1c91d3009400f891a80ff031403f81f11fca2afc00b802511d2247e17e80bc91d307c42cbc3f50a170e6c22b439d8c3607c431b85a30c721f3c3968b6280ff1f4c3d2839d12fe247c0c480c5075a02343129143205220a44168831110a230449b8a2509a201fc30a8a2f074a17c48bd89650b2e17340f68303143614a484088e90a1524de05d80c7170a273a1cec0c5007a0eb4330802902b20c7c1ce4159883a0562496c0491ae9247e48f892d16d22482496c91f018a00f449687d3132e07c455f8991129225a422f80170cc2193c00f85090b96263c04989950ed6119c03a87591aa124b67f289218fa6265a48fc0c51217009400f81db12160c0c48dc0df121f107c0e8490b87ea23760ed907491b73b5c76182991ce9209e0f280c48ef303344c340c592160312185c5db104d031601e88db16b60c2c01e808d004a007c46e890f1fca1de406e8b691236172c8b48017003e2da4049845f0faa259c4cc836f0a6201d40a580cb0aaa2aec0624779804a007c0ee92e30b4a1de21b7c487144e259c4cc852906dd246e3ea8980921f00f450e890b8faa0c2a47fc147208523a632e80250512273c16a82c91c1d237601e88db007a0c2c3ec92c491b745d451a430b8616255c01e91751fca282a467c5ef068645b2458c42517fd172e2e5917a8a13117c23088b086170c2c2848a0a9163174c2ad92828a1300f4507808d16d2186c4bb8fef13f214c428489fb157e077419e898c8a13023430d8fef13f214c42438b6912ee1e940738017004a007c30a850906de263497181dd0b4a037c0e6436f83120dba284c187074a262a1b7c14b231d0c2e01e91748293109480f8161257500f61d6808d002e1974012801f007a40bc28480e70eea0524299836f12ee183c82c88f71016270c14480df019a065c4c688b101ea0b8c1858073084a024c674430b92ee22c432b801f13ae08d418548b180ea22c42ec89f886171b5c4bb814f20b223dc40580e7002e007c1df80f506ee0b8c18592a69163117c230806b00ea4b044fc436fa05e142486188b101ce005c00f80930cae0dbc11a904686df0e9c3ba841d06de24b4194846891631dd41cf85a5255106e62e185330312498a0a4c775029200f450590c1029214240738775007a282c046902f0372107c5ab86051162276c4bf8017004a007c0498a1b00ea037c4e780cd081233ba458c025003e05841dac0df03a906e63ba80e7002e195c00f81b90e2249b445841b9932e25fc0a58189019606e441688c1076a3e944c18a1a876b25fc4cb814b0312276c1da840b0bb226c450d48b1846a0ed42ec8093208d225e95689c690df206450b45098a120e7c284886f0292)) (q (ReplayFast.packedGroup 6 0x18ba49bc2c118be19e40e38c76855f08742ff85fd0be6328c34e905d2216013402a8c4f18be026431780f901be0984157922d245d18263048c7692431a04722460987be241c25e8c9f007220e443f88331f6a10dc1c081a518d218240b58c4f0c5e317c02a909720ba08946538ca3058224763958c96897b20f4472883b0ffa15b4023891d194612f49658c4f093600c402883b511e124762b680470d3a1ad4359849b0f22269c6544907920e15b4485c67d0cee327c7e78ca4920f084401a88f198d2224e0d28c768f8716a4524462f807615bc2b9809924810c3e12d8ca30ce21a74428883d11ca0c3a304c3772349145e2838c8b052e3212283c29f0526329226dcc6d02d63152210cc6b02d63142209c03102d6448c108432781d613942834313a4aa1c5a0b4c3130fe904160e3844702d204144498ffd084e280c2d487ab120e14540c99274861715b48dd41698842071c2238105120e224c2a685470a9205a48cf81f70f0a1f4c3ea841311f906b610c8f9482d3241c4498517038e04147fe84db088e05a43e48a03084e15342fe81f7204a0c2c0d68327182d06b63eb8bd311e20be45d24169920e224c28a81c7020a149c22383fb017e168c2d885a90eda1dd481087810f86064c30381ad0c5e18840d3861f03ee05a41ed8305121618243eb8bd3155e2fc49298151105620b443b880706b633c491d4169838e111c08288930c5e07dc483851505c60fec05f877903020ddc48581690c13307c6148bc3152a30ac3048be482d31f5c0b446098b6e05020b4c6090c5e242c6258bf1188a494c414889b0d7623a40b4891b8b723fe2485cb3f06c71f5c5aa436186c20d8c2d9441397f62a4c59e8bc1216a104c8cd8c1d1026309a193cc2b167e2f0c54a8bfd0c1e0c9a47ecc1511e71f4c60b48e98fae30e244bc5ad0f8e1472449c105038e111c48388e903ee224c30087c5112d23c65aa8c0d093e2aba449c3a1027a1c843e485a30b62224a474cf75120d22be04c9232912747ac0c044db838e041448387350e5622bc8cf88e909b60be405e444d8a721134079416982d223c43db889291e31d646154893887a224c44a80e30d76494c5f3881317e123a60e381050e6a1cac44b8906919317dc3e448af89aa225e04c84969117307c3e98c1c90df4804213485d83f20e247924827879a457a283c777094e228446485069033203c4e788190fa6274a06dc0290eb6153c2318461004a007c06d87210a492066014875b0a9e203c4e7846308c2009400f87210a4a4b3c06d841f0fae270a409c7592449203e7ba802888df12a423747e1813203fc28c806101bd1e6e2c68a72837b18540de477981461e6a029c7a900a51156298845489471e0425147778cea24723b1c0cb10b90dbe148836e8cf303e48f541738cf205ca052c5fb014902a605492108e9f02a43a7475ba29a00a23a2d14f00511b4e17482e7000d19ce3d5924a8c6317d4909462d8de247da30bc00f23c50da614f83688bc706748d545cb8b8640422cac6170bc516260a391a68a13359c24e8e0e89c709840bc826280cb08d40328fc289a71ddc35190f0895b194c11a449f831242d422cc40d16c91136400880701c623cc2ca441788661f821f6c671006a3e6c10543b582d601ea1d5c6210c3e3f121d4c0471f9e13f4853909c871319dc79e436f8576025c88d41f59d121e3474541cf8c0e16ac0e741e3840a004401280a31735077e33b90ee837b14b47d041b98372382c15e8dfa83730b0c15b8e2082d32d443ac8b5481832cec3ac8b3e811b3f842d88f6a80ff034c20381bc80e3084c5c340298052030201ec5bb0ace1894243875a805300a43e98169007a0fb40c9807f036e00a404684630ade009400f87ab083204ec5c78607076201c44ed80dd12ca273c30f83250196103c51787591b6d030606080290f0a4b140b4c1b900790306014878522e900f6014803d01821f4c4f640c19fca142403f8029007a02345b489e312a614c419e897280ff00a401e816900fe1f544f0407f80fe00f4060816903ca27b20b4c07f02d2076c7f1416982d203040148785258905a603f8b6102d107062d8907282d301fc2118ace819f1dbc0a788d8818b354c1a1858881831f4c014407f8052248403f898d0faa00a203fc03d093e2622014c0c5007a00a40608988805301fc0dc802880e31974012844f24fa0f62014c02900e201fc01e884b13c100a603f807109c601fc01e802903722752014c029007a03044df4029803e195c11a8025018a0394202842900e201fc2ea808d0cc200a406980c1063e109c6cd8d8706a6367c1d581c0818306e403fc0c500fe01c401e808d13da033c21089cf132e276c0a880d30f561dd40608a2509a240542938529157a286a067c07f007a27b45b68070818b01fc038803d018a4b944f640c59b7201c203fc07100fe03146dc803d0fae278420f81e3074e4722062c07f018a01c401e80cf0712023401e8071018a01fc06790e5103227944f185bf03fe23b445d917701a626fa067c81922aa00f40468711019e05a44c8844d131d05a640c8169142216fc8aa808d0eea1eac44b416990324554046858b02d222ec47681ff14b216fc43741698e22206484092491389033e4f289e30b7e420445d881280ff0314038803d011a077c0b480cf06de01fc4f289890c1a) (q (ReplayFast.packedGroup 6 0x3a415d836f091e0bc2250cb13094216dc2de8b0a8adf102459145659caa1ed472c45438f4e1ea446890548a831f4c61445078b5a1f3a032c2b900c9132e02a869d05822c72240c68f1f2910d63ea8bf0876b0b3416a8eb887071a2c7af4381856a0dcc063431185920bc217ac0550fd10bb66378ce10aee3352158c7bf19bd0abe10285710ade1bac345866684b733d483b42278436031a03ec7bf18a900061138000806b49dc35a40019126327403e8c97006a32142ff85fd0ada31a4000843507ca0f8464d832306720f6c65487bf194a0acc7e78b7d0aee327a000c00118d2327403e8c97006a32142ff85fd0ada084c003829d07c632947e78c9f04b60c8c19c83db195215dc5fc425b993a000401a8c850426001c1f18c690bfe17f42d5859f19360abc6518255189e06040b5825b05622b7a157cc9b0ada01f464b8c9d000200d46428213000e0a746528fcf193e080433782af0c5e08ec62f8c8d0d3a0f9c42488e50bce01f464b8035190a08043178c5f047632341f3884510fe210444f856d193a00041098007053a32947e78c9f05da1294650810d09f2247480e42ed8ada01f464b8c9d000200d46428213000e0a746528fcf193e0f8c63485ff0bfa2fcc0b982b187b60cb465442af8d5a326c6348035190a16ac2cf8c4f030205a40b582ed15d9000601a8c8500020cb4654825b8f6e3272000cc69193200041cd8c9b085201f464b8035190a08040b58c4f0c5e08ec12a8c5f191a328c1a983e7108a21fc3c98382800331a464c81190736326c214825b191a0d4c1c0887b10fa3ed47e388110622499432180010455096e64c8c690736326c03e8c97006a321411d823d189e328c01792650fd62204157420b8426031a104c5ab0b3e06040c1c1a5030505a62b685a70b3e132426584f7125101f603e8c4f006a3214104834318d200bc11b824b049e323464d8ca300a21a740b48c9f09520ed43fa8fb504560d4c1968c9882d3014401a8c85068631a4017856d1f56126c19683b502d23262104c07d006a32142b685a70b3e32a410482370496093c6468c9b194619b43c8820b12523eac27b84ca8417328c34e8c4f00a200d46428c9f09521adc4808fb504560d4c1958c98841300d464282090496326a104c07d189e31a40178035190a15b40b58237049e323465180510d3a19b43c8878b193e3eac24d86ae80fb00d41268c84806b23c403e82091936095c1048c9b00fa0ac462f803504b6328c64b820b10663ed417a83e78d3a41da158c03504b6328c03e8209193603e463b8179041620f4472803b0c5e41e4101849b0562323217ac24519190ac6338851084b701f4104825d193508967e6853702e501f603e8c970412326c12c8c4f19460bb46518c4f0062082c41e88e50ce20894650825b2202329a112cc4f0062082c41e88e500fa325c112820919360ac465290cf05e9096e03e825a85eb08fc646407d989e00c41048c9b041620cc41e8fb511ca0f9c650807d194e05346468247194619c4255910080fb313c1f38ca101de00c4105883510c620f4472883b11961ff4112828b189a15942408ca3095601f435c87d905e9120662783e7194203bc018820b10761ff42b686a1090224dc1018015191a014403c849b094e4b2c64f4481989e0f9c6508031041620ec45282250ada169c2cf8ca50eee327c3418047090202ec8ca43e7989e141c17683e68a0f313c28383e799461ca46518c4f07ce329a283c031041620ec3fe83bd18be20f447286710a0d144634e86b48a0f1ad434e8697191a1f8465343e78062082c4198fb50412326c0a6824719190536161910c80fb03bc018867109560ef435a86b90a8201e403e85430d2e1a6c34c85c909a2053445488bf0a21082e112828b04150bb62b683e6844b17f41768225097b16a41c3c7270f910bb60638507044e3272112cc97044e327414c80c6841308241128c8d0406089c64e84bd192e10d414c888d0d46241c41c883510fe218c1c382ed0c12317c1648ca7121624de2b8856f0cfe42c2304cc9d192e10d4152835104920e043048c4e870f31dc64b893718be018464e8435070d24de0748249189d0e1e351823504920d44627838102d60e1a446c4bd192e089c64e829904122234485c2b5018d223663b856d1f9e22346278ca3193e0894646805b097a325c1138c9d053219c4106883910fe00ec08481a518d2242c24d8093123b059c157490b897a325c1138c9d053219c4106883b114a089464682030ae215bc8818173194e32a435290b2911b12f41bb820900d609a225ec4bd194e089c64e87270a0e1f0e17c80c68c1305ac47844bd8e22104e2fe920887cf126c25484ab193e48f465043bd809e03a403c4387834a31a2187c3f9018d0abe3c9843b070d089e0d48c76844b15b448587c3044e08940828c76844b241c112835319321f0c2b883510ae60c7c1de8c9d075a20e444682ae844f241c3e1822506a632642b883510ae60c7c1de8c9d075a20e44468227055f325c21a829907cd089e1138907097a327c01c830e844f241c25e8c9f0072317c84b8ca700aa313c11380eb01d2328412dc72d192d089e20988f0844b241c4198fc71f6a1f0c10e83770412182464e82af044a313c885869f194e2474171825e844b096c64b8937044e0894321800500aa0c4462f8c99040e) (ReplayFast.packedGroup 6 0x318c6d787b51b66160e8ed83450342160c15a41c387021bcc13f865d051607e441a886310761ff4018820513b2013c2a1886f038601dc4ed8eef02d638a40d28dd893b707e441a88630cfa00c4188906d08763c3a0e1c38104fe03a46578e29038606ac15a49d987021bcc37a827f0516364c6d88daf082e1ed46d38db31ad621bc8ed81c3061510560fc88331f8e19f40188381040a438c1d689d90852115c2278b91082a08d400f8667034a1d0c4ed89dd13c703a483649dd9dda46f46ec49db9b3246f46af49d9840a275c2a680290cce15c482a861b06d9275e2b192c7252d27561c089d3813a2f14152441b8836113a4e7c6f1134500d601a80a08ad312ac2b449a38546268a4e5d0f7027641ea472c0330cde0ef45bb910080070adc34e86b511ca000a367c14d24aa1b3a188c0e9062100263448008938f07c4285496f851602f248fcaa70a522a72487c72112dd0c5e0c6890f062e107c0da84530086026448f49b99476034c52349a5934a445c06480d3151d26965288b39019a2c824c2cb4b130a2d4a4d0cc0d134a2f4a15ac2b522b6124e2498fd68c9b447459b45d1809239520bcc03b13410256326809482eb17440ba817908ee3cfa4c4c2cb1d7d25ee066884892f3395c1678e1492c30584212878112f11c5610982f904c51a0e10a89808bd317142f444e388ca3d121f7c6e300a21a7c167837b84520cc692a8714843f084c2714153843e054c1ae419986f62b52081c7ab20e625a44b0813b0846066434183ef0ef61c6483d895102060cc24bcc97b12f101fe03f80d30f5b26e441646cf8d3e1b3a2fac5fb0be918c630186308ef30c044c4432780660c9a237c66f08dd0f763d583dc8d331eb434c410182021de202cc04700b1271638e87190e4200a433343f383b60fca3f1c49b1a0d028e05187e2938721f455549bf85824b422fac5f514ad18c62fd8630819f172406749bd8a522b1a4ddc3af0682161a4dcc8c1109126de57d884893671dec90b49b1a5722c940668b4e935f21244d6d0171f61265e26c9296909313444cb433195360cc4366884893571184231888e934b09ac5d2499f9e1e3b2c16a8d9c933300a42a7887c932f14a43ce499598ae40aa488c7af1221147e28f802893271c3406347678b7214a43b349918c4a42122edc5db2439237e243852911bd0ae615c8260931f1d5c815498b8daa176448c49898db2489a4c3c7d7181926162338b449307029c70a49818c921b348d143ff87fe2f642018bb692ff1f5c557497d92fa0ba41758b6692fb29dc1728a6692a30be44a843ff87fe0ff45d7497b86420dd24bcc781084a45124b9c2c11c0125c63d48fe892df1a6c3e443ef87de2d724b6cd931f123afa4b4c4231e99259e3e787cd0b624aea4b0d073084616c480443dd884606641ee495d822213124adc95b1c8515fe15a857e87330e648a388f892b710ec71449598fae25fa097c697025d005600e8203002a08047a782610602024a4abd0e30701254e7ca90328b37134406990910b3640524a8c70b0d9a1d0207ac0750a6203d23aac82d100e03c2280c7410eaa14022a1c543230525367c0903292930eb406380a7128f09ac3c54943884a150c80f49398e0a4b52447c52500510cc613382630662446238dd19916b915063eb854088ff11fc62089391692223c60d871b180a120c3e98c428e371c6c62189431602288c51088f8928724e45a4888f18361c6c621877508fe31043078a2314420e7c83288711796168461681970a5e149c61d87211ee524e64a38c1b144628840e9471b88fe1f4c62041c183823f8228dc7ab0a35177e30d81dd0c7111fe23f8b490bbe079460d45df88fe250c5a4447f927211fc7f283e888ff11fc7ba8c3a88ff11fc60d85df0e3630b22efc0cb0296189c2e380750a62121c82589491886177c0d9494988fe212c60d433d8a620cf228dc199084641cc28d8f4c928f223c5a487d71882250e30d81dd1ece1f54621488f88fe1f5c620447f944628843ea8c430baa223c3ba8fe520920fa44af8d2908fd223e3ea888f188524e65b48b0088ff2c047ba8c3b018630b42ad904886db02a4413436b86d60db423f493783e22afa48ec015003a17742ec809292373b2c1668d9c91b7236c6c882cd1d49236e15b82bb1b05036639081d901b2153c2908fdb0c062e22449c28d1dbd223646d889305262232449c8931d21242e1cd8384920f00c4028869d16f519b6336878d099523c62d085a30d55234676e82c91b19068e01981a28f37118c3cd48cb83da094c22b489391b60a3c740488d9dae0a3477e488190fe220414982991c1d22066f2828f1bc521fe6f58e15051a38a243ec46108c61474014457f818e0dce1b9857f10fa0a3c14e8e7890fb3a1414b8e6c8aff0dcc2bf829f1d8d21ee128845690931b0433348458c22246a3f5c0390fd319f484b46a18e7a1a843a0479b88c21e6c01447e785823a8a3cdc54f0a3d1e2e0248e1e814f0a0424e80a703991dde0c4924314b91d5602392ca8d6f19243f3417f82fe05548c846af868a46440da801b17651a6e30087c50a491a6618e87548d071eac8c1419d850a1d3c141819d0c0d16362c6879b0d0610242078b2c8d074a6c59446099da21e34766451b8b52146a28cc5d90eea4102081c0570a32040c05180de8bcf03f481e448f8522)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3afc2d185b10b5a3fc46c986f501c20634461422b80621ce406282530455123e19c8514845708ac7f2873904aa08f46998f031d4e011490d83ef1d7d08ae39c873d1e020954699823d1d4e014436c86851e061b7c10092c70a863bac1f787c91d7e16b47f886f50456158c1bd82db1b26041c714437b8d3e0dea115cf03047a3a9c12a8d3307de3afc34f80511dde140c29287131226210c11583531dda0cb41e2832b238601c424e443383de155a20bc7ab0f523e5482a8231084d105653b87d314e904e60c68426818b1cf409c8547005200c439c862109ee13c412980c487131f242d48310818b080434286d70a863bac3e492010b4616c42d485ad0ef63fc406288c323b6064c0c781a122dd0b262d085a305871aac85c42bd8b1224a213bc0750a7904e639c813904aa00c209cc73904ee00c43428201047a1cf408880ff0dae266477587c90b6216b43bd806902721dac2b2427780621ce434280452436080436091310e7a016436b86d904ee094c080843b1356037c15e854d138e2ef45dd8bb9178626f44678bbe857b1b5c36086d92222158c22b819f03563bac8d69296856b071c0fb427b99a633142bb8c6c84ef011404c8213017907ee0748d0283bf1f544bf4191952a05be3e98a92825b064c7b041019a7a3674786848f1d95037e46882bd057636c201cced91a8a3cbc2478dac80630e0404e8031007232bc69980df05160b1401d83812396042471440df8e7a00c401c8d331e023c0c36f8e7d0202037c6c9873900b2092477d827b1d4d040633b84df09ee1c0c0b78efa81bf00c401c8d3300ae043401d8e7d109a3bec0fc883d0b0600e40188d330076043402b8381109a3bec22d8e7d1e0219dc78186df0e72077c26086811d4e41e436b81fb23361d0c3b5403980721cf2051c7931e1d00e601c8381013a028c14580df19120b1206fc28b0d9d028e3f480398062037c74b84151a9200e46d8873900b209247938eb903f20b0441a886305de10ec12e8f0e807300c406f8d4900ae04341c0809d0076105474b82050e7201642608f2720f21b0436b86cd04ba00e40fc816716d2028c41c8815020219740158135022e04b46ef4101840a275a06fc03101be04440868d0281bf00c41c080df018e472c01d8d150536351a06fc0310516037c74a8d15020235f416482771d2619ac0c88e87048a39ac4df87d5099509de1248e6b137e10ec12e8e86820300c406f8d151d2a1b7c05b828b07021ce40ef84c11cd641e412e869f05862da474385630876140c1778717112221a206fc28b0062037c080873883231a5c3c9843b1f2d040602c810104ee06446d78f2504f743fc67a81f883230b0c34f8059032207e41c48ddd034a393a13bcd1b1d6236140fc82c9106a218c177843b04ba3aaa080c0590492350467681f9059220d443182ef0876091c69e40df81be00c46a3828b07021ce40ef80591d6e3c9412e82c303f209dc78640df80620e0439c81df0202037a0c8c6df032220ca080c0590dbe0a2c30f81b11bba217441988e304f6346c12e86d700e1037e02c80b70702027410280df1a823ac48f484c100ae0b0c83c8819026a461206fc6df051607e4419883511c6218c20b827b192202dc1c0809d040a346c75791e90982015c080818d20f2037c0da8ac5056a1b5c7dd92c70269077e4e98738806300c421984df1cfa3c0478186df03be0a2c657867c8fd302ec06344338fd232241c08031017610ca3f4c0310176031c367c29b199e19f61c08433813a0b163108184857f118444741df8cee43b40ef41c389522392018c73900621cf20bac0ef01d236aa018c1750062070c657867d070100c60ba8059057e0b1401844159e6a0a6c74b42c580b20afc1c080ff013a0b14281877086630c4471443138d3e0c4c88643118356067c3034031862236bc79a8e951e4a00c43f44311818e0a6c19842c5818e0e041628f350d9e1b7414242c585363a5c36f86ce8387014402c838105160afc73e8caf1e0600c442e88331f6a43fc87d8d9305b23be40e18e28857f0a2c20a82bf062236c474b82c113aa00c4162885c862305344208fb5106a21840ef83111af9105679a8e95029a00c467a885c857f0afc198ce970dbe1a7c0a682c306610afe14583810062217441988351f6a218c0a68cd1057e3c7c0e18e56857f10cc15f82ee842305ac932417582ea084473580591d1e00cc74b8e7d070220941238d7d1d0e013c07482c908761054179421182ea031c4ec80c700b20e04123882513b60844657867d813a38a40d58184842300c406380e905363c3479a8f2508760b2433e82f310ca3e3c10849db9b260a6c6d749d99d4e0a6c75b4825813a2f1441249d581d20bc23fcc09d1789160e78085158f6a3c120e1c0ff091614540d5819f104e0ad20bac28b00d60e0436086d90dae1b340e18ea71cd63adc75c825f03be20d43da88631d760c4420b8d851d5e380407f82050916071c222854d233e06ac4eb81f702ea476a0e1c6cd0dae1b64360828b00b2091c4ea81c31cfa3a3c74b8e871afa03a40198311009e105643287f900ee05ac6e781a51bd5070e14584150386039c0888d6b13b638a220ac0311e4a3c1c77d8da90cee10ec4f141c380620a2c1c0867d082a070c214844f172227644f1838104fe3c0465787b50b063c124ecc38104fe) (ReplayFast.packedGroup 6 0x3846c987290eb63bf46578f010d3e3bac36682151f56095477d8d330cea139407583d4842b1c6434f8381033a02ec28140c58062031439080290e3a1c6434f899480e701545864039807201cc247412d9f2a190c71440d181d6364a062c003006203441988741018a242c10a40c5825a32bc062421586621d040968f011dfe19ac3908719195e437c24d82151d7e14546c984711d4e08e422784570f8a190a10ac719064a0854141839b02f90cc639080290e3232bc780869f0d9a1ca436c8eeb138a0f047f88efd115a10ac2c186810e9a094c11e82551dda3bbc1c28ea71a660d4c07087031b261884075862d0b3a29a2096ccaf07021a0404e8315032602ec2fa812d079a436a096c31123bd03460018caf0d3e00c438c87210e3a4b1c25c874106621b7c782868f065a3fc47ca85430e26489c106812d008a02ac068810d242e0ce4133815d21920daa389c69f258e1c7425c83310dbe3c143478f950e321d0465787130e2e02ec2788595018d1c5e310821303391c4e0ef872109720cc436f8f051dfe444434f90df0e261c5c77787930e36033428a8d928e3730943eb8c488e2f08e428a859c8e271a3c38c85030c3e24a4714821306864a84141871b03ed1b7e3da8f0086631c8465783810d020c543d580bb01520cc225cd2c70e421c64780869f0d9a1ca436c8ff10a863bf42c186df04aa34cc38180b503be03ac25c8e288e073ebc77d84e5094e1b8661787d318611b7e8888f0107021a0418a9073016e02cc05d80e1127e077c6c98efb019203342728b468d9f0434131469f840208141c0468187021bc44ab467d81a614ac90644cb85160a0a001c0310006132c05d80c7062a19f41b9466d83ee17422cac3110ba1155e3eb8a4a899700c400184cb0dae1d02265c72100521c7438c8595040219b42ca820d0e521c84014871d0e32155c96b84ca8cfb080439080290e3a1c644ca44cb8996437a2cac72100521c7438c8381040a1654336cc570a31165638c8721062a02cc102872900521c7486f8c5725ad155e1008c56899702cc08885d1018d0a9e4918f64841b0a9c18a403982f2409424740038062000c39080290e3a1c6405d80b5018e0c541b98201007224dc26587410d0a09547f88f95047a2d5c07081750419132e05d80c7062a155c3908039018a0dca106c589082903161cd80b50c42115c22787c5018900e605d80c706e602d401c85550e82177c129825501c208f42ca403983be0b9c88840038072242c018820d000600e2192c72100521c641008ff10856132a001c721008a19b400182150d1e1dc405e8019013e25ac1cd841d0f8a115c83183250621000e4e3866d21be126c39080290e3a1c6410089c51fe23e542b88b5701c207ec05680030dde094433bc31108ad07ee022875d073606ac22b4003a53e271c14580ad0dde0c4422b82390b12000c0fd84148cdb1c84014871904021a141298eeb138a115c2b88643835619da01cc0310072083218cc0b3018d06b618c921682030c8c19c8f90807306b401c810d251d00e60d68fe5222202cc06382e5062a1de47d786430b12455c2bb823d047200e408084a90f26305a321c0b3062a031c07d85d08a071c84014871d0a05077e0ef81908a0727147ca85430ae2140a186c4a30619140e1b6862c835b1c8494f81ad047649c42c491110c362da47f78502835b4a7c321871d0e321c8428a80390cda040411c85892222186c7f7825b067206b41f48a7114de29b44de8a76835b0ef494f85892222186c0148201064a06b433bd235062119b6014820108761e4c54a8bc3184a1b4c0668d6b042a02b463181ab033e3e5491545158e421452321c7210e520954129823d253e14542cac1750202162421d8a6a8b1316246c682b71b09000e6d68d8d1b5e3614370866b0005162615d87e68aef33b415d8d228aaf333c14880008a2b084c3b8450384264072265c21321a9083601883810de202741068721062a456c377841908561eac0c984530b5249d20bac1751a8603b4676448f84c21a948d143bd83f635aa12dc917045706942ca420d841a186c7f78fe50702027437882050e421c7418a915b00521bbc14587ab0326146c115830b1ede181c7ee80e1210618dc64481a518c63314366848f1bba332c41d825b0ffa091462a84a90779096e6448ccb1922318c42e869d04b5123e0fc8adb1e490c966658c9118c619b4669417982f209a2106c381013a1bc4390831522b61bbc3d5820d199e0c4472a420d87021bc418a915b013a1c8437783ad01660a2c88892c7040a08ac24790df0936132c1d0833b064a040c0fb8deb1ca6371c71d8677041a0fb408c88330c8644aa265c3810de20c548ad820507424b1c08181f70ac9123e0c9831501661c7439086f1040a1b3412385431fba108c0d580e112e635aa115c19302761c7404e86f1040a26042a18fdd13fa06c41a240c5808a02ec0cf863a80631d1c39e848f045600c439c80c504a6115c2a38029195e08042788eeb0621123e1158031018a3c0426581f1091e115a265c031018a3c0c39e873904563c0436f82530db2095411e8457070a34cc75381db0ac6140c18982cf05b63afc6c9919f243508ae39c873d018a3c0478186df006208ac2a38559005218843428f03195e080412a823d1a663a9c02885431dd60dec1f787c905b6)) (q (ReplayFast.packedGroup 6 0xc44e7872d0e56000c05d80c7016a01cc2ec806304ae4142039c0030176031405a80310e42273c063872b0546014c39681df222201cc12b927102b20da406687930e3501ce05d80c7050619ec05a84c70a2a11d40708aa1102e071c2a140638bb21e141418b5f00e611dc031903c80a7000c06280310e5a273c39580bb018e02bc05a80b9059608dc120823f05060a8c2f3872105ae028c0ac87850f32414407585cf0346269c02942cb818a000c018872d0cf6273c39580bb018e02d41c0820104961c8438c871d132a44440518eb31e523b5c78482cb04d60b343c98f1b1b561f1c0709073130e2ff21c0c0c5000600c4396867b139e1cac05d80c7016a0a0c39087190e3a028c817838104ae1e6400a8c56870302d41c080a383be0216042853b0a621c6c3ea8c22810b19b46088533182900c600180310aa61b6439b4031800602ec06380af0c42137c06286690e6e13dc0188237047e09042f383b50546014c31684a90142229448486b50d721a5c0514031800619a439b8547015e02ec3108031010a0ed62098184810b02ec062824b0052031c05a803522220cc416980e1038e1742026cd23076a352201ac201090100c600186690e6e151c01480bb018e02bc05a80b90c42013401a9271010a00c41028285225a3d54015864b0ca6196c2b989108063056415180310662015431f404d800619a439b85470176031c05780b5017200d404990ad009a104c16282a300620cc431fc62d0c7d00d600186690e6e13dc05d80c7015e188426f85e7006a44b41bd8413133500d6151803100a618b434e84a900691a0647e866d8faa23a2334c0030176031c0578621018a093c12186d72222104c0c282d30662041440b45e798aa0b142fa432590d635f216bc0610bcd014e1928f248007000c17f805285a30b4479184ab1a810b4625284a71a89014e16b8003046e0b5c00182ad00a6273c100824b06020b44234868f0b071d7c4e2436992363aaa168c045017a026406391110e321c8416842d780060bfc16b407380620a8c31681590a2a01ca16bc00300a61cac4e782f90602031c89d82a305ae1a9411f82350e321c8409d83690f261dc40ac81490cda269481783632572077a16bc72b139e0be406382a30c5a0c0401887190e421dc40ac80550c7e0b4616882d70b061f1432185d08c7f44443c28b0c8c5b19ac3388e9485470a8c7974515806205645938515059a19c469180eb0956241a16bc00118c60b3464842d185a236141658d8c85a30b5c1688ea28beb34546a382951a45160e6d38eaf059a3b4a28ace711cd60b346be428385063caa1b4ce8706d23c32281ced31d1a0a5478e44b986620b66169810505b1014e00182ff00a6011400182ad049e1cdc08980bd013249848eb8003049e080411b824b06624444240c77520661e647e586ab09011106872897120650f563e48a031f010dee7a68f810f990dae872894c806300c475b42a39d260a5476c405380060bfc02941f3836a2e344644159872a36ba029c00306d61cdc08983d5227648bc93080c70546014c0ac902f20664b3c336842506f6095c0f9901c86f71dd496790330f0a1cdc281856310e208fc25c8331072a00c422080550c7e19ac1bd8f308a07180434d91f3092a3e54334844109733cd476d8d4707de3ada220c331072a00c402a8b0d1e6235141f78ed883eb110411a415986d61cdc089913b0132479405e818d008640cc25c92ce828b04140da405387aa0a8c00191110a06014c79a8edb05aa36ba029c2a300060f54281911106d61cdc0898331048208fc0ef913b018e0e5406685d1034a014c02385150ac61c6c0a28d590cda22c40ac82350ca61adc529836903e914563c38183095e480433690230d35060e8f982350c021a9c3e4405387aa031c151800306d61cdc08981df0a06444419882410ba20334064823f082644ec05e809f00a6060c38d86430a2a26943ec8b4c8a2b1eac45887e5220d0e566be82951b19060e04f8f5123e616842d784af0cda060c1ca4503a2220dac39b8113227648bc93080c70132479405e818d095e010c28182d3020a1742281c2350c921a9c86587c90973041482643d585f2000a1e6cd231a920b5467643b5859e346a16cc9791c010b4e16c82d31d720b2c76e42d99da63c7c1678eae85a70b641698ea286b314941ac85628547000c1b587371346044c151913b23ae010c01d83cd008e0ed41c08653047e08d43c486330ac6168491443cda25a064c04e8f630e9e3d3418583c523b60d321dac2a3225a044c89d896923c90e061d1826486d70c041b58f3507020bfc76d82430dae3adc16791108703475c02182a3013a3d8c1c0436b86d60ed41e682fd018e1f3422385d0879b0ed41b5873510fa0be4063922f05061b5c36686d90d82077c10a87c90f9a265c44b43c19d66346c0758d84876b475c021836b07030a8c896874f0326096436b830b170d0cc61988eb91d460b546c2436b86d60be4917436b8e6a21f4775433186620ed41678db086633b7416d8d8c864b3a3c14a8ed485073b5c14a8e90842b4414370812d8a7614c461e40319cd60a5475140038062031410a87410a9a1554001871d0e3200a46578f010d3e186c14187b51e0a1a3c096428387021a040c9836d21410856062800300621c8439490450c523f9430d85df1fde) (ReplayFast.packedGroup 6 0x2ce7938da905aa3b52020c0031586008c0598041048e1cfc0888115018e08e443f411f94f6222a08ac0b300460104123873f0abe1564122823901ce000c14582ab001212040808174808302cc01181f900062b0c00180b3023e0454134873f0ab2157c08880e70d1601040d1895b09020bcc43088e30e1e1b741328e571ad6394c0e18d0284cb3c9c4758f22822b047c059879b0046080c001823d0cfe1cbc08a82c304ca1bac38742c38cfe1c1416d4265818e000c28a867f00461a8c101870f1f2a1ba4188426385a614d42958c10823f02cc011811f03f30924269411f80061c1c38580b30f36008c10182b305b609a2080c86510c23e3c7d1810103f23c9c6d4886b1da9040674b83251ce102ce3cd80230406000c37286a50e461c9408f8239048a045456180b3018e22340f681010d12164416889950d01040600186e5020105d61788d931a66013c1de4159806611ba08fc0030e46008c08f82690166031c1868264823f000c372868b0426040605a870e817736b415d8ed8809b4b4c4a9403f8b4216b408f402380461c8401f850b0202000a01fc00300461c9c56180c505b205d439287230dca098c05d80c70a2a22340ac825f007e1c24888902f009900fe39082c30e4a1d6c38e87270dca3e5438784ff033e00fa161c94f139a14cc4e4415980060b6416140bb8046000c3938ac3018a05d4392875b0e3a1c84372870b0e1a056412f80bb00163e542b88643007d056600180230e4e0b643918261158603141d3815913a21f4c4e641598046000c39384290e160a2c39187250eb6150c222815885b3008c0018ac30e4a1d6c38e87210e4e1b94100868b056627147ca870f020226542b884f50a1609440628677222108562968539184505d601180030e4e2b0c080810905b2000c01187271586040407c80c502ea1c943ad871d0dca08044ca911082031c943ad87230e4e098c1c190c70202099a0bac02300061c8c393817504c6042407c800300461c9c3918175158610a425c821482eb05d41c9450b81f249c226dc1f7007f394401f8e28899b2bd41be8be289730a2c0ac441f9e52350c2548f2082b3394c6b58e2902b23802161c0230e4e1c8c87e42bf88c2118c28f4265821221fa02ec67f05b5008e0018023055601720fdc1fb08824b1a0fdc6eb040a3fc45018f7680bb000c011809d099900fe0768d6a806b006452f4031803e017416140238046099401880030d1608043ba803513324b7c0fd4035a066180401f825504a240bc01a906120f20afa1f7c2b301322daa132c265006217ac018800300461a2c100872f0d7a21f44a942658062008c001868b04021dd4398873310fa07ee1648783006905d6084887a806309940ba803103f6134a018c03104ca0e4c0fdc17500620994465802282eb099401884130006008c34582b302ea095439f84f90e1e1b9c0fd41758006008c1008265006225ac20f80db07360acc34582670e5e0b6c0ba870523dd00c625c803104ca03ec07c83ef037244421f7c3ef1d4d12e601882650006008c3458201008a0acc04c92c7017a1c1427c82db0e7d00c613280308783147444b84952171099617f84b92221008e132802307821b5c367873e8783008c1e081ed04ca142c1e044d3821a1cfa1e0c02304ca00c418bc0fb05b302cc10a42d3982a14a4611421590fe031a018c0c52221008e13280310b3a09940188003042a1c14384870d09ea13e4063873f10fa223416d801d004623748f28497018a272420a8533139908561328031042a43f2161cff10585085618b82650062000c36c872f04ba43844a582d3083e105433c82d9042a1484291860121110c5e13280310006098c1c1872f10fa05d404c85890e0e0b6c24281db062d05d60628415078205d41f7cebf1e060fbc699403184ca000c01886d7206640bc39f826309f200ec26990791fa249c2269c6010eea104c00180c5135615dc26985d9200d134e049856300ba149212fca6b0fae29d2026d01d0e1e1a1c28c403184ca000c88881df018a097c018825d007649c402b8fd109b500c62698263009a1cbc077803089b70e8404942db9fe20b6a169c2d30b2a031212fc26509a60b4c12f84db0cf1167636b83a704c1165620f867904bd162605e803b0736097a132c30104c90cc67aa8fb285b33acc7488f2d1b561fac79041818b560602132c0030e6621f4398826506620bfc16c91108663000c399887d0e620bfc198911104cb0e8c3ba826525a61e7c48e82c88aef1dd42d285af023e1aac05d8f948a2b3224657828d0001136e0e381b889a73a9c75f82cf1e0511de07d84768903037c4b6447780c2071c8f243bd9cfa34cc77d83bd223d068e6998d931dde3bec77f879303450ef677d84a91dfd0ed62bb8d3281a305d40688d3287034094269823486d336bc1488d8c85b73bac3e442cb80ea340a068c0d11df9088e1de8e2882d312a411180a080ab19ac02a879305b62c320acc2c11f4e0f9a062c5890b3902ee4e087d71399018e049826480a7136c65f40319d663b5c1678f2c8007031417f80030176031c05780b5018a00c4395872d139e014c0318241046e08fc14185e700e6077c39080eb05ae0562031c05300060314018872d0cf6273c39580bb018e018c100871d049a131c0b484f308ea3e542ca40739f962d7a031c053018a))) (q (q (ReplayFast.packedGroup 6 0x1c840978897140503062058189019203045c241f38312116489241e18fa629320e7c61d08f104be39085071f5103e62cf81851f0234d2060d03b22c102ce7f283f9018e186c0f981a90c6e16d47b389171fde3dd41f883f907ea2da40e78615016603046148c25182e2bdc13b8a9481831c040d490710a4e245c30d8fef1eea0fc41fa83df01820fa45458a81151e1d6423381e081831c040d490710a4e186c7b389171fde3dd41f883f516d20b6c09780c105aa0922060c0c1125e2cea059c6150c363d9c48b8fef1eea2da407c81b70c4e1f5405982d707d20b4454440f98c2a186c7f78f750faa186c31b85b51ece245c5b482d9130a2d1455c8b4f01f21f7216cc61b0c6e169416c42db8c3606a431b85a51eea0fe40e782d98ee23d920f0c7a509a2078216bc2eb05ae2bac2cc8b0485af07d440080e31176352c84c8c0881672a7c0598c1685ab1f54380833d23723082097c61515162fcc57687a5025d0b465548a4d0ace06243d291fd1a95092656f8af104922bca11fd0d506f507ce0e781a907ea0fe41f8907103e6158430d8f671eb608fc54682d5181d08fe3ea82d1154507ce30d8f6707ea073c0f9823f16961f5459b41f38c3618dc2d28f671eb60fc41fc83f516d2073c48b847f07be07cc5468c0f15de001c5fa8b37183e01d4800800f014e1d645ee8bbb06fa09ac69083351a5d07ce30d8f6716d20b5c0f980c70faa2a8c5a58b0305d640040ba8bea83e73d6c5b48a971682031c57c81f318610b5e5b48c07165e2a0c5718b7903e70dfc0f942d596d20b445778c1f067a3dd460c42d185a21f54603849f17990b463b480068587423c4958798857f1344243852911b222cc2734211805e084205dc5b901750aee065906910024a52152c8bb23b1078630a81e109cd04be5f98c11025e2cd2067c625019d092626888668487077411fd2e30b4a3d9407f85de83f71b6448c41f580ea481a0f9c2eb25c607cc2d28807159e22641fd843c83e7177c97181dd0a4e16947b280bf01e506ce24385c50c4e05443b781b32095033e24380ce839f06a455f41c9882e0b220e1c14b080a18aa0c7c5550bbd05d61bc814f07fa163a039c9511285015e60f81bd184900d63098072801f003c00f9018801f406401a800f003a015c15341358192359a097c189074904560c48bf282030fe400340fba26e35e207ccb4500ea2952075c76f207d03963ea8a4c814b06343d58423011a073c05281d08177184429e40b3968a300c6188599186901ce30a847e8083186c0ee89310c6900e654a8c170a6e307a011c0491a19000e00180410e4e00e4011806106020be48f284af046a192435480658e661c9c16b927909661c3a020c02300720184101804100e60924122806501f200ec04c850b0cf24b1c7e88721005641e40c781d7026a07ca039c041004600e40308203000602ec039809923ca40f49638721202612bc15282350e7e192432986a721961c3c7fa8477039217dc05b9135036901ce05d8073004600e403080b2817701cc01c8023000602ec18b87fb0e16272c0fd40bb81fe03ec22b8247072241ec39f40b3a3ca0e6c20d91f080e7008c01c8061000608f4022807307de3ee481e40738132018407f80fb0e7e41ec800872101c90106011803900c21b5c020823b048a0e0405985d901f205e2020c3a30dae00e40018269017601cc020873e80e702ec23486d704d2008c01c806101660cb41c0807300061b9483d826523ba479431082b506862e4a05dc6d708d2000c96980390046080c07f85830e7d02ce31981f4810b0b4420f4073804600e41d38065889e11dc22b4041808a0fba01cc02300ca090401c8073008244442408ac3000501060118065049200e439f82450476016c02080030852115c56184f9090246d48d181831302194c34a85630e1e126c25d828b020206941778dd91dfe0fb473e407380ca008c122823b049201043ba81f8807301940118245047609240208003091e1c9401c80b303be444439081491586136c048808500e63bf2059c02300ca092411d8245236a123a039ced7057636aa01cc02300ca092411d8245008200e2033c64902e9019602080230406000c0328243047e02ec4d5807305f21ccc17f911103be019c2098ac3079a267c3c981152276070c1e684c7016612a43368c1680e702ec4d5802300ca08fc11b82430082080c001878525a63f2c17c873305fe01cc026903320a2194c30284170b4a1c3c0e684df075206941618ddd05a203ac03386b9120620d44288e97025e3a3a075ca9d0fae2a2a05dc0650e4e000a033cdad1a8a03ac79440658082008c0018ac300ce1204032841522220344936872f09f20e6c13482b304ca44ec256406580062b0c03384811356010401182030eea40cc9678a030826180437387a70d8a1cfc27c826504d20e9c1cb825f084e088c0e280650b421764004835880cf000c561804100461a9415f87230e4a03440ef8415076a02ec16a8391046a019c1d484c722ae12a454e87d3153d0b5639186e50406113c22b82690f8a1a2c13289c509ea0b4a15fc0230d4a000c37282030e4a0afc4ca42d38ae20c4205dc0bb1dfd0b0e7908d4302d23ca2132c68b05661c3a0fcd07f10e205e20e1c689008e0eac198870e8347034c61241758ca61c3a020c3010081045626f84fd02d2) (ReplayFast.packedGroup 6 0x1b420abc77507461b5c01188710029008e47c87750746008c81586d7242e1d9482885430f8a07220a4c7d7000d03667668dd301b239ba08fc38f0efa0ca4815403d86f20f1a011c6d7023d001e1fa802307f2001c817803c825716dc8874101840e08141ee89de81ab43541b5407389aa0922011c3f5004601cc06a8101023f0e2c3c0902b10e20054828875f0eca036c0a4410181aa01cc011838b05521df206ac03d020101ce05380b301aa1b5c011813b014e02cc01e8a0d15ee283c5fe80070c1e3bac36c8bc300e6480460b8b3f0e42065c297871a80470fd401180a7016630ac5038a0b07461dd408f87990f3e1d7c3b2812b029327140e49032825702cc01180a718560e8c08f9061182a1dd43cf8799067e1d943af87571f962bd41e18c270b7a184c2b38be3029e282c50383df20e62fec5e087a508120fe4063826b138a1f6c819836b12a60b244a087a90d2a3e3c7c581490df21c3c3e08fa9126a24f4611888311aa2c5c1db857d06aa04ac73788511d99052639c830104822a4c03a8d2d1a561bfc359411f8166008c05380d58dae30aa011c3f501460e8c3ba802301aa1b5c815887120a21d7c3b28015138a280c81989e10391035601180a307460f0c3ba907317f22b7c4ef89e10c161b5c815887120ca1d7c3b2834106520cfc5f989c5032a254c164823301aa0b8c1808a810a7601d448a90588047028c1d18775075a008c815875f0eca1b5c4388015138a109c3e7402387f2031c05183a30eea0f7c011897712ea1b5c8158871156241947e5875f0eca0d04194833f15da2b341fd89c5032a09ac4a982c9043a08cc06a82e30602290429d822115de3ea457880cd05be216c42f88850fe22e142f690e880470fe405183a30eea40ac3af876506820ca419f81950dae21c400a89c50046018e00f8657002e1d1411a8062804740cc3d4860106d61b5c3ba8871002a41440638953059208cc06a83010482008c399870f0e3e02bc05c81a9207a0a9a011c77510e2008c13581a90f15008e059825f177201d40d4802281ab005469d817880e7258403984af0fc20522053c785014700f4187408b87f20fc45bf40578c1a1fba01ec0b3007a015c1f8898701aa022c0d180d507e206a402b803d07ea02cc145897d02ae029c09e87d71342363c1d0918b171a168405140d98ce2396a051d1111292383c39987271c361f247b880a281ab035402b83f1034606a401e828b07ea02cc3eb9111039e268417283011c1d03560d181a920020fc402b803d07ea0a2c05983df0fae077c0e78bf116160bac4d083ff00920de421e889510aa0a8202bc1a3007a0fd45068a0f00ae03640ab80d5016a0d2c2878c1f017e3094380811e81b302cc1fa803d18562bdc2e181a303520fc45fe805717860a2c0e780d9016a30940fa888a823f02cc44584d1185614ac1f88bfd0f4a183c1ef8c17109222f445a882f09ce047c3e041f589a214ac135894703fe386c476855f0e661c9445d8c171c1e427c3ce4057851600f41fa81a300ae0fc41a5849d017e06a405981f51855088613587010542214c42c888311722e142f68a8483eb0a2c54a8bc30da62ff413589470a121ccc6c78e1b0a76305a02bc0b307ea00f46158a9515ee0fc45fe81a3031a283c50681a90516015c3108bc3039e09ac36982d7128e383c61287330a66386a0d1c2210fae0fd41f8803d17fa1e9459f82210c1e188c0d483df03ea2a540d18be508161ddc1358bc283471e940c4828b1786128c13581f3081a2e1463a8af7110e22242f88fff0792133c2d090b724be068a0fac3f5007a07d2110c0b3007a2d5405983f5007a0fc46068c2b08021e940d4828b07be08845f889a10eed08860598c0d18560a2c4d08bd309460b9424f8e0f0602077a02bc3f1007a0fd45fe87a5016630ac1ef888b0a724a2c47788b5105e13ac02b8221023f119408f875711fe30a20fac49f1785015e615888b00ae14e444d84cf1509073e86a80a70b620f520a9c42524a2250a01ec3f501664b1c0e7808b0fa61f540598af501ce0fc45fd8a07140a282414583df03ea2cf436480d917c613345e08c2304d6054c613803d016a30720a9c0d703b20fc40a38d3b225a06541908e12807b1854204814f0ede1e942b38759007a19141108935127a21cc4c8822d02a6062c19b848c83eb02cc57a81f31781073e05983f503be1f4c3ea83f117f60a2c0e781f504ee2cf40eb81570696029c05f8bc1128e09ac3698e230a120cd439884b084ef02cc3ea87d304ed088638086150f8107d63ab8759231a309a0e7c0b307ea077c3e987d507e22fec50392c705162bd4168818d03ea30743108bc10da60b5c61180cd039e309c3098220839f02cc50381471376073c60a894300ea03d45f188050919088614587d501661f4c5e086d315ea28141ef82d517c6133411042d785161c84097881d1f5248b424e82b5092a1e9c49c89468443053c3ac8645025610243b7856704d6172431282d710aa221435d82a1076e15e437f86fd06120b6447084890442203443c80ea85b3053c3b7835685af0334312880310b61fb4079850505c10b560d4900083eb02cc1f88bfb0f4a0a2c1ef87010c2a2f0413586d30542216442b8809127607d43e08c150eae1d641e88c2685a31f543e983f50166077c1f88bfb167a09de24f8bc08493)) (q (ReplayFast.packedGroup 6 0x129469f405d8e460172231c5350a562a62230c0612155019689c853900c9117e526899d1371116644d8601133911063b9869d06b910f6335851088070d0c196819485ef3afc0d48e0e8517100c5ae409585160252179c28b05e5035614582f6818f035406342df85160b7a124c28b049105f6145817c81f703ec06344398d06031a038c071018d019e145806681130a2c044421b8436031a045c28b0115054e0a980c6811b0a2c04640f9851603e211fc28b047d0dee145837a883f0a2c89d42c585160b1210fc21f018d106e38a80c68207040c06344178516260a0cec28b03391056145912c8017002c0634411851618ea137c28b04dd0fce14583f2880b0a2c251440385164662200c28b1f010ffe145849c87fb0a2c3a743f9851648ba1fbc28b21190fd61458d2487e30a2c31e43ef8516472a1f6c28b21a90fae14589b487bf0a2c80e431585160c521eec28b1f190f561458f6285670acc06342ad855a031a155c2ab018d02de05b80c684ff09fc063428185160a021e8c707018d0f36145870e850f0a2c143428585160a121e4c70b018d06161458184878f0f9415443c183b207021dec001077a0a3c1468c88877b32bc1498c8687730f8c57541b1836213ba109c2131caa37ac14d8e28802f005c81640d5802e035215dc0170575008e00b802282a7005c0a9405d802e0172026c01700990ede00b83c0876b005c20b43b1802e432a153c017054d0eae00b89528753005c4ca43a7802e2442081c01702050e5e00b8f908727005c49c4391802e250a1c6c0170a85002e00b800a8107005c0414383802e248a1c0c01725bd0dfe00b895e83a7005c0e94375802e4a5a1b5c0170ce50d6600b890486af005c3654355802e43220afc01702bd0d3e00b8eea869b005c89f419b802e066a1a4c0170d8d0d1e00b8ab0868b005c47c4341802e419219bc01718ad0cd600b84108663005c7f84329802e3e52192c0171ea90c8600b87ae862f005c7b0430f802e199a015c01700550c361f182a884e709cc74f82931dcd09ce14f82971ced017e00b85ab00be066c7bc802a837332c481c8c6a82c3001c4f74129800e3b62091c7810406081c212816106e902f63d59132808303f40898040815b02b4063402981961d548ea402582964a8c091882b0876409a00fc61b016607745c94017901e007c96380710052005c2318461004a497c7d480bc81b70fec139858c803f1d140dc831702520c341878a0b0642286c06d8017003e024c01486610cca193c4ce89c50f5626ac96789ed056a0f8400382ca861f0c3c01441b9825200a418789648253183c31480db003e0c8418b830d0cc2199432b864f0eb6271429389ab259e02fc22083fb056a04a482c88ed11ee038c40592a30fae26344fc90011e86206411a81b8864300a422f898a862f036c186897700522564187c61b0a950c360388017004a0c3405e42a185421742186c62108be0c347a58028861b01c4014865d08c2193c7d4870e85fb10e400142fb8526385a06dc82101b50be67608ea9059a365217bcec50c3e15b40c987ab107e079c13742f38f56064c1d8899b07b50bc630f800722fd0bbe81590e505c3065c2c142df81660774211808c80e7151c039413f827e461216bc2971af50a8681b828f0f1509268968e828427084c14c829f1c65084e6f2829d1be905f67828e99225a224a038c07105f60e6c1fb838482c7236c6c541239efe4a8a06ac0b702c501c61fb807107360a82038c07109060e6c82980d507ee0e6c17b91df0426048c0d281ce8247006c00980930d8503561fb839b03d2177409e916b055a0352038c39b07ee01c417082fd02fa051c1098149039e006c00981230d860b7c049407187360fdc17b821323be0b5c12491a3034a01c2170c1e907ee477a16fc56d0db21734130861721550a26249828885b7021c8e642d787d60b5a168c2d116620b445da840f17ad0b5e1cd927a85ab02cc22842d185a22cac2068bac85a3102c2b742c9819606ca15dcff120dd0aa6003800285430bf48da4277954a3d4c4224157840e08040ab425f8372355a124c6550d6e07d2120c549098d054e0b0813b0f02054c10dc00701f7192c10d870b22b5015e29c8056811b023407d8b5c844314b415d41f9877213320fac00721b9073e003919081d70df407541c98cd644020d1c0070ea1060e003834c82ff001c1a44175800e0d3a0abc007068d05260038344801313f4004411f800e469206cd2370d5d03561c6817e80e3001c03840a7800e47ea051c0072301022e2518427047d019629a8a8a80c714cc60c400781460524003842900c60fc403280b307e227b44f588f915d2047c5eb8379029e2ed4201808b05ca1dd41ef83a320561b5c0cb887120ca1d7c1a08329180227140ca8953059208cc69d858f150d022e059808a80c7028c003842900c60eb4032d02f01b6055a031c0b3000e0524051811f075a0fe406a902f0eea029c1d1902b0dae065c43890511f961d7c1a08329067e005403189c50a86254c2d282c9032a1a541198d3b01b22b4456482e503523d94135894700ca383a06cc77510e21b5c1d680d50166031c0d180d9175a29f45f3826b00ea05d40e3800f19f505d65d6818317da033467382411b11036605983df06f203641358a7502ea2f1a0d1c6d705c607e20cbc3a30eca) (ReplayFast.packedGroup 6 0x3d1c0f18382814f04f405341178b56169c2b9811685b30b6428142d79b020e5414f82d685070a0c1e58297053e39d21e5cee505263a721dbcd11052e346216bc2d71b010ed640b8070803f057c00f43b186f608fc3e583eb0b52178a13ac3fd104e0b7207cc071016607c430d827501f21142151cea1052e0a7c73d427384e60a8a07cc0cf079603e21c8c1f10166458a1b9ca531e161e3478842dd87fa100416e828086b3001c8b143558042004c4b7430993123be2183c2991ce50b6616c829705263a6a16cce73053e3b82165c0a9215215fa067c1b500860fba01fc99d0c021c844e1851d007e033a164c43700050afe33184ba841b080c25640fb8f8603ea0e1c7c3087106ce29882c8835b48544dc418fa1c615fa0c5c123072104fe30f813e82e3189415f415d84060ed2081c7c30205036600380d880470bbc01140cf876e0ec2052c0d300db1eb4951403993622aa452a80d314ed00d632882010cbe0f341b9400f801e01b43ea8038801f00340ee861b15ce2b1403680391ece077448b861b1fee18dc2d28f65017e029400786390a4e16d42d1801f024e02cc01a80cf18622a7c61a84d102ba200c07982e91791057645a86bb09da2c5437c87570f7e1592067c0cf1546237c55440cf819e2c0c16583e120e6301a067c57b119a22ec4248b0500ea1f8a052c3e9161230dc23f89af188d01b630d800d016601c43cb83f28073186c0ee8f6700da00e448b8c288073186c0ee8f67001a01b460f861515ce305c01c801f024e15ec23388d3116e13a45628c2480db007c093818f035a400c466856715ce00340368c0f1eea2da496c8c1915de033c5ee406d95ce063c0d6875900da02948ae846715ce003400f8043031e06b42ba847d03ba02cc7ba8b6902ba003c3dd8d40814b3dd4608406d803e049c0d690030d76249c46b87f3119a21cc3ac86130b76159c57381dd0c36003429689bd09a242544fb89f313ea2c4423580a516d24b640af86fb17e62bb45ed83fb0f4a0df40a7876f06b642f44c8817108820c24183818b00d906b60ee8917003e049c573800d08fe304c7ba8b6925b217146108bbf15e62f844bd807506fa053c8e388be831f186c0ee8f67152a2b9c545818f122e0fa20c7c00d151a26f47ba8a8e82bb304403a8af08173000401ec03d051e0a5c65a403d995e0a44667400d801a1f547ba85550866063c006815d103626c407080b30c323fbc3f480b907ca13346d58d8d007a2f3c2988bc8807b0bac13581ad186a2d14601813b007a2fa20d6c53118122d3c09d81c317dd057655f81dd017200342198f7510361fa40ae82e3036629dc5548a5503e60f94544813b007a29fa0aec5551fb2168c55f86191fde41143f4859f10360b643e48719033a10147df80b3103618647ec8555208a00342148abf1fde1fa416c859f0b461f2438c819d080a02bc0ae820d035a0d620aec5a30b3e0cb417982170672485c0ae8354835b0dac0d6440590362afc2aa9045041a02cc7ec859f0afe067c284420d840e19441008663034a083216cc6010f4e1404384876b0a0e081c10081a5030502e600684331fb2175c40d80e5017206ce3ea800c82c72adc90a8ab2817300342198fd90bae155430c8fef1eea206c0598b0515fe14c42ef87e915720f9406580e11b5500362198fd90bae168c40d800d01722bdc5268071085607945758ab9093e2b4a05cc00d08663f642d1881b01722a54038842b03ca2a2452a81f314ed02e600686191fde206c49b8c171eea30942988fd90b4615542ef8b3f0196208c4008fb0801b00342198fd90bae155430c8fef1eea24dc2ef8a4115e22bb43f48ab5019614c40d98493093e2b32006c4330aaa411430c8fef1eea02cc00689370bbe1fa459a8a5116762ce42b384eb134a14c46d582d907c61222006cabf03e200342aa86191fde411455f8fd908663dd420285050b4a168440d80af0172067c0d28163040e1944136c663041b1dac0c141638ede0df40a581b701c22694277840f254620ac40f8877091a0d6c075806b060a0874092811780d200aa006c5550c323fbc8228abf036e3f6421987e91eea1014282837d0b4a16842cf84df04023eac05784d70172067c0d28163046e093c4d1824b049a03844d284ef00d2191c6758d8b1b46360c6d08d5d005600bc25581fd04da014422d866f08da045c0064163840206dc284873d0e820834129823d01c226940b184ee8a131c2427f8507871a0d3c3e2873e880b3f642eb8433103618647f784050fd114165ed8bdf067a29e2202c1b71eea02cc202813b01c2269426d8d8d09de09ac5fb8a81067a2fca277cbbd14d60cf45dc41098212084a275cf7501c112b691084ac89b70f941f18bf717fa2cb45408bf3067a2b7a14dc29b190e322c14e8c8885370a6c14c829f19690a6e667829b195d134e28b8001199e0a5464444a3992632543df8c90856317f42fd84a30562332a266c09d058a167c7ec44bb866e1a6209ac2e9026912e60a18137005512c625c84bb0962344a25dc29b053a345225ccd391a320a646a344b1853e34ca256c09900c200aa0cdc19b07b5128e66e86068303167c0c0408d8846023224ecbfd0fa62fea24ac5130ddd124e56b813b15bd1226594813b1659120607188ed105a23040ff859320d511e64638bc488ef0cc4501446f8952)))) (q (q (q (ReplayFast.packedGroup 6 0x1e620c7c1ab082106061f1849c82e3180438f832882d30f9408b842882cb081c1364145801a000a098c0070591045e96181118a764a4a082c00704e503fe68a81a919ed03b61b980b3052e0f3430440e5809a07c427c90708173058c02440b381663c643c68f1681671e4c3c78f3a814307c416a40839b2e1eec6c9407f831e1bc4372857e80fb043c2ae40278eea17540598f7516d2186c97190491ece3fbc03e801d0cb2009c24c807f0e5a1cd481987cf20a216cc1b0816480ff08141008027003a1dd42bf81a51fea047c2d9838f02c901f603f85d510964124971807d06fe4b5c3b28427071901fe05987ab22661dd4872871d0e320cdc15f833525ad01f61c783408093012403f807d148101fe03f80490fae4b94525407f809229340728a4103ca1f4c525407d928a074a029c00716ba108c04680b703c5012602480711482014c30d8a37147600347ba8fef148a291c0d68a43109201fc4628189106228fc270807c80a7012403885571481012651d804905ca29041c88a4b03c20e44241830d147d012602980831482028442580488143020c5208a371476028421f8449017228fc11f90d08173292c24181e08143020c520800307c628fc0c987ab236e10644e783d88107001c1f2800307ca28dc0038f75001a1f540d680e1148a293438090490e6636ba029ca371476014c51f840d04d60f8c0418a41000e1f5c77c8ebf195e292c30d8274810728fc1f1806f87220aa2029c05300de290203ec13b147901be2418049949a1f4c02440538f5628dc00383e501ca1e14001903320923ff422f8d9280930e44525403d8b72159c30a8b1702e223344554001849a00f40d4824b041200f4156824f008a08042fe85a9034a01240298297000208dc04e89cf022e04143e84053807a0694127807d00de092c2b680051f5633546608cdd18b231bc254816b15f90126037824b0ada00147d58cc518aa014c66584a915f900f6156807d010606bc1a1832b007a03b405c80488107001c07f406f80de01f62fe84bc80df01bc19580070ada00147d5806f065a09ec2fe807d0b520ab414b8001139e02e41e287d080fb01bc2b680051f560cac19682ec80df08042ff85fd0be60114037803d049a001c1ed83d7046e02740a28116807b0ab41278045049608042ff85fd0ae6169c2d581af06860f6c1eb8237013a273c015824d00d203f4044810509be0284640856d000a3eac041807d007902862f985ff056101f603e81110952028445289090392338c3c88cc28223314c3c88c5a80fb05a403e4083997e33146658cd318aa1e440b4406f855a02e40008083035e0d0c0768297035e01ba076cccf0f6e3382041c0b90002093c125856d000a3eac126818101da33546608c6f197a0bb466e8c59067e12a40b5808307662b82076c2ad000e0a5c04140b9855a01141008237013a0ffc12681168107093c125856d000a3eac2d485ab197e331465d8ccb049a08dc2f08c5500a60dc464884a906a62b6201bc45b006e056422e889c800b1b64002804b0ada24a410085730b3e02bc27b82db00550016002820a80fb01f462d406f834a31f201ec7bf19ad00162d3859f01da001421b85a70b3e1b6426484c3034a043494f806e800b001c21b85ff0bfa169c2d485ab0b3e00141968339007a04442648f57041604c4041824f00020f6c05c8cad195608f436d804d08420ecc1b88aeb03322b7a098c1110b3e169c264803d000e093c6574111800a0cb401e8111049a32ac0038caf06721a3c10085ff0b4e16a42d5859f04aa08ec2618c8f06e23ccc3928cb70d560abc18b800107660b3c5d34111800e082c1268083017100f6002832d000e0b8c0888083000204c401e820a82e702b40154131840218bc0fe82b3051e095411d8c6d198a332c65d8c63192200dc22d8119012e0bd41f341118106167c2d384c509920b8c003820b0e5e02e207fc5ff0be606d2002c0ff000a020c0008cb9000e334c14782b3044e08042d3859f08d603fc0028cd70106000465c800719a60a3c1598ce10cea31c401b849b040218bc632836f109e228423684e519b6130411d843881ff169c2cf80ed849e09342644005810610dc24d80ed037231ac6588173006e227445188a71f6a20543ff8111000a039c215808f01fe31448898c60800b31ac0008045011231840998131000a04646558323195a108412a823b1966323c34e82cd045104460038caf05661efc65a40ed8106000400380ed08de3312076c007093611c4636827b02e622747d180ed0856044463e40ed800e08042b685a70b3e0fa422084c5198e18bc0768c62888315b41f48083000e10dc22080b905d60b9c0268bbe8883000400382010b4e167c1598227199e0dbc2208c630c5e1322238c083000211be147820a8107001c21b82010bfe15cc2d385f30b3e4a7c0da808312b911ae26484c508831ca435f91308873335c670867518ca17fc2f984a308e20ac221bc5530857169c2cf84c504aa130a1c4c007110101361cd804d04ca1ba437386e507120d62026c071012a01340038175034a46c48d981f4879b1e3c774404d8d0e01c41e6804d23b615b437386e906220d62026c6e50cbe01c4033804c88530f8c5404405879a187c7d943f3990231cc14f8c7c87d7356c6a282971a550f2e255846f1e250e560248e4a83c7) (ReplayFast.packedGroup 6 0xd8e003807125020d8c40b8369800e15fc038844703b60b4416c4363800e01c41dd825906c30f7420084cb06560a2a1afc00707690d1e75e829d1d9d0cde3588d688627001c728430d800e13e42bf40838722020a184c7a713650c1e8df874b0e92485a041c61b1fde2da4024800f001a3dd40138083151a2a3c5288a8b067e29ac036840d081e2a0409d8a788107009c7ba861b1fde2da4007800d0faa020a176c00706123a9a164c0070afe01fc3fc42a38ed639148a4428b8616476a06fc30b0ed500e60038003004b186c7f78b69001e3dd40138391001a009401c80df152a2bdc59f8c25182e032c03a876704b630a206fc3911eea003c5b4861b1fde00940378027001a00e43da80df151e2a2c14588bf134a2122145c00d0f42211412d83e881bf0e447ba800f16d2186c7f7802500de009c00680390f6a037c55a8af115da426445e86bb108a096c57940df87223dd40078b690c363fbc012806f004e003401c87010f6a037c0038c1101c226946d980b7127e36a4233825b1841037e037800f1eea2da41c8861b1fde009c012800d00721c043da87b90f62037c59a8075000e0e4459a806f16d2009c01c870101c226946d98767016e2cec49f917881bf001c0068391004e3dd40078b690c363fbc01c84d10a5a052c19e80cb074a061c0c48bf30f5603845dc901518c61f0c8508d930f8e0db406f403998322a3460f8b37181e0cf457740258faa009430d8fef16d2003c7ba8027001a001c03780e10072020c1458ced059201d456982a316050b260038bc918620a8e174870105450a2e003828b1b261ce421d825d1b390a2e1ef87c2810700e404140258c363fbc5b4800f1eea009c00680e10faa00e4012808380922a7c5518a5515520a2c53b4025800e1c440128ad3160a2bfc174853101061cb46d54025804a2d145e48c31186a052c268852d0a1a3eb494e40258b8e01d41648c3f179e2d3c29b840700490b264d68fa485471f0c6c9428b880e01b2037c00705160aa4007806f004e3dd407082a280df001c14582a9001e01bc7ba80e1134a36ba151c3371b5d0a8627b8089808e022203bc2cf221a211c3fe86e300a201ec03b853106250a6601d86d901250a2e003828b03de000a146c007208a000a145c0071ca90a1e0038fe5000509ce003828a8493001c3d583b0847f001c73f828f060d08560038b5d0ca208fc0d18345042908fe003857f077a1eac0c9867f218a07841c44215800e2d742bf86890d0e23fc0d183a1014d068e0fb838882fb001c1b48d9282bf1e9c11f803504e60e4c003823f006a0e34345868702be3f940be8e7f000e000c2168197030105f60038003051e0a643db8e7a82bf001c11f8035071a1a2c33f82490d0e17dc0cb841f02be007c5b48fef1eea43e426d817d0f1a00e46c98d8d051a35f20afc007047e00d41c6868b06aa19fc3438197000644440ef82e71cfe10b444582150e4a474c3e7858d02be068a10ac007111a1cfc3908214806b001c01a800d000649fc076c3e5059102ce00380ed01661e4c14b860884ab026425c410b800e0a82084c00702160c6412a810883d71bcc8ed81b102e9060e0c181750ea607aa12cc00704b215fc04e829b0619096612c809d07aa0ff420a89cf08260dec0d883c50305096600382a305da149c83881a502ea0a1c007902b06a6149c006841f23ca096439b89cf1eea0d7a176c007001a186c7f7825b2106107c0078287205647941a3847f05da0a0c2a6835e85db001c04e83ef030a010c13d87bb05d90d1e006861b050e107c007902b0e020d1c2a690f906a61cb41af809d082606121afc007067e0b5a1a9c0070c3615fc14d8228868f001c30d828319b208a219fc9a5066f1f5401c42818502132c0108a90850f001c19b809d05fe0a6c14382c507dd0a1e00382ff05360cdc021818302ea001c04e8013050e08242294337800e0e44151c0030f6e001c151432b8bf217fc0c982dc8427001c1094317800e205a143c35f078a0c7c32d8286861b06140d582128527359c1498d6485eb0a24463841285df13c424a42bb8de20aea172c4f7008e0fba16dc733208909ce1c9804c832f001c967827316da065c16d87c300fd0b6e10082270719065e13982db032e0e34347902a85b709cc1008007032d0b561f1831884e7402c96786ed0e4e09ca166c70907190ade38e800a832f4b3c5b683ed004e000c5b682d9085a0adc164819707190b261f189de856f0e7c22881a5023e0d1a159c20500690ac64089264855f316414e8c54855b0a7414b8dd0853f375c1478dda85270adc6b141e7842a307208ec1e7023909de0ca801684e70e8c36b871d0c820ea2136cef31dea12a4698423b8faa0d8a114c09d030908261ea83fd0621041e08382b483d70e2c18f41e5840208142bf41a38306068c18f4191952606440ef8a8d0c1e29e44aa858b068a0fa4024814f03d6079454541eb931e09da0f2c955068a01243ba8a8d0a32176436a845910e21d7c3b28ac1151e0ddc4e2852b07560efc035849083230aa40c8895503a20bbc54041d187c61fa20b7c48109c1047654a81eb02dd017e02f811d1fc1017e3d584231fc2017c0e84145800e05120f1c045011107860d58fb309fe190a0e4c5f5076e0a7c1498d2c835f30640658b36835b303c2968c1083530f946124199866e)) (q (ReplayFast.packedGroup 6 0x300a029c0831eea07b4013800d002e16643ea8c308087005c13d800d0086005c7ba80271fca04ec16f81ed010607c400b87d518624adc1104043802e09ec02980270085014e3ea801680870c64041800d0086005c5a28c311eea04ec0f689b117924adc29682e920d2480a021c423002e0fc400f827a808302d402082b30631008e20390ba802f0004054827511e600040298111004627d40c681b50086017c5f98bb9002e303c3f480af07c609ac1c183fe802f0004011818d0222014c0da8127015209d44fa858b026e304c00b8065131e2dd2029c00100460444054827513ea187c310812b181e04540f6826303fe23b445d805317e605e43888b6f17720aa406683e306322a2a0bcc001015209d43e98279182d045600080a904ea17dc3e9899d182d04460008111182e02a43e982748223000405482750046075c57681d915162ee4307811503da0444066905911ee202c36b83a301e60b8c1738178822b000405489f5004607640eb8721133a4b3c1c08601056a14942d0904e80470004054827513ea1f4c0118c168153009c0008f7503da0a1459a8fe51516032c00681ad16d22bb460784d1029627d430a8115202a1dec3bf80a9161e0e9445987b3150a002c01240a980022da45768c17001a303c1428b3502963dd40f684d11fca2a2c06581ad0c2a045480a878117b60df43b685a90c36061c0c4860717e60fb405482ad07f60c14583411580023dd40f6800d181e0a1459a8b6915da1e8c3d5811507490a16121800e82f3082c0bc4227844e1a4a13dc7d704eb000413a866d182909d613a8c0104f636e45a1427b800228640db802284eb00040678c1482e702dc0b941f18faa2d143eb8027168507b60008c1103da1f5461a41ed83da009c61941ed80021f5c60841eba20a118c882891e83cf0c4416984a7077d025604a8687080a46fa031c00103ce14e403141758002008a07cd0e505c21462072c3c70631033e1f082a8817f05ac17f81a5071d02861c7840102320cb41b6407987260b4c02780bf00f2088c0d2838f08020d9c19c81d2810b052c7f5407192d2108c15d83f8809b0bf417c4003884e000600081ed06b100061c88003000201c420c83151e9900060268085000201c41c9844b062d021604280a1000610642064085814201c4042809d07aa05d2042c07100020134050828507fa02144d180cf0be6187c0f540cf800201340508003050a111c0c9807104f6033a050c1f1009a00041af80f9009a000430c80e5014201c422382750b3e18da072c07116b20a6c13a404d81ca013413dc0030c4209ea0bad141034a000c0c9836f00022d64042807102ea268c1fe828a850b0274038829b041210c213dc07108320fd2059c0b306e5000600083910832000a124c3e704920a7a000c27b040201c41ce83a7013a064c310839b050a00045ac43a7881a09ea1cec07104f601141f7840c8003192c329865b00020e9a13dc39d000506e60dc829d04f502162418002800f001c04242af800e0aba159c0070565079600381e480ff001c03f429b800e0a6a1f9c00707e5107600384d287d7001c1f541c9800e0722165c0070595034600380d0882f001c2584283800e0a0a067c007019d066e003819a877b001c1de42fd800e0bf205ec00701790bce00382f281ab001c06a413f800e04fa206c00723c103ee00380fa86e7001c1b9408d800e0232111c00704451006003919684f7001c13d43ff800e105a062c00701890fe60038b5c87ef001c79b43f5800e0fda1f8c007249d0fb6003863085af001c16b43e7800e40121efc0071ef90f760038cca87b7001c75a43d9800e36a21ebc0071e0d0f4e0038d40879b001c76a43bf800e3bea1ddc0071d610ee60038cc4876f001c79343b5800e3c0a1d9c0071a910ec60038f308753001c74b439f800e3a3a1c9c0070afd0e3e0038dd8870b001c657437f800e331a1bdc00718f90dc60038c54836b001c0da436f800e0f621b6c0071dd90da60038d4486c7001c77f4361800e3c2a1a3c0071e090cee0038ea68623001c77e430d800e3a42181c0071a350bfe0038e2885b3001c68142d3800e34ca168c0071b590b360038d7c855b001c1ed429f800e0f4a147c0071db90a060038ed68433001c7644211800e3a8a0f4c0071a45076e0038cec83a7001c77741a7800e34f201ac007082a205a001c2ff000e436c00180350b2e1a2c100804d09f213d4382805d0e7e27143e282d2806b000c17f81a703a601c40268389088a00d416641d3800e069c17f80710006013427a84fd077a0c34218844f034a135c188811f0f8a017439f41a780e20fc4001c2ff0005030600380c100de37541488dd882db001c76582911ddd0306156829e8007001c1cd8457089e0e140f280c1000611a43b2828e8007001c00181db03d201c420e87d307c60ee45db8a89034e2ccc2e1816d0282301a0d3c7d317b10586108912106cd030617f800711ba001c9408161040201c41cd83bb08ae07a410c828f0182074c1f6828108020cac1b0841307ea069c0bf41d3800e000c8e7836d06fa074a147d02b0ebe27143a341d3868e0a5c1478ef681832fc45578c0d16aa03045e94161800e4a04038816106c615fc181844b0886096416c833b05a236d41fc81d286c710540384161a50201c41b1841506d205821b6c3e317ad) (ReplayFast.packedGroup 6 0x227c1a4822500ca09bc1df41e7850e010c0b681df035603440f181dd00de06ec07782f7034a03040448005033e126c0f2800708ea09bc0f38f5903d208e43528065061d07a61b1833b04ce10f419c832312020d1c1b68fb51f8e39741358f7a83cf01bc143804302da011406881e303ba06ec07783630cd60bdc044908b076a15a4106833a83bf0b6407782fe83bb0224143804301a2078c3108005013206120b6c2870086034404c806f06220dfc189829103b90226143804301a20264037801701120a440b6837f06260776104828082db01bc14380890522010c068809901de0dc409982c503d1022602180d103ce00e4044416b80de06ec060816b02d9076e7b482a883770b4c14881e8817f02fc0e94191879a129c140416786e20ee425483dc82c307bc154415788660aa20a2c38f06da05840e9413380de105c148929f03d104a617580e7000e04a415483d3001a3dd42ad800f083e005c87c822303b608ac0d7837308ce032c131412981d20bac0738007028a107c1548f750ab62da4007801704b643e403a838107b2119c0eb40f985a603e41b140cf825212a41e640b9855202e400680cf000e0a3423e40cf808e001a05ccb5b055102c62e9907c80ab0aa47f28f7516d2186c0078fef002e0154012800d05b611ea02ac0e1008603f400380b10e661cb403780cf00aa01d405c82d109520f6202ac36900aa076a07ec2a90e623f9401240f989520efa06bc33b076a43ec420881124ca04cc1b6832d0801033e1d983b709520ec2058c303077612a41ed4007898e001c00b40ab98f20dec14e8c80808302ac0208319011a02a415440ab8632023420a80ab01620a9c07e838901560c6404680b1054e03f420a80b5019e099408540cf81ae02ac18c8243011a12e413b80b1054e03f420a818d041e192c329871910da0eac12f832a81070f8c0b440498952005a015c02b042e073a021c3910086020c01380cf0fae2a1a021c3910eea02f40c98a0305c201240b3804301f20bc48b281f680930774024414b832618847a481b481f3020c3eb83910eea009c0678a8712c60aa48c380f914060dac1f287e9066a420c15b82268107020c0ef80270296010c13c82f9032204ec1a28157051601240f987e882970be413d814b0a4e06ec1598027050614ac01f820083771f4c0dd414b82960e420ddc0830505052e1a8829f0732010c13c813b051606242c583e9004e0a0c024814b03760fec1d24351804e0d42021c39d0106010c1a8c35103210e7604187d7073a108c05e801f0749010e1c892e500860a7c3eb8a7c874f0e8c95243a5832e077a0eed02f0721010e80081dd0086077a1cec0cf150d0e6e2438016872b3fb400b43918106077a1c3c3cb1e290e0613d80750339041e5ad801680030004083433f80020cfa184c00106110c1e0008306842b000410a41a38002068a08ec001023906be00081ae822f000408b41a9800206a20c8c00103210606000818081b7000406d410180020402045c001011507e600081f886fb0004445415d800205720efc00103bd0dce000864c86df00042a0435f800216321acc00110dd0cae0009110862f000447a42f980022552174c00114190b7e0008a0683ef00040fb42dd8002306215dc001166d0ad60008c1e8567000454a429f800229e2145c00115010a0e0008a9284f7000454642798002294213ac0011849098e0008c2084b300045de424980022bc2114c00117ed08860008b388403000454741ff80022f7a0f8c001184507b60008bf883af000457941ad8002309a0cec00115dd066e0008af6830f000457a417f80022ff20bdc00117a905e60008bf482d3000456f416580022fea0abc00114d504e60008b3e826f000459e412f80022cea095c0011659047e0008ab4823700045f24115800230aa087c00117c503b618e819a810f1f0c4d440398072021c00682a9032602a201cc0ed010e181401c86890e0a0cc41c34039821e046c3908001010e03b430286030bfe17e4180915301c206840cf811500720b5c1f289a4822b038408a411b821e021c04d84f701da181430185ff0bf20c048a981a1033e046c24b8317022b092c126817b072a02e4496410f8656021a076c0ed09fa0792076c0870c0a180c2ff85f901da1c1438c86f705ba03b43828719010e181430186f70bfe17e41e78827049103b604386050bfe17e407687090d2206741c940ed8002021c302833101da0e343e489c5021e13dc27e874107261b647d592450271043e0c9808681db18142ff85f9033902a600080ec810f02d40548201010e13f427b810f069e1d02087c0a90d22021c27e84f7049e1cdc38e8201065102a604384fd04b21a343a580a90b022e2c2ec876a8153000427e8259010e17f427984f709f6003411482830152161423980af036a0aa43d58169025e1c8429081c7092d02a627e825917161b64043868d0e96413c3b5408789fa13cc27b804709f63dbc05485a70ae615b4088841d021e081404e825900562e2c04390ae821f02a408781118ada00147d5410f89fa0a6c08783f2815313cc47d40658e961d4c0bf405f8ca208040b2405380fe1c8c24740158ca2198c00a8157023e40bc88a400b8f86082c0058392808710940cb4017802e010c142827a8087010c0f880168087005c13d8fe5004e010c00b80530faa))) (q (q (ReplayFast.packedGroup 6 0xbea037c25f0e42038419f829280c300040c387d3033500561c582a9002a018403782d502c901be18c80610552005400080678fa601961f1817e80c3005402fc001006101363ea8c48802b039400082a9002a0f04027832b009a01443e9811b0272138405a80d3090200aa02cc487136d01463e98274809b000415480150782013c08a804d03e1013e1808721218a153c004873d0b5a12cc02e404d821e00041958137081e034c0df80010656043c20781510c4a1dbc15487b70f7a064c3d58377105220ac35d887706b60c14156831907fa0c2c1d084a1035a15e42b38465115216441cd4041821e106c9338186807f0c0439090c5062e153c39e867f02e100761c5801c80570df43eb87d51889007600e8301021a00ac084874080570074086803f0e3a1c6401d830105522b0c0268081002a00ac020404d803a001c1548251058e0c041af8003047e0c6201fc30104ba1cfa01ac001009e0452018c2a90faa1f5c1f08c0c803b0ddc12e825704a209141c583a1006a07dc01f8055033e069401d804300020134209873f09f200740c7809506aa060a00ec4f9033e06ac2098fb303ee00ec05683c900a21524049801d00610146209850b0ac613744b384b5097e0714461404d807e0b1c0cf81a500d60004390850b009a1f140f0856d0ae20ef402f82b6809b1c743908001065600fc163819f055207542d581e10f4e057c15b87e900a210b4026405180020b7c031804e807f06ac3d589690a36108c948403580020aa401a81c1065619e46bb8721067e0a4c56187bb1ae900d601f805505560144000832b0cf20d7c001803505260b04701405580fe1ce2028c03f00020aac4c9805105fa37946fe8e0f0fbe0cac149825f0e42142a028c04300d600041be80490a72013e15487bd0fa6046c7db819a809300ec16f80ad054e142c1ab9078807f03bc01f82c7071100fe0468ac3034500d66b38d770e420cfa016c7d3026d00061d180008057064c3d58319062a085419182ac802b02f40548318800300ac81782a9002a1b5c00083e50fd10006027871d20660d0447882330eea21c43cc876502ba001c80c85a102620bf402480170786065c161802d04da00fc48787c3046e1ccc0008034805b010c00b8563005a07ac096402d870e0f7a00ac6d70eea21c400a402b8eea21c401586d7002900ae36b804f0e3a0d044788233032e0d042d0877502ea1694027871d11e240cc2fb860500a2071c48781a5000e1e643b2818b009221c40158021015a02bc0e7856300ce08dc350402b809e1c7481985f7068216940ba80070c0a1dd4438902f20321e643b2818b11e2010c0cb85a100a2071c4878117034a167c024801705520a240158013080606541d387c3010625bc03a802d09f20722028c1cd036a018412a404f8f321d940cc87190755012605e90e50e3a1dd438c82bf066a0662023c3e302c90106187832101d900de6ad84a71e7100be25584a51a9e0a5c693400f926607c2004ca0300061f3a003c1d900810016002800f0012093c003823704960aa402a855b034e0f5c0248360804b027c177400f800a003c3958005001e00243968006801f00940078009000e0274154861b0ab606140b38016804b03f4002400f805e003c004800500de072414a82a9004a06440588016804b0aa401280338ab6005a012c735019d003e004800501fe0e7c1d4802f004a01bc39a830d064e129c15482cd002e01f4007402580120e7c01780ff000e0414254803280130aa401b8009004900de023803703b6055c23e4037800a044c0b08f87055100be00287330e6202e2004cfcf000a0b6c1544005800a00dc004802f03b6013a017c005006e00bc0044037850e00dc027c04301a20aa4007c099001a3dd4007841f01b900de002872f008604a407c8033802e00be2ad82a8800b0a1c03b80ef000a00bc11e805100b203e400b80370066022494f403780a203bc002802f047a016407c801700ee0a1c04481e28067014417b817d012e0b4c02782870086088c0fe805901de0014017823d034a0304032805105a6013c17b8059077e00cc0778005005e08f407c836300f201ec01b80bf02320c8c1b6406585a60efc019845b06c61fd43fb873b113e02840ac405980a20b4c0778077050e010c15084f705ca088c0be8faf12520af40d2804f093612dc486832d028901460778005005e08f403b8287008604a415084f705ca05f40748132800b03bc143804300de167c2b68571070a0abc002811105d604a400b80ab0d0a069403a85e103ae1b5c15181b8805f05b4085816d01de011403b8287034a06ac0cf8411029a00bc02884f7057a099a028c363067601bc0dd80ef00ee0a1c1df80f90a7e005c06282ed03c61514245402f80de06ec0a6833b00a20bdc060802f01de01dc0f2805904a61a140b58065069a0ed416780d6829b01bc0dd80c1005e03bc03b82870086079414880e9042205f415081e3079a04a426f82530d0a05ac032834d06660a3c1fb814d065a2104158821882db03bc143809d058a4a7a077c393013a0a6c1048212811315441544077850e010c068809902da077c0d58077053606141c94077850e010c0b681df033e06ac0d28089093601bc0f2800503ba06ec06080ef005e0bdc0f38253047a074c0b5833b00a201dc0a28367076a0cb43fb8f59068e) (ReplayFast.packedGroup 6 0x1f0c03289691e9a01cc01683fb005603242264003801e00041958007002a004c01687d305d2008402180c9000604ec3f4811b005605042b585bf0902005c1ab82748007000c009800f000200b400387d305d200840fb8043002a03ec005838d0f8a0d3c0ae821e804300b4000832b000e02d40188051005600fc00ec0d3090242dc03b400b81f6036c1c683590e221c843b180508007003c009802d002a000419580070fd20c6405680b70056010c0648539000604ec23c80fb00de080c1178231115e0e34063832502e60ca462e8d7106ca049490080250361000e0078013002a0c64000832b0006070c02580bd003a0c6c1c683c5063a05cc0378233001500763d58193055a09fc000802d000e1fa401580bd08ee00741988721138a1d841b785b7003619f413a401b8fa6001a009c015000600d4009877d00361e9c3bd80470f91006e00180130efa005401a80010386082c0a48e4503e9004e00a80350002000c1038039084a4a240208121063e006c010801302b60c6410d818d0416028c361861f027e0a24049800b0532173415c40478416014a020c7a70ef61f240018015006a00e42128053002a082a01cc20704360e3200ac00f0002001c154801504e6019a00ac2a90072003c000832b000e005405a802b00620144033803f805a034c003800102761f4c0b7811a806300fc09d804e802b0aa401c8015006100e605e80a88063003c01680070086000419582e701920aa40708d670fa606042f28275027600ac240856b02350056007802d000e010c000832b05ce03243908357002e16fc02b802b09aa151c0578496801f1f5c003c001001e00c400782a9007200043e1821b002a054c16f818d0006082c029800704c21b041a787c90ef60cc40fa800b0dea037a003c2a9001e00e4000820b02ca00543e18153021e0cac20481150ede1edc001821d000e0d2c0fc80610b92053c075887910e608b449287950d5a35541344007801e000c15480390f86005400081530416014c20982df04360e340c681cb038e47c423082f1000e01240bb80a280730f940234015801e0aa400a816507c61f0c007801502ca00e400082a907c6000c020804b816e0c2410581f50096036430f81c30145012e184814712420c1c02a4041801e00540b2802d0072043c205800105521edc1f1811514ba20ac473881f10ee010408e8061217a123407586ad00d6087420d4041801e00540b28039021e00b452e88290d760004020802b05521edc1f1800301ce07dc09e820b039e05549438017243e21140d64041802a003c15481d102c900e60078015055205941f180390632010a01cc01505be003c154816507c6000401c821b06561e0401681890006082c16483d113260174015826104620dd419481f100c6166a01cc00f002a059415483e30f8500560008031001f003c0008015047600d605e8034802b003c09d800305be00b413981c300e1003e000832b02761eac00181b7002a103c0a880390602013416f8115009e1dbc00784e100821c4438e85e9002e02d436c808f0ef216448fa929904ce012c92e90e704e208d2026c0e500730aa43dd81b700020cac0018043019200e417e813107ca082c3e18e271b223bdc0fb80e11326029c2ed921e8073000409d80150656010c2b58829116a03240a882a90f7a1eec0db87ab0006045402680e1001e06cc00b86d9066e07dc04880390056018c268901509c6139a026c001022a0b7c09d80150656010c2b588290d760aa43db81b70e4201cc004802b0b4601340d6813b0e421eac0018193061613648c4847703ee03540e1404d9026488c00b846503f50106000832b01a606dc09d800923ea005c2e28059016a00aa00ac435021d003e02681f080070004001832b027600540218377001e1f5c3e98041023615ac41580e3103e23b41d080612516172c01581270295003e00180010552003c020823b0faa0f9451981028083000c1d6802d020200d61398102803b1eac156839704fe11da007c003001e1f5400a8043003a00d401cc13b021e01cc0f881b3002e1b642a984c70072264c043403580061eac09d800f0faa043c0a8837700020cac207876f002a010c2b5882b10ee0d6c1828193055a00ac1d0800f000604ec3ea810f0ede05441bb80010656103c00a80430ad620ac43b835d043a207c4738829116a0aa43db801d00c2010404281bd07fa005c44d81f0801f06dc15487bb0002000c19580150086007408a8a3305fa0f941d087c303ee2c2c67e81351c6646243f480b700ea03841e8925d00ba090400b400380be000c15487b7000200d41d0806105be05941f1838b021e053c10587c3016e02b41c187e90056063408a87bd0f760054021801d06ee0cac07d8409071a01e40e681ab05ea0e4c1e8805d08360874075887510f222d41168feb002e003c1ab806309d9003e26784d1001d01e63e180b7031a0b7c02181c705e206b48ae80170db20d5c106841a806b000415487bd0f76000c3e980650742000400a804306ee01842e187e9005614e47c288ef116a13b426784d104ea1c8444d84af002e01d401a402d800200b203bc7d302fd00b60168138800700541c58003074207da001c00306be000419580150086007468280771c560b9c0748d6d090a03ec1c6407780060d7c154824b1bda1f0c001835f0116)) (q (ReplayFast.packedGroup 5 0x2d4a003c00f0002009c00980751eea001c61f85310052121c00685ed23b1001e0008027002601d47ba8537000e0044415882d103e201c00440118026008c5e7400d80ea22fc462881f10160026042843b01ed001600181a50002186c0168b69050a3dd400980050011002e84c90171a3d0026007819d023e092430a9099117a22d4907846508ce17bc0eb4005801e1f54000861b005a2da41428f750026009c5828ab9160642642cc80cb118a00544188add256e06fa001c00f00023dd400280030c3602b431b859f04160b2c004801f001a181a004c0030416001405b80010c3602b431b859f106e245c838802d16d2004c01880090016028c39781a100660e4a004c003041600047ba82850026442400280b70c3602b431b85a50b4616842cf9071071600441c9872500110046102802f004200cc39c832504ba091c034400b84d2098402d802a800b1f0c001c00f0002186c31b859f20e200b45b482851eea004c00c800500061ccc0058011008a061400e400b801e00045b48837122e186c00b8025013602740da801d0686002a00cc00f0035000e00780010c3600b441b86370b3e2da400987b707c6007c0da8143004a006404c802b000602541a18352806b103c0df4033875a0a22018c3ad043500be1d682c680430eb4463400d8f56003200fc1930019005609d800c80170934002824b049e0b8c059800b136206a407988011176212400a82b4803b00b47ba910905ae058c03a81c9003700ec01580190049004e00e8000801b0004013800d0faa000400982851665004e006801300362f641bc80011eea302408380c30039006e00f8bb70002006c00f8b33001a101c009800f180e3dd408380a51811007e3ea800c80371094091801f000100360bf800d00024b64095801d00263dd4083833d045100360bd817f0ede004c0a7802f00020a140068f75025605e4114833d0036008482281ec805f041c000401d80420074838402d80660e52009c013000205a401387d515d500ae073827c804b039c4b740218ac2010a00ec1ef0085006e233803c802f126c23e401587ca0012009cb690001003e00680008017093c1268005005e0fac01b84a7052e3b8a003c0cb2132030c03688c5085e202c07a40039a1e170471b400185520004003832b00361f5c0058275001e00b40018065003a1fa40154003800e1f5c007802d00060c0402180010036002c13a85330656033409d811b081e15ac8e0845509020dbc00b802b0ada187c2c383af0fd20cbc179400f8006003c13987c2801f000c003800100361f5c15480650f85002e39080070fae006c000800306560c0402182e30552) (q (ReplayFast.packedGroup 2 0x1f72004c00f000e000430d802d0026001403a82851eea00240d782dd1f6214c40148487100217b415240098026000430d802d000a01d40058537000e3dd412c80c901e220040718035224a00540ff4007801e004c000861b005a1f5400285c700ea000c0d282851eea009c0038b4b169e185405d87dd20ce) (ReplayFast.packedGroup 1 0x3c00181a50002186c01682851eea004c00280750b8e001c0048221057602ec30a812f20ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31032 : (runProg 6 (evenMask 217) (s31032,get4 s31032 0) p31032).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6241 := (m.poolC false [15, 20] [40] 0 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h62 h64 h70 h78 h84 h87 h90 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u126 := (R u62 Z3158 62)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31032 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3392,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4566,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1575,Z5720,Z1575,Z1575⟩,⟨(R u109 Z2325 109),(R Z7311 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u84 Z173 84),Z3586,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z1089 u87 87),Z4849,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1781,(R Z6278 u16 16),Z1781,Z1781⟩,⟨(R u113 Z2550 113),Z7428,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z384,Z3793,Z384,Z384⟩,⟨(R u120 (R u84 Z1246 84) 120),Z5030,(R u120 (R u84 Z1246 84) 120),(R u120 (R u84 Z1246 84) 120)⟩,⟨Z1990,(R Z6769 u16 16),Z1990,Z1990⟩,⟨(R u62 Z2754 62),Z7656,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z615,Z4112,Z615,Z615⟩,⟨(R (R Z1434 u20 20) u26 26),Z5461,(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨Z2195,Z7078,Z2195,Z2195⟩,(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3436,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z954,Z4626,Z954,Z954⟩,⟨(R u127 Z1611 127),Z5768,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7329 u16 16),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3635,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1119 u6 6),Z4877,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1841,Z6426,Z1841,Z1841⟩,⟨(R u113 Z2602 113),Z7484,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3849,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1334 90),(R Z5225 u87 87),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R Z2046 u111 111),Z6808,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u127 (R u120 Z2821 120) 127),Z7776,(R u127 (R u120 Z2821 120) 127),(R u127 (R u120 Z2821 120) 127)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4329,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u90 (R u84 Z1453 84) 90),Z5494,(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u107 Z2228 107),Z7130,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3104 u128 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3500,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1021 84),Z4741,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1654,Z5823,Z1654,Z1654⟩,⟨(R u49 Z2495 49),(R Z7349 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z302,Z3684,Z302,Z302⟩,⟨Z1154,Z4956,Z1154,Z1154⟩,⟨Z1882,Z6554,Z1882,Z1882⟩,⟨(R u120 (R u84 Z2661 84) 120),Z7570,(R u120 (R u84 Z2661 84) 120),(R u120 (R u84 Z2661 84) 120)⟩⟩,⟨⟨(R u90 Z501 90),Z3889,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1352 90),Z5277,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R Z2074 u56 56),Z6849,(R Z2074 u56 56),(R Z2074 u56 56)⟩,(R (R u120 Z2892 120) u128 128)⟩,⟨⟨Z750,(R Z4382 u87 87),Z750,Z750⟩,⟨Z1497,(R Z5546 u87 87),Z1497,Z1497⟩,⟨(R u43 Z2248 43),(R Z7176 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u62 Z3183 62)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3545,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1037 84),Z4806,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6122,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2518 113),(R Z7383 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3722,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1172,Z5003,Z1172,Z1172⟩,⟨Z1944,Z6694,Z1944,Z1944⟩,⟨(R u49 Z2688 49),Z7608,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u107 Z557 107),Z4028,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1392,(R Z5424 u87 87),Z1392,Z1392⟩,⟨(R u120 Z2095 120),(R Z7053 u16 16),(R u120 Z2095 120),(R u120 Z2095 120)⟩,(R u90 Z2982 90)⟩,⟨⟨Z809,Z4516,Z809,Z809⟩,⟨(R u62 Z1523 62),Z5666,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u45 Z2297 45),(R Z7293 u16 16),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3397,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z883,Z4571,Z883,Z883⟩,⟨Z1583,Z5735,Z1583,Z1583⟩,⟨Z2329,(R Z7315 u16 16),Z2329,Z2329⟩⟩,⟨⟨(R u84 Z179 84),Z3596,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1094 u87 87),Z4856,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u43 Z1801 43),Z6314,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2554 113),Z7448,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u70 Z390 70),Z3799,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1267,Z5044,Z1267,Z1267⟩,⟨Z2017,(R Z6773 u16 16),Z2017,Z2017⟩,⟨(R u120 Z2772 120),Z7735,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u45 Z634 45),Z4212,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u90 Z1440 90),Z5467,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2203,Z7095,Z2203,Z2203⟩,(R u64 Z3059 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3462,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z959 u20 20),Z4652,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1625,Z5776,Z1625,Z1625⟩,⟨Z2435,(R Z7334 u16 16),Z2435,Z2435⟩⟩,⟨⟨(R u65 Z239 65),Z3649,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1128,Z4886,Z1128,Z1128⟩,⟨Z1853,Z6442,Z1853,Z1853⟩,⟨(R u113 Z2617 113),Z7504,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z463,Z3860,Z463,Z463⟩,⟨(R u90 Z1340 90),Z5248,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2050,Z6812,Z2050,Z2050⟩,⟨(R u120 Z2872 120),Z7782,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u78 (R u70 Z711 70) 78),Z4334,(R u78 (R u70 Z711 70) 78),(R u78 (R u70 Z711 70) 78)⟩,⟨Z1458,(R Z5522 u87 87),Z1458,Z1458⟩,⟨(R u107 Z2233 107),Z7138,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3506,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1025 84),Z4745,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1665,Z5844,Z1665,Z1665⟩,⟨(R u113 Z2506 113),(R Z7357 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z308,Z3691,Z308,Z308⟩,⟨Z1158,Z4961,Z1158,Z1158⟩,⟨Z1887,Z6581,Z1887,Z1887⟩,⟨(R u120 Z2665 120),Z7579,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z512,Z3984,Z512,Z512⟩,⟨(R u90 Z1356 90),Z5286,(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u120 Z2081 120),Z6853,(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R u113 Z2921 113)⟩,⟨⟨Z764,(R Z4394 u87 87),Z764,Z764⟩,⟨Z1505,(R Z5556 u87 87),Z1505,Z1505⟩,⟨(R u43 Z2252 43),(R Z7182 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩⟩,⟨⟨⟨Z139,Z3551,Z139,Z139⟩,⟨(R u84 Z1041 84),(R Z4814 u87 87),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1746,Z6182,Z1746,Z1746⟩,⟨Z2522,(R Z7393 u16 16),Z2522,Z2522⟩⟩,⟨⟨Z359,Z3741,Z359,Z359⟩,⟨Z1209,Z5007,Z1209,Z1209⟩,⟨(R Z1965 u6 6),Z6736,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u113 Z2713 113),Z7625,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z567,Z4056,Z567,Z567⟩,⟨Z1400,Z5443,Z1400,Z1400⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7058 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u90 Z2992 90)⟩,⟨⟨(R u78 Z815 78),Z4532,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u90 Z1546 90),Z5677,(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u45 Z2306 45),(R Z7297 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3413,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z907 u20 20) u26 26),Z4592,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R Z1594 u63 63),Z5754,(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨(R u45 Z2334 45),(R Z7321 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u84 Z187 84),Z3613,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1099,Z4862,Z1099,Z1099⟩,⟨(R u107 Z1818 107),Z6366,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2558 113),Z7455,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u70 Z394 70),Z3818,(R u70 Z394 70),(R u70 Z394 70)⟩,⟨(R Z1278 u26 26),Z5213,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2022,Z6780,Z2022,Z2022⟩,⟨Z2787,Z7739,Z2787,Z2787⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4224,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u84 Z1444 84),Z5474,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u43 Z2211 43),Z7108,(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z3067⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3467,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z971 84),Z4684,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u64 Z1632 64),Z5793,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨Z2479,(R Z7338 u16 16),Z2479,Z2479⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3656,(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨(R u70 Z1137 70),Z4922,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1862,Z6466,Z1862,Z1862⟩,⟨(R Z2649 u56 56),Z7532,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3866,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1344 90),Z5263,(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨Z2056,Z6819,Z2056,Z2056⟩,⟨(R u120 Z2879 120),Z7788,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4349,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1468,(R Z5532 u87 87),Z1468,Z1468⟩,⟨(R u107 Z2240 107),Z7142,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u64 (R u62 Z3160 62) 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3525,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1029 84),Z4774,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1674 u128 128),Z5982,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2510 113),(R Z7364 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z318,Z3710,Z318,Z318⟩,⟨Z1162,(R Z4974 u87 87),Z1162,Z1162⟩,⟨(R u45 Z1892 45),Z6590,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u84 Z2669 84),Z7595,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u43 Z531 43),(R Z3996 u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1360,Z5298,Z1360,Z1360⟩,⟨Z2086,Z6867,Z2086,Z2086⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z774 u111 111),(R Z4410 u87 87),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1510,(R Z5574 u87 87),Z1510,Z1510⟩,⟨(R u107 Z2272 107),Z7215,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨⟨Z150,Z3559,Z150,Z150⟩,⟨Z1057,(R Z4819 u87 87),Z1057,Z1057⟩,⟨Z1756,Z6226,Z1756,Z1756⟩,⟨(R u49 Z2526 49),Z7414,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z3760,(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨(R (R Z1224 u20 20) u56 56),Z5014,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u70 Z1973 70),Z6742,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u113 Z2720 113),Z7644,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z589,Z4078,Z589,Z589⟩,⟨Z1410,Z5449,Z1410,Z1410⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7062 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u43 Z3015 43)⟩,⟨⟨(R u78 Z819 78),Z4544,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u90 (R u78 Z1551 78) 90),Z5699,(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R u45 Z2312 45),(R Z7301 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3420,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 (R u84 Z924 84) 90),Z4602,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨(R u127 Z1602 127),Z5761,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u109 Z2357 109),(R Z7325 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3617,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1106,Z4869,Z1106,Z1106⟩,⟨Z1833,Z6406,Z1833,Z1833⟩,⟨(R u49 Z2577 49),Z7459,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3830,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1284 90),Z5217,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2032,Z6789,Z2032,Z2032⟩,⟨(R u127 (R u120 Z2815 120) 127),Z7764,(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨(R u109 Z660 109),Z4244,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1449,Z5485,Z1449,Z1449⟩,⟨(R u43 Z2218 43),Z7119,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R Z3100 u128 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3493,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1017 84),Z4736,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u64 Z1640 64),Z5808,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R (R Z2485 u111 111) u128 128),(R Z7343 u16 16),(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3677,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1150,Z4934,Z1150,Z1150⟩,⟨Z1875,Z6486,Z1875,Z1875⟩,⟨(R (R Z2653 u20 20) u56 56),Z7536,(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩⟩,⟨⟨(R u78 Z492 78),Z3875,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u90 Z1348 90),Z5270,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2064,Z6825,Z2064,Z2064⟩,⟨(R (R u120 Z2888 120) u128 128),Z7823,(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R Z746 u16 16),Z4358,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1488,(R Z5542 u87 87),Z1488,Z1488⟩,⟨(R u43 Z2244 43),Z7152,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u64 (R u62 Z3172 62) 64)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3533,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1033 84),Z4801,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1678,Z6014,Z1678,Z1678⟩,⟨(R u113 Z2514 113),(R Z7368 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z335,Z3716,Z335,Z335⟩,⟨Z1166,Z4993,Z1166,Z1166⟩,⟨(R u109 Z1930 109),Z6658,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 (R u84 Z2673 84) 120),Z7600,(R u120 (R u84 Z2673 84) 120),(R u120 (R u84 Z2673 84) 120)⟩⟩,⟨⟨(R u107 Z548 107),Z4016,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1366,(R Z5420 u87 87),Z1366,Z1366⟩,⟨(R u120 Z2091 120),Z6872,(R u120 Z2091 120),(R u120 Z2091 120)⟩,(R u62 Z2958 62)⟩,⟨⟨(R u78 Z805 78),Z4488,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1516,Z5660,Z1516,Z1516⟩,⟨(R u107 Z2276 107),Z7229,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3578,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1065,Z4839,Z1065,Z1065⟩,⟨Z1774,(R Z6246 u16 16),Z1774,Z1774⟩,⟨(R u49 Z2530 49),Z7419,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u70 Z380 70),Z3765,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u120 (R u84 Z1240 84) 120),Z5021,(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨(R u70 Z1985 70),(R Z6765 u16 16),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2734,Z7652,Z2734,Z2734⟩⟩,⟨⟨Z608,Z4088,Z608,Z608⟩,⟨Z1419,Z5456,Z1419,Z1419⟩,⟨Z2176,(R Z7066 u16 16),Z2176,Z2176⟩,(R u107 Z3035 107)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4556,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u90 (R u78 Z1562 78) 90),Z5711,(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u109 Z2317 109),(R Z7305 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3393,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4568,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1577,Z5722,Z1577,Z1577⟩,⟨(R u109 Z2326 109),(R Z7312 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z174,Z3589,Z174,Z174⟩,⟨(R Z1090 u87 87),Z4851,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1782,(R Z6286 u16 16),Z1782,Z1782⟩,⟨(R u113 Z2551 113),Z7429,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z386,Z3794,Z386,Z386⟩,⟨(R u120 Z1247 120),Z5033,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z1996,(R Z6770 u16 16),Z1996,Z1996⟩,⟨(R Z2757 u56 56),Z7657,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z616,Z4194,Z616,Z616⟩,⟨(R (R Z1435 u20 20) u26 26),Z5464,(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨Z2200,Z7085,Z2200,Z2200⟩,(R u107 Z3045 107)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3437,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z956,Z4628,Z956,Z956⟩,⟨(R u127 Z1614 127),Z5769,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7330 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3637,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u70 Z1124 70),Z4880,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1847,Z6430,Z1847,Z1847⟩,⟨(R u113 Z2605 113),Z7492,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3854,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1335 90),(R Z5230 u87 87),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2047 u111 111),Z6809,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u120 Z2867 120),Z7777,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z4330,(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨(R u90 (R u84 Z1454 84) 90),Z5496,(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u107 Z2229 107),Z7131,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3105⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3501,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z1022 84),Z4742,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1656,Z5825,Z1656,Z1656⟩,⟨(R u49 Z2496 49),(R Z7353 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z304,Z3686,Z304,Z304⟩,⟨Z1155,Z4957,Z1155,Z1155⟩,⟨Z1884,Z6558,Z1884,Z1884⟩,⟨Z2662,Z7572,Z2662,Z2662⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3962,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1353 90),Z5280,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R Z2075 u56 56),Z6850,(R Z2075 u56 56),(R Z2075 u56 56)⟩,Z2893⟩,⟨⟨Z753,(R Z4384 u87 87),Z753,Z753⟩,⟨Z1498,(R Z5548 u87 87),Z1498,Z1498⟩,⟨(R u43 Z2249 43),(R Z7177 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u127 Z3250 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3546,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1038 84),Z4807,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6134,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2519 113),(R Z7386 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3724,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1201,Z5004,Z1201,Z1201⟩,⟨Z1949,Z6702,Z1949,Z1949⟩,⟨(R u49 Z2694 49),Z7613,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z558 107),Z4030,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1393,(R Z5425 u87 87),Z1393,Z1393⟩,⟨Z2097,(R Z7054 u16 16),Z2097,Z2097⟩,Z2986⟩,⟨⟨Z811,Z4520,Z811,Z811⟩,⟨(R u62 Z1528 62),Z5667,(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u45 Z2299 45),(R Z7294 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3399,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z904 u20 20) u26 26),Z4572,(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨Z1584,Z5740,Z1584,Z1584⟩,⟨(R u45 Z2330 45),(R Z7317 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u84 Z184 84),Z3601,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1095,Z4859,Z1095,Z1095⟩,⟨(R u43 Z1804 43),Z6334,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2555 113),Z7451,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u70 Z391 70),Z3800,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1270,Z5048,Z1270,Z1270⟩,⟨Z2018,(R Z6774 u16 16),Z2018,Z2018⟩,⟨(R u120 Z2773 120),Z7736,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u45 Z638 45),Z4214,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u90 (R u84 Z1441 84) 90),Z5468,(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨Z2204,Z7097,Z2204,Z2204⟩,Z3061⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3463,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z960 u20 20),Z4656,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1626,Z5780,Z1626,Z1626⟩,⟨(R u64 Z2452 64),(R Z7335 u16 16),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3652,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨(R u70 Z1131 70),Z4889,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1856,Z6450,Z1856,Z1856⟩,⟨Z2626,Z7522,Z2626,Z2626⟩⟩,⟨⟨Z474,Z3861,Z474,Z474⟩,⟨(R u90 Z1341 90),Z5253,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2051,Z6813,Z2051,Z2051⟩,⟨(R u120 Z2873 120),Z7783,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),Z4336,(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨(R u84 Z1459 84),(R Z5525 u87 87),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u107 Z2234 107),Z7139,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u127 (R u109 Z3147 109) 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3517,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1026 84),Z4746,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1668,Z5854,Z1668,Z1668⟩,⟨(R u113 Z2507 113),(R Z7358 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z309,Z3694,Z309,Z309⟩,⟨Z1159,Z4963,Z1159,Z1159⟩,⟨Z1888,Z6582,Z1888,Z1888⟩,⟨(R u120 Z2666 120),Z7588,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u43 Z519 43),Z3990,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u90 Z1357 90),Z5289,(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨Z2082,Z6857,Z2082,Z2082⟩,(R u113 Z2924 113)⟩,⟨⟨Z767,(R Z4396 u87 87),Z767,Z767⟩,⟨Z1506,(R Z5560 u87 87),Z1506,Z1506⟩,⟨(R u107 Z2269 107),(R Z7183 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩⟩,⟨⟨⟨Z141,Z3553,Z141,Z141⟩,⟨Z1044,(R Z4816 u87 87),Z1044,Z1044⟩,⟨Z1748,Z6186,Z1748,Z1748⟩,⟨(R u49 Z2523 49),Z7402,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z360,Z3756,Z360,Z360⟩,⟨Z1215,Z5009,Z1215,Z1215⟩,⟨(R Z1966 u6 6),Z6738,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u113 Z2714 113),Z7628,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z579,Z4062,Z579,Z579⟩,⟨Z1403,Z5444,Z1403,Z1403⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7059 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R Z2993 u126 126)⟩,⟨⟨(R u78 Z816 78),Z4534,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1547,Z5684,Z1547,Z1547⟩,⟨(R u45 Z2308 45),(R Z7298 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3415,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 (R u84 Z920 84) 90),Z4594,(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨(R Z1598 u63 63),Z5755,(R Z1598 u63 63),(R Z1598 u63 63)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7322 u16 16),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z189,Z3614,Z189,Z189⟩,⟨Z1100,Z4863,Z1100,Z1100⟩,⟨(R u107 Z1819 107),Z6386,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2574,Z7456,Z2574,Z2574⟩⟩,⟨⟨(R u70 Z395 70),Z3821,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R Z1279 u26 26),Z5214,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2025,Z6781,Z2025,Z2025⟩,⟨(R (R Z2808 u56 56) u63 63),Z7748,(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4228,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1446,Z5475,Z1446,Z1446⟩,⟨(R u43 Z2212 43),Z7109,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u64 Z3070 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3488,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z972 84),Z4698,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u64 Z1634 64),Z5797,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R (R Z2482 u111 111) u128 128),(R Z7339 u16 16),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z3671,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨(R u70 Z1140 70),(R Z4923 u87 87),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1863,Z6474,Z1863,Z1863⟩,⟨(R (R Z2650 u20 20) u56 56),Z7533,(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3868,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1345 90),Z5265,(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨Z2058,Z6820,Z2058,Z2058⟩,⟨(R u120 Z2882 120),Z7789,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),Z4350,(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1471,(R Z5535 u87 87),Z1471,Z1471⟩,⟨(R (R u107 Z2241 107) u111 111),Z7143,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R u64 (R u62 Z3162 62) 64)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3527,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1030 84),Z4778,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1675 u128 128),Z5990,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2511 113),(R Z7365 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z320,Z3712,Z320,Z320⟩,⟨Z1163,(R Z4976 u87 87),Z1163,Z1163⟩,⟨(R u45 Z1905 45),Z6594,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u84 Z2670 84),Z7597,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u43 Z532 43),Z4008,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1362,Z5300,Z1362,Z1362⟩,⟨(R u120 Z2087 120),Z6869,(R u120 Z2087 120),(R u120 Z2087 120)⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z775 u111 111),(R Z4412 u87 87),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1513,(R Z5578 u87 87),Z1513,Z1513⟩,⟨(R u107 Z2273 107),Z7217,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨⟨Z152,Z3572,Z152,Z152⟩,⟨Z1058,(R Z4820 u87 87),Z1058,Z1058⟩,⟨Z1768,(R Z6234 u16 16),Z1768,Z1768⟩,⟨(R u49 Z2527 49),Z7415,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z3761,(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨(R (R Z1226 u20 20) u56 56),Z5015,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R u70 Z1976 70),(R Z6748 u16 16),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u113 Z2725 113),Z7645,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z590 u16 16),Z4080,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1411,Z5451,Z1411,Z1411⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7063 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u43 Z3019 43)⟩,⟨⟨Z820,Z4553,Z820,Z820⟩,⟨(R u90 Z1556 90),Z5708,(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u109 Z2314 109),(R Z7302 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3432,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z927 90),Z4604,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1604,Z5762,Z1604,Z1604⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7326 u16 16),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3620,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1108,Z4870,Z1108,Z1108⟩,⟨Z1837,Z6410,Z1837,Z1837⟩,⟨(R u49 Z2578 49),Z7464,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z429,Z3842,Z429,Z429⟩,⟨(R u90 Z1286 90),Z5219,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2038,Z6797,Z2038,Z2038⟩,⟨(R u120 Z2816 120),Z7770,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4314 u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u90 (R u84 Z1450 84) 90),Z5488,(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u43 Z2223 43),Z7120,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z3101 u128 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3495,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u84 Z1018 84),(R Z4737 u87 87),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u64 Z1643 64),Z5817,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R (R Z2486 u111 111) u128 128),(R Z7344 u16 16),(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3680,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1151,(R Z4952 u87 87),Z1151,Z1151⟩,⟨Z1876,Z6498,Z1876,Z1876⟩,⟨(R (R Z2654 u20 20) u56 56),Z7537,(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨(R u78 Z496 78),Z3877,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u90 Z1349 90),Z5271,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2067,Z6833,Z2067,Z2067⟩,⟨(R u120 Z2889 120),Z7844,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R Z747 u16 16),Z4360,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1490,(R Z5543 u87 87),Z1490,Z1490⟩,⟨(R u43 Z2245 43),(R Z7173 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u64 (R u62 Z3173 62) 64)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3538,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1034 84),Z4802,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6022,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2515 113),(R Z7377 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3718,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1167,Z4997,Z1167,Z1167⟩,⟨(R u109 Z1931 109),Z6666,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u84 Z2674 84),Z7601,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u107 Z551 107),Z4020,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1383,(R Z5421 u87 87),Z1383,Z1383⟩,⟨(R u120 Z2092 120),Z6874,(R u120 Z2092 120),(R u120 Z2092 120)⟩,(R Z2970 u26 26)⟩,⟨⟨(R u78 Z806 78),Z4496,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1517,Z5663,Z1517,Z1517⟩,⟨(R u107 Z2277 107),Z7234,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u64 (R (R Z3289 u56 56) u63 63) 64)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3581,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1067,Z4843,Z1067,Z1067⟩,⟨Z1778,(R Z6250 u16 16),Z1778,Z1778⟩,⟨(R u49 Z2531 49),Z7421,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u70 Z381 70),Z3771,(R u70 Z381 70),(R u70 Z381 70)⟩,⟨Z1241,Z5022,Z1241,Z1241⟩,⟨(R u70 Z1987 70),(R Z6766 u16 16),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R u62 Z2742 62),Z7653,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z612,Z4092,Z612,Z612⟩,⟨Z1420,Z5457,Z1420,Z1420⟩,⟨Z2177,Z7069,Z2177,Z2177⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4560,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1572,Z5712,Z1572,Z1572⟩,⟨(R u109 Z2322 109),(R Z7307 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3394,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4569,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1578,Z5726,Z1578,Z1578⟩,⟨(R u109 Z2327 109),(R Z7313 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3591,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z1091 u87 87),Z4853,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1784,Z6298,Z1784,Z1784⟩,⟨(R u113 Z2552 113),Z7430,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z387,Z3795,Z387,Z387⟩,⟨Z1254,Z5039,Z1254,Z1254⟩,⟨Z2002,(R Z6771 u16 16),Z2002,Z2002⟩,⟨(R u120 Z2763 120),Z7658,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z617,Z4196,Z617,Z617⟩,⟨(R (R Z1437 u20 20) u26 26),Z5465,(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨Z2201,Z7086,Z2201,Z2201⟩,Z3052⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3439,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z957 u20 20),Z4632,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u127 Z1617 127),Z5771,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7332 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3639,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1126,Z4883,Z1126,Z1126⟩,⟨Z1849,Z6434,Z1849,Z1849⟩,⟨(R u113 Z2614 113),Z7502,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z455,Z3858,Z455,Z455⟩,⟨(R u90 Z1337 90),(R Z5232 u87 87),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2048 u111 111),Z6810,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u120 Z2869 120),Z7778,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z4331,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨(R u90 Z1455 90),Z5500,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2230 107),Z7132,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3503,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 Z1023 84),Z4743,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1657,Z5829,Z1657,Z1657⟩,⟨(R u49 Z2499 49),(R Z7355 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z305,Z3688,Z305,Z305⟩,⟨Z1156,Z4959,Z1156,Z1156⟩,⟨Z1885,Z6574,Z1885,Z1885⟩,⟨(R u84 Z2663 84),Z7573,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u78 Z503 78),Z3974,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u90 Z1354 90),Z5282,(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨Z2076,Z6851,Z2076,Z2076⟩,(R u49 Z2895 49)⟩,⟨⟨Z756,(R Z4388 u87 87),Z756,Z756⟩,⟨Z1503,(R Z5552 u87 87),Z1503,Z1503⟩,⟨(R u43 Z2250 43),(R Z7178 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u127 Z3252 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3547,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1039 84),Z4808,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1731,Z6162,Z1731,Z1731⟩,⟨(R u113 Z2520 113),(R Z7388 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3733,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1203,Z5005,Z1203,Z1203⟩,⟨Z1955,(R Z6732 u16 16),Z1955,Z1955⟩,⟨(R u113 Z2708 113),Z7619,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z559,Z4032,Z559,Z559⟩,⟨Z1397,(R Z5426 u87 87),Z1397,Z1397⟩,⟨Z2102,(R Z7055 u16 16),Z2102,Z2102⟩,(R u90 Z2987 90)⟩,⟨⟨Z813,Z4524,Z813,Z813⟩,⟨(R u62 Z1534 62),Z5669,(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u45 Z2301 45),(R Z7295 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3401,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z905 u20 20) u26 26),Z4578,(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨Z1586,Z5744,Z1586,Z1586⟩,⟨(R u45 Z2331 45),(R Z7318 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z185,Z3602,Z185,Z185⟩,⟨Z1096,Z4860,Z1096,Z1096⟩,⟨Z1807,Z6350,Z1807,Z1807⟩,⟨(R u113 Z2556 113),Z7453,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u70 Z392 70),Z3811,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R Z1275 u26 26),(R Z5208 u87 87),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2020,(R Z6775 u16 16),Z2020,Z2020⟩,⟨(R u120 Z2776 120),Z7737,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4216,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u90 Z1442 90),Z5470,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨Z2206,Z7098,Z2206,Z2206⟩,(R u64 Z3063 64)⟩⟩,⟨⟨⟨Z35,Z3464,Z35,Z35⟩,⟨Z962,Z4664,Z962,Z962⟩,⟨(R u64 Z1629 64),Z5790,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R Z2457 u16 16),(R Z7336 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3653,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u70 Z1133 70),Z4891,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1858,Z6454,Z1858,Z1858⟩,⟨Z2628,Z7526,Z2628,Z2628⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3863,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1342 90),Z5258,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2053,Z6814,Z2053,Z2053⟩,⟨(R u120 Z2876 120),Z7784,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u78 Z713 78),Z4344,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1466,(R Z5527 u87 87),Z1466,Z1466⟩,⟨(R u107 Z2238 107),Z7140,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨Z88,Z3519,Z88,Z88⟩,⟨(R u84 Z1027 84),Z4748,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1672,Z5903,Z1672,Z1672⟩,⟨(R u113 Z2508 113),(R Z7360 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z310,Z3707,Z310,Z310⟩,⟨Z1160,(R Z4969 u87 87),Z1160,Z1160⟩,⟨Z1889,Z6585,Z1889,Z1889⟩,⟨(R u120 (R u84 Z2667 84) 120),Z7592,(R u120 (R u84 Z2667 84) 120),(R u120 (R u84 Z2667 84) 120)⟩⟩,⟨⟨(R u43 Z521 43),Z3992,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u90 Z1358 90),Z5293,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u120 Z2083 120),Z6863,(R u120 Z2083 120),(R u120 Z2083 120)⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z772 u111 111),(R Z4402 u87 87),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1507,(R Z5563 u87 87),Z1507,Z1507⟩,⟨(R u107 Z2270 107),(R Z7184 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩⟩,⟨⟨⟨Z146,Z3555,Z146,Z146⟩,⟨Z1045,(R Z4817 u87 87),Z1045,Z1045⟩,⟨Z1754,Z6198,Z1754,Z1754⟩,⟨(R u49 Z2524 49),Z7411,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z363,Z3758,Z363,Z363⟩,⟨(R Z1222 u20 20),Z5012,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R Z1967 u6 6),Z6739,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u113 Z2718 113),Z7634,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z587 u16 16),Z4064,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1404,Z5445,Z1404,Z1404⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7060 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2999⟩,⟨⟨(R u78 Z817 78),Z4536,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨(R u78 Z1548 78),Z5688,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2310 45),(R Z7299 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3417,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z922 84),Z4596,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1599,Z5756,Z1599,Z1599⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7323 u16 16),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z194,Z3615,Z194,Z194⟩,⟨Z1102,Z4865,Z1102,Z1102⟩,⟨(R u107 Z1827 107),Z6394,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2575,Z7457,Z2575,Z2575⟩⟩,⟨⟨Z404,Z3823,Z404,Z404⟩,⟨(R u90 Z1281 90),Z5215,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2026,Z6784,Z2026,Z2026⟩,⟨(R (R Z2809 u56 56) u63 63),Z7754,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨(R u109 Z657 109),Z4232,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u84 Z1447 84),Z5476,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u43 Z2214 43),Z7110,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3076⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3489,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z988 u87 87),Z4700,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1636,Z5799,Z1636,Z1636⟩,⟨(R Z2483 u111 111),(R Z7340 u16 16),(R Z2483 u111 111),(R Z2483 u111 111)⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z3672,(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨Z1143,Z4927,Z1143,Z1143⟩,⟨Z1870,Z6478,Z1870,Z1870⟩,⟨(R (R Z2651 u20 20) u56 56),Z7534,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u78 Z486 78),Z3873,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 Z1346 90),Z5268,(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z2060,Z6821,Z2060,Z2060⟩,⟨(R u120 Z2885 120),Z7791,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u78 Z720 78),Z4351,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1477,(R Z5537 u87 87),Z1477,Z1477⟩,⟨Z2242,Z7147,Z2242,Z2242⟩,(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3528,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1031 84),Z4781,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1676 u128 128),Z5994,(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u113 Z2512 113),(R Z7366 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z328,Z3713,Z328,Z328⟩,⟨Z1164,Z4991,Z1164,Z1164⟩,⟨(R u109 Z1918 109),Z6638,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u120 Z2671 120),Z7598,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u107 Z542 107),Z4010,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1364,Z5304,Z1364,Z1364⟩,⟨(R u120 Z2089 120),Z6870,(R u120 Z2089 120),(R u120 Z2089 120)⟩,Z2942⟩,⟨⟨(R Z776 u111 111),Z4472,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1514,Z5653,Z1514,Z1514⟩,⟨(R u107 Z2274 107),Z7218,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨⟨Z159,Z3574,Z159,Z159⟩,⟨Z1063,(R Z4821 u87 87),Z1063,Z1063⟩,⟨Z1769,(R Z6241 u16 16),Z1769,Z1769⟩,⟨(R u49 Z2528 49),Z7417,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3763,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1227 u20 20) u56 56),Z5016,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R u70 Z1979 70),Z6758,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u113 Z2726 113),Z7647,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z603,Z4082,Z603,Z603⟩,⟨Z1412,Z5454,Z1412,Z1412⟩,⟨Z2155,(R Z7064 u16 16),Z2155,Z2155⟩,(R u127 (R u107 Z3031 107) 127)⟩,⟨⟨Z821,Z4554,Z821,Z821⟩,⟨(R u90 (R u78 Z1557 78) 90),Z5709,(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u109 Z2315 109),(R Z7303 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3433,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z936,Z4612,Z936,Z936⟩,⟨(R u127 Z1605 127),Z5763,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u109 Z2360 109),(R Z7327 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3632,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1110,Z4871,Z1110,Z1110⟩,⟨Z1838,Z6414,Z1838,Z1838⟩,⟨(R u49 Z2579 49),Z7475,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3847,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1287 90),(R Z5223 u87 87),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R Z2043 u111 111),Z6800,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u127 (R u120 Z2818 120) 127),Z7772,(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4316 u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u90 Z1451 90),Z5489,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2225 43),Z7128,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3102⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3496,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1019 84),Z4739,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1646 u16 16),Z5818,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2490 49),(R Z7347 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u70 Z296 70),Z3682,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨Z1152,Z4954,Z1152,Z1152⟩,⟨Z1879,Z6518,Z1879,Z1879⟩,⟨(R u120 Z2659 120),Z7568,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3878,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1350 90),Z5272,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R Z2070 u56 56),Z6839,(R Z2070 u56 56),(R Z2070 u56 56)⟩,(R (R u120 Z2890 120) u128 128)⟩,⟨⟨(R Z748 u16 16),(R Z4376 u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1493,(R Z5544 u87 87),Z1493,Z1493⟩,⟨(R u43 Z2246 43),(R Z7174 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u64 (R u62 Z3174 62) 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3540,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1035 84),Z4803,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6106 u16 16),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2516 113),(R Z7379 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z348,Z3719,Z348,Z348⟩,⟨Z1168,Z4999,Z1168,Z1168⟩,⟨Z1939,Z6674,Z1939,Z1939⟩,⟨Z2681,Z7602,Z2681,Z2681⟩⟩,⟨⟨(R u107 Z554 107),Z4024,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1385,(R Z5422 u87 87),Z1385,Z1385⟩,⟨Z2093,Z7043,Z2093,Z2093⟩,Z2975⟩,⟨⟨(R u78 Z807 78),Z4504,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1518,Z5664,Z1518,Z1518⟩,⟨(R u107 Z2278 107),Z7258,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3317⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3582,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1068,Z4844,Z1068,Z1068⟩,⟨Z1779,(R Z6258 u16 16),Z1779,Z1779⟩,⟨(R u49 Z2532 49),Z7425,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u70 Z382 70),Z3773,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u120 Z1242 120),Z5023,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u70 Z1988 70),(R Z6767 u16 16),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u62 Z2743 62),Z7654,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z613,Z4096,Z613,Z613⟩,⟨Z1423,Z5458,Z1423,Z1423⟩,⟨Z2178,Z7073,Z2178,Z2178⟩,(R u107 Z3041 107)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4562,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1573,Z5714,Z1573,Z1573⟩,⟨(R u109 Z2323 109),(R Z7308 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3395,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4570,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1580,Z5729,Z1580,Z1580⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z7314 u16 16),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨(R u84 Z177 84),Z3595,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1093,Z4854,Z1093,Z1093⟩,⟨(R u43 Z1789 43),Z6302,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2553 113),Z7444,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z388,Z3797,Z388,Z388⟩,⟨Z1266,Z5042,Z1266,Z1266⟩,⟨Z2006,(R Z6772 u16 16),Z2006,Z2006⟩,⟨(R u120 Z2764 120),Z7734,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z618,(R Z4200 u87 87),Z618,Z618⟩,⟨(R (R Z1439 u20 20) u26 26),Z5466,(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨Z2202,Z7087,Z2202,Z2202⟩,(R u64 Z3057 64)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3460,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z958 u20 20),Z4640,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1619 u87 87),Z5774,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7333 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3641,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u70 Z1127 70),Z4884,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1850,Z6438,Z1850,Z1850⟩,⟨(R u113 Z2616 113),Z7503,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z459,Z3859,Z459,Z459⟩,⟨(R u90 Z1338 90),Z5247,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2049,Z6811,Z2049,Z2049⟩,⟨(R u120 Z2870 120),Z7779,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u78 Z710 78),Z4332,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u84 Z1457 84),(R Z5521 u87 87),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u107 Z2232 107),Z7137,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3505,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u84 Z1024 84),Z4744,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1659,Z5840,Z1659,Z1659⟩,⟨(R u49 Z2505 49),(R Z7356 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z307,Z3690,Z307,Z307⟩,⟨Z1157,Z4960,Z1157,Z1157⟩,⟨Z1886,Z6578,Z1886,Z1886⟩,⟨(R u84 Z2664 84),Z7574,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3976,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1355 90),Z5285,(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u120 Z2078 120),Z6852,(R u120 Z2078 120),(R u120 Z2078 120)⟩,(R u49 Z2902 49)⟩,⟨⟨Z758,(R Z4392 u87 87),Z758,Z758⟩,⟨Z1504,(R Z5554 u87 87),Z1504,Z1504⟩,⟨(R u43 Z2251 43),(R Z7179 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3550,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1040 84),Z4810,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1742,(R Z6170 u16 16),Z1742,Z1742⟩,⟨(R u113 Z2521 113),(R Z7390 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z353,Z3735,Z353,Z353⟩,⟨Z1204,Z5006,Z1204,Z1204⟩,⟨Z1964,Z6735,Z1964,Z1964⟩,⟨(R u113 Z2712 113),Z7623,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z565,Z4040,Z565,Z565⟩,⟨Z1398,(R Z5428 u87 87),Z1398,Z1398⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7056 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u90 Z2988 90)⟩,⟨⟨(R u78 Z814 78),Z4528,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨(R (R Z1540 u14 14) u26 26),Z5675,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u45 Z2305 45),(R Z7296 u16 16),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3412,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z906 u20 20),Z4580,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1589,Z5753,Z1589,Z1589⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7320 u16 16),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R u84 Z186 84),Z3606,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1097,Z4861,Z1097,Z1097⟩,⟨(R u107 Z1815 107),Z6354,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2557 113),Z7454,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u70 Z393 70),Z3813,(R u70 Z393 70),(R u70 Z393 70)⟩,⟨(R Z1276 u26 26),Z5212,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2021,(R Z6777 u16 16),Z2021,Z2021⟩,⟨(R Z2785 u126 126),Z7738,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4220,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u90 Z1443 90),Z5473,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2210 43),Z7103,(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u64 Z3065 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3465,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z970 84),Z4676,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1630,Z5791,Z1630,Z1630⟩,⟨Z2476,(R Z7337 u16 16),Z2476,Z2476⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3654,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u70 Z1135 70),Z4895,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1859,Z6458,Z1859,Z1859⟩,⟨Z2636,Z7531,Z2636,Z2636⟩⟩,⟨⟨(R Z483 u26 26),Z3864,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1343 90),Z5260,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2054,Z6816,Z2054,Z2054⟩,⟨(R u120 Z2878 120),Z7787,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z4348,(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1467,(R Z5529 u87 87),Z1467,Z1467⟩,⟨(R u107 Z2239 107),Z7141,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3521,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1028 84),Z4769,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1673 u128 128),Z5978,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u113 Z2509 113),(R Z7363 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z315,Z3708,Z315,Z315⟩,⟨Z1161,(R Z4972 u87 87),Z1161,Z1161⟩,⟨Z1890,Z6586,Z1890,Z1890⟩,⟨Z2668,Z7593,Z2668,Z2668⟩⟩,⟨⟨(R u43 Z522 43),(R Z3994 u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u90 Z1359 90),Z5295,(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u120 Z2085 120),Z6865,(R u120 Z2085 120),(R u120 Z2085 120)⟩,(R u113 Z2930 113)⟩,⟨⟨(R Z773 u111 111),(R Z4404 u87 87),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1509,(R Z5569 u87 87),Z1509,Z1509⟩,⟨(R u107 Z2271 107),Z7193,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩⟩,⟨⟨⟨Z148,Z3557,Z148,Z148⟩,⟨Z1051,(R Z4818 u87 87),Z1051,Z1051⟩,⟨Z1755,Z6218,Z1755,Z1755⟩,⟨(R u49 Z2525 49),Z7413,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z372,Z3759,Z372,Z372⟩,⟨(R (R Z1223 u20 20) u56 56),Z5013,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R Z1969 u6 6),Z6740,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u113 Z2719 113),Z7643,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4068 u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1409,Z5448,Z1409,Z1409⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7061 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u78 Z818 78),Z4542,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R u90 Z1550 90),Z5690,(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u45 Z2311 45),(R Z7300 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3418,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 (R u84 Z923 84) 90),Z4600,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1601,Z5758,Z1601,Z1601⟩,⟨(R u109 Z2356 109),(R Z7324 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3616,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1104,Z4868,Z1104,Z1104⟩,⟨(R u107 Z1828 107),Z6402,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2576 49),Z7458,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z406,Z3825,Z406,Z406⟩,⟨(R u90 Z1283 90),Z5216,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2029,Z6787,Z2029,Z2029⟩,⟨(R Z2810 u56 56),Z7759,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u109 Z659 109),Z4236,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u84 Z1448 84),Z5478,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u43 Z2216 43),Z7114,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R Z3099 u128 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3491,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1016 84),Z4734,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u64 Z1638 64),Z5804,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R (R Z2484 u111 111) u128 128),(R Z7341 u16 16),(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3675,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1149,Z4930,Z1149,Z1149⟩,⟨Z1874,Z6482,Z1874,Z1874⟩,⟨(R Z2652 u20 20),Z7535,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3874,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1347 90),Z5269,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2062,Z6823,Z2062,Z2062⟩,⟨(R (R u120 Z2887 120) u128 128),Z7792,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z724,Z4352,Z724,Z724⟩,⟨Z1487,(R Z5539 u87 87),Z1487,Z1487⟩,⟨(R u43 Z2243 43),Z7150,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u64 (R u62 Z3171 62) 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3531,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1032 84),(R Z4799 u87 87),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1677 u128 128),Z6006,(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u113 Z2513 113),(R Z7367 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z331,Z3715,Z331,Z331⟩,⟨Z1165,Z4992,Z1165,Z1165⟩,⟨(R u109 Z1924 109),Z6646,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 (R u84 Z2672 84) 120),Z7599,(R u120 (R u84 Z2672 84) 120),(R u120 (R u84 Z2672 84) 120)⟩⟩,⟨⟨(R u107 Z545 107),Z4012,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1365,(R Z5419 u87 87),Z1365,Z1365⟩,⟨Z2090,Z6871,Z2090,Z2090⟩,Z2946⟩,⟨⟨(R u78 Z804 78),Z4476,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1515,Z5658,Z1515,Z1515⟩,⟨(R u107 Z2275 107),Z7223,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3575,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1064,(R Z4823 u87 87),Z1064,Z1064⟩,⟨Z1772,(R Z6242 u16 16),Z1772,Z1772⟩,⟨(R u49 Z2529 49),Z7418,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z3764,(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨(R u84 Z1238 84),Z5018,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u70 Z1982 70),(R Z6764 u16 16),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2731,Z7648,Z2731,Z2731⟩⟩,⟨⟨Z606,Z4084,Z606,Z606⟩,⟨Z1413,Z5455,Z1413,Z1413⟩,⟨Z2175,(R Z7065 u16 16),Z2175,Z2175⟩,(R u107 Z3033 107)⟩,⟨⟨Z828,Z4555,Z828,Z828⟩,⟨(R u78 Z1559 78),Z5710,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2316 109),(R Z7304 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3434,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z953,Z4624,Z953,Z953⟩,⟨(R u127 Z1608 127),Z5765,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7328 u16 16),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3633,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1113,Z4873,Z1113,Z1113⟩,⟨Z1840,Z6422,Z1840,Z1840⟩,⟨(R u49 Z2588 49),Z7479,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3848,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1306,(R Z5224 u87 87),Z1306,Z1306⟩,⟨(R Z2044 u111 111),Z6806,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u120 Z2819 120),Z7773,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z4328,(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨(R u90 Z1452 90),Z5491,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2226 107),Z7129,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3103 u128 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3498,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1020 84),Z4740,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1653,Z5820,Z1653,Z1653⟩,⟨(R u49 Z2491 49),(R Z7348 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z300,Z3683,Z300,Z300⟩,⟨Z1153,Z4955,Z1153,Z1153⟩,⟨Z1881,Z6534,Z1881,Z1881⟩,⟨(R u120 Z2660 120),Z7569,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u78 Z498 78),Z3881,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u90 Z1351 90),Z5274,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R Z2072 u56 56),Z6842,(R Z2072 u56 56),(R Z2072 u56 56)⟩,(R (R u120 Z2891 120) u128 128)⟩,⟨⟨(R Z749 u16 16),(R Z4380 u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1494,(R Z5545 u87 87),Z1494,Z1494⟩,⟨(R u43 Z2247 43),(R Z7175 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u62 Z3176 62)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3542,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1036 84),Z4804,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6118,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2517 113),(R Z7381 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3721,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1169,Z5002,Z1169,Z1169⟩,⟨Z1943,Z6682,Z1943,Z1943⟩,⟨(R u49 Z2682 49),Z7603,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u107 Z556 107),Z4026,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1387,(R Z5423 u87 87),Z1387,Z1387⟩,⟨(R u120 Z2094 120),Z7044,(R u120 Z2094 120),(R u120 Z2094 120)⟩,(R u90 Z2976 90)⟩,⟨⟨Z808,Z4514,Z808,Z808⟩,⟨Z1519,Z5665,Z1519,Z1519⟩,⟨Z2294,Z7262,Z2294,Z2294⟩,Z3318⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3585,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1077,Z4846,Z1077,Z1077⟩,⟨Z1780,(R Z6266 u16 16),Z1780,Z1780⟩,⟨(R u113 Z2549 113),Z7426,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u70 Z383 70),Z3774,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u120 (R u84 Z1245 84) 120),Z5026,(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,⟨(R u70 Z1989 70),(R Z6768 u16 16),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u62 Z2752 62),Z7655,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z614,Z4104,Z614,Z614⟩,⟨Z1432,Z5459,Z1432,Z1432⟩,⟨Z2179,Z7074,Z2179,Z2179⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4564,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1574,Z5718,Z1574,Z1574⟩,⟨(R u109 Z2324 109),(R Z7310 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3359⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31032 ok31032)
