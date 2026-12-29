import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s34465 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 198981) (lf 6626775655276558) (lf 3589)) (node (lf 8200149517) (lf 16515789248528) (lf 8200149517) (lf 8200149517)) (node (lf 5984586550283110412) (lf 8738254339730476) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 65920747) (lf 16521157984340) (lf 65920747) (lf 65920747))) (node (node (lf 9293625259201028) (lf 217471) (lf 6696735035905060) (lf 9293625259201028)) (node (lf 7933291059) (lf 17074673999888) (lf 7933291059) (lf 7933291059)) (node (lf 32401366729) (lf 17479744648238) (lf 32401366729) (lf 32401366729)) (node (lf 32409246441) (lf 14522670142502) (lf 32409246441) (lf 32409246441))) (node (node (lf 11415071251) (lf 27691621422) (lf 16790399774762) (lf 11415071251)) (node (lf 25685227187) (lf 14595394670616) (lf 25685227187) (lf 25685227187)) (node (lf 47691) (lf 17070915889204) (lf 47691) (lf 47691)) (node (lf 33484559065) (lf 6274518809596936) (lf 33484559065) (lf 33484559065))) (node (node (lf 45435525) (lf 27700019278) (lf 8176268602279996) (lf 45435525)) (node (lf 28642218693) (lf 17479207775262) (lf 28642218693) (lf 28642218693)) (node (lf 30724709) (lf 16517668323386) (lf 30724709) (lf 30724709)) (node (lf 203021) (lf 6204150601765900) (lf 203021) (lf 203021)))) (node (node (node (lf 83595) (lf 211285) (lf 8598062579612686) (lf 83595)) (node (lf 31856089765) (lf 27400366096) (lf 31856089765) (lf 31856089765)) (node (lf 8317833031813260) (lf 13767013339180) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 31871310509) (lf 17074675052656) (lf 31871310509) (lf 31871310509))) (node (node (lf 53302923) (lf 33337176080) (lf 13491047002148) (lf 53302923)) (node (lf 7664330261) (lf 34124348440) (lf 7664330261) (lf 7664330261)) (node (lf 6128983214411523092) (lf 17482429013038) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 30729779) (lf 15348380230704) (lf 30729779) (lf 30729779))) (node (node (lf 9857674860046344) (lf 42778676) (lf 8315767530480688) (lf 9857674860046344)) (node (lf 8809037429298330) (lf 16521157978136) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 108187) (lf 12806282834998) (lf 108187) (lf 108187)) (node (lf 17488499299514) (lf 8386130906473480) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 61165221) (lf 42793056) (lf 61165221) (lf 61165221)) (node (lf 52792967) (lf 17482160576542) (lf 52792967) (lf 52792967)) (node (lf 64342693) (lf 14183080959048) (lf 64342693) (lf 64342693)) (node (lf 213279) (lf 8174887770284044) (lf 213279) (lf 213279)))) (node (node (node (lf 39129733) (lf 207203) (lf 8174476527162388) (lf 39129733)) (node (lf 8468586023) (lf 24989692944) (lf 8468586023) (lf 8468586023)) (node (lf 32132931215) (lf 8951422158153772) (lf 32132931215) (lf 32132931215)) (node (lf 6597710796861000750) (lf 14523468636172) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 4165213703) (lf 51181592) (lf 8601226628356132) (lf 4165213703)) (node (lf 15719492117) (lf 25189400) (lf 15719492117) (lf 15719492117)) (node (lf 60951) (lf 13768341875764) (lf 60951) (lf 60951)) (node (lf 6705727163172169780) (lf 16246165788732) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 49624725) (lf 26220230710) (lf 8317829114798128) (lf 49624725)) (node (lf 97855) (lf 12530044393502) (lf 97855) (lf 97855)) (node (lf 48719) (lf 8458842287417398) (lf 48719) (lf 48719)) (node (lf 17557083503806) (lf 8599298724896776) (lf 17557083503806) (lf 17557083503806))) (node (node (lf 6320051723) (lf 34142485628) (lf 6320051723) (lf 6320051723)) (node (lf 28104298121) (lf 33318563870) (lf 28104298121) (lf 28104298121)) (node (lf 8671741968485542) (lf 8953899817431112) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 208167) (lf 16786373242892) (lf 208167) (lf 208167)))) (node (node (node (lf 43848327) (lf 199029) (lf 16237689073684) (lf 43848327)) (node (lf 5444222897855681550) (lf 17482160576528) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 15192072783) (lf 33317480494) (lf 15192072783) (lf 15192072783)) (node (lf 15195757161) (lf 14522665423892) (lf 15195757161) (lf 15195757161))) (node (node (lf 10884489743) (lf 51181598) (lf 12117459623978) (lf 10884489743)) (node (lf 16929599868054) (lf 13768341875736) (lf 16929599868054) (lf 16929599868054)) (node (lf 8670640303869078) (lf 17069305270324) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 65400551) (lf 6202225919532040) (lf 65400551) (lf 65400551))) (node (node (lf 10069198377858062) (lf 14183098522696) (lf 8600953629495346) (lf 10069198377858062)) (node (lf 34141467830) (lf 32529438) (lf 34141467830) (lf 34141467830)) (node (lf 120549) (lf 8739493169369146) (lf 120549) (lf 120549)) (node (lf 199939) (lf 8313701114325004) (lf 199939) (lf 199939))) (node (node (lf 8245948021818506) (lf 13646864) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 20748875) (lf 12804923353132) (lf 20748875) (lf 20748875)) (node (lf 33481411273) (lf 17069843214412) (lf 33481411273) (lf 33481411273)) (node (lf 213303) (lf 5851894829828110) (lf 213303) (lf 213303))))) (node (node (node (node (lf 9735) (lf 206149) (lf 14312731078670) (lf 9735)) (node (lf 14645746213) (lf 13655056) (lf 14645746213) (lf 14645746213)) (node (lf 27567950477) (lf 7260785578898476) (lf 27567950477) (lf 27567950477)) (node (lf 61707947) (lf 8742245438120020) (lf 61707947) (lf 61707947))) (node (node (lf 3938827) (lf 209281) (lf 6274934884556836) (lf 3938827)) (node (lf 5514450355327091730) (lf 17488066179088) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 32267148492) (lf 26876088366) (lf 32267148492) (lf 32267148492)) (node (lf 32409244337) (lf 15348110221354) (lf 32409244337) (lf 32409244337))) (node (node (lf 9716666117399556) (lf 32255041582) (lf 8175716430542890) (lf 9716666117399556)) (node (lf 25416259227) (lf 26876088344) (lf 25416259227) (lf 25416259227)) (node (lf 38427) (lf 32555060) (lf 38427) (lf 38427)) (node (lf 17144231350488) (lf 6907837511914504) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 13838868007) (lf 27691645006) (lf 8177093236006972) (lf 13838868007)) (node (lf 30791801541) (lf 17479744648222) (lf 30791801541) (lf 30791801541)) (node (lf 28625445) (lf 8742241948459066) (lf 28625445) (lf 28625445)) (node (lf 216337) (lf 6696731814679564) (lf 216337) (lf 216337)))) (node (node (node (lf 68101) (lf 210263) (lf 5992633124538388) (lf 68101)) (node (lf 31855037069) (lf 32241641488) (lf 31855037069) (lf 31855037069)) (node (lf 106063) (lf 8458291189422124) (lf 106063) (lf 106063)) (node (lf 31869737645) (lf 15344343197704) (lf 31869737645) (lf 31869737645))) (node (node (lf 9432437527680004) (lf 34142485520) (lf 16789594468388) (lf 9432437527680004)) (node (lf 15719492147) (lf 13766999693336) (lf 15719492147) (lf 15719492147)) (node (lf 32939281045) (lf 17483234322478) (lf 32939281045) (lf 32939281045)) (node (lf 65924851) (lf 12942908880944) (lf 65924851) (lf 65924851))) (node (node (lf 9857679021582344) (lf 33337176116) (lf 15966568214576) (lf 9857679021582344)) (node (lf 16793237045) (lf 32241664024) (lf 16793237045) (lf 16793237045)) (node (lf 8811378329097370) (lf 8458017653690422) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 32823869) (lf 6909074462504968) (lf 32823869) (lf 32823869))) (node (node (lf 46484105) (lf 17074673999939) (lf 46484105) (lf 46484105)) (node (lf 102985) (lf 17482429013022) (lf 102985) (lf 102985)) (node (lf 27577927) (lf 8951013599386696) (lf 27577927) (lf 27577927)) (node (lf 220447) (lf 12250872046604) (lf 220447) (lf 220447)))) (node (node (node (lf 43326085) (lf 204137) (lf 12114506833940) (lf 43326085)) (node (lf 14914708015) (lf 17479744648208) (lf 14914708015) (lf 14914708015)) (node (lf 7825252091006094) (lf 17477865619500) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 34288819943) (lf 15349712975884) (lf 34288819943) (lf 34288819943))) (node (node (lf 10615537167) (lf 26217568286) (lf 6626916315456550) (lf 10615537167)) (node (lf 8470687283) (lf 34124356632) (lf 8470687283) (lf 8470687283)) (node (lf 111303) (lf 24460160052) (lf 111303) (lf 111303)) (node (lf 17075377129684) (lf 16795921606716) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 113301) (lf 13770116599866) (lf 15966836650034) (lf 113301)) (node (lf 8471207455) (lf 14591636559902) (lf 8471207455) (lf 8471207455)) (node (lf 130783) (lf 24460181558) (lf 130783) (lf 130783)) (node (lf 33356401) (lf 9776970865676) (lf 33356401) (lf 33356401))) (node (node (lf 14376785419) (lf 13643792) (lf 14376785419) (lf 14376785419)) (node (lf 31329718981) (lf 12530044394540) (lf 31329718981) (lf 31329718981)) (node (lf 12674084653025352) (lf 14183625169996) (lf 12674084653025352) (lf 12674084653025352)) (node (lf 208171) (lf 8175712404011020) (lf 208171) (lf 208171)))) (node (node (node (lf 52240007) (lf 207221) (lf 8316450967156756) (lf 52240007)) (node (lf 15179472401) (lf 17070110579728) (lf 15179472401) (lf 15179472401)) (node (lf 15187876425) (lf 14180660309038) (lf 15187876425) (lf 15187876425)) (node (lf 29679209) (lf 14522669618212) (lf 29679209) (lf 29679209))) (node (node (lf 10884489737) (lf 23128227884) (lf 7330466860392490) (lf 10884489737)) (node (lf 16255315481) (lf 17066889341976) (lf 16255315481) (lf 16255315481)) (node (lf 31765077) (lf 14595931543604) (lf 31765077) (lf 31765077)) (node (lf 66973415) (lf 7328125834763272) (lf 66973415) (lf 66973415))) (node (node (lf 20003) (lf 16519569137736) (lf 15968178829368) (lf 20003)) (node (lf 49903792) (lf 26862446622) (lf 49903792) (lf 49903792)) (node (lf 120551) (lf 8458293068470330) (lf 120551) (lf 120551)) (node (lf 206083) (lf 6274107029604364) (lf 206083) (lf 206083))) (node (node (lf 8200149547) (lf 33317469200) (lf 8200149547) (lf 8200149547)) (node (lf 61710027) (lf 14591636564012) (lf 61710027) (lf 61710027)) (node (lf 65397481) (lf 14596210468942) (lf 65397481) (lf 65397481)) (node (lf 201017) (lf 7329638468569102) (lf 201017) (lf 201017))))) (node (node (node (node (lf 75397) (lf 214345) (lf 6909075267811342) (lf 75397)) (node (lf 31856089771) (lf 25189392) (lf 31856089771) (lf 31856089771)) (node (lf 31867642573) (lf 8738529217639468) (lf 31867642573) (lf 31867642573)) (node (lf 16806894157) (lf 8953901428043860) (lf 16806894157) (lf 16806894157))) (node (node (lf 37558923) (lf 42756112) (lf 7330466055086116) (lf 37558923)) (node (lf 32664022707) (lf 24979717144) (lf 32664022707) (lf 32664022707)) (node (lf 109267) (lf 16520084232238) (lf 109267) (lf 109267)) (node (lf 32408707761) (lf 15349720840234) (lf 32408707761) (lf 32408707761))) (node (node (lf 8139287) (lf 51181614) (lf 8316591358901290) (lf 8139287)) (node (lf 25684694683) (lf 16520084232216) (lf 25684694683) (lf 25684694683)) (node (lf 113355) (lf 17486992433204) (lf 113355) (lf 113355)) (node (lf 33356411) (lf 6697143594672136) (lf 33356411) (lf 33356411))) (node (node (lf 10351222038742022) (lf 28505339988) (lf 8319479992864828) (lf 10351222038742022)) (node (lf 8036082504795268) (lf 17069305270302) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 62247653) (lf 8953897938382906) (lf 62247653) (lf 62247653)) (node (lf 205077) (lf 8385581687526412) (lf 205077) (lf 205077)))) (node (node (node (lf 18092549) (lf 211297) (lf 6625951826855956) (lf 18092549)) (node (lf 8315629705185420) (lf 12806265531408) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 6020121941324106766) (lf 7473266202549292) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 16524545464492) (lf 15349711927304) (lf 16524545464492) (lf 16524545464492))) (node (node (lf 9434640309819908) (lf 25007256600) (lf 8175715625236516) (lf 9434640309819908)) (node (lf 8202250789) (lf 16515789248536) (lf 8202250789) (lf 8202250789)) (node (lf 8599858840176788) (lf 34124382254) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 125557) (lf 14525089216562) (lf 125557) (lf 125557))) (node (node (lf 79499) (lf 34142485556) (lf 6909079831214128) (lf 79499)) (node (lf 11126790997698604) (lf 17074673999896) (lf 11126790997698604) (lf 11126790997698604)) (node (lf 32817757) (lf 8458292531599414) (lf 32817757) (lf 32817757)) (node (lf 130687) (lf 8386818101245960) (lf 130687) (lf 130687))) (node (node (lf 23665920136) (lf 32244817987) (lf 23665920136) (lf 23665920136)) (node (lf 14112033289) (lf 17483234322462) (lf 14112033289) (lf 14112033289)) (node (lf 64869095) (lf 16519547371592) (lf 64869095) (lf 64869095)) (node (lf 204069) (lf 8315762698642444) (lf 204069) (lf 204069)))) (node (node (node (lf 51726981) (lf 200045) (lf 8174888844025876) (lf 51726981)) (node (lf 14910510631) (lf 26868748304) (lf 14910510631) (lf 14910510631)) (node (lf 107089) (lf 17065548247084) (lf 107089) (lf 107089)) (node (lf 34288291535) (lf 16247763818508) (lf 34288291535) (lf 34288291535))) (node (node (lf 27686409350) (lf 26894700574) (lf 6909078489036838) (lf 27686409350)) (node (lf 5588619561984085014) (lf 27400366104) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 126675) (lf 16517668303924) (lf 126675) (lf 126675)) (node (lf 32946899156) (lf 5216926054750216) (lf 32946899156) (lf 32946899156))) (node (node (lf 49621645) (lf 16517681700922) (lf 8386823738390578) (lf 49621645)) (node (lf 17062194735) (lf 23117977630) (lf 17062194735) (lf 17062194735)) (node (lf 54885) (lf 8953347645694006) (lf 54885) (lf 54885)) (node (lf 33350241) (lf 5780426305054732) (lf 33350241) (lf 33350241))) (node (node (lf 5372024290913567754) (lf 27669311504) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 31327621769) (lf 14179318127660) (lf 31327621769) (lf 31327621769)) (node (lf 33483510503) (lf 8951426453121100) (lf 33483510503) (lf 33483510503)) (node (lf 203057) (lf 8316587332369420) (lf 203057) (lf 203057)))) (node (node (node (lf 70153) (lf 219513) (lf 8319474624155668) (lf 70153)) (node (lf 10703752285149200) (lf 16521157978128) (lf 10703752285149200) (lf 10703752285149200)) (node (lf 15187876369) (lf 24460160046) (lf 15187876369) (lf 15187876369)) (node (lf 29679153) (lf 14523743364132) (lf 29679153) (lf 29679153))) (node (node (lf 9575653213214728) (lf 17068647837740) (lf 6908391831135274) (lf 9575653213214728)) (node (lf 21456597838872) (lf 14181197181976) (lf 21456597838872) (lf 21456597838872)) (node (lf 25473561) (lf 27412961332) (lf 25473561) (lf 25473561)) (node (lf 127609) (lf 6624850704607240) (lf 127609) (lf 127609))) (node (node (lf 85667) (lf 17481641819208) (lf 16244131530808) (lf 85667)) (node (lf 102083) (lf 32241641502) (lf 102083) (lf 102083)) (node (lf 120515) (lf 8458430507424826) (lf 120515) (lf 120515)) (node (lf 222127) (lf 7329638200133644) (lf 222127) (lf 222127))) (node (node (lf 6051088909) (lf 23099103248) (lf 6051088909) (lf 6051088909)) (node (lf 10891859469) (lf 23117981740) (lf 10891859469) (lf 10891859469)) (node (lf 120427) (lf 27681407054) (lf 120427) (lf 120427)) (node (lf 199997) (lf 7329775907523598) (lf 199997) (lf 199997))))) (node (node (node (node (lf 75399) (lf 215375) (lf 8386818906552334) (lf 75399)) (node (lf 31859235499) (lf 34124356624) (lf 31859235499) (lf 31859235499)) (node (lf 31863442061) (lf 7472853885685804) (lf 31863442061) (lf 31863442061)) (node (lf 6561611630829422636) (lf 17486992433248) (lf 6561611630829422636) (lf 6561611630829422636))) (node (node (lf 40705675) (lf 27700010000) (lf 6626916047021092) (lf 40705675)) (node (lf 16655124874386) (lf 25181208) (lf 16655124874386) (lf 16655124874386)) (node (lf 109141) (lf 27674057774) (lf 109141) (lf 109141)) (node (lf 16593399685296) (lf 15971283161130) (lf 16593399685296) (lf 16593399685296))) (node (node (lf 48049799) (lf 25007256628) (lf 6626917657633840) (lf 48049799)) (node (lf 6697975103968410) (lf 17070110579736) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 128735) (lf 7049680686969910) (lf 128735) (lf 128735)) (node (lf 66975467) (lf 6908387267732488) (lf 66975467) (lf 66975467))) (node (node (lf 31052353159) (lf 32255041632) (lf 8601229849581628) (lf 31052353159)) (node (lf 20746823) (lf 27405621278) (lf 20746823) (lf 20746823)) (node (lf 64346853) (lf 8458294947518536) (lf 64346853) (lf 64346853)) (node (lf 214297) (lf 6626775386841100) (lf 214297) (lf 214297)))) (node (node (node (lf 9710085) (lf 220075) (lf 6274520420209684) (lf 9710085)) (node (lf 6589011495) (lf 17066889341968) (lf 6589011495) (lf 6589011495)) (node (lf 32132931275) (lf 14591639726124) (lf 32132931275) (lf 32132931275)) (node (lf 17075330639) (lf 14521858017292) (lf 17075330639) (lf 17075330639))) (node (node (lf 53811845) (lf 51167256) (lf 8316590553594916) (lf 53811845)) (node (lf 15718443557) (lf 13655064) (lf 15718443557) (lf 15718443557)) (node (lf 45591) (lf 33318563886) (lf 45591) (lf 45591)) (node (lf 16808995381) (lf 14525360274492) (lf 16808995381) (lf 16808995381))) (node (node (lf 79509) (lf 16517144830006) (lf 8386823469955120) (lf 79509)) (node (lf 49641133) (lf 17488066179096) (lf 49641133) (lf 49641133)) (node (lf 58043085) (lf 8458429970553910) (lf 58043085) (lf 58043085)) (node (lf 34291441343) (lf 8387367857063944) (lf 34291441343) (lf 34291441343))) (node (node (lf 31184735368) (lf 33337178232) (lf 31184735368) (lf 31184735368)) (node (lf 5912387943877872648) (lf 34124382238) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 62770887) (lf 8742243827507272) (lf 62770887) (lf 62770887)) (node (lf 200999) (lf 13487825776652) (lf 200999) (lf 200999)))) (node (node (node (lf 10231303) (lf 197999) (lf 6626913899537428) (lf 10231303)) (node (lf 8468057615) (lf 14183613110288) (lf 8468057615) (lf 8468057615)) (node (lf 10892384785) (lf 24979728430) (lf 10892384785) (lf 10892384785)) (node (lf 17487022118094) (lf 15349713500174) (lf 17487022118094) (lf 17487022118094))) (node (node (lf 6581132813) (lf 51167262) (lf 8386822127777830) (lf 6581132813)) (node (lf 33201942183) (lf 33317480472) (lf 33201942183) (lf 33201942183)) (node (lf 114327) (lf 14045636759604) (lf 114327) (lf 114327)) (node (lf 31780407) (lf 9638995040264) (lf 31780407) (lf 31780407))) (node (node (lf 15143558260876) (lf 25007290426) (lf 8317004749506610) (lf 15143558260876)) (node (lf 50165431) (lf 24979725342) (lf 50165431) (lf 50165431)) (node (lf 52803) (lf 7261749530628154) (lf 52803) (lf 52803)) (node (lf 31777377) (lf 10189287729164) (lf 31777377) (lf 31777377))) (node (node (lf 31590274699) (lf 32518160) (lf 31590274699) (lf 31590274699)) (node (lf 8177644761352328) (lf 17065547160620) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 61198025) (lf 17482160586828) (lf 61198025) (lf 61198025)) (node (lf 199987) (lf 8601223407130636) (lf 199987) (lf 199987)))) (node (node (node (lf 9290325648739332) (lf 213919) (lf 6204153822991396) (lf 9290325648739332)) (node (lf 63267501) (lf 32241664016) (lf 63267501) (lf 63267501)) (node (lf 15192072721) (lf 24989692974) (lf 15192072721) (lf 15192072721)) (node (lf 29678129) (lf 14525085546532) (lf 29678129) (lf 29678129))) (node (node (lf 47000211) (lf 51144750) (lf 12942094397482) (lf 47000211)) (node (lf 8202774059) (lf 17067426214936) (lf 8202774059) (lf 8202774059)) (node (lf 56994505) (lf 27681397812) (lf 56994505) (lf 56994505)) (node (lf 16271069753) (lf 7329637663262728) (lf 16271069753) (lf 16271069753))) (node (node (lf 10277415978025988) (lf 17069861826636) (lf 8175856285416508) (lf 10277415978025988)) (node (lf 5840189336936548930) (lf 12806265531422) (lf 5840189336936548930) (lf 5840189336936548930)) (node (lf 100003) (lf 14593518774330) (lf 100003) (lf 100003)) (node (lf 206089) (lf 11426238319628) (lf 206089) (lf 206089))) (node (node (lf 14641550861) (lf 14041878648848) (lf 14641550861) (lf 14641550861)) (node (lf 14651005453) (lf 7190141956287532) (lf 14651005453) (lf 14651005453)) (node (lf 62773995) (lf 8953350866919502) (lf 62773995) (lf 62773995)) (node (lf 197951) (lf 7330050785432590) (lf 197951) (lf 197951)))))) (node (node (node (node (node (lf 5637) (lf 200005) (lf 6626913094231054) (lf 5637)) (node (lf 14645748269) (lf 17065547159568) (lf 14645748269) (lf 14645748269)) (node (lf 31864494795) (lf 12530062748716) (lf 31864494795) (lf 31864494795)) (node (lf 62772939) (lf 17070915895380) (lf 62772939) (lf 62772939))) (node (node (lf 52761223) (lf 219519) (lf 7330053738222628) (lf 52761223)) (node (lf 7395894803) (lf 32244817936) (lf 7395894803) (lf 7395894803)) (node (lf 32401365705) (lf 14183076237358) (lf 32401365705) (lf 32401365705)) (node (lf 32409246417) (lf 14525086070822) (lf 32409246417) (lf 32409246417))) (node (node (lf 11422411283) (lf 27700010030) (lf 6697972791801898) (lf 11422411283)) (node (lf 25416263339) (lf 26868748312) (lf 25416263339) (lf 25416263339)) (node (lf 63069) (lf 28486707252) (lf 63069) (lf 63069)) (node (lf 17144231350488) (lf 11700579357704) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 60119717) (lf 16520374444110) (lf 8317006091683900) (lf 60119717)) (node (lf 30789702341) (lf 24989692958) (lf 30789702341) (lf 30789702341)) (node (lf 27576901) (lf 17067426234426) (lf 27576901) (lf 27576901)) (node (lf 206093) (lf 6274519346467852) (lf 206093) (lf 206093)))) (node (node (node (lf 99979) (lf 212309) (lf 8317824551395342) (lf 99979)) (node (lf 31856089741) (lf 27669325840) (lf 31856089741) (lf 31856089741)) (node (lf 8318658068976780) (lf 8950597524426796) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 32408718029) (lf 8953905186140272) (lf 32408718029) (lf 32408718029))) (node (node (lf 72205) (lf 42792976) (lf 14315683868708) (lf 72205)) (node (lf 15718443571) (lf 23099103256) (lf 15718443571) (lf 15718443571)) (node (lf 32940337861) (lf 28479367214) (lf 32940337861) (lf 32940337861)) (node (lf 64875251) (lf 29976719408) (lf 64875251) (lf 64875251))) (node (node (lf 9857679021583380) (lf 51167284) (lf 8597242509288496) (lf 9857679021583380)) (node (lf 8809174868251802) (lf 17070915889176) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 128715) (lf 8949636793922614) (lf 128715) (lf 128715)) (node (lf 32831085) (lf 12937530994696) (lf 32831085) (lf 32831085))) (node (node (lf 46485129) (lf 51181664) (lf 46485129) (lf 46485129)) (node (lf 60661447) (lf 27674057758) (lf 60661447) (lf 60661447)) (node (lf 60132005) (lf 8458432386473032) (lf 60132005) (lf 60132005)) (node (lf 215327) (lf 8315625259687948) (lf 215327) (lf 215327)))) (node (node (node (lf 43324037) (lf 199017) (lf 8315214016566292) (lf 43324037)) (node (lf 6589009423) (lf 16517668303888) (lf 6589009423) (lf 6589009423)) (node (lf 32132404879) (lf 16515789275180) (lf 32132404879) (lf 32132404879)) (node (lf 6597218146260130862) (lf 15348102357004) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 6316368399) (lf 34134096920) (lf 11704605889574) (lf 6316368399)) (node (lf 15717386773) (lf 32241638424) (lf 15717386773) (lf 15717386773)) (node (lf 6165082517612825622) (lf 14043220831284) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 6705727369733253172) (lf 16247776401468) (lf 6705727369733253172) (lf 6705727369733253172))) (node (node (lf 49624717) (lf 17479217511478) (lf 8600953361059888) (lf 49624717)) (node (lf 8471211567) (lf 13766999693342) (lf 8471211567) (lf 8471211567)) (node (lf 65119) (lf 14592989243446) (lf 65119) (lf 65119)) (node (lf 17556546632894) (lf 5780013988191244) (lf 17556546632894) (lf 17556546632894))) (node (node (lf 14373640747) (lf 7876624) (lf 14373640747) (lf 14373640747)) (node (lf 29180138181) (lf 17488066179102) (lf 29180138181) (lf 29180138181)) (node (lf 119401) (lf 17481623730248) (lf 119401) (lf 119401)) (node (lf 197931) (lf 6697968765270028) (lf 197931) (lf 197931)))) (node (node (node (lf 52236935) (lf 200053) (lf 16787446984724) (lf 52236935)) (node (lf 90673) (lf 14596199980048) (lf 90673) (lf 90673)) (node (lf 13040393745) (lf 32532526) (lf 13040393745) (lf 13040393745)) (node (lf 29679213) (lf 14525081352212) (lf 29679213) (lf 29679213))) (node (node (lf 6581131785) (lf 34134096926) (lf 6626779413372970) (lf 6581131785)) (node (lf 16930540702870) (lf 14180660309016) (lf 16930540702870) (lf 16930540702870)) (node (lf 111193) (lf 26876088372) (lf 111193) (lf 111193)) (node (lf 65400503) (lf 9776433994760) (lf 65400503) (lf 65400503))) (node (node (lf 10069198377856014) (lf 14183106911304) (lf 8601228507404338) (lf 10069198377856014)) (node (lf 97981) (lf 34124356638) (lf 97981) (lf 97981)) (node (lf 124645) (lf 13768892387386) (lf 124645) (lf 124645)) (node (lf 201607) (lf 8595176093132812) (lf 201607) (lf 201607))) (node (node (lf 16105366963338) (lf 28476193808) (lf 16105366963338) (lf 16105366963338)) (node (lf 54368971) (lf 13766999697452) (lf 54368971) (lf 54368971)) (node (lf 65393381) (lf 8953900354302028) (lf 65393381) (lf 65393381)) (node (lf 214327) (lf 5992632319232014) (lf 214327) (lf 214327))))) (node (node (node (node (lf 4650039322884967428) (lf 209221) (lf 16236883767310) (lf 4650039322884967428)) (node (lf 14641547789) (lf 24441805840) (lf 14641547789) (lf 14641547789)) (node (lf 31863445133) (lf 7471891813004332) (lf 31863445133) (lf 31863445133)) (node (lf 8812479994762410) (lf 16521161138260) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 11278859) (lf 51130384) (lf 12116654317604) (lf 11278859)) (node (lf 5516420955310679586) (lf 34124396560) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 32267148488) (lf 17481623703598) (lf 32267148488) (lf 32267148488)) (node (lf 32409232049) (lf 14523744937002) (lf 32409232049) (lf 32409232049))) (node (node (lf 55913107) (lf 32263430190) (lf 8316453919946794) (lf 55913107)) (node (lf 25684698795) (lf 17481623703576) (lf 25684698795) (lf 25684698795)) (node (lf 63003) (lf 34124382260) (lf 63003) (lf 63003)) (node (lf 33484820696) (lf 7330049980126216) (lf 33484820696) (lf 33484820696))) (node (node (lf 10347922430116870) (lf 27700033614) (lf 8317830725410876) (lf 10347922430116870)) (node (lf 28642216581) (lf 14045636759582) (lf 28642216581) (lf 28642216581)) (node (lf 30722629) (lf 16517671477306) (lf 30722629) (lf 30722629)) (node (lf 220433) (lf 6907838048785420) (lf 220433) (lf 220433)))) (node (node (node (lf 3412485) (lf 214359) (lf 6203739358644244) (lf 3412485)) (node (lf 31859235469) (lf 33317480464) (lf 31859235469) (lf 31859235469)) (node (lf 10892383815) (lf 8739766168229932) (lf 10892383815) (lf 10892383815)) (node (lf 16524545476812) (lf 14522662278152) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 9434636550935556) (lf 23128201240) (lf 6697971986495524) (lf 9434636550935556)) (node (lf 7126927893) (lf 14179318126616) (lf 7126927893) (lf 7126927893)) (node (lf 8600134121530564) (lf 32241664046) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 64874163) (lf 15349722413104) (lf 64874163) (lf 64874163))) (node (node (lf 79387) (lf 42793012) (lf 16241447170096) (lf 79387)) (node (lf 16793237037) (lf 33317503000) (lf 16793237037) (lf 16793237037)) (node (lf 113245) (lf 13768355516470) (lf 113245) (lf 113245)) (node (lf 32815677) (lf 7331286930716680) (lf 32815677) (lf 32815677))) (node (node (lf 61170341) (lf 17074693664880) (lf 61170341) (lf 61170341)) (node (lf 14112034373) (lf 28479367198) (lf 14112034373) (lf 14112034373)) (node (lf 27577895) (lf 8740319682144328) (lf 27577895) (lf 27577895)) (node (lf 198949) (lf 6626912825795596) (lf 198949) (lf 198949)))) (node (node (node (lf 51714693) (lf 207209) (lf 6626776460582932) (lf 51714693)) (node (lf 14911036943) (lf 14045636759568) (lf 14911036943) (lf 14911036943)) (node (lf 8389164252632206) (lf 8742240069410860) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 32409243343) (lf 14525347691532) (lf 32409243343) (lf 32409243343))) (node (node (lf 4866635141830415366) (lf 42756126) (lf 12941557526566) (lf 4866635141830415366)) (node (lf 7664854567) (lf 24441808920) (lf 7664854567) (lf 7664854567)) (node (lf 126681) (lf 13768878748724) (lf 126681) (lf 126681)) (node (lf 33350345956) (lf 16797532219452) (lf 33350345956) (lf 33350345956))) (node (node (lf 96909) (lf 14044994508858) (lf 16241715605554) (lf 96909)) (node (lf 17062196783) (lf 23110637598) (lf 17062196783) (lf 17062196783)) (node (lf 25475665) (lf 17479207796790) (lf 25475665) (lf 25475665)) (node (lf 33356385) (lf 6624438924614668) (lf 33356385) (lf 33356385))) (node (node (lf 5370334616419582986) (lf 24979714064) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 31325522569) (lf 12804923350060) (lf 31325522569) (lf 31325522569)) (node (lf 12674634408839240) (lf 14595934693452) (lf 12674634408839240) (lf 12674634408839240)) (node (lf 216367) (lf 8316449893414924) (lf 216367) (lf 216367)))) (node (node (node (lf 43855495) (lf 203659) (lf 8386819711858708) (lf 43855495)) (node (lf 15179471377) (lf 27681397776) (lf 15179471377) (lf 15179471377)) (node (lf 10891858449) (lf 14592978742318) (lf 10891858449) (lf 10891858449)) (node (lf 15195755089) (lf 15347303339044) (lf 15195755089) (lf 15195755089))) (node (node (lf 9575649051678728) (lf 26217594924) (lf 8315629286219818) (lf 9575649051678728)) (node (lf 16255314457) (lf 24460160024) (lf 16255314457) (lf 16255314457)) (node (lf 23374361) (lf 27405621300) (lf 23374361) (lf 23374361)) (node (lf 66973367) (lf 5991532002289672) (lf 66973367) (lf 66973367))) (node (node (lf 22051) (lf 26886338632) (lf 16243057784888) (lf 22051)) (node (lf 35395) (lf 27669325854) (lf 35395) (lf 35395)) (node (lf 124647) (lf 8739768047278138) (lf 124647) (lf 124647)) (node (lf 207763) (lf 11288799365132) (lf 207763) (lf 207763))) (node (node (lf 6588487181) (lf 32521232) (lf 6588487181) (lf 6588487181)) (node (lf 54367883) (lf 23110641708) (lf 54367883) (lf 54367883)) (node (lf 63296201) (lf 8951426721556558) (lf 63296201) (lf 63296201)) (node (lf 205113) (lf 8314800894396430) (lf 205113) (lf 205113))))) (node (node (node (node (lf 83589) (lf 212301) (lf 7331287736023054) (lf 83589)) (node (lf 25412589221) (lf 32241638416) (lf 25412589221) (lf 25412589221)) (node (lf 29717011085) (lf 12804940657708) (lf 29717011085) (lf 29717011085)) (node (lf 16806894125) (lf 17483234342996) (lf 16806894125) (lf 16806894125))) (node (node (lf 40704651) (lf 25007256592) (lf 8315628480913444) (lf 40704651)) (node (lf 12806297306258) (lf 26862435352) (lf 12806297306258) (lf 12806297306258)) (node (lf 108227) (lf 27412961326) (lf 108227) (lf 108227)) (node (lf 32407659185) (lf 14525355555882) (lf 32407659185) (lf 32407659185))) (node (node (lf 14430743) (lf 34134096942) (lf 8317828309491754) (lf 14430743)) (node (lf 33738815147) (lf 27412961304) (lf 33738815147) (lf 33738815147)) (node (lf 128733) (lf 33318563892) (lf 128733) (lf 128733)) (node (lf 32831035) (lf 7330462296989704) (lf 32831035) (lf 32831035))) (node (node (lf 5299825684776764422) (lf 17483244043348) (lf 8389848737566780) (lf 5299825684776764422)) (node (lf 8036632260609156) (lf 26876088350) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 64344805) (lf 17479744682042) (lf 64344805) (lf 64344805)) (node (lf 206101) (lf 8596687921632268) (lf 206101) (lf 206101)))) (node (node (node (lf 5511685) (lf 213345) (lf 8314801699702804) (lf 5511685)) (node (lf 8316454742348940) (lf 14592978742288) (lf 8316454742348940) (lf 8316454742348940)) (node (lf 6020685853485732878) (lf 14179322862636) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 16317982808236) (lf 14527762571272) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 45423243) (lf 26221245464) (lf 8316453114640420) (lf 45423243)) (node (lf 8202250773) (lf 17065547159576) (lf 8202250773) (lf 8202250773)) (node (lf 8600133718083732) (lf 17074673999918) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 16271074869) (lf 16247773780018) (lf 16271074869) (lf 16271074869))) (node (node (lf 95899) (lf 14594749278262) (lf 7331292299425840) (lf 95899)) (node (lf 21732013667380) (lf 32244817944) (lf 21732013667380) (lf 21732013667380)) (node (lf 24422989) (lf 14043233425462) (lf 24422989) (lf 24422989)) (node (lf 33353327) (lf 8597924335351816) (lf 33353327) (lf 33353327))) (node (node (lf 31184735396) (lf 32263436400) (lf 31184735396) (lf 31184735396)) (node (lf 14114132489) (lf 32241664030) (lf 14114132489) (lf 14114132489)) (node (lf 61198023) (lf 17069305282632) (lf 61198023) (lf 61198023)) (node (lf 207141) (lf 8597237677450252) (lf 207141) (lf 207141)))) (node (node (node (lf 69127) (lf 203117) (lf 8315626333429780) (lf 69127)) (node (lf 8468059663) (lf 16519547359248) (lf 8468059663) (lf 8468059663)) (node (lf 10892384841) (lf 8953896059334700) (lf 10892384841) (lf 10892384841)) (node (lf 8953355324476622) (lf 14522663851022) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 54075018) (lf 27700010014) (lf 7331290957248550) (lf 54075018)) (node (lf 25683650215) (lf 28476205080) (lf 25683650215) (lf 25683650215)) (node (lf 108183) (lf 17067426214964) (lf 108183) (lf 108183)) (node (lf 33350338772) (lf 5990982246471688) (lf 33350338772) (lf 33350338772))) (node (node (lf 58010253) (lf 16518895689786) (lf 8597929972496434) (lf 58010253)) (node (lf 17062194719) (lf 17477865592862) (lf 17062194719) (lf 17062194719)) (node (lf 58981) (lf 17066890424374) (lf 58981) (lf 58981)) (node (lf 32830065) (lf 5991532539160588) (lf 32830065) (lf 32830065))) (node (node (lf 5372024291182003210) (lf 28476190736) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 8177645701663940) (lf 14591636560940) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 63296231) (lf 16520084242508) (lf 63296231) (lf 63296231)) (node (lf 204081) (lf 8317824282959884) (lf 204081) (lf 204081)))) (node (node (node (lf 3359904263) (lf 199555) (lf 8601224480872468) (lf 3359904263)) (node (lf 20905766181904) (lf 17070915889168) (lf 20905766181904) (lf 20905766181904)) (node (lf 15192072777) (lf 17479207775278) (lf 15192072777) (lf 15192072777)) (node (lf 29678185) (lf 15348377084964) (lf 29678185) (lf 29678185))) (node (node (lf 75283) (lf 23128242220) (lf 8175029235770410) (lf 75283)) (node (lf 95803) (lf 14593515615256) (lf 95803) (lf 95803)) (node (lf 31765065) (lf 17482160576564) (lf 31765065) (lf 31765065)) (node (lf 31780409) (lf 7328538151626760) (lf 31780409) (lf 31780409))) (node (node (lf 87715) (lf 14595952257100) (lf 16248963387448) (lf 87715)) (node (lf 104131) (lf 33317480478) (lf 104131) (lf 104131)) (node (lf 120483) (lf 8739905486232634) (lf 120483) (lf 120483)) (node (lf 198921) (lf 8174063136557068) (lf 198921) (lf 198921))) (node (node (lf 14641550885) (lf 12530044393488) (lf 14641550885) (lf 14641550885)) (node (lf 14651005509) (lf 17477865596972) (lf 14651005509) (lf 14651005509)) (node (lf 29153899) (lf 17482429022286) (lf 29153899) (lf 29153899)) (node (lf 203069) (lf 8314938333350926) (lf 203069) (lf 203069))))) (node (node (node (node (lf 83591) (lf 216399) (lf 8597925140658190) (lf 83591)) (node (lf 31855040141) (lf 24441808912) (lf 31855040141) (lf 31855040141)) (node (lf 31867640461) (lf 13767005999148) (lf 31867640461) (lf 31867640461)) (node (lf 6561189211801688108) (lf 33318563936) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 44899979) (lf 42778640) (lf 8315765919867940) (lf 44899979)) (node (lf 8527424342803602) (lf 32241630232) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 15725791765) (lf 16520352668718) (lf 15725791765) (lf 15725791765)) (node (lf 16593398636720) (lf 16246161070122) (lf 16593398636720) (lf 16593398636720))) (node (node (lf 24467285126) (lf 27423184948) (lf 6908392636441648) (lf 24467285126)) (node (lf 8809175004832938) (lf 27681397784) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 114331) (lf 12806275494966) (lf 114331) (lf 114331)) (node (lf 66975419) (lf 7330599735944200) (lf 66975419) (lf 66975419))) (node (node (lf 15829951136902) (lf 32241664067) (lf 8601367288536124) (lf 15829951136902)) (node (lf 5876288089845695494) (lf 16520084232222) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 62245573) (lf 8739769926326344) (lf 62245573) (lf 62245573)) (node (lf 218393) (lf 6697144131543052) (lf 218393) (lf 218393)))) (node (node (node (lf 18098693) (lf 221537) (lf 11702189970452) (lf 18098693)) (node (lf 8468586027) (lf 24460160016) (lf 8468586027) (lf 8468586027)) (node (lf 28105873039) (lf 8458840945240108) (lf 28105873039) (lf 28105873039)) (node (lf 15195741743) (lf 15346491738124) (lf 15195741743) (lf 15195741743))) (node (node (lf 53828237) (lf 32263430168) (lf 8317827504185380) (lf 53828237)) (node (lf 15718443541) (lf 24441805848) (lf 15718443541) (lf 15718443541)) (node (lf 42567) (lf 17488066179118) (lf 42567) (lf 42567)) (node (lf 16271059509) (lf 14527776202812) (lf 16271059509) (lf 16271059509))) (node (node (lf 79501) (lf 16518894641206) (lf 8597929704060976) (lf 79501)) (node (lf 96955) (lf 34124396568) (lf 96955) (lf 96955)) (node (lf 113365) (lf 14180672379958) (lf 113365) (lf 113365)) (node (lf 34290392767) (lf 8177086256685064) (lf 34290392767) (lf 34290392767))) (node (node (lf 31184734344) (lf 17488075881592) (lf 31184734344) (lf 31184734344)) (node (lf 5912387943877871624) (lf 17074673999902) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 62770855) (lf 16519550525512) (lf 62770855) (lf 62770855)) (node (lf 202023) (lf 14312462643212) (lf 202023) (lf 202023)))) (node (node (node (lf 10235399) (lf 205711) (lf 8315763772384276) (lf 10235399)) (node (lf 14914706983) (lf 27405621264) (lf 14914706983) (lf 14914706983)) (node (lf 13040393801) (lf 27669325870) (lf 13040393801) (lf 13040393801)) (node (lf 17487022116046) (lf 16385203297294) (lf 17487022116046) (lf 17487022116046))) (node (node (lf 10876100109) (lf 32263430174) (lf 8597928361883686) (lf 10876100109)) (node (lf 13081309170838) (lf 32532504) (lf 13081309170838) (lf 13081309170838)) (node (lf 126663) (lf 14183076237364) (lf 126663) (lf 126663)) (node (lf 33353271) (lf 6624300948789256) (lf 33353271) (lf 33353271))) (node (node (lf 8463857175) (lf 26221279290) (lf 8177091893829682) (lf 8463857175)) (node (lf 66944699) (lf 25189406) (lf 66944699) (lf 66944699)) (node (lf 58987) (lf 7472855764734010) (lf 58987) (lf 58987)) (node (lf 26405223067760) (lf 6624851241478156) (lf 26405223067760) (lf 26405223067760))) (node (node (lf 12804953031818) (lf 34124345360) (lf 12804953031818) (lf 12804953031818)) (node (lf 8177645701663880) (lf 23117978668) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 33483510501) (lf 8742244364378188) (lf 33483510501) (lf 33483510501)) (node (lf 202035) (lf 10189556164622) (lf 202035) (lf 202035)))) (node (node (node (lf 9293624183622660) (lf 210303) (lf 6274522567693348) (lf 9293624183622660)) (node (lf 63267501) (lf 33317502992) (lf 63267501) (lf 63267501)) (node (lf 6056784125626454032) (lf 16517668303918) (lf 6056784125626454032) (lf 6056784125626454032)) (node (lf 29676113) (lf 15349719267364) (lf 29676113) (lf 29676113))) (node (node (lf 47003283) (lf 25007256622) (lf 13491852308522) (lf 47003283)) (node (lf 8471209515) (lf 24997032984) (lf 8471209515) (lf 8471209515)) (node (lf 65385173) (lf 17482429013044) (lf 65385173) (lf 65385173)) (node (lf 31773241) (lf 6626087655197704) (lf 31773241) (lf 31773241))) (node (node (lf 10280715588487714) (lf 27423209548) (lf 8316593774820412) (lf 10280715588487714)) (node (lf 5840188786643076100) (lf 24452819998) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 8530729332999330) (lf 8458842824288314) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 208137) (lf 6626088192068620) (lf 208137) (lf 208137))) (node (node (lf 8200149541) (lf 14179318126608) (lf 8200149541) (lf 8200149541)) (node (lf 14649952781) (lf 7471616935095340) (lf 14649952781) (lf 14649952781)) (node (lf 65919723) (lf 17070111649870) (lf 65919723) (lf 65919723)) (node (lf 201023) (lf 8315213211259918) (lf 201023) (lf 201023)))))) (node (node (node (node (node (lf 34309) (lf 202053) (lf 8175025477673998) (lf 34309)) (node (lf 14642600461) (lf 23117977616) (lf 14642600461) (lf 14642600461)) (node (lf 28105348749) (lf 8949360573836332) (lf 28105348749) (lf 28105348749)) (node (lf 62772907) (lf 28486713428) (lf 62772907) (lf 62772907))) (node (node (lf 26879528068) (lf 221567) (lf 8315216164049956) (lf 26879528068)) (node (lf 15449483827) (lf 17486992433168) (lf 15449483827) (lf 15449483827)) (node (lf 28105611464) (lf 26868748334) (lf 28105611464) (lf 28105611464)) (node (lf 32409246385) (lf 15349719791654) (lf 32409246385) (lf 32409246385))) (node (node (lf 11422413333) (lf 42778670) (lf 6909079025907754) (lf 11422413333)) (node (lf 25416263323) (lf 16519547359256) (lf 25416263323) (lf 25416263323)) (node (lf 47643) (lf 32241664052) (lf 47643) (lf 47643)) (node (lf 33484826856) (lf 6626362533106696) (lf 33484826856) (lf 33484826856))) (node (node (lf 15691169481860) (lf 17070121873486) (lf 8387374836385852) (lf 15691169481860)) (node (lf 30791799493) (lf 17067426214942) (lf 30791799493) (lf 30791799493)) (node (lf 27576869) (lf 24997052474) (lf 27576869) (lf 27576869)) (node (lf 197903) (lf 11701116228620) (lf 197903) (lf 197903)))) (node (node (node (lf 99987) (lf 218453) (lf 8388193296097294) (lf 99987)) (node (lf 25412586125) (lf 28476205072) (lf 25412586125) (lf 25412586125)) (node (lf 8318657665534092) (lf 7262022529488940) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 32408717997) (lf 17486992439408) (lf 32408717997) (lf 32408717997))) (node (node (lf 10339228171) (lf 51181584) (lf 15964957601828) (lf 10339228171)) (node (lf 8201201189) (lf 12530044393496) (lf 8201201189) (lf 8201201189)) (node (lf 32940337813) (lf 16521157978158) (lf 32940337813) (lf 32940337813)) (node (lf 65923827) (lf 12942905735216) (lf 65923827) (lf 65923827))) (node (node (lf 5047131659050690568) (lf 32263430196) (lf 12942899703856) (lf 5047131659050690568)) (node (lf 96829) (lf 28486707224) (lf 96829) (lf 96829)) (node (lf 104091) (lf 7261748993757238) (lf 104091) (lf 104091)) (node (lf 32828013) (lf 14311925772296) (lf 32828013) (lf 32828013))) (node (node (lf 61170343) (lf 34134096992) (lf 61170343) (lf 61170343)) (node (lf 54365831) (lf 17070110579742) (lf 54365831) (lf 54365831)) (node (lf 118375) (lf 8739907365280840) (lf 118375) (lf 118375)) (node (lf 217375) (lf 8385994004389900) (lf 217375) (lf 217375)))) (node (node (node (lf 51712645) (lf 201065) (lf 8596688995374100) (lf 51712645)) (node (lf 14911036967) (lf 17067426214928) (lf 14911036967) (lf 14911036967)) (node (lf 32132402831) (lf 17065547186220) (lf 32132402831) (lf 32132402831)) (node (lf 34288819947) (lf 29967282188) (lf 34288819947) (lf 34288819947))) (node (node (lf 10611335695) (lf 34142485528) (lf 6626366559638566) (lf 10611335695)) (node (lf 5552520258781471764) (lf 33317477400) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 111315) (lf 24452820020) (lf 111315) (lf 111315)) (node (lf 33484564181) (lf 16383604743228) (lf 33484564181) (lf 33484564181))) (node (node (lf 76429) (lf 17480967322678) (lf 8601228238968880) (lf 76429)) (node (lf 8471211551) (lf 14041878648862) (lf 8471211551) (lf 8471211551)) (node (lf 48671) (lf 16517131452470) (lf 48671) (lf 48671)) (node (lf 8989227831901374) (lf 5850382732893196) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 7931188747) (lf 23096995856) (lf 7931188747) (lf 7931188747)) (node (lf 31327621829) (lf 34124396574) (lf 31327621829) (lf 31327621829)) (node (lf 6489413298765219912) (lf 14183617829964) (lf 6489413298765219912) (lf 6489413298765219912)) (node (lf 199979) (lf 6909074999375884) (lf 199979) (lf 199979)))) (node (node (node (lf 39657095) (lf 202101) (lf 6909076073117716) (lf 39657095)) (node (lf 6589012497) (lf 27674057744) (lf 6589012497) (lf 6589012497)) (node (lf 15187877393) (lf 34124359726) (lf 15187877393) (lf 15187877393)) (node (lf 15195757137) (lf 15350788818964) (lf 15195757137) (lf 15195757137))) (node (node (lf 10876099081) (lf 34142485534) (lf 6697148158074922) (lf 10876099081)) (node (lf 7664855577) (lf 24452819992) (lf 7664855577) (lf 7664855577)) (node (lf 25473621) (lf 17481623703604) (lf 25473621) (lf 25473621)) (node (lf 66973427) (lf 6624438387743752) (lf 66973427) (lf 66973427))) (node (node (lf 5155429569463331854) (lf 26894712904) (lf 13494268229688) (lf 5155429569463331854)) (node (lf 97969) (lf 24441808926) (lf 97969) (lf 97969)) (node (lf 117443) (lf 8950599403475002) (lf 117443) (lf 117443)) (node (lf 203659) (lf 5992632050796556) (lf 203659) (lf 203659))) (node (node (lf 88621) (lf 25181200) (lf 88621) (lf 88621)) (node (lf 61709003) (lf 14041878652972) (lf 61709003) (lf 61709003)) (node (lf 61197001) (lf 17482160601164) (lf 61197001) (lf 61197001)) (node (lf 219447) (lf 6203738553337870) (lf 219447) (lf 219447))))) (node (node (node (node (lf 69253) (lf 206151) (lf 16786641678350) (lf 69253)) (node (lf 14645746189) (lf 24979725328) (lf 14645746189) (lf 14645746189)) (node (lf 31864494789) (lf 12804933317676) (lf 31864494789) (lf 31864494789)) (node (lf 121453) (lf 8953351672225876) (lf 121453) (lf 121453))) (node (node (lf 11279883) (lf 51133456) (lf 6626778608066596) (lf 11279883)) (node (lf 5516420680164066322) (lf 23096998936) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 32267147464) (lf 14595931543598) (lf 32267147464) (lf 32267147464)) (node (lf 32408720081) (lf 28364533802) (lf 32408720081) (lf 32408720081))) (node (node (lf 55913093) (lf 33337176110) (lf 8386822664648746) (lf 55913093)) (node (lf 25684698779) (lf 14595931543576) (lf 25684698779) (lf 25684698779)) (node (lf 6237280849675981850) (lf 17074673999924) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 33484296408) (lf 6274931126460424) (lf 33484296408) (lf 33484296408))) (node (node (lf 10351222040579618) (lf 17482447125582) (lf 8388199470112828) (lf 10351222040579618)) (node (lf 8036632798268098) (lf 26868748318) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 30722597) (lf 8953348182564922) (lf 30722597) (lf 30722597)) (node (lf 198933) (lf 7330050516997132) (lf 198933) (lf 198933)))) (node (node (node (lf 5509637) (lf 212315) (lf 6274108103346196) (lf 5509637)) (node (lf 6626779844921484) (lf 32532496) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 14919441935) (lf 14041891248172) (lf 14919441935) (lf 14919441935)) (node (lf 16524545476780) (lf 15348369744904) (lf 16524545476780) (lf 16524545476780))) (node (node (lf 4830535838627795972) (lf 26217568280) (lf 6909078220601380) (lf 4830535838627795972)) (node (lf 15717393957) (lf 14591636559896) (lf 15717393957) (lf 15717393957)) (node (lf 7755433910044820) (lf 33317503022) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 65922739) (lf 16246162642992) (lf 65922739) (lf 65922739))) (node (node (lf 15482395) (lf 51181620) (lf 16791205081136) (lf 15482395)) (node (lf 16793233965) (lf 32555032) (lf 16793233965) (lf 16793233965)) (node (lf 25475669) (lf 7473130105772086) (lf 25475669) (lf 25475669)) (node (lf 16807942717) (lf 8175711867140104) (lf 16807942717) (lf 16807942717))) (node (node (lf 61164169) (lf 32244817955) (lf 61164169) (lf 61164169)) (node (lf 14114132549) (lf 17070915889182) (lf 14114132549) (lf 14114132549)) (node (lf 29150759) (lf 14595405162568) (lf 29150759) (lf 29150759)) (node (lf 199973) (lf 6908387804603404) (lf 199973) (lf 199973)))) (node (node (node (lf 43330181) (lf 209257) (lf 6697145205284884) (lf 43330181)) (node (lf 8468059687) (lf 14183076237328) (lf 8468059687) (lf 8468059687)) (node (lf 8389164252630158) (lf 16515792429100) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 34288819919) (lf 15349981412364) (lf 34288819919) (lf 34288819919))) (node (node (lf 37557382) (lf 51144734) (lf 16240104992806) (lf 37557382)) (node (lf 8470687271) (lf 24979728408) (lf 8470687271) (lf 8470687271)) (node (lf 111255) (lf 14043757704244) (lf 111255) (lf 111255)) (node (lf 33350345940) (lf 16247776925758) (lf 33350345940) (lf 33350345940))) (node (node (lf 113293) (lf 14182433463354) (lf 16791473516594) (lf 113293)) (node (lf 17062196767) (lf 16515789248542) (lf 17062196767) (lf 17062196767)) (node (lf 12391577405141072) (lf 8742241411588150) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 33354353) (lf 8313288797461516) (lf 33354353) (lf 33354353))) (node (node (lf 5372024291182269986) (lf 26862432272) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 31329723081) (lf 13766999694380) (lf 31329723081) (lf 31329723081)) (node (lf 12674635349150792) (lf 8740320219015244) (lf 12674635349150792) (lf 12674635349150792)) (node (lf 198961) (lf 8386818638116876) (lf 198961) (lf 198961)))) (node (node (node (lf 52252295) (lf 214393) (lf 8597925945964564) (lf 52252295)) (node (lf 20897309677584) (lf 17482429013008) (lf 20897309677584) (lf 20897309677584)) (node (lf 15192072781) (lf 24452820014) (lf 15192072781) (lf 15192072781)) (node (lf 15195755057) (lf 14523474927652) (lf 15195755057) (lf 15195755057))) (node (node (lf 9575653213215756) (lf 16518892019756) (lf 8597104265027626) (lf 9575653213215756)) (node (lf 21448141334552) (lf 17479207775256) (lf 21448141334552) (lf 21448141334552)) (node (lf 25473609) (lf 16520084232244) (lf 25473609) (lf 25473609)) (node (lf 64868023) (lf 6202638236395528) (lf 64868023) (lf 64868023))) (node (node (lf 26147) (lf 26894727240) (lf 16380497262648) (lf 26147)) (node (lf 36419) (lf 28476205086) (lf 36419) (lf 36419)) (node (lf 118467) (lf 14043770296378) (lf 118467) (lf 118467)) (node (lf 208131) (lf 6625950753114124) (lf 208131) (lf 208131))) (node (node (lf 14642600491) (lf 34124348432) (lf 14642600491) (lf 14642600491)) (node (lf 8247326714725514) (lf 16515789252652) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 65393353) (lf 16520352677966) (lf 65393353) (lf 65393353)) (node (lf 212283) (lf 5992769758186510) (lf 212283) (lf 212283))))) (node (node (node (node (lf 99973) (lf 210255) (lf 8175712672446478) (lf 99973)) (node (lf 23264578189) (lf 33317477392) (lf 23264578189) (lf 23264578189)) (node (lf 31864494733) (lf 8949635451745324) (lf 31864494733) (lf 31864494733)) (node (lf 15195216429) (lf 17074673999968) (lf 15195216429) (lf 15195216429))) (node (node (lf 44898955) (lf 26221245456) (lf 8597103459721252) (lf 44898955)) (node (lf 16655125669538) (lf 27400354840) (lf 16655125669538) (lf 16655125669538)) (node (lf 124627) (lf 17482160576558) (lf 124627) (lf 124627)) (node (lf 16593399697584) (lf 14526160865322) (lf 16593399697584) (lf 16593399697584))) (node (node (lf 14433815) (lf 34142485550) (lf 8601227433662506) (lf 14433815)) (node (lf 25145726619) (lf 17482160576536) (lf 25145726619) (lf 25145726619)) (node (lf 113307) (lf 17488066179124) (lf 113307) (lf 113307)) (node (lf 33355323) (lf 8315624722817032) (lf 33355323) (lf 33355323))) (node (node (lf 48057991) (lf 17483252431956) (lf 8600954971672636) (lf 48057991)) (node (lf 8036632797480068) (lf 17481623703582) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 61196997) (lf 7262026287585352) (lf 61196997) (lf 61196997)) (node (lf 211225) (lf 6274931663331340) (lf 211225) (lf 211225)))) (node (node (node (lf 9705989) (lf 215393) (lf 8596276678510612) (lf 9705989)) (node (lf 8316454338906252) (lf 24452819984) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 6020685853485730830) (lf 8739903607184428) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 16524543891628) (lf 15352396292104) (lf 16524543891628) (lf 16524543891628))) (node (node (lf 53811851) (lf 27700010008) (lf 8386821859342372) (lf 53811851)) (node (lf 15719494197) (lf 23117977624) (lf 15719494197) (lf 15719494197)) (node (lf 45639) (lf 32244817966) (lf 45639) (lf 45639)) (node (lf 16807945781) (lf 28369254456) (lf 16807945781) (lf 16807945781))) (node (node (lf 49100435) (lf 24470405174) (lf 8175717235849264) (lf 49100435)) (node (lf 21732013667372) (lf 17486992433176) (lf 21732013667372) (lf 21732013667372)) (node (lf 32815701) (lf 8950873744513078) (lf 32815701) (lf 32815701)) (node (lf 33349183) (lf 7331424369671176) (lf 33349183) (lf 33349183))) (node (node (lf 15966584522888) (lf 17487010528368) (lf 15966584522888) (lf 15966584522888)) (node (lf 5912387943877872708) (lf 33317503006) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 61197991) (lf 26876100680) (lf 61197991) (lf 61197991)) (node (lf 208165) (lf 12938067865612) (lf 208165) (lf 208165)))) (node (node (node (lf 3936775) (lf 204141) (lf 8597101312237588) (lf 3936775)) (node (lf 14914706987) (lf 26876088336) (lf 14914706987) (lf 14914706987)) (node (lf 13040393805) (lf 17477865633836) (lf 13040393805) (lf 13040393805)) (node (lf 17487022118118) (lf 19080704014) (lf 17487022118118) (lf 17487022118118))) (node (node (lf 54075014) (lf 28505319454) (lf 8175715893671974) (lf 54075014)) (node (lf 33199842983) (lf 25192472) (lf 33199842983) (lf 33199842983)) (node (lf 114375) (lf 24997033012) (lf 114375) (lf 114375)) (node (lf 126583) (lf 6202088480577544) (lf 126583) (lf 126583))) (node (node (lf 58030741) (lf 17067437518906) (lf 7331842323679282) (lf 58030741)) (node (lf 17062190623) (lf 13655070) (lf 17062190623) (lf 17062190623)) (node (lf 54887) (lf 8953897401511990) (lf 54887) (lf 54887)) (node (lf 32830049) (lf 6202638773266444) (lf 32830049) (lf 32830049))) (node (node (lf 25144153739) (lf 25178128) (lf 25144153739) (lf 25144153739)) (node (lf 7614145052117128) (lf 23110638636) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 33481412297) (lf 17069842153548) (lf 33481412297) (lf 33481412297)) (node (lf 207153) (lf 8319473550413836) (lf 207153) (lf 207153)))) (node (node (node (lf 3359904261) (lf 201607) (lf 5992772710976548) (lf 3359904261)) (node (lf 20905766180880) (lf 28486707216) (lf 20905766180880) (lf 20905766180880)) (node (lf 13040390673) (lf 13768878748718) (lf 13040390673) (lf 13040390673)) (node (lf 15195230769) (lf 28362960932) (lf 15195230769) (lf 15195230769))) (node (node (lf 13380115) (lf 26217609260) (lf 8315766725174314) (lf 13380115)) (node (lf 8471737907) (lf 24989692952) (lf 8471737907) (lf 8471737907)) (node (lf 23368217) (lf 27674057780) (lf 23368217) (lf 23368217)) (node (lf 31779433) (lf 8313700577454088) (lf 31779433) (lf 31779433))) (node (node (lf 91811) (lf 14595960645708) (lf 16799258171448) (lf 91811)) (node (lf 100933) (lf 32532510) (lf 100933) (lf 100933)) (node (lf 124611) (lf 14181209250874) (lf 124611) (lf 124611)) (node (lf 200969) (lf 8314800625960972) (lf 200969) (lf 200969))) (node (node (lf 8199099917) (lf 12804923349008) (lf 8199099917) (lf 8199099917)) (node (lf 10891856397) (lf 6556823253969964) (lf 10891856397) (lf 10891856397)) (node (lf 28628523) (lf 8742244632813646) (lf 28628523) (lf 28628523)) (node (lf 205117) (lf 6204150870201358) (lf 205117) (lf 205117))))) (node (node (node (node (lf 99975) (lf 221519) (lf 7331425174977550) (lf 99975)) (node (lf 25413638821) (lf 24979728400) (lf 25413638821) (lf 25413638821)) (node (lf 8318658068976836) (lf 8458016311513132) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 32408721101) (lf 17488066179168) (lf 32408721101) (lf 32408721101))) (node (node (lf 53288587) (lf 51167248) (lf 8597240898675748) (lf 53288587)) (node (lf 8202250803) (lf 33317469208) (lf 8202250803) (lf 8202250803)) (node (lf 6128983214411523140) (lf 17070110579758) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 16593130201264) (lf 16383600024618) (lf 16593130201264) (lf 16593130201264))) (node (node (lf 7656974857) (lf 27431573556) (lf 7330605104653360) (lf 7656974857)) (node (lf 8809175004832922) (lf 17482429013016) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 108235) (lf 8457055581008950) (lf 108235) (lf 108235)) (node (lf 65922747) (lf 8175024672367624) (lf 65922747) (lf 65922747))) (node (node (lf 46485157) (lf 32263430240) (lf 46485157) (lf 46485157)) (node (lf 54366919) (lf 17069842143262) (lf 54366919) (lf 54366919)) (node (lf 62245541) (lf 14045649344584) (lf 62245541) (lf 62245541)) (node (lf 220441) (lf 6908250365648908) (lf 220441) (lf 220441)))) (node (node (node (lf 18106885) (lf 197987) (lf 6626364143719444) (lf 18106885)) (node (lf 6589011471) (lf 17479207775248) (lf 6589011471) (lf 6589011471)) (node (lf 32132931271) (lf 8740315924047916) (lf 32132931271) (lf 32132931271)) (node (lf 17074789935) (lf 14522663326732) (lf 17074789935) (lf 17074789935))) (node (node (lf 14041895736452) (lf 33337176088) (lf 8319476771639332) (lf 14041895736452)) (node (lf 8201194005) (lf 24979725336) (lf 8201194005) (lf 8201194005)) (node (lf 60999) (lf 34124396590) (lf 60999) (lf 60999)) (node (lf 16807930421) (lf 15352409923644) (lf 16807930421) (lf 16807930421))) (node (node (lf 96923) (lf 17068650459190) (lf 8316592164207664) (lf 96923)) (node (lf 49641133) (lf 23097530398) (lf 49641133) (lf 49641133)) (node (lf 113357) (lf 8951011183467574) (lf 113357) (lf 113357)) (node (lf 17557085609182) (lf 8317823746088968) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 87595) (lf 17488084270200) (lf 87595) (lf 87595)) (node (lf 31325523653) (lf 32244817950) (lf 31325523653) (lf 31325523653)) (node (lf 64868007) (lf 8953350061613128) (lf 64868007) (lf 64868007)) (node (lf 204071) (lf 15961736376332) (lf 204071) (lf 204071)))) (node (node (node (lf 37556871) (lf 209263) (lf 8597238751192084) (lf 37556871)) (node (lf 14910508559) (lf 16520084232208) (lf 14910508559) (lf 14910508559)) (node (lf 15187877449) (lf 25192494) (lf 15187877449) (lf 15187877449)) (node (lf 17486886587598) (lf 14521860114452) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 6581132809) (lf 33337176094) (lf 8390120662685734) (lf 6581132809)) (node (lf 16930540709030) (lf 34124359704) (lf 16930540709030) (lf 16930540709030)) (node (lf 102039) (lf 26868748340) (lf 102039) (lf 102039)) (node (lf 65400563) (lf 7327988395808776) (lf 65400563) (lf 65400563))) (node (node (lf 10069194215795726) (lf 17479754382394) (lf 8317829383233586) (lf 10069194215795726)) (node (lf 66944695) (lf 32241638430) (lf 66944695) (lf 66944695)) (node (lf 6381115388755739682) (lf 13768885047354) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 26404953579616) (lf 6906326220285964) (lf 26404953579616) (lf 26404953579616))) (node (node (lf 16105367230114) (lf 23096998928) (lf 16105367230114) (lf 16105367230114)) (node (lf 8177645701662856) (lf 17477865593900) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 32407669449) (lf 16520087396428) (lf 32407669449) (lf 32407669449)) (node (lf 219445) (lf 6624851509913614) (lf 219445) (lf 219445)))) (node (node (node (lf 9293625257364484) (lf 211867) (lf 11704337454116) (lf 9293625257364484)) (node (lf 123569) (lf 32555024) (lf 123569) (lf 123569)) (node (lf 28105874121) (lf 17067426214958) (lf 28105874121) (lf 28105874121)) (node (lf 29676081) (lf 16246159497252) (lf 29676081) (lf 29676081))) (node (node (lf 7400970914441363) (lf 26221245486) (lf 15965762908202) (lf 7400970914441363)) (node (lf 5660817894048293914) (lf 17479744648216) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 65385161) (lf 28479367220) (lf 65385161) (lf 65385161)) (node (lf 6777679273082794040) (lf 7329775102217224) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 10280714512909316) (lf 27431598156) (lf 8386962519522364) (lf 10280714512909316)) (node (lf 5840189336398889988) (lf 16517131430942) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 117349) (lf 14593526114362) (lf 117349) (lf 117349)) (node (lf 198925) (lf 8314938064915468) (lf 198925) (lf 198925))) (node (node (lf 6588484109) (lf 14591636559888) (lf 6588484109) (lf 6588484109)) (node (lf 5984585725245949964) (lf 12530055408684) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 62248651) (lf 8953900622737486) (lf 62248651) (lf 62248651)) (node (lf 209815) (lf 6274931931766798) (lf 209815) (lf 209815)))))) (node (node (node (node (node (lf 5639) (lf 204101) (lf 12938336301070) (lf 5639)) (node (lf 8199096845) (lf 17477865592848) (lf 8199096845) (lf 8199096845)) (node (lf 31863445189) (lf 7049679344792620) (lf 31863445189) (lf 31863445189)) (node (lf 65918635) (lf 17483234328660) (lf 65918635) (lf 65918635))) (node (node (lf 71179) (lf 201089) (lf 8596691142857764) (lf 71179)) (node (lf 15450533427) (lf 33318563856) (lf 15450533427) (lf 15450533427)) (node (lf 16520780028104) (lf 16519547359278) (lf 16520780028104) (lf 16520780028104)) (node (lf 32409244369) (lf 14523476500522) (lf 32409244369) (lf 32409244369))) (node (node (lf 9714463336047620) (lf 51167278) (lf 7331291494119466) (lf 9714463336047620)) (node (lf 33738290867) (lf 17069305270296) (lf 33738290867) (lf 33738290867)) (node (lf 42571) (lf 33317503028) (lf 42571) (lf 42571)) (node (lf 33484826840) (lf 6696731277808648) (lf 33484826840) (lf 33484826840))) (node (node (lf 85543) (lf 17070130262094) (lf 8598481070491708) (lf 85543)) (node (lf 28641168005) (lf 24997032990) (lf 28641168005) (lf 28641168005)) (node (lf 28625477) (lf 17479744667706) (lf 28625477) (lf 28625477)) (node (lf 211217) (lf 6626363069977612) (lf 211217) (lf 211217)))) (node (node (node (lf 6836920372497540) (lf 221525) (lf 8390117441460238) (lf 6836920372497540)) (node (lf 31859235493) (lf 25192464) (lf 31859235493) (lf 31859235493)) (node (lf 8318658068973708) (lf 14041883908140) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 32408705709) (lf 17488066181240) (lf 32408705709) (lf 32408705709))) (node (node (lf 10346570253) (lf 34134096912) (lf 16239836557348) (lf 10346570253)) (node (lf 8201201173) (lf 12804923349016) (lf 8201201173) (lf 8201201173)) (node (lf 32941386389) (lf 28486707246) (lf 32941386389) (lf 32941386389)) (node (lf 64349875) (lf 14525088692272) (lf 64349875) (lf 64349875))) (node (node (lf 9857679021583368) (lf 33328787508) (lf 13080339181616) (lf 9857679021583368)) (node (lf 8202775085) (lf 17483234322456) (lf 8202775085) (lf 8202775085)) (node (lf 128667) (lf 13768348176438) (lf 128667) (lf 128667)) (node (lf 32827965) (lf 16236078460936) (lf 32827965) (lf 32827965))) (node (node (lf 61165193) (lf 34142485600) (lf 61165193) (lf 61165193)) (node (lf 8106588688450694) (lf 27681397790) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 29151847) (lf 14183088299080) (lf 29151847) (lf 29151847)) (node (lf 218399) (lf 8597100238495756) (lf 218399) (lf 218399)))) (node (node (node (lf 39131781) (lf 202089) (lf 6274932737073172) (lf 39131781)) (node (lf 8468585999) (lf 24997032976) (lf 8468585999) (lf 8468585999)) (node (lf 8389164252632262) (lf 23118004268) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 32409245391) (lf 14525079255052) (lf 32409245391) (lf 32409245391))) (node (node (lf 10615529999) (lf 23128201246) (lf 6626778876502054) (lf 10615529999)) (node (lf 93751) (lf 32529432) (lf 93751) (lf 93751)) (node (lf 114393) (lf 16517131430964) (lf 114393) (lf 114393)) (node (lf 33484557013) (lf 16385215355964) (lf 33484557013) (lf 33484557013))) (node (node (lf 96917) (lf 13768902611002) (lf 12943168139314) (lf 96917)) (node (lf 17062196791) (lf 14179318126622) (lf 17062196791) (lf 17062196791)) (node (lf 114383) (lf 17066889363510) (lf 114383) (lf 114383)) (node (lf 33356409) (lf 5991120222297100) (lf 33356409) (lf 33356409))) (node (node (lf 14376787499) (lf 12070928) (lf 14376787499) (lf 14376787499)) (node (lf 28104297097) (lf 23099104300) (lf 28104297097) (lf 28104297097)) (node (lf 12674635349150820) (lf 8458432923343948) (lf 12674635349150820) (lf 12674635349150820)) (node (lf 203051) (lf 7331287467587596) (lf 203051) (lf 203051)))) (node (node (node (lf 43851399) (lf 205173) (lf 7331288541329428) (lf 43851399)) (node (lf 15179472429) (lf 16520352668688) (lf 15179472429) (lf 15179472429)) (node (lf 13040392777) (lf 12806265531438) (lf 13040392777) (lf 13040392777)) (node (lf 15195757105) (lf 15972888006676) (lf 15195757105) (lf 15195757105))) (node (node (lf 10884489741) (lf 14041901471788) (lf 6908254392180778) (lf 10884489741)) (node (lf 16255315509) (lf 16517131430936) (lf 16255315509) (lf 16255315509)) (node (lf 23374409) (lf 14183613110324) (lf 23374409) (lf 23374409)) (node (lf 64874167) (lf 6694807132445704) (lf 64874167) (lf 64874167))) (node (node (lf 18979) (lf 16519560749128) (lf 14318905096248) (lf 18979)) (node (lf 96945) (lf 24979728414) (lf 96945) (lf 96945)) (node (lf 117411) (lf 7473130642643002) (lf 117411) (lf 117411)) (node (lf 205711) (lf 6203738284902412) (lf 205711) (lf 205711))) (node (node (lf 6588487205) (lf 32241630224) (lf 6588487205) (lf 6588487205)) (node (lf 53843595) (lf 14179318130732) (lf 53843595) (lf 53843595)) (node (lf 33483510473) (lf 8740320487450702) (lf 33483510473) (lf 33483510473)) (node (lf 198969) (lf 6625951021549582) (lf 198969) (lf 198969))))) (node (node (node (node (lf 71301) (lf 209223) (lf 6697969033705486) (lf 71301)) (node (lf 23801976461) (lf 28476202000) (lf 23801976461) (lf 23801976461)) (node (lf 28105345677) (lf 8457054238831660) (lf 28105345677) (lf 28105345677)) (node (lf 14657821229) (lf 17070916956244) (lf 14657821229) (lf 14657821229))) (node (node (lf 11286027) (lf 51141648) (lf 6697147352768548) (lf 11286027)) (node (lf 5516420955041973266) (lf 13646872) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 43603) (lf 27405621294) (lf 43603) (lf 43603)) (node (lf 32408720049) (lf 14525087119402) (lf 32408720049) (lf 32408720049))) (node (node (lf 28493292676) (lf 42793006) (lf 8597928898754602) (lf 28493292676)) (node (lf 33738815155) (lf 27405621272) (lf 33738815155) (lf 33738815155)) (node (lf 113363) (lf 32244817972) (lf 113363) (lf 113363)) (node (lf 128635) (lf 6626774849970184) (lf 128635) (lf 128635))) (node (node (lf 10351220965000198) (lf 17070935568468) (lf 8599305704218684) (lf 10351220965000198)) (node (lf 7473132551373956) (lf 16519547359262) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 26511909) (lf 17067427295290) (lf 26511909) (lf 26511909)) (node (lf 199957) (lf 8315212942824460) (lf 199957) (lf 199957)))) (node (node (node (lf 9703941) (lf 207763) (lf 11289873106964) (lf 9703941)) (node (lf 8316454742348964) (lf 34124359696) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 14918915655) (lf 8950872402335788) (lf 14918915655) (lf 14918915655)) (node (lf 8460567284127916) (lf 14525078206472) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 9434640309031940) (lf 51141656) (lf 7331290688813092) (lf 9434640309031940)) (node (lf 15717393941) (lf 23110637592) (lf 15717393941) (lf 15717393941)) (node (lf 8600134121530516) (lf 32555054) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 8813030826419378) (lf 16247773255728) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 79507) (lf 34134096948) (lf 6697973597108272) (lf 79507)) (node (lf 21723557161004) (lf 34124382232) (lf 21723557161004) (lf 21723557161004)) (node (lf 25475661) (lf 14043226085430) (lf 25475661) (lf 25475661)) (node (lf 6849877879488034876) (lf 8316449356544008) (lf 6849877879488034876) (lf 6849877879488034876))) (node (node (lf 61170313) (lf 32255047792) (lf 61170313) (lf 61170313)) (node (lf 10890807817) (lf 28486707230) (lf 10890807817) (lf 10890807817)) (node (lf 62771943) (lf 8951425916250184) (lf 62771943) (lf 62771943)) (node (lf 202021) (lf 8175025209238540) (lf 202021) (lf 202021)))) (node (node (node (lf 51718789) (lf 199021) (lf 6908251439390740) (lf 51718789)) (node (lf 6319525391) (lf 14595394670608) (lf 6319525391) (lf 6319525391)) (node (lf 8389164117101710) (lf 8953346303516716) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 34288293583) (lf 16246153205772) (lf 34288293583) (lf 34288293583))) (node (node (lf 27686409350) (lf 26221245470) (lf 6697972254930982) (lf 27686409350)) (node (lf 5588619561984091158) (lf 26862446616) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 108231) (lf 24989692980) (lf 108231) (lf 108231)) (node (lf 17075377129684) (lf 16799286225004) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 113341) (lf 26221264954) (lf 7331292567861298) (lf 113341)) (node (lf 8470158879) (lf 17065547159582) (lf 8470158879) (lf 8470158879)) (node (lf 52837) (lf 16517134606390) (lf 52837) (lf 52837)) (node (lf 33354337) (lf 8383657542163468) (lf 33354337) (lf 33354337))) (node (node (lf 5372023466279846922) (lf 27400351760) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 29180138121) (lf 14041878649900) (lf 29180138121) (lf 29180138121)) (node (lf 12674635349149768) (lf 14595942033484) (lf 12674635349149768) (lf 12674635349149768)) (node (lf 201009) (lf 8597924872222732) (lf 201009) (lf 201009)))) (node (node (node (lf 6977933276680327) (lf 215971) (lf 8317000722974740) (lf 6977933276680327)) (node (lf 20905766181932) (lf 28479367184) (lf 20905766181932) (lf 20905766181932)) (node (lf 13040392721) (lf 16517131430958) (lf 13040392721) (lf 13040392721)) (node (lf 29679185) (lf 15348108648484) (lf 29679185) (lf 29679185))) (node (node (lf 9575653213215752) (lf 17065558470700) (lf 12254898578474) (lf 9575653213215752)) (node (lf 21456597838900) (lf 13768878748696) (lf 21456597838900) (lf 21456597838900)) (node (lf 31769177) (lf 17069842143284) (lf 31769177) (lf 31769177)) (node (lf 8953906156129462) (lf 6273006981097480) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 84643) (lf 17481633430600) (lf 16792815695928) (lf 84643)) (node (lf 101059) (lf 25192478) (lf 101059) (lf 101059)) (node (lf 124651) (lf 8950874281383994) (lf 124651) (lf 124651)) (node (lf 209815) (lf 6696319497816076) (lf 209815) (lf 209815))) (node (node (lf 8199099941) (lf 23097530384) (lf 8199099941) (lf 8199099941)) (node (lf 105037) (lf 17065547163692) (lf 105037) (lf 105037)) (node (lf 8742248285587656) (lf 17070110589006) (lf 8742248285587656) (lf 8742248285587656)) (node (lf 198973) (lf 6626088460504078) (lf 198973) (lf 198973))))) (node (node (node (node (lf 71303) (lf 213327) (lf 8316450161850382) (lf 71303)) (node (lf 31855040165) (lf 32529424) (lf 31855040165) (lf 31855040165)) (node (lf 31867640517) (lf 7261747651579948) (lf 31867640517) (lf 31867640517)) (node (lf 16805829165) (lf 32244818016) (lf 16805829165) (lf 16805829165))) (node (node (lf 53287563) (lf 26894700560) (lf 12254093272100) (lf 53287563)) (node (lf 16654588003474) (lf 28476193816) (lf 16654588003474) (lf 16654588003474)) (node (lf 108179) (lf 14596199980078) (lf 108179) (lf 108179)) (node (lf 8495820645179568) (lf 14527771484202) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 48049811) (lf 24470383668) (lf 12255703884848) (lf 48049811)) (node (lf 33737762475) (lf 16520352668696) (lf 33737762475) (lf 33737762475)) (node (lf 114379) (lf 34124396596) (lf 114379) (lf 114379)) (node (lf 66975475) (lf 6626912288924680) (lf 66975475) (lf 66975475))) (node (node (lf 60649127) (lf 32241664035) (lf 8390123615475772) (lf 60649127)) (node (lf 101959) (lf 14595931543582) (lf 101959) (lf 101959)) (node (lf 61196965) (lf 14045642004552) (lf 61196965) (lf 61196965)) (node (lf 213273) (lf 12113433092108) (lf 213273) (lf 213273)))) (node (node (node (lf 18094597) (lf 218465) (lf 6204151675507732) (lf 18094597)) (node (lf 8316454742345868) (lf 16517131430928) (lf 8316454742345868) (lf 8316454742345868)) (node (lf 6020685853350202382) (lf 14179330202668) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 122479) (lf 15344344246284) (lf 122479) (lf 122479))) (node (node (lf 45423237) (lf 42778648) (lf 8597928093448228) (lf 45423237)) (node (lf 7664323093) (lf 17477865592856) (lf 7664323093) (lf 7664323093)) (node (lf 61017) (lf 17486992433198) (lf 61017) (lf 61017)) (node (lf 16808995413) (lf 31733897272) (lf 16808995413) (lf 16808995413))) (node (node (lf 49100427) (lf 26220216374) (lf 8316454725253168) (lf 49100427)) (node (lf 21732013664300) (lf 33318563864) (lf 21732013664300) (lf 21732013664300)) (node (lf 32815693) (lf 14180665039926) (lf 32815693) (lf 32815693)) (node (lf 6885977045520137278) (lf 7331836686534664) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 31182112904) (lf 33328789624) (lf 31182112904) (lf 31182112904)) (node (lf 5911824443228325896) (lf 32555038) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 64872167) (lf 17481623715912) (lf 64872167) (lf 64872167)) (node (lf 197927) (lf 13075507343372) (lf 197927) (lf 197927)))) (node (node (node (lf 10228231) (lf 209261) (lf 12251945788436) (lf 10228231)) (node (lf 14910510607) (lf 17481623703568) (lf 14910510607) (lf 14910510607)) (node (lf 15187877453) (lf 24441808942) (lf 15187877453) (lf 15187877453)) (node (lf 16524813913294) (lf 14525079779342) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 2285640201) (lf 42778654) (lf 8316453383075878) (lf 2285640201)) (node (lf 25683644055) (lf 32241641496) (lf 25683644055) (lf 25683644055)) (node (lf 126687) (lf 17479744648244) (lf 126687) (lf 126687)) (node (lf 33354359) (lf 6272457225279496) (lf 33354359) (lf 33354359))) (node (node (lf 58030733) (lf 17068651507770) (lf 8176267260102706) (lf 58030733)) (node (lf 11197297449266222) (lf 24441805854) (lf 11197297449266222) (lf 11197297449266222)) (node (lf 58983) (lf 17479207811126) (lf 58983) (lf 58983)) (node (lf 32825953) (lf 6273007517968396) (lf 32825953) (lf 32825953))) (node (node (lf 31590275755) (lf 32241627152) (lf 31590275755) (lf 31590275755)) (node (lf 8177095005538440) (lf 16515789249580) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 65393383) (lf 27412971596) (lf 65393383) (lf 65393383)) (node (lf 197939) (lf 8390117173024780) (lf 197939) (lf 197939)))) (node (node (node (lf 9804456457) (lf 212349) (lf 6626091413294116) (lf 9804456457)) (node (lf 90797) (lf 17483234322448) (lf 90797) (lf 90797)) (node (lf 15187874321) (lf 14181197181998) (lf 15187874321) (lf 15187874321)) (node (lf 29678161) (lf 29973573668) (lf 29678161) (lf 29678161))) (node (node (lf 39660179) (lf 42756142) (lf 8597241703982122) (lf 39660179)) (node (lf 8471737899) (lf 16517668303896) (lf 8471737899) (lf 8471737899)) (node (lf 31765017) (lf 17070110579764) (lf 31765017) (lf 31765017)) (node (lf 31779385) (lf 6625950216243208) (lf 31779385) (lf 31779385))) (node (node (lf 84517) (lf 27431583820) (lf 7331431348993084) (lf 84517)) (node (lf 11428729413) (lf 34124359710) (lf 11428729413) (lf 11428729413)) (node (lf 124579) (lf 8951011720338490) (lf 124579) (lf 124579)) (node (lf 201993) (lf 8596275604768780) (lf 201993) (lf 201993))) (node (node (lf 14645746219) (lf 13766999693328) (lf 14645746219) (lf 14645746219)) (node (lf 12503521805) (lf 7049404466883628) (lf 12503521805) (lf 12503521805)) (node (lf 29152811) (lf 16520355831886) (lf 29152811) (lf 29152811)) (node (lf 208189) (lf 6626363338413070) (lf 208189) (lf 208189))))) (node (node (node (node (lf 75403) (lf 203089) (lf 8386956345506830) (lf 75403)) (node (lf 23801973389) (lf 26862446608) (lf 23801973389) (lf 23801973389)) (node (lf 7754883078391948) (lf 8739491290320940) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 32408721069) (lf 34124396640) (lf 32408721069) (lf 32408721069))) (node (node (lf 44906123) (lf 32263430160) (lf 12941289091108) (lf 44906123)) (node (lf 7664330277) (lf 32521240) (lf 7664330277) (lf 7664330277)) (node (lf 6128138514200037396) (lf 27681397806) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 124531) (lf 16795916888106) (lf 124531) (lf 124531))) (node (node (lf 9855475836790792) (lf 28505319476) (lf 8175030041076784) (lf 9855475836790792)) (node (lf 8809175004828826) (lf 28479367192) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 128723) (lf 8738530559816758) (lf 128723) (lf 128723)) (node (lf 65918651) (lf 8315762161771528) (lf 65918651) (lf 65918651))) (node (node (lf 43862665) (lf 33337176160) (lf 43862665) (lf 43862665)) (node (lf 60658375) (lf 27412961310) (lf 60658375) (lf 60658375)) (node (lf 64342725) (lf 8950876160432200) (lf 64342725) (lf 64342725)) (node (lf 210207) (lf 7330462833860620) (lf 210207) (lf 210207)))) (node (node (node (lf 37032581) (lf 200035) (lf 6907839122527252) (lf 37032581)) (node (lf 14911036971) (lf 14593515615248) (lf 14911036971) (lf 14911036971)) (node (lf 28105870991) (lf 14591647066156) (lf 28105870991) (lf 28105870991)) (node (lf 6597710796861000782) (lf 15347297047564) (lf 6597710796861000782) (lf 6597710796861000782))) (node (node (lf 73231) (lf 42792984) (lf 8390120394250276) (lf 73231)) (node (lf 15719492133) (lf 27669322776) (lf 15719492133) (lf 15719492133)) (node (lf 36375) (lf 12806265531444) (lf 36375) (lf 36375)) (node (lf 6705727369736931380) (lf 15971287879740) (lf 6705727369736931380) (lf 6705727369736931380))) (node (node (lf 40708749) (lf 24470419510) (lf 8598067143015472) (lf 40708749)) (node (lf 96941) (lf 23099103262) (lf 96941) (lf 96941)) (node (lf 49759) (lf 14592981903414) (lf 49759) (lf 49759)) (node (lf 17557085600958) (lf 8388192490790920) (lf 17557085600958) (lf 17557085600958))) (node (node (lf 7931189803) (lf 34134097020) (lf 7931189803) (lf 7931189803)) (node (lf 31327621831) (lf 17486992433182) (lf 31327621831) (lf 31327621831)) (node (lf 60657319) (lf 17069306343496) (lf 60657319) (lf 60657319)) (node (lf 207143) (lf 16236615331852) (lf 207143) (lf 207143)))) (node (node (node (lf 39654023) (lf 218023) (lf 12939141607444) (lf 39654023)) (node (lf 14914706959) (lf 27412961296) (lf 14914706959) (lf 14914706959)) (node (lf 10892382737) (lf 32241641518) (lf 10892382737) (lf 10892382737)) (node (lf 123505) (lf 15346493835284) (lf 123505) (lf 123505))) (node (node (lf 10876100105) (lf 42792990) (lf 6274935689863210) (lf 10876100105)) (node (lf 16930540709014) (lf 12806265531416) (lf 16930540709014) (lf 16930540709014)) (node (lf 126615) (lf 16519547359284) (lf 126615) (lf 126615)) (node (lf 66974455) (lf 5991119685426184) (lf 66974455) (lf 66974455))) (node (node (lf 10069198377858070) (lf 17480968371258) (lf 8319478650687538) (lf 10069198377858070)) (node (lf 34275686071) (lf 33317477406) (lf 34275686071) (lf 34275686071)) (node (lf 118501) (lf 8458018190561338) (lf 118501) (lf 118501)) (node (lf 199555) (lf 8172963624921100) (lf 199555) (lf 199555))) (node (node (lf 16103487915146) (lf 12074000) (lf 16103487915146) (lf 16103487915146)) (node (lf 104011) (lf 12530044397612) (lf 104011) (lf 104011)) (node (lf 63296229) (lf 8953350598484044) (lf 63296229) (lf 63296229)) (node (lf 210231) (lf 8313701382760462) (lf 210231) (lf 210231)))) (node (node (node (lf 9293625259201030) (lf 215423) (lf 6626366291203108) (lf 9293625259201030)) (node (lf 91699) (lf 34124382224) (lf 91699) (lf 91699)) (node (lf 32401366733) (lf 24997033006) (lf 32401366733) (lf 32401366733)) (node (lf 29663793) (lf 16247770109988) (lf 29663793) (lf 29663793))) (node (node (lf 76309) (lf 26894700590) (lf 16240641863722) (lf 76309)) (node (lf 5660817894048289818) (lf 14183076237336) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 33342990536) (lf 16521157978164) (lf 33342990536) (lf 33342990536)) (node (lf 33485089513) (lf 6204150064894984) (lf 33485089513) (lf 33485089513))) (node (node (lf 10280715586651140) (lf 17482178690124) (lf 7331843665856572) (lf 10280715586651140)) (node (lf 5840189336935760900) (lf 24460160030) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 28627557) (lf 8951424037201978) (lf 28627557) (lf 28627557)) (node (lf 199949) (lf 8385306809617420) (lf 199949) (lf 199949))) (node (node (lf 14642600485) (lf 23110637584) (lf 14642600485) (lf 14642600485)) (node (lf 5984586550283113484) (lf 8456779360922668) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 62248619) (lf 17482429036622) (lf 62248619) (lf 62248619)) (node (lf 222127) (lf 12113701527566) (lf 222127) (lf 222127)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4583d679a84760e58f863e28ebe3b18f9a3dc985e77e834279d84de8f48cbe33a87de3c9585f0c68b4a2d6a3d22bd9e7e1fd8bf279e46670b784ee792985e7798666150a3de159857678d9e167959e820ce835635382d62d09dfa79d830a2d58022024968a14b9dba17986021639e6a8f0831a9049e133dc90c743a8f89199c33a6179de613b9e4a0b79dfa0b486667a08b421b29e6a16690c6795830a0d5801e008809279d9dba2d59e128f0831a3dc8ec63e28fb29049e16905a3ee78d641707a8511904c1160e98be22fb8bea79f9e7a3428c598f0c49a8f09e15784c5e65a29e3617d83b678550c713b9dfa7849e161999e8243184ee1999e822d0a3db0b7801e0c250c70b78b420ef8bfe43163cb09986398f0c4b612ca3c9784c4ee1b29e6a77e86667a08b420b482de12685ee1ee81160fa91cf19783969008fdd432c2de0c250c70c29e7a0b7801e02480a20ef9dba79b884230287f610691ce79f47bb76e80920c2466777e87ba199835679d466713ba3da78d858e792859a79a8f1e7958e4e13b9e4a8f69e36163859a79a86663c7c2de8f046677928df22c0985e7798b563c78b961d490c636190ce3b3900e4328eca3f98b8e8f69e361999e11902c6de0288b461c85e1313b9e123399e79784ccbe2ce8c5e2fc8cd279f46676179de61f7866679b86d601d86fd199ccbe13b82de2d18ce679e86665f4cade31650c724c893679b90c31b780a22d187253c7c4ee7928df22c0985e77982de4228ec64318f1e3614667795858e20c9dba199866e17983ea14d9e1600f8bfe0f047bb6179de613b82de1ee8f1f24d8f1d1eeddfa13b82de1ee8f1f79b80a22d183091eec35679d8b567928df22c082d26179de601d90c232f8b8e421908a3af8ec63db8f1e1ee801208450c36179de601d86ea1b5835679d8b5613b9e4a37c8b020b490c23af8f6e0c69e123f48fd63b18ece40190c642486fa36197d22e35e131779e495f4c4ee7928df2358985e7199e1279e8c265f797d227d8961784cb3a3168bf22ff9e11430c6d62c0900242190c21bf8b8e36187de3088f273189e793b5ced63c964034398f858f6de4a16582d2350985e77981ea1468fae3af8fce0d59e7637c85dd617c4ee0b7809a6179e7a2ce8309617d85e0a29db9617cc1a02684ee0b781469009e160c2985e8f78ac62cb8b462d0833a1069e6e2109e561fda3da7a09e4a79d8df26779dfa78d85969029985903c012146640b37185c22668e11901c02e0ef64030fc985f0518c1a02684ee79282de0c28ac62cb8b462d0833a79d9e6e7a087f637c985e79588425f298561519e3607ca33e14c8dc61808e12213c99a17148432138a22210585f396856a5f858538de82b13c1d05e3c1584b27c97f329d895d5e7cf02402d0d6402568b3538531473d79e47384a212e9e16774968a04d83b55a2cc0a79f8c1271a83b25e7968a6149dfa12d9e6a1859e3690097f21af819a61780d231e888e61264031659e498ffd0a68fed0d63d758533028c125e7968a79f8bfe79e8ad247380ce0cd86b279a8492789834a79d8cc213e98515a2dc6a774889661281925a263f730481420f063f307ca3ef353860614c63df8f79de68f9e3e679263eb1819e558f9c56615085767959e367a086068f8cb42353853200883098f7c09a0c28ac62d09e4a7a0856a1519e5678da3db18181f214c63d704d91ce0c28ac20ef63d33be815d8f3c486122a3cb7749e7e04da3c730283bd8f0c6028efc52614a80222b183094fcddba77481b24fc4c6b1158c633188ac231a63bb0b580b2127831d8edcad231563b33c3a3ab43e8f3d8e8cb2a2f741ab5dd95020619965069c1a600b81a96cad776540818a6fa48a76caa3aa8e888d222994cd6cadb2a8e894a622b94996cadb2a6cc88b26d15b2b23888ca6ca425f0ba825e09985318ebd4565398d7a54363ab23b88d622f9b8d8e9d45656c80ee67063a352c94ba22e9495783cdea7835e2302b8b560c75e0f3398e4a7105dcf0dc83622cb8bdd770c1422945dbf7709dbe783847a7735dbf123847676f5dc37889dc21299dfd8e7c1362ff83c58dbcb762fc8cb979cddfa78984727855e1378484a279f875a79c5e13785875a78460eb2a3a36d1e4c2d20b382d683a477b1e4877a2705c9b3028cad725dc9672689c18e6c61614d8ade0f163970ba861614c8ade0ee639339d8cb18e3cc0e0ef4ddf2708a523548af638c8ddd8e2c6428e1ce3e38e8af51eecb560c847af1ee89921eb63831b789522cf87298dfcc063008a518dec25e098804d2e7d0f24114b9b2e78a9e2e663771f5889d8dcca8e1ce87c623e88918dbc73a226636b38d8e818d9c7c620e4cb730283c532cccb62b48cb18d8c24e8d7cf3e43e8f2918dc3b60ef82663038c122944613184813e0f0463318d8a4e18c635b2c98bdd8d5c502167635308a82bd8d3de7e79e8cce7894127049812e294634b2b98ac28d1c09a0c263430b584aa17b83998cfc1f214b633b0b382f9) (ReplayFast.packedGroup 6 0x33a83060c0842a42a826a34b8e52687426b0338b763028cb60cd8fde2bd852209a50ab76e9e7a1b79e6e21087f648e426b2ba8e3a013826a18e4fdf0338b760cd86b232d4aa71999e267928426795842e79e8f3a0c282de9188cb617991f21209e6a1859e363948cf21988fde3fa8ebe3b38fae42aa4662a98ab630c51f3792830610b86660c383729188c0a2d7830a0b791f22bda46a78d859662b86b237385b991ac6161489e6a16698ad919c2d21658515918c666789830a79fa34e1228d3262f53f3007812a4fc4ec33b08015917cb3a31664538f3842a911ddba0c286667899dd206c848650463cf3ce830a1999e260b7a3ce5e3643f34b97d990ecbfe0ef64139049e55909e40a79b64133f7865d3cec66678982de0f28f3a2b08b3a79e840a0f69dba785812a0ef4f3b0f2866678982de3ce9e5610087b98f9ccda2e34f3b0f2866678982de3ce9e7a10287b98f8cc0e29463df90b84e53cecf3a8d1c29676e50d31b7872b20c8729084c9320844f3b0f2866678982de0f59e162ffa4520ef482f0b7a345203c82e2038a513b8d0e63eb4ed73b88f39360cd820848ed643463bf1b787298e5c0da270500f40390cf42d90cd3becc32137874e428494b3bf874f43a8f9d0eade7e774813632d430b0ea8efa17982de1d39e4a2529e3642b9e8215d830942bc2de8f8430b779809a07c830a2b18531376c2de8ef474f792874e78d83aa3be85e60b78dda79e844e795856615a9de67a08f2707c9689376c74e78d8f2678583ca0ea8efa17986660b78bea3769e561129dba04590ae7a0857677981f2149a4420e78f863e28ebe3b18f9a3dca43942bcf2678583ca1d39e363769e561129dba0458bea0ea8efa179866678982de353852a910839e3e18ebe3e6a43e8f7474f79285467a0854277983aa0f28f263be9e1617c9e561129dba045844e79e8bea17d9e6a0c083061999e260b79c6671aa39642b834279d8afe33a8c364278ebe3e1839e11e847e7749e7e0338b760cd85ae16c874e3688d3a2b7a34b1ae8ca942bde162fa9e720e78f863af8f9a8f74f271099e56376a34a78d4edf3b790ad376cdda07ca4127794ddb0ea8efa17982de909462b4398f6d0eac2de0b582da7859e367928f260c18426795856615a9de67a081f25a28d4e0ea83ae185862e18a8dd93c9de4a0b69e360b59e160b7a3e6779809a07c830a2b18b4214c9e82181856a7954efb1999e263be9e369119e4a14e8f262529e5678583ca113a41679e8f863af8f9a137866633c9e258f5cebe3e684dd3ddceca3dd53f30b7830a2d19e6e2ce9e7a1999e2676e88421fda3d64fc64530f2866678982de007812a0c29dba2ce840a79e64473be9e3691183ca792894b0b785421519de62529e81911cefa78d866678982de8d29e1679c83427929e7614e85421519e567799e820268b420c2844a1139dba79e81162bf8cea2fa83a23e18ebe4278c368e5c7de1fda38279b634b7928f270b7853a15085467959de67a08426252c09a2d083091d3c94a25489c21eb86e2034888a2dc874d3bec66678982de3c99de602681f23bea34a0c28ac62cb8b3a2d0a33e14c9e7679e9e8233aa452911a4420efa39604d9e6a1239dd1914c3da101a3eb8fa9e15911c4de3e68f9e3af8ec63e18fe290a9e161819e56396866990acbea0e64efb792a4463c99de60b78efa8cf8d4e7a0856a19e9e553bee44690a9e160c183ca3c99de607c809a1999e267199c6a910a4163e18ebe3be8f9a914844e1149e5676e856a0459e821378cbe0878952253826679b806e05787de916cc56915cbf62fe8a51914e42a7858666910a4163e18ebe3e683ca789a3d279e644f199a3d2789644b1be9e6d905c3ca199a4167894ff73e78ff613786ae32f8cea3368e6279e9e7e2fc8ca9910de169109e25911e42a78583ca3c99de607c866678982de5a285267a09e4a15a9e56112844e76e9e7a0458bea0e88f863e28ebe3b18f9a3dca43a910de7211d85a679a643b07c82de14c8d5a2ba85260268666789a43a90fc34279d8cea137643b1639c6671a9dfa0c580a602c804e774813a04ca4370aa8a5190acf2677981f20b78426795a42a909d68a909642b1099e560c1861618b862a0ea83ae90a8d4e9096433137a42f3db90e63e6642b7958dda909de8215a9e49376c2de8cf81f20269c6671a83321b98a522538da10cccaf601383322bd804e376a42308c85c53c9cf26785a3e61099e56904c56679263e70b7a3e53c9cf26163a4129079e8215d9e49907c2de2d08d4e0c2802214b641b3e18ebe3e68cfa1374f273c9a4139049e49905d85e0e69dba2fa845279e64130c183ca0de8666789856615d9e567a0844a1138d4e76e9e7a0458bea0e88f863af8f9a421909e8f7834279d8afe33a8c361f787f63659e6e378a40a8fbc7522e663df7899e728f4ccf21374f27792856615d9e563c99e81617c1160f583953c9c66678982de2d08d4e0c2802200a805202480a25a29dba79b8602)) (q (ReplayFast.packedGroup 6 0x3f9865d2acc3c678546672c4a33917cc9f227043930b382f10e3c952369430b027a38109acd4e8cf40670b786667898f3a09a9e160b580660d09e763c6830a0e39e560e49e6a17ba4163e18f8a3af8ec63e684de1368cda33a9e7e79e8b761149dba06c9dd203383361638ff50e4c66678980660c2834279d8f3a906830a3c6806609a9e160b582de0e4a41678d85e6169852614a80322b583350e3c30a3c680660d09e7609a9e160b58f3a1999e26113844a79e9dba2fa8cea045839e8f58f850c2cf1a019834279d9e4a09a9e163ce830a1998ab2163a4423ec9e362ad85f20e39e56113844a79e9dba2bf8e1a1778fd23f58ec63b390a24248c362e687de1fd87529094e1b019834279d8df67924ab7199826a2aca44278d9e161638f1a0b58f3a0c28e1a2ad8bea1459e7a3eb844e3afa411386c66609a8ab29109e361638f1a0c180660d09e767929e160b58f3a0c28e1a1149dba04583a23e18f8e3af8eca3f38fb617785163788df234f8d967a04e1b1998fb201983420c28e1a34e99a1386cab2199826a7859e2611d86b279a4e0b38289963864f1b1999e263c69e6a09a9e1611d8fdd3c6cf1a1b19e5542acfa2423d0d64234ab3019826a785866678982de2ac4fb30198666789834233e9e753c6c6667898066192826a7858f3a0c282de3c69e3617c97c218c86b22ac978d3c6c666789826a7858f3a0c28f1a79a84765e34f1b019826a7858f3a0c2866678982de5e385a62acc47e11e9e7e252ddd22dd87bb0338335084ccfa2e3406709a866679c9dfa78582d679283722cb82120199e36165831a3dc8ec63e28fb20e4826a78582d63ce830a0b7882e77981ea1468ab60e781161ee439309a9e160b5a4164fc85f20459e561129db9019c212792826a1999e7277e9e160b58f3a0199e6a166831a3dc8ec63e290aa90585ee795844a1139dba79e81162fa839d019c66609a9e723ce830a5e3821209a866679c9dfa78582d63ce806679f8bee0e4831e003839e3e18ebe3e6826a79f866679c8f3a7898ce2137439309a9e1679f8bee0b58f3a1999e263db8f723af8ec63e68f8a0e7811676e84528d384dd019c212199837209a9e7277e9e160b58f3a2d78066163831a3db8f723af8ec63e68f8a90585e60e49dd2046839e2fa9e7a114a4450e4c26a1999e723ce9e260b78f1a00c84de1ae853232f91f1019c66609a9e7278582d6773a41601983928d240670b7826a1999e7278582d6773a416179852607c9de60dc8b5e3ce9e260e78bea79e84523409dba0198ab2136894a0544eff43a8efd2acd1ce1999e260b781b22ac9dd1773c6660dc8b5e08491ce09a9e7277e9e163ce9e260b78f863e28ebe3b18f9a3dca3ba77484de32f8ab1084c666792826a79c9dfa2aa90aa084858e1659e368d28f863af8f9a773634b09a9e160b58f3a0c282de905839e179811614a9dba353844a1149e827959e7a39698c5773de4a77e82121669e6a1659e3616390aa2d69e7e2d291ce09a866679c8f3a78982de13784da32f8ab277481b276e845248eccf279e4ab32ac80320664ab348e8525084d0aa77e866609a9e7278582d63ce9e26084800e045831676e8f6e1148ebe79e8f9a8f4421342a830277e8b4a2ac8aaa2a79e4a473826a1999e7278582d63ce830a78982de8d2839e78d8f863e28ebe3b18f9a3f390023dc831600080a608484de1779de632f8de207c821e773804e24c87521b7a4493c6d1ce066421377e826a1999e7278582d63ce8aaa0e78f8a3b18f720c580120008f863af8fce3c6a34a78d83722cb9e4a0c285de37b8de27a08d4e0848d9d8d2c26a1999e7277e9e160b58f3a0c28aaa2ab839e3e28f8e3b18eca7928f723ed859690383154fcc26a78582d63cea4160e785f22fa9e561139e79473de4a42a810e09a866679c9dfa78582d63ce830a4739e3616598ae4fc9e561139e7a2fa839e3e28f8e3b18eca3dc8fb60c683162aba40d4fcc64a17c98b21ac8631473d0aa0c1810e00f826a1999e7277e9e160b58f3a0b7a34a8f39e56473852614c858e2b5831a3db8f723af8ec63e68f8a4fc839e2fb9e7d473de56043826a1999e7278582d63ce830a17991cd8f3c10e00f826a1999e7277e9e160b58f3a0b7844e79e8bea0e78f8a3b18f720c6858e16685261809e698d2d0aa0c1810e09a866679c9dfa78582d63ce8aaa2d28b5a0e79e7e3e18ebe3e693f2795844e79e8f3a91353f300f826a7858f3a0c2866678982de19284de32f93f262c852614c85ee2b7a34a79a53f3011803e09ba38618f86b248ec6b614b91f32b78ca942ac26a1999e723f7cf3a0c2978d34bc4921374aa72ff8c5909ac26a3ce830a19982de8f39dfa0d08aa60ef8bfe302a34e90f4aa709a8f3a4fc426b0c28666789842e10a9dba09a8136774a45206c9dfa0d09e7633e8d2d09ac666789842a76e842e79e830a2a99dfa0d09e7633a826a77481b234bcd3a514426b0b78aa677e830a1999e261099e5610b9e7a0d09e76) (ReplayFast.packedGroup 6 0x1624ec725082463afd04643c8f2d386ce3636f8c6b2a486b639f4ab736f8a922e88af638c8c8a39e4ab32488d8e8df8af51eed0723d3474f27d8e0d1cac9e22a642fb01e82f91abc9f229d8959186ca721c0895917bc12a8f145ab3028ca911dce363758e7d0eacb0237a8b8d0e5d0723cd438f2cf838d0bcc4222a9426b0f28c59084c06609a83620848f2616a82f23d690ea4228f564398f8609a9e260ba806677c82ce71a839679a85a62ac8fae0c983aa0f19dd2785811a903839e79f8aa22aa8bea2dd9e7a0cd8fb6036837632b8b2222487c631543970848f2616a82f23d690ea3e7806609a9e260ba84761638ab2136839676e81b277483ab0e683750e5cab60ea9e1609a9e2608484761638ab23c985aa0bc8f564398f860ba806677c82ce17b83960dd811a0e69dd116ac26a3b19e2511dc26a78982123c9806677c83aa78583ce11d82f23d690ea3e784de16a8ce279f45ab0199df209a9e260ea9e1611d83ce0848f260bc8f5a43a8f9e137923a2dd85aa09a9e260ea9e1611d806677c83ce0848f260bc8f5a43a8f9e1378cbe1368f564398ff22fc8caa39886ae17b9e561ca80ce186472b09a9e26066861b77481b28d145ab09a9e260ea9e1611d806677c83ce0848f260bc8f5a43a8f9e1378cbe3d590e63e186820ba82ce71a804604383260e785aa2f88bea2fb9e7a79f8b7632a83762c88af63568e7d0eac26a78982123c9806677c83aa1ca9dd2186812a76e83fa06c82f212384d9186c2123c9826a78982ea0ed8cb60f183ca2ff86191cac2123c9826a78982ea04da39e0ed8cb60f2861b8d38f8a0bc448f1d38f590eac21209a9e260ba849212383a9084de4a0199df209a9e261798212785860679585620fd8e1a186439b2da87b9084c26a789821279a85e60199df20b383ce11d839a795861a3d590e63e18ebe0e59dfa043811a774845703381990e6c21279a826a78984760199df20f385e60b39c6671a860e182839a0bc8f563d690e643a8f863e7985e90a84de76e9e7a32f8fde31a439b09a9e260199df20f39e4a0b39c6671a856e15c9de67a08f1a1ca82fa3d590e63e1985e90a839a76e9e7a2f88fde115894b2cc8c651cac06677c9c6671a8ecd186de4a0199df21588729084c5e6792806677c826a78982ce1858602187861a7859e560f385621ca8f564398f860849e7e11f8bee0e64213792806677c9e56158826a7899e160f3872a3d790d63f986623d690ea4228f564398f867199c6a2528be22a88aaa2fa9e7a3ed9dce0848fde1164fb77928cbe3409e7637d8b8d252c26a789806677c9e160f382ea0b383a20e6811a79ca4422524213792826a7898be22a88aaa2fa9e7a3168b322c89e8279d8df20844f8f37d8cd22e34f6f2dd8ca93cec13e2944ab70a59e5509ac6ca09a43270ba8f3909ac32609aa34276e806677c829679583de785832609aa34276e84ee0ba806677c860604a9e561048ff509ade4a0199df209a85623db426b09a858e79a84ee79282ea0199df25e3a3c277e834a3f49e7509ac326179826a0bc8f5e19d90d62ad9e5509ade4a0ba806609a9df13b3cb1e2c49e6e79e809e203a3810bcc06677c82ce1ca82f23c69e5509ac56e15c9de609a9e8112fcb76302a4060cd432779a8fce7958f260ba8fb61ca8f564398f8679280660c9836e79d84ee77c84be79ea41a78585ee3e3979679f84a62dd9dd20338ecd12fcf260ba8fb61ca8f5e4358fe612fa3d278544bf13e832679d84ee0ba83ba0ed8c0a04d9e7e7748cc212f97ad3f3cfce3c99e6a0c99e7613b9e4a0199df25f08fd21a1978d3f3c06677c82ea13ba41679e8fce906cbfe0ee43270d29dfa0c98f6f1b39e550c9c2ea13ba3c2792859a3c9806677c82ce3ed872a3d590e63db83260c69e162d69e7e30283b93edc0663ed9df1905c06677c83e61059e1676ea41304a83b53c9de4a0199df215b85727799e820ba8f25903cbee12b811a0e763eb0ba85253b3c3361638fd11cac06677c82ce0bd8ece0bc8b127a0872a79e4feb42d8fe98f5cb5e32a4fd30b38b0a37d82f61778f5a43a8fd18f4c5ee39486618f3c1360ef43273db8f860c9634b0ba8d4e14b501341790118d0c06677c83e2103a3e9773cc562cc8e4e7a053f32c88c55473c62a3d550932b18ade3194fcf3f39e153fde43a79e4fdf20588362944fcf0f8a3453edc40e0f7841276e9e1679e812a2ff8fb50c9c49a17b839a0e58aaa00383253edc41e0f04ecb3308ec91d0c7420134fb31b589361be4faf0ba8ad22b7833600c85353e3cbee8d04f8b3d6874e1374ab30ba8ab23cec02e00f83362b585352acc2ea3ce833600c80ce14d9dd22b7847a2ac4f3b2b48b760f19e7e11f9e153c6c06677c807201a9de60a89db91cacb320199df2014807a01c806a79b9de676e86de25487293b3c2ce2c6857e0bd4ecb2f98c313b1c2ea0199df20f283fa0fd83ce76e9e56785812a18183b53afcf863db839a0e58aaa003831d386cf5e4358ab7))) (q (q (ReplayFast.packedGroup 6 0x8d9c8fe8d9654736f8e15950cf3e2a6653f36f8e7994ecbc62bd65372d1a3bd94cc8de2a6652f94b894124fc93e94bcb9e4198a9994ac97e21865271a2825a91d652328482b9947c73a2444c5f2fc8c5d946c0c20d9651726d889d944cbd2382650f1a6a425092c2261728249942c0961c86507088818a090a4b33cca4b1940c12205e64ff36f8f85929c90292964fb1cc818a93ea4b13afcebe25064fb408877193dc20a3afa4f1785c7761dc893678564f329a820a35e8941905e41692c64ef02281091c2c9f2363870a43b64eb2f68bc61c864e702e8109938c222937c18a2a064db38d8e7d935ce7e39e868231b82c6219a4d340d8f49933c20a3b164cb0498179931caf6930c7d2323888d92fd07e42264bb0208109364cad636464b705aa49d92ccf4640c8a8192bde7a39e64ab8df88861f664a71ce8891928c226172824d927c7ce20f649b08985d209364971cc8861924cb8e4069089923c08a1c7648b2cc8c59921c7ca294648344187ba0b1647f418a46b8ea82b9910e3aa0b164232cf872177cc21214f9df1369c7c62234d9b3698ac6366641b8ce848e13a641328488618e6cb760cd501f8df8cad3b4ced24075de73758e7d444cb2a1c84ebf3af824143cc32a90850eb0288b4643250e726d8e15437cdc60cd50db2018a51435c73a1e950bf1c490ed42ec09a2584ab33628ab12a0ca8291a46370b986353f3c9e23f350b70baa39942cc582910504b2409049428ca7e77942fb2c782f93b2cafe3b2509b107a411420c2e690644bf0b984bd0b0ca8a0b043170b48315146c2da14645170b68515147c2da14745130b685110c7c2d20c7431b0b483190e7c2d60e743a30b583a10e9c2d60e946f71b586f51bec6d61be46f31b586f11bfc6d61bf42f70b382f5218ca822184943247894124ec91e24e42cb2a282c90aeca8a0ae42c72a282c539bca8639b486f2a0886d21aca8221a48672a088650bfc2ce0bf4eef4358eed406d0ea4064ec343a8ec1401d0ea4014fe343a8fe13d6d0ea3d6507f43a90a13c4d0be3c449874378985409d0de4364a1b43c8a193fed0f24094edb3fe8ed941ecffa444505f3fe90b9416cffa42650173fe90151cdd05e1cd4ef34178ef13f5d0b63f54f2342d8f212aed0e62ae505743990b13c2d0e63c24abb41e8ab9407d0822ae501b41f8ab9286d05a286498741589851cdd01a1cd4edb4078735005ceda005647b2d583230b4832191dc22a0afca8a0af64732788a9b29f8a9991bc3ba2b783b6903c03e14c495727c8a7225545270ba85251abc9221ab439b0b883998f3c2d6903639f0b9a3cd17bc2e617b638f0b9a39d5a2c2ea5a263770b9a38d8daca928da5e372a3a37532dc2e632d471b1b787191c9c6de1c94d5f24a8d5d184c2e618441fb24b81f90cdc2e20cd43b70b983b5259c922259495b2488959258c92225847db1b987d91c7c6de1c747231b78721224ca8e22443c70b983c50eec2e60ee43c30b983c10efc2e60ef48972a38895223ca8e223489b2a38899227ca8e2274e8b2a48e8939eca9239e4e832a48e8177cc06677c42130849e3514cc2ea14c45370ba853514bc2ea14b452b0ba85298cfc2ea8cf4e7f2a48e7d3a1ca923a1578f372978d8fdc2e68fd646b0ae8a12218646300c821d1cac9e229f824e7738729914c7c62115c670889c65913c22616863d3082a3d1912ca8e1ce89c1911cb861dd644315d858684f643f3838e163628ab590ecfda3d0642b2e18e15909ca8a08882bd905cf3209350234379021901cdc6385493f247893d8f4cd763b163c71cc87718f0d02a3c3638336f8e0d3b4c0164178ed18d4cb222bd5c6b088824543eca8a1a9a35111dca9211d50732a2869e8d4504b1ce9c693ffd0724124f173ff8f1540ad0fa40a42530b9a43908fc25225c823d618d3fa231986125bc97225b85a1255c922255461b24886198d5c99a26f8e0d8d3cdc22e88e058d1ca9236f8e7d3e5d0be3e549bb26e89b616f63431f18a5116ec1720ac45b716d89be16e5e8322081a5612c9226124fc317e8fc23f6d0f23f65e7f24786ee24e4fbf43e8fbd414d0fa414898579ecdca3748af55fcc9225fc5103440903742f903579dc0ee0935e7336c85ce8d55e6f15d824179ac92a2945e273718e0d785c97e0905dfb03b8241779c9da23a8a993d4cffe3d45dd33d1859e3f1d0de3f15dcf41a8f334378f3176ecdc236e8af571acc9a2234fd3089868a7194fcf29f825a2a6906243e82221a48fcd3cfcfd23cf5c672788a7e09690460af585f38c8e2e2bd578f24a8e2e357523b12ba271257c92229c895d255c70225550f72c88c5943bc922255506f41c906d149c1f214950478d782452adcbb62ad4ff73858b263684ff33228c922bd4fd343e90613f3cf3e0af4ec7275891e3b14fb73718f8727e8bce3854f5f43e90f53d3cbce34e4f37093856609044771af84753c9c25a3898a8a08a85021a285fa3f690f23d082bd3c6c73a1ed4ecf43c90ed162c502) (ReplayFast.packedGroup 6 0x88a596084987e4fe987a60c97f62989155084c2222968ebe9788212441984260198a2455c8ea03b85d21ca510744188ea3aa983d084c2222a4867609986b638da36a39f863e18e8c8a32689a213f83be00b801e050810a2948a7a24293ee988821241880ee8ea97ee97f97993fdc2229658ff661c988e5fe988a29a85d235ba5ca3b14ff73fd987e3aa98793fdca923afa5e23fd91566099806949a3aa418a62223788c6616986e1f19049455d10622888c613e91554e2c6821b451572f58d363268eaa61a510798890628ea8eaa9794ff719d82661ad8e368da8e7e18f863a3228dca0ef803e14b4ebf6268a7f3aa9895217e596963885e556955e55a938a558951a29f8e9655b4a7f2968dbe386954e0968e2629fa612455954a27e86ba5548e8623a90a231b8c9a418955640a8732062886929fca922968a7e2478f428ea8a1a41887be98890a223195524129555217cff64418ff63af8222963a5963fd885e4f793ba4fd93fd4eec22229693e25a193ba5a3940e4289062419906a8ea8b9e3cca50e98297c15a3c22262a984603ba4f65f9568719d96831ac967b13e86d1503ce9661053df4418ebe08893de4fd8a5a5fa88ea03b90a241890768ea8f165a0940e8eaa52659e568308886765a096861b486829765687131a5d60775683088a5fe5ed8e965ee485f3fda58e2178dc63e198863718f864f854031aaa5f9217cff621791075a596a23a596a5217cff62178ebf61f98723a59881217c2222a289fa3fda596963891e4f79402621988e5fe98922f38a6a3888db61a98ebe6068f86382a50e09689b63588f423d187ba2e78a1a261910624e8e6e1ba885e1e989026194ebf6238a6a088a5963af8902619818a0b18f422e7a4f25f5540308889fa9638a5a4f88bce50088a23af8f8638289b635887a61ba893a410a3aa59ea50e94998093afcbce27e86760998f8638289b635887a61ed8b3e02280e28ef8ebe29e81fe0ac883213e8d39500cbce29689fa9888f86382906241989b6358a3aa2e7893a1ba87a6240940e949940259ed82a3a59825500c676500540f6018e966025403088a5fe13e86d21a082c606297a14f8d89e3a598994f7d3fe4eed40a3a5940d3fde5969638dbe4f886ba3a18c6e3fd93de5a596924ee96865a68a5a23a90a232690625a3967a40a93eb1cc818e21a53df38693de61f98724fe98326058a6223a97a54f7c22236f8e8638693de4fd93ea4fbc8ea23193ed4fad3ea98853f7623983603ba5c14fac2223a19062419906a8ea8b9e3cca60a4fa825a0ae818a5f68c9a5f353ef60e8c9a60b53eb40aa3aa603981e9378c9a60453df4ff93ee50093ea2968c9a4fd93de59fc8b63f34ff736f86ba39f8e2e27e8ff54f8e59697193e25a496a24ee96825a1822603ba4f659f53e338693e261f98724fe98325fd981629893e694953e308893e25e498065fb80ee93d97bd5e4c2223869792986a5263d08f462e78f3298297d623a97c55e4c2225e4a5263d08f468ea8b9e3cc906298297d6988ca5a2a6661f326888d986d80e23a9819985ca5a428579360398266068a6a42890628ea97914f9e3aa41890a14f8ce1a50293e64faa5263d08b9e93c93e1981cc9a3a165c727ea5c5972c20a5f5658f972a596963955e61c988e4ff983603b9696088a5c393d97d53fdcdd63fda381963e5ca965a60627fa58e3ab8ea2296956a61098aa2398e1a2a696a250290628eaa5c25e466133a5a52655b8e1a55357eb6108e966115793088a6125fa8fce5e4661397fa5265e56607972a5969638eae3a8a592296984262a88e63868a9a98196a26099062601a3aa949515b2d7985d455d15a4558dbe386954e949954a1aea60f39f8e868e08e1638c8e2e2d78b262bd660b082a4f209080ee61066071ae8dd63858e0e39f8b2638b8da1980ca5a3f365ff1a7a5fb06182c597cd85e39e65cb97289fa97ca5f76238ea662265f397289fa964ceb296465ef096a5eb1a482c1979d69e6009822096868a90965e35028eaa50165df088820a17282463b190fb3ca8a0a8ea90f92f2c0924324bb32ec8bca2bd65db0b1a5d70619791974cb32973cbf22bd65cb963a5ca55a988e3ac8ea229698a262a96a25028e1a23ca5bd972ceae3a98e926229892971cdbe96b57a73f397a5970c47696fd8263f397b596ecbca1c187a596cc01e96c65b738d863996cca7a05a9851948c18a948886596bcbda38565ab09682b9969c1d60ae814609582b1968c18a0ae659f29e8a51966c6ba6178e7d943c25a9436597965955a2789871965c9d6272955d964ceae628658f61f8eae61c658b4058f69961cca23278af5960ce7a39f8c6e1a0a58221a650301fa501925c18a925658340e8f520b050ff26190fd94ae52a0ae657f2c9a35a95ecad636565774188a9995ccd4a3654e8b38d8e8995bc73a223656b26da5673268e79958c0961c7655f025a55b2cf8725955c18a0b065532f48e15953c7262cd8845952c0ce0cd64df1cca4dd)) (q (ReplayFast.packedGroup 6 0x2a4868d9d1cc422bd67433a79c2d9cfcc0a2dd8cb99ceca8e2a48c0a2d78cb99cdc13632d6733418a623272a6219cbcb929cad05a3e067039c084d99c9c06a0e46723159856e85b579f01b86f65e781559c7c05e8ce40db03680ce224671b2ff84228e767178ff8c359c3cb4e9c36707045a7059c3cb0a982a70d9c4cbf22dd8d062208cad9c3c06a8ce670b1e3a4099c1cbee11f84e29c0d6860e766ff02c8b569bec486138a42e0c74aab2a78aaa30d66f74058ef582be6f682b857a84b66f7153854a81766f31cc88b6218486731d88c221966ef15b854284466eb9ba856e150a1359bae14e155a2959b9cbf231566e3325874622366df29c87c623f8c461c488391e5c7962ca808a1c966db2c88b3238166d725a897e2a68f3e0af66d329e81760ac66cf7cca11a105a26d9b2c3ba0f1812a11b6467350a4659b1c08a2ca87961c866c3326890a34e66bf9afa15e0f89f8d9afc3ea0f79ee17c6e20e7c6840e84166a79afa6a67c383e67b666a70fca6a59afdf9685983e288566bb9ae83ea103a1099aedf1e0f79ee99adc13206662239ada6ba88883ea7e866bb0fb841a7c466b78bda2060fc9f859acc03600e9e7994bc9ca94b66af37d9f699aacf1641d555727295559a9c41683f66a31a286865aa669f0f383da0f5a12e8a597ba7d445f788ba24e17da1c1860deee860840a84a669b30283b99a5e6969a6a2420f3a1359a6c3da0f9a1119a5e1ea86f83fe83d60bb9a5a0ba84e857681660bb15c856e82e66978a6a0ae161a12d8b0e6968b08dee8a4669737d8dea8a666939a49ed20f39f299a4c3e20f5a1119a3df0686f83fa83d654b2dda5494e7d39e23788f2588539f4eb88da4e7668b3aa96e99a1c8669a0ca022a6667f3a08e86374985d2d4cbd65594a0f28389851cdc6da2d487364258b9199ecd3a2208d2999dc09a028895999ccada2b88cad99bc37e885666b1a08c6e8da661b23fa6195f2e66a3098c225f2666b6788c2a5f8666727c956568ada2a3a59a25998c2ea0b9863248c665f3d290363d18a8a06287322618a0e218665b27b8245995cd4e994cb32365664f3a99a09355c52a3568d5639f664b14b9559991cd962cf895928aca2628a863d990ce8e685663f2f587b598ec91618689111f5c7d6013461b27c861907ec1fa01366373a99a1198cc08e025895998bcb220da662b79e8e855eec0925ee662704881a1986cc9a1f18d362238ba62ef89b697c57eb23a97e9984c9023268d3531ace3631a660b2e4905a3da65f72f58d3556fc65256f65e757d8ec654f65e33a78eaa59d65db2b78d9d975c54e1674f271948f25972e43a17e65c33a5967196fe58a1bd4fc309686523898fc1965c3fa105a0a5964cef2425658f7038e8e70264632208911917c7c22195e731329f313b1cec61eea52529ac20a29a58cf2918e813f0c5021a28fc23b158a727b80e2926588b03887a93b1c22a3b1588308293b91eec7ba3f253df4f782c93b1c68a79c4a6b29a8ec561ec22a411a4755f9c7325f94fbb7d383e2876458b3ee858961bcd7235b99f9618d8626c98e9e6c258633a38eaa6c35843610986e618a1c61039f0161bc3ce0fe83f67c358630f783e27cc5843610a11a7b383ea83c58436109eca100a0fd616c3ce0ff83f688558470f783e689b58430f583d27b6583b0f383fa7c941ef07b823560ce2767d383ea876582b006a461605c09a5accb42432468f1a396b21aa86965bc56b35ab869a633468f603868e1a996b1603c69e1a186a25c4580b007803e08749d327789d15fdc17611b57ef088904690957eb03b87295f9c0ee94157cf08a822654e49d327489ee58f479b29989411dfc79a1df89c12d8cb662d889c15f0d6462789c055efda166828e9a68357bb2ce845243257a72a486c15e8c22679c579b35d94595e4c4ee8dd56a736b8db26a55693355a33d4eeca6a4ee568f10d82513ffc4ee11b4fbb3ff8fb9162c65216256874318f9d559c73a24087b5556c26696d470f1c3821a1ab55573cfa621554c9fa2f387a54eec22635e93b9553c7063118839552cb6a0cd551b1ac86d1503c4d207753fb2f689194fdcc0a0ef53ef2ffa45d4f8e59297d53df93488694eec5ca3b151570919dce98851073cc8241438c2423cd824e3fdc54217e4f2f04a83bd29fc8fe225485f1b98a511d5c7563cb4213084885e29f8f2f62398923a3988929fc21221787571d598aa3a798a11d5ceaa3a598a5084c85e96382123af8dd61ae875662198724ff988e5a5988a35b84763a1981a32698665ea81a60628692366a0411d5cdd61ae875661f969261d8a6211d8e866058c9a61897a51d5c7562968dd61aea5e229f989a11d8e86326986e231a5bd29fca5a37586ba29f84763a18c9a3aa986a60897b22318fcd084c2123afd55e55a8eaa559421308496961d5d6a23aa969d084e5962a282223fd821261c93fe62397fa60d988a2478a6a1748db203b8d6e0938f2a3cb83964148b9e438893a1d58df9084cff6) (ReplayFast.packedGroup 6 0x2afa3b5a4fcaea2b886e69fe66bf2b686e22b886e69af693b0068179a4dc122a4b69336a5869e658692f02e8199a4ac78e1e2837694dc0a294d471f2ff83c51c6c71e1c6a40a0228b2a0dd69273418e79026c09aa2c69230488199a47cac22b18e41a46c1f214c69170539f45a44c1420f1690f0b782e6116480319f8c611fec7fa2808801a42c7d22946907892854e88b51131e29111a40cb4620b68ff0998e3618f68fb06184d207668f72ff8c55a3cc09a08768ef265899a16f68eb3528e41a39cac22b78d95a38d64e1bb9615779c6ba77968df16d85c608b8531a36c41ea2b68d72cf80968ef65a3088a5a1a34cdd63a168cf2638a51a32cd4ea1a68c72cc8b3625968c32b18ade31568bf56a865257a68bb2a38a51a2dd5f63b195b5a2ccb3a43268af04a8179a2acbd666e64439108f29a29c65268d68a3a28869a1aa98f1a28db0e1a49961a27ca76a16d84aa16689b8eaa4992eecc9a2ee451f07a851d991ca76294661329da4af99197f12eed04a9848a461f48bba92b68971ada3699f0c68a9f0651b9468375a24c6929e5688f6d680ee53a688b23388de50f688768c80ee518479b0828d761e668832409639a1fc4f61b4687b1ae86d1a1dcc3e2bd651b94681099b0e6c234a685357ea8521a49591a14d3b657ea852564687306184ca07665fb088a5f9a1bc6b61b4651f1eca51e1eb686b2d08d95a19c896227873a2466863926869e774685f2a48e36770863d67fcd6e35c99fda16e40a2594ff71598ff5a15c8ce529685309681860b0684f08881fe08ea5a5a12c37e17f45cf17385d2175998d173d5ae17395cd917cc769176847006801e06668431f0818a0aea4d221863d3299a3d1a0fc216086804da0ecc2a30b9b15a0dcba62ef985da0ce126611a1d57fde02e7f583de7fd682f0f08ac2432682b1b8892627068277d389367aa68237b09ea20ff9ea9a07c2ea0b885c1a06c9a224a85321706817898a27624da0951eac7b61ea8b2a8ef410323888da22b94c903fc0fe0008101a04d1be470804d976cac297667233758dca14b4a6b35e8a6997fc1360ed64f7275a4f592aca2292a6467151a46594bca5a94b653b15da721611c3ce61157c327497c1926c22a97f4edb27ba4991b6c6da3b664f32cfa53992dca7a92d63f3275a4f1412ca9241242fb0b382f9426c2e642650430baa3f1250c20a2788a5a25090428eaa42524fc9ca296893d1f5c89a225874a1f5680f3748dca6178ff23a045f324885f1a02c92229da807294a4ab04ea4a9503c0ee50362cb8b59f6a1fda2c98a0e2268a083d28c56803a00923e35b9259a00cd7635c93219ffc2aa0a9a6a596dc67609986b696d67fb3908a519fde0ba831853e81a66bf32a889d7c6e6be7c667f313e8bd20dc67ef0bba6a6104a6b9188c62229467eb9f9a1fe0ffa1c19f9c3ce0f9a2559f8e6ca11765571a6a5559f7e262808847a88267db7cb9f7e0f69f099f5c6e61b8a61d554c6de1b895519f0c25a5555ddf9f08ea23ab8af69ef9ddd9f4c9f69f3ca76256638327d8959777caf68e0938277793719f2c4d288b5ddf2a4892601286e236f8e1a270853227d89fa00a803a042804a08791c2452925a4c891824b6822223c8a5a08280ee94b9dde15187298e0caf6012803a26689be08da7ce4dc8e164e08af61b7804a9368e7e8e08532289a7ca16d63834dc8da28e067cf012803a08d86ba4e0555755582bd9f0caf69f0929e9f3926e49193463c991b19f3caf6012a7c214ca7be4cf86de37193463a4934e1ae8e7e16f85b6289899a3838e16368a7cb256828e0d286d19f0caf69efa7c24cf65af27ea5ad9f1c23627067c3386934e3a493459efceb23a993459ece6e63158bf639e50d724090d594ec9521c95d9f2eba539766cb5e3008af5757c1364fd5d233cf82c173ddd5e73d9d220fd9cd573dc3d273d5d5f7559cde0f79d11691c01a00b8179603dd9a60383f61049d5d603dcde1019cfd434c0962cd90d11a3ca921a39d9e9ec980e1a49a459eeceae65b521f48792222bd67b706299319ecca92767980e1a397019e4ca8e728c186063974d724e7927249c761049ca19ebdc2a710a7ab3a59c455a3c12a5a367a70ba82e61904d5f3578af5305cc162bd66fb02ca6f9788c2d278867a30b983c22b8804d73dc3ce73d5d9b7619d560ff9cf5725c12a0ed49ab26a89ae26c898e7669c959e7dd461029d6d9e6e79a7219c920fd9c759e6e79a737840273d679b0fe840e7556797096a4259e4e792105840e761679373d841a73f5d9b1059d999c1c3d69c1678f21694cd9e2ce9657e67874e08e9e4d167832fa839d9dfce9e65c674f2f98c35767ca921a396c69d398e5765dd9e7658e4a7615d9f3948e4e767677b06b815172dc4aa1299cb59ddd1ce9d467732c68d4235f676f02ba7499dac0ae0c867672fb839d9d8c8de22c88d66d0675f2c28cda2d3a60a0bd675b336a7572d38b919d4c0b212ea7499d3c68a640674b2d6831d9c0cbee9c0468f)))) (q (q (q (ReplayFast.packedGroup 6 0x28084fa9bc9b936e1890697d539b29e88a223188ea6ff9b861f193131c0861a0a2883d379ce9e3aa96765459c262968de6387cfce65e4de73a78eaa22888c623a9bfe6e187c61cea372223817e31b997a74886923d28f9613e8bd634e8c4e0848857132837e13041d73aa89de2158de637586ba3a18c6e32681d652f9ada6e4818a231954e74841d737586ba3a18c9a0698c9231b8e7e2918a763aa8e1e4e694d64c59aea4c4963664f825a9668222061869231187120aea03a2128f4a24181463c49b4e03b81d54e6ceaa2778de24e6818a5539d2257d82220aea522282902a418a471748c25a0b082ba1a48222563539b52393b250b825a088869206493de4e8873252a4de72158eaa3799ada6998ec66784de73aa80d2379aa2669d4de73aa8de2034a602a7389de748818a379899626d8daa372939a9059a56690a65e96a6417062a41657d9ac603b873292c8ed94e6c9064e664173b195b637885d23f481fe9844de73aaa9ce37880d29809d2206289de4e8a41669595d669080ee09682ba8d88de69976417378818a4e88eaa277a63e57d85d26b180ee90553a329d87021868906255828a20f93a21efa4d598fcdb206280d23aa89de3b1a5261a28f463d2a3aa9978fc640d90629a18c6e3a186ca069a63e17495b598fc5a27ffa01212289066446603980a63d034e61e26d80d198fc9de5359aea58d88ea0969b4e1869a761a285d207f9879034c0d295966032319d23a889475215ceaa277885637586ba3a18c6e3269d2238794be2319b91748dd226ba9bd258da60264f5d2398f822257d93b2592958e096818a9888692748663f98f948e6bea622a68906198fc25a4bda61b0629fb70ae954f3d2a3aa40d90629a152f709694ea50b92831a49555387c6ba3758e863268c9239f8a4628988a238794d64c5931223aa59a5539b4d387c8a21ae8dd63a18c9239f8a4628988c622d914645294aa553a599215ceaaa73885652f9ada69992fa4bd9b9e096868a55588c623a9b926ce8a9713e8bb9215ceaaa73885651d927e4a09a426a1825a2a5a62241884fa8eaa61aa7182b92a5c8c623a9a764129a55215ceaaa73aa2a3879fb626da61e215a88e9f0485736c8eaa2778a96215a63e58d5fb73aaaa32034a7c2a87828e069a8b6a88818a174aa2e7ed9afa08299a9034c8fe0346a1f214aa1ea8b948e6be818a988938b418a3aa13e938a0b16a2f1748db2277825a949868a5558f4653a8f323f1a65e3b685a2a8b9b59a8cce1e36c8eaa27788a22a58856034aa3258d40d32918c9a225a61e9f58e8603486ca0668d36010a835a8cc5d236c94d66ba88ea949868a6d38f463cc8fc63b685a2a8bc0e20c38bd613e8371215ca8a231948e53a825a949891e3d08f4626188562866a2b3aaa9cea88aa2a26da61ea8988c6a23e88ea2d6a2ba888db2277a56639f86821b181a6a8685d2a8988c6062a0120b1a4d680389069978a1277499c5a89d9f23b19ae9a88d45a3b1948da87d5f61a2aa19987c7c623fa61d9f0daea9f09bd1a23c5d226d8996277aa2253a9afa062825a8d880e2a87a88da88c5d226d899636c89de2a2891e296a6221ca9062038a3aa414a5261cc9ac6a87cbd624187b598fc8a226d89965359aea23aa5266d38f463cc8eda038a63da86d5f64ec964a58d825a231955597ac18697a504b1f190498f4c5d68f46a171d189c15e3d78e3fc6a13a038e7da83cb368ef6a0b0178b120bf563f1bb963da81c0e20dc64f3212809f027a4f1a80c3720d88bbe43269ff4178f81a7ecf3e9e5675f0fda75da7dc17e8dc69f30ba82e618c69ef2cd8b3243b69eb20f8846a79cb3631669e32b48c59184cbfe18469df2b98c59a76cc1a9f683f2102a1c18d8c2228d882b9a75e43a17f69d302e804da73c22208a95d5a72c05e0bf69636b1a9626b6654f953883d958c81e95869c70629a75a70e3b207769bf64f818a50b69bb1c48965a6dc25a95569b304987d9a6bc99e2946043064a0414e8ca46289a5721c493a1a6acc4e05d88454e8cb3220e539b25587023658b261e948bb22e88ca23b95fd22ed39a22e93a1a69d60a58b88be4eb69a38eaa99f40aa521a66c1fe71a69971bb9a7d702dc0a61b9a11934c18a1f0a4d1a64c42aa2b698f0f2a4c9a62c67a0ac46bf37586be3a25c0b61b8d76702698715a854617e69833dd8f01934c2c6934a975a5fcc121f6697b8e18a51a5dc8b2218649723587c292569732688e79a51e24a107a1f167fe94667f9a1d1d0c6e21d047fb1ba87f9a5bcf0e076696b0618f1250369673bf8ee9a58c6ee6be695f238814e30a87fda10c4d607849772a287c206288b2a1082ba25da95b2868f41905c7329055dc37708635a53cb222f76477289a94d917ca4a0ac5dd3088987a91d854e77448af22b8192917695732da9120988a51a54cace2bb8d95a53ca4e0ac657b2afa57915ee2de15ea15182be0ae84fa28e155a0bda52caca2ba8d95a51d9fe35d9c15a50c3361d18b7622763b7) (ReplayFast.packedGroup 6 0x231a41295d5a8759c8e9659b5073231818a63a90622a6a6222829a86653907231e954d63ac8c68ea902a9048e6a63a6a43061818a4898bb66506a3f278822265c9c4e4dc936e06194023d2a3aa40d90629a1aa1e6e492f6a6290a26df668731e88c69a16a3b3a593762988e964de9aaa65da49a8ea90622a690a22319b824bdaa1da8dea323ab8ea259d6a335998e9659a6a2fa8b8eae3a888f29889c25a8bea2a705a6166dd6a2b2988e964289b79a89ea263ab8ea26ff6a276fc8e966fb6a23a888eae3a89515a88d5063a595099eaea223aba7a9a88dc423a89c4d91acf0e282a469a87dbfa3a59bf5a71d5123a5950da6bd54e0b169a31ad867629e81763a2698b2988a5a707697727d895da58cc6e218528308890763c5906a3cc90628ea92820934bb72a387c623fa6e2a18a8b63878bb63118e0a2cf8839a18ce3e323a861a2dc03a01186e2066889197ecbb638255c78eaa412634a5fa571641340aa3aa06282c60b0897e904688f08882c5a18ca8e1f188fea6b8da5a03c092a644e8b38d82662a4863e77085ee2688e899f0ca7a05d8c52211884a1c189159bccc4e21187caa4484f2119485f249885d9a0d4ea24e994d99acc9a29f665f6dd88f252a663f45f9b9258d66074619b9258e660306b9f9197dc84a21087c624565eb8cca21e0f6a27596acb3e212653374882b194ac7c622564f3099a989937c7c6a6b889d935c8f22319a7192cc7c623f8845925c17e29fc7c629f5b932488a8e1f188fe9b89b918d0ca8e8d063672a387c623fa6e28d98c4630e8e1d905c4f6a1b63d306494d580ec7c623e931179ade166c95d2329e9d21785e50e24e9979748ca4a09d884963dd00642258eb231a521637c18a4d655771ae9575629d00a1be535b948897e21a5283a13824143cd8ea9269a312d4c186503498729e8176314846e2d188491f0c25a0ae893a05f87c124ec25a97a48631f188fa95b41d70759a3a92698f5075c1d69498692637485703b81dd1f0e37264347bb3d2a3aa40d90629a088611b6c4fa97d44c335386410e2ca8e9b88e1d0c4c69221542032938a4693c82b1075c25a949a7960b0818655d40eb2318a5e2a690628ea902a1f040173a78eb23aa81d65419c4a59982220059b1619d8c6a1ad847636a955a6a784fe174a86265a40170758eb23aa966654189de080a3aa41880166ee80e7297a531005ceaa3ac81d65999506096893a6fb82023d18f3208889de00580e66dd80ee03a42039e5869265a40eb1ee824d039c7c609688fa4c49c164a09969005ceaa3ac81d65419666096893a6fb87c64d9935a4d793623a79c4a22888ea6dda37295b931205f8c6e3289c1665a80166a78dd61aea59a43c870692d8199005c22209682ba3d28f963d18fc63cc869224788ea2778a8a36c85d23b689863f485a203980ea07482020c484c21b6838a005493b0888eb23aa89de231818a0ae8f463d2a3aa3cc9036418a6222a69c162808a5e9bc9bba6dd861a07f9c6a1eec5d668741d73a78eaa27781d61ee951619d967624e9bfe7489bca29788de2a6906a3cc84fa62980e203b9b862408bd62d487ae34e89f2a8380a20dd5d232a38eaa3a786764e0937e0998a7a1f188fe9b892f66e188ea03b98a63cc906a9889c262489b939b7a979629ceda5a09aad4bdc8fe1f1a6e22a3873a9308e1e31187068d94e1f2bda38679a493b0888eaa3a789de231818a24e9bca297938a2a6493b23182223aa8e9e2779d222828a9a418a3aa40a84fa948a4de31b9b911eec1d63aa89de11d867631a86b6a25a9ce5568daa31b8c9a13f87ba24e9a7658d993e174a86124ec8c6062893a55390620ae8de72828a991eee9ce4ec947650b94d6174869e064859e1ee82c524ec18a8ea902a0b1a66a94841d73a78eaa0758a5e24e8a76379951659d98622378e1d379ca5e2778de652395f64ad92b223782222a6906241a84fa8ea902a3cc92f66ba8c9a2a59ac603b8eda690939b37586ba3a152f74ac92b6925818a9489ac60b18c6e27c8bd61a08e8634aa9eea034de7297825a37988de2a690628ea902a949939a1f0c7c2062a529379ca5e451914a4ec8de623388aa52a8a965354de73f3942d24ec1d63a78eaa24e967670982228f49a2d24eca5e1f78eaa2778de652395f64ad92b26be88de2a69062419906a13ea3aa40a8b9e4088f324bd9aea2a5a9626b1893a03b8dea78552f708887de925818a938a5226b182c61cb8c6e2f586823a18d362658dd6a4a87b26299a41379ca5e09692f637988de2a690628eaa5264e6d39a088a9ce58d8dd61aea6054e6c2ba0af81861a098e2375a60664f4de7451914a5358a9652a88ce37952f70968a5e1f088aa2a690628ea902a379818aa5d897e0ae4de74ec82224bd41d73a78eaa27781d654596766189bca088825a379939a7489bfe1f188fe4c49b8603ba03a3d1a7961a4997980ecf3209385d668b531329e9311748c2223a78eaa277818a0ae8f4a8ea954e40d906231ba472)) (q (ReplayFast.packedGroup 6 0x64e525b2dd85a9441c8c6204a73143ece3694f504720490613cac7321ee4f0f3138849204c8c6904467b31ba4950ccc26619ea6d1086d55a08683322048bb7a929675204c332086826629e801659d966ea91821a4ec8676005966e460826629e881298faa62584873206289da1ee9682a7395d61a982c518ec20a94b43330cc821a49680169ea863a371a5ae19d86b2a7caa2227882220998a7a41180ee2ed8f0ea8b8f2a7094f0f4e080ee23a8dc6278822224889f67898e163628b8693eaa262a387c62948e3e7674bb7a88904603b86761aca9f227882220998a7a3a88f0ea898a8e1f18bb6a8b9c163cad06a08291052edd366371892227d8a523858e3e38e9d9d18ec332a8889e2088821a49690fa49f9aae71285ca23c8bb62788222186a03a07faa26091818a3ca8f328ea906a18e82b949fc9e20888ea26a785ca36d86a649f9c16082824661e8f2a2858f5e63a8e6ea58aa2549fc9e2088861a80e81fea89824663a8f2943ec332a8889e2086925a41180ee43e9aae9288f2a8eaa49a65e515729e82b2207895943ec0ee27882223a89a9e172a4a243e97e9411db763a89b852eddc2608291552a0c9e208886aa4a14813204828e186463b282a4710ccc6765a08a820058a7a099821a0cc925a18e89062f3955227e8bb61f192f6559a4a6010a92d2edc9e208881a62ed94d653a951651d942e08286a6172819291082452edc9e20888bb6172927e6ff9bd264f820a411940149fc18a231a0112edc9e20889aae41c9a7518eca820058a7a099821a0cc89e2496863a4b7927e4c491462ed5313278822203b97ea2828a5a8d88186653527f172927e2ed52df08894aa6959b5a644a49a172820a4114a830058a7a099821a19d833220496822a04d2723a80ee77c9e49204c266241861a1c393120858a469e988112a0c92229e8266086925a18e8a8e1f188fea18a6e29b78a5238e8a82a2d921e6e480360108026451927e042819a03b81861729dc52a0d2d64b69b9118ec67629e863a5459aae6e19bfe1728a8118ec9e20888d264b794d664f9a7623a80ee06185ca18e87294b7c9e208888b63c3947650b86a64a1cc7a064a9ad3c3c73222d89e208880ee06298ea2a0a5061ee8f0ea134d2752a9a566449b4e06288c631e954e9264a83278822203b97ea062863b282a3610ccea3ea71421b556821a3a58a623ab826629e833259a964e19d89ca4ed863a5a095d918ed1864628a8258592f658e88c618e8a992a0d0a218ed0628eaa49a56443330868e963ab925a00582220cc9c46706820a35ea4f6a88a52e03880ee22888c66deaa2627e8bda3c643330868e96298925a0998a7a00586760cc863a5a0928518ec2222988a6a4ca932653b97ea6d789064bd9bd606288c6069a0110ccdc2208293ba5a09aa9086d55a0cc8e962988eae496826629e801659a9672462918698186764ed88c618e828a08682162048d2658595da08a8711204c9f62418bce1c0aa651c4c8c606289da428873241887ba40a8a8118ec9f619d918646289220998a7a0aca6d2a5da38255b8d8e20788121969d7aaa0a9790ccd55a18e8e963ab826629e801619d86b21c4828a08682165a09c464da89f63719e2638586d236286b2a7c9d9e0d284ee38f85b60cc863d1c4c6763a58eae0998a7a0aca6d218681465a0aa226279b7aa8a88ea41da87265b463b27882223a58a623ab925a005a9ba07f863aa889aa217282463cc906aa8aa47280e88c66fc463b005925a088a9ba085828a07f86762788e96298826629eaa3a27d863a29192860918f3241aa472228883e4c486de25487128d3a38645390a24b752871729286571463b07f89e2088a7a657182463ca8f328ea906a91ca34a18e86820b18bb6a90a9a2536634b8cfa34a2ba89566e49b5252b88b65365b5342888c66d455c727885ca51e8bb613e9a7a1b488c61a08a9a5719061a8ec9e2a8ea9c5a6ec6763a58a623ab826629e82b29b4861a05ca9baa9eaa7ea889aa2a9d9b79aa0cba2a9a6a7f13e8bd29466a7b3a58a62a719b826aaaa7723a80ee1728729a9ccb423686a6f1029ed9a1ccf16a1c6a6b3708e15349c9f61ac8dc678986d238589523478d262106a671e9a4b61d06a634ec88ea5846a5f012802a0876a5b07ca8f1a95cb2e20b4aa72ea8e150ccc9222548d8e362a34a0cc8a2e2a988490ccc85e29487ce1f28331a94c6021716a4f2cc8da1a6ed6b2a6e90c9a68c19250c5beb1b986de21254d36fa88f25345e6f79b824d9a1c92e24a852d985cab2a5d525b496955b11d8c6a3729559688d5023ab950d556c6761ad955a0998a7aa68a33e0ac525b49695ba3a595b5496d25a4e2d26268b8eae68852633a88e96687525b278822219d826629e925a632945e68b8186298938a49792622a690a223199ca4bd99f5496c9e20888e9651698c6495925a06194023d2a3aa40d90629a199f26e492f6681a6166716a4b3a88e965996a473a593b2563964a45f86aa2728a5a2ed9636) (ReplayFast.packedGroup 6 0x2ec89061ec9b129f080e260884d60774703088824e0868a7a0059ac24b788ea4288712418906a41d9ae68ea8f323c5931207f80d26c4870296981de19f84d6608470306198f9186e5163a1424f0938716186966a3ab9675186c9e2088871609392ba096874218687020ae8f428ea8b9e4188a8223c9c4a706a3f24e2470305f818a8dcaa25186c0169ea89fa2788222186a03a1c081fea89818a23182ba3d187ba3cc872e09080e258e474300587169ea89e2088824e4ae821a29e874203b8776a8b906a3cc82421ef9c2608293891efc2223ab9c1a93d93891ddc74203b987a278822227d938a1ef8f468ea90223cc9062090a4a291c81fe298a3826ab86ea371a42a1dd47bf24ea7ba79a47436e18eae6de47171c5824e1d0964e296801659c92ba59d87be42896163ed891f5768f2656e47bf08690628eaa8511d0c9e21c5824e4ae895e241874227e8bce3ed95521efa3aa4188a82231891e1f1a6e28dc8a7e55990d602ea92e1c1803e0108af608d892a36ea449247cfb669e9bfe3c999f51efc93a94998e51d0c9061c5824e4ae825a29e80162a29c4e708a98a389891e36a8f423d2a3aa2868f9641887be2a088c6a87a372218817e31b874265d4dab24e9975257c9e22578f428ea8b9e4188a8223a9b866d7a3f26724a839888a9a2989c25257c22224e99166549e1603ba4f6632471709392ba005871659c89f659d95ba3c99bd6576471709392ba00589e21c5822224187a680e93764bda35e1c3471708889220868a7a005871627d895e1f188fe9b8a6de29f8a823d08ece3fd8e428d0827209da9768e0884635886de3068af6497937e1948a623898e5d2a0c25a24ea5260ae817e489495f278895e8ea90622a08a626d48a992a0db863ca9bfd257c222096a5260ae818a6f59a791c5dc4e6e08a6223a8fce65d467b1a6825a06288c6955a6d61ee424f2578e964ae869a38a821a093aa4a2a0964a19e8fb6575a9ce9498db6a868f52218910a31b8e6d19eca5a1a68e2a0969612a988716428955658d9062260a3aa3d78e6e19e82c12a0ce96093917e460aa4a25792ba1e989f6584871658d87c623fa6e29b78a7e2a08af51c5c9da0968f2a955424f2578e964ae8ea29438f423d18fda3cc824e36a9c161c5926136ae50e3d18f323d08fda27882223a5869a38a8ea209689f649890e203b9b7649f89f32f6a405093d2ba9438f52442895e1a68e2a09389f241c886231b8e6e36a8f8541ccfb69438f463cc8f423f689e20888e9641c88c66f4871667c50738ea90623a5a62241c9bd127cd2ba257824e943a3aa4188f463cc8f423f689e20888e961a68e2a09689f223a80ee98890e268149f39438f463cc8f423f69b5a6718717278869a38a825a0828942a619c69098e3aa418826223a8f2a9889bd1098db4e27c9b59093ce960868a7a24887a609387c623fa6e29b793ba29f8ff6390a342098827209da38221186de1c58c4ea2c8af60f092d647988ea7c64ff727d8a833628dba3834a7f23f87c629e8c3a323a4c22118a7e1d2816a066424f9438f463cc8f423f689e20888e961a68e2a0968a8203b8f2a09382423fd99f12a0c7a63a59b4e2318a826444da72768f2927cc8c6988495f3a592ba1a68e2a0968a7a0058a8a9ea9a864db8222278a50e3d08f463d2a3aa3cc8f96418895e6df89061c39c1ea62891e9888a1a23187bea87a372218997205f8c6e1d0c312a6a82111c3c7021c3861a27ca4b607f82161d0988a090495f3d4910a8ea90623d18f3240889e208880169ea8e9629e88ea03b90a20938242a6281fe2488f2aa8788fe9b7895e5a0827a95ca341257c95e25989921ba8da61db8c6e25e8e6d5a0e6de23f9a2636585661508d4e8a74f2b23a818a3ca52bb086801663a9b225a09aca6c989fa4ae92be57e8eae6c689062f387a66bf993a98888c66fc9aed64ed0662e7a3f266b568308698ea57e96826c68eae6c9568303b88ea278822208680166c89b2629890a21c497ea4199aee2e7993a5a09afd64eca7a4ee99ae4a085ca05f818648958eb0868e9657d8e963a8821a6c5821a3a88e96695822264e9a763ed89065548bce27e8e966be92b269086a663a906298888c66ba9bf31f1a6e221890d632387062bd8dba3e158eb3a5a3aa63a82c6a7d9ae969dc7a66c55a570869a563a582226b19afa23a9a769885a573a58ea20869b1664e89f627882223a5821a6b199aa03b9a563d18f329289a426f5cdc69545a77418a3aa695d40263f593b3a5821a0059b1d61ec8f223a9b795a0d9ae8fc9b2558ecbda1ec55c73538da155bc8f22319ae1556c8f223a9abd439c99243954d76ad9ac68fc9995489e6de1f188fe9b889f629f8c8ea2d92266398af63629e251e9c9f62418bce1c090e61e953bb23f87c62488a7a0a3827a0a5a9768d0884630ea8e94cac0ee3cd532723188ea6ac52f74bd9bfa94396314c4d5f24b7822227882414bdc18a096a5560ae822259c52df6b080ee57c52870628186))) (q (q (ReplayFast.packedGroup 5 0x63f9b166b1a96a3d241e309380d2098872e36f8a920868a7a39f8e862938e2e38c8ca20788a6229692b24ad9afa2ac985e286c9f642f4a077779355280ca4a92a49bf304a911257c5a618583263eb83c5219c9d6977484f375a599078e47241d8f16086884e2198af676790763c590662e78a7a3858e0a27d8b322cf94d697d80ee051829607884c61b448674a8928e2d491f5213d2a64a48b5247e472f36fa61e99aa56626486e21d28e2e06680422ad8e15098c24e0348dbe96b82611c0d35e4d9985d098c7028ea90623d28f1209889e21cb87be2a68a626fb9b4e2d4993d1cbe3aa418818a2318f2a5538a9a2989b7631d99111c0c26209380d236f82220868702096893a949a7960ae86820628e8639f8e321cb47bf23c88ea6d1472f6348cae2d78b762138e151c3ca7a19f8296a7a4707a79883d1c0d56e1c09aea3ab9ae1098c24e03489e2086a4fe1c18f4a3e5870e09888c623a9b4e1cb86ba6928f2666d472f64181864b192c236f8e8639f8c6e3248a460c4985e60b867e13d8985098c21a278824e034a4fe1c1870e096a3aa4188f463cc8f423f682222a68a06298826227d8ff61cb993e6d399f21a4874303b90e11cbe3aa4188a9a2988f2a4b592da2ada5451c3e3aa41893262a68a626ba8f2a6b1470709380d293f8dbe088821a29e8706096893a9e582ba1a0818a39f990664f92024818e2e03b8ab662da54693d89f664b470727893261c09aea6ac98ee29880ee428818641d92823c5867e07784ca6044703088818a0ae82c6282868291c8e864188c6ea6740d3278822209380161c0825a1c1870e80ea372034a98a05f82ba3d0a3aa2e790622a688f27109c128fc9a191c3c702005872e1c3874223194d11d0e3aa4188f4a40da4722808a627109bf6062886665c470f00587021cba3aa4188f463cc8f422e78706278822224187422a688c66fd930a1c39bce8fc99ed1d0c9e2298a98a4db870d1cbc2221cb47071c0824e005874203487061ef8f4a8ea8f12418a4722989b7e7108b5265c47bf24e99661ddceae65c4743088872e8ea90621d09b4a6fd8a6242847438ea906227888c63caa4722989b7d1cbc25a4a182b91c1c8f223a9b711c0c9e2093821a0059b1e29887021cb9ae61c188c6950472f4ab92aa2a587173ab9b111c1d2ae4aa89e20888a9229e9ae606288c60ae82c62a682561a0906241d902a3c5a4e2948872e31b8e823a18a3e2918e2e38c899626f8dd63748dde1c1a5ba) (ReplayFast.packedGroup 4 0x286820208441d709380d2098872e36f87c62a482222788a7a075825a07886821ae86c69e595563d18f4a8ea8f323c4906291c8a620908e7a28f8a4e29f8a8227d8a1a38587022d9889e22389f63858b6245580ca07b4a7f64498e203ba4a2631424307581e21a0a7968ea906291c8a623d28f963c4822209695561b186ca09380d2098872e1f18a7a31b8c9e32882422b18a1a2618a7e08481860c442433288c9e0908a962d492da4b59b5a3fd8af52a5dc164d9935e3fda585090d21e3fd994d078c1d609380d2098872e36f8a7a39f8e8638b8e3232881e291ca62229882423d28f1229f87022868a837058b526d6470338c8e2e1c08b524b59ddd29fd21e286994d090e8929a08a1a48741e309382620348dbe3a18ca239f81d61cb82222788a7a418906a8ea8f32a2481e20908a1a3ab991265398c603b9e6e18e420329e8176314884a0808b2a3824a1b3638a19090ce3238b8eae48741e336f8e863288e7e2938a920888a7a643996a485921203b824207fa616652a4f662f41d709380d2098872e08889e20868a7a07886821ae86c629f8a9a418906a41da3aa3cc8f1690990f2075825603b8b5209081fe0aca6d2051a8425e54a7f0888a0a29882be)) (q (ReplayFast.packedGroup 3 0x5798a623ab90a257b87a6577420336f868239f8e8638b8c6e080825a1a482420ae89722a68a6256342433d2954e40d896a21a4203988916645895f65798a1a3fc8eae57b41ef062a3aa40aa4121a08e8631b9359078c0d2005963206288c608695f2096824e59b8a62078958a1a4893a904a6d64188eae1eea622428966225c96464e8960d078c01637595d23c995b1075c0360108199034c24e0348dbe96b824e03482621cb822208681d622888ea23c955a997990e4b387c23d28f9607886ba6948f2666f41e30618dbe1f1a8b61cb8a7a39f8e8638b8e3231ba5861c38312) (ReplayFast.packedGroup 2 0x34824e08088c623a88f20c4420308680d20788202578824e58d8a6209890a23ab831357fa4fe58b4263418a3aa24e957d080c24e36f81ee418a62206280d20868a7a080826209682c2369824231b8e861ae8312580964a93f8eae590431336f89f63858bda58495c23c9959d098d5f6))))) (ReplayFast.packedGroup 0 0x80d02a8ea98dd078c1e2))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(5,31769119),(25,14315832778760),(38,31854774933),(39,32935873173),(52,14100519989777),(54,14321487269511),(57,24202298038801),(58,1750498319345136657),(63,18151611834377),(64,27678515789),(73,8811378329066123),(105,105615),(106,17074673999887),(117,83599),(120,14183752285713),(123,7448935515048132113),(126,917783781660550981291140),(128,14538715573272081),(132,55662636),(134,27563704863),(143,19248976242696),(144,10105486972067342),(146,5047131594090096648),(147,17482287169041),(148,31854777994),(151,63530651),(154,16524545476653),(174,19657937923086),(175,19662099985430),(176,19662099985422),(177,19662099983374),(178,10066995192540174),(188,16524543877803),(189,20079522633765),(190,39209687077),(191,20079522630148),(194,32936921749),(197,20210785996294),(198,20217230548007),(199,20217228447238),(200,20217230544390),(201,12806297308811),(204,27563743892),(205,30917873286),(226,298910405483810527054027113626),(227,33350322837),(228,20073078082052),(229,219929),(230,31320526479),(231,10492233332577802),(232,10492234943190538),(233,10492234943714826),(234,24754744513126),(237,25009673866),(238,31455795371),(239,31452124810),(240,16105367230090),(241,31455794826),(277,43851402),(285,66942647),(291,156453),(303,16448427742887),(304,4512236522647147674),(324,10770410850248210),(325,10774259678341171),(326,10774259140945426),(327,10774259677816341),(329,25012299413),(330,32529542323),(331,32528492178),(332,32529540754),(333,16655125669522),(350,4402139183844452885),(354,3147425749830305868308),(362,17487022116011),(365,25549431974),(366,7754674625652869),(371,16517133819961),(379,32123213453),(380,8670639898856598),(381,3429010652493803568),(388,16311928313499),(390,8988397954235534),(392,2309849960702910756523),(394,199463),(396,13081982624938),(397,7826077119501962),(398,4088064381053465),(409,20080728492548),(414,1173118888356141088273),(419,29979405375),(427,28641167508),(431,34288006839),(438,32408969417),(444,11406619798704197),(445,11406618723912196),(446,11406619797654020),(447,11406619798702596),(449,1135558118185583730317452),(450,17141943347913),(452,1750639056296619025),(453,4476027878284247610),(454,14595962014384),(455,31858448010),(456,15695473642116),(457,15696547383940),(458,1750639122732821512),(461,2021313874566876678),(464,199368062840974584104923133389841),(467,33484826837),(469,34156402732),(477,17058566029870),(478,4439755275991616150),(479,4439755275993715350),(484,22860613667),(485,31328406153),(486,6129158860989295129),(490,1996074744839839223940),(491,15970888681608),(494,5173551314386062350),(495,4330717379861715985),(501,2198916836179791387780),(502,16108059989642),(510,11694763786934796),(512,32274487485),(515,4511953607518947994),(516,14537822081400337),(523,30646815381),(528,16245767637132),(531,8987851014893218),(533,4902736167317021198),(535,17209723291290),(536,31998188233),(537,2291915846417923609),(538,11759150178274318),(539,11759150042745870),(547,16383207118022),(548,14321487285390),(549,16383207117966),(550,16383207115918),(551,16383071587470),(553,16520376848465),(555,11759356201950751),(558,14183085416984),(583,4582069452575358488),(590,19661701529105),(591,6677218756628),(592,1071661547869930533913),(594,16868142848172),(597,32805067465),(598,15147331848340),(599,25682597543),(600,16796599290004),(601,16797136160916),(603,10913279717174822),(605,1126911498020117294097),(609,8071335862427821),(618,4259257238720895525),(622,26759229106),(623,53310635),(628,55636569),(636,33476940471),(640,8424348892370575),(641,1173383275489212345697400),(643,7588219999860067350),(646,17141943347917),(650,15212555105962),(666,4403895196725782),(678,24202299093072),(681,17144227934409),(682,12814822678501420),(684,603204246493442935081223322),(685,4602449191089046690),(686,7011619336587609122),(724,2510795640828675764753),(742,24755147166280),(743,213845),(748,8530729728574626),(749,17486991901208),(750,4602165305551708322),(754,30646815373),(773,605607921918219961953244322),(791,8460705125734572),(792,32274487468),(794,66972859),(812,34154340046),(813,32126883466),(841,3751786640177377809),(843,10703760611107372),(853,17549016788147),(855,1182864974000693092902050),(864,586654635569794725979140),(868,17075374246100),(870,65137364),(873,10104591201091089),(886,12806297311397),(889,24202298040347),(898,65399016),(902,66974395),(903,566865534806481813436712090),(923,13449173917031486),(926,34291182830),(927,34291182782),(928,34291178686),(929,34290130110),(930,4601425263760070797),(943,33331107864),(944,7081983121665035268),(945,8322989976095),(946,12815647582245420),(948,276136600307031751799606276),(949,221977),(950,19257708261896),(951,208749),(952,199475),(955,203529),(956,207625),(958,1145719587597311040556),(959,201485),(961,207629),(962,199439),(963,4349224717300882060),(964,217873),(965,221969),(966,8177645703238280),(967,6733227524708517),(968,204565),(969,8597867883039),(971,31452124813),(972,215833),(973,5047132006406958088),(974,4511425704497862283),(975,181023),(979,8777501774025392),(980,221983),(982,201509),(987,17487022118055),(989,203559),(993,33484825289),(994,20149851937836),(995,12674015933548601),(1004,5840788570236004868),(1005,33483494071),(1006,2253679302109797833253),(1007,211767),(1008,4406369501080095),(1009,215863),(1011,1750639123141246489),(1012,1749476389053805076),(1013,204601),(1014,213819),(1015,4511953607518925965),(1016,201533),(1018,204605),(1020,4602202831495201954),(1021,65398485),(1022,213837),(1023,16243074877580),(1025,201541),(1026,203589),(1027,191301),(1028,207685),(1029,208709),(1030,7083676930625537058),(1031,2217922837779799710874),(1032,215881),(1033,215929),(1034,211791),(1037,217935),(1040,16861685962389),(1041,12426759756070417),(1042,17555867409097),(1044,7444104811786046486),(1045,199535),(1046,208745),(1047,208751),(1051,220001),(1054,208769),(1055,201581),(1056,31858448555),(1059,203625),(1060,32677140652),(1062,25010984589),(1064,24202299085329),(1066,185137),(1067,16861283309733),(1068,12941304031765),(1069,6732746083607690),(1070,8599858836490885),(1072,28506688165),(1073,201515),(1074,30646815364),(1075,204661),(1076,31865277069),(1077,8495405637407428),(1078,2310120247737570400922),(1079,17144361864838),(1080,389390747736080220227266423816),(1081,65392839),(1082,51730597),(1083,16797136956100),(1085,16524545479340),(1086,34290916539),(1087,6903672856501586966),(1088,196431),(1089,3418735867608593),(1092,16039743163012),(1110,4602519352599741602),(1139,151333),(1148,17487425036006),(1159,8530729332963374),(1166,2198555448270330287631),(1174,17487022085799),(1226,2584132010046342310929),(1250,34154267188),(1254,66968759),(1255,16520080302616),(1271,520199608483262426000398),(1272,33331143212),(1273,19735533097489),(1274,6020684891277254161),(1275,16524529194661),(1276,16524545479372),(1277,32123213450),(1278,17143423148748),(1280,10071464107322385),(1283,2510795640828674187790),(1350,25282047664),(1362,31320526470),(1364,17143550808771),(1365,1750392832935080982),(1369,8495405637407368),(1373,17549116333080),(1391,3357090276619872792),(1393,32943220915),(1423,7465694306535960),(1438,63274172),(1439,896327196827633597977),(1441,156459),(1442,32932193938),(1443,62215821),(1444,33199580821),(1449,17479206497888),(1452,32928516740),(1507,2356363878522562372770),(1508,33735136906),(1510,8537486174736),(1511,1804118820294498826),(1512,5588725115503012377),(1513,29980718262),(1518,62212749),(1519,17488096051252),(1520,33341616724),(1522,14041888381492),(1523,33317482007),(1524,16731107346604),(1529,813100675710062962705),(1530,1750638641696484369),(1531,1587452352362197524),(1532,32805857940),(1533,8317624584854180),(1538,55650955),(1539,8318861535430701),(1541,32928516757),(1546,55650951),(1548,2253895688062967504941),(1550,4401504215877573157),(1552,6626779440683053),(1553,8316454708729381),(1554,32805065364),(1556,2032643267233299106948),(1558,8316453904472613),(1559,8989294401258658),(1560,34140123706),(1563,14585338063456),(1568,8601357543961),(1577,13975078960138756),(1587,34288015038),(1597,185157),(1663,16521160354416),(1672,17074673992208),(1674,17488064594484),(1681,27425577607),(1697,17488064594456),(1738,8742244632813583),(1764,1140123308583853669303450),(1781,33483501751),(1786,16247378249356),(1794,28485937760),(1817,1749582148462719508),(1818,9857679023157780),(1828,8318861532272685),(1829,25009673869),(1830,16524812852395),(1832,14172867535375),(1837,8389224075910699),(1853,7859057904404525),(1864,31729223835),(1879,32123213455),(1893,16799286261885),(1894,4530145099213014178),(1895,8777570231616674),(1902,8777913827689634),(1903,3428939867694849544),(1904,4511425704489997978),(1907,181017),(1908,285722634629463719613838361),(1911,8530729332982897),(1913,66974903),(1916,7327705995700744),(1918,5047132827281795089),(1923,17074673212009),(1924,153383),(1928,20217631100425),(1929,33484288183),(1933,16383070510219),(1948,1737169407007947760140),(1949,5047132831443332113),(1950,8989020060222626),(1951,6128983214411520585),(1952,62759567),(1990,3753621256284446765),(2029,520356568290487494519822),(2045,2180108500249846241806),(2064,2253930516872282267167),(2091,6626916070092853),(2094,8597240907065906),(2106,16383207117454),(2144,2254760378779105778212),(2184,4258096021049998381),(2208,2180469422367125315629),(2224,16798737560114),(2226,4258307123239483448),(2254,20079520532996),(2255,32528492181),(2256,8811239547181722),(2257,34291184318),(2260,4367839247170372770),(2261,65398935),(2262,8742592823282888),(2264,1587239527471389704),(2265,1140123200426475392943258),(2266,34288008379),(2267,17486887361703),(2268,27836912270),(2269,33733826186),(2270,13353362459780),(2271,8425243860378778),(2272,17140733544596),(2273,8847113526539938),(2274,1088250721305268557792410),(2275,31858448015),(2276,17005985766591),(2277,4439367835572841607),(2278,32125832838),(2279,31452124815),(2280,8742248285573317),(2281,17069305260041),(2282,211743),(2283,17070915906064),(2284,147217),(2285,32274501324),(2286,20217227660815),(2287,15696548432516),(2288,171793),(2289,5912387943879447048),(2290,17205419931314),(2291,20493313791503),(2292,7256508181782543),(2293,17487022118121),(2294,30646815371),(2295,20287290891280),(2296,4241209726855632538),(2297,6489413230045743153),(2298,25012299410),(2299,24766020903017),(2300,23381421615641),(2301,27295045803),(2302,203557),(2303,187173),(2304,199467),(2305,33481142455),(2306,27432946341),(2307,32529540747),(2308,14536653850295825),(2309,17555862419117),(2310,2021134443440513028),(2311,16860746438821),(2312,16863704746628),(2313,19662099985433),(2315,156455),(2316,20287290891308),(2317,4511425016225936533),(2318,161567),(2319,2356454126572803556514),(2321,5916926727877330952),(2323,5588619561984085017),(2324,8318658069502604),(2325,8354875116201114),(2326,2217886738614036568218),(2327,15145580439692),(2328,16524807346319),(2329,10774465837557287),(2330,18772907535374),(2331,25011509419),(2332,24202299088921),(2333,33738008716),(2334,20217633197574),(2335,24262142864398),(2336,26327889226766),(2337,4511883240118262426),(2338,16868546303148),(2339,14595962014345),(2340,567737463705964634997794),(2342,19661164658193),(2343,7754883076790411),(2347,8742383976032916),(2348,8495681052187276),(2349,27971127435),(2350,26882675334),(2351,187241),(2353,1145039672863351646028962),(2354,2309849960703174187652),(2355,2092913038017704470),(2356,1425851497592925201),(2357,4330716142911122449),(2358,34290105531),(2359,2310138262135676155022),(2361,26881102468),(2362,17142476016260),(2363,26895258246),(2364,15143429023884),(2365,4403894786731016),(2367,34290918089),(2368,14041896262281),(2370,15695473642125),(2371,19670831480345),(2372,65399025),(2374,15969808369796),(2375,4331633287440468104),(2377,38401764895),(2378,16383207119502),(2380,4259152723946055820),(2381,28507736741),(2382,8597928077978133),(2383,34291184366),(2384,19735533105232),(2386,32125832847),(2387,2032968233056112547972),(2390,16864778488452),(2391,16864778488461),(2392,14596633102989),(2393,17557085610703),(2394,17557084282567),(2395,16383207118025),(2396,33753787108),(2397,28325467697232),(2398,65137383),(2399,17075376607944),(2400,1206513730503194565161998),(2401,4602202692574348450),(2402,166693),(2403,17483233017940),(2404,185097),(2405,4257600674257446925),(2407,8811376985609370),(2408,10068163423646225),(2410,4421846912977966220),(2411,65400009),(2412,3699790403672807046),(2413,66942642),(2415,10315903189158404),(2416,8953889749516824),(2417,66974409),(2418,5174429134292280346),(2419,4367909821669803170),(2420,4422058708693517474),(2421,1465023086632748851670037),(2422,33350342356),(2424,34123072024),(2425,6552830678428184),(2426,2254760801820231104557),(2427,19661701529102),(2428,4602343361617167522),(2429,4331774299940685964),(2430,33484301029),(2431,25009673871),(2432,2143213952437066145289),(2434,10316731723073608),(2435,4602449462601284770),(2436,17074967653012),(2438,520356568290487494519825),(2439,17555867409094),(2440,47270111824),(2441,27686410886),(2442,4602061611485199522),(2443,8354456611145864),(2444,15147331820165),(2445,16270016564),(2446,16521317686420),(2448,17471556075572),(2449,8811377389573274),(2450,4602199319946030226),(2451,16509483401268),(2452,33350345965),(2453,33350343347),(2454,9859946764315668),(2456,13081976271924),(2457,8495405234754184),(2459,2180108496390536846893),(2460,32275012803),(2461,15147331832453),(2462,8495682662785167),(2463,8988400770710690),(2465,55405747),(2466,16265799710),(2467,1644936749329871821354),(2468,3212766672973224491),(2469,4257672983957496877),(2470,32126884011),(2471,6266673246263851),(2472,8471211572),(2473,4258024414549932077),(2474,181009),(2475,6624298947344396),(2476,17556679805063),(2477,40705670),(2478,4257390680305859117),(2479,17487013709454),(2480,4602167302579916976),(2481,31326309001),(2482,4259644135578883748),(2483,2180108711355797757997),(2484,14112771093652),(2486,17144229513944),(2488,16592452820682),(2489,16524814698700),(2490,8315765919869461),(2491,3212766661833941013),(2492,2226803161016255994508),(2493,166665),(2494,2021204812185214991),(2495,2021310365301481487),(2496,2001325435797643274),(2497,3948284123815949),(2498,14389802781321),(2499,2021525323584129549),(2500,16455819415183),(2501,5282166917628467244),(2502,31856088719),(2503,20079520533001),(2504,34290362002),(2505,20073078082061),(2506,185127),(2507,10387100467251272),(2509,32126883471),(2510,32139230891),(2511,17486879217319),(2512,16509752636016),(2513,2236333553466789681826),(2514,20218436406790),(2515,6561189349643294764),(2516,39489129999),(2517,12674085459118152),(2518,12674015933009969),(2519,2003297549625090597),(2520,14183077026321),(2521,10492576929961482),(2522,20217230544393),(2523,20218436406793),(2524,6705727369720653349),(2525,39354912271),(2526,4829407945452687876),(2527,17059508437550),(2528,10492439491008010),(2529,34142484601),(2530,8949629135909912),(2531,4330711334426779663),(2532,15341098639887),(2533,19662107328025),(2534,7859057902819373),(2535,8318859893299725),(2536,3356741605425482884),(2538,17488096063585),(2539,17488096063600),(2540,8988952148429004),(2541,7254583902216719),(2543,51180145),(2545,2272956331817464046726),(2546,3212763157005622801),(2547,29046966420),(2548,33476151444),(2549,17555867672259),(2550,4257602198841612812),(2551,1811173830294194124847),(2552,4259644135578884772),(2553,8315613968881189),(2554,8315629272586789),(2555,8316453928327717),(2556,33483476104),(2557,4401787344434260500),(2558,1201717365877137086182554),(2559,4259185498831222829),(2560,28505338485),(2561,2310156276534588028047),(2562,4512023976665494671),(2563,27425327757),(2564,5146419632601118),(2565,2254040225876890908720),(2566,7436708938853522),(2567,33065617046),(2568,2179892115261703333900),(2569,2253678528049456635916),(2570,16934844335766),(2571,6556135953077380),(2572,2180108711771348426797),(2573,8989295878964386),(2574,8457045773939757),(2575,7507624615810182),(2577,73349),(2578,2898338761752725707290),(2581,4330500226315229712),(2582,8600133716494996),(2583,2355930438870175134859),(2584,4349753514347820698),(2585,8460632373433486),(2586,33350345893),(2587,34274899632),(2589,2236405857491958192802),(2590,34274897584),(2591,32396376237),(2592,4584151044463303704),(2593,3609436509848482313),(2594,13756935739956),(2595,19662099984910),(2596,19661701529113),(2597,66968763),(2598,28388538203665),(2599,16796194261652),(2600,17479736786463),(2601,3357090281319328821),(2602,16592691826740),(2603,14041903602308),(2604,31854774916),(2605,27971654851),(2606,8811239547180186),(2607,12798625085976),(2608,32677944012),(2609,16317309627028),(2610,33350313637),(2611,8811240487490714),(2612,34288008375),(2613,16864779537037),(2614,14042574690948),(2615,8672011197443750),(2616,4583130069118257688),(2617,65137387),(2618,17488500085946),(2619,29175148210),(2620,28497488530),(2621,16524543891627),(2622,4903897732499644940),(2623,17549017314986),(2624,26486065813),(2625,3392981840172441621),(2626,4511883240118263450),(2627,12942929381004),(2629,2179891268079539214865),(2630,32529540757),(2631,34157218490),(2632,37558918),(2633,8989227832695505),(2634,7473476686678704),(2635,37557385),(2636,8949354391961119),(2637,37558921),(2638,14041895736455),(2639,4583483298533962906),(2640,7297070828166278),(2641,3392803513667969066),(2642,65137347),(2643,8742248823246024),(2644,65137315),(2645,2310156698885835814059),(2646,5174431337616544794),(2647,5984762471740103185),(2649,137993),(2651,14501465305652236),(2652,34291178707),(2653,17143954774676),(2655,14183645927050),(2656,151309),(2659,2309849960703166056493),(2660,14041767811716),(2661,3825462647154051638),(2662,9861875212762649),(2665,8458432386474520),(2666,8494579929420973),(2668,1182753896725525078054541),(2669,10071468409634321),(2671,14172867280399),(2672,10103418794548232),(2674,20079522630153),(2675,24460148247),(2676,3500503231390880388),(2677,5174429134292276250),(2678,6204150617763885),(2679,16524543875235),(2680,16524544690348),(2683,16317309628629),(2686,24266312269337),(2687,188199),(2688,8491551430348932),(2689,31184735241),(2690,20080730589705),(2691,16315023723140),(2692,4602484304986602658),(2693,4439684908055109270),(2700,17486988755480),(2701,34154267160),(2707,32946903764),(2708,4438204754808360086),(2709,31317904021),(2710,28501166741),(2711,55674517),(2714,33481150168),(2715,1736953237594834229796),(2716,32946890917),(2720,33483509464)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s34465,get4 s34465 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s34465 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x63d9802608969e3c998a163dd8f65fe96966068fc262358f73aa98266018ec65a84cd72c88d023164b8b02a876203da5922e646f72c1875a33586f663d8b89692cbf2342a48968ecf5e06959ff207911167dcb2a94259f32d580b21278a8966fc23a01680f966dcb562e4a72a8ee593f0f2993d663c5e614d45e33f585e136acb561d880622c38daa7888c2a9cb4fb301d8fb1458c3ca43a41eb07a916164fcb2e2f2531f1e3810935fcb1a1d8931e3d88f6a433905a35f8aae2e5584b0258722612a3bd64ecb562a2592f2d5a769644c35638259072e5a59203e58ef2d083ca27d90ca63aca7699d58dfa398c65634cb3a20ba89d633d8f62e658b720b96b23688f2a251a675183c60e3568531360c93601d81ea350855e36049f327e89f1622e58a0be587b1cc88be21a582f3a59459186d8ce18657ef2f6982d5becc7a39b42c306186aa0b055cf24e88de950546f08297ed49ccc061f645cf173946d489e43a59345cf6a785ce49c9aa1173da8a5be95ce17386821ad9a3a9e5a3aa41893120349a61173da9e5be95ce08892726a892266a095ce6638a6a93d85ce03b9a9a9719a5149dc9fa38552733a59a89489ca7649c92762a492266a689f636f95e261e8e7e3288a4e2ac985e43b8b2a381587b5be9a7206295ce0888e1a5789a8a68e8c6e278a4d60969fb5611cd4a29446971a58c7a38a8e6d60bc9fa1ed58132208cb15e6c2ea0b885b51f0cb061f057972ab8321003cb5a2fb84a20035513884a1aa127a0292a2c31e9ca8b8d283d5123a594f521bcf4a40d8f462a287320648a0e21b4d7314fa2c535bcd7235b56db5b486ee5b6575b24a853135bcd6e5ba5253a00925135ccd725e08d7a5d64d7335c8d765d757871d8979d35bcd6e5b65683a6c8a5159fc3f283c56732afa9e153be3ae53b93a54c7cb1aa7252534c7925235e9371591d9fe7109a1a35e9c1158ce37e21c87d953bcd6e5e654eb11d8c9e9a68e79539d4e6616984687154e7846a1660f6a0fd344cd1258c54e33a3995d531cea665750b337d94c51c3ce92657457b1c390b215e457f15fa12d154c5523eb54df537854615ca131537e13e156a28d531cdee8ca549f07ca33e1ac853151fca921ae8dd62708a3e39f53df1cc88be06293dd222c88a06954670168b021d889361be98f62e5544b1228c85507cdc616f53c730b8c2261d53a74e994e653a8eaa53753a753793a638696714e9d3a653894ea3ab94dd4e9d3c651993a61ae968253b53a753a941e51f944a5198fb652793a659194ed4e9d5e24e994de3268a6259f94c5512d466512947e53993c653a8d9a35c8e8e3a994ee53886baa348c9a50794c60698692810567359c94ed519d47e4f194665128f2653a568353796733a594e9593ce26195a849591ce96537563b9218af558ccab638ba53d58bc92a961560f08985d209156033118af557fcb2238255e71378fa23dda751578cdbe3a14c17249892a28e8a3e3054d872c58d85570cb2a1c9500f1f9875e1bd4d8724d8fb24038d8523dccca21688f5562cd3e24c8d9d55fe7760bf556f5da976e3a39771556d65e5968e8e595554f9789a85535d4d63a78eaa54554d753f8e8e53e54d39a9a6ba10683ee7b2540f333a74d4eeccca9d353a34e8807201ea0c94e8e06201da1594ddcb1a16180720bf536f2c282fd458c596458400f0c7800e0e7535b064822a0b153573269e7a97c532727a9e754c4ca5e237a4714c2c18a080a96d083c1ea08352f74b0a51e24652df011802a05e52d7010802605e52cf2cfa5094b0c9fa24652bb2c98dfe36547d31f4889d4aaceae5e052a35e18e965e052934a7926e4cf93464918fc246c52873a99b014a0d7663a9976d49fd7825da8eae5dd52634899a91497c1360f152273aa8ea66a251fb3ac9779076e6aa07651f70dd83660308335458c62a3b8a76a2ab8519455cb061d880fe9bd86f5440ceaa3a38ea670c50f33a78eaa68b50bf353852941dca7a1f188fea6a4ddf02a805606b80f536acb0678886f64018f712a5cb1e3d690062a582fd25ccdde36a477325c897e1dc507330383c13ebcfae84ea2a6158a2993ebcfae85b853e8b74faf14e854a85447bf23187bd3e5c6ba37589f69834f5f22388961d281993cacda28e08d953b3c4261818a8214c803ea0b4e5f02c84860c74de7817855e8544ddf3778de60fd83fa7e54de73779f46103a6cd377c41210583fe7cc4dab36a8dde7b3841a9b34ddf101aa6d36ae1267ba840285945a336d85a1327cc0e0ee4c77a389629304c92224a8da12f0c8ee503485723a88552eac8de950a499285c47637583c63038e79260c2c60b0897e2608a12285886e4408e6d2d9c8c62048242098d0620984b6338d8e792a5c20a1be414b1b58f723df90063b08ef21bd814a03d4a83008801e18184260f08ade14c4a7f0158afe1fd87c31d886f51e9c61632d472f8fa852a00c8ad60cd470f82fa0c615fa05d1c0cc120ef43132f08baa61742630b182c225c8de5) (ReplayFast.packedGroup 6 0x50147bb883a1d20fda10519eca7a1b786e605d8f0d0aecd2644787ba00a803a445810a44c82ba231867a1798ae20118ada0f1915e3b5818e0cd912d349c5e61ee867a0ae91164478dbe2a4a82a27d802a00e810a44c88c62b68ed60cda7f2245924a46a8d2629691a23f391fd3b5cdbe2ba804a1ae8ed544bc04600e81a22b88ada9fc891632b9ff27f884a2812511f19e8dbe447899a3858bd299c511f012803a4e68235445e5c619e4e8727888c6096a6190aec7ba19e913245c8dbe2a4802a2b6803a46c825a0ae8c6e4e68e863c5868227e920e0cd810a4b282ca9fc93390aed1b245c8222096818a0ae8f4a40d8ae22ba8af22b68aca445987a4b28fb64b1511745c91b2088825a49b8f161a289fa4f792c91d0d18203b92d919ed1321ee911619e8e96491917238a87ba44c8ae22ba8af22b68aca777933a46c825a1a682223c9a9b649b8f423d18fb63f68f324b289ea1d0467b4d191321ee9116460867a29792fa446c24e4b4467b278802a012804600e867aa045117462934e4e088c6298a472418a3aa472825a96847bb55491524459132446913a2b88aea2bc8ada2b294d236f89e23e1911e44ba892064873222d87b9379d1a682e85461568de546ad2664c891aa3c9923d554d31a44e54d3777913d4c6ce9645251b72b88aea2bc8ada2b29dde46d524b2b88aea2bc8ada2b292494c5c24a9fb94d14c3d69e847a1020f59edd4c1c9ae383524b777924915fcfae4c1857e53753073eb856a53753030a0a4354b4c02a012804600ea81125dc22225d52c777793394a6c0ee4b452071b786e669d51334c591324c38eaa4c051a782ea7f6150855685451334c09316469916a44c930545acaea2bc8aca2b88ada777513344c8e1a3a5931944cca62481929a45a8fce22895524b188ea44c4a3328f8a3227056a32f98b1230ca3fe9c7569f5a783fa0f8a1c95a7df360f39f115a6cbfe8e75697062994155aded67c283e67df41db0768a99558e6aa215555f19d8631552c41684554e3175a4cd502e25237ba285501ceaa4d353ff26b89a20a7827a91553e337da259488cc4aa1d51eb2d095c5479ce9663251e37cb9ed60f39f09477c122a4ea625476d1d265894e265651d72f48d29149c52642f97f1474d1d23a5a77d474d9763aa9979464ce96488518f0d8954a0dd504f2f48d39412ca52202a4c92f0c9ea77e42cb08881862f082c940ee6765ac50330b882de0d9502f26d8dba9314da71e88919098c18a36988120984ba33708dba1d5cd3a9748d35092c24a2e8875640b8e963ab989d40bd8aa3a898991d5c24a1d54ba309298926238e9262187571d5a5122f484fa2e88f973858dc63708dba47d8b425ac98ea3684ed714c85bd2f0e3b22f04ebf23a8fcd2eae3fe0be424b092893208447c327da43d092c24a61f91e647a87c26288dbe27d874e3628e1636397e24568ab66268e1a3e59826601852a5ed85021b2956a50285ca9f247c309296a200587c1256ca5e2ea47c3092988d17ec0621f0424b09293e262584fa256969625697aa09293e26258ebe47791e26948222344981a389869209682ca3d08fda3b586ba375a87a2d9864a2b1821217e84fe16f899a0a3a6113b5d8f65f54d1319da86d256c24a3aa895a5014b671aea8d2324884d256c24a3af8eaa4f89896298969e5ec89e22d98186608a5ee3f3a3aa4189049092c24a3ab895a40b8ed6463919234496993b5cdbe3b5502f256824a3ab902e40c84fa55850333ab84fa1ae979a38697ae60791da1a4a7963e58f4261d8b9e8fc97d940bc24a2568e1a3ab84fa5ff495b36f895a3b5ce162e8c9f6084495b3b58ba22c98e0236f86ba5e68e7e45686d228986de084828e2564f1700e804a08da8292e8c24a3868eae2e84ed736f874e0844ba32f497fd092cdbe47491d6557824a1d38e0a61c8bc62eb8e1a213981a5fe97d6162cd7a082a3f2172858921ac6ba171424b5578dbe4ff824a03b8869092cdbe092886b96b9835092cba25ea955e4ff824a386981a47591d236f8a9261a8e7e2898a4e21a98663288ab2084486b62188ee5ea8c6e1cc818e21a903a3c58bc12e8c24a31b93fe55797aa36f8f86326983661989ea5f5873206388be21a902e40c8b9e408a3f28f198722e1831327d8e15077c0ee1cc818e22f81de8f08869092d3fe55791d647495e294f831260d89ea03b8ba261797d63639872082a3f24138ed609286ba5fe4ba35ea955e4ff95e236f8b6260691d2475a53e0c4983661a8e2e2af8ba269ece1627d8da161ac68262188ee5a5825a2d4a3b2909431336f89fa0c48e15600cda227d8bae3854b6706184761ada36a6008c6e326869e2d99869412d5ce23190a2412535b1a7935969dca7a20e515b36f95e24568e7d5ffd7da5ff981e3c9969969ce18e800849e8715a630c385a1695ca726e45a5306193fd625d8963aa9885477d1d24778eaa47951e347591ea3aa91e160fc90295b580360097fa3aa9805412d83e615904a61a58f7)) (q (ReplayFast.packedGroup 6 0x2abc46a0924a9f0a39cc11e5d15e0a29cc117ac5ea2be8b1a3049d3d004c30e24889a226985c6749859a14480123dc8f5a1e58b1e2c48b0a74a9d3674c90d271ea7260f283fa7438d1e1738c62335881a74e8cde74b47970048f723d689a2269830e171851217ac2fe01c806a146dcc20a29c79004c9a2269830e1718512749859a24880123b88f56146a47a0c89d322a782fe01e805e74a8796715451b248800202b82fe4db9c562c79d321e59d29145c0b212c8315144c53e9a19d15004dd2616680120c684821459d0d004c5127479d261668aae17a9d1614680120c584821b39d0d17ac9a2269830e171a685145c5121b39d1d144dd2616689a2269830e1718a4228f892a24b864a158863e14d9d1617a851214580125e557d701f892624b8122a7457bf26889a60ba82e2a079d16740922f165922d5edd7b273e83ee73457b310483de74d57af731823a71757ab262a8cd23dc1be1f988f55e9cb5a9d4979ba7f8c855a7c3d27e5564f0f283da20b9ea5583d60e5939f020fb9f31593c41a0fca1c5583df4687583ea89b5553a76a7da0f5a1fd53ae9da89554df53783fa10283d684254df5349eea0f39f1d534c3da0ff9ec9501c3fa1029cf935cc57235c53ef421908a18a8efe91e800205753df2cc8c114e7cabe2b08ca94e0c8ea23c9b314dac922991532300e8046066531b2728959273c9ce79f52ff29ea54d238d2fe23888da52852ff52588f26cb522b26d8e762234faf29e884515ec57a48aa53a8188572836455315494de3eb457f00c803e0664553154857d4b8da0a98d9a0d48ac57a94e856215aa069485c56e81e503f0be86668c1439f2fb84a20e7500b2fb84a2045839f9db9e120e74623189862123dd00e1d7900a40f88f5483df9a85a84168cb51e3a099f39464d1e2464a1160f5a0f9464c3fa0f8a1c145ae9be061a3d13b2ceca03a86e61b8804600e916a48a8c9a066889d45ad1924834ecb45a92151bec7621be46631778662163998d068c12222080ce0684d872bf8b4e3b2a4be2e44d17345a46101dc076361515701891552a5c0722a5512f01e912d4b6c9ee5834d8304da92d2c5cb1636042b727a82b5098c8be09852d337594e9403cb0e40352cb156a771489c92e489521f011921d46ecb1e46e460b0f686094b1c42e4fb4cd72fc8cd53eccb163ec52bb35192b9486c6e648652bf9af80e9280ca3a280461310c8611050c142a5f47030508701286ca7228652b79f580e94a5c5ca774528b302a95549eca8e93748bb22ea9a5499e92a1c6524b249a93d48fc26ea175227269a819487c04296c521ba2d80e947fc9e271a51bb01e86fd46dceae63140d75e98336035a39546acabe2b58dc260051a72b483353d3c9063d351a3096893a45ec692489497325c9179467e06e0f89ea945ec46e09251672c280729828391457c23a03e513329e8a768ef512f2c7a5be0be511f23588ee30d460b11e811a9e041f718281f65a2511b4e297bd445d96a62f994a56198821734ed7853840a7b54ec78159ea2819840a0924ca722a94cd31cd39e4ea9652238961d260deb27b185467ab49772c4a71d1c4c71286e84967f947131228486813467b19e848a1219e9d19edefe1259e89164c59256542bb137a42e0c641ef1d88b066298fa1064cec65db40eb06480ea00581ee19d80ea2ba804a4d18e8e4d386b611da6490adc8be5f942030f5a1f107bc0ea0ae929e3aa92b5064ced603ac0ea08082ba4a78192386934d064c2b603a82ba4a781ee38891b244c867a1a086b2483926e064822a36da48239b467b03a82b639891b244c8ae20118ada00e819e44e818a4838cba1aaa03d0adc0ea44c8c7a48341ef4d180eb19e82020ae9132260897603a82b64ad919e3a581ed0adce1a2b88ada32e40eb2318ae22ba8ada2b280ea47092b643e9382090921d03ace9603a919e43e91c903aca6207b90fa4bf922a03a8812418931246240eb1a7928a3ed92e227687120ad80e907bc8c64a592be36f81ee418931245949770ae8ae22ba8af22b68aca25d891200e804606791322608ae22b68e1a3298c7206291b531cc8c62b88aea2bc8ada2b2a04a7778c724da4f0f3a59369260c2ba44a8e1a4c69151090c19231e86aa090898119ec20219e914a3c38e1a3a5915131ccc723a5936519ecf0e19e821a4728e964464f0f0ae912a078919d25dddde4a946bf29ca38119ece362a486e62498266967420346e91320ae92ae4cf914245e82024de8e964dc420309988c62a48e362178a5691c9062080881231b86be49e869e48642bb19e82ba46e867a0ae897645e4e8708a955525dc2ba19e93724cf8a6244c89e225d927a949a3aa4188a9a231914125dc22219e82ba4cf937244c8e964de939a31b8e86450467b447934638991724458ed609691323c3a4263d08fda19e92ee29b897644e467b19e824a593920d447c0163b551179ef933a2b88aea2bc8ada2b28eaa77793653c3c6924834ed746c8eaa4704d279e18e8e) (ReplayFast.packedGroup 6 0x2ffa3510e4c426092431b00b8cb50bbc5a68e642131658b5a0c6405b2fb805a3368b4e3e4905e32041eb28fa97101ac47e9c0405b11fa765004c012734806a0d682ee0049cd20e49d3e74c9d1a37c805a743898a2688e120849c7a07a9d2a28e8a1e2ce9d36212840a1fd830661542ef0049cd20bb806a0e49d3e74c9d1a37c898a2688e120849c7a07a9d2a0218a3a28790ca113833e74d884a14487f67458546677439324a8922268898a2d08e1636742130a582ed07ac01273482ee2d18392248801273490c201a878e94d82ee28e8a1e211844e43a406b7469c560bb80127348212730823a07a9d321189c7a024844a136806a5ac959e15d9d3d118c1ea74c9c560049cd20bb8212730823a262805a743892226781c6118a53643090ea1ed844e2419d3633a93ad118c05a7439c5607181ea74c80127348212730823a262899e74a87b245587621fd959e74d85764f79d3d07adc560049cd20849cc21189c7a0d09d0202b80560169d0e07182ee08e80f23b98512745854207a451324a892e26889a614caa5214b44630049cd22cb82ee0e4c09211290c90bbca4228f892a24b82ee18f86421ac852d0bbc92a24b85320e482ee7459d1e0049cd226889a61189d1a170853a0d085110e4c92a24b85327459d1e0e4853a746439324a892e14c9d160e49c7a7469d1e118801273497ba74d85120d09d021658e526644513715805a743801273497ba74d840674c806a13697c60c18c126718e5a74f44db248899e26287b21ed881e94d44630169d0e747801273497ba74d84060b7835a5f59d327298cea746833e7408b5612185960ae439305182ef0049cd22908a1e0ac8213248892ea3c405b13b8212715801273482ee6059cc2016833a0d59d027469d3202b8b560e49d2a1d8915e3b9862a0c8858e165a41e745439300490ea73442ef084801273489a22629d3e0bb833a0d59d027469d323848b0237ca90274c8b5671580ae267898a74a87b201887622e59086425862a3bc832203e85ca67042ef74682127159cc20168012734892208e833a0d59d0274c80ae2d58b0237c946674a90c21d49905084c0120d49cd1068cb56397415f2c2815b2d58b91004c012746408b122a76d020cb5e118406b2488511004c2ee0049d020b880820579d1e0689d0e0fd808a2da806a3d88f5a3f58f9e0e484da0849ca61259d3a056846324a89262c8a5cd084c9220e6858e0d385da715823a730828a11682110e4dd0e1189ca60338391118c1ba0d39c550e4cb6a0cd834e1639c5617681c608e851901ac1a2743815e74783f602083920bd806a2c49d35022c1a2743815e74783f60bb808a056c45e092408b022806b248807a01a9d2a4349c79022c012740865e71580c20689d0e020815e74783f674c8b0a0bd8f6a4168ede3d98f060b88926248892e198808a118878ea8390d20139d2e1f79c7a04381ce05646631979c560689d0e0579d1e0fd9d320bb9d2a198845a09246630049d02030807e0a29cc2198875204246630689d0e020815e74783f62c282f63d990120049d020b8892a249a75e3ec9d3a74f8b76974465f06882ee17ac0e20dd41a30579d1e020801274082e224a892617a9d3a2dd834671581a22fc8af62c88b322cd9d3274f9d2a37c8e4e35f41a30049d020d282ee05780127408346715805e74797b202083922ab8f624338fea3f59d36197892a24b9d320689d2a1c69d3e37c8e5a4b28662745471b248898aa3580962078f1a95641a30049d0217a9d3a0d19c5601780820579d1e5ec83923d98ef24049d361d88a7e4039c7a74b81a272980aa1e5465f0049d0217a9d3a2dd815e74786025ec84ee09246033428bf232b45eb020801274083460d29c5674c805e2c28b4e4db8f6a4168f8d144c7521d8876674aa56274b44f302a81ba03d44630228922956a48e1c99d3e1f78b3637c9d3633a8aaa2e3415f020801274082e20bb8926248892e268898a0a39cc201c84f271580c21449d0e0d39d324db8f663c185ea74f8e1237c9a0224d9d2a0a5808a71e804e0fe810e5f7815e11887dea8345eb1449d0e0bb93de74d83fe0a593de14dc462092451313c9c56004834674044f30a39cc2020801274082e224a8926248823a56984f274f937624d8f6674a8ef21448b6a0d28b2a74385362bd85ea71e81c60fe80fe5518752310871917add0e0bb9d360ff84625514537248809657099fe1d49d2e07480fd144dd3e268898a74c8e1237c95b113cc4f20a59c7913cc0824f79d360a39cc208e801274082ee0518416092846213c834a56b8ce674c4083158856e2a79d1d004c30e0048082158853e14492267478602745408317a80120208596745892a163892e14d860274785e63d88fea2be9d0e0fd865d2bec6ca00440830209c7a17a8f623f58f5618a85da0a29cc25ef823a71597d672980b291e831674c84860d79d0d020c0122be8b1a1928146290892224b8a1e0ac80820874b1b1b19d1d2bec0120c382ee1b28361))) (q (q (ReplayFast.packedGroup 6 0x43448f701888f5534c40a53446fb2c186f921acdd621a500f018900d487c02e4874a2f02599fd280ca2e280546f3248c8a32680ea2bd4f973e58e09052c056052502f370902d275c9d651b55e712195e558cca2258c4b5323b8b5162dcb4262d58df2cc98dd35bcde235b5b5f864a00612ea2a15d2c85a12e97a509bc26e1f38e1d5afd6be06397496d4c6e21b992e50cae2da87c84ae803423308c832a1705b4f27d9bd54f1d3c6092563b8e196396d2cdc276ea3869214e3f8d08e3e8e19dbaa855b4722480e942ed0ea42e5b339158c596bfcdc236e92216bece9667840ff2e6a59203f5aef00b83356b9c2e20b78361314cc529d15acf2af8bbe47d443310c90816b2d5c239e523b800923a87147071c1a001616c45e616453751985351bdcb4e1bd4aab1b98aa948bdffa48b9fc96ace6ca1905a5b617a53d674e1aa339a1ad646cc2a09253c74f18c2a70557db9b6a7b15cbe866244418b062873222fa581586c37e5f64d9f367aa11580cc9e94f42c34f982c14bacc3a58052e722780e92e8cba23824a9f2a79ba26e58e966e74a9f6e58a9e6b38e1a6ac4a9f586972e6b29b9a36f9b9e38985e64ba92e66748f261949a5a1ae939a39f8e2ea378b766178a9ea3b84fe6469ae30968692972a8916acdab26e65acb6e59ab33aa9b9d6a8cbd247e5a9f6a79aa2858841a7b95aa310484167e45a9f7eaa17a103a3216a6c142188588b62291b948bc53e48b5a8b7ada0d20fca07963de1f2127a00d63ac3f2793556b824a25a157a22d4dbd36e87f956a0f8a14d217c0ea2a3885d1eec7ba63d83de63a58f763da15d35cda8a6a183fe35c5a8b14f85468605a877b4a112102a1356a0e6929a35a7714f85466085a537ec855e7d858776199875680c4868f781a12c0cb0237a89a5670e21a1259fed663deaa76a823a7cb4b8b0188b8901dcdea01d5977782a21a652c08a862590776d9f9a0229ef563dc7ba0f4a12163ae20e0f3a26562ac6e21b9888e03a585b09294e7539985a62a83d2101a10962ae1260fba0f1616d4e66168412a0c58a75838249299ca666299f2e1019f7d629c41a100a255299e24a7da840a8b549cf29989cd628cd322d78d3960cd8326289f9e0f5a21d628c4020f49f255a7d8a25a7a091628e9065a7d69e159854288c569f825853a823560f58398a262983d65a758a7628a2161009f1d628c40610283da7c3581b606a055607c48686257bf60797bd627c086a2c589b88ba12e0ffa2955efd7be84554df76e8e0d519d4de5195897021835a5ac8e09624c3d6823a0aa151a091623c40a86f587f61fa076880855e877587f61fa08a150a1ed61fc576151a07161ec54661c5877821a06e1029ea561ce1da7c9840a88a586b0f69fb1619d8660f583f282958677aa83da7b0585720b8ac6a46583715da27d609c3ba0ed8ac28f65553a2c94e92a0d7de2a090c953ad55253a503b40e90ed507d41e0d085b642b85c5507cdc63828e1642b899a50745c7371a356171567f2fc8d028f554675199826105967d609dece0f99f01607e7ea60758237bb83d6843581f83e83da853581b5e583da81958036009c7660683fe759853e75b581b751853e75058039e79802601dcfe1029cdd600c53e1059d655ffd07229457fb5fe97fe824855688b57ff15b853e82357fb845a6ee81557b316997b15fcc56e71d57e73b5a1155f8c40a85357df2b08ac690383c124fc20a24f57db096a9d694957d72d08bc924fc6ee233893d5f1c52a8fa8ade00f83c15f0c3e682957bf9f9a1c15ecc1f62945797821a06e0ffa051364cabe364527736f92755d6ceae2ed56873a885cd47ccad647c55c32918e7222755474c4822291f5467537a12687583e27d153770ef87020ee826e294536f55a83f2105a0f9493d24e4dba24614fa1294dbc572151a1114b2df2a1519f4d493e25a845855a88b5227268a37e76e51fb94484fa2e88e15457dd9e38250d3330a74d3baceea3bf8155433ca922a38cb12cacc12381477b2ca877a2708bde27d8725417ceaa6314d5f0b987a63574ff329ca3413ecc9f62704f9327089d30328199113cb3a113882d182c3da06e847a182968613849cb5f089d227289d65954b273ab8b25336e6a233696c93e3e48a3168b3a1544f1b37c99893b9c6865ad4e5f7998e4a7974e5b08e8c71384ceae6834df33ab85cd367ce2e38c8ff298a4d8f4938eaa4904d7f547a5265654ceb3aa9539336c68a1a498ad310e64e6834b273aa9a192c6ceaa5154afb3aaa64d2abcb466174a8b27d8a892aac6e203a9322326889d2a2ca8a3638e05146c5ca1464a9f2679e252a2cb2a2c990ed29fd1fa5e04a3f175a659287da1e3ac9a25269c0b22d584862a2499f2c98e151e5cb42617471b12784ae86c470786384ba89c46631169842092465f2cea62d190c45e5398249176c70631845a724b9759146c5028a3451312584e1084c48a08444633928c31109c2e624a8926109444b28e8922287a536430878a2114427) (ReplayFast.packedGroup 6 0x22862a3e6848a09283fe85781d213940f302b8972190837a0f280f2899a11a89ba27233289765a88f6639290123bca276403a26267d830a1d4a09666fa94503cc0ae74d80f28cba31a85a81d201789763d990123bc900e03da30a1d499f503cc08a1228f7218a8f5a3e684e2074a15e25da315025c9720508d3219080f2899a11a89ba272863820e0f29c7a800809623da261083c05e89ca266332812a25d96a23d88f663928fd64048ef289d900e89899f60c28752825820e80080aa06f80f5083c39a1638a16892910215b85dd03cc972190820e0928cce71e897219080f2025c096a2b420f74d897205083ca1479d16083a32e13ca169083c3ca083451307481ba809420f74d89720508d32190851208384f267da31680ba0ea074a78d144dfce85781be125942513cdd3625c8642017820e2c4897667d8f661d48ef213c8512809451f25c814219083ca74d9c7a83ba1ae869805e2c48513074a419117e32e0ffa169050c51e02b8a2e190845e092980e144a11a898a26e89c8cc62f98f22800a75212e97a63dc8f7e2148ef203a81421c4805ea2b890e02387528258a9603e471304a8ba62ef87127538d2d3c8dd1a1904eef2d6979a9db4d2f0a6827629447130b9a38641c451374d85120c38d2e80b87128cb81ba8f7a75134bc24a0ffa16a7f3808a12281ba8f74513190812aa2b801a144885206745130928642144a32e5128be20ef45130ffa16a123cbe6512445f02b8a2e19083ca123a11a7559d4e89c805e40f8f5618aa7529d2a00212d845e897448f0f28eee33c83ca3bb8d2e144a03285a8486743805e123903d144c08a3dc862a3d68f9a25d85127f34eef8cba166022805e473903d34bc3ca34ba16a022848a90c4d2f0f28642017903e3d58f5a18a8f9e0229d8e7628d2e117a2f934bc482137451f147824a333980e28b864271e9d3203cdd3634ba15a85a9fce84f806203c4d2f0929d2a7494ccf747a0ed147c3ca1479ca634ba18e86ba1b23339d1534bca2e1908d2e846a16685a8cce3bb4d2f28b820e80080aa28ba26273f8752246420f74d805e40f8f623c89cd2730a00e34b895e801853e0839d030a29fb9083c23a0835ca7190812a729845683b5ca70f28a2e190805e40f8f5a3e79ca6863a1ae7419d0a86c8cce7405d3733c8ce28cb451f1479d3628ba15a018a16a8468cbe1909d1a7f3a13e03cc0aa06e849603c84e574dc51e092980e32f8a2e1909d1a7499d2a74cdd4e04a9d2f0a6863574ac05e09281ba0ffa2d68cba3061258b1e1398fa28fe82fe15b828a8345d2780083fe80b5d1f86383fe86b5d1ba11a8ad745e18e83ba1ae86c9fde25d848e1445d0f06e84e134be022800a03280782fa1238d2d118e26e89ca2762f9846173fc2fa3d98ef201784f273f80f9740cd2e867845f06988760a68276188845d147c0e20d88bbe2f48ba60f28cbe28b9ca61478eef846a15a85aa13e7f381ba018851202a80f33e88eee03c823a0a2a061147c3ca32f851e7345cc306e9cc1734c05e8c1a2628088b12734451f01783ca32f8b1e1479d0273483ca89ba2725a88e4aa39a275740c3ca80ca02e5a88e4aa39a03573fe24a08e828a8255cc32c7805e906451f0be8f563b88b1e0178cbe19082e69b285e61b4895e1ac833600e8af60a28d3e730851e734c1ba906451f88c97fa147a095730e00e8019fba14f851d729c64271ec12a1155c572fc8d0a10890824dd8e364e78c594eecc0a107415701581ae0554f2f2ff90f5107c41e3cb41579d4a9820554eeb0ff8b124ee848a42790a618aa3fa9d280021994ddf01581123ba8ddd713c78a902415f2c28b560579086422862a3d6831e000a339369cd1a3695c473da905a330512f1f9912d236c8da4e0c8de4e04ca732994b9512c08aa7f9449144c1ba1444cc3330a7555e7c056711a96613c48e704481b65e148db23988daa1557871d687ea2c1979d525cafe1fd9785239d4ba2399495711c1129de5c27697a9966935acb6fc9bb10c6c31a8e6591f647990a1bb994558fcc9a6b2561f303925d234c8d252d5607587963e5815bf370386ee6db57db5d097621bb972954be5ae2464f3b2ff89be3ce83c554acdbe4b097d9549d52a54b86ee549591b5c986ee5d75887096a959117c45e9f889be8f8581b6069c2e6469bad613cafe64e581b6fc9886308984d5f4cac65f457c33038e415e5d81a5e583ce5f05c2332d8c0a04fa7f9706c7ca0ef5c177daa13e0f8a1f1704df6a6ffe13e105a2d56fec07e9465bf33098c2e6e95bef253a4555f8c3fa5f856236fb966630b96216fbcc2630a96256f4deea1569f616f3e16a7e683e28865ba36858f266c35b9f4c881a66bfa6795a5c1865a55b9b79181c67da551b19c95196e5c3066b34dfb884a2f2126a1a9279cb862f58dfa2799b696e4de1e06ba0016decbee02b8b5a1288c830c7a9fe32059ff0eb8cb91dfc77e2f74d873308d85573ca5e573544b2d6944958cca3a58c47d762a87d5434cafe)) (q (ReplayFast.packedGroup 6 0x6e18e9e6da447f54f801659643ab2f4a57274d8e5e0ea925286da3328cda21e2fa94490eacbd22e98bd6a0da3860eaa3a611880ee6b097226d59b660968d7a250446397096550eaceaa3a3986e6ec9bf28c3430b80ba0227eea0368018e4a2c540f303c80010bdc1ba065c23a7ee40f3024a99274d82de0d08d2a03c81a201c8142065824a05e803e1f582f622990ea1eb42f78a08066809860a8834197025834234a9d360f28d6a06541a3033a921065dd368c5a31a8838afe057c47e3d540f30d08d2a02480f205e812204b972d03cc34234a8092a649d360f28166115807202580f2050de46803a2d6182a1f103ccdf61378fa2423a3ee2464097670847e11ea03101ce212796a322182a029017c3fe8c84003190897204a805e0009d567539e1e01c83ca0de897201fa8ae1904073000805e78789720928096899817689ba2723318be6846897203ca0025d2a18e01c834e89a407389ba2723318b122d381a2898807242283aa330a2761d492cd01ce26e89c8cc62c48f5a41f866611880720c2a09503cc07e2c4851e898a6c6285a26a1d48d863308e4a422a2763d6830a1998072825409725c805e0009e1e01fa26e89c8cc62f9a11a03c8096800814234aa26a06580c286384ba5e9815e214875224341972c4931e042a2621d49c460be414328b834e8988f2286340f32c487de2078c362eaa261025c05e0009e1e02e897201fa26e89ca11a2c4931e89882fa3da905a93987521e88cc289a40031908002025814273c80f1050c09619080020ff9d8203cd80e0f284f1025c9721778001001e316070a02d000c05e190897200083ca25d40030508d3274d805e25c8642000a16677b807e85a8be6857812aa4b9fce070885a5d294ce83ba0ea0308109000c14234c9d360018712000a32e8c6a0320708b1252e87e68c2a6c68c9a2da37d95029068e0a01c830a835400305080061c4897274d82f6000a31686ba02e2d681c29be40033328be606580969b18f623e2866600080723ba84e23e88f9a3dd90569d28c862169fdd025cbe602580f2868974a80841972c48cca869a02602c8f8a0be86668bf80729b181950bdc71234c9d3619082f68c5a02e1258d690bdcb1223da6c62a58f0a125849280aa01e257a0063b786660bd80721569fba0c2a0353b7cbe63da8f5a3b7905a3e78cc244784e93c2cd6a2a54eeb0709d0135ad92250988b2235993683a990d2a5cb128c4a0261258f568b348f70d388f62a5849680a81a28084a973e294260be81c280848f78bf88f68094a1701fa4e5147d12e1d4a4e5065e312869a0ce64e830a37aa31d03cc2fa1f9851e869400b15b9165001c14274d805e7959e5e798800a7728496070885a1388fa23e6a3fa3c286660008006065400b0179d360509e567979e6200280f277d445f50988de65541a31d6912d002cb122f982ce2d6848a3ba8f8a1f986660bd9e52000800a01ca74a7788f720c2907e4069e6635a8c31050c972050864204a81a20f2980e1179cf20de445f60383ca25c864204a83fe7608379068c9721778141025c09642790a618aa3fa0be86668688002122a749050dd360178972050a32e85a845e798807e285a0323d98d2a8c98f7e86c81a23dc8f5a2a54f7f030931e8c282fa3da905a04287522e68df68b64f6728b834e8c2a1b20be84863e24a1701781421c49e61050c05e19089720508977092a8ae01f9dee0ff9e5d050dd3601783ca050a16677b89767f38496285a1622bf8f5684f4a170d395e683b4977050805e77b87131c48641050c3ca74d805e25c814225d8d2a2854ccb12284967f74a9719980723328a961e389193d8cb4e2d6a1a9285c9720f28976285a02e8c884962c2a2d63d5cb4e37da3e642a84dd285cb1205b83ca285866601c8a96332878e9464ccb0a29de1285cbe63d58f6a4158ede4168c323e2849680a8b4e9d6a3e61d48e8e243885231f497728b89762858cca80ba3063c8e75247382f9332c48a28b8f8a1998a970a293a1285e1a223d9fdd25dca2e0d39e5277288f70be84963e2471325c812aa4b40f303c8641050c05e050451f1228f89050c64274d897203c812a050a92e0da414305b83ca28b851e0be8f5a3e7814277d87a293945eb2de8335147e92e794414312284dd03cdc7a25c405f01780f214787de846a26e89ca2663328be605083ca7539d5619084f313c8971177c176092451f1779cf2190897201781761478249177c972017817609283fe7608642147d80e13cc12a0deca7a18d40f325c805e20980f21f7a11a89ba2722f98cc60de81410e6c6e24b9437b0f29d4e7558379050cb129c5897503cc05e03c814225c882673c839a092414325c8826050439b603837b1908972083c12a18d4143092980e190897204a83fe760863503cd7f601740972c4940d017c5ea190897204a814202580f2092980e0179d4e74b405f25c814202580f209280ae74d845e0228f7e3bc820e8c5a166074805e03d87521d799f68c1420f) (ReplayFast.packedGroup 6 0x1728e1637185cd060ccc62c48b4e2bf8be67529d521e28e663a59bba599977a30c88de4c48a5e2788222053a26641881da246881241481821d487351e2dbbe59a977e31f90464c4477b89c8cc62f6a40a246a26289987e62369ba5123ce2e38c82de767885911fc44a0378002123a26a89ba2723318496783a2762d0847ea1a450f89286d237d95021a09bb670a9b1223796625dd8a5ea7ea4710b6c2da4d4a4921439b11083dd4e7559b7a871842a083448f037844a000a2720d68342787a18e89b8cc61239f3219986ff6ed9ba63aa9bb9199c7f61fca262713a265123e24a123a2660a28e5a825448f024a26e2f98cc6244a992214a1c61288eed112cd2a2f48d3212388fe1f7800234a80de89ba2722f9835a0d09e1e8638b5a1129f32069a0020448155112c342863835a787a24a23f80ea1f78b2e7539d560b7881e202828a8988d2e8258b0ea0d823a112846237ba275123c00234a8d32037a2722cba26e2f98cc62f5835a0d0a24a9029e1e863890a8988b5a2148b0e3bb84a212ea1c6800a846a649f321fd844a89d8dee3929bc1112c0621b582d2a32a232165a76a3dc9006406958a1bf42bb2d68c81037c976037800219986d223d87120ae893e19986d223d87120ae9d362c488760cf8d821e8895d0aec2ba74d8b122cb8a7a0d68bae2f6821297d8136069848e06680a211287262a387c63d785de1d289f6293877a37f8a2d199c8f61c49d36199849214788760cf8d821e8466729e9d3612584922a5939aa2589be211884a0d683421e286668e848f774d817623d8a0e05d8a96092439b4c883992c4d50a5418e9653c4a9712484ca1474a2f29e9bea0b78e0e2689dba1f2884a29490c209ca975285e386303a8ea53742bb2cb8a7a6fa82de0ae4a0f5f58e0925dc97634c80de23f8d2a00081a6283835a0844a0f0d08bd21e8899b50a942e3aa942125dc0de0008d2a23dcb2e05d8bc903cce9e5e240df00080f203788f60cf8d2a1c49d3636087a2147893e257d95665a8e9665b48f70378d2a03c871200088f60dc9d361f5821253c95063a5950a24fe53e216cdbe38b885903dc05603d490f7e6848a7bd48f70378d2a03c871274d849221dc21204d84560dc485b3858e0a27daa711f6cb8297c47d704d8455037c0020d680dd182c7ae08e86091ebe0d27ad87f683247a3332a1b2121a031123c13627440df03c9d3600083420378bd22f6a40a246848e21488a60699f8e8c5a2fe08487f652e460b76d9e5e1fd9e51123e40a246848e52e94a653c88ce7e3a3161fda2fd123c48e019ddb60738065123c1c67e69f961239ef5084c7a276d81b277240df00080f21c4860a0379d3612584924e6a89626f98aa0d08b2e0b798260f286662f7985e95b8e7a0698dca08446672b48ad6497821314a8211037c00203c860a0d087121b4891a1e289122149d36125a89626f972e497a8e603786651c4c46662946675918665182c3422cb8bd62e98bd21b48d321c4824aa80960e00783bea3986091c4cd322429d360b783ca119860aa328d9aa398c12a528a764d58712084867b5358a0e543421319e84de3e88f7608487a306e81c67a5467b19e8cca1d0c1c679847132a38876188925d182c90a214a40a74d80de19994ee1829b99199e3328cd8be6199460b53b8dee1829a266df9bc27079c3624f966d199de668cd944a86d460b3978e4a0719f95118c46259b40df0b78a76a2790ee09c899226685de6d480de78da83d177ca762488a8e21d936a188961d138c2724da40f313880f20008092a648d2a74d82760a2829a1778e0a2d08092a649896059860a3688ade36e8d4a96b8e165eaa4e6246899222687d9182c33e27da382385a70a37185cea4d8096047958617298bd177e936025851f65999563aa996913cce0a94f8dbe38b9a79138c0f20d680010bdc23a797411f8b6a2d6865a00e8b38be65d240f303c80020dc8092a64811e0259d3605084e2509828a56182f67829e5e0f6800d138cb2e024a9920b78ba63058d320479b520258bd22e98bd62428a8e09d829a476a836a429355125e7ae440a742712449354194f23aa950111fe5723728e79047c11e0dc43aba23839f3cf9311047dd36024a992048817a0f2800e1b486820a6828a0ea8b2e74d82de04795064f394f244f80163a59a2254282bb2eb9a59047dd36074847e2f6a4ea8e0891a8b3a0ce869a31a883a2fe08e8b5a0e7848a549965259082ba0478e85003de0a7989df611c84de3e88f9a3dda402003447f2cb9d36074847e4aea57ea328d9a95c86ae39e9112446a2ce83385428a7447fa16964686da3328cda21e8c78bea244885251243ab024812205e86d21a0829a0a2a9920f28b2e0b78d322f58ba628b890a30588522a388760ea8d2d084de627919df60849e2d0eacbd22cb9d360b7a572a1683aa13a94ee3e8a1b68cd9e663dd80890eadd360ea847e7829e5e77d9e5211c8bea2c38ef911fcbd22f58742a0d847e59b80ee6df447f11f80ee)))) (q (q (ReplayFast.packedGroup 6 0x1c48c0a123ce0a46a8cb9121d1aa382404f2f48d3a23f8de232f81762078a0e013405f50c942e3a59421013c24a190804e017a73e7578b0633389a6123426f001861e000848600187f234e871230286d209b89723828b4235887121cd868234e9e822288c0a0b78de232fa40a2428a8e21c8c9621091ea12f860a021833e042802e00e80a602f83be0f19dba17083ca93c8e1629589c61bb87fe21687ae52d47ff2a7874a21787ae6ec9c2667588665cc47af2a7863a6be99e51bbc7ae1ff93a61e9885a1bb820a50f47ff1d2885e1ff991e01ca02e1fd9e951ffca9a1ff97da3a599191ffd0663fe90628eaa426a238a1206c80721ff9f926139ef5217d60631d95262a68e96418958ea2695d5182c71221d885a18294b652f8e96530460b182a2c912fcb420b7829209caa5e5ea84bd216d3b64ec8e964ea48531889289210c92229d8d8a1889c211fccbd200147a78c0a0229bfa1a11d2df8a06ca021121c006121861f9718bd29b04487001904e00080061218d0e187890203a82de96b829a09d8e0a26b87272d09225187cd0e121a40a2428a8e21c85133828b42136c28a0a68c123ca8d4a34b4487121904d12fddba2bd8e0624a9845121c64212189023028cba2dba5ad121cd0e03744832af8bc910ae91e2f2430b10a85ed09bcf862408b6e32e4007000800629e84822a48c9a3228c9203a848625c87120b7830a241838e1c083be9a6884a2d1826d0e3cc8a2a48a7a1b4a86e39c89be0f1928a212898600789221c9430b0b78a7a34e88422118b2e2918a4a1f382b20e38309121cc9a05d824a17b94e61218d3a0d68342069847e0418999121c17609285ee5398556028ca9229e86d239c80a1120c006000848629ea4b21c4a73e302897232f8cba4768b4a6288b5e2419e8219e821201c808680aa02e7f78afe120a01e042a00e00b8df695e8cb61e98b8e80d85e680190863b8a465121c00605d824a19e818313291d9017e15a0ffa305013c05e8584007000804e0018c8a060871206e8ac60c183be4b483ba00f852e96d41bb32680ea3248c8a0b79e7a21381ba31a8a7632d803e366a3ea5e341833268a9232f809212184be0c18b42477817a00b812e59e86ba39ca39a0608d2d12fcc9a03a8c922a482de51b985e24a8bca059927234b448732680ea3228a920b78b2ea0d946e24a81430a681410c2cc9a03a8c923229e7a3578d9d06ecc9a03a8c922a4946e6178d9e24a81b908cd2d212f41bb6a69289050e9b234b410706e9fee11c9fdd013c67a00080061d28d3a4769e8201382129c2833e01ca02a7a5a02e803a02237d87f66f09baa01dce966f1407306c84867bd404f00080060b7874a34e867a47684ca09283027a08cbea03816601d80ea242927201ca70a041833e1b4a37a013829a0a2892e1ab8d9a0508a5206e8512187830906ec47a6074143765a79272c4073132824a0c184da1e281ba72c80720a28d2e9f7a5726124077a0382de1d28d3a19e91da132824a0c09e820c18cbe2a388723258c8e240a40a9f780721b4829a09d810a00e8af6387892a1b08d2e3738d5a08c4073132824a0c180721e281ba1d89cae80b8d2e0a2a5727eea036050857639280751e2ddca11e9e091d2c2de2d78d0e2cb835a1b4867a11f921a280857e069a8463238af61d2877a79581ce76d477b07481c67e3474b24a8a8e048829a09d8d2e013838a3548d5a08c86c1155dd820f68011144c51232e8ad63648e420609681144e37e9768181123dd267f3420f7f3a0061559fb9001c002190897204a8c0a0b986d20a682760a287a60efa7e20f286b61ac862619e91da6b3885e1128b5e343a73a2f599f63878a02001820e366893211f834e12381c2121a1a5123dfce809a0221f9988911fc51279581c2772420f15e820d112c3662dd91f5083c96630282e62d78d0e9ce8bd63878a020c281c2061a2fe8c78d6e5b69739060dd7e7419cae2c09d91037dbfa0dd40a3024817609d9049000c18211280de000820e89ba272331a24a1b480a294f8e3238b848e24f40a329e8de21f7a26e89c8cc62c482da392a276028a26a2bf8b4e2e3908a41f90d20f2981643a97d694c40a389b8e4a89da2723318b1229e8bda0d68342787a18e37f8e0211f8736028848e36290c297d81765f540a329e9d4e75582de2b887ca2948d2e04f9d2209c9f3221180a206b8916614a0021d28f911cdcd4a18997c111fe26e331a1c61c49b7a0a28e96825823a59442db70b824e5de420f060844a037800229ea26e89c8cc6125a8964e6a26e33185ce1258e622f9a24a1b4851e083a26a2bf8b4e37d82da7109b1259897763919ae1083e26e331835a0d09e1e863820e12e85961c4a00288c813615f90b5060c002037844a060847d123c2de2f6835a7679e1e44f929a45d418389ba2721dea26a2d38afe3788be63318b8e89286d2421908a1a0905641f87360608e6294f8c7e123885203a47373828b422bf8de24cb9336594a49234f8da268289f6) (ReplayFast.packedGroup 6 0x89988e6898430b89a9d4e755830a09d829a8df8caa2dd850ea4d8371144c0067539d560008b5e16a8caa1bb8711123ca7a97d90c227d90ea381895212f448329e9bea0494113000800605b82627539d5612081123868dbe34ea5ae1b4a6c239c8a7a028928a1c44113001a26e120a26a2bf8d3a000816e09885121c48c0a04488fe123411309b816e1208d3a0008006098a5122d0a26e89a8afe144871230285c27cc9e8280081121b445c396b890203a9db9044c7363028b428929d4e755a40a242a26221c87f621488420a491ea88c969e0449e1e0cf8086042a18e00e80be1659dba1709985044c11206b9495144de8289a8cbe3789d4e755830a09d829a143a37e2dd8cba24088fe21ca40a144450f800a18e69c80b264e44832f4816d098c262386861e25c8bd210ac0de27c844905bc006000816e89b848210a860a1c4862689a8ce6783a276a32a5b61b48e72892850e37d81a66caa001143dd4e755850e1f18d2d189dd4e7558b5e0d6a24a1b49e1e39c82760a6828a34ba37e8258cae08ea34221c8c72899460b7539d56302860a89a9e0e89da8ca2d0a5b60f189be04f8d9a95c9369182cc0a2d78b2e7268bde1b4873a39d86ba1ad83c69cd89be00b803e22482361df442b476842a1258ce633ba26a89998120d09a7117bc6ae8d68965120c64289b87fe10ac5aa1258b5e339a2690e3db927cc4307892a18e165a23106ec1be800416f001800205b848234e81ba10a9d4e75589060c180a21c4430729e8c8a0c2838e0ee8e364dd41bb1208d3a10a816e3268c8a7539d5606e87121b48e7205041bb32281ba0c1a86e0ee448305b8c9a03a8c8a753a26e755826e2ef8d0e2f5a83651b8b6679ea26631a84820988d4e0d0835a88ca24a8639e1e16581a6182a00229e81be4a29a72505416f05b8d3a476867a17b88fe7a0a00206381865d396be3a3975117bcd3a10a9d4e89b9d5618985ee1c49e8269c8b7632e86ef3018c0234b45ef0c29e827cca00206b818678785ee9c2a261189cd3a10aa26a89b890299ea40a800a26206185ee7cc830a69c833e787a24a1d88df65c845ef1fd97425ce8e8e5cf442b7539d561908972098812a17b826605d963234b86261b4416f753a26e755826e2d78bbe3438bd6899816e0d69e1e19e860a06f81ca4868a7a8009f32069888609d81763238d2e387842905be26e190897284685ee0f2816e05d867a1c8a2621f9912e62288ea24c9baa6b286df3a39bad182e40a89887e61d785576cb9b363aa9b39120cd0e8998bd6326a26e89d8e4a8928dee6fd9b7e22d9c3509bc2de0b98641098c6423029ab101ccd8a1d340671de8065013e92e0dc4007000800601382621c48c0a25c82de29e9bea01c90ce1b78dbe38683ba26f8846261812696b8915049ca7a1f18ca2961985e24a8125098c176092807229e85ee190855609b860a36f817617b90ce29ea5ae1b4868239c82768dfa34232b81a62dd8106643995664d942609896b909bc24a17b855619090ce09da37e1208ca901cc7f225c871201c826e1bb8b5e2cb9c9a23e8bdd01cc7f21c48c0a25c82de29e9bea01c84922a5824a0c19e7a31aa7360f189be084802e21288461e3a4ed1fcc07205d824a17b86421558a96182c0a21bb40731fc8176182404f0018002013807236f8a922228876386a5ae1b4a40a2468e721ae85ce24b8712024829a0a2a38226989760cfa4e6041911525dc2760a686d239c897611f81a20dc49a750994f254194ba4f393ae52188da29b8fcd25dd21a0b78bc60d0897611f810650949772a481a658ba80524bcc0aa03a7360f189be00b801e04f810a4da82124e9950651498824eb48f7883847286948771908c0a21d488b33c8cfe09b93fa8c548773869ab1049c85239f4073000800601381261c48c0a25c807233c8cfe09b9f968c5835a918891a79786d280b87521ad979e1eac3ca0ee40732a4849214786d239c86b626fa73632d821204f833e4da80725918d9a80d4127049826e1ffa80e1ea485f2d08d9695c8dca39f47ab1248a921b48e722a5851e09281660c187aa2488c125919d911eac2760a68d2ea019632041833e11f41272d787fe2cb835a0d08bde0248a921b48e720a68276a0387aa041851e33c8cfe760a31634b812658c47ab280888a7a0a80a5ea87a91ffc642302a86e6ac404f001800201387f21b7c7121b7848616a47f31c486de09b84951b7cb5e16a404f00080061b7804d1c9c2de382872638547af8c4a1a68bf8b0664e46ef33c8cfe8c546df18782de47c939e433829a09d828a1bb8e0a1218f2a36886de2ac46ef4338b5e0d68bda32a891a8df9d767319d6a3969c5d187c64216a8b5e2dd8365013c006013460b092849613391d909bccf233ea321013c49647684d219e4007000800609b804e18289721c48a7a187870243a8849187c2de32680ea3248a9229e830651b985e367892a1ad9289182c1762f4824a17b8a0e53944bf48783320f1404f2f48d3a23f804e)) (ReplayFast.packedGroup 3 0x16f8c684ba809414383b83e6862411309da37e05040074f18a9d000c002001816e098a26e044830a09ba26a339848389a8dbe378a5ae8928e0a1b48e161ae89f617390c247aa26288c8596863833e9529e1e80087622e2990e061971d09bc30a0448002001816e0988b2e2d78e1a36f9d4e89b9d5609b86260d686d27cc871278786ba39ca73626f8cb67268852800803e120829206ba3ea199969e510430b001a26e05b80020988112144a26a2bf8ce63788e0a0c29f321c48c0a16a8b762db837296b8086939848e246a422800850f)))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,31724757052),(1,8458845255948884),(2,1034912773732647848469),(3,576338066003772177597618184),(4,55399466),(19,15966584512138),(22,1164148172610763511306),(23,66608144),(25,1921853905645966746129),(26,3908838473080842),(28,33484826325),(29,4584396981268431436),(32,16455825729186),(34,20218437193225),(37,4294053208595128879),(40,1206411629439901350578829),(53,2273100447004601445543),(55,15969808369805),(58,105667),(60,17471421858334),(61,9293624184672774),(63,2165675696026820617),(65,3392699689545523759),(68,2310156276534588577933),(71,1126103692344651734349880),(73,617716078659271663377012386),(80,1737062242565716204070),(82,1394021749116984053993990),(85,2002274928907523081),(86,12674084652486695),(87,1035020967600967669803),(91,2198916164092280462887),(96,17488045955601),(98,2356472129819516875793),(100,4371190096096821),(101,1736665074219763375113),(104,43851405),(110,1737169478821546566153),(118,896327513966534466572),(119,1984368424414622225),(122,66968787),(123,10738460324532740),(125,32932980379),(128,3392692393735379469),(131,1737206286289965443598),(132,3391712739615334929),(140,17555589781159),(144,4475091802676767),(146,88108),(173,2784586084132881),(174,2273762503969754630),(176,1173118887321046627345),(178,1043558275920834343441),(182,8953350732177425),(187,16449637535366),(189,2180107300121885291029),(193,3392981854938230320),(196,33484820693),(198,16448967235239),(202,4294053208595132463),(222,7825389253645962),(227,1737169482886199402513),(228,25412061740),(230,62493891),(231,19735529140753),(234,1750110116845462030),(263,31453435533),(265,16317849118379),(266,8777363789793421),(268,31859242155),(274,16455141253284),(275,31859231381),(279,16507728075310),(280,34156376088),(287,3753619328360014353),(288,316277890652467828184378800176),(289,65392871),(292,33348968464),(293,34156437616),(303,8247255839889044),(310,8635869051848845),(312,17209721459861),(316,17556949291236),(323,984063402262702621466125),(325,20211996053007),(326,3392973869116320281),(327,33348968494),(329,14872044203187),(333,16241463478412),(340,16792832002101),(341,17069863114824),(350,16792828323893),(351,75407),(354,4403895599917593),(356,6407892711269912),(360,5588936221332884502),(361,55407795),(368,4494080773548511906),(369,17143948734118),(371,32260022326),(374,2217886949581217421452),(375,3844434666898404495),(376,27435192314904),(378,33199574662),(379,2291727934576020261012),(382,22279223282185),(384,16455824940209),(387,33738286738),(388,31859234459),(390,17555464748174),(392,4006951489216804523),(407,16317298068616),(408,12942928595084),(414,66711568),(421,13449173369910831),(431,17139791923348),(439,14035850674252),(445,2165640512876349956),(446,11406963394220548),(447,17074696020044),(448,53303467),(449,2198555455567214698543),(451,17075322926),(452,16243075667084),(454,4294052922707957263),(457,1178077827317882080021146),(459,25012299431),(464,2198554044333031694861),(466,1811172631954024587793),(469,1159216193984630490751138),(476,11547631627283976),(478,3753619180717613577),(482,1737061396210061172232),(485,4602519764505021090),(488,4294052933717221935),(489,287676877374037685943285340176),(490,31455794733),(491,287705929575987114876993559558),(494,3753621669412905005),(495,8458432382542353),(496,4602449465961710754),(500,16386830994574),(501,44912271),(502,1206476698258140052409506),(532,2310156276534587522731),(533,4903334301642531342),(534,66596880),(535,17556816886949),(538,34273578134),(539,1356409523169436475604502),(558,16520375738904),(564,7185390113165840),(566,16520107311697),(568,14045646463560),(573,1921854083347017392687),(579,2198555101925778677260),(591,17556949291173),(598,1750498178957590033),(599,34154274862),(604,16243075664012),(608,4401786243832358924),(614,65035280),(615,17144231611096),(626,65120345),(627,23380213668425),(628,39657098),(629,1533409159787852825),(633,1777836831945914374471736),(636,65376951),(640,32131618447),(643,17142333393549),(645,1201800646723471957120674),(646,33480354509),(647,17074675040820),(652,17281662946454),(655,9859946361662484),(665,8316454733639725),(671,17074675040798),(672,6662652217611941),(674,17144227412181),(677,17074671870509),(679,28507678796),(682,66970307),(683,4602518729283685026),(702,32245084724),(708,34154274832),(710,17059232901136),(713,17074675302964),(714,8777844839788755),(724,4903897251463311889),(728,34290130107),(729,8988606929137314),(738,2165675695622069769),(744,2301077689013241471138),(752,9856644067895313),(772,64342227),(784,17074675302452),(788,4367838968524921506),(807,33737496747),(809,4330717656757084688),(821,32140284588),(822,24444171828),(826,17059232889880),(836,66942640),(837,16452060013199),(841,66684537),(843,17209720673421),(860,591071923398432836759609901),(863,19678213466136),(864,44899977),(867,33328790068),(871,8988606929140898),(873,16317843609737),(874,1967268544432590345),(887,2678962232498697),(889,16791486146613),(892,16517134860854),(894,2143251674633680746543),(900,17059238961716),(911,80949907385012326910268565095003286),(943,896326984757713580561),(945,2179892397837290326036),(946,99886),(947,16655527532197),(949,4257177913516120612),(953,6605540978206),(963,8953349390262369),(965,16934844335798),(966,16517134838836),(970,8636831934548116),(971,16524545185963),(974,4511953608862430379),(979,8777501773238960),(983,16383207117962),(995,4331810444097968181),(997,17142344933548),(1003,16245767640204),(1004,4494255868762229910),(1020,8810758510844570),(1026,3908494740429321),(1035,2301077688738366981282),(1036,60907683),(1038,7755433906362533),(1047,16265799726),(1052,17273598334602),(1053,32400841389),(1068,8600954972960825),(1070,8599858830199429),(1071,32932195507),(1075,63037151),(1084,34123072052),(1093,16521176342574),(1100,30659676804),(1109,3699591016882185),(1110,4602448570858699938),(1111,8777708744574114),(1112,51726893),(1114,27681373711),(1118,5174534479501606426),(1123,12530610147462),(1124,6204153847115821),(1127,1626381143147302636052),(1128,4402107280277009),(1129,31588961926),(1133,15192057902),(1134,22276404709925),(1140,34156364334),(1141,17143558690992),(1142,66711598),(1144,2254039801739206746124),(1145,17471549761582),(1146,32939009701),(1148,34155127023),(1149,15973836480676),(1150,4494080634498679970),(1151,9858297498448404),(1153,31730014915),(1155,2199420568770440624173),(1157,1737061602093211866149),(1158,106691),(1159,27563993227),(1160,4367980190405057186),(1161,1178151740606210692957338),(1162,8989016565060799),(1163,440891205847260476915863054),(1166,2198555455842092605487),(1167,4601426638418310795),(1170,8952115813512346),(1171,8597242521872944),(1176,16517133811766),(1177,14596634151600),(1180,16451657373322),(1181,34290913481),(1182,4511988654049408142),(1183,33348972574),(1184,32244023326),(1185,8457047932977210),(1188,17068651539552),(1189,558052020760602333688857),(1192,17488064594462),(1194,17058566029854),(1197,34288804035),(1199,34154317454),(1200,17143418954444),(1201,32274470565),(1202,2253715542005131796492),(1203,16863704746637),(1204,34273581227),(1205,27425588877),(1206,19257708261908),(1207,27431622797),(1208,33348960308),(1210,4367980190407951522),(1213,4494045449186019464),(1215,3826384948061870212),(1216,8811376984816277),(1217,33484291800),(1218,1984404021099373068),(1219,3428939870648695853),(1220,24202295128593),(1221,8316454204688524),(1222,1750392625841323537),(1223,14388847512708),(1224,99983),(1225,9856648229432337),(1238,19664387989023),(1242,17209721459866),(1243,8315216172445741),(1245,4511848055746156715),(1248,8458294943588881),(1255,34154340069),(1256,6909078241572869),(1257,55617552),(1262,32124524173),(1271,64346835),(1272,8597097688388144),(1275,3331531494877115980298),(1279,33214027453),(1281,8318033647131149),(1282,8600953362370608),(1287,8773990363256997),(1305,8315629300946989),(1307,8988677405264034),(1311,17552509595286),(1319,32530851477),(1329,16270016558),(1332,5992632068366893),(1336,2183829940423897622),(1337,8316454741559341),(1338,8315629294612525),(1348,2143215012239865051183),(1350,25146777773),(1354,8989158306849484),(1355,17144230290124),(1361,1750107985870594574),(1362,3176311872643160589),(1363,34156364312),(1364,1626417947730865319981),(1366,34156363800),(1367,25550480554),(1368,6362500580910572046),(1370,4401788169052252720),(1371,34156363806),(1375,2003120250418372100),(1392,8989291306385038),(1395,1750498179494460945),(1400,34290916542),(1401,3948284124089871),(1407,33484298981),(1408,8989158025025707),(1414,1126370396328039307807),(1416,16520083429912),(1422,300138674135202012910626620570),(1423,4602343564680724110),(1425,17074698119792),(1427,1078270508649607589013516),(1436,32274501292),(1439,34154076905),(1441,16517135385142),(1445,8951003642339855),(1446,31854777999),(1447,6626917680704048),(1470,6885977045511994415),(1483,8460632641868942),(1494,17486989017624),(1505,3699934612167178),(1509,4257602202086955540),(1514,17209454072986),(1515,3807662936205324825),(1516,2310264362924567262387),(1517,8318034482592301),(1519,8315629300903981),(1520,17488499274923),(1521,12806297311403),(1524,32677943980),(1525,32928516749),(1527,15761771681963),(1528,8314789336209933),(1529,4257601786524752420),(1531,17139119787144),(1532,4022990733028108812),(1534,6274934910249520),(1535,1050398291188904394306698),(1536,2180739286500249725485),(1537,4259256279864985613),(1540,17487022105231),(1542,16520099977824),(1544,2253571004612508670500),(1545,25009673893),(1547,17071106064),(1548,4402140015747983405),(1549,2253931709427126394901),(1551,16593392080073),(1557,12805892819605),(1558,16243075667108),(1561,4257600687010240020),(1562,2254759108830943270412),(1564,2254760379191422638634),(1565,4257602199937374740),(1566,591071904842752242809068074),(1567,8597241712372266),(1569,2649308844859670951455),(1571,1644936745538219693069),(1572,1153902357787826503559181),(1573,33465387657),(1574,4257672983123878957),(1575,31854774921),(1578,62496963),(1581,16868810250405),(1587,22349965480520),(1588,8601301947603109),(1591,17075375806636),(1594,4256186977183603208),(1595,17144088971821),(1597,3392698029271178791),(1601,1390574301065611674935820),(1604,33484268197),(1606,7472847441398302),(1611,20217633197577),(1614,2165675699790695942),(1615,31316056621),(1618,1390112808202592697209865),(1629,1390574301208135869686314),(1635,3175751063730926092),(1645,2021313873753951759),(1652,4259573764133779494),(1660,2165675699789909519),(1661,16039071025805),(1663,4584082119515265707),(1664,3947871805906959),(1678,16383205777034),(1682,16868412056236),(1684,2254760447494271019532),(1685,2226677025043123094682),(1686,4602448914733434018),(1688,5590348063788002838),(1692,1737170469836129591343),(1693,1153828354357550528619053),(1694,8777846588297444),(1696,3212767088534905901),(1697,2179928567370700315172),(1698,2180108499150053595668),(1703,4259573763872444461),(1704,8777499089667234),(1715,16592177553572),(1721,46220936),(1723,30917873291),(1727,4494292362021395106),(1740,2217886738614036551834),(1745,14320815146638),(1746,308845357888066572226860500122),(1747,33483500215),(1748,62490254),(1751,2198555525935958877231),(1758,4440942374047241),(1765,16592177553581),(1767,2301077689008940991631),(1768,4582210190073425439),(1779,2198555244323287889965),(1780,2179928143505896008204),(1787,2264003845087975519381),(1791,4258023988252400141),(1796,4258023998990872621),(1797,3392699551838138413),(1798,14114784106122),(1813,4313795225258123947)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x812e05d824a05a811e4ee814203287f22c28b560658de22e38d6a0db908618a86ca269859a145a92e1df4197000811e4ee812e0328c9605a851e30c8c8d032c12e05d824a000811e4ee8142325835e2d88d6a02b80ca3788bda0a286ca36483162a6823a7a0960a4eb965223a826d032c24a4ee8d6a0d7814214784961248c8e7a08d5e032886a1b285ce16689a5047c00204b8176325824a05a8a7a1f482e61078702725a3762b08ae2099a8965ea895e1258b1231d835e2f68c72274828a047a92206980ca2a38e3e7419d8a12d9d71047d27a245816e04781be06588b9274c2e61ac86161738b4627481a62a38e3e7419d6a1659d612d1db5e49e8916144859604747d3000812e325816a2d18c861b287d1321c51e1238c33a4b836d2d1c12e05d824a05080020d78b6202b85ea2c3cde224484aa0c549131b2800117ac002325892e14741ab17a81a9229d38a682473b7618cc676347275eb9d69178dc627178d2d0c5c9a635a859a0a283163648f7a08e85e110fc28a36441ab8c88cc68c9412f00081aa0ce800206a835210f80920d582de325a80e4b79a4605ea37a048812e22989125cb8a8e1ce92c24bd87262d191311cec73a238d9d21dd849f5448ce6885849e80b48a70008c96343873a32190e690288922c388a6869a3168bfa312883a0262bf8c311cecc960008c8e147431f8b58ce68b441ab32580020c788e224681aa1ce8d164ee8b7613b834a0929a461fc8d6a1df833637d89f235b877606192aa5da473b06a80022388c96244891a0c784ee0d2873a09287f217accd2339a32d06ac0022388c96246831e17a8d164ee8b7613b834a0929a461fc8d6a1df833637d89f206a45eb00088e23258912246831e13b834a1ce824a69187f235a8df634c89f217aa5ad34ccc966599bb61259c42a258c2e99b9b11238c31e00088e2320c34a34348e30008c960c788e24ee834632084ee0d28bbe0929a463734c8332580020c788e20d193ba12484ee0929a4635748e30008c960c788e213b834a0d18bbe0929a4638292ce373841ea368ac22b7808e295e7d236848e30008c960c784ee0d1824a6918496124a8967258d5d0c7c00213b831d117c45e64847d357884aa257431f1f48de2325800209288e201f92d64b79a46a36817a8de835e050812204b8d6a1fc8d322c28b5637f92c224689121e3972e38587522a389a23708dbe2e58caa421908a8df862a3d6a7fe0c793a232082fe2954dff1fc8b0a4398142378826e3438892229993a96b848e8e48a99238c24a1f48c96000836e2f6891a67d8dfe33393ba09b8b620c2875e2384dff4b792d60008c961f4836e2eb8bda2468bc6691824a37393ba1c08626696889625788a605b4dcf246826e35788da53c4d9381ea0620f9a0d135ae1f28b583e684f47d3325800235a8d921dd87d27a093ba32347d313b9a46244891a1cea922123473b1ce841ea36a8461f44d9335a8c960008cce34393ba13b835e0929a463578d8735b8eb23a994f935bda2253d477735b87766564d6f3ac94c535acc96000849613b8d6a325800214784ee691a9223234d6b4eea8967254d5f09b8b6206fa9221df4b732dc8891354c8ee2384d3302b80b22d8a5021df4d0f343a316339a311343ccee33da321333ccce8c68cc68c54ccf3378cee8cb4ccb29e82b24878a4218d4cc348384b61b286ad325c4fa0004c8f1b28a99321c3522efd0e65fb4b832ef8b81320c1421df8a5612792151bbde0a1bb9e611e5c2de1e54c7f09997aa31dce162ca89ae6d24b2b2688b2931cdc62717837a2d84c377959db606d9dc905bc16e8694b0f77d9e5e7969e527729e467828b0e37d99f130cc76266d4c1702c82b9301e3ce7f3430b0c2a3052f9e32288483f27e44bdf2efa3022e0c7667944a9b2e08a992efc75a1d79e592ead8f686544b312c86ad2c2cafe2c2a1651fcc7f28c84ba710f97d52e0cb827f7849a7fb4b8312c84a68624b6377b9e5e0f99e092c5cb0284c85428184b0314f856e82c4a9b807a19e127a205295e0fe83b849e7f3426f09ba31528be32688484ae80a49a7881a1560f9a2f5261ca2291749777e69ef61289f0d24bc6ca12a479736fa53e38290e62e0879523ede5a980a029239cfb6439889e242488b4da8da121de02e7a584167f346af855a2f6190c4167e144bb19086ae105a32e12ea02d210ce7a2d88c9d1ffe36a3278e811fdd0fa5804667199a1ad050c14286b47f385883e688447e745a96c11dfc73680b474fa5083362918b7a39e47377f383e67fb471b7829e6212b9dc91bbc4a277d46df2488fb112ac6de12aa1b2126a2191b7e2068be84a286744ab12d84aa86246af85a84ba7f346677bd841683b46437e684ba7a546271c0813668e446b11a9315187e31685784167e3460b19e855623a9bb21b79ba9144e1a677d81be7f7448f123a1b286284ae7f7448f123871a128a031123e21a12e9fed0c2e15a0f9a20909be20e0f9a15d098e76215588ea22f9b89) (ReplayFast.packedGroup 6 0xe9881e00086622f58d1a9b18792266a93601e8262225889a291a569048c3a6207800232f8e62198836a1978d1a62a847e048848e30f81d610f447f0bd899a144847e238e1c689c9b7a787443f79e843d207c3a6198881e1e480b1117e6c6369807a22e845d21ac86a22eccde33fa27121ae266338a319207c3a620788432f48365207c3a619891da1e4c2f6a4d8361123c17a01f83610e9c00213e83a613b848e1c3c92e055448f94f87862fd8c590e9c4fa079c92e02c411b5458eae1dd40b325780b23a8870d02cd9623ab997901ec48e1e4a1a6857a20e8c6a0268bfa2ce2d68bee9d480b204686d601e8b1e3dc957e431901a3b0853e0e98d3e079a29e17985311fcccf6337a3251f4c82a54a478b0039e1d1e1cb3257f477f855a2060f89f851ddd4fe53c8e9253e473b863a1c6128a27104bc80604b4727351a869050c14221047076dc9b763aa9b611abd77e3a59765025c09648e46672da8b7a96b80dd17ac0620159f89147e00289aa24a0618df64a8976912fc6b20cd44bb3a599c912dde1e800a24a898a26a37d8b8912ce2621d8a2690e3c78a78741bb11f81ba787430b0c28c35084c2120e3449768385d256a443fa0d8e79022c90e8f79db60229f990aec0ae0ae41bb06ea2650d7c76263385f90c7c6ca88843171b28df90c2c30a7e381ae809430b07281be7a542f70419a7106ac7a21c140f702b80f5055c776147412f2278915047c70232c85aa7578b7103ec9f627e90c102ac11e12540030008c9602a80fa04b81560d2833a34381aa382846a2dd8c0a16a8dbe08c8e1627e92c229e84be027a5f5055c12e03e80aa325800205582de13b83520d5824a34381aa0c78e0a7a090ce2d0981612e85164af82f63028cca76e952d0bdcbe66a28ce60bd415704b80fa02a8c96000846a13b824a1998156302a69a4fd802e007830a3868ca90c2cdc22d7a5ae042836d055c24a724846a06a8cce483835e2f68cc62469d827e59e5e1f7837a043813605588750bfce3238b9ddd04bc00204b833a04b8c9603e80aa000846a0d284ee06a8232496412f32580fa00084ee04b835634381aa04787767a082fe9a693f696d82cf31a803e9c8412f325800213b824a03e80aa11a8666047877604ba69a757831503ec0fa000834a32580aa0ce846a10f8e0a378834613b824a7249a9e0c282ce08c87f50b3c46a0b3925a483430b1c08a7a3328846212809e2cf878627ca5ae2ca8b7a6bb83790b3cb0a2d38b8e4228f5a0c284b67e59eda7da9db630b8c1e0b3aa0a4d89c4a924856e14f8e6a34f9eb67d5949e1ab443f13b849608c92d2210a896050cb7a6bb83b503ec43e05080aa325800213b83560d4824a38298161b284ba25784b229e921e0ac8a4228d8a4a18d884603e98122a644b312d84b112ecdbe12a44b72c4814e0c244b37e59f6a76d9eb608e962112ae476127c6ca39f443f05080aa325800210f84ee0d5824a433851e125849212a86fe29e849e323a69a4b48cca96d969231a44ab0539f967e4a6ae30b9c41127c1a67a0a45110fcc9600084ee125851e1b287fe12a414302a8c96000814210f8ffe11a824a9a69d5e1998e1a21d895e1b284b1049cdbe4338c0a0b98b5e2f1812632b443f02a8ffe32580aa11a8142092a69a7578666125851e0c5c6b612c8875050c14202a8ffd0c2dba66ee8e966ef414302a846a0508c96000824a19987f6330895d050c0aa3ff8c9602a846a0928666125851e04be89697f84b902ac00202a833a000812e05d80aa0d58a0e00080aa0d5814206a8d0e7a093ba23842ff12799d1050c00202a833a00080aa0d582de04b816a05d8a7a325814205c84965e48e0a10787027258b422b88c7d05cd3baa259099050c00202a835604b8176283800202a812e325835205082de29e851e12586ca2a69e820a2827648180ca1c981a61f18ca28d08aae20e414300080aa0d5812e05d8a0e17a40fb24b895d032d6625998eaa59440ab00080ca05080aa4ee82fd02ac00204b81760328142092816a1f783461158b62320877e0d2881e02a87f20c280621d885fa4058ef605c80f90bfc34a06a417335a823a10f414303282e204b816a05d8a7a325800205093ba1078702725a3762b08ae2099a8965ea834a31d8495050c0ca04b8176092816a32580020d18b6235a84561df828a364823a56193ae0619535032c12e05a817629e800203281424ee9c968dd873a0999dc27608cc67624143032800204b817609281721f7879205084b635a83160d787f23438b0a2d58ce62079e82859a21680b830a8ee811a02c86d601e8f723d690063b082fe46e81e615b89320878d910c5c12e05d824a00080ca12d886a37881422d880ae24487d20c5486b1dd87d309281423239e8209b8cee885849a1b289a512dc12e05d824a05080ca00081aa0d78b6202b8b0e12d45175d6965a3a4965d12dc002032892e1dd41970658eb298d41973849a25047c11e9ea9c3a3a49c35047ce9a3ac8ea670f40cb)) (q (ReplayFast.packedGroup 6 0x3418d0a048867a01ec07a0e681b5048c0020b6800e342843604842db00082da62783a504cdf327bd81327e4443f19e91da132851d108e002143a2690e9c0020038d0a0bccd020d942db000800e3408d0a0dc420f0539e71079def611c9f0d06ac47e7cc416f1b886e66d1407b0839e95003c002003807aa25a38e079800e0008bfe01e816ea2583ba10b82e66d481aa0d98b2279e8e7a38b9d9e05541e7003800201ea8968e380020038bfe01ea8960ee842e05b8002003807a0b98bfe6d483662c8843d06de00206da26505bc07a000800e2ff8422a2583b901ec002003816e4b181e601e420f7cc81c27e341e700380029c69b52108816e2ff82e602a97d2922915d05bc002003816e10b8b3a8f6825105bc4fa01ec07a0d941336809e9501ec002003807a04c92c6000835a34697ba0168bd219e4133003800201e8d1e4b1407b0008b220038bfe0b9807a04c82da5a382f23609b520e980aa2f68bae76784260038d826d480022ff82e602a9dba0f2816e2018916208889e2648e0e2858d4e8d08272079811a110820e4e29a12123ce9268544437cc8ce27e641e70798b12229820f5a781b2083416f0038d820f2886a0798b1202c87a205b81b680043a7000800e04c8b22a3d42f3000800e04c8f2d0b6c1320008b220bc800d04cc07a003800232f8d1a34781320f28436313a6c62f48bd636081e619e82da0e6c1ce06ca0250b6c47e182a265079df327e69ef65799e9504cc07a0038bd604c41cb7bd9f6a1659f5504cc0022ff83be02fc01e00b810901ec07a0d8408b73c9d4e0fe9c8d01ec0022c8800e2ff8d1e1088c59016c05a01ea2661de9e5501ec1ca0739e1d016df321de9db5003c00201e8b3a003805a123807a000805a0d480860038b3a0b7808a02f81d202e8e0a07a81e6121826226b8dba36881320b68c524d98f0e4ce42db2ce8c569c28bfa2fd84e29f44133003805a01e808602280020d480be07480ba0988dba07984860b798aa3148131098e5ae0424133000807a2ce808a003805a382835202f81d243980ba315a8c22fe8bf6368888e27d819e385813226b936907ac61a1e440bf022807a000805a0d480860038b3a0b78d3643981e61148c4e30f85c22428a8e02fa4e6261889d02fc10a00e80be60a9afe1b741e71f68059022c07a0d6805b003800201e8b3a13c805a3988a9207aa53e0988a262939b320f2845207986ee186808a1e281c61d141e7016800e94f8e2e0008bf6291807a0b7839a767405b016837213c81e5074c2f602c405b11084f201e800201683ca11481d204684e6338845d074c05a000800e2f684f201e8442114851224683ca2c4878a0b686ae0939b6203b9651016c44213c800201e824a01683a602c405b2ce8c5a2fd8bfa318882a21a8b1220a8276178805a0749d7675e8fdd144c06621a8b11046c11a3a8877513ce7f2003408b02284e7863a1c689c9e1e4029f31123c35a13c447f89887ea89944430d58079098c4422ce8a9207aa53e2898a4e6cc8d1e34898aa1e5400f13981ea2a48742144800e11f800201e8b3a0b786d205584920bd873a13480ba01381a64c8a6b604e848e21f8262915a8e629d96468cd848a86d47bb0bd81551e4e272334a2691d0c5120d680791bbe18e871a272787a26a3349b79186cce233ea325022c7ba0224513003861a144815625d86ee07184933618491144c47e0038511186c07a003847e000845209285122a581561348d85144c73a05544e700380a9117c7427e642bb0f59e09016dd567538fdd003c00201e879211f8e6232f845e003835a34d8aaa01685121f6405b0bd899a13982ba06ca02a80c9fee04583d601642bb7e69ef67c382ba7a544e70bda18e871a27280082bb2fb8c15003c45e1e4847e3988cbe1d1861a0ae81c678283d600342bb11f8cbe1e48e62000807a11782ba186884234d84e60928aaa14448430bd821226642bb117847e1e4800201e8d1a62a82b91eec4ea0038fa23dd87ba86ca21a8c98472788481f7ad9f8a24d9f9d1eee70665244e70e984e63e88f7664183d665d479311f807a1e48d361ee808604881a6240a4e51f6c07a021a8b200047bb117847e19e87ba476897607186ed1eec73a4764793000807a11f845e346867a0d680670199e1e7cc81ca89942bb3988cbe2ce82de0d6843e1868be230f824a0e987460f5a18a88682ba78247477e69ef67c39b7a76d470f5ee8001186c8e286345132ce82de3138c3e79e826239e887e617873e24243a71ce89760f583a5022df320229ef5123c88e48a874697c447f13e870d117c0025ee80790e9e18a122a219048c2f6476407b0e98662000881e048847e94f8bf638b83620d987861e4a9362eb845e3b28af620a883248488ba01e447f0e98122198879205541230e988420e9881e00086620488c3a3118c4e205882a0928d3662a87ba10f8036010a9223d782f6480899a2319209048c3a60488365098de7a1f640c7242810a18680c69ac963d048c122) (ReplayFast.packedGroup 6 0x3268111035c002029967e5ee8429029c00e000821202980d619e899a4e6a896025836a050842e0dd40d70299b5200382e200080d694f8bf638b9d9e074c93e0dd40d70299b52084800e0b88002046805e2f4809634d8bfe1e186d20dd9dba10b8e164208702319898a263882218840a7084800e0b88002074867a124899a3268d0203a80d6092823261080a62ce8d9e2d9a86e1a081ee37da6ae080a24907bd50e51c93d25228e2658640d732680ea3408cbe2dd8bf208482e20f28c4a4888d9e79e8b6624a86b6035831a1cb80a60e3978e366893225184b69f785ea07b84e9074c00e00082120b88de21e183a232f8d023418376439816e2ef91fa03e84b60e9a87a3868c9a074831a029838e9f787622e2835e528949a22aa0250e9cbf28db88921f18c660f2842e13a8fa2423805e029838e9f787622e643a31b480021e1800e2dd8bf2084811a32ba6e63868dbe1ae87de1f1a3720da831a385a39a1128e0a27d80fa0368d6207493a69f788a2029838e1d89156528863a50f439b24a8d2d079c32a1c69bce0798df6334835d029c0a689a436b2da83420cd866200b871d0d8d2664bd435b06c9fcd0c8df9206ca0290c5cb3a1148c650c1c78676e8f850c0c7d206e40df3e180dd0bdcca653c42f320a89190aec2ba76d42572ff82550b6c7de20c835e07942931fc8cd28c641e7079a309095c78631641e780884ae88241cb7fb83e27f340b702d9db5065cb062e68b8e1d88b4e79841270499f89058e2da7daa70687c41333e88f9a8fea40204c82fa8c2a0228f3a20904ce16a301a0fd049e30a9c1a209041d5ba56d8e9656a40bb01886f9029e02a11ea21101bd39aa259b5200382e2000804e0cd815600b871e025404f1e19a59003c002013800e34282f200097ba00380020138d02342836601b804e00380a632681a5029c002003804e01b80a60218d0a341807a0b792b62ce8bf279e8c922138c6a432842e0bd81d1029c04e000800e3408d0a0da800e013806e32681a600380020138d0a0b7806e2fc8d064ad8b3a79ea7f231a884210ba699028c9fe9f1407333d8b821c1404f000804e01c84465f4800e2fc8c5a2b29a4a2b3915e0558b3a33593ba01b836e028a9362a640a305597d21ad86baa4d852a5448baa3e38df6020c1966864073013806e000800e2fc84ee0928c623358c5a69297d22af8aca2b38b3a180915e1f1815601c85da2898082224a71a7c69c1642c83161b28cf639f877e28a9b1237586861734083000804e13b8c620038bf23168abe18087c601b97d22b29a4a2b3915e05580721768a2626d849d01cca9222088223239c569a689a231a404f028808201b800e0008072055849204c804e0728361013ca920008bf20b78b3a3168452016835a02e804e1b4a6b60118e72069a58624a880e92d4073028808201b80020038bf21e18c5a48680720d98176049866101cc0021e1800e2fc806e02086d231686ba3868dbe11492c601c81620dc8e16120829227d810601e80a501cc0021e1800e2fc806e02080a2316830211482de4868dbe96b8b5e7678cae01c87c64bf41d350694164ef94123c9942d028c0a202080020038bf231581561248b3a1978132072e936360866104cc2f65a38079028c0020038bf20794083000800e02080a20d99e824b187b9028cbf22d7a94e32b88828dc93f1020c06e0208e1a36f8002003a5ae1e186d20dc83663829032385868239c86ba02f8086358898a27d92c27a0891632d810a02888220bd803a8d0a5860958d4e44580a6072957662b98da63589425ab40a74e9941a505938e50b858a504408300380022fc8b5e32b887a21c888201b8dbe2288a9296b86d224695c220a882202086621098851020c06e1b486ba1a080020038bf22d78cae2c88e1a36f8a920b7835a02082123cea3420bd82563b294164ef9426508a58608a95563ab8072653406f07480a601b80020038bf259f8caa2db81320dc82930d98e1602189fa9394133000800e59f81d201b81320d941cb072830606c8cfa80a42633c995ed046c11a2c441e71e18c55074c06e000800e2fc939e06dc4ee31641630588cfe33da269058e26633ea31104cd2c607440b778283e277b40a702a806f00382da02d80023428d020d9a7f20219032341806e02e9b9e098406f000836610b84529fc808640c8de20f28cbe05b807a0bd9afe47e813209880fa02987ae10884ea1e98f9e01b87ea3bf8161048deda0be9f8902dc0020038d0a0b6812206da90e3138a0231283ca3418d022fc867a0e6842e1b4804e476921a04380b607981ce23d40b719ea18e89aa24a37da1c68999f327529d52069a6e201680ba9ad808605f8cbe93987522e69086422a40240180b6179838a8e283a244c8292a328aa206aa262a0586f102dd08618a8b561a086c216393ee0c888de1fb87e202d9c3670e976a6c182c638898850e6c122000800e34182da06d8d0a19e805a02e845a04d819906dcd0234284520d94123000800e))) (q (q (ReplayFast.packedGroup 6 0x2eb8485050c40a050405b1748059059c5622c041632689b49057c4c635c415326b9225050d64e534413b60e982104cceb26a9412f56384d24ec41276c58ea26c941233a79aa501be43a01b410f5f08a51041c3fa7a940df3ab8e966c640db0a59465035e69a1fd40cf61782fe4a940c729ea34240740c3297814e07640b71128d35029c25a45ea891028ceaa57c40973ac9b15020cf2657c407f35d94e101ee69a1ff40733098c2e5cd406f38a85fd01ae2565529f2d019d552464405b36ca44d003c9ee1e6400b76c98ea781400301684fa003800a01680ce00084ee01980aa59c83364e686ba3758bf29c48cae2218e7e28981a217640675f4834a0338e0a1e1a48a2b483363719a79016c00e0028082003800a033a922016800e00287d6198405b1c3806632f8002003800a01e83422ce807203381a6066810e04e805a34d983e23fa40a01fa87aa1b83360c98ad22d28b7a319a9260f2a572025806a01ba27289aa1c6892a26288ca2762c182d62fb8df61b58d42924406b01a90b2058a24901fd1da19e807e02984ca08384b2155407f025806e89aa24a12c8df66d99b7e3a59b81016e712326805a19e4067000800e002807a0d08b3a01c80ce12480aa1b480661ae807e069833607a8ad28ed8c5a20688620f28706025806e12c407f2fc8b7632a86ba9524073003800a020807101ec42e5a6407301c8bd232f8de2003800a03380021e1a5120dd81a21f5a846066810e01f980a487a53601e81d20dd91ea028a8b1029c2ba78740a30f2806a025806e892a0965a7823a041406f11781c67c39f927e2806e7da40977969e1e7829e627919e5201bcb06057406b01b809617a80a20549f0e7cc806a7e640a33c08f064238faa06584ea89a40977879e0a798a70676d407b2fca712319805a0f2807a13a8fa23e7908e3bf809617a81527e39f922f78b99025de5a76d9e565e19e5101ede1e89a807a8984073003800a01c80830cf8d82068866101cc00e002800203386d21f581a20698662066834204e90e601f84860cd980a1ae921e01c8362223407f27da406121833501ec1aa0d740732fc8f6d01bc126898400b00380720d1807e00380720d3806e01e8d3632f833e0308002020968e20a8096476a87a47d874e6b38ad22d2890a31987521e383ca04c828a137a09689aa11a002a249020c072003834e01b807a34d833e03080021988bfe020a87aa1b91f66b381420f18b7e2de8c4e007803ea4980d6031408301c800e1b4833e19880022ff807e0d3806e01e8d366d48cbe03082e2476867a02983ca0208c4a0cb85ae1ac85b22bd851e0f1892a007832202f931e1d487821e780a22708b4e76340830cf834e03091f66b38ad62d28b7e2de8081029c43e092408332f83ca31380821d4878e028a27289aa11a9c39f31028c3221d28b062e4908a3d681220be8359020c10a92ea4ee24280222a3889e3658a2228e8966028407f01e9b5201b807200380020cf834e03086d201f866219990de037407f030834e0b88bfe0c180be0f1848612f407b020800201b8d0605b800e01c834e0cf844a03082e259ea87a0bb85ae19e843e01e824a01f81668de828a07e4083000806e341816e00380720d3833e1128b762fc82e29449bd6020875614886b2a3b406f01c800e030800202980b605580aa124809601b939aa258bfe5a383c62df8b7a1d3807a00f8e7a24580d708d879e28c40b70038072030834e00080a60cf80b601ba53e49d86662898a4e92e82b102dc00e01c834e43980021e180a66d482e202c811a0258bfe5a39dba315807a96b812d029c33e0d38bf22dd844aa1e8ca9020c44a27c842a02f83c6198407302984fa035807200380a60ce834a000815602a849213b939aa25824a31881421c68a2e0ca808237d80b5035c0a613e800e02980021e180726d482e2035804e2b481b5035cde201c800e029833a0d2800202c811a13b824a31882561c68a2e02080b720a82920b640831f7830a20681e501cc00e029834a0008bf22dd8d0a1808caa035815612484ee3168c6208c8b361f1a37202082f2036a9421ae80b601ca20e80984a68bb40b780a9e5a06fa311020c0a6000800e2dd860234280d613b8c628dc8bf232a823209284920ce834a23e80b670586ca37d808237584765f484aaa468f8e8e9408337da8fe0204113099863d020d7d214a8f8e02040d70008bf20298d0a1e181b5029c00e00080a65a380d60258112266815647681ba4e68d1a20a8376114831669191a5044c002029968e03580966d4800e0b8811294f8bf638b9d9e07a81ee34d882a0c5837507bc302509411300080a65a380d6025800e02c805e2f481ba20a837611483166918ad22fe88e60cd40d700080a60038bf22dd80d604481ee3408a922fc82e21b4837639c8b3a0c5946e205839907bc49206e882a0c593f20dd41132fc8caa19e8d0606e40d7003800202980d62a48b762fc82e21e186d239c86ba8e6803a2bd892a0a682763f7a8c2) (ReplayFast.packedGroup 6 0x45686ea2e18ab61b2a5ae541a22e52a8cfe1da4077013867e000805a36f8a623ab807601f812e33681ee5aa919a46596e213d8f865b488ea428906240a81966e5985e696a56631b93ea5b541ef04ba7968ea90624c4a47242888a223180d248699ce48d99da66c84ee0c2412f2788e1a5b398b225680d2666407f3868eae298822636f8a92172988219497ea01f8ff627d8f16385812e96b9abd04bcdbe3868f864a38ab501fcdbe3869af63e19ab501dca6236f8e1a01d94524f0943a5048f863f3943ea2288b65109076511407736f988219493a644a91261f09485013c67e0168dbe386807654f95f645f95b64ec9182563825a061a49a1408f4a3c4807e29d8ff627d8a8a14a8e164568ab659988f204ba8fa05186ca7fe969e88e81a609c85de7a08196013846501fd53e4ec958e1a7822a592807e441955658d88f241d966501dc00236f8e1a2988eae11682623e1807607b865235f93e656741ef54895de4f9a499062c18a67a41e357a83a259640e70898dbe17282464c9820a96b9b59028d3d612fa796523407f592962654f93b24c6958d01dd3864e48f264e5405b01f805a01d94f66a39c365959c3a5da9a0e5f385ca36d8e221a980aa0ae8f463d491da3cc910a06f932639b9bde6d98c6e24086d901dc07e016867a11889e201d407f016807e07b84e201f81ee19f805a02089e203980a213c40e7016807e07b8082278867e00080a2078408359b95d256c808254e405b19f805a03996a6000867a02a955a08584f61b486820ca8f460ae956d0cac2261748f323f192da167854e0c642bb92691d9039c32a016c67e039805a6a480020d184f6a1b825768d8652662405b039867e000805a5db8ea65d984f6a1b970619496dd016c25608989ee174867e0008db2039807e07b838e10881923d18f323f19c6a3b69326016859e038830e15384ee0dc9a12a2a8c41095c67e00080e6596843e13da86ea2f40e701f82ba19f82563aa8eb229d835a005977a4f596c25c3868608985d227796ea5e88fca41b839603993265cf972605d89069bc435b3aaa5e656d432b00580f10aeceaa00596fd095c35a00582b9064e79612a82c501fc9ca19f819219e800202a84f61b48682095955a08582260c685ca55b83625a9807e963431b0e99a1101fc2264a58a0a01f42570ca807704880f2093807625691d1064c4ee145867e09584e24a4838e0008d9a2729c0a06492426679a1266295aa5b7849662e843609681868d8a01a03b81a62ee99b9064c426175831a6a481926c2431b19484520da425700089ca0ca80a213c81e314786520c68255028c0a256c945603496e5028c00202881e254380d25e041e30008446194907609581e252240a3028966d0cac0163aaa68a0ca96fe5d78226296807d147d9de51596e666995ce63044e36839a8e1389c35145c67e1ad851313b86d1143c2024b843235bf9a420c89a6513cdbc25e0950e6c795ce65c44e72ebaa69138d76a3c99b0512fd48e1a4942d0d2c4760d295190d6c67290542bb0ae927d04cc1320d644b737089fa2a944b31a786a665e4423108970610898f21a79a3512bc4ae1a886a65ad44afa4c977112ad8f252081865c1448f1239a0911ec47a3a49b0d129ce925d940a319480a1127c95a6b6442b10a97050c6c31a522448719483a50e6c1ba0e64443110a78a3a5891d0e3c38e53d44830349ad911fc5ce3c68eaea29447311c847a19488a511ec0de6c044733a48eae68586526c3426354d826256b445f194944d116d57219495790dac36a08896f5114d99e6209af1111c0021118eae112db061949a0d111da1a1949b1110fcea6032443710f8435110d5aa10a95e910fc0021948af910dceaa4a1442710995e910ac652000442759695325728fc259543c70f19b05108c4225bd869263644231a28ee50f1d2866c243a79909a0d0e8d5aa3c995310e6d8626c1438f52094fa51393ca3f0946906dc1b659443777039a1635ea4cd0dad98a29a9a7d0d8da0e7018a6a70d435b0d19a8d0d3ceaea8c434b13d80a9085c2166a342bb38682ba4a0434704c926101dc0766f042176a58e8e6a441ef29d86b696da4da9c8821607b432f09986726eca99a9b4432b33a953d0c9d3224af432351d95ce638431b63e9ad62569a3d0c5d5ce6f1430b24082910c1d6866ab430346f91c223a88c65c98bba5d342ff13da8790bed5fa24e95910aeca7e0ae8eaa5dd42f309d978a3a897790bbd6ea3a58eaa5bb8e1a5b942db4e28e1a08042bb3ab8a7d0a4cf862f38ba109dceae3a5977d095ceaa5c240f34a88eaa03c41db13181d9025c2563aa8095095c7166c741331738eae04c421366a8e9666b420f60b945d06ed86206e9b1d048c1223aa81223a59aa9080cb2628741fb2c6945907bc996372a4ad048c1226ab41eb9448bd213e91f62d090ca625801a0cda7f1079c9223fc41d343c9a2906fcdb61a896f9030c8de03041bb3a59b2106dccbe14541ab1f39c19068c1ae3774197)) (q (ReplayFast.packedGroup 6 0x235829269341bf13d8c4e41d83323d39a6e07f82b6693415305187fa8e0407f3a58076013970251e98e606195da37c822219fa87e1a0824e0b1839e69a407701d807e684807601f976e596867e1728076013807e70f86a653e800208a8db6016995e9268f4613b8f323f1932616785a26da854e0c38bdaa81823d039c42a5b7407f054867e01681e2a1f84f601f807601386c209980e609581be46b91b25b785ca6208002091975506fce22099867ea1f868213d80023948e4e06f920a62e8eca17298826518a7627d8ff6aa0922209041bf36d84f69268f423d18f522e78fc644281be39b8c6e089924249199d667a830a2f4819666e8d2a48889ce3fd99f9089cdb608985ca168859e12284a2152a256870842e8454257099867e13d913a44d944e172988200093a6091ca7627d8ff6aa092223948e4e090dd6e8ba8ab247540e713d82265dc94fe4d3934a6859bb265885ca29ba49a0dd8f4629d89f63fd8f32aa092224c99b6e3e18bce1c280e5054c67e01681e2a1f84f601f80760138c4e41d8f4e06981523888db62a182261b0833207f82424f296b65b797465c685ca06381be27a873272a90fd090c002394824209199320ad9909091c22692681863d1a0163cc85ca2f099b9090cdb6089942253294a20908c7a27a886d090d4224d694c9054c67ea1f868205441e3013807607882420468e2236d807e089805a19f84ae12981ee09980023948e4e02c8e92123886692685ca7008f463d4892229d8f323f1910a13b93261688e6e6d8848a1c29d46916a255090c1e201f822601d804e016977253f9c326859bb20908c221728a6e099837629d99622489bb270c822692684d23d18f4a3cc90364c988ae6db9be61c28a8e91684ee89542436e89771078ca7a01f8076013805a19f832612b81520008e5207b8e9212382664cc85ca6209c022488a1a3fd81963149d6e58e41531f782265dc94fe68599621728f269269b0e3d183323cc8fc607f832e08f932625b80e26db830e2f684ee0dc407f01d804e016807e4ea953219f965e3888db645c916ea1f868213d844209995829268f524428e6e31b9b969448bd20658d2a47da386488842e130407f01d804e06d4077054807e01d804e01693d65ba85ca19f82f2a1f868213d978a08986c22f48196078973e2378a5e4c4872a41880e23ef9a629fc41e305d8c4e41d846667f8d29054c07e01d953d01fce9601f815201d804e016867e5bb971262086525d8851a27d8525054ce9601f82260998a6201d804e016815213d93da47191ca5bb85ca62097ea5d8972a29d8f862f3870a6bf80e5054c076013827501fce9601d804e5504077013867e01d89e201f81521b0a87e07b80d207841ef11c8001054c07e01d89e208a804e0168de219f83ca179821a05484b200084ee19a8fe63fb8fea423907a3e981e232f8bd23ad8db607b98c664984de1728a5e89497ea2e641ef278822a926895a3d199e23cc8fc6172a5d647f41e302c895a6f2818b3a89bb9054c21a08a867e2988152a1f86823a580022f490e6062992a63288de4c485ca620872a41897ea65480e2904991627d9566650418b29889e208aa49a2568f468ea99e63cc90626208f36428a4722a780e26cf88a227d87b5054c21a2788e9602c8eae2569bbd01fc04e19f807e01d822a013805a19f83ca17982660868152545945a451914a52f80020468ea21728a5e13ba5122f4819619a8d623faa4ce3e993a613a8a763fd9d464888ab234a41530998076013805a04684f63a59152517914e6209b969448bd206593a63628a7627d922238580e70548d2901dc04e19f80761b0a87e1108bb501dc076013805a08680e6589917e460958e59d88de25684ee0908bb627696360c29611039c21a01d822a013805a3a5834e5649186462962a1a7895a271896a2769aa2934a882585407f1b0a87e0464077216804f0168e1a19f800201380760959a9101dc67e0168e1a01380760008dbe08980e6172807e53e976e657a49a3d1a5ae3cc93266da40e70168e1a01380761088dbe49096de667944e491825a03984f63e199ba0659b96617a56606240e762e8e1a667825a36f9a0a0b2a5ae66e407f0898dbe38685ca19498f25c194829268f463cc932696b9ab901dc1e2572404f19f80020168dbe386804e01d89e201f94760c880d25bf407f298847e3e1807e5b298ae50d997e3af998101fca6227886525bc9462a219a320888f3677390a101dd5d656f9595013c67e000805a01389e201d807e03996ea631812f25680d267840e736f8e1a172812e14081ee46f91c25b082465de84f60c087c2039424747091be1728dbe38688f213480e629d8ff627d8a8a14a8e1645686ca88b40e727880e65d78f3241aa62107bc2261a2a7960348f468ea8f3241893264c4a5ae6ce412f278970e63f80d2127407f2788dbe386914651693d612f914a52380a2172825a1408f462759c664a590224e981fe25e8a763fd89f62a2a38214a8e16) (ReplayFast.packedGroup 6 0xb780262b382ea00d8d96032924e0a89a8269d806500dc2e20b783666b9802600d8bda042416f0a8979503ac6ce010c00e09280420b982ea03a8632000865a19392b103ac04203a82e60b7800e09294e62b38ae63198002196864e4d092b208691bd03ac042003824a000865a19393424ac86b64df8ea213e935d010d1ee448804200d9196066818603a8046003824a2b982e60b78ace4958c5a3099ff503ad256003824a0b780420ba803644891ee13280ea48ca6621ac9196066818605b84fa48b9ffd05bc2e60b782e27f69fde0f79fc103ad122003824a47b84ca0b986560df84fa87140cf4e2848e684404b8fd8c9e06483b5011da0a5b882da003824a66895ae62f80a6687403b193800100ac0ce05b937205b8ae22ba8af22b68aca777936605b80ea00a8ae22ba804a2bc86e20118aca00e8d264d1800e092a61e51b89de4b7914a06e92fa3199b52a258a5e053817e9e881da078416f03a802a2b88aea0128af21b880462b2803a05e8eaa3a9933a349800e092a61e51b913a4b792ee319a8960538c2e4a7a7a205b417b0338ae22ba8af22b68aca281800e09280ce03a802a2b88aea0128af21b880462b2803a4cf8e964dea61e51b91424b792f2319a8960538c2e9e892ae05bdf1e0df8ec9033c00e092816e05e86ca1b381ce2aaa3460008ae22ba8af22b68aca77780ce195936505ec16e38681cd05bc00e00a804a0118aca00e816e06f817a078a7a219d90ca07041e3003824a00a8aca432946506fc1e238681bd078c16e29e9bea003824a03a8a8e00a804a0118aca00ea7a2078924a0a190ca53941e329e86e605b803a0119bea03a8a8e24986e206681e25708d2d078ca7a05b9bea0a586d105bc00e03a8ae21b880462b2803a3198c5a987819a05b41cf13e8325070cae201183be11a416f03a92be23f816d06fc0ea0c988fe48641bb4d188de4be41b31f2a45620e41934da9809062c18a06c81c27dd418b80481ce7a441770fb9fc5059c1667a1841a7f54167104840e7a641530f49ea624d9f1504dc4020faa06e24da1cd03ec56e84a40e704d87028dd8a51038d0ea40e40cb0b7a952379405b01688da52888d253c40a382b8166159853a8164077061a7b5017d40a37a93e1016d382089404fa70a88d003c04e19f800e016805e5e0976e4f5800254f89e2371867e5ba81be0bc8fb603e97265cf807603b931241a90223cc8f3625f87721db8b860c49919017c05a013867e07b805ea1f86b2039405f013867e07b84f6a1e805a0008e96546971219496ed016c00e013867e0f28002016805e32f84f6a1e951a0328fb603e80a253e8eba70f965a6da910e062822203b89ea3f88f4619b8f323cd40a3038822227880a20548176062c222500a50e63f41772788f468ea8f324189312678932a6ce40a327880a252a94be8ea88ce297a575038c85a59d95f65639612038825a0b040cb70d950e65c846206e824e27895ce6f0405f016867e013805e03294fa59682226579c2e06f9c3e5008f4a3c48b5227c9b69032c0ca278805a013867e06f811a02c817609381520628ea25739b1505dc23e01340cb016804e19f81be2ed405f016804e0039c36543834a65c8096061825a59b95460349bc1016c67e013800239380ca371805a017822207b84f63eda87e54686820648f423d18b9e4088f3207880fa05d865267599ba27388d603b89ea2f099fa07f89f69f48e161baa44505dd99e6ae80ee27a8f3503ec4f6546867e29e8176313871211b89be21280fa6f541e31179481017c05a19f8002013805e13d951aa2f405f01681e206d405b032867e0008e560138e9601689e207b84f63eda87ea1e951a1a0805e034824219498ca57399e5090d9026b781860ea405f01794ae5248fce23388b6530907653641ef013867e06f81ee08fc4ee546405b3a580ca19f8002395804e08f84f63eda87a54693b601693e6585423f0138eae19f81bea8c40cb19f8002013800e0d2844a19f804e0d2800e3ab8e9603289e208f84f6a1e867a47681ba093831508fc9e2124815602580d257386fd032c0ca0bf954d08ac6b204442273549b622359ba5038ca5e589400f013867e3788226003976e29f82fe03c400f19f804e3788226000834a00594fa5969b0a6578222096893a1a48f423d18f523f68b9e4098f3244284ee1b486ba70f80aa36b86966f890766eb831a70f8e2a36b8de202a89ee175800e28f90e24c9a58e16080e26da89e6999422719f80023aa804e378834a078848661841e319f804e06fc6ba14441536f2997a5739b2501dc8de23a9715016d3b60be9541013c076013805a6a49aae51d96fe0939a66575a9ce4c490628ea9402638407f0c19a91016c076013805a01f9a9651a96f619f98da1aa81865728222a238f423d18ffa2e78f323a485cea1f86c206f9a5e66284f6078867e0008e5249b926a8fc9a7e27d8ff6aa0922205481fe0a28bc21c49a4e0eb9b961709aa1054ca76054a4f1078d26e49a88a2)))) (q (q (q (ReplayFast.packedGroup 6 0xa83890bec02a69542f700a9d990b8c02a2ec42db00aa3850b2c02a2bd42c72b3a9dd090c61e09084121069ee1085e5b602a417b05ea181048c12208542c3104841a7b542b72cc95c5098d3de6fbaa4d041c10681b416f05b9c75040d87e0408125097c25e7e0855a7d4425f14f85727d9403319d8031095ce925db416f0f59cdd037d7f271b403305b800e5f480dea9389f60018a7203887863168bfe2fe8bf62fc8262092828e04f825620c97b25a28a8e00c803e1b386c606782764c39cb602c4257003816e1e182625f480dea9389f60018a720388c5a2ff80ce092813e20c86ce066da825fe919214f854209c40df003816e1e1826203780b1040c5761578101049d89226040df066816e0038786098824a0df867609580de049419b05b822e00387863168bfe2fe8bf609880ce5f4800629e819908bc98e4c1419b0048a524c0825e61f416f00397d2092850e99482b60ae867605b819a055837e08ba20214fa1ed08bc572156a1dd066c02a19d80060038a7a02a8a925f49672009852a169825e14ca91a4e6884e915803200f822ea318b3632b819a8dc89fe02a9de6291939a001947e21e829620f42b70ad82bb19d84310adc6760b082b600397d2994850e092816e0aea10e151857683da91a81442c300a80aa00397d2994850e59c824a009a8b24b18b3a1138022316884e14b8bf261fa89605b82bb0df81550adc6ce00397d2994a15202a8006092a1160ad91922ff90f6316a14a2cd8cfa5918a7243b899631a84310adc00e5f4a6528549672001882a20ca1468508cfe59189561c1a94e1d6a1490a4c02a2b78026a93a83e04f41d3074831909ddc7e73583fa744427381483d67a8426300a96723168ae62fc9a59095c47a6c2424385d840e7e941bb53a820a0f683f24b2407301c81b908fc00e6094203080820a150814281b420b6239f05080d8660f683f21509f29028c0a253a41b753a808215081ad04fcade295a8e503ac23e03aa296157a2e903ac23e15d85428b140a302085468a29fb20f5a229020e2427d883d687a40071b180ea003824a02080aa082800606d86765074007020815e003820a60680ea028981602a820243a824a17286769f4813e0bc80063f4420b020815e09080ea00380a260597d602080aa1b1820243a8802092820a19da7d25078dda0468a9e0539f7e091c5427d8424300380ea02898165f5808202a98961b3880277aa0a67b081c604640a300380ea02080aa1b18e0a0d085c6028867637641af619a085028c00e03a808202a8e0a2cb90ca06baa5605786c60d085c62f286ce080880209280a208f820a6948a9e053811908fe0e682d854683040a3003824a06d800617280a106bc9f642e40a3260840a82440831b180ea0a7822621780ea06b82021b186760a3829e089823e2008082028939906bc29e089849219d816e0a586ce1b1800e0928dda7798dd61838e2ea378ece0cf857e0559dbe132837e7fa81ae7c040a303a82021b186760a3829e089823e0a586ce00390ea200824a02085b626ea8ee0cf82321ec94ea61f805a24680a261985428ae408305b8132140a2c202085ca8a4a29a783a29508fc02a05b800e43a80260928b2e99f8b5e609815621385ee0df8d56366987d089c02a1b18026003a3465788c0238b98b6457420303a880200380465f280ce089820214398961b186ce0a3a27a507a25678aa0a6355823a164a241080c00e09284ce46d98b903ac29603a800e092822603386ce20094660809a120358c41080c6ce200800e092946603a822603380d6080422703382da38692e106dc5ce30a8c26699415fa8d81b503ac6760a580ea003a46e05741ff965a82107be79e722417b05e84168a283fa05e41c34c0980671d415f200800e070824903ac802003824a03a815e070c6ce519416f02583c5001c00e09296220828005057c0ea200800e09286ce9a597be150816d04fe83a6b48c266b640eb1b181c2057800e8fd86c603a81fe07b81c20ed83ba04f8ac22b7888907bc9b226b85be07b41ff0039c9507bc802003824a1a389a903ac6ce03a415f003a69a352815e5f040eb200828e003824a5fe81ee07fa6ea10282261509cea03a9ed5089dce203a9ed107fc00e092a06672e840a03aa82107bdcee739854272f41cf003824a6a181ce3b141e329497aa4da89a2304899e36641db5fe83fa0ffa6eaa0841cf1508ed5070c00e200824a1b3810906fdcda5019c7106ed77a30a973d064c3fa105a28a156a24105fc17a6f4855a0ff9f2905edfb20ff9f4d042cde649382a2042415f00387fd042c15e62697e27e0855a7b541039a7a22d03ae3f604a82860ab97fd032c0ea032810222c88c66e941030bd80eb04080ea23088ca52d40eb04094b223c9b89032dbda32988de6e340a30f683f27cf404304e8fba84a40370288b15009c026490925600d8eae13e804500dc02649092560b782e20d980362f48eae01140370098d8e495402701080ea003824a2bb82e6) (ReplayFast.packedGroup 6 0x7ae83d603fa07d062c082068aa7235280522d08c1212583ba0a49cce03f4083068aa722b791ea08080e210a801e125806e150818a109835a020418b0ee9162080801a06891eaa9c806e0388542062821208e8de21258cbe2f4819e0b1820e8afa2b207184b9067c0e20068bd232f83ba458820206891eaa9c806e150818a0848de212587de0dc83d60678335084cde2890a23612982c632f8bd21f7835e88f418b06891ea10a80860629e19068d8ee006418b0148b42304820210a808612591eaa9c9e3e7169dae35283d678080ff184818a29440530068de2038842a02180520079162125806e0ee8b42288843e117821212982c62f487de201832615080fe77c9e1a78e9e3276b86f60f59e420ef9e0103fc5421f78cbe08e80fe88f835e88d40ff32f87de0dc83d6071833611880fe8aba2b6802875e06840ff0d780fe1d9a2a90dcdf5e0d79f590cde1e60d7a1e10c9c42a021801a0ee916208484a62f48a2211782c620187de32f8de2007849634d83be09182920b7835e81f83d67ae42df77583d6768429382083d67af42478289dda0d7a09d084ca222d083ba458843e080849601b842e06d401b08080e210a8086006849601b83ba2d0a8ca1c9a57a95c821206781b60918e7a0cd844a0dc421345883ba366a7cea328211091c12201b420f0919ec1080c29230680e2125806e0ee8b4208083ba3539162083412304883250a4c42a00791620ee8b4204f8359083ea729f4a869038c49603894ea067c42a00791620ee8b4219d820d062d16210a801e0068b420a440e309e829e11782c635293de45884ee36680e2263846e8d08b420ee843e129842a007801a12582520b786c60c48646067867a0e6818a17d44ef0a7845e3518ad62d083ba458843e129842a021801a2f486c69fc8e16a3b8335129c4ee0dd84a61afaa4d0a4ca7a0a4836913be8e610944df21c9271048c5ca0484473097847112ec76203f447b60da09911cded21519eed11bc822436443f3538f290dfc67611b436318184710c2e1fa8b983f27de42276a08042157855a81541df01ba1126a085860a8a08d01bc1de01b8676667806e0039a1256a80a662e406f19d806e08999a63aa99a9089c00e01b8226689945607791a2630422700581dd01bc30a089806d096d1e6631422700384fa2f4a51213a878610f9b4e57182131b1a8ed035c4ba671406f003806e3a5829e0a58212035945e13298c9035c6ce00382260359465084c6ce0a5800e077821251980d6517824e6798c2ea4542131b382960a3829e1b1800e0778212089847a122891e517998e093814e679420f04f836101bc06e00398c6132945901bc21207784de083800e68b864a631869a096837e01b8939137c00e63180d60df8692137430b077821201180060338eae51688f20c29a0698890628ea893a631430b36f802627d8a1a38586c60c244e30ea8849084c1de566821236f99aa62c8a62138943913ac19607a44e300384ca06182ee96b99950bbd56242841df5ba82ee5b78eae3a58eaa01196ee5b9800e4e68fb65478c6e32696aa5b493c25b584ca07742ef00396de5ba82ee3a58eaa5b396ee5b996aa33680d64f0837e13284df1b186ce872415b2bf8159135cb2e0d5843a1c444d361ca28a0fc9f4d133e9ee0da43cb2289309023c3ca02344c30f28a81012c3ca01242c70f29091092c3ca0b140e70f280e5038c3ca038400f003824907ac3ca07a40d70f280d501ec3ca01e44bf0f29671019c3ca019411f0f2811d12cc3ca1ff44af0f29a4512ac3ca18941ab0f281a908cc3ca08c44a70f297d10dec3ca0de42530f28251128c3ca5f7449f0f2aa55125c3ca5f5448f0f29855122c3ca50744870f2982511fc3ca4dd447b0f2989511cc3ca5f1446f0f29c95119c3ca3b144630f29699117c3ca62d445b0f298d1114c3ca317444b0f28cd5111c3ca63744430f2894910fc3ca3e5443b0f28bc910dc3ca4b444330f2907110bc3ca1c0442b0f296b1109c3ca92244230f28e89105c3ca77043c70f2a8b1026c3ca02643c30f290810efc3ca4fd43bb0f298150edc3ca20b43af0f2a39d0eac3ca8fd43a70f28f1d0e8c3ca42b439f0f2a41d0e5c3ca8dd438f0f290c90e2c43a09243770f28c610dac3ca31943630f283c10d6c3ca0ef434f0f286350d2d65270b800e0928046196800219d97666c080a6655434700381620924343193865a6c5433f004833e0f483ce73c433f75383de736427f0cc854e81b83ea7aa408f023827e3f7a4c90ccc3327ca83d27c1433310083ea86f432f0cc832e10083d276943330cf84020fa83310cfd98e0f49f0a08e9ea50cce1c208ea06d0cbddaa0fa9dfd054c4d6663413760c8136a05881e0f5a07a24da20904dc13605491e10cad59a19595b50c9d54e5564193003a89632283bd05fc19205f4323003824a07f8ec5058c656000402b00a81610c6c02a4ba431700a915d0c4c02a367430f00a902d0c2c02a456430700a8b650c0c02a8d942ff)) (q (ReplayFast.packedGroup 6 0xf0410708e8089035c0222ff800e0b183760da8b3a2cc80d61b440e32ff836a2ce83762cc821a07c802e087855224881f9035c18e08640870f0800d019c0222ff80e2003402304f80220a48662019800e0eea47604180d60cc80860499ea6153802e0a4800e008812604f866201983ba91d810603583320219ea61539f022ce84520978ce201141270038376003829204f802219880660eea47604180d6100827e00b40d70088001021c02200380860f48001021c086008829204f8662019800e0eea4760419f2a0358375041c00e0e8822a0e740d704f800e0a4802219880660ee80867aa9f32153802d021c02200383ea0004067003829204f8022067813e0a480220039832198845a94d81362a793a605380662ce802e0e395a60118086054406700380d615a85767ad40230a4813e003806e19d82c60198b3a113801a0e3802214c8103040987e04981060f5a246150a259041c10209b9f81019c00e01b829204f813a01080660a3816e161810505bc06e00382a6814413b003829204f816e0b1820208382820984067003813a0f582760b1867601b829204f804208981dea468532815802215d8065089c292003813e04e83d601b84fe0a3822504ec276003829204f816e0b1867601b9c7204e82aa0a0a91a9158202096413b04f82927b3800e01b820e7a8813a0a9c576464427700382c619d806e0a4813e0f883ce09d820e46785867d34277720816e01b82aa0a0a91a9159a82080855a7d3416f09d816e0f883ce721420f00382c6a938a76080820e2cc8676001806e0a4813e3ca93fe0668f8614c80221c8429b02d840e7f1429300384fa0dd426f04089821509f65097df227d283d27e6425b11c825e7b5423b72083f671c41f308681f208dc55200b413f00383765ee813e0a5828a086413f0a28b32003836a2fd83760b1a6523688c1204f8a7627da6329428f8626ba98d086c57a00b408f003802e15e85520a9808e356949d063c02e527855101dc0765ad818e5d141fb2ff818a11f41d385c9fa2103a2f5068c1a245a93d5072e2d60fc9f69032c8a2032a0ea01641777fd87361048175064c26e06483ee104a105064e2260f7a17505dc1767fd416707280b5029c0a670441637eba32e103a17d051dd82727840e73e412f5a5975206396c502dde8e7a183de7a5407b12c807a39f83be268923d017c0b601740e32ce8369035df0a7cb83d27da40b76a78df6029c2c27df840e853405f6a7a6ae37d9bfd014c3ee7df404f059887500bc4fa00b806ea1b805100bc06e000825a00b804e00381fa035832a02989e2017865604b96e9017c9e2096804e00381fa5b382de25699966668bd613e890602d402f017802e00397ba02683c613e80860cb8329017c23a038814600b804e00381fa01b825a1b084ca13e985a135849634a805e34ea51231b8c9a5b983ca67b40e300b804e003806e1c4831e0968cda5b3869e65f40bf0ed8ac68cf402f013800e03881622ff825200b803e08d800e00783c600b804e01b84fa6b3a79a46380be2f591f60d98b7a1cf85f2602921e0da4163003806e0588486064805301380520034163038806e13e8971038c1fa003825a132806e5a3829a04a835a2b0843a13e80e1035c06e6678162684405313a81d1013c04e01b8326074404f0bb80d629e81fa0968fb6003802608699ba684804e46888a222f999e67a82661f182faa1880520c082fe957a5f9086c1fa00382920b795b6468821a566429307e80d256740d70bb825a3ed833607e818600384ca0d180c22768292035434707e99ba68488d6013c1fa061800e132806e56a91a203b804e66786aa0649a150cdc00e07e99b267582de56842ef13e800e01b86d200086b25b386565ba42df08884ca06182ee91a8855029d9925b280a665f41fb516944e3a5945e0b78e1a07e42df003806e0589439064c26638d86b696d8c6a18fa72200f8191014e452a188051038d85a60380e10a4c9da27889de567a4fe56c40e35a3812a0d6834e2b080e210e9cd9096d8ba096829238682de62c43271ae96790b7d8c601b83450a4d05e630424767895ce631413f2b0813d06ac1aa003423b01b9679062cd5a06242131308391083c4460034203110800d031d0ce03141c712a800d00ac9ae00a41b7122800d068dca21f9419f1c4809a610418b18b97c103fc0e27369cfa1019cf1038c0e20fd841275640e376083fe75340135ed801276083e673c408310b83be3d740531f18c460bf401b0ee8b4210a84964588086080801a3048052068aa72352808206280e277a9c5203f82dd062cde282984a60b18cbe2f487de09140e30ee820206891eaa9c8ade10a801e125806e03884260d681b5038c082068aa722b791ea0068de208080e2458849601b83ba32f8bd206287de0b1820e06da0de83881c60eb8b8a7ef418b0068bd232f8082378820245883ba062a0de0d7a0e1062c01a2f48cbe02081a2a9c8d4a0148b423048de245884960ee818a0d79cca) (ReplayFast.packedGroup 6 0x5800e56d803a57d4017022801666a89e251680d2091401700180020228016008800e19380d25234017003864e0228016028948e120800e193948e13189e204180c1005c006003864e08889e200980521b4801652386826c780d26b68a5e4c49062419906a8ea88123fe8f320af9aea3cd8a1203ba95e6b180860d0405308f8096024805200586ca1729b1e06d9a41025c026003838e10a8ac22b1831613e8095028c00625c985a03f980e036408b5c38006003803a5ba40530018052003406f01b83ee0f4a255021cf862f389fa43589020c38b3e382406f870840687f406b00180b605983ea0018299012c0062cc83ba0a286629e6808a2ff836a012806a06a806e18880060adaa4e352a3c901bc0060ee828a1988bfe2cc8a7a0da406b00183ba0a283c2198404b00183ba0a2866202180060ee828a1988bfe2cc836a0128806253808a9e686221b4404b2ff8b320da835a254894e03d40430018146104841a71c403f001823500cda3a1f181a5006c00613e9859002c002001c00e0018032002800e1b3801a00f867694480f219e818200380321b3801a01b809a00886c6093a8a2050403f00c800a2ce80260c486ce003801a02697ba012806e0c183a6040400b00386ce00c801a012806e010800a02880ea64f843a34e8d2a2af8ac22b186760a182ae1698532a47803e02ea8ba32e400b0a886ce00c801a127804a01b800a19d848d010c6ce00c801a012806e01083b61278ac601a800a12384768cf406b0a880431b380320a580a100cc00e01286ce0a58536008803230e8c460a3804a1b3919214d806e066806a01080fa045857609c406b995806a571404b00386ce01240bb20284dd012c2ba012406b0098ff627d80b9012c29604f86760ea804a382815a01b810e042404b012801a19d83aa0a5806e41090be1288d4e07d832210d97c222281ee15b9806037404b00686760a5806e01a98020a0804904fc37e04f8676a3987a904fc28e04f40f303c956d04fc06e028813e05b415b12780a1054cbfe09a414b3348ce6058413b0c68021041c65a193810504dc13a97a81368a2413b97a84060f4a22904dc3ee87640f704aa49d03ac13a03a40a3006806e03d814a006806e53a80a261d40fb03e857615ca05503ec0fa82a41272b08439045c12604d40a315d8115002c0a206e800a054854610284d104ec13a0f6987d052c606084410f169806e05e813ea468d5a4c0810e15c81ed04fc13e5f98576119411761c84d20459869050c47a893413f16181fd03dc0ea03d840a04ec14a55a406b01a97f903dc13e260404700b8045036c12a0ea843234b40570e5842e34b4007001805604e80321b3806e0a5828e01ac1da0734007050813a00c86ce07d8d4e00180da41086060d883aa1288a7a10d82962118da206281e698e4057056814204e80321b3800635381f601b80da0a5828e0a786760d8806a0c880f610d856e7378055056c13a1b3806e0a397f9050c14204e80321b3806e056924d05bc29605e41430a3813a00c86ce050815b03686060d885a60ea829e09e843602a818a08b8a51050c06e0a5817a05f9a86157a822102a06504ec0321b380060a5813a050414b0528576150a245052e0aa151a08d04ed162006806e0a3813a53a81161348576619a06d050c6ce0068032052814261c986a134414301b86ce00c814a53a8576050828e06b414353a806e15d801a0509eaa1278e0a7839f41050c1422cb8e4a33c8dee3829c41054d4ea02892ca0f6987a082414b001916200c813904fc13e7d985427e0413f15d855e7d4413b19d829e138411701b83d6102811504dc58646741270fe83ce1619ea5045e22a045828e821411715da1fd043c2a206f81c103dca3a30493de96a40bbaa082c902bca7a16e403700d802d019e4768f24053019805287f841a7c240530fa8051019c1ca87c4063074806210684127b74063190a155015c3aa043400b4db830a53a80560d48009015c05653a936e01880660fc833a86140670ce9ef1018c05601980621b58afe4db82d22d580ae36a80ba64b858e03d9f0a0fb8bea12683827da9f6e01b83a604d9f5103dc056019876203d8ce6056406753a936e04583f2106a1f6019a1f1045d4ea4db9f727c280660fb81c902ecf824168f72401876217e8c2a056405753a936e87f9f7e0b583ea045a2d601b8352019800a8b8876201586d62c181268ba83ba0cea0c286680ae04e8f72052900608180b904ec0ae2d582d664b9e2216383860e7a29604dc5061428ed1049c3ea8b580668b88b061d883ea8b5806e1b582d60cea19a2d580f62e58d7635980ba400862a2ae838678840f71d8908a42590063bc85fa05380f5041d8fe52381865c3403700da0ad022c10602284021039cd9038c02a96b40d713e80a9019d1620e240230038376035802200383c219d82520078d0aa258bfe0198a76133898e038406700380220f08676094803e00780662ff836a2cc821e08640d7008800e0358676))) (q (ReplayFast.packedGroup 5 0x13e8016386800200380520048826099816a02581d6115a936069836e8d08bc62eb82d900cc00e0008006016801638684fa0198012014826629e816a02581d6115a93606980320dba34247c939e0bd40670058e1a13e811a00382e610b811e0998a7a3eb81c6107a52a2b080e2019405b002800200380de03393ba04a84fa0058e1a0718082026400713e800200380062b484e612d92c2023805a10780dd001c4fa0058e1a000800e00184aea48809610b85aa032a8665cb800a026c09a028c076046409b7f484128114097000800e025811a02c81860bc97720958349001c4fa0058e1a000800e01480b216a80922f689f202d80060d285ce0bc86ca1a78061024c05a24680cd023c9fa4b0805a033402f003808e008968e20a883200b80da02481b1023c07e02b806f1e18151019c7be0d288ca23b9b4100bc78609a40270058026000800e00b861600d803e0a2804a02b402f009800200380da011807e02480221e1881620c84da023401f00386b60284003000800e019809a00380d6007800a01b800202f843a0028b4200b856a03d40d75ee800101dc1a201d8e9604b401f02680be13e801e00040bf1ad8015026c0ba0008016003806600980d238d8496026406704a81260d6401f02a8ba6644400300380020d5801e01980be64489f6901839d02fc016000801e019a8ca035800e4588e3631a9de626580be258406700080fa019801503ec00200383ba64484fa0858015007c0020038016007a5b601983ba13e809b64480a9019c6ca019401f0008016026800e0d591ea38280fa00783bea2580d600040fb0008016003835647a8e0a026838e13e8ac202a82ce0d6409b03e86ca034aa5a02640fb1b2955d001c00605240f7001813500dc00600d40f3001821903bc00603f408f001808d019c00601940eb001a3c9017c00601740130018011013c00601340630018061029c006029407b0018079037c00606440db001833d034c00604440cf0018241030c006a3f40bb001967902dc0066a740af0018971028c006108409b001a475025c00605d40930019cf5022c0067244087001980d01fc00619840530018469011c006616403b00182b1009c0061b4400300180160998026003800200e865a3448a661b486b2048819607a815e172807d00ec006005a86e00bc02e0334027001800e008809a02b83c5005c0060038016000802666786566844027196864e6c24017005800e0098eae01140271968009005c006) (ReplayFast.packedGroup 4 0x16001800a000800e02a400300780020028019003c6b6030400b007800200484fa0028002007801205c8021002c026000801e00582660b9800600380a6018800a010802a02a8492936a36a11d8e363728dd230280c608c813205580921a7859a0b880720179efa053973900ac00200784fa0044027000801e1b28011008c00602a401f0058266007802229e803a0018002003802696d80aa00f802a0128d4a1b280e900acc46365803d009c00e005802229e82ea009861618b807a00180aa0ba8026005861602e402700180160078002003807e00a8a4638d8e3a02a867a04e8d229b880760698069007c022000883600580060a2801e009a65603c80a9009c006000803602a4007009800600384fa12f801609287860b6815200ac6ca034402700980060088016000826600a807e20d802d00ac06e00340070008006011801302b812a003808603b8055001c00e004842e0b9800600284fa0058e1a000826629e802a022804200e884a039837a105804e0ec8e3a02883168dc809d00ac00629e8016099800e004842e0b9803213e841e2b08c0e00a97aa96b8e0e2458a8e078401300c8006))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z698:=zu 13 1 [12,15,9] (by decide)
  have Z699:=zu 13 1 [12,15,5] (by decide)
  have Z700:=zu 13 1 [12,15,29] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z705:=zu 13 1 [12,5,29] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z709:=zu 13 1 [15,9,29] (by decide)
  have Z710:=zu 13 1 [15,9,45] (by decide)
  have Z711:=zu 13 1 [15,5,29] (by decide)
  have Z712:=zu 13 1 [15,5,45] (by decide)
  have Z713:=zu 13 1 [15,29,45] (by decide)
  have Z714:=zu 13 1 [9,5,29] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z717:=zu 13 1 [5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z736:=zu 14 0 [12,10,30] (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1046:=zu 20 0 [21,22,52] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1062:=zu 20 0 [28,4,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1257:=zu 24 0 [25,26,8] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1665:=zu 31 1 [29,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1752:=zl 33 0 [32,35,37,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1947:=zu 37 0 [36,39,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1958:=zu 37 0 [39,45,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1997:=zu 38 0 [39,36,34] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2449:=zu 47 0 [45,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2744:=zu 53 0 [52,37,21] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2950:=zu 57 0 [56,59,25] (by decide)
  have Z2953:=zu 57 0 [56,61,25] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3059:=zu 59 0 [58,63,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3160:=zu 61 0 [60,63,53] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3174:=zu 61 0 [63,45,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3216:=zu 62 0 [63,58,54] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3275:=zu 63 0 [61,59,55] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3286:=zl 63 0 [62,61,59,55,31] (by decide)
  have Z3290:=zl 63 0 [61,59,55,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3548:=zb 23 3 (by decide)
  have Z3550:=zb 23 4 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3581:=zb 27 0 (by decide)
  have Z3582:=zb 27 1 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3598:=zb 29 0 (by decide)
  have Z3599:=zb 29 1 (by decide)
  have Z3601:=zb 29 2 (by decide)
  have Z3602:=zb 29 3 (by decide)
  have Z3604:=zb 29 5 (by decide)
  have Z3606:=zb 30 0 (by decide)
  have Z3608:=zb 30 1 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  intro h16 h64 h78 h80 h84 h87 h90 h92 h96 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u79 := (R u96 (R u80 (R u78 (zu 15 1 [14,13,31] (by decide)) 78) 80) 96)
  have u76 := (R u96 (R u80 (R u78 (zu 15 1 [13,11,31] (by decide)) 78) 80) 96)
  have u72 := (R u96 (R u80 (R u78 (zu 15 1 [13,7,31] (by decide)) 78) 80) 96)
  have u112 := (R u96 (R u80 (R u78 (zu 15 1 [13,31,47] (by decide)) 78) 80) 96)
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u32 := (R u96 (m.sepC 31 (by decide)) 96)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s34465 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 33 0 (by decide)),(zp false [6,23,29] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z1109,(R (zp true [7,21,55] [] 0 0 (by decide)) u72 72),Z1109,Z1109⟩,⟨Z1969,(zp true [21,26,59] [] 0 0 (by decide)),Z1969,Z1969⟩,⟨bk113.2.2.2.1.1,(R (zp true [41,47,55] [] 0 0 (by decide)) u112 112),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R Z167 u20 20),(zb 62 3 (by decide)),(zp false [17,20,30] [] 0 0 (by decide)),(R Z167 u20 20)⟩,⟨Z1255,(R (zp true [7,55,59] [] 0 0 (by decide)) u72 72),Z1255,Z1255⟩,⟨Z2081,(R (zp true [22,28,62] [] 0 0 (by decide)) u87 87),Z2081,Z2081⟩,⟨Z2867,(zp false [18,20] [40] 1 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨Z463,(R (zp true [22,38] [16] 1 0 (by decide)) u87 87),(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),Z463⟩,⟨Z1493,(R (zp true [11,35,41] [] 0 0 (by decide)) u76 76),Z1493,Z1493⟩,⟨bk45.1.2.2.2.1,(R (zp true [25,41,59] [] 0 0 (by decide)) u90 90),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3092,(zp false [3,20,24] [] 0 0 (by decide)),Z3092,Z3092⟩⟩,⟨⟨(R u84 Z921 84),(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),(zp false [29,33,51] [] 0 0 (by decide)),(R u84 Z921 84)⟩,⟨Z1768,(R (zp true [14,26,62] [] 0 0 (by decide)) u79 79),Z1768,Z1768⟩,⟨bk49.1.2.2.1.1,(R (zp true [28,47,55] [] 0 0 (by decide)) u112 112),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3375,(zp false [5,20,23] [] 0 0 (by decide)),Z3375,Z3375⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 41 0 (by decide)),(zp false [6,30,57] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z1134,(R (R (zp true [7,25,37] [] 0 0 (by decide)) u72 72) u90 90),Z1134,Z1134⟩,⟨Z1992,(R (zp true [21,35,61] [] 0 0 (by decide)) u126 126),Z1992,Z1992⟩,⟨Z2770,(R (zp true [55,59,61] [] 0 0 (by decide)) u126 126),Z2770,Z2770⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [7,59] [32] 0 1 (by decide)) u72 72),(R (zp false [17,27,33] [] 0 0 (by decide)) u92 92),bk65.2.2.1.1.1⟩,⟨Z1310,(R (R (zp true [11,14,62] [] 0 0 (by decide)) u76 76) u79 79),Z1310,Z1310⟩,⟨Z2178,(R (zp true [22,38,62] [] 0 0 (by decide)) u87 87),Z2178,Z2178⟩,⟨bk49.2.2.2.1.1,(zp false [23,24] [46] 0 1 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R Z587 u16 16),(R (R (zp true [25,47] [16] 1 0 (by decide)) u90 90) u112 112),(zp false [23,24,53] [] 0 0 (by decide)),(R Z587 u16 16)⟩,⟨Z1517,(R (zp true [11,41,55] [] 0 0 (by decide)) u76 76),Z1517,Z1517⟩,⟨bk109.1.2.1.2.2.1,(R (zp true [26,28,61] [] 0 0 (by decide)) u126 126),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R Z3153 u126 126),(zp false [3,24,54] [] 0 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u84 Z1019 84),(R (R (zp true [47,61] [16] 1 0 (by decide)) u112 112) u126 126),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [14,37,62] [] 0 0 (by decide)) u79 79),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.2.2.2.2.2,(R (zp true [35,38,47] [] 0 0 (by decide)) u112 112),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3462,(zp false [5,23,51] [] 0 0 (by decide)),Z3462,Z3462⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 48 4 (by decide)),(zp false [9,20,51] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z1153,(R (R (zp true [7,28,47] [] 0 0 (by decide)) u72 72) u112 112),Z1153,Z1153⟩,⟨Z2032,(zp true [21,41,62] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨Z2809,(zp false [5,23] [40] 1 0 (by decide)),Z2809,Z2809⟩⟩,⟨⟨Z305,(R (R (zp true [11,61] [32] 0 1 (by decide)) u76 76) u126 126),(zp false [17,53,57] [] 0 0 (by decide)),Z305⟩,⟨Z1326,(R (R (R (zp true [11,22,47] [] 0 0 (by decide)) u76 76) u87 87) u112 112),Z1326,Z1326⟩,⟨bk43.2.1.1.2.1.2,(R (zp true [25,26,35] [] 0 0 (by decide)) u90 90),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z2971,(zp false [29,53] [40] 1 0 (by decide)),Z2971,Z2971⟩⟩,⟨⟨(R u78 Z703 78),(R (zp true [26,61] [32] 0 1 (by decide)) u126 126),(zp false [23,39,53] [] 0 0 (by decide)),(R u78 Z703 78)⟩,⟨Z1572,(R (zp true [14,21,26] [] 0 0 (by decide)) u79 79),Z1572,Z1572⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp true [26,41,55] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨(R Z3261 u128 128),(zp false [3,39,57] [] 0 0 (by decide)),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z1045,(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),Z1045,Z1045⟩,⟨Z1870,(R (R (zp true [14,59,61] [] 0 0 (by decide)) u79 79) u126 126),Z1870,Z1870⟩,⟨Z2626,(zp true [35,59,62] [] 0 0 (by decide)),Z2626,Z2626⟩,⟨Z3506,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 57 0 (by decide)),(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),bk65.2.1.2.1.1⟩,⟨Z1172,(R (zp true [7,37,62] [] 0 0 (by decide)) u72 72),Z1172,Z1172⟩,⟨Z2057,(R (R (zp true [22,25,59] [] 0 0 (by decide)) u87 87) u90 90),Z2057,Z2057⟩,⟨Z2841,(zp false [9,20] [40] 1 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨Z363,(R (R (zp true [14,61] [32] 0 1 (by decide)) u79 79) u126 126),(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),Z363⟩,⟨(R Z1410 u92 92),(R (zp true [11,26,35] [] 0 0 (by decide)) u76 76),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2241 107),(R (zp true [25,35,59] [] 0 0 (by decide)) u90 90),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨bk107.2.2.2.1.2.2,(zp false [3,6,23] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R Z748 u16 16),(zp true [35,38] [16] 1 0 (by decide)),(zp false [24,51,57] [] 0 0 (by decide)),(R Z748 u16 16)⟩,⟨(R (R Z1624 u79 79) u87 87),(R (R (R (zp true [14,22,61] [] 0 0 (by decide)) u79 79) u87 87) u126 126),(R (R Z1624 u79 79) u87 87),(R (R Z1624 u79 79) u87 87)⟩,⟨bk113.1.1.1.2.2.1,(zp true [28,35,59] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3319,(zp false [5,9,53] [] 0 0 (by decide)),Z3319,Z3319⟩⟩,⟨⟨Z1093,(R (R (R (zp true [7,14,25] [] 0 0 (by decide)) u72 72) u79 79) u90 90),Z1093,Z1093⟩,⟨bk45.1.1.2.2.1,(R (zp true [21,25,28] [] 0 0 (by decide)) u90 90),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2668,(R (zp true [37,59,61] [] 0 0 (by decide)) u126 126),Z2668,Z2668⟩,⟨Z3574,(zp false [6,17,18] [] 0 0 (by decide)),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 33 4 (by decide)),(R (zp false [6,27,39] [] 0 0 (by decide)) u92 92),bk1.1.1.2.1.2.2⟩,⟨Z1113,(R (R (R (zp true [7,22,25] [] 0 0 (by decide)) u72 72) u87 87) u90 90),Z1113,Z1113⟩,⟨Z1976,(zp true [21,28,38] [] 0 0 (by decide)),Z1976,Z1976⟩,⟨bk113.2.1.2.2.2.1,(zp true [41,55,59] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 63 5 (by decide)),(zp false [17,23,24] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨Z1275,(R (zp true [7,59,62] [] 0 0 (by decide)) u72 72),Z1275,Z1275⟩,⟨(R (R Z2099 u72 72) u112 112),(R (R (zp true [22,35,61] [] 0 0 (by decide)) u87 87) u126 126),(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨Z2873,(zp false [20,23] [46] 0 1 (by decide)),Z2873,Z2873⟩⟩,⟨⟨(R Z484 u14 14),(R (zp true [22,55] [16] 1 0 (by decide)) u87 87),(zp false [20,29,51] [] 0 0 (by decide)),(R Z484 u14 14)⟩,⟨Z1500,(R (R (zp true [11,35,61] [] 0 0 (by decide)) u76 76) u126 126),Z1500,Z1500⟩,⟨bk45.1.2.1.2.1,(R (R (R (zp true [25,47,61] [] 0 0 (by decide)) u90 90) u112 112) u126 126),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨(R Z3102 u92 92),(zp false [3,20,33] [] 0 0 (by decide)),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z954,(R (zp true [38,61] [16] 1 0 (by decide)) u126 126),(zp false [29,39,51] [] 0 0 (by decide)),Z954⟩,⟨Z1774,(R (zp true [14,28,62] [] 0 0 (by decide)) u79 79),Z1774,Z1774⟩,⟨bk49.1.2.2.1.2.1,(zp true [28,55,59] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3395,(zp false [5,20,30] [] 0 0 (by decide)),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z35,(zb 42 0 (by decide)),(zp false [9,17,20] [] 0 0 (by decide)),Z35⟩,⟨Z1140,(R (R (zp true [7,25,55] [] 0 0 (by decide)) u72 72) u90 90),Z1140,Z1140⟩,⟨Z1996,(zp true [21,37,55] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨Z2779,(zp false [3,9] [46] 0 1 (by decide)),Z2779,Z2779⟩⟩,⟨⟨(R Z268 u14 14),(R (zp true [7,62] [32] 0 1 (by decide)) u72 72),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),(R Z268 u14 14)⟩,⟨Z1314,(R (zp true [11,21,35] [] 0 0 (by decide)) u76 76),Z1314,Z1314⟩,⟨Z2201,(R (zp true [22,41,62] [] 0 0 (by decide)) u87 87),Z2201,Z2201⟩,⟨bk113.2.2.2.2.2.1,(zp false [23,29] [46] 0 0 (by decide)),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩,⟨⟨(R Z591 u16 16),(R (zp true [25,59] [32] 0 1 (by decide)) u90 90),(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),(R Z591 u16 16)⟩,⟨Z1526,(R (R (zp true [11,47,55] [] 0 0 (by decide)) u76 76) u112 112),Z1526,Z1526⟩,⟨(R u109 Z2328 109),(zp true [26,35,55] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3173 64),(zp false [3,29,33] [] 0 0 (by decide)),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R u84 Z1027 84),(zp true [55,59] [32] 0 0 (by decide)),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1837,(R (zp true [14,38,62] [] 0 0 (by decide)) u79 79),Z1837,Z1837⟩,⟨bk49.2.1.2.1.1,(zp true [35,38,62] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,⟨Z3467,(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 51 3 (by decide)),(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),bk65.1.2.1.2.2.2⟩,⟨Z1157,(R (zp true [7,28,62] [] 0 0 (by decide)) u72 72),Z1157,Z1157⟩,⟨Z2044,(R (zp true [21,47,62] [] 0 0 (by decide)) u112 112),Z2044,Z2044⟩,⟨Z2818,(zp false [5,29] [46] 0 1 (by decide)),Z2818,Z2818⟩⟩,⟨⟨Z320,(R (zp true [14,21] [32] 0 1 (by decide)) u79 79),(zp false [18,24,29] [] 0 0 (by decide)),Z320⟩,⟨Z1361,(R (R (zp true [11,22,62] [] 0 0 (by decide)) u76 76) u87 87),Z1361,Z1361⟩,⟨bk107.1.2.2.2.1.2,(R (R (zp true [25,26,61] [] 0 0 (by decide)) u90 90) u126 126),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R Z2993 u126 126),(zp false [29,57] [40] 1 0 (by decide)),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(zp true [28,35] [32] 0 1 (by decide)),(R (zp false [24,27,51] [] 0 0 (by decide)) u92 92),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1586,(R (zp true [14,21,41] [] 0 0 (by decide)) u79 79),Z1586,Z1586⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (R (zp true [26,47,61] [] 0 0 (by decide)) u112 112) u126 126),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨(R u64 Z3266 64),(R (zp false [5,6,27] [] 0 0 (by decide)) u92 92),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z1062,(R (R (R (zp true [7,11,25] [] 0 0 (by decide)) u72 72) u76 76) u90 90),Z1062,Z1062⟩,⟨Z1877,(R (zp true [21,22,26] [] 0 0 (by decide)) u87 87),Z1877,Z1877⟩,⟨(R Z2651 u20 20),(R (zp true [37,38,61] [] 0 0 (by decide)) u126 126),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3525,(zp false [5,29,51] [] 0 0 (by decide)),Z3525,Z3525⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 57 4 (by decide)),(zp false [9,29,53] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z1211,(R (zp true [7,38,59] [] 0 0 (by decide)) u72 72),Z1211,Z1211⟩,⟨Z2061,(R (zp true [22,26,38] [] 0 0 (by decide)) u87 87),Z2061,Z2061⟩,⟨(R u64 Z2845 64),(zp false [17,20] [40] 1 0 (by decide)),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z372,(R (zp true [21,47] [16] 1 0 (by decide)) u112 112),(zp false [20,23,39] [] 0 0 (by decide)),Z372⟩,⟨Z1423,(R (zp true [11,26,59] [] 0 0 (by decide)) u76 76),Z1423,Z1423⟩,⟨bk43.2.1.2.2.1.1,(R (zp true [25,37,41] [] 0 0 (by decide)) u90 90),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨bk107.2.2.2.2.2.2,(zp false [3,6,39] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [35,55] [32] 0 1 (by decide)),(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R (R u96 (R Z1673 u92 92) 96) u128 128),(R (R (zp true [14,25,35] [] 0 0 (by decide)) u79 79) u90 90),(R (R u96 (R Z1673 u92 92) 96) u128 128),(R (R u96 (R Z1673 u92 92) 96) u128 128)⟩,⟨bk113.1.1.2.1.2.2,(zp true [28,37,55] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3325,(zp false [5,17,24] [] 0 0 (by decide)),Z3325,Z3325⟩⟩,⟨⟨Z1097,(R (R (zp true [7,14,59] [] 0 0 (by decide)) u72 72) u79 79),Z1097,Z1097⟩,⟨bk109.1.1.2.2.2.2,(R (zp true [21,25,41] [] 0 0 (by decide)) u90 90),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u84 Z2672 84),(R (zp true [38,41,61] [] 0 0 (by decide)) u126 126),(R u84 Z2672 84),(R u84 Z2672 84)⟩,⟨Z3582,(zp false [6,17,39] [] 0 0 (by decide)),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 35 2 (by decide)),(zp false [6,29,33] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z1125,(R (R (R (zp true [7,22,47] [] 0 0 (by decide)) u72 72) u87 87) u112 112),Z1125,Z1125⟩,⟨Z1983,(zp true [21,28,59] [] 0 0 (by decide)),Z1983,Z1983⟩,⟨Z2748,(zp true [41,59,62] [] 0 0 (by decide)),Z2748,Z2748⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (R (zp true [7,25] [16] 1 0 (by decide)) u72 72) u90 90),(zp false [17,23,39] [] 0 0 (by decide)),bk65.2.2.1.2.1.2⟩,⟨Z1293,(R (R (zp true [11,14,28] [] 0 0 (by decide)) u76 76) u79 79),Z1293,Z1293⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp true [22,37,55] [] 0 0 (by decide)) u87 87),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2882,(zp false [20,29] [46] 0 1 (by decide)),Z2882,Z2882⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [22,61] [32] 0 1 (by decide)) u87 87) u126 126),(zp false [20,30,53] [] 0 0 (by decide)),bk43.1.1.1.1.1⟩,⟨Z1506,(R (zp true [11,37,55] [] 0 0 (by decide)) u76 76),Z1506,Z1506⟩,⟨bk109.1.2.2.2.1,(R (zp true [25,55,62] [] 0 0 (by decide)) u90 90),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨bk45.2.2.2.2.1.1,(zp false [3,23,30] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R Z960 u20 20),(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),(zp false [29,51,53] [] 0 0 (by decide)),(R Z960 u20 20)⟩,⟨Z1780,(R (zp true [14,35,59] [] 0 0 (by decide)) u79 79),Z1780,Z1780⟩,⟨bk113.1.2.2.1.1,(zp true [28,59,62] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3417,(zp false [5,20,54] [] 0 0 (by decide)),Z3417,Z3417⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 47 0 (by decide)),(zp false [9,17,29] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z1144,(R (zp true [7,26,28] [] 0 0 (by decide)) u72 72),Z1144,Z1144⟩,⟨Z2018,(zp true [21,38,41] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨(R Z2784 u126 126),(zp false [3,29] [46] 0 1 (by decide)),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z273 u14 14),(R (zp true [11,28] [16] 1 0 (by decide)) u76 76),(zp false [17,29,51] [] 0 0 (by decide)),(R Z273 u14 14)⟩,⟨Z1318,(R (zp true [11,21,55] [] 0 0 (by decide)) u76 76),Z1318,Z1318⟩,⟨Z2205,(R (R (zp true [22,47,62] [] 0 0 (by decide)) u87 87) u112 112),Z2205,Z2205⟩,⟨Z2946,(zp false [24,29] [40] 1 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [25,62] [32] 0 1 (by decide)) u90 90),(zp false [23,29,33] [] 0 0 (by decide)),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1541 u32 32),(R (zp true [11,55,59] [] 0 0 (by decide)) u76 76),(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨bk45.2.2.1.1.2.2,(zp true [26,37,55] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3211,(zp false [3,29,54] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨(R (R u84 Z1036 84) u92 92),(R (zp true [55,61] [32] 0 0 (by decide)) u126 126),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1853,(R (zp true [14,41,62] [] 0 0 (by decide)) u79 79),Z1853,Z1853⟩,⟨bk113.2.1.2.2.1,(R (zp true [35,47,55] [] 0 0 (by decide)) u112 112),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3493,(zp false [5,24,53] [] 0 0 (by decide)),Z3493,Z3493⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 53 1 (by decide)),(zp false [9,23,51] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z1161,(R (R (zp true [7,35,47] [] 0 0 (by decide)) u72 72) u112 112),Z1161,Z1161⟩,⟨Z2049,(R (zp true [21,59,61] [] 0 0 (by decide)) u126 126),Z2049,Z2049⟩,⟨Z2830,(zp false [5,53] [46] 0 1 (by decide)),Z2830,Z2830⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (zp true [14,35] [32] 0 1 (by decide)) u79 79),(zp false [18,29,33] [] 0 0 (by decide)),(R (R Z349 u72 72) u87 87)⟩,⟨Z1385,(R (R (zp true [11,25,37] [] 0 0 (by decide)) u76 76) u90 90),Z1385,Z1385⟩,⟨bk107.1.2.2.1.2.2,(R (zp true [25,28,55] [] 0 0 (by decide)) u90 90),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R (R Z2997 u90 90) u126 126),(zp false [3,5,9] [] 0 0 (by decide)),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u78 Z714 78),(zp true [28,55] [16] 1 0 (by decide)),(zp false [24,29,54] [] 0 0 (by decide)),(R u78 Z714 78)⟩,⟨Z1590,(R (R (zp true [14,21,61] [] 0 0 (by decide)) u79 79) u126 126),Z1590,Z1590⟩,⟨bk49.1.1.1.2.1,(zp true [26,55,62] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨(R u64 Z3272 64),(zp false [5,9,17] [] 0 0 (by decide)),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z1067,(R (R (zp true [7,11,38] [] 0 0 (by decide)) u72 72) u76 76),Z1067,Z1067⟩,⟨Z1882,(R (zp true [21,22,38] [] 0 0 (by decide)) u87 87),Z1882,Z1882⟩,⟨Z2659,(zp true [37,41,62] [] 0 0 (by decide)),Z2659,Z2659⟩,⟨Z3547,(zp false [5,30,53] [] 0 0 (by decide)),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z141,(zb 59 4 (by decide)),(zp false [9,51,53] [] 0 0 (by decide)),Z141⟩,⟨(R Z1224 u20 20),(R (zp true [7,41,55] [] 0 0 (by decide)) u72 72),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2065,(R (R (zp true [22,26,61] [] 0 0 (by decide)) u87 87) u126 126),Z2065,Z2065⟩,⟨(R u64 Z2849 64),(zp false [17,24] [40] 1 0 (by decide)),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z379 u16 16),(zp true [21,59] [32] 0 1 (by decide)),(zp false [20,24,33] [] 0 0 (by decide)),(R Z379 u16 16)⟩,⟨(R (R Z1438 u20 20) u32 32),(R (zp true [11,28,38] [] 0 0 (by decide)) u76 76),(R (R Z1438 u20 20) u32 32),(R (R Z1438 u20 20) u32 32)⟩,⟨bk43.2.1.2.2.1.2,(R (R (zp true [25,37,61] [] 0 0 (by decide)) u90 90) u126 126),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3052,(zp false [3,9,29] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [35,62] [32] 0 1 (by decide)),(R (zp false [27,33,53] [] 0 0 (by decide)) u92 92),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [14,25,55] [] 0 0 (by decide)) u79 79) u90 90),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.2.2.2.2,(zp true [28,38,55] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3339,(zp false [5,17,39] [] 0 0 (by decide)),Z3339,Z3339⟩⟩,⟨⟨Z1101,(R (R (zp true [7,21,25] [] 0 0 (by decide)) u72 72) u90 90),Z1101,Z1101⟩,⟨Z1947,(R (R (zp true [21,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1947,Z1947⟩,⟨Z2681,(R (R (zp true [38,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z2681,Z2681⟩,⟨Z3599,(zp false [6,18,39] [] 0 0 (by decide)),Z3599,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 38 2 (by decide)),(zp false [6,29,54] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z1130,(R (R (zp true [7,22,62] [] 0 0 (by decide)) u72 72) u87 87),Z1130,Z1130⟩,⟨Z1988,(zp true [21,35,41] [] 0 0 (by decide)),Z1988,Z1988⟩,⟨Z2756,(R (zp true [47,55,62] [] 0 0 (by decide)) u112 112),Z2756,Z2756⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (zp true [7,38] [32] 0 1 (by decide)) u72 72),(zp false [17,24,29] [] 0 0 (by decide)),bk65.2.2.1.2.2.1⟩,⟨(R Z1305 u90 90),(R (R (R (zp true [11,14,47] [] 0 0 (by decide)) u76 76) u79 79) u112 112),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2155,(R (R (zp true [22,38,47] [] 0 0 (by decide)) u87 87) u112 112),Z2155,Z2155⟩,⟨(R Z2890 u128 128),(zp false [20,51] [40] 1 0 (by decide)),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [25,28] [16] 1 0 (by decide)) u90 90),(zp false [23,24,29] [] 0 0 (by decide)),bk107.1.1.1.2.2.2⟩,⟨Z1513,(R (zp true [11,38,59] [] 0 0 (by decide)) u76 76),Z1513,Z1513⟩,⟨bk109.2.1.1.2.2.2,(zp true [26,28,35] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨bk109.2.2.2.2.2.1,(zp false [3,24,33] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z982,(R (zp true [47,55] [16] 1 0 (by decide)) u112 112),(zp false [29,53,57] [] 0 0 (by decide)),Z982⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [14,37,47] [] 0 0 (by decide)) u79 79) u112 112),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.2.2.2.1,(zp true [35,37,55] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3434,(zp false [5,23,29] [] 0 0 (by decide)),Z3434,Z3434⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(m.conC 10 (by decide)),(zp false [9,20,24] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z1149,(R (zp true [7,26,59] [] 0 0 (by decide)) u72 72),Z1149,Z1149⟩,⟨Z2025,(R (zp true [21,41,47] [] 0 0 (by decide)) u112 112),Z2025,Z2025⟩,⟨Z2795,(zp false [5,17] [40] 1 0 (by decide)),Z2795,Z2795⟩⟩,⟨⟨(R u78 Z291 78),(R (R (zp true [11,47] [32] 0 1 (by decide)) u76 76) u112 112),(zp false [17,30,53] [] 0 0 (by decide)),(R u78 Z291 78)⟩,⟨Z1322,(R (R (R (zp true [11,22,25] [] 0 0 (by decide)) u76 76) u87 87) u90 90),Z1322,Z1322⟩,⟨bk43.1.2.2.2.1.1,(R (R (zp true [22,59,61] [] 0 0 (by decide)) u87 87) u126 126),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z2959,(zp false [29,30] [40] 1 0 (by decide)),Z2959,Z2959⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(zp true [26,55] [16] 1 0 (by decide)),(zp false [23,29,54] [] 0 0 (by decide)),(R u80 (R u78 Z698 78) 80)⟩,⟨(R u96 Z1547 96),(R (zp true [11,59,62] [] 0 0 (by decide)) u76 76),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨bk109.2.1.2.2.1,(zp true [26,38,55] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3252,(zp false [3,33,54] [] 0 0 (by decide)),Z3252,Z3252⟩⟩,⟨⟨(R (R u84 Z1040 84) u92 92),(R (zp true [59,61] [32] 0 1 (by decide)) u126 126),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1862,(R (R (zp true [14,47,62] [] 0 0 (by decide)) u79 79) u112 112),Z1862,Z1862⟩,⟨bk113.2.1.1.2.1,(zp true [35,55,59] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3500,(R (zp false [5,27,33] [] 0 0 (by decide)) u92 92),Z3500,Z3500⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 54 0 (by decide)),(zp false [9,24,29] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1165,(R (zp true [7,37,38] [] 0 0 (by decide)) u72 72),Z1165,Z1165⟩,⟨Z2053,(R (R (zp true [22,25,28] [] 0 0 (by decide)) u87 87) u90 90),Z2053,Z2053⟩,⟨(R Z2837 u87 87),(zp false [6,29] [46] 0 1 (by decide)),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z356,(R (R (zp true [14,47] [32] 0 1 (by decide)) u79 79) u112 112),(zp false [18,29,54] [] 0 0 (by decide)),Z356⟩,⟨Z1404,(R (R (zp true [11,25,59] [] 0 0 (by decide)) u76 76) u90 90),Z1404,Z1404⟩,⟨bk107.2.1.1.1.2.1,(R (zp true [25,35,37] [] 0 0 (by decide)) u90 90),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u78 Z722 78),(R (zp true [28,61] [16] 1 0 (by decide)) u126 126),(zp false [24,33,53] [] 0 0 (by decide)),(R u78 Z722 78)⟩,⟨(R u96 Z1599 96),(R (R (zp true [14,22,28] [] 0 0 (by decide)) u79 79) u87 87),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨bk49.1.1.2.1.1,(zp true [28,35,38] [] 0 0 (by decide)),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩,⟨(R u64 Z3281 64),(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨Z1088,(R (R (R (zp true [7,11,61] [] 0 0 (by decide)) u72 72) u76 76) u126 126),Z1088,Z1088⟩,⟨Z1887,(R (zp true [21,22,59] [] 0 0 (by decide)) u87 87),Z1887,Z1887⟩,⟨(R u84 Z2664 84),(R (zp true [37,47,62] [] 0 0 (by decide)) u112 112),(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3555,(zp false [5,53,57] [] 0 0 (by decide)),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(m.conC 7 (by decide)),(zp false [17,20,23] [] 0 0 (by decide)),(R Z162 u20 20)⟩,⟨(R u84 Z1240 84),(R (R (zp true [7,47,55] [] 0 0 (by decide)) u72 72) u112 112),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2069,(R (R (zp true [22,28,47] [] 0 0 (by decide)) u87 87) u112 112),Z2069,Z2069⟩,⟨(R u64 Z2855 64),(zp false [17,29] [40] 1 0 (by decide)),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [22,25] [32] 0 1 (by decide)) u87 87) u90 90),(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),bk65.2.2.2.2.1.2⟩,⟨Z1471,(R (zp true [11,28,59] [] 0 0 (by decide)) u76 76),Z1471,Z1471⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp true [25,38,61] [] 0 0 (by decide)) u90 90) u126 126),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3067,(zp false [3,17,39] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨(R Z904 u20 20),(zp true [37,59] [32] 0 1 (by decide)),(zp false [29,30,51] [] 0 0 (by decide)),(R Z904 u20 20)⟩,⟨Z1752,(R (zp true [14,26,28] [] 0 0 (by decide)) u79 79),Z1752,Z1752⟩,⟨bk113.1.1.1.1.1,(R (zp true [28,41,47] [] 0 0 (by decide)) u112 112),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3357,(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),Z3357,Z3357⟩⟩,⟨⟨Z1105,(R (zp true [7,21,37] [] 0 0 (by decide)) u72 72),Z1105,Z1105⟩,⟨Z1959,(zp true [21,26,37] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨bk113.2.2.1.2.1,(zp true [38,55,62] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,⟨Z3606,(zp false [6,20,39] [] 0 0 (by decide)),Z3606,Z3606⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 33 1 (by decide)),(zp false [6,24,29] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨Z1110,(R (zp true [7,21,59] [] 0 0 (by decide)) u72 72),Z1110,Z1110⟩,⟨Z1972,(R (zp true [21,26,61] [] 0 0 (by decide)) u126 126),Z1972,Z1972⟩,⟨bk113.2.2.1.2.2.2,(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u84 Z177 84),(zb 62 4 (by decide)),(zp false [17,20,39] [] 0 0 (by decide)),(R u84 Z177 84)⟩,⟨Z1257,(R (R (zp true [7,55,61] [] 0 0 (by decide)) u72 72) u126 126),Z1257,Z1257⟩,⟨Z2087,(R (zp true [22,35,38] [] 0 0 (by decide)) u87 87),Z2087,Z2087⟩,⟨Z2869,(zp false [18,29] [40] 1 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨Z469,(R (zp true [22,38] [32] 0 1 (by decide)) u87 87),(zp false [20,29,30] [] 0 0 (by decide)),Z469⟩,⟨Z1497,(R (R (zp true [11,35,47] [] 0 0 (by decide)) u76 76) u112 112),Z1497,Z1497⟩,⟨bk45.2.1.1.1.1,(R (R (zp true [25,41,61] [] 0 0 (by decide)) u90 90) u126 126),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨(R Z3099 u128 128),(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u84 Z922 84),(zp true [38,55] [32] 0 1 (by decide)),(zp false [29,33,53] [] 0 0 (by decide)),(R u84 Z922 84)⟩,⟨Z1769,(R (R (zp true [14,28,47] [] 0 0 (by decide)) u79 79) u112 112),Z1769,Z1769⟩,⟨bk49.1.2.1.2.2.1,(R (zp true [28,47,59] [] 0 0 (by decide)) u112 112),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3378,(zp false [5,20,24] [] 0 0 (by decide)),Z3378,Z3378⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 41 1 (by decide)),(zp false [6,39,53] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z1137,(R (R (zp true [7,25,38] [] 0 0 (by decide)) u72 72) u90 90),Z1137,Z1137⟩,⟨Z1993,(zp true [21,35,62] [] 0 0 (by decide)),Z1993,Z1993⟩,⟨Z2772,(zp true [55,59,62] [] 0 0 (by decide)),Z2772,Z2772⟩⟩,⟨⟨Z247,(R (R (zp true [7,61] [16] 1 0 (by decide)) u72 72) u126 126),(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),Z247⟩,⟨Z1311,(R (R (zp true [11,21,25] [] 0 0 (by decide)) u76 76) u90 90),Z1311,Z1311⟩,⟨Z2195,(R (R (zp true [22,41,47] [] 0 0 (by decide)) u87 87) u112 112),Z2195,Z2195⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R Z588 u16 16),(R (R (zp true [25,47] [32] 0 1 (by decide)) u90 90) u112 112),(zp false [23,24,57] [] 0 0 (by decide)),(R Z588 u16 16)⟩,⟨Z1518,(R (zp true [11,41,59] [] 0 0 (by decide)) u76 76),Z1518,Z1518⟩,⟨bk109.1.2.1.2.1,(zp true [26,28,62] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨(R u64 Z3160 64),(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),(R u64 Z3160 64),(R u64 Z3160 64)⟩⟩,⟨⟨(R u84 Z1021 84),(R (R (zp true [47,61] [32] 0 1 (by decide)) u112 112) u126 126),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp true [14,38,47] [] 0 0 (by decide)) u79 79) u112 112),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.2.1.2.1,(zp true [35,38,55] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3463,(zp false [5,23,53] [] 0 0 (by decide)),Z3463,Z3463⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 51 0 (by decide)),(zp false [9,20,53] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z1154,(R (zp true [7,28,55] [] 0 0 (by decide)) u72 72),Z1154,Z1154⟩,⟨Z2038,(R (zp true [21,47,55] [] 0 0 (by decide)) u112 112),Z2038,Z2038⟩,⟨Z2810,(zp false [5,23] [46] 0 1 (by decide)),Z2810,Z2810⟩⟩,⟨⟨Z308,(R (zp true [11,62] [16] 1 0 (by decide)) u76 76),(R (zp false [18,20,27] [] 0 0 (by decide)) u92 92),Z308⟩,⟨Z1327,(R (R (zp true [11,22,55] [] 0 0 (by decide)) u76 76) u87 87),Z1327,Z1327⟩,⟨(R u43 Z2225 43),(R (zp true [25,26,37] [] 0 0 (by decide)) u90 90),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2972,(zp false [29,53] [46] 0 1 (by decide)),Z2972,Z2972⟩⟩,⟨⟨(R u78 Z705 78),(zp true [26,62] [16] 1 0 (by decide)),(zp false [23,51,57] [] 0 0 (by decide)),(R u78 Z705 78)⟩,⟨Z1583,(R (zp true [14,21,35] [] 0 0 (by decide)) u79 79),Z1583,Z1583⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp true [26,41,61] [] 0 0 (by decide)) u126 126),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨(R Z3262 u128 128),(zp false [5,6,17] [] 0 0 (by decide)),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z1046,(R (R (R (zp true [7,11,14] [] 0 0 (by decide)) u72 72) u76 76) u79 79),Z1046,Z1046⟩,⟨Z1874,(R (zp true [14,59,62] [] 0 0 (by decide)) u79 79),Z1874,Z1874⟩,⟨Z2628,(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),Z2628,Z2628⟩,⟨Z3517,(zp false [5,29,30] [] 0 0 (by decide)),Z3517,Z3517⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 57 1 (by decide)),(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),bk65.2.1.2.1.2.1⟩,⟨Z1201,(R (zp true [7,38,41] [] 0 0 (by decide)) u72 72),Z1201,Z1201⟩,⟨Z2058,(R (R (R (zp true [22,25,61] [] 0 0 (by decide)) u87 87) u90 90) u126 126),Z2058,Z2058⟩,⟨(R u64 Z2842 64),(zp false [9,29] [40] 1 0 (by decide)),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z365,(R (zp true [14,62] [16] 1 0 (by decide)) u79 79),(zp false [20,23,29] [] 0 0 (by decide)),Z365⟩,⟨(R Z1411 u92 92),(R (zp true [11,26,38] [] 0 0 (by decide)) u76 76),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2242,(R (R (zp true [25,35,61] [] 0 0 (by decide)) u90 90) u126 126),Z2242,Z2242⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [3,6,27] [] 0 0 (by decide)) u92 92),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R Z749 u16 16),(zp true [35,38] [32] 0 1 (by decide)),(zp false [24,53,57] [] 0 0 (by decide)),(R Z749 u16 16)⟩,⟨(R u96 (R u80 Z1654 80) 96),(R (R (zp true [14,22,62] [] 0 0 (by decide)) u79 79) u87 87),(R u96 (R u80 Z1654 80) 96),(R u96 (R u80 Z1654 80) 96)⟩,⟨bk113.1.1.1.2.2.2,(R (zp true [28,35,61] [] 0 0 (by decide)) u126 126),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3320,(zp false [5,9,57] [] 0 0 (by decide)),Z3320,Z3320⟩⟩,⟨⟨(R Z1094 u87 87),(R (R (zp true [7,14,41] [] 0 0 (by decide)) u72 72) u79 79),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨bk109.1.1.2.1.1,(R (zp true [21,25,35] [] 0 0 (by decide)) u90 90),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u84 Z2669 84),(zp true [37,59,62] [] 0 0 (by decide)),(R u84 Z2669 84),(R u84 Z2669 84)⟩,⟨Z3575,(zp false [6,17,20] [] 0 0 (by decide)),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 33 5 (by decide)),(R (zp false [6,27,53] [] 0 0 (by decide)) u92 92),(R u1 Z18 1)⟩,⟨Z1114,(R (R (zp true [7,22,26] [] 0 0 (by decide)) u72 72) u87 87),Z1114,Z1114⟩,⟨Z1979,(zp true [21,28,41] [] 0 0 (by decide)),Z1979,Z1979⟩,⟨Z2731,(R (zp true [41,55,61] [] 0 0 (by decide)) u126 126),Z2731,Z2731⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (R (zp true [7,11] [32] 0 1 (by decide)) u72 72) u76 76),(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),bk1.2.2.1.1.2.2⟩,⟨Z1276,(R (R (zp true [7,61,62] [] 0 0 (by decide)) u72 72) u126 126),Z1276,Z1276⟩,⟨(R (R Z2100 u72 72) u112 112),(R (zp true [22,35,62] [] 0 0 (by decide)) u87 87),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨Z2876,(zp false [20,24] [40] 1 0 (by decide)),Z2876,Z2876⟩⟩,⟨⟨(R u78 Z492 78),(R (zp true [22,55] [32] 0 1 (by decide)) u87 87),(zp false [20,29,53] [] 0 0 (by decide)),(R u78 Z492 78)⟩,⟨Z1503,(R (zp true [11,35,62] [] 0 0 (by decide)) u76 76),Z1503,Z1503⟩,⟨bk45.2.1.1.2.2.2,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u90 90) u112 112),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨(R (R Z3103 u92 92) u128 128),(zp false [3,20,39] [] 0 0 (by decide)),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z957 u20 20),(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),(zp false [29,39,53] [] 0 0 (by decide)),(R Z957 u20 20)⟩,⟨Z1775,(R (zp true [14,35,37] [] 0 0 (by decide)) u79 79),Z1775,Z1775⟩,⟨bk49.1.2.2.2.2.2,(R (zp true [28,55,61] [] 0 0 (by decide)) u126 126),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3399,(zp false [5,20,33] [] 0 0 (by decide)),Z3399,Z3399⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 42 2 (by decide)),(zp false [9,17,23] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨Z1141,(R (R (zp true [7,25,59] [] 0 0 (by decide)) u72 72) u90 90),Z1141,Z1141⟩,⟨Z1997,(zp true [21,37,59] [] 0 0 (by decide)),Z1997,Z1997⟩,⟨(R Z2781 u126 126),(zp false [3,20] [40] 1 0 (by decide)),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R Z269 u14 14),(R (zp true [11,21] [16] 1 0 (by decide)) u76 76),(zp false [17,29,30] [] 0 0 (by decide)),(R Z269 u14 14)⟩,⟨Z1315,(R (zp true [11,21,38] [] 0 0 (by decide)) u76 76),Z1315,Z1315⟩,⟨Z2202,(R (R (zp true [22,47,55] [] 0 0 (by decide)) u87 87) u112 112),Z2202,Z2202⟩,⟨bk113.2.2.2.2.1.2,(zp false [23,29] [46] 0 1 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z618,(R (R (zp true [25,61] [16] 1 0 (by decide)) u90 90) u126 126),(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),Z618⟩,⟨Z1528,(R (R (zp true [11,47,59] [] 0 0 (by decide)) u76 76) u112 112),Z1528,Z1528⟩,⟨Z2329,(R (zp true [26,35,61] [] 0 0 (by decide)) u126 126),Z2329,Z2329⟩,⟨(R u64 Z3174 64),(zp false [3,29,39] [] 0 0 (by decide)),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u84 Z1028 84),(zp true [55,59] [32] 0 1 (by decide)),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1840,(R (R (zp true [14,41,47] [] 0 0 (by decide)) u79 79) u112 112),Z1840,Z1840⟩,⟨bk49.2.1.1.2.2.2,(zp true [35,41,59] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3488,(zp false [5,24,29] [] 0 0 (by decide)),Z3488,Z3488⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 51 4 (by decide)),(zp false [9,23,29] [] 0 0 (by decide)),bk65.1.2.2.1.1⟩,⟨Z1158,(R (zp true [7,35,37] [] 0 0 (by decide)) u72 72),Z1158,Z1158⟩,⟨Z2046,(zp true [21,55,59] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨Z2819,(zp false [5,30] [40] 1 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨Z323,(R (R (zp true [14,25] [16] 1 0 (by decide)) u79 79) u90 90),(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),Z323⟩,⟨Z1362,(R (R (zp true [11,25,26] [] 0 0 (by decide)) u76 76) u90 90),Z1362,Z1362⟩,⟨bk107.2.1.1.1.1,(R (zp true [25,28,35] [] 0 0 (by decide)) u90 90),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R (R Z2994 u90 90) u126 126),(zp false [29,57] [46] 0 1 (by decide)),(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(zp true [28,37] [32] 0 1 (by decide)),(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1587,(R (R (zp true [14,21,47] [] 0 0 (by decide)) u79 79) u112 112),Z1587,Z1587⟩,⟨(R u64 Z2449 64),(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨(R u64 Z3267 64),(zp false [5,6,29] [] 0 0 (by decide)),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z1063,(R (R (zp true [7,11,28] [] 0 0 (by decide)) u72 72) u76 76),Z1063,Z1063⟩,⟨Z1879,(R (zp true [21,22,28] [] 0 0 (by decide)) u87 87),Z1879,Z1879⟩,⟨(R Z2652 u20 20),(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3540,(zp false [5,29,53] [] 0 0 (by decide)),Z3540,Z3540⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(m.conC 2 (by decide)),(zp false [9,29,54] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z1217,(R (R (zp true [7,38,61] [] 0 0 (by decide)) u72 72) u126 126),Z1217,Z1217⟩,⟨Z2062,(R (zp true [22,26,41] [] 0 0 (by decide)) u87 87),Z2062,Z2062⟩,⟨Z2846,(zp false [17,20] [46] 0 1 (by decide)),Z2846,Z2846⟩⟩,⟨⟨(R Z375 u16 16),(R (zp true [21,47] [32] 0 1 (by decide)) u112 112),(zp false [20,23,53] [] 0 0 (by decide)),(R Z375 u16 16)⟩,⟨Z1429,(R (R (zp true [11,26,61] [] 0 0 (by decide)) u76 76) u126 126),Z1429,Z1429⟩,⟨bk43.2.1.2.1.1,(R (R (zp true [25,37,47] [] 0 0 (by decide)) u90 90) u112 112),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨bk107.2.2.2.2.2.1,(zp false [3,9,20] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [35,61] [16] 1 0 (by decide)) u126 126),(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [14,25,38] [] 0 0 (by decide)) u79 79) u90 90),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.2.2.1,(zp true [28,37,59] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3326,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),Z3326,Z3326⟩⟩,⟨⟨Z1098,(R (R (R (zp true [7,14,61] [] 0 0 (by decide)) u72 72) u79 79) u126 126),Z1098,Z1098⟩,⟨bk109.1.1.2.2.2.1,(R (R (zp true [21,25,47] [] 0 0 (by decide)) u90 90) u112 112),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u84 Z2673 84),(zp true [38,41,62] [] 0 0 (by decide)),(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3585,(zp false [6,17,53] [] 0 0 (by decide)),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 37 1 (by decide)),(zp false [6,29,39] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z1126,(R (R (zp true [7,22,55] [] 0 0 (by decide)) u72 72) u87 87),Z1126,Z1126⟩,⟨Z1984,(R (zp true [21,28,61] [] 0 0 (by decide)) u126 126),Z1984,Z1984⟩,⟨Z2749,(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),Z2749,Z2749⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (zp true [7,28] [16] 1 0 (by decide)) u72 72),(zp false [17,23,53] [] 0 0 (by decide)),bk65.2.2.1.1.2.1⟩,⟨(R Z1301 u90 90),(R (R (zp true [11,14,35] [] 0 0 (by decide)) u76 76) u79 79),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (zp true [22,37,61] [] 0 0 (by decide)) u87 87) u126 126),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2885,(zp false [20,30] [40] 1 0 (by decide)),Z2885,Z2885⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [22,62] [16] 1 0 (by decide)) u87 87),(zp false [20,39,53] [] 0 0 (by decide)),bk43.1.1.1.1.2.2⟩,⟨Z1507,(R (R (zp true [11,37,61] [] 0 0 (by decide)) u76 76) u126 126),Z1507,Z1507⟩,⟨bk109.2.1.1.1.1,(R (R (zp true [25,59,61] [] 0 0 (by decide)) u90 90) u126 126),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨bk45.2.2.2.1.1,(zp false [3,23,39] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨Z962,(zp true [41,62] [16] 1 0 (by decide)),(zp false [29,51,54] [] 0 0 (by decide)),Z962⟩,⟨Z1781,(R (R (zp true [14,35,61] [] 0 0 (by decide)) u79 79) u126 126),Z1781,Z1781⟩,⟨bk113.1.2.2.1.2.1,(R (zp true [28,61,62] [] 0 0 (by decide)) u126 126),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3418,(zp false [5,20,57] [] 0 0 (by decide)),Z3418,Z3418⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 47 1 (by decide)),(zp false [9,17,53] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨Z1145,(R (zp true [7,26,41] [] 0 0 (by decide)) u72 72),Z1145,Z1145⟩,⟨Z2020,(R (zp true [21,38,47] [] 0 0 (by decide)) u112 112),Z2020,Z2020⟩,⟨(R Z2785 u126 126),(zp false [3,39] [40] 1 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u78 Z281 78),(R (zp true [11,28] [32] 0 1 (by decide)) u76 76),(zp false [17,29,53] [] 0 0 (by decide)),(R u78 Z281 78)⟩,⟨Z1319,(R (zp true [11,21,59] [] 0 0 (by decide)) u76 76),Z1319,Z1319⟩,⟨Z2206,(R (zp true [22,55,59] [] 0 0 (by decide)) u87 87),Z2206,Z2206⟩,⟨Z2950,(zp false [24,53] [46] 0 1 (by decide)),Z2950,Z2950⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [26,41] [32] 0 1 (by decide)),(zp false [23,29,39] [] 0 0 (by decide)),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1542 u14 14) u32 32),(R (R (zp true [11,55,61] [] 0 0 (by decide)) u76 76) u126 126),(R (R Z1542 u14 14) u32 32),(R (R Z1542 u14 14) u32 32)⟩,⟨bk45.2.1.2.2.1,(R (zp true [26,37,61] [] 0 0 (by decide)) u126 126),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨(R u64 Z3216 64),(zp false [3,29,57] [] 0 0 (by decide)),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R (R u84 Z1037 84) u92 92),(R (zp true [55,61] [32] 0 1 (by decide)) u126 126),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1856,(R (R (zp true [14,47,55] [] 0 0 (by decide)) u79 79) u112 112),Z1856,Z1856⟩,⟨bk113.2.1.2.1.2.1,(R (zp true [35,47,59] [] 0 0 (by decide)) u112 112),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3495,(zp false [5,24,57] [] 0 0 (by decide)),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,(zb 53 2 (by decide)),(zp false [9,23,53] [] 0 0 (by decide)),Z88⟩,⟨Z1162,(R (zp true [7,35,55] [] 0 0 (by decide)) u72 72),Z1162,Z1162⟩,⟨Z2050,(zp true [21,59,62] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨Z2834,(zp false [6,20] [40] 1 0 (by decide)),Z2834,Z2834⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),(R (zp true [14,38] [32] 0 1 (by decide)) u79 79),(zp false [18,29,39] [] 0 0 (by decide)),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1397,(R (R (zp true [11,25,41] [] 0 0 (by decide)) u76 76) u90 90),Z1397,Z1397⟩,⟨bk107.1.2.2.1.1,(R (zp true [25,28,59] [] 0 0 (by decide)) u90 90),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R (R Z2998 u90 90) u126 126),(zp false [3,5,20] [] 0 0 (by decide)),(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨(R u78 Z715 78),(zp true [28,55] [32] 0 1 (by decide)),(zp false [24,29,57] [] 0 0 (by decide)),(R u78 Z715 78)⟩,⟨Z1591,(R (zp true [14,21,62] [] 0 0 (by decide)) u79 79),Z1591,Z1591⟩,⟨bk49.1.1.1.2.2.1,(R (zp true [26,59,61] [] 0 0 (by decide)) u126 126),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨(R u64 Z3275 64),(zp false [5,9,20] [] 0 0 (by decide)),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨Z1068,(R (R (zp true [7,11,41] [] 0 0 (by decide)) u72 72) u76 76),Z1068,Z1068⟩,⟨Z1884,(R (zp true [21,22,41] [] 0 0 (by decide)) u87 87),Z1884,Z1884⟩,⟨(R u84 Z2661 84),(R (zp true [37,47,55] [] 0 0 (by decide)) u112 112),(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3548,(zp false [5,39,53] [] 0 0 (by decide)),Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z146,(m.conC 0 (by decide)),(zp false [9,53,57] [] 0 0 (by decide)),Z146⟩,⟨(R (R Z1226 u20 20) u32 32),(R (zp true [7,41,59] [] 0 0 (by decide)) u72 72),(R (R Z1226 u20 20) u32 32),(R (R Z1226 u20 20) u32 32)⟩,⟨Z2066,(R (zp true [22,26,62] [] 0 0 (by decide)) u87 87),Z2066,Z2066⟩,⟨(R u64 Z2851 64),(zp false [17,24] [46] 0 1 (by decide)),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z406,(R (zp true [21,61] [16] 1 0 (by decide)) u126 126),(zp false [20,24,51] [] 0 0 (by decide)),Z406⟩,⟨Z1466,(R (zp true [11,28,41] [] 0 0 (by decide)) u76 76),Z1466,Z1466⟩,⟨bk43.2.1.1.2.2.2,(R (zp true [25,37,62] [] 0 0 (by decide)) u90 90),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R u64 Z3059 64),(zp false [3,9,39] [] 0 0 (by decide)),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [37,41] [16] 1 0 (by decide)),(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp true [14,25,59] [] 0 0 (by decide)) u79 79) u90 90),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.2.2.2.1,(zp true [28,38,59] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3351,(zp false [5,17,51] [] 0 0 (by decide)),Z3351,Z3351⟩⟩,⟨⟨Z1102,(R (zp true [7,21,26] [] 0 0 (by decide)) u72 72),Z1102,Z1102⟩,⟨Z1955,(R (zp true [21,25,62] [] 0 0 (by decide)) u90 90),Z1955,Z1955⟩,⟨bk49.2.2.1.1.2.2,(R (zp true [38,47,62] [] 0 0 (by decide)) u112 112),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,⟨Z3601,(zp false [6,18,53] [] 0 0 (by decide)),Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 38 3 (by decide)),(zp false [6,29,57] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z1131,(R (R (zp true [7,25,26] [] 0 0 (by decide)) u72 72) u90 90),Z1131,Z1131⟩,⟨Z1989,(R (zp true [21,35,47] [] 0 0 (by decide)) u112 112),Z1989,Z1989⟩,⟨Z2757,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u112 112) u126 126),Z2757,Z2757⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [7,47] [16] 1 0 (by decide)) u72 72) u112 112),(zp false [17,24,53] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨Z1306,(R (R (zp true [11,14,55] [] 0 0 (by decide)) u76 76) u79 79),Z1306,Z1306⟩,⟨Z2175,(R (zp true [22,38,55] [] 0 0 (by decide)) u87 87),Z2175,Z2175⟩,⟨(R Z2891 u128 128),(zp false [20,53] [40] 1 0 (by decide)),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (zp true [25,37] [16] 1 0 (by decide)) u90 90),(zp false [23,24,33] [] 0 0 (by decide)),(R (R Z559 u76 76) u79 79)⟩,⟨Z1514,(R (R (zp true [11,38,61] [] 0 0 (by decide)) u76 76) u126 126),Z1514,Z1514⟩,⟨bk109.2.1.1.1.2,(R (zp true [26,28,47] [] 0 0 (by decide)) u112 112),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨bk109.2.2.2.2.1,(zp false [3,24,39] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨(R Z988 u87 87),(R (zp true [47,55] [32] 0 0 (by decide)) u112 112),(zp false [29,54,57] [] 0 0 (by decide)),(R Z988 u87 87)⟩,⟨Z1807,(R (zp true [14,37,55] [] 0 0 (by decide)) u79 79),Z1807,Z1807⟩,⟨bk113.1.2.2.2.1,(zp true [35,37,59] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3437,(zp false [5,23,30] [] 0 0 (by decide)),Z3437,Z3437⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 47 5 (by decide)),(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),bk1.1.2.2.2.1.1⟩,⟨Z1150,(R (R (zp true [7,26,61] [] 0 0 (by decide)) u72 72) u126 126),Z1150,Z1150⟩,⟨Z2026,(zp true [21,41,55] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨Z2797,(zp false [5,17] [46] 0 1 (by decide)),Z2797,Z2797⟩⟩,⟨⟨(R u78 Z293 78),(R (zp true [11,55] [32] 0 1 (by decide)) u76 76),(zp false [17,39,53] [] 0 0 (by decide)),(R u78 Z293 78)⟩,⟨Z1323,(R (R (zp true [11,22,26] [] 0 0 (by decide)) u76 76) u87 87),Z1323,Z1323⟩,⟨bk43.1.2.2.1.2.1,(R (zp true [22,59,62] [] 0 0 (by decide)) u87 87),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z2962,(zp false [29,39] [40] 1 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),(zp true [26,55] [32] 0 1 (by decide)),(zp false [23,29,57] [] 0 0 (by decide)),(R u80 (R u78 Z699 78) 80)⟩,⟨(R u96 (R u78 Z1548 78) 96),(R (R (zp true [11,61,62] [] 0 0 (by decide)) u76 76) u126 126),(R u96 (R u78 Z1548 78) 96),(R u96 (R u78 Z1548 78) 96)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp true [26,38,61] [] 0 0 (by decide)) u126 126),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3255,(zp false [3,39,51] [] 0 0 (by decide)),Z3255,Z3255⟩⟩,⟨⟨(R (R u84 Z1041 84) u92 92),(zp true [59,62] [16] 1 0 (by decide)),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1863,(R (zp true [14,55,59] [] 0 0 (by decide)) u79 79),Z1863,Z1863⟩,⟨bk113.2.1.1.1.2.2,(R (zp true [35,55,61] [] 0 0 (by decide)) u126 126),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3501,(R (zp false [5,27,39] [] 0 0 (by decide)) u92 92),Z3501,Z3501⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(m.conC 3 (by decide)),(zp false [9,24,53] [] 0 0 (by decide)),bk1.2.1.1.1.2.1⟩,⟨Z1166,(R (R (zp true [7,37,47] [] 0 0 (by decide)) u72 72) u112 112),Z1166,Z1166⟩,⟨Z2054,(R (R (zp true [22,25,38] [] 0 0 (by decide)) u87 87) u90 90),Z2054,Z2054⟩,⟨(R Z2838 u87 87),(zp false [6,54] [46] 0 1 (by decide)),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z357,(R (zp true [14,55] [32] 0 1 (by decide)) u79 79),(zp false [18,29,57] [] 0 0 (by decide)),Z357⟩,⟨(R Z1407 u92 92),(R (R (R (zp true [11,25,61] [] 0 0 (by decide)) u76 76) u90 90) u126 126),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk107.1.2.1.2.2.2,(R (zp true [25,35,38] [] 0 0 (by decide)) u90 90),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk43.2.2.2.2.2.1,(zp false [3,5,29] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z736,(R (zp true [28,61] [32] 0 1 (by decide)) u126 126),(zp false [24,39,51] [] 0 0 (by decide)),Z736⟩,⟨(R u96 Z1602 96),(R (R (R (zp true [14,22,47] [] 0 0 (by decide)) u79 79) u87 87) u112 112),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨bk49.1.1.2.2.2.2,(zp true [28,35,41] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨(R u64 (R Z3286 u32 32) 64),(zp false [5,9,29] [] 0 0 (by decide)),(R u64 (R Z3286 u32 32) 64),(R u64 (R Z3286 u32 32) 64)⟩⟩,⟨⟨(R Z1089 u87 87),(R (R (zp true [7,11,62] [] 0 0 (by decide)) u72 72) u76 76),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1888,(R (R (zp true [21,22,61] [] 0 0 (by decide)) u87 87) u126 126),Z1888,Z1888⟩,⟨Z2665,(zp true [37,55,59] [] 0 0 (by decide)),Z2665,Z2665⟩,⟨Z3557,(R (zp false [6,9,27] [] 0 0 (by decide)) u92 92),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(zb 62 0 (by decide)),(zp false [17,20,24] [] 0 0 (by decide)),(R Z164 u20 20)⟩,⟨(R u96 Z1242 96),(R (R (zp true [7,47,59] [] 0 0 (by decide)) u72 72) u112 112),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2072,(R (zp true [22,28,55] [] 0 0 (by decide)) u87 87),Z2072,Z2072⟩,⟨(R u64 Z2857 64),(zp false [17,29] [46] 0 1 (by decide)),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [22,28] [16] 1 0 (by decide)) u87 87),(R (zp false [20,27,33] [] 0 0 (by decide)) u92 92),bk65.2.2.2.2.1.1⟩,⟨Z1477,(R (R (zp true [11,28,61] [] 0 0 (by decide)) u76 76) u126 126),Z1477,Z1477⟩,⟨bk107.2.1.2.2.1.1,(R (zp true [25,38,62] [] 0 0 (by decide)) u90 90),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨(R u64 Z3070 64),(zp false [3,18,29] [] 0 0 (by decide)),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z905 u20 20),(R (zp true [37,61] [16] 1 0 (by decide)) u126 126),(zp false [29,30,53] [] 0 0 (by decide)),(R Z905 u20 20)⟩,⟨Z1754,(R (R (zp true [14,26,47] [] 0 0 (by decide)) u79 79) u112 112),Z1754,Z1754⟩,⟨(R u113 Z2521 113),(zp true [28,41,55] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3359,(zp false [5,18,29] [] 0 0 (by decide)),Z3359,Z3359⟩⟩,⟨⟨Z1106,(R (zp true [7,21,38] [] 0 0 (by decide)) u72 72),Z1106,Z1106⟩,⟨Z1962,(zp true [21,26,41] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨bk113.2.2.1.1.2.2,(R (zp true [38,59,61] [] 0 0 (by decide)) u126 126),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,⟨Z3608,(zp false [6,20,53] [] 0 0 (by decide)),Z3608,Z3608⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 33 2 (by decide)),(zp false [6,24,51] [] 0 0 (by decide)),bk1.1.1.1.1.2.2⟩,⟨Z1111,(R (R (zp true [7,21,61] [] 0 0 (by decide)) u72 72) u126 126),Z1111,Z1111⟩,⟨Z1973,(zp true [21,26,62] [] 0 0 (by decide)),Z1973,Z1973⟩,⟨bk113.2.2.1.2.2.1,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u112 112) u126 126),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(zb 62 5 (by decide)),(zp false [17,20,53] [] 0 0 (by decide)),(R (R Z189 u72 72) u76 76)⟩,⟨Z1258,(R (zp true [7,55,62] [] 0 0 (by decide)) u72 72),Z1258,Z1258⟩,⟨(R (R Z2097 u72 72) u112 112),(R (R (zp true [22,35,47] [] 0 0 (by decide)) u87 87) u112 112),(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨Z2870,(zp false [18,29] [46] 0 1 (by decide)),Z2870,Z2870⟩⟩,⟨⟨Z475,(R (R (zp true [22,47] [16] 1 0 (by decide)) u87 87) u112 112),(zp false [20,29,33] [] 0 0 (by decide)),Z475⟩,⟨Z1498,(R (zp true [11,35,55] [] 0 0 (by decide)) u76 76),Z1498,Z1498⟩,⟨bk45.1.2.2.1.2.2,(R (R (zp true [25,47,55] [] 0 0 (by decide)) u90 90) u112 112),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨(R (R Z3100 u92 92) u128 128),(zp false [3,20,29] [] 0 0 (by decide)),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R Z934 u90 90),(zp true [38,59] [16] 1 0 (by decide)),(zp false [29,33,54] [] 0 0 (by decide)),(R Z934 u90 90)⟩,⟨Z1771,(R (zp true [14,28,59] [] 0 0 (by decide)) u79 79),Z1771,Z1771⟩,⟨bk49.1.2.1.2.1,(R (R (zp true [28,47,61] [] 0 0 (by decide)) u112 112) u126 126),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3382,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),Z3382,Z3382⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 41 4 (by decide)),(zp false [6,39,54] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z1138,(R (R (zp true [7,25,41] [] 0 0 (by decide)) u72 72) u90 90),Z1138,Z1138⟩,⟨Z1994,(zp true [21,37,38] [] 0 0 (by decide)),Z1994,Z1994⟩,⟨Z2773,(R (zp true [55,61,62] [] 0 0 (by decide)) u126 126),Z2773,Z2773⟩⟩,⟨⟨Z251,(R (R (zp true [7,61] [32] 0 1 (by decide)) u72 72) u126 126),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z251⟩,⟨Z1312,(R (zp true [11,21,26] [] 0 0 (by decide)) u76 76),Z1312,Z1312⟩,⟨Z2197,(R (zp true [22,41,55] [] 0 0 (by decide)) u87 87),Z2197,Z2197⟩,⟨bk113.2.2.2.2.1.1,(zp false [23,29] [40] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z589,(R (zp true [25,55] [32] 0 1 (by decide)) u90 90),(R (zp false [23,27,29] [] 0 0 (by decide)) u92 92),Z589⟩,⟨Z1519,(R (R (zp true [11,41,61] [] 0 0 (by decide)) u76 76) u126 126),Z1519,Z1519⟩,⟨bk109.1.2.1.1.2,(zp true [26,35,38] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R u64 Z3169 64),(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u84 Z1022 84),(R (zp true [47,62] [16] 1 0 (by decide)) u112 112),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [14,38,59] [] 0 0 (by decide)) u79 79),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2575,(zp true [35,38,59] [] 0 0 (by decide)),Z2575,Z2575⟩,⟨Z3464,(zp false [5,23,54] [] 0 0 (by decide)),Z3464,Z3464⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 51 1 (by decide)),(zp false [9,20,57] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z1155,(R (zp true [7,28,59] [] 0 0 (by decide)) u72 72),Z1155,Z1155⟩,⟨Z2041,(R (zp true [21,47,59] [] 0 0 (by decide)) u112 112),Z2041,Z2041⟩,⟨Z2815,(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),Z2815,Z2815⟩⟩,⟨⟨Z309,(R (zp true [11,62] [32] 0 1 (by decide)) u76 76),(zp false [18,20,29] [] 0 0 (by decide)),Z309⟩,⟨Z1330,(R (R (zp true [11,22,59] [] 0 0 (by decide)) u76 76) u87 87),Z1330,Z1330⟩,⟨bk107.1.2.2.2.2.1,(R (R (zp true [25,26,47] [] 0 0 (by decide)) u90 90) u112 112),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z2975,(zp false [29,54] [40] 1 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(zp true [26,62] [32] 0 1 (by decide)),(zp false [23,53,57] [] 0 0 (by decide)),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1584,(R (zp true [14,21,37] [] 0 0 (by decide)) u79 79),Z1584,Z1584⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp true [26,47,55] [] 0 0 (by decide)) u112 112),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3263,(zp false [5,6,18] [] 0 0 (by decide)),Z3263,Z3263⟩⟩,⟨⟨Z1056,(R (R (zp true [7,11,21] [] 0 0 (by decide)) u72 72) u76 76),Z1056,Z1056⟩,⟨Z1875,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u79 79) u126 126),Z1875,Z1875⟩,⟨Z2649,(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),Z2649,Z2649⟩,⟨Z3519,(zp false [5,29,33] [] 0 0 (by decide)),Z3519,Z3519⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 57 2 (by decide)),(zp false [9,29,33] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨Z1204,(R (R (zp true [7,38,47] [] 0 0 (by decide)) u72 72) u112 112),Z1204,Z1204⟩,⟨Z2059,(R (R (zp true [22,25,62] [] 0 0 (by decide)) u87 87) u90 90),Z2059,Z2059⟩,⟨Z2843,(zp false [9,33] [46] 0 1 (by decide)),Z2843,Z2843⟩⟩,⟨⟨Z366,(R (zp true [14,62] [32] 0 1 (by decide)) u79 79),(zp false [20,23,30] [] 0 0 (by decide)),Z366⟩,⟨Z1416,(R (R (zp true [11,26,47] [] 0 0 (by decide)) u76 76) u112 112),Z1416,Z1416⟩,⟨bk43.2.1.2.1.2.2,(R (zp true [25,35,62] [] 0 0 (by decide)) u90 90),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨bk107.2.2.2.1.1,(zp false [3,6,29] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z750,(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),Z750⟩,⟨(R u96 (R u80 Z1659 80) 96),(R (R (zp true [14,25,26] [] 0 0 (by decide)) u79 79) u90 90),(R u96 (R u80 Z1659 80) 96),(R u96 (R u80 Z1659 80) 96)⟩,⟨bk113.1.1.1.1.2.2,(zp true [28,35,62] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3322,(zp false [5,17,20] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨Z1095,(R (R (R (zp true [7,14,47] [] 0 0 (by decide)) u72 72) u79 79) u112 112),Z1095,Z1095⟩,⟨bk109.1.1.2.2.1,(R (zp true [21,25,37] [] 0 0 (by decide)) u90 90),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u84 Z2670 84),(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3578,(zp false [6,17,23] [] 0 0 (by decide)),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 34 4 (by decide)),(R (zp false [6,27,57] [] 0 0 (by decide)) u92 92),bk65.1.1.1.1.2.1⟩,⟨Z1115,(R (R (zp true [7,22,28] [] 0 0 (by decide)) u72 72) u87 87),Z1115,Z1115⟩,⟨Z1981,(R (zp true [21,28,47] [] 0 0 (by decide)) u112 112),Z1981,Z1981⟩,⟨Z2734,(zp true [41,55,62] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (R (zp true [7,14] [32] 0 1 (by decide)) u72 72) u79 79),(zp false [17,23,29] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨Z1278,(R (R (zp true [11,14,21] [] 0 0 (by decide)) u76 76) u79 79),Z1278,Z1278⟩,⟨(R (R Z2101 u72 72) u112 112),(R (zp true [22,37,41] [] 0 0 (by decide)) u87 87),(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨Z2878,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z503 78),(R (zp true [22,59] [32] 0 1 (by decide)) u87 87),(zp false [20,29,54] [] 0 0 (by decide)),(R u78 Z503 78)⟩,⟨Z1504,(R (zp true [11,37,41] [] 0 0 (by decide)) u76 76),Z1504,Z1504⟩,⟨(R u45 Z2312 45),(R (zp true [25,55,59] [] 0 0 (by decide)) u90 90),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z3104 u92 92) u128 128),(zp false [3,23,24] [] 0 0 (by decide)),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z958 u20 20),(zp true [38,62] [32] 0 1 (by decide)),(zp false [29,39,54] [] 0 0 (by decide)),(R Z958 u20 20)⟩,⟨Z1778,(R (R (zp true [14,35,47] [] 0 0 (by decide)) u79 79) u112 112),Z1778,Z1778⟩,⟨bk49.1.2.2.2.2.1,(zp true [28,55,62] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3412,(zp false [5,20,39] [] 0 0 (by decide)),Z3412,Z3412⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 44 1 (by decide)),(zp false [9,17,24] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨Z1142,(R (R (R (zp true [7,25,61] [] 0 0 (by decide)) u72 72) u90 90) u126 126),Z1142,Z1142⟩,⟨Z2006,(R (zp true [21,37,61] [] 0 0 (by decide)) u126 126),Z2006,Z2006⟩,⟨(R Z2782 u126 126),(zp false [3,24] [46] 0 1 (by decide)),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z270,(R (zp true [11,21] [32] 0 1 (by decide)) u76 76),(zp false [17,29,33] [] 0 0 (by decide)),Z270⟩,⟨Z1316,(R (zp true [11,21,41] [] 0 0 (by decide)) u76 76),Z1316,Z1316⟩,⟨Z2203,(R (R (zp true [22,47,59] [] 0 0 (by decide)) u87 87) u112 112),Z2203,Z2203⟩,⟨bk113.2.2.2.2.2.2,(zp false [23,53] [40] 1 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [25,61] [32] 0 1 (by decide)) u90 90) u126 126),(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),bk45.1.1.1.2.2.1⟩,⟨Z1537,(R (R (R (zp true [11,47,61] [] 0 0 (by decide)) u76 76) u112 112) u126 126),Z1537,Z1537⟩,⟨bk45.2.2.1.1.2.1,(zp true [26,37,41] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3176,(zp false [3,29,51] [] 0 0 (by decide)),Z3176,Z3176⟩⟩,⟨⟨(R u84 Z1031 84),(R (zp true [55,61] [16] 0 0 (by decide)) u126 126),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1849,(R (zp true [14,41,59] [] 0 0 (by decide)) u79 79),Z1849,Z1849⟩,⟨bk49.2.1.1.1.2.1,(R (zp true [35,41,61] [] 0 0 (by decide)) u126 126),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3489,(zp false [5,24,33] [] 0 0 (by decide)),Z3489,Z3489⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 51 5 (by decide)),(zp false [9,23,30] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z1159,(R (zp true [7,35,38] [] 0 0 (by decide)) u72 72),Z1159,Z1159⟩,⟨Z2047,(R (zp true [21,55,61] [] 0 0 (by decide)) u126 126),Z2047,Z2047⟩,⟨Z2821,(zp false [5,30] [46] 0 1 (by decide)),Z2821,Z2821⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (zp true [14,25] [32] 0 1 (by decide)) u79 79) u90 90),(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1365,(R (R (zp true [11,25,28] [] 0 0 (by decide)) u76 76) u90 90),Z1365,Z1365⟩,⟨bk107.1.2.2.2.1.1,(R (zp true [25,28,37] [] 0 0 (by decide)) u90 90),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R (R Z2995 u90 90) u126 126),(zp false [30,53] [46] 0 1 (by decide)),(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(zp true [28,38] [32] 0 1 (by decide)),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1588,(R (zp true [14,21,55] [] 0 0 (by decide)) u79 79),Z1588,Z1588⟩,⟨(R Z2457 u16 16),(zp true [26,55,59] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u64 Z3269 64),(zp false [5,6,53] [] 0 0 (by decide)),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z1064,(R (R (zp true [7,11,35] [] 0 0 (by decide)) u72 72) u76 76),Z1064,Z1064⟩,⟨Z1880,(R (zp true [21,22,35] [] 0 0 (by decide)) u87 87),Z1880,Z1880⟩,⟨(R Z2653 u20 20),(zp true [37,41,59] [] 0 0 (by decide)),(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3545,(zp false [5,29,54] [] 0 0 (by decide)),Z3545,Z3545⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 59 2 (by decide)),(zp false [9,29,57] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨(R (R Z1222 u20 20) u32 32),(R (zp true [7,38,62] [] 0 0 (by decide)) u72 72),(R (R Z1222 u20 20) u32 32),(R (R Z1222 u20 20) u32 32)⟩,⟨Z2063,(R (R (zp true [22,26,47] [] 0 0 (by decide)) u87 87) u112 112),Z2063,Z2063⟩,⟨Z2847,(zp false [17,23] [40] 1 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨(R Z377 u16 16),(zp true [21,55] [32] 0 1 (by decide)),(zp false [20,23,57] [] 0 0 (by decide)),(R Z377 u16 16)⟩,⟨(R (R Z1434 u20 20) u32 32),(R (zp true [11,26,62] [] 0 0 (by decide)) u76 76),(R (R Z1434 u20 20) u32 32),(R (R Z1434 u20 20) u32 32)⟩,⟨bk43.2.1.2.2.2.1,(R (zp true [25,37,55] [] 0 0 (by decide)) u90 90),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨bk107.2.2.1.2.2.1,(zp false [3,9,23] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (R (zp true [14,25,41] [] 0 0 (by decide)) u79 79) u90 90),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.1.1.2.1.2.1,(R (zp true [28,37,61] [] 0 0 (by decide)) u126 126),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3327,(zp false [5,17,29] [] 0 0 (by decide)),Z3327,Z3327⟩⟩,⟨⟨Z1099,(R (R (zp true [7,14,62] [] 0 0 (by decide)) u72 72) u79 79),Z1099,Z1099⟩,⟨Z1939,(R (zp true [21,25,55] [] 0 0 (by decide)) u90 90),Z1939,Z1939⟩,⟨(R u84 Z2674 84),(R (zp true [38,47,55] [] 0 0 (by decide)) u112 112),(R u84 Z2674 84),(R u84 Z2674 84)⟩,⟨Z3591,(zp false [6,18,20] [] 0 0 (by decide)),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 38 0 (by decide)),(zp false [6,29,51] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z1127,(R (R (zp true [7,22,59] [] 0 0 (by decide)) u72 72) u87 87),Z1127,Z1127⟩,⟨Z1985,(zp true [21,28,62] [] 0 0 (by decide)),Z1985,Z1985⟩,⟨Z2750,(R (zp true [47,55,59] [] 0 0 (by decide)) u112 112),Z2750,Z2750⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zp true [7,28] [32] 0 1 (by decide)) u72 72),(zp false [17,23,57] [] 0 0 (by decide)),bk65.2.2.1.1.2.2⟩,⟨(R Z1302 u90 90),(R (R (zp true [11,14,37] [] 0 0 (by decide)) u76 76) u79 79),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp true [22,37,62] [] 0 0 (by decide)) u87 87),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R Z2888 u128 128),(zp false [20,33] [40] 1 0 (by decide)),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [22,62] [32] 0 1 (by decide)) u87 87),(zp false [20,53,57] [] 0 0 (by decide)),bk43.1.1.1.2.2.1⟩,⟨Z1509,(R (zp true [11,37,62] [] 0 0 (by decide)) u76 76),Z1509,Z1509⟩,⟨bk109.1.2.2.1.2,(R (zp true [25,59,62] [] 0 0 (by decide)) u90 90),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨bk45.2.2.2.2.1.2,(zp false [3,23,53] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R u84 Z970 84),(zp true [41,62] [32] 0 1 (by decide)),(zp false [29,51,57] [] 0 0 (by decide)),(R u84 Z970 84)⟩,⟨Z1782,(R (zp true [14,35,62] [] 0 0 (by decide)) u79 79),Z1782,Z1782⟩,⟨bk113.1.2.1.2.2.2,(zp true [35,37,38] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3432,(zp false [5,23,24] [] 0 0 (by decide)),Z3432,Z3432⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 47 2 (by decide)),(zp false [9,17,57] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨Z1146,(R (R (zp true [7,26,47] [] 0 0 (by decide)) u72 72) u112 112),Z1146,Z1146⟩,⟨Z2021,(zp true [21,38,59] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨(R Z2786 u126 126),(zp false [3,39] [46] 0 1 (by decide)),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u78 Z282 78),(R (zp true [11,38] [32] 0 1 (by decide)) u76 76),(zp false [17,29,54] [] 0 0 (by decide)),(R u78 Z282 78)⟩,⟨Z1320,(R (R (zp true [11,21,61] [] 0 0 (by decide)) u76 76) u126 126),Z1320,Z1320⟩,⟨bk43.1.2.2.2.1.2,(R (R (zp true [22,55,61] [] 0 0 (by decide)) u87 87) u126 126),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z2953,(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),Z2953,Z2953⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [26,47] [16] 1 0 (by decide)) u112 112),(zp false [23,29,51] [] 0 0 (by decide)),bk109.1.1.1.2.2.2⟩,⟨(R (R Z1543 u14 14) u32 32),(R (zp true [11,55,62] [] 0 0 (by decide)) u76 76),(R (R Z1543 u14 14) u32 32),(R (R Z1543 u14 14) u32 32)⟩,⟨bk45.2.1.2.2.2.1,(zp true [26,37,62] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨(R u64 Z3220 64),(zp false [3,30,39] [] 0 0 (by decide)),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u84 Z1038 84),(zp true [55,62] [32] 0 1 (by decide)),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1858,(R (R (zp true [14,47,59] [] 0 0 (by decide)) u79 79) u112 112),Z1858,Z1858⟩,⟨bk113.2.1.2.1.1,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u112 112) u126 126),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3496,(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),Z3496,Z3496⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 53 3 (by decide)),(zp false [9,23,57] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨Z1163,(R (R (zp true [7,35,61] [] 0 0 (by decide)) u72 72) u126 126),Z1163,Z1163⟩,⟨Z2051,(R (zp true [21,61,62] [] 0 0 (by decide)) u126 126),Z2051,Z2051⟩,⟨(R Z2835 u87 87),(R (zp false [6,27] [40] 0 0 (by decide)) u92 92),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),(R (zp true [14,41] [32] 0 1 (by decide)) u79 79),(zp false [18,29,51] [] 0 0 (by decide)),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1401,(R (R (R (zp true [11,25,47] [] 0 0 (by decide)) u76 76) u90 90) u112 112),Z1401,Z1401⟩,⟨bk107.2.1.1.1.2.2,(R (R (zp true [25,28,61] [] 0 0 (by decide)) u90 90) u126 126),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z2999,(zp false [3,5,23] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z716 78),(zp true [28,59] [16] 1 0 (by decide)),(zp false [24,33,39] [] 0 0 (by decide)),(R u78 Z716 78)⟩,⟨Z1592,(R (R (R (zp true [14,22,25] [] 0 0 (by decide)) u79 79) u87 87) u90 90),Z1592,Z1592⟩,⟨bk49.1.1.2.1.2.1,(zp true [26,59,62] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨(R u64 Z3276 64),(zp false [5,9,23] [] 0 0 (by decide)),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z1076,(R (R (R (zp true [7,11,47] [] 0 0 (by decide)) u72 72) u76 76) u112 112),Z1076,Z1076⟩,⟨Z1885,(R (R (zp true [21,22,47] [] 0 0 (by decide)) u87 87) u112 112),Z1885,Z1885⟩,⟨Z2662,(R (zp true [37,47,59] [] 0 0 (by decide)) u112 112),Z2662,Z2662⟩,⟨Z3550,(zp false [5,51,53] [] 0 0 (by decide)),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z152,(m.conC 1 (by decide)),(zp false [17,18,20] [] 0 0 (by decide)),Z152⟩,⟨(R (R Z1227 u20 20) u32 32),(R (R (zp true [7,41,61] [] 0 0 (by decide)) u72 72) u126 126),(R (R Z1227 u20 20) u32 32),(R (R Z1227 u20 20) u32 32)⟩,⟨Z2067,(R (zp true [22,28,35] [] 0 0 (by decide)) u87 87),Z2067,Z2067⟩,⟨Z2853,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),Z2853,Z2853⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [21,61] [32] 0 1 (by decide)) u126 126),(zp false [20,24,53] [] 0 0 (by decide)),bk1.2.2.2.2.1.2⟩,⟨Z1467,(R (R (zp true [11,28,47] [] 0 0 (by decide)) u76 76) u112 112),Z1467,Z1467⟩,⟨bk43.2.1.1.2.2.1,(R (R (zp true [25,38,47] [] 0 0 (by decide)) u90 90) u112 112),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R u64 Z3063 64),(zp false [3,9,53] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [37,41] [32] 0 1 (by decide)),(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1731,(R (R (R (zp true [14,25,61] [] 0 0 (by decide)) u79 79) u90 90) u126 126),Z1731,Z1731⟩,⟨bk113.1.2.1.1.2.2,(R (zp true [28,38,61] [] 0 0 (by decide)) u126 126),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3352,(zp false [5,17,53] [] 0 0 (by decide)),Z3352,Z3352⟩⟩,⟨⟨Z1103,(R (zp true [7,21,28] [] 0 0 (by decide)) u72 72),Z1103,Z1103⟩,⟨Z1956,(zp true [21,26,28] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨bk49.2.1.2.2.2.2,(zp true [38,55,59] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,⟨Z3602,(zp false [6,20,23] [] 0 0 (by decide)),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 38 5 (by decide)),(zp false [6,30,39] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z1132,(R (R (zp true [7,25,28] [] 0 0 (by decide)) u72 72) u90 90),Z1132,Z1132⟩,⟨Z1990,(zp true [21,35,55] [] 0 0 (by decide)),Z1990,Z1990⟩,⟨Z2763,(R (zp true [47,59,62] [] 0 0 (by decide)) u112 112),Z2763,Z2763⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (R (zp true [7,47] [32] 0 1 (by decide)) u72 72) u112 112),(zp false [17,24,57] [] 0 0 (by decide)),bk65.2.2.2.1.1⟩,⟨Z1308,(R (R (zp true [11,14,59] [] 0 0 (by decide)) u76 76) u79 79),Z1308,Z1308⟩,⟨Z2176,(R (zp true [22,38,59] [] 0 0 (by decide)) u87 87),Z2176,Z2176⟩,⟨(R Z2892 u128 128),(zp false [20,54] [40] 1 0 (by decide)),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z579,(R (zp true [25,37] [32] 0 1 (by decide)) u90 90),(zp false [23,24,39] [] 0 0 (by decide)),Z579⟩,⟨Z1515,(R (zp true [11,38,62] [] 0 0 (by decide)) u76 76),Z1515,Z1515⟩,⟨bk109.1.2.1.2.2.2,(zp true [26,28,55] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨bk109.2.2.1.2.2.1,(zp false [3,24,51] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R u84 Z1016 84),(R (zp true [47,55] [32] 0 1 (by decide)) u112 112),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [14,37,59] [] 0 0 (by decide)) u79 79),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.2.2.1.2.2,(R (zp true [35,37,61] [] 0 0 (by decide)) u126 126),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3439,(zp false [5,23,33] [] 0 0 (by decide)),Z3439,Z3439⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 48 0 (by decide)),(zp false [9,20,29] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z1151,(R (zp true [7,26,62] [] 0 0 (by decide)) u72 72),Z1151,Z1151⟩,⟨Z2028,(zp true [21,41,59] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨Z2807,(zp false [5,20] [40] 1 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨(R Z296 u72 72),(R (zp true [11,59] [32] 0 1 (by decide)) u76 76),(zp false [17,51,53] [] 0 0 (by decide)),(R Z296 u72 72)⟩,⟨Z1324,(R (R (zp true [11,22,28] [] 0 0 (by decide)) u76 76) u87 87),Z1324,Z1324⟩,⟨bk43.1.2.1.2.2.2,(R (R (zp true [22,61,62] [] 0 0 (by decide)) u87 87) u126 126),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z2965,(zp false [29,39] [46] 0 1 (by decide)),Z2965,Z2965⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(zp true [26,59] [32] 0 1 (by decide)),(zp false [23,30,53] [] 0 0 (by decide)),(R u80 (R u78 Z700 78) 80)⟩,⟨(R u78 Z1553 78),(R (R (zp true [14,21,22] [] 0 0 (by decide)) u79 79) u87 87),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp true [26,38,62] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3258 u128 128),(zp false [3,39,53] [] 0 0 (by decide)),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z1042,(zp true [59,62] [32] 0 1 (by decide)),Z1042,Z1042⟩,⟨Z1866,(R (R (zp true [14,55,61] [] 0 0 (by decide)) u79 79) u126 126),Z1866,Z1866⟩,⟨bk113.2.1.1.2.2.2,(zp true [35,55,62] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3503,(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),Z3503,Z3503⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 54 5 (by decide)),(zp false [9,24,57] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨Z1167,(R (zp true [7,37,55] [] 0 0 (by decide)) u72 72),Z1167,Z1167⟩,⟨Z2055,(R (R (R (zp true [22,25,47] [] 0 0 (by decide)) u87 87) u90 90) u112 112),Z2055,Z2055⟩,⟨(R Z2839 u87 87),(zp false [9,17] [40] 1 0 (by decide)),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z359,(R (zp true [14,59] [32] 0 1 (by decide)) u79 79),(zp false [18,53,54] [] 0 0 (by decide)),Z359⟩,⟨(R Z1408 u92 92),(R (R (zp true [11,25,62] [] 0 0 (by decide)) u76 76) u90 90),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk107.1.2.1.2.2.1,(R (R (zp true [25,35,47] [] 0 0 (by decide)) u90 90) u112 112),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk107.2.2.2.2.1.1,(zp false [3,5,39] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R Z746 u16 16),(zp true [28,62] [16] 1 0 (by decide)),(zp false [24,39,53] [] 0 0 (by decide)),(R Z746 u16 16)⟩,⟨(R u96 Z1605 96),(R (R (zp true [14,22,55] [] 0 0 (by decide)) u79 79) u87 87),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u49 Z2505 49),(R (zp true [28,35,47] [] 0 0 (by decide)) u112 112),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u64 (R Z3290 u32 32) 64),(zp false [5,9,33] [] 0 0 (by decide)),(R u64 (R Z3290 u32 32) 64),(R u64 (R Z3290 u32 32) 64)⟩⟩,⟨⟨(R Z1090 u87 87),(R (R (zp true [7,14,21] [] 0 0 (by decide)) u72 72) u79 79),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1889,(R (zp true [21,22,62] [] 0 0 (by decide)) u87 87),Z1889,Z1889⟩,⟨Z2666,(R (zp true [37,55,61] [] 0 0 (by decide)) u126 126),Z2666,Z2666⟩,⟨Z3569,(zp false [6,9,29] [] 0 0 (by decide)),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(m.conC 6 (by decide)),(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),(R Z165 u20 20)⟩,⟨(R u96 (R u84 Z1245 84) 96),(R (R (R (zp true [7,47,61] [] 0 0 (by decide)) u72 72) u112 112) u126 126),(R u96 (R u84 Z1245 84) 96),(R u96 (R u84 Z1245 84) 96)⟩,⟨Z2076,(R (zp true [22,28,59] [] 0 0 (by decide)) u87 87),Z2076,Z2076⟩,⟨(R u64 Z2858 64),(zp false [17,53] [40] 1 0 (by decide)),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z455,(R (zp true [22,28] [32] 0 1 (by decide)) u87 87),(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),Z455⟩,⟨Z1489,(R (zp true [11,28,62] [] 0 0 (by decide)) u76 76),Z1489,Z1489⟩,⟨bk107.2.1.1.2.2.2,(R (R (zp true [25,41,47] [] 0 0 (by decide)) u90 90) u112 112),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3076,(zp false [3,18,39] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨(R Z906 u20 20),(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),(zp false [29,30,54] [] 0 0 (by decide)),(R Z906 u20 20)⟩,⟨Z1755,(R (zp true [14,26,55] [] 0 0 (by decide)) u79 79),Z1755,Z1755⟩,⟨Z2522,(R (zp true [28,41,61] [] 0 0 (by decide)) u126 126),Z2522,Z2522⟩,⟨Z3372,(zp false [5,18,53] [] 0 0 (by decide)),Z3372,Z3372⟩⟩,⟨⟨Z1107,(R (zp true [7,21,41] [] 0 0 (by decide)) u72 72),Z1107,Z1107⟩,⟨Z1966,(R (zp true [21,26,47] [] 0 0 (by decide)) u112 112),Z1966,Z1966⟩,⟨bk113.2.2.1.1.2.1,(zp true [38,59,62] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,⟨Z3613,(zp false [6,23,24] [] 0 0 (by decide)),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 33 3 (by decide)),(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),bk1.1.1.2.1.2.1⟩,⟨Z1112,(R (zp true [7,21,62] [] 0 0 (by decide)) u72 72),Z1112,Z1112⟩,⟨Z1975,(zp true [21,28,35] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨bk113.2.1.2.2.2.2,(R (zp true [41,47,62] [] 0 0 (by decide)) u112 112),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z194,(zb 63 1 (by decide)),(zp false [17,20,57] [] 0 0 (by decide)),Z194⟩,⟨Z1267,(R (R (zp true [7,59,61] [] 0 0 (by decide)) u72 72) u126 126),Z1267,Z1267⟩,⟨(R Z2098 u72 72),(R (zp true [22,35,55] [] 0 0 (by decide)) u87 87),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2872,(zp false [20,23] [40] 1 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨(R Z480 u14 14),(R (R (zp true [22,47] [32] 0 1 (by decide)) u87 87) u112 112),(zp false [20,29,39] [] 0 0 (by decide)),(R Z480 u14 14)⟩,⟨Z1499,(R (zp true [11,35,59] [] 0 0 (by decide)) u76 76),Z1499,Z1499⟩,⟨bk45.1.2.2.1.1,(R (R (zp true [25,47,59] [] 0 0 (by decide)) u90 90) u112 112),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨(R (R Z3101 u92 92) u128 128),(zp false [3,20,30] [] 0 0 (by decide)),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z936,(zp true [38,59] [32] 0 1 (by decide)),(zp false [29,33,57] [] 0 0 (by decide)),Z936⟩,⟨Z1772,(R (R (zp true [14,28,61] [] 0 0 (by decide)) u79 79) u126 126),Z1772,Z1772⟩,⟨bk49.1.2.2.1.2.2,(R (zp true [28,47,62] [] 0 0 (by decide)) u112 112),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3392,(zp false [5,20,29] [] 0 0 (by decide)),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 41 5 (by decide)),(zp false [6,53,54] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨Z1139,(R (R (R (zp true [7,25,47] [] 0 0 (by decide)) u72 72) u90 90) u112 112),Z1139,Z1139⟩,⟨Z1995,(R (zp true [21,37,47] [] 0 0 (by decide)) u112 112),Z1995,Z1995⟩,⟨Z2776,(R (zp true [59,61,62] [] 0 0 (by decide)) u126 126),Z2776,Z2776⟩⟩,⟨⟨Z263,(R (zp true [7,62] [16] 1 0 (by decide)) u72 72),(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),Z263⟩,⟨Z1313,(R (zp true [11,21,28] [] 0 0 (by decide)) u76 76),Z1313,Z1313⟩,⟨Z2200,(R (R (zp true [22,41,61] [] 0 0 (by decide)) u87 87) u126 126),Z2200,Z2200⟩,⟨bk113.2.2.2.1.2.1,(zp false [23,29] [40] 1 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R Z590 u16 16),(R (zp true [25,59] [16] 1 0 (by decide)) u90 90),(R (zp false [23,27,30] [] 0 0 (by decide)) u92 92),(R Z590 u16 16)⟩,⟨Z1524,(R (zp true [11,41,62] [] 0 0 (by decide)) u76 76),Z1524,Z1524⟩,⟨bk109.2.1.2.1.1,(R (zp true [26,35,47] [] 0 0 (by decide)) u112 112),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R u64 Z3171 64),(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u84 Z1025 84),(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1833,(R (R (zp true [14,38,61] [] 0 0 (by decide)) u79 79) u126 126),Z1833,Z1833⟩,⟨bk49.2.1.2.1.2.1,(R (zp true [35,38,61] [] 0 0 (by decide)) u126 126),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3465,(zp false [5,23,57] [] 0 0 (by decide)),Z3465,Z3465⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 51 2 (by decide)),(zp false [9,23,24] [] 0 0 (by decide)),bk65.1.2.2.1.2.1⟩,⟨Z1156,(R (R (zp true [7,28,61] [] 0 0 (by decide)) u72 72) u126 126),Z1156,Z1156⟩,⟨Z2043,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z2043,Z2043⟩,⟨Z2816,(zp false [5,29] [40] 1 0 (by decide)),Z2816,Z2816⟩⟩,⟨⟨Z310,(R (zp true [14,21] [16] 1 0 (by decide)) u79 79),(zp false [18,23,29] [] 0 0 (by decide)),Z310⟩,⟨Z1360,(R (R (R (zp true [11,22,61] [] 0 0 (by decide)) u76 76) u87 87) u126 126),Z1360,Z1360⟩,⟨bk107.1.2.2.2.2.2,(R (zp true [25,26,55] [] 0 0 (by decide)) u90 90),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z2986,(zp false [29,54] [46] 0 1 (by decide)),Z2986,Z2986⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(zp true [28,35] [16] 1 0 (by decide)),(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1585,(R (zp true [14,21,38] [] 0 0 (by decide)) u79 79),Z1585,Z1585⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp true [26,47,59] [] 0 0 (by decide)) u112 112),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨(R u64 Z3265 64),(zp false [5,6,20] [] 0 0 (by decide)),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z1057,(R (R (R (zp true [7,11,22] [] 0 0 (by decide)) u72 72) u76 76) u87 87),Z1057,Z1057⟩,⟨Z1876,(R (R (zp true [21,22,25] [] 0 0 (by decide)) u87 87) u90 90),Z1876,Z1876⟩,⟨(R Z2650 u20 20),(zp true [37,38,55] [] 0 0 (by decide)),(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3521,(zp false [5,29,39] [] 0 0 (by decide)),Z3521,Z3521⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 57 3 (by decide)),(zp false [9,29,39] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z1205,(R (zp true [7,38,55] [] 0 0 (by decide)) u72 72),Z1205,Z1205⟩,⟨Z2060,(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),Z2060,Z2060⟩,⟨Z2844,(zp false [9,51] [46] 0 1 (by decide)),Z2844,Z2844⟩⟩,⟨⟨Z369,(zp true [21,37] [16] 1 0 (by decide)),(zp false [20,23,33] [] 0 0 (by decide)),Z369⟩,⟨Z1417,(R (zp true [11,26,55] [] 0 0 (by decide)) u76 76),Z1417,Z1417⟩,⟨bk43.2.1.2.1.2.1,(R (zp true [25,37,38] [] 0 0 (by decide)) u90 90),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨bk107.2.2.1.2.2.2,(zp false [3,6,30] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [35,55] [16] 1 0 (by decide)),(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u96 (R u80 Z1665 80) 96),(R (R (zp true [14,25,28] [] 0 0 (by decide)) u79 79) u90 90),(R u96 (R u80 Z1665 80) 96),(R u96 (R u80 Z1665 80) 96)⟩,⟨bk113.1.1.1.1.2.1,(zp true [28,37,41] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3324,(zp false [5,17,23] [] 0 0 (by decide)),Z3324,Z3324⟩⟩,⟨⟨Z1096,(R (R (zp true [7,14,55] [] 0 0 (by decide)) u72 72) u79 79),Z1096,Z1096⟩,⟨bk109.1.1.2.1.2,(R (zp true [21,25,38] [] 0 0 (by decide)) u90 90),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2671,(zp true [38,41,59] [] 0 0 (by decide)),Z2671,Z2671⟩,⟨Z3581,(zp false [6,17,29] [] 0 0 (by decide)),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 34 5 (by decide)),(zp false [6,29,30] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨Z1124,(R (R (zp true [7,22,41] [] 0 0 (by decide)) u72 72) u87 87),Z1124,Z1124⟩,⟨Z1982,(zp true [21,28,55] [] 0 0 (by decide)),Z1982,Z1982⟩,⟨Z2744,(R (zp true [41,59,61] [] 0 0 (by decide)) u126 126),Z2744,Z2744⟩⟩,⟨⟨bk1.2.1.2.2.2.2,(R (R (zp true [7,22] [32] 0 1 (by decide)) u72 72) u87 87),(zp false [17,23,30] [] 0 0 (by decide)),bk1.2.1.2.2.2.2⟩,⟨Z1279,(R (R (R (zp true [11,14,25] [] 0 0 (by decide)) u76 76) u79 79) u90 90),Z1279,Z1279⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (R (zp true [22,37,47] [] 0 0 (by decide)) u87 87) u112 112),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2879,(zp false [20,29] [40] 1 0 (by decide)),Z2879,Z2879⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R (zp true [22,61] [16] 1 0 (by decide)) u87 87) u126 126),(zp false [20,29,57] [] 0 0 (by decide)),(R (R Z509 u76 76) u90 90)⟩,⟨Z1505,(R (R (zp true [11,37,47] [] 0 0 (by decide)) u76 76) u112 112),Z1505,Z1505⟩,⟨bk109.1.2.2.2.2.1,(R (R (zp true [25,55,61] [] 0 0 (by decide)) u90 90) u126 126),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3105,(zp false [3,23,29] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨(R Z959 u20 20),(zp true [41,59] [32] 0 1 (by decide)),(zp false [29,39,57] [] 0 0 (by decide)),(R Z959 u20 20)⟩,⟨Z1779,(R (zp true [14,35,55] [] 0 0 (by decide)) u79 79),Z1779,Z1779⟩,⟨bk49.1.2.1.1.2.2,(R (zp true [28,59,61] [] 0 0 (by decide)) u126 126),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3413,(zp false [5,20,53] [] 0 0 (by decide)),Z3413,Z3413⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(m.conC 4 (by decide)),(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),bk1.1.2.1.1.2.2⟩,⟨Z1143,(R (R (zp true [7,25,62] [] 0 0 (by decide)) u72 72) u90 90),Z1143,Z1143⟩,⟨Z2008,(zp true [21,37,62] [] 0 0 (by decide)),Z2008,Z2008⟩,⟨Z2783,(zp false [3,29] [40] 1 0 (by decide)),Z2783,Z2783⟩⟩,⟨⟨(R Z272 u14 14),(R (R (zp true [11,22] [32] 0 1 (by decide)) u76 76) u87 87),(zp false [17,29,39] [] 0 0 (by decide)),(R Z272 u14 14)⟩,⟨Z1317,(R (R (zp true [11,21,47] [] 0 0 (by decide)) u76 76) u112 112),Z1317,Z1317⟩,⟨Z2204,(R (R (R (zp true [22,47,61] [] 0 0 (by decide)) u87 87) u112 112) u126 126),Z2204,Z2204⟩,⟨Z2942,(zp false [23,53] [46] 0 1 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [25,62] [16] 1 0 (by decide)) u90 90),(zp false [23,29,30] [] 0 0 (by decide)),(R u109 (R u78 Z651 78) 109)⟩,⟨(R (R Z1540 u14 14) u32 32),(R (R (zp true [11,47,62] [] 0 0 (by decide)) u76 76) u112 112),(R (R Z1540 u14 14) u32 32),(R (R Z1540 u14 14) u32 32)⟩,⟨bk45.2.2.1.1.1,(R (zp true [26,37,47] [] 0 0 (by decide)) u112 112),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3183,(zp false [3,29,53] [] 0 0 (by decide)),Z3183,Z3183⟩⟩,⟨⟨(R u84 Z1034 84),(R (zp true [55,61] [16] 1 0 (by decide)) u126 126),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1850,(R (R (zp true [14,41,61] [] 0 0 (by decide)) u79 79) u126 126),Z1850,Z1850⟩,⟨bk113.2.1.2.1.2.2,(zp true [35,41,62] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3491,(zp false [5,24,51] [] 0 0 (by decide)),Z3491,Z3491⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 53 0 (by decide)),(zp false [9,23,33] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z1160,(R (zp true [7,35,41] [] 0 0 (by decide)) u72 72),Z1160,Z1160⟩,⟨Z2048,(zp true [21,55,62] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨Z2827,(zp false [5,53] [40] 1 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R (zp true [14,28] [32] 0 1 (by decide)) u79 79),(zp false [18,29,30] [] 0 0 (by decide)),(R (R Z348 u72 72) u79 79)⟩,⟨Z1383,(R (R (zp true [11,25,35] [] 0 0 (by decide)) u76 76) u90 90),Z1383,Z1383⟩,⟨bk107.1.2.2.1.2.1,(R (R (zp true [25,28,47] [] 0 0 (by decide)) u90 90) u112 112),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R Z2996 u90 90),(zp false [53,57] [46] 0 1 (by decide)),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R (zp true [28,47] [32] 0 1 (by decide)) u112 112),(zp false [24,29,39] [] 0 0 (by decide)),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1589,(R (zp true [14,21,59] [] 0 0 (by decide)) u79 79),Z1589,Z1589⟩,⟨bk49.1.1.1.1.2.2,(R (zp true [26,55,61] [] 0 0 (by decide)) u126 126),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨(R u64 Z3270 64),(zp false [5,6,54] [] 0 0 (by decide)),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z1065,(R (R (zp true [7,11,37] [] 0 0 (by decide)) u72 72) u76 76),Z1065,Z1065⟩,⟨Z1881,(R (zp true [21,22,37] [] 0 0 (by decide)) u87 87),Z1881,Z1881⟩,⟨(R Z2654 u20 20),(R (zp true [37,41,61] [] 0 0 (by decide)) u126 126),(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3546,(zp false [5,29,57] [] 0 0 (by decide)),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z139,(m.conC 8 (by decide)),(zp false [9,33,53] [] 0 0 (by decide)),Z139⟩,⟨(R (R Z1223 u20 20) u32 32),(R (R (zp true [7,41,47] [] 0 0 (by decide)) u72 72) u112 112),(R (R Z1223 u20 20) u32 32),(R (R Z1223 u20 20) u32 32)⟩,⟨Z2064,(R (zp true [22,26,55] [] 0 0 (by decide)) u87 87),Z2064,Z2064⟩,⟨(R u64 Z2848 64),(zp false [17,23] [46] 0 1 (by decide)),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R Z378 u16 16),(zp true [21,59] [16] 1 0 (by decide)),(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),(R Z378 u16 16)⟩,⟨(R (R Z1435 u20 20) u32 32),(R (zp true [11,28,35] [] 0 0 (by decide)) u76 76),(R (R Z1435 u20 20) u32 32),(R (R Z1435 u20 20) u32 32)⟩,⟨bk43.2.1.2.2.2.2,(R (zp true [25,37,59] [] 0 0 (by decide)) u90 90),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3047,(zp false [3,9,24] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [35,62] [16] 1 0 (by decide)),(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (R (zp true [14,25,47] [] 0 0 (by decide)) u79 79) u90 90) u112 112),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.1.1.1,(zp true [28,37,62] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3328,(zp false [5,17,30] [] 0 0 (by decide)),Z3328,Z3328⟩⟩,⟨⟨Z1100,(R (R (zp true [7,21,22] [] 0 0 (by decide)) u72 72) u87 87),Z1100,Z1100⟩,⟨Z1943,(R (zp true [21,25,59] [] 0 0 (by decide)) u90 90),Z1943,Z1943⟩,⟨Z2675,(R (zp true [38,47,59] [] 0 0 (by decide)) u112 112),Z2675,Z2675⟩,⟨Z3598,(zp false [6,18,29] [] 0 0 (by decide)),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 38 1 (by decide)),(zp false [6,29,53] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z1128,(R (R (R (zp true [7,22,61] [] 0 0 (by decide)) u72 72) u87 87) u126 126),Z1128,Z1128⟩,⟨Z1986,(zp true [21,35,38] [] 0 0 (by decide)),Z1986,Z1986⟩,⟨Z2754,(R (R (zp true [47,55,61] [] 0 0 (by decide)) u112 112) u126 126),Z2754,Z2754⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (zp true [7,35] [32] 0 1 (by decide)) u72 72),(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),bk65.2.2.1.2.1.1⟩,⟨(R Z1304 u90 90),(R (R (zp true [11,14,41] [] 0 0 (by decide)) u76 76) u79 79),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp true [22,38,41] [] 0 0 (by decide)) u87 87),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2889,(zp false [20,39] [40] 1 0 (by decide)),Z2889,Z2889⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [25,26] [16] 1 0 (by decide)) u90 90),(R (zp false [23,24,27] [] 0 0 (by decide)) u92 92),bk107.1.1.2.1.2.1⟩,⟨Z1510,(R (zp true [11,38,55] [] 0 0 (by decide)) u76 76),Z1510,Z1510⟩,⟨bk109.2.1.1.2.1,(R (R (zp true [25,61,62] [] 0 0 (by decide)) u90 90) u126 126),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨bk109.2.2.2.2.2.2,(zp false [3,24,29] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R u84 Z971 84),(R (zp true [47,55] [16] 0 0 (by decide)) u112 112),(zp false [29,53,54] [] 0 0 (by decide)),(R u84 Z971 84)⟩,⟨Z1784,(R (zp true [14,37,41] [] 0 0 (by decide)) u79 79),Z1784,Z1784⟩,⟨bk113.1.2.1.2.2.1,(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3433,(R (zp false [5,23,27] [] 0 0 (by decide)) u92 92),Z3433,Z3433⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 47 4 (by decide)),(zp false [9,20,23] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨Z1147,(R (zp true [7,26,55] [] 0 0 (by decide)) u72 72),Z1147,Z1147⟩,⟨Z2022,(R (zp true [21,38,61] [] 0 0 (by decide)) u126 126),Z2022,Z2022⟩,⟨Z2787,(zp false [5,9] [46] 0 1 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R u78 Z290 78),(R (R (zp true [11,47] [16] 1 0 (by decide)) u76 76) u112 112),(zp false [17,29,57] [] 0 0 (by decide)),(R u78 Z290 78)⟩,⟨Z1321,(R (zp true [11,21,62] [] 0 0 (by decide)) u76 76),Z1321,Z1321⟩,⟨bk43.2.1.1.1.1,(R (zp true [22,55,62] [] 0 0 (by decide)) u87 87),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2958,(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),Z2958,Z2958⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),(zp false [23,29,53] [] 0 0 (by decide)),bk109.1.1.1.2.2.1⟩,⟨(R (R Z1545 u14 14) u32 32),(R (R (zp true [11,59,61] [] 0 0 (by decide)) u76 76) u126 126),(R (R Z1545 u14 14) u32 32),(R (R Z1545 u14 14) u32 32)⟩,⟨bk45.2.1.2.1.2.1,(R (zp true [26,38,47] [] 0 0 (by decide)) u112 112),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3237,(zp false [3,33,39] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨(R (R u84 Z1039 84) u92 92),(R (zp true [59,61] [16] 1 0 (by decide)) u126 126),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1859,(R (R (R (zp true [14,47,61] [] 0 0 (by decide)) u79 79) u112 112) u126 126),Z1859,Z1859⟩,⟨bk113.2.1.1.2.2.1,(R (zp true [35,47,62] [] 0 0 (by decide)) u112 112),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,⟨Z3498,(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 53 5 (by decide)),(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),bk1.2.1.2.1.1⟩,⟨Z1164,(R (zp true [7,35,62] [] 0 0 (by decide)) u72 72),Z1164,Z1164⟩,⟨Z2052,(R (R (zp true [22,25,26] [] 0 0 (by decide)) u87 87) u90 90),Z2052,Z2052⟩,⟨(R Z2836 u87 87),(zp false [6,29] [40] 1 0 (by decide)),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z354,(R (R (zp true [14,47] [16] 1 0 (by decide)) u79 79) u112 112),(zp false [18,29,53] [] 0 0 (by decide)),Z354⟩,⟨Z1403,(R (R (zp true [11,25,55] [] 0 0 (by decide)) u76 76) u90 90),Z1403,Z1403⟩,⟨bk107.2.1.1.2.1.1,(R (zp true [25,28,62] [] 0 0 (by decide)) u90 90),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨bk43.2.2.2.2.1.2,(zp false [3,5,24] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R u78 Z717 78),(zp true [28,59] [32] 0 1 (by decide)),(zp false [24,33,51] [] 0 0 (by decide)),(R u78 Z717 78)⟩,⟨(R Z1594 u32 32),(R (R (zp true [14,22,26] [] 0 0 (by decide)) u79 79) u87 87),(R Z1594 u32 32),(R Z1594 u32 32)⟩,⟨bk49.1.1.2.1.2.2,(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨(R u64 Z3278 64),(zp false [5,9,24] [] 0 0 (by decide)),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z1077,(R (R (zp true [7,11,55] [] 0 0 (by decide)) u72 72) u76 76),Z1077,Z1077⟩,⟨Z1886,(R (zp true [21,22,55] [] 0 0 (by decide)) u87 87),Z1886,Z1886⟩,⟨(R u84 Z2663 84),(R (R (zp true [37,47,61] [] 0 0 (by decide)) u112 112) u126 126),(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3553,(zp false [5,53,54] [] 0 0 (by decide)),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z159,(zb 61 1 (by decide)),(zp false [17,18,29] [] 0 0 (by decide)),Z159⟩,⟨(R u96 (R u84 Z1238 84) 96),(R (zp true [7,41,62] [] 0 0 (by decide)) u72 72),(R u96 (R u84 Z1238 84) 96),(R u96 (R u84 Z1238 84) 96)⟩,⟨Z2068,(R (zp true [22,28,38] [] 0 0 (by decide)) u87 87),Z2068,Z2068⟩,⟨(R u64 Z2854 64),(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [22,25] [16] 1 0 (by decide)) u87 87) u90 90),(zp false [20,24,57] [] 0 0 (by decide)),bk65.2.2.2.2.2.1⟩,⟨Z1468,(R (zp true [11,28,55] [] 0 0 (by decide)) u76 76),Z1468,Z1468⟩,⟨bk43.2.2.1.1.1,(R (zp true [25,38,59] [] 0 0 (by decide)) u90 90),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R u64 Z3065 64),(zp false [3,17,29] [] 0 0 (by decide)),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z883,(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),(zp false [29,30,39] [] 0 0 (by decide)),Z883⟩,⟨Z1742,(R (R (zp true [14,25,62] [] 0 0 (by decide)) u79 79) u90 90),Z1742,Z1742⟩,⟨bk113.1.2.1.1.2.1,(zp true [28,38,62] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3353,(zp false [5,17,57] [] 0 0 (by decide)),Z3353,Z3353⟩⟩,⟨⟨Z1104,(R (zp true [7,21,35] [] 0 0 (by decide)) u72 72),Z1104,Z1104⟩,⟨Z1958,(zp true [21,26,35] [] 0 0 (by decide)),Z1958,Z1958⟩,⟨bk49.2.2.1.2.1,(R (zp true [38,55,61] [] 0 0 (by decide)) u126 126),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,⟨Z3604,(zp false [6,20,29] [] 0 0 (by decide)),Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 39 2 (by decide)),(zp false [6,30,54] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z1133,(R (R (zp true [7,25,35] [] 0 0 (by decide)) u72 72) u90 90),Z1133,Z1133⟩,⟨Z1991,(zp true [21,35,59] [] 0 0 (by decide)),Z1991,Z1991⟩,⟨Z2764,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u112 112) u126 126),Z2764,Z2764⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [7,55] [32] 0 1 (by decide)) u72 72),(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),bk65.2.1.2.2.2.2⟩,⟨Z1309,(R (R (R (zp true [11,14,61] [] 0 0 (by decide)) u76 76) u79 79) u126 126),Z1309,Z1309⟩,⟨Z2177,(R (R (zp true [22,38,61] [] 0 0 (by decide)) u87 87) u126 126),Z2177,Z2177⟩,⟨Z2893,(zp false [20,57] [40] 1 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R Z586 u16 16),(R (zp true [25,41] [32] 0 1 (by decide)) u90 90),(zp false [23,24,51] [] 0 0 (by decide)),(R Z586 u16 16)⟩,⟨Z1516,(R (R (zp true [11,41,47] [] 0 0 (by decide)) u76 76) u112 112),Z1516,Z1516⟩,⟨bk109.1.2.2.1.1,(zp true [26,28,59] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨bk109.2.2.1.2.1,(zp false [3,24,53] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R u84 Z1018 84),(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp true [14,37,61] [] 0 0 (by decide)) u79 79) u126 126),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.1.1.1,(zp true [35,37,62] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3460,(zp false [5,23,39] [] 0 0 (by decide)),Z3460,Z3460⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 48 1 (by decide)),(zp false [9,20,33] [] 0 0 (by decide)),bk65.1.2.1.2.1.2⟩,⟨Z1152,(R (zp true [7,28,41] [] 0 0 (by decide)) u72 72),Z1152,Z1152⟩,⟨Z2029,(R (zp true [21,41,61] [] 0 0 (by decide)) u126 126),Z2029,Z2029⟩,⟨Z2808,(zp false [5,20] [46] 0 1 (by decide)),Z2808,Z2808⟩⟩,⟨⟨Z300,(R (R (zp true [11,61] [16] 1 0 (by decide)) u76 76) u126 126),(zp false [17,53,54] [] 0 0 (by decide)),Z300⟩,⟨Z1325,(R (R (zp true [11,22,38] [] 0 0 (by decide)) u76 76) u87 87),Z1325,Z1325⟩,⟨bk43.1.2.1.2.2.1,(R (zp true [25,26,28] [] 0 0 (by decide)) u90 90),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z2968,(zp false [29,51] [40] 1 0 (by decide)),Z2968,Z2968⟩⟩,⟨⟨(R u78 Z702 78),(R (zp true [26,61] [16] 1 0 (by decide)) u126 126),(zp false [23,30,57] [] 0 0 (by decide)),(R u78 Z702 78)⟩,⟨(R u96 (R u78 Z1559 78) 96),(R (R (zp true [14,21,25] [] 0 0 (by decide)) u79 79) u90 90),(R u96 (R u78 Z1559 78) 96),(R u96 (R u78 Z1559 78) 96)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨(R Z3260 u128 128),(zp false [3,39,54] [] 0 0 (by decide)),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z1044,(R (zp true [61,62] [16] 1 0 (by decide)) u126 126),Z1044,Z1044⟩,⟨Z1869,(R (zp true [14,55,62] [] 0 0 (by decide)) u79 79),Z1869,Z1869⟩,⟨bk113.2.1.1.1.2.1,(R (zp true [35,59,61] [] 0 0 (by decide)) u126 126),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3505,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(m.conC 9 (by decide)),(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),bk65.2.1.1.2.2.2⟩,⟨Z1168,(R (R (zp true [7,37,61] [] 0 0 (by decide)) u72 72) u126 126),Z1168,Z1168⟩,⟨Z2056,(R (R (zp true [22,25,55] [] 0 0 (by decide)) u87 87) u90 90),Z2056,Z2056⟩,⟨Z2840,(zp false [9,17] [46] 0 1 (by decide)),Z2840,Z2840⟩⟩,⟨⟨Z360,(R (R (zp true [14,61] [16] 1 0 (by decide)) u79 79) u126 126),(zp false [20,23,24] [] 0 0 (by decide)),Z360⟩,⟨(R Z1409 u92 92),(R (zp true [11,26,28] [] 0 0 (by decide)) u76 76),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk107.2.1.1.2.1.2,(R (zp true [25,35,55] [] 0 0 (by decide)) u90 90),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk107.2.2.2.2.1.2,(zp false [3,6,20] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R Z747 u16 16),(zp true [28,62] [32] 0 1 (by decide)),(zp false [24,51,53] [] 0 0 (by decide)),(R Z747 u16 16)⟩,⟨Z1611,(R (R (zp true [14,22,59] [] 0 0 (by decide)) u79 79) u87 87),Z1611,Z1611⟩,⟨bk113.1.1.1.2.1,(zp true [28,35,55] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3318,(zp false [5,9,51] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨(R Z1091 u87 87),(R (R (R (zp true [7,14,22] [] 0 0 (by decide)) u72 72) u79 79) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1890,(R (zp true [21,25,26] [] 0 0 (by decide)) u90 90),Z1890,Z1890⟩,⟨(R u84 Z2667 84),(zp true [37,55,62] [] 0 0 (by decide)),(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3572,(zp false [6,9,53] [] 0 0 (by decide)),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(zb 62 2 (by decide)),(zp false [17,20,29] [] 0 0 (by decide)),(R Z166 u20 20)⟩,⟨Z1254,(R (R (zp true [7,47,62] [] 0 0 (by decide)) u72 72) u112 112),Z1254,Z1254⟩,⟨Z2078,(R (R (zp true [22,28,61] [] 0 0 (by decide)) u87 87) u126 126),Z2078,Z2078⟩,⟨(R u64 Z2860 64),(zp false [17,53] [46] 0 1 (by decide)),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z459,(R (zp true [22,35] [32] 0 1 (by decide)) u87 87),(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),Z459⟩,⟨Z1490,(R (zp true [11,35,38] [] 0 0 (by decide)) u76 76),Z1490,Z1490⟩,⟨(R (R Z2294 u76 76) u112 112),(R (zp true [25,41,55] [] 0 0 (by decide)) u90 90),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3080,(zp false [3,20,23] [] 0 0 (by decide)),Z3080,Z3080⟩⟩,⟨⟨(R Z907 u20 20),(zp true [37,62] [32] 0 1 (by decide)),(zp false [29,33,39] [] 0 0 (by decide)),(R Z907 u20 20)⟩,⟨Z1756,(R (R (zp true [14,26,61] [] 0 0 (by decide)) u79 79) u126 126),Z1756,Z1756⟩,⟨bk49.1.2.1.2.2.2,(zp true [28,41,62] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3373,(zp false [5,18,54] [] 0 0 (by decide)),Z3373,Z3373⟩⟩,⟨⟨Z1108,(R (R (zp true [7,21,47] [] 0 0 (by decide)) u72 72) u112 112),Z1108,Z1108⟩,⟨Z1967,(zp true [21,26,55] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨bk113.2.2.1.1.1,(R (zp true [38,61,62] [] 0 0 (by decide)) u126 126),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,⟨Z3620,(R (zp false [6,23,27] [] 0 0 (by decide)) u92 92),Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
