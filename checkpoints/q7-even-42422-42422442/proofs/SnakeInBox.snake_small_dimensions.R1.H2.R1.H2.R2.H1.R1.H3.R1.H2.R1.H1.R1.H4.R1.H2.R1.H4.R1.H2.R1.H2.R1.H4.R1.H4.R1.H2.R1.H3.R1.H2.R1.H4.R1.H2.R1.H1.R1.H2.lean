import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s10859 : Store4 := (node (node (node (node (node (lf 90119) (lf 13893181639) (lf 3391803) (lf 1062957271447273484)) (node (lf 44531361882121) (lf 679959) (lf 13423370312) (lf 44531361882121)) (node (lf 303139) (lf 1925349) (lf 113260301500446) (lf 303139)) (node (lf 1089971177395601554) (lf 13724918087124272316500) (lf 13422788680) (lf 1089971177395601554))) (node (node (lf 4630683653) (lf 5167996939) (lf 3359055) (lf 1062946279820984368)) (node (lf 10182981044251920580612) (lf 6510288921) (lf 9664151568) (lf 10182981044251920580612)) (node (lf 1384489) (lf 15906676933) (lf 13690830892) (lf 1384489)) (node (lf 9076653868811560468630) (lf 1121531562716496056) (lf 116009886015530) (lf 9076653868811560468630))) (node (node (lf 22541666230281) (lf 1071970524325265550) (lf 3539297) (lf 8707691961886615994416)) (node (lf 12282224791) (lf 104576584825608356753915930) (lf 92369177608216) (lf 12282224791)) (node (lf 128104447385737) (lf 13282196222757367775272) (lf 12214288438) (lf 128104447385737)) (node (lf 11585104751532957909018) (lf 3187075) (lf 87970057125896) (lf 11585104751532957909018))) (node (node (lf 11476885643) (lf 123709085556937) (lf 9663963152) (lf 11476885643)) (node (lf 1319061) (lf 1810645) (lf 10201563160) (lf 1319061)) (node (lf 59926403915789) (lf 16040943787) (lf 1015866) (lf 59926403915789)) (node (lf 565315) (lf 3424537) (lf 114359947362316) (lf 565315)))) (node (node (node (lf 1106053) (lf 99135754527527676485877828) (lf 3506497) (lf 1062937482922655764)) (node (lf 10035389090457605734408) (lf 1777863) (lf 15033720928) (lf 10035389090457605734408)) (node (lf 1351843) (lf 7852597349) (lf 1116979577328959518) (lf 1351843)) (node (lf 16443138213) (lf 16712114389) (lf 13691224140) (lf 16443138213))) (node (node (lf 13221568645) (lf 59928551661581) (lf 3375445) (lf 6494019616045590200356)) (node (lf 1253525) (lf 15101272277) (lf 109960827043856) (lf 1253525)) (node (lf 57728185999399) (lf 7047274535) (lf 1117009263874179116) (lf 57728185999399)) (node (lf 66524279136281) (lf 2056435) (lf 950352989795991572) (lf 66524279136281))) (node (node (lf 79790579942186610048679940) (lf 53331750412361) (lf 3309929) (lf 79790579942186610048679940)) (node (lf 48932092846101) (lf 2056403) (lf 10201022488) (lf 48932092846101)) (node (lf 32438747504683) (lf 136904835899593) (lf 136351656640566) (lf 32438747504683)) (node (lf 35738356244535) (lf 3326211) (lf 882793497022201864) (lf 35738356244535))) (node (node (lf 25840603766799) (lf 696403) (lf 10939990040) (lf 25840603766799)) (node (lf 10551960982613777399822) (lf 778271) (lf 10603577374) (lf 10551960982613777399822)) (node (lf 35737416622125) (lf 130307833233612) (lf 13690830912) (lf 35737416622125)) (node (lf 1613893) (lf 3473695) (lf 765702099425329164) (lf 1613893)))) (node (node (node (lf 1597575) (lf 114912455598217) (lf 3260741) (lf 765703206855852070)) (node (lf 97317584773257) (lf 2023635) (lf 1597564) (lf 97317584773257)) (node (lf 10773348921001831055364) (lf 7852564549) (lf 11274813480) (lf 10773348921001831055364)) (node (lf 1351829) (lf 2039929) (lf 1117005965608026190) (lf 1351829))) (node (node (lf 1006706695) (lf 990906280989769924) (lf 3359067) (lf 7010555471708161441828)) (node (lf 1237015) (lf 16711950553) (lf 113259361976336) (lf 1237015)) (node (lf 97318121824421) (lf 15638257863) (lf 112155286831150) (lf 97318121824421)) (node (lf 12416639145) (lf 16779231470) (lf 950356289807319082) (lf 12416639145))) (node (node (lf 110511187435657) (lf 44535388905489) (lf 3277173) (lf 110511187435657)) (node (lf 6789122479188201341064) (lf 6510321749) (lf 109961363914776) (lf 6789122479188201341064)) (node (lf 26941055131661) (lf 7315742763) (lf 524346) (lf 26941055131661)) (node (lf 35738356146207) (lf 3375377) (lf 87970862497804) (lf 35738356146207))) (node (node (lf 87420906365067) (lf 1728659) (lf 107212987924510) (lf 87420906365067)) (node (lf 855771900802187414) (lf 123709823844512) (lf 10603675678) (lf 855771900802187414)) (node (lf 26941055115281) (lf 1957999) (lf 15033172032) (lf 26941055115281)) (node (lf 97926681115943859833552900) (lf 3260709) (lf 1062939679260966924) (lf 97926681115943859833552900)))) (node (node (node (lf 2483101701) (lf 8560262142083443769480) (lf 3457353) (lf 882798996190953514)) (node (lf 1220629) (lf 6510288981) (lf 92368640737296) (lf 1220629)) (node (lf 88859811120682653817520134) (lf 16443580645) (lf 11275305000) (lf 88859811120682653817520134)) (node (lf 31339772796967) (lf 1121531563521933528) (lf 1117009264142909524) (lf 31339772796967))) (node (node (lf 11208302727) (lf 100949364644900102929465358) (lf 3375457) (lf 6789194546121779052586)) (node (lf 10671562903) (lf 16711884953) (lf 9664692240) (lf 10671562903)) (node (lf 128104984289447) (lf 13282196222757368004680) (lf 1117004865827602478) (lf 128104984289447)) (node (lf 16711622825) (lf 8389599297) (lf 950373881993625642) (lf 16711622825))) (node (node (lf 7379454317793767399556) (lf 123709085573325) (lf 3219847) (lf 7379454317793767399556)) (node (lf 3959676955) (lf 8389369933) (lf 9150539907251877609496) (lf 3959676955)) (node (lf 59926403964941) (lf 16846266603) (lf 112158508154938) (lf 59926403964941)) (node (lf 12819292319) (lf 3195157) (lf 96767761055756) (lf 12819292319))) (node (node (lf 927828394321764486) (lf 134704470204565) (lf 13087719478) (lf 927828394321764486)) (node (lf 15100813471) (lf 827459) (lf 109961766567966) (lf 15100813471)) (node (lf 1450128) (lf 7852679219) (lf 1015872) (lf 1450128)) (node (lf 8412670172895966150788) (lf 3359023) (lf 1062942977795899404) (lf 8412670172895966150788))))) (node (node (node (node (lf 155655) (lf 1646665) (lf 3350935) (lf 6494019603950962294798)) (node (lf 44533509398541) (lf 581655) (lf 13691805772) (lf 44533509398541)) (node (lf 319523) (lf 1925351) (lf 123155906297886) (lf 319523)) (node (lf 1515699) (lf 13724936101522781798484) (lf 1117002667073142856) (lf 1515699))) (node (node (lf 4630814725) (lf 99740291179273090748661770) (lf 3440975) (lf 1044932980823097394)) (node (lf 1243039678052057092) (lf 8120901705) (lf 918813493921579024) (lf 1243039678052057092)) (node (lf 31338833174565) (lf 16443547845) (lf 1117004865827602476) (lf 31338833174565)) (node (lf 1515577) (lf 1121530463204868280) (lf 950352988990685192) (lf 1515577))) (node (node (lf 40133852274697) (lf 1712209) (lf 3309923) (lf 8707746005082144538672)) (node (lf 1253401) (lf 1810643) (lf 10200907800) (lf 1253401)) (node (lf 128105521225897) (lf 13282196222757233557544) (lf 12214337590) (lf 128105521225897)) (node (lf 11585104751532957843482) (lf 3285391) (lf 792708304429219848) (lf 11585104751532957843482))) (node (node (lf 42334217707533) (lf 123709085556881) (lf 10939924496) (lf 42334217707533)) (node (lf 120957017735316) (lf 1810637) (lf 1116976278794076184) (lf 120957017735316)) (node (lf 91276186993368266130636814) (lf 16846250155) (lf 136347764326458) (lf 91276186993368266130636814)) (node (lf 614467) (lf 3359007) (lf 127554087092236) (lf 614467)))) (node (node (node (lf 1138821) (lf 99135754527527676485877768) (lf 3547567) (lf 8707655917696434176020)) (node (lf 97316511015049) (lf 2023641) (lf 15033983072) (lf 97316511015049)) (node (lf 1368227) (lf 7047258181) (lf 11274649640) (lf 1368227)) (node (lf 1515685) (lf 2040055) (lf 1117004866096398412) (lf 1515685))) (node (node (lf 11074183301) (lf 100344827939109294114947140) (lf 3391829) (lf 6789167521225479897124)) (node (lf 14295441557) (lf 16711885013) (lf 112159850332176) (lf 14295441557)) (node (lf 31338833158153) (lf 7986798631) (lf 15033172012) (lf 31338833158153)) (node (lf 35737953443865) (lf 2056427) (lf 116009886548010) (lf 35737953443865))) (node (node (lf 79791760605864921497911300) (lf 44535523123217) (lf 3342697) (lf 79791760605864921497911300)) (node (lf 10330573011789929414664) (lf 2056395) (lf 918817891968090136) (lf 10330573011789929414664)) (node (lf 11476942986) (lf 136904835899561) (lf 12214829110) (lf 11476942986)) (node (lf 35738356244527) (lf 3178761) (lf 1062937482117349384) (lf 35738356244527))) (node (node (lf 43432789811215) (lf 1745107) (lf 13087473688) (lf 43432789811215)) (node (lf 10551960982613777367054) (lf 12986944728738600517712) (lf 7527091324072197799966) (lf 10551960982613777367054)) (node (lf 26941189365777) (lf 15906717924) (lf 112158508154944) (lf 26941189365777)) (node (lf 46734412161093) (lf 3522847) (lf 792723697592205324) (lf 46734412161093)))) (node (node (node (lf 7158066364012550996100) (lf 128106595131529) (lf 3293509) (lf 792727003643379754)) (node (lf 114909770817673) (lf 1728663) (lf 83572547584016) (lf 114909770817673)) (node (lf 1026913085091496068) (lf 7852564517) (lf 112161460944936) (lf 1026913085091496068)) (node (lf 2007205) (lf 8121131113) (lf 123159530176596) (lf 2007205))) (node (node (lf 2617319431) (lf 1062970472298815690) (lf 3391835) (lf 8707655926492527198244)) (node (lf 2080579607) (lf 15101272217) (lf 116557896908816) (lf 2080579607)) (node (lf 92919941079177) (lf 15638257831) (lf 123151745286190) (lf 92919941079177)) (node (lf 16711622839) (lf 16779231422) (lf 950357389318963242) (lf 16711622839))) (node (node (lf 110512261177481) (lf 53331750395921) (lf 3309941) (lf 110512261177481)) (node (lf 7969822190145161576596) (lf 6510321741) (lf 112160387203096) (lf 7969822190145161576596)) (node (lf 59926672416811) (lf 8255266859) (lf 13422362682) (lf 59926672416811)) (node (lf 34638576148527) (lf 3457297) (lf 90170691190796) (lf 34638576148527))) (node (node (lf 87420906365063) (lf 1744981) (lf 1335340) (lf 87420906365063)) (node (lf 855771350710796430) (lf 123709823778976) (lf 918821190502973470) (lf 855771350710796430)) (node (lf 35737416605713) (lf 16040943823) (lf 1117015860944044096) (lf 35737416605713)) (node (lf 8412670172896167502018) (lf 3309861) (lf 792726996127137804) (lf 8412670172896167502018)))) (node (node (node (lf 4630585349) (lf 1663051) (lf 3342667) (lf 1044928582776586282)) (node (lf 46730922074131) (lf 5973385289) (lf 9664036880) (lf 46730922074131)) (node (lf 819747502366670982) (lf 15638241477) (lf 376876) (lf 819747502366670982)) (node (lf 9076653869361651925142) (lf 1121531563521933496) (lf 136354475212896) (lf 9076653869361651925142))) (node (node (lf 11208351879) (lf 100949364644900102929432590) (lf 3440993) (lf 7010555475006696325162)) (node (lf 12282175639) (lf 761931) (lf 7526983234382605828120) (lf 12282175639)) (node (lf 101716705222821) (lf 13282196222757368004648) (lf 13825065006) (lf 101716705222821)) (node (lf 16711622809) (lf 8389402689) (lf 1044951123436044330) (lf 16711622809))) (node (node (lf 1006739467) (lf 114912858316945) (lf 3416479) (lf 1006739467)) (node (lf 1302683) (lf 15101305045) (lf 954846692208443416) (lf 1302683)) (node (lf 26941055082509) (lf 15906726091) (lf 13825065018) (lf 26941055082509)) (node (lf 12819284126) (lf 3277077) (lf 97867272699916) (lf 12819284126))) (node (node (lf 1187857) (lf 8117540287063797563540) (lf 1597498) (lf 1187857)) (node (lf 10805780625) (lf 942183) (lf 112160789856286) (lf 10805780625)) (node (lf 11879645328) (lf 2007157) (lf 112163608428616) (lf 11879645328)) (node (lf 5302198343) (lf 3408175) (lf 855780690384781324) (lf 5302198343))))) (node (node (node (node (lf 155659) (lf 57729796874309) (lf 3375425) (lf 765699907515662356)) (node (lf 10035389090457605750796) (lf 103367511432038938879508502) (lf 13826023502) (lf 10035389090457605750796)) (node (lf 352291) (lf 8929278100447367282850) (lf 136350046027806) (lf 352291)) (node (lf 1466533) (lf 16712114419) (lf 116561923440716) (lf 1466533))) (node (node (lf 10000343173) (lf 13893214411) (lf 3457359) (lf 1044936279357980728)) (node (lf 1243039678253408260) (lf 5973286937) (lf 1008885487811166224) (lf 1243039678253408260)) (node (lf 22542605918217) (lf 16443547813) (lf 13825065004) (lf 22542605918217)) (node (lf 35737953558553) (lf 2056315) (lf 116009885581324) (lf 35737953558553))) (node (node (lf 40134926016521) (lf 44535523156041) (lf 3178857) (lf 9003074054247129382960)) (node (lf 31337759301653) (lf 2056413) (lf 1116976278525018136) (lf 31337759301653)) (node (lf 8560118009301034123428) (lf 136904835915977) (lf 116560447045686) (lf 8560118009301034123428)) (node (lf 94905178124557991190806554) (lf 3293443) (lf 765699906710355976) (lf 94905178124557991190806554))) (node (node (lf 42334217674757) (lf 123709085524113) (lf 9664225296) (lf 42334217674757)) (node (lf 10551960965571011592206) (lf 794719) (lf 918821190502809630) (lf 10551960965571011592206)) (node (lf 91277957943850287122137102) (lf 1941613) (lf 918844280247222336) (lf 91277957943850287122137102)) (node (lf 1614019) (lf 3408159) (lf 129753110380556) (lf 1614019)))) (node (node (node (lf 1138823) (lf 99135754527527676485861384) (lf 3178821) (lf 8707745989688981749780)) (node (lf 97317584773263) (lf 1777815) (lf 16644595832) (lf 97317584773263)) (node (lf 1400995) (lf 7047258149) (lf 100066832859176) (lf 1400995)) (node (lf 1515669) (lf 16712130743) (lf 136353267253326) (lf 1515669))) (node (node (lf 13221666949) (lf 100344827939109294114897932) (lf 3473749) (lf 7010528450110397169700)) (node (lf 1220741) (lf 14564368537) (lf 9150503874056812068880) (lf 1220741)) (node (lf 31339370061833) (lf 6912794663) (lf 16643981356) (lf 31339370061833)) (node (lf 66524816023577) (lf 8389566573) (lf 950352990869733412) (lf 66524816023577))) (node (node (lf 79791760605869319544422404) (lf 53331750412305) (lf 3285391) (lf 79791760605869319544422404)) (node (lf 10330573028832560988180) (lf 2056347) (lf 1008889885857677336) (lf 10330573028832560988180)) (node (lf 15704875170) (lf 136904835670185) (lf 112155286831162) (lf 15704875170)) (node (lf 35738356244511) (lf 3211529) (lf 6494019600652427411464) (lf 35738356244511))) (node (node (lf 43433863553039) (lf 1728707) (lf 107212585271320) (lf 43433863553039)) (node (lf 105014166282383) (lf 123709823844560) (lf 100066161770526) (lf 105014166282383)) (node (lf 35737416622097) (lf 15906717900) (lf 13825065024) (lf 35737416622097)) (node (lf 97926681079912863791333380) (lf 3178789) (lf 828752495148040204) (lf 97926681079912863791333380)))) (node (node (node (lf 872488965) (lf 128107132035209) (lf 3408201) (lf 801734202898137130)) (node (lf 114910844559497) (lf 2023575) (lf 7526983229984559317008) (lf 114910844559497)) (node (lf 1368103) (lf 6778560549) (lf 9150539916047970631720) (lf 1368103)) (node (lf 2007189) (lf 66528306077753) (lf 136353669906516) (lf 2007189))) (node (node (lf 2617368583) (lf 1062970472097464516) (lf 3490139) (lf 8707691955289546227748)) (node (lf 3691192343) (lf 16711885001) (lf 123154966773776) (lf 3691192343)) (node (lf 128104447402149) (lf 16040911015) (lf 524334) (lf 128104447402149)) (node (lf 136901614297257) (lf 16510730430) (lf 950360687853895722) (lf 136901614297257))) (node (node (lf 7379382255801213173892) (lf 53331750363153) (lf 3449251) (lf 7379382255801213173892)) (node (lf 7969822186296669536392) (lf 6241820749) (lf 918817895189413912) (lf 7969822186296669536392)) (node (lf 24741897609229) (lf 7181262891) (lf 13690830906) (lf 24741897609229)) (node (lf 34638576082975) (lf 3522833) (lf 91270202834956) (lf 34638576082975))) (node (node (lf 711647915559436422) (lf 64327135043605) (lf 1597484) (lf 711647915559436422)) (node (lf 10805829785) (lf 123709555343520) (lf 1008893184392560670) (lf 10805829785)) (node (lf 35737416572945) (lf 16040911055) (lf 123153624596544) (lf 35737416572945)) (node (lf 7822338331541218279556) (lf 3326245) (lf 828755793682972684) (lf 7822338331541218279556)))) (node (node (node (lf 2483134469) (lf 5302231115) (lf 3375437) (lf 1062942981286101034)) (node (lf 46730922074117) (lf 5973385241) (lf 100065222246416) (lf 46730922074117)) (node (lf 1035920284480454790) (lf 15638241445) (lf 524332) (lf 1035920284480454790)) (node (lf 9076626847213796245654) (lf 1121531563521802424) (lf 15033401440) (lf 9076626847213796245654))) (node (node (lf 1122313) (lf 1071971074416656582) (lf 3490145) (lf 8707655929791062081578)) (node (lf 10671546515) (lf 614427) (lf 86871619387416) (lf 10671546515)) (node (lf 97318121808009) (lf 13282128667113555558440) (lf 15033172014) (lf 97318121808009)) (node (lf 11584834533905444192282) (lf 8120967233) (lf 1062965521945559082) (lf 11584834533905444192282))) (node (node (lf 5033517067) (lf 123709085573321) (lf 3506557) (lf 5033517067)) (node (lf 10671579275) (lf 15101305037) (lf 123155503644696) (lf 10671579275)) (node (lf 59926672416805) (lf 16846282987) (lf 15033172026) (lf 59926672416805)) (node (lf 4362543153) (lf 3293461) (lf 101165807632396) (lf 4362543153))) (node (node (lf 9346855575561) (lf 9003002018649834406036) (lf 1335360) (lf 9346855575561)) (node (lf 15100813465) (lf 106994141370981130044981282) (lf 9150503881753393463326) (lf 15100813465)) (node (lf 1466419) (lf 68727597867093) (lf 123158724870216) (lf 1466419)) (node (lf 6912811079) (lf 3162419) (lf 1062946276330831884) (lf 6912811079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 57729259970569) (lf 3440961) (lf 1044923084413141012)) (node (lf 10035389090457605750792) (lf 1777875) (lf 116561319788628) (lf 10035389090457605750792)) (node (lf 417827) (lf 7315726437) (lf 10604216350) (lf 417827)) (node (lf 2007219) (lf 16712114405) (lf 136353133035596) (lf 2007219))) (node (node (lf 11074084997) (lf 44535388872717) (lf 3539279) (lf 1099005863165591656)) (node (lf 1220755) (lf 8120901657) (lf 9664200720) (lf 1220755)) (node (lf 31338833174537) (lf 15369543845) (lf 14227767340) (lf 31338833174537)) (node (lf 31339772715033) (lf 8389615675) (lf 950352989393338382) (lf 31339772715033))) (node (node (lf 40134926082057) (lf 44535523155985) (lf 3211625) (lf 40134926082057)) (node (lf 31337759285257) (lf 1728715) (lf 100065759117336) (lf 31337759285257)) (node (lf 8560118009301034107016) (lf 136904835915945) (lf 123157516910646) (lf 8560118009301034107016)) (node (lf 1564735) (lf 3318163) (lf 792721504474628104) (lf 1564735))) (node (node (lf 1171471) (lf 1728595) (lf 13087408144) (lf 1171471)) (node (lf 10551960982613777399830) (lf 778319) (lf 10603560990) (lf 10551960982613777399830)) (node (lf 26941189365801) (lf 68726792233005) (lf 13422362688) (lf 26941189365801)) (node (lf 1630403) (lf 3440927) (lf 134151156957196) (lf 1630403)))) (node (node (node (lf 1335431) (lf 128107132035269) (lf 3195205) (lf 765702107344224292)) (node (lf 114910844559503) (lf 1728711) (lf 1335420) (lf 114910844559503)) (node (lf 1466531) (lf 7315693637) (lf 918826688061112360) (lf 1466531)) (node (lf 2007225) (lf 2023607) (lf 13825441870) (lf 2007225))) (node (node (lf 13221798021) (lf 130306155323589) (lf 3473751) (lf 8707628904894762926116)) (node (lf 1745045) (lf 15101272265) (lf 918813497142902800) (lf 1745045)) (node (lf 57728185999369) (lf 16040927463) (lf 1015852) (lf 57728185999369)) (node (lf 11511308765289750265880) (lf 14020088513050675347548) (lf 950352991003951142) (lf 11511308765289750265880))) (node (node (lf 92919001391241) (lf 53331750395977) (lf 3482023) (lf 92919001391241)) (node (lf 10330573028832560988168) (lf 1126020867216195738) (lf 10201071640) (lf 10330573028832560988168)) (node (lf 26941055131685) (lf 1049465172316979368) (lf 123151745286202) (lf 26941055131685)) (node (lf 35738356211743) (lf 3293449) (lf 8707655911099364409352) (lf 35738356211743))) (node (node (lf 43433863667727) (lf 1990867) (lf 13087522846) (lf 43433863667727)) (node (lf 720663361889681550) (lf 1013430876934635680) (lf 918821190502924318) (lf 720663361889681550)) (node (lf 35737416605737) (lf 15906668748) (lf 14227767360) (lf 35737416605737)) (node (lf 97926681115941660810297348) (lf 3195173) (lf 855774093314916364) (lf 97926681115941660810297348)))) (node (node (node (lf 1409359877) (lf 7969930299079227113608) (lf 3424585) (lf 828755800662409258)) (node (lf 3422724115) (lf 1108004269683425430) (lf 86871082516496) (lf 3422724115)) (node (lf 30239724216359) (lf 15906709733) (lf 123156577386536) (lf 30239724216359)) (node (lf 1499191) (lf 8121032761) (lf 14228095060) (lf 1499191))) (node (node (lf 9597689991) (lf 100948774286038799349235726) (lf 3318163) (lf 6494019617145101828134)) (node (lf 3691241495) (lf 14564270233) (lf 136349106503696) (lf 3691241495)) (node (lf 97318121824393) (lf 1908841) (lf 13422362670) (lf 97318121824393)) (node (lf 12416524441) (lf 8389599329) (lf 950367284923760682) (lf 12416524441))) (node (node (lf 7379454317793767399558) (lf 114912858317001) (lf 3187075) (lf 7379454317793767399558)) (node (lf 7969822190145161560200) (lf 8389369941) (lf 113259898847256) (lf 7969822190145161560200)) (node (lf 59926403964965) (lf 16040960235) (lf 1117004865827602490) (lf 59926403964965)) (node (lf 34638307647519) (lf 3178773) (lf 93469226123276) (lf 34638307647519))) (node (node (lf 927828394321764490) (lf 102762974726248130400632900) (lf 12215148598) (lf 927828394321764490)) (node (lf 10805829777) (lf 843877) (lf 10603724830) (lf 10805829777)) (node (lf 1450152) (lf 131407344877774) (lf 16643981376) (lf 1450152)) (node (lf 8412670170696942895236) (lf 3162407) (lf 855777391849848844) (lf 8412670170696942895236)))) (node (node (node (lf 4630618117) (lf 7181279307) (lf 3457357) (lf 1098971778305130538)) (node (lf 1243006692703223812) (lf 6510288969) (lf 9150404794865009737744) (lf 1243006692703223812)) (node (lf 1035927981061849222) (lf 16443613413) (lf 13422362668) (lf 1035927981061849222)) (node (lf 9076653869361651826838) (lf 9187586568371679461560) (lf 16644014200) (lf 9076653869361651826838))) (node (node (lf 40133852209157) (lf 936862535504150670) (lf 3514795) (lf 8707691958588081111082)) (node (lf 10671546503) (lf 1007643) (lf 7822176175558769311768) (lf 10671546503)) (node (lf 128104984289445) (lf 108807751456828358694338600) (lf 1015854) (lf 128104984289445)) (node (lf 11585104751532957909034) (lf 3162371) (lf 1098994318964588586) (lf 11585104751532957909034))) (node (node (lf 11476787339) (lf 123709085573265) (lf 3383707) (lf 11476787339)) (node (lf 1319067) (lf 1843421) (lf 136349643374616) (lf 1319067)) (node (lf 59926672416781) (lf 16040943819) (lf 16643981370) (lf 59926672416781)) (node (lf 1441187619047669808) (lf 3375385) (lf 107762877497356) (lf 1441187619047669808))) (node (node (lf 26939175837705) (lf 680007) (lf 1597504) (lf 26939175837705)) (node (lf 15100813457) (lf 1892581) (lf 918821193724297246) (lf 15100813457)) (node (lf 11289920813158002606098) (lf 68727329300565) (lf 136352864600136) (lf 11289920813158002606098)) (node (lf 4899528711) (lf 3178809) (lf 1062950674377408524) (lf 4899528711))))))
set_option maxRecDepth 524288 in
private def p10859 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x14aa083c02f03f10416082810703890c8e30480c70b950c7e1c783b485c3087422541b785d206da116c37d04590afe0ea845480eb05240e1400b8012002c03a42b785ca05cc28542a7843a01ac0728443046d035e0e680b308aa035c15342b3858a0b3407142ad84d20b5417541d7882a08220dbc0d90791013e0db804e816f02dc0eb425f85be097a0dfc323037d0a5e16e83e280bf017c086426d8562102a10bc01f083503f607e82b280e703dc03941e784da079c15c838b052d02ae17080aa81cf04f408940ab855a02aa028c1e503ce014415b821681bb0374073419f8182067a13cc31f06d20d641d841bf84f2052a0dec1bf057e06f2199c34708a10c16158838b06090ace16f82b2823b0ccc098831d0226002408e445581b2115222fc31d0282009c08943af87e60f3c0244355807204721a9c07d00620122160c35306aa0b041d7445d8066040a22dc439085f0a642174459866a042a220c2b907410c7e1ab83688427084c18d8029029508b614d822c83eb0c5c18f8398815702ac0fa43d587aa110206ec29901b90f8e12c82ec85770d840a6403b866a00ea13dc2bb04f50bd612a83e2817f0f3c2244013817e004a131c2dd04c50996157826505e9098e13182f2845b0b540f5822c85830b0422e43e380860f8a22bc0b50199037606e842e80ab002c02a4045808a021a217c2d104f50c661978664860b0ecc1da840b07420eac1d4832f06320c120ebc1d700d203aa15ec1d501d108e603582bd0471109e1a683a088070104217437586ea0dcc18243eb87620ecc1b881c707d608ea116c277080608b21e4c3a707910fae21383eb01d108f619181f28403080411e40d181f6014406844538646052a119c14b064208ca01dc03b023d013e02780d084470e2c1d840078446001a228c34b060907e619381f8857b0af40724431855210c220fc3e1083d113e0fd806b083e105c105420d841a082c13a8666889b0abc178419b81820e3c0ec819a88970ecc1d881c706e203ac11c8443884a0fa2012c02500a9108e1068415882a09da20fc3e70846107a216c2df085910fe0fd8236886f0c7c1b5442d85620bb2201c403085910ae15880bd85be10aa009c0bd002510d616f82f288670af411b434386860dda17ec3c505f90b6e16d82a905d910c616d82f0885f069c32d441f85ce19da172c16f0ce50a7e172829e88370c3c229416b82da05aa074c2e901d105fe083817e83db07840f641ef83c207ba0f8c1e103e108de173823684ef09a413b40e585d20392075c2e901d508ee173823a84730b9c11c411182020442160c43f0581103e22c840e87b311641ec43ef88b20fba201c44f083d0f4e22783d285d7116c17543c988be0f221fcc45f07f1088e201822287ff100c22543cf886e0f3a1edc44d07b50efe22b83be85fb110c17e42c1886a0b021e4c43105810bae21982c0850b10bc14242238836088a003c3c9000d0466194810382060462073c2e901cd09ee17282ea83ef0084228410b82160ffa0f9c1e503e5052e0f281f682270424089411f8216047a086c10d02950476085811c8237042c08d41f584d609ea0c0c1e503e90536086814c821f043c0c04261855e098209cc10b02710aae157864a84fb0e2c1d040af85560b8413580af04f919e617180e28cef039415e823684fb0e2413e465b816a0f8e15082e5019e0f8c32d4675844a08ca02cc1d900b10bbe20083e484c30b7413082ee869f0c741a7445585d202cc073441788aa105a1c9c1d90725102e1c5839c878b001c21b83c487ab102c1ea442188be1082339c175093519c61f08406815b0a3414a839c814f029c0568012859f0894167440188b61002337c26903d609da159c2b305e1109622784248cdb010c067466b844a08f2334c0430b8d199e14180ca8caf010c065429f853e0954175443b84d6195a1f5c40b07d50f8e21d83e188aa0f8206ec0dd07c519961d583a90609096e171825b044a08c2331c31706d501660608058885703fc17840f1816610aa02cc0f701e1015e02b800900b110f619b81a30741034e15c80d281bb117c21c4073817e01ca038c0dd00e203ba204c43d087e1022330c2df0c9d197e100821888570ba40e680d901cd1056215845b082910161f1845f080919761c5838905560e7232dc2a105d50a9e0d682a7019d0e4e1c783b286770c241c9833a8cb3061c1cd4139866604e41ff40ed81da076a32bc2db04f9195615a834d073d114e0f0822903e1104e21b84128747078413a81ee87370e6c14583a2877f0efc003445183c20c4413a81f087fb115c1fe440d8706028c1b7c36f08a507e60f281f887870cbc1a743c18822113422841a9812e0de4083840d08220f041e183fd07b611440bf8381035202821ffc03b02390fde22b83f686b70d641ad82ce87bb0ff422b83fe878f0794017832703ed0dbe1e383dc86bb041c094819906ba000c0bf436d821200bc193811286030db4180836e8ca70f4403cc45f07c501de03b800d00f119461c983ad0b3d097e07f825f05e51066227841880e701cc1af416b82d61472327c2b105e108fe12c8225047d0d7e06d80ee86bb0ca408c434386be0d74167434188b610aa17bc34305ee0d02326c201044a095c11f464b84c2192616e82ec8c8f033c06bc3e308be0f7a068c0d7051a0342078c0db01e1) (ReplayFast.packedGroup 6 0xa9432b404d809a015a0c4c1d9063d05b6035824b03f602cc20f82c080d30a94021844e809b013415882f109ce14740b6804d05620a5c290842d04ba02f407e806904da0e2c1d0833706f6126c261851f0086027c1c4852682db11cc02680fd056202f42168243071601a423a849b09861494059806b01d60f441ef81dd0a3e0aac05b82e10a41052e14d81eb048a07ec0eb4147834a047e1e482c0816f0e2c15a8175074102561c5836906320eca034c0570a3a06ec08f804d0a360ac404a850b085a02f4178824309860bbc273849b008201a40b680b6809b013428e413b805a060208fc1b300ad027605a809c8187094c201409f85aa08ea04ac1b900af14b428e83b90a5d01361a4852e8057077c204842e80430d5c21b401b87c600ac0ac85d3003600ac0ac85df004200ac0ac81530bb20c9c0c2836d0242064c0c8815901ce04fc09885c10bba178c2f385d10bb617540cc8395018e025c0d74021805605641f18056803700ac0ac83e300ae0f8c04f802100360c3c0158159032217742e880c7032606142f385db04ea051c04b8367023d0086010802b02b20f8c02b813b0b82117c31281930c4e06440c286070296188a010c02b02b20f8c026802100af062c2e9404d8322174a010c02b02b21744015815907c6174c01581590326179c01581590bba09d40c28021009a08141038203061e00ac0ac83650b8217842ed813d012a06a402b81f101860d9c0a3414b84ea008418781a903e20d9c1a8404d805604ec0ac81910326062c2e885e7009a177209dc3e3013f00ac0ac85d2809b0e54010830f005e0d6420982fb08920ce2015c02b038e1862017c021074500ae015820307c6183c1b68121009a185c01785c508be04cc30d8611060e0ca419e8445032606141fb83fd0c3e18541bc835c805f013430b83e30c1e00bc0c9861e809b0f8c0c5860e805f0f8c307836d024200ac101802f0c2204d430d839505ee064422384490c0a0f641e78017018e027a017c3e30c1e0db4090802b040600cc0178605002e031c02683cb0142061430a40a1812e0ae2017c3e30322183a015c3e30c1e085c2e283650056048409f81310276186c3088617038e18640c8802f0c3e0e5430280c7030a185404b83dc805f00bc193814b04e606fc0c486050c2a005c063809701420ae41eb41c786ca0f8c307802b027e186c10b83070b8a081c00d81910326181430f83d5074500ae10b85c507c6183c1b68619061e006c0e3861b063a044c2eb802b032608a4302861f07aa07da0e3c3e30c1e064410b85c507c6183c1b6861900360c3c30285d7038e0db430c83d58326187c13a8185031618540d4861686cb0d941ea421786ca0f541f1860f08be186c18380e7064a0c9c30f86190bae06140c8818b042d0f8e0ab81610bad0f760cc81ae813f0134001809e842f181430a861704ea007c0d4821681cf009c073433f82f20f7205fc33f017e01321eec30107ab0f741ea435184ea00841a843dd87ba057c0ac861287bb18740a8862087ab17642f281530bad0f2633881de836b0ad41c681b5084d009601280e287070f54022437d87161952182c1df080a03c20eec0430582077404340f581ea0df2177c54b05de15020b6c65302d90bbe2a182ef060a07341c184ec860b0bbc2a18305070703e41c14305879212742a1847708f213b41dd83b90a8e152407e80af098e1514154850d0372076c18242a9816606ac15443c985de150c07f83838776151a177c54307760ee42a386610a9105fe1778382800b0c6c1cc4001800a00040cc817f05f6040a127c24f085d0ede2bb83b70af10f0624883b9091909fe13f851d0a2205c425343b582b218a2153c2ff054d0a06189828081af010c06b4345829a0aec1d842a980820a74323845484a30b241d9423b84a207ac15441af835e0f741a241ef802e0c24103827503de08ec19f4383874e01d2178c2df05e10e0616f82b105e303e4178437d8172034e05481bb01a50dbe158838b07310c5e1c3831707350da61c583b486c70c6c0a5420f841e07ca1acc27507460f041c0435186f2025c2064349877614aa0a3c5d1028e176a050c09701410d161bc817e86070c3408842b983320ae2166c123022103ce16680f285cb069422b42c1854a19b215ec0f706bd09ee06d80f2828f025c13a837901420dbc1c1411f814209ec0f84039828e051401c811e85730fdc1fe845d05f605fa0dec401037908e607f843083db0ae41ce414d86c605320e3c015060e08a410381ec82eb0d241a28664808b05d402240eb80d601e421080eb038e0ed41b88238841b0a9410642b786a20b02154c29b084508c615482308507093422d824d01d5032e15a834d0cbd02760208282807f00fc04e80ca8507069c06740eb884201e403580eb01d20a0c219427b87b6104211dc40f088d08e611c82830475095e06c82b68403089412b8200846f0fa403c8425087209ec11b42b780d20af20dfc02d037d013e054804e807706c401d416f82de145a154c32106d50a9e181836a850300640884233846608c2042c08501d105b60b6808684ff0b9415b849883f30abc0fc40e580d6087416c82e901b207341d380e901ca0f9414082ea848f0aa421d408984a20222042c65301090396174821d00d6091c15380e504fe0bac1f241f984ba0bb20e2c53d02d2)) (q (ReplayFast.packedGroup 6 0x1462043c0e3010e166c1dd859e81d303fc1314087877a021a073c2b104f9039625380a7814e12da071c3b70ae103561978141069d0326270836709a5028e2bc83670ad1020e06081d9071e020a043c3b90b39020e043808280df03a403780a307d1031612a81d0817f07341544069849601a2051c4250145029e1dc84b8814b06340c7824681470874122843e8143010428c4097877612e2049c0330b2502460338162811b096433a408783060682041c38f03b2067a040c06f01ca03a203fc665044501f615a839880c30184281407187761382030c3bb0a0d016e1dd856080a7010c125808680970e2c0fa8278809301ac0fd824b07d500ee0a68222806b01340148149003500ce2cb83bb0add00c616f80f905e500be12581ae803f007c31f81d702aa18d2016c2d50451006e00d861c8047053c0114029821a017c03080ee8047008c0148161076900a62f581570be5009e07b80db00e601c405380e28047053c319863d02aa17f200fc1d702b20584315401d8a7a006629a83bb0a7d005e1188300802b0c6c1074003866a00ec0854001800216b400a845f000216b40c580010b5a00540c985bf002e000c2db85a5003e16ec18585b5032206142d485b304ea06a404085aa802f16942d580e10b52000c2db801f0b760c2c00085ad04d60a441438193031606142df85b5073e16cc13a8395035207dc0318528800709ac00085ad078e005410885b9064e16ec01380030b620a4414982870b4a020c08981930316061409980530b7e0e7c2da85b3033a16bc1ca8199093d005600085ad002e00542dd85a3000216b40d181910b52031c143829301aa000c2d8826b051e0a440c985bf073e0e5426c82750b6e131408383c704321694117815f0b7900562d180010b5a068c0c885a9018e0a1c14980d5000616c4096826b0b4a005409a84bf032616fc13a836d0b6d00562d78033002a000c2d8807f025a031c02483cb000616c409680010b5a061405085b2800700042d68193000216b42df8191000216b40018017831616d2001c0030b4616a400b80010b5a09ac14982870346031c06a8019024204c409f85af0b7600cc1948309072a07bc2db83c7040602fa00cc0030b46031c00085ad04d60db42db8275097e049c09785af023a16ea001c0010b5a06442d480030b6a00042d6813d04d60a4414380e708be0db417f83250b7616dc2df839f04ea0e5428a812906aa16ba001c001031616b2000c019000216d416482910762000c1bd828702f205dc0a185bb073219440e385bc803316fc000818f0b69000600185a5003a00642d1812b000216ec18183f3079e01f42d480c703e2169c04685aa800300642d1812b0b4a007400180010b5e04e42d3803100b6008c0f880c702a5008e08083cb079a0fbc088828105f216fc1df8187032a16cc04b85a88033000c00085af026e16ac048817a800716c42d2815b00990006091826b02a20fcc1e78001062a0c4c18685b70b7e16ec10985a50b460074019802d0096012410180c7037e16a2000c5a502a200a42db802307e60fc41ed83ed07fa0fdc0928123020200642d5803d03c2104c2d0826f04ce09c407085a90002061c08785bf032e07dc13a8227014a028c06280c90006040c08c832d06560a1420c820b005d000608a81a305220a4c0ce85b30002025c1e2803501da169a040c26b03ee09d411384b3012616e200cc0190b4500a61f983cf0b4a00a41fa83ff024609ac04080190b46084c10885bb08a60ca419d85be803300cc016801902a716a403ec0e10b5500b603e81528053048c014802d0b4616a401980c7003207c40a9c07f0b4e16ac04685b08103169400e81230b72054c014802d0b4616a401980810031054e2dc85a507ea0ffc1f983cf058e09ac16181530b760ca419e8203046606020a9c26b04260d8c2d18203006607ca0a8c151022a068c1488293062616fc0c3819d0b6606641774151859a00742d241258522094200cc1250032031c1d782cc829f053c0ad815f02a218ba0a7c1530be2053c2fc415382a605742f44229853619ba10bc3b90afd081e1dc8504811b02340bc41f38102012a002c1f3047a0012102c1eb0c0107c600a835282970b540a540c385a6030a0f3c38f068907961ab8662805f0c44017403f853a00fa0eac0d904ae05fe0ea817e83a30e0c14f40e980de0744074405180a211ea0eec48b03ba11fa0b3c149022e059c31b41b785be1132028c47f00a20f02042c1cd01b201ac0318173010901d60e5807481e707641c980c101e50146028847e81cb07ec1248236817307c4318862d02a217ba058c24501550146072846b01fa0142055c2d904d207ac14d81b7083a10a411583ad04ed014624580b9077611c410283bb039a036402880ab01ba02c40f34051890a090c124824d0902014423340ab83ca02ac243420581ca11aa05cc3bb01ca11b405c81e681cb03940eec3bb0921039607283810915039623784910776121424580f107d20f4c1f383e107ca03641d382e7056210b405e824303ba087415680e483bb119c0ee848305561202072c0e5015e12ca0eec0b300d607720f8c1f102b6055431d41f18bf6053c2fb41d78bda17d40ab85fe80d302cc03441c786020d5c1b582ff0642096c1bb413b8276038a027c0fb009d06be02182a30166113c1cb816c80af) (ReplayFast.packedGroup 6 0x80400c80ef00ce0dc40e98164802b040407185430a3a025c03980f7003205dc005811b02cd00060028571000a000426780138202005400c40018012004c00081b10cb2066a009c0050ae2000400283b7069604040098019099e00560268579000e0182009c10f03b2077404a4001800a15c4000800502010006002804d0002133c008c57900c2001c00c4001899e00240028011032a064c08781b90cba00cc1c3838506f6036c026838b08fe00640a4800107420a3400982bb007205e401080f7057a19e400f808b01460c8a009c1b907160e84146807f044600ec15382c50046009c0bc400188fe0cdc1a3834d0666199403f856706e60d842b680010296004c2b4401183720e6c1be80ad068e0d2c008401385c60b3c1a14011800a043c026847f00fe006415d81e5029200d407b81790ace03dc253802301aa045a007c3910011000e007800307f605f40de400f83b20304041827b022a0242001c083031203cc001819a801b13d4299854f03aa1292005c2bb00520a540864009800a021a003c0d902fe0afa002c007000a0134006800b001203fc12f8265085608e42cf85050abe16542c680450afd0036005800901fe097c1328239001a15e427b85510ada15bc0228566801b002c00480ff04be09941dc85070ac216042c780d900de14fa004c25f00a202f414680ff005200c2002c04d000e00142538007000a0b7c006864f0aee10d412181b70862018c002800906ce15bc1168566801b001c002800901f213dc2a881d50a69001616f8011000a193c0534005802200241b3800b06020b7c07e80f901c2029c1c5800d004a0cdc2598013056210b4002824309260a741b3846108ca12a424b84a103d603640e680f1074e02ac300860d07ca0f9c10f822100ca026c2008341082e0704016820906f20dfc0074013804a12cc006800b055e0bb400a834d042a09fc0bd85cf0c86182c13a84930c8a031c0c78640802305cc031800906ce002c18081790bf900262bc84b905be00dc32781b7086203f4005806302e600442cc84e30b06010c0f58009005d004600580fd0022004c27040378af212e401b80f900160c0416f80fd00c605cc01f802f05620e2c01280050b02141c02084db01920812020c173008d00be284856309c6160c01780f0807f05cc03182af03f20bb4121803f001a08541a6817b0b860284270403f8a12158c0428590806f03e407e839109c2029c009c1ad02e6141c2b081cd0609001e005800705be193c083400781fe0104005804901fa012c21682430956002c02980070a3a15340ea8530800f002c02984d3004a002c0098585053609a4006833707160ac417480b3008600dc03480d9074e073407883e507ce1004175841707c2070c08281e30416083402b803f056e01740ff809b000d01a6005855480a7002c2c4404b8096128c25683b9095d012e2b480fd0096014c1dc855703aa14e2025c58b0ad6156406b84d48093010400580fd01f212ec27f84f3092a13942778173002e13ac1dc84fd056206cc13681e702f2012c0c980228083002c03480250b0a003402480fd085a12ac158806b0aca132c28e834d042a012c051850f04fe05ec02085ce80d715ec269834d0aaa02fc28940698016041a029c51d0772148a024c00b01f213ea017c653005d011e2c0859700860294177838d03660e841ce833706f6027a022c21d016100c607c82f1051a0d7c01882df011e0c04084802680130b7c07c80db001204ec2e4402f80860222008c07b05e203e4146835f00be0cfa005c0fd0015003e0fe81ff05f9002e074800b094e002c249800f00160b74158842d04b201441788243055602bc00684b3066e09a414e84b905ae125c25884a10952118c17481fb01e20e9c06c83e507ce0bac20b821b0412082c0f48047046a126415381e50372040a007c0e50017002c267800b0556003c21682b10716090c12c82f108d611a426884d7097a03ac03583d1008a130426480d900920ea41d58333001b0e2c158836f031e0e82005c2ab002200342b384f7001615b40b6802f00d2068c2bb833701cd003600882ab001a10b412c838b05620134029806d006e156c2c781d50a7501b62a9858103aa14da029c17309f213c4280801705de05e40f3807709d205240368602806f05b421e8068801b0044155804d02e6014c046800d04b20294177838f006d029605981cf028d003616e82f30c9200341458037806e16341dc858e811b081c2834053811a160201bc06b049603ac1e8805280230aac17880f900220ac40bc804d006e023402181130b8e05ac29a408d842e159a01bc57902261602012c0a50cb9002e14b8289047e096416d82dd044a0aac0058232802f069405a81c9023d004e16b8110801b096416f800c80230b7c07c82610011003e08e84e0801b037c00b400981b6002400880248013036c012800d0012003c01b8012802f0894046801706ae04641ad411d8772137a084c10900450466147866a822f010c0b585cc822705cc334411185b21612081c31700fd01f6087810280ab0e2c03e400d801a0152087c48f09120eec23e410d829a0ec2083c5890b0e0ee42b4410383ba0dd2080c55d00b61542077c0e3003a045c177406180c213da076c581077615f204bc4b5012e129a009c01306bd00e60a283350071038e28885170776))) (q (q (ReplayFast.packedGroup 4 0xe2c22080fb01a20acc1e18222802306ec1c581ed070e0e142208491009e0d1c19984b900fe0dcc141858e801f000c00680010a0e03640e68009015e00cc14c8005009a02cc07880dd07ca01e412184010872003c18281a503560bbc07181b50a7e03b403a8081049e09541d2858f0b12025c11182e3038e19d2007c04d02d20072001c00901ea02bc0008005001a013427085610b2e0a8429f8149039605a400182ef016a06940ef802b080e090c1f080cd019e026401e800b0972005c126809d01da163c06580e28017036c07b800b0cf20c0400d400d87760006000800f000a004400980bb003215cc2ba80d30a3a03ec00640198af2000400980bb0022001428e800901a603ec27b81010032075404b4013800a15c41db8001071606ec0088005021e11040f6847f03b60e1c04a4011800203d40078005076e15ca000c001000a004c0088575099a153c010853309ea001c28e4011800a040426780010026147401180050021008e00481b303b203040418059033609ec0bd818500be008c153810a8043020c0c4845901e500560ba80b7031e0152009c0050ae2133c00a80050025005600480010029007e15d803a802b02bc002803305a2150c07181a7016a0404150851d002a027417a8403018605c41ef8567049a15a41fc856d0c9a) (ReplayFast.packedGroup 3 0x14f2003c00100060014281852b000e14f2000c0090006001400080f509b90006004800300020014057800d009a024c071802102de0a7417781c9035600140ef840707c2027417284b50132002c0a4853c801b00240dc80030002001400681d900b203040cd817904f6061402f852b0a7a072c05c400d801206e4057800300020014026809305de0a740e481a5003a07140a481df080e0f841728099001605e400f86388007000402d800d00060024057838b00020014087803305a2141c24881cd001e01c40dd80a903da11041c283870022146400984b90506163c03e83b100fe0b2c00a833101da090403380c48027)) (q (ReplayFast.packedGroup 1 0x142ce400180060004002855c800300240018001000e0014281800d09ba02a40dd852b071607b41c380130015003600284dd0a56013c005c4b503aa) (ReplayFast.packedGroup 0 0x30002))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10859 : (runProg 5 (evenMask 217) (s10859,get4 s10859 0) p10859).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  intro h16 h56 h64 h70 h78 h87 h90 h94 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u94 (R u90 (R u78 Z1551 78) 90) 94)
  have u96 := (R u94 (R u90 (R u78 Z1557 78) 90) 94)
  have u86 := (R u94 (R u90 (R u78 Z1562 78) 90) 94)
  have u126 := (R u94 (R u90 (R u78 Z1564 78) 90) 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s10859 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u107 Z1815 107),Z3591,(R Z7018 u70 70)⟩,⟨Z366,(R u43 Z2218 43),(R (R Z4608 u56 56) u120 120),Z366⟩,⟨(R u49 (R u1 Z840 1) 49),(R u113 Z2507 113),(R (R Z5294 u56 56) u120 120),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1306 u93 93),(R Z2970 u26 26),(R (R (R Z5812 u56 56) u120 120) u126 126),(R Z1306 u93 93)⟩⟩,⟨⟨(R u1 Z44 1),(R u45 Z1899 45),Z3680,(R Z7339 u16 16)⟩,⟨(R Z483 u26 26),(R u43 Z2249 43),(R (R (R Z4855 u56 56) u93 93) u120 120),(R Z483 u26 26)⟩,⟨Z989,(R u113 Z2554 113),(R (R (R Z5484 u56 56) u86 86) u120 120),Z989⟩,⟨Z1412,(R Z3103 u128 128),Z5903,Z1412⟩⟩,⟨⟨Z158,(R Z2048 u111 111),Z3764,Z7648⟩,⟨(R u107 Z557 107),(R u45 Z2312 45),(R (R Z4948 u56 56) u120 120),(R u107 Z557 107)⟩,⟨Z1031,(R Z2653 u56 56),(R (R (R Z5659 u56 56) u93 93) u120 120),Z1031⟩,⟨(R Z1489 u30 30),Z3318,(R (R Z6715 u16 16) u70 70),(R Z1489 u30 30)⟩⟩,⟨⟨(R u65 Z237 65),Z2086,(R (R Z4033 u56 56) u120 120),(R u65 Z237 65)⟩,⟨(R u94 (R u78 Z709 78) 94),(R u109 (R u78 Z2362 78) 109),(R (R (R Z5052 u56 56) u120 120) u126 126),(R u94 (R u78 Z709 78) 94)⟩,⟨Z1114,(R u113 Z2720 113),(R (R (R (R Z5748 u56 56) u93 93) u120 120) u126 126),Z1114⟩,⟨(R u49 (R u1 Z1688 1) 49),Z3434,(R (R Z6926 u16 16) u70 70),(R u49 (R u1 Z1688 1) 49)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1858,Z3618,(R Z7184 u16 16)⟩,⟨(R Z379 u16 16),(R u107 Z2228 107),(R (R Z4694 u56 56) u120 120),(R Z379 u16 16)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u49 Z2524 49),(R Z5310 u126 126),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u90 Z1342 90),(R u90 Z2988 90),(R (R (R Z5833 u56 56) u120 120) u126 126),(R u90 Z1342 90)⟩⟩,⟨⟨(R u65 Z65 65),Z1962,Z3707,Z7411⟩,⟨(R u90 (R u78 Z497 78) 90),(R u107 Z2269 107),(R (R Z4872 u56 56) u120 120),(R u90 (R u78 Z497 78) 90)⟩,⟨Z998,(R u49 Z2579 49),(R Z5496 u86 86),Z998⟩,⟨Z1423,(R u127 (R u109 Z3143 109) 127),Z6182,Z1423⟩⟩,⟨⟨Z162,Z2054,Z3799,Z162⟩,⟨Z581,(R u109 Z2323 109),(R (R (R Z5008 u56 56) u93 93) u120 120),Z581⟩,⟨Z1044,Z2668,(R (R Z5702 u56 56) u120 120),Z1044⟩,⟨Z1573,Z3327,(R Z6772 u16 16),Z1573⟩⟩,⟨⟨Z308,(R u45 (R u43 Z2103 43) 45),(R (R Z4106 u56 56) u120 120),Z308⟩,⟨(R Z748 u16 16),(R u45 (R u43 Z2395 43) 45),(R (R (R Z5231 u56 56) u87 87) u120 120),(R Z748 u16 16)⟩,⟨Z1203,(R (R Z2781 u120 120) u126 126),(R (R (R Z5764 u56 56) u96 96) u120 120),Z1203⟩,⟨Z1731,Z3464,(R Z6933 u70 70),Z1731⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1876,Z3637,(R Z7307 u16 16)⟩,⟨Z396,(R u107 Z2233 107),(R (R (R Z4716 u56 56) u120 120) u126 126),Z396⟩,⟨(R Z907 u26 26),(R u49 Z2530 49),(R (R (R Z5378 u56 56) u96 96) u120 120),(R Z907 u26 26)⟩,⟨(R u94 (R u90 Z1350 90) 94),Z3052,(R Z5850 u126 126),(R u94 (R u90 Z1350 90) 94)⟩⟩,⟨⟨(R u1 Z89 1),(R Z1991 u70 70),Z3733,Z7426⟩,⟨Z512,(R u107 Z2274 107),(R (R Z4885 u56 56) u120 120),Z512⟩,⟨Z1016,(R u113 Z2604 113),(R (R Z5543 u87 87) u96 96),Z1016⟩,⟨(R u90 Z1441 90),(R (R u127 (R Z3258 u111 111) 127) u128 128),Z6402,(R u90 Z1441 90)⟩⟩,⟨⟨Z185,Z2062,Z3847,Z185⟩,⟨Z612,(R u45 Z2330 45),(R (R Z5025 u56 56) u120 120),Z612⟩,⟨Z1098,(R u49 Z2688 49),(R (R (R (R Z5713 u56 56) u93 93) u96 96) u120 120),Z1098⟩,⟨Z1580,Z3392,(R (R Z6901 u16 16) u70 70),Z1580⟩⟩,⟨⟨Z328,(R u109 (R u107 Z2141 107) 109),(R Z4248 u126 126),Z328⟩,⟨(R Z773 u111 111),(R (R Z2484 u111 111) u128 128),(R (R (R Z5264 u56 56) u93 93) u120 120),(R Z773 u111 111)⟩,⟨Z1213,Z2787,(R (R (R Z5779 u56 56) u96 96) u120 120),Z1213⟩,⟨Z1756,Z3493,(R Z6942 u70 70),Z1756⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1888,Z3656,(R Z7325 u16 16)⟩,⟨Z459,(R u43 Z2243 43),(R (R Z4795 u56 56) u120 120),Z459⟩,⟨Z960,(R u113 Z2550 113),(R (R (R Z5413 u56 56) u120 120) u126 126),Z960⟩,⟨Z1362,(R Z3099 u128 128),(R Z5860 u126 126),Z1362⟩⟩,⟨⟨(R u65 Z117 65),Z2020,Z3758,Z7568⟩,⟨(R u107 Z545 107),(R u107 Z2278 107),(R (R (R Z4899 u56 56) u120 120) u126 126),(R u107 Z545 107)⟩,⟨Z1022,(R Z2649 u56 56),(R Z5563 u87 87),Z1022⟩,⟨(R u90 Z1454 90),(R u64 Z3277 64),Z6426,(R u90 Z1454 90)⟩⟩,⟨⟨Z193,Z2077,Z3868,Z193⟩,⟨(R u45 Z634 45),(R u45 Z2337 45),Z5044,(R u45 Z634 45)⟩,⟨Z1105,(R u113 Z2712 113),(R (R Z5730 u93 93) u126 126),Z1105⟩,⟨(R u127 Z1617 127),Z3413,(R (R Z6920 u16 16) u70 70),(R u127 Z1617 127)⟩⟩,⟨⟨(R Z351 u87 87),Z2201,(R (R Z4500 u56 56) u120 120),(R Z351 u87 87)⟩,⟨(R u78 Z807 78),(R u49 Z2493 49),(R (R Z5281 u56 56) u120 120),(R u78 Z807 78)⟩,⟨(R (R (R (R Z1251 u86 86) u87 87) u96 96) u120 120),(R u49 Z2902 49),(R (R (R (R Z5784 u56 56) u96 96) u120 120) u126 126),(R (R (R (R Z1251 u86 86) u87 87) u96 96) u120 120)⟩,⟨Z1782,Z3536,(R Z6967 u70 70),Z1782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1837,Z3613,Z7095⟩,⟨Z369,(R u43 Z2223 43),(R (R Z4636 u56 56) u120 120),Z369⟩,⟨(R u49 (R u1 Z846 1) 49),(R u113 Z2511 113),(R (R Z5303 u56 56) u120 120),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u94 (R u90 Z1334 90) 94),(R Z2971 u26 26),(R Z5814 u126 126),(R u94 (R u90 Z1334 90) 94)⟩⟩,⟨⟨(R u1 Z45 1),Z1913,Z3683,(R Z7348 u16 16)⟩,⟨(R (R Z484 u14 14) u26 26),(R u43 Z2250 43),(R Z4860 u96 96),(R (R Z484 u14 14) u26 26)⟩,⟨Z991,(R u113 Z2556 113),(R Z5485 u86 86),Z991⟩,⟨Z1413,(R Z3104 u128 128),Z5978,Z1413⟩⟩,⟨⟨Z159,Z2049,Z3773,Z7669⟩,⟨Z565,(R u109 Z2314 109),(R (R (R Z4962 u56 56) u86 86) u120 120),Z565⟩,⟨Z1033,(R Z2654 u56 56),(R (R (R Z5668 u56 56) u96 96) u120 120),Z1033⟩,⟨(R Z1490 u30 30),Z3324,(R Z6719 u70 70),(R Z1490 u30 30)⟩⟩,⟨⟨Z263,Z2090,(R (R Z4034 u56 56) u120 120),Z263⟩,⟨(R u78 (R Z719 u70 70) 78),(R u109 (R u78 Z2364 78) 109),(R Z5054 u126 126),(R u78 (R Z719 u70 70) 78)⟩,⟨Z1169,(R u113 Z2725 113),(R (R Z5750 u93 93) u126 126),Z1169⟩,⟨(R u49 (R u1 Z1697 1) 49),Z3460,(R (R Z6927 u16 16) u70 70),(R u49 (R u1 Z1697 1) 49)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),Z1862,Z3620,Z7234⟩,⟨Z385,(R u107 Z2229 107),(R (R Z4696 u56 56) u120 120),Z385⟩,⟨(R u113 (R u65 Z872 65) 113),(R u49 Z2525 49),(R (R (R Z5323 u56 56) u86 86) u120 120),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u94 (R u90 Z1344 90) 94),(R u127 (R u107 Z3031 107) 127),(R Z5835 u126 126),(R u94 (R u90 Z1344 90) 94)⟩⟩,⟨⟨(R u65 Z69 65),Z1964,Z3708,Z7413⟩,⟨(R u78 Z498 78),(R u107 Z2271 107),(R (R Z4879 u56 56) u120 120),(R u78 Z498 78)⟩,⟨Z1003,(R u49 Z2590 49),(R (R (R Z5499 u56 56) u86 86) u120 120),Z1003⟩,⟨Z1430,(R u127 (R u109 Z3145 109) 127),(R Z6242 u16 16),Z1430⟩⟩,⟨⟨Z164,Z2056,Z3800,Z164⟩,⟨(R Z587 u16 16),(R u109 Z2325 109),(R Z5013 u96 96),(R Z587 u16 16)⟩,⟨(R (R (R Z1089 u86 86) u87 87) u93 93),Z2669,(R (R (R Z5703 u56 56) u120 120) u126 126),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨Z1574,Z3351,(R Z6775 u16 16),Z1574⟩⟩,⟨⟨Z309,(R u109 (R u107 Z2129 107) 109),(R (R Z4108 u56 56) u120 120),Z309⟩,⟨(R Z749 u16 16),(R Z2457 u16 16),Z5250,(R Z749 u16 16)⟩,⟨Z1204,(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R Z5766 u96 96) u126 126),Z1204⟩,⟨Z1742,Z3467,(R Z6934 u70 70),Z1742⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1879,Z3639,(R Z7320 u16 16)⟩,⟨Z397,(R u107 Z2234 107),(R (R Z4747 u56 56) u120 120),Z397⟩,⟨(R Z932 u86 86),(R u49 Z2531 49),(R (R Z5393 u56 56) u120 120),(R Z932 u86 86)⟩,⟨(R u94 (R u90 Z1351 90) 94),(R u64 Z3063 64),(R (R Z5853 u56 56) u120 120),(R u94 (R u90 Z1351 90) 94)⟩⟩,⟨⟨(R u1 Z91 1),(R Z1993 u70 70),Z3735,Z7430⟩,⟨(R u43 Z519 43),(R u107 Z2275 107),(R (R Z4890 u56 56) u120 120),(R u43 Z519 43)⟩,⟨Z1018,(R u113 Z2605 113),(R (R Z5546 u87 87) u96 96),Z1018⟩,⟨(R u90 Z1443 90),(R (R u127 (R Z3260 u111 111) 127) u128 128),Z6406,(R u90 Z1443 90)⟩⟩,⟨⟨Z186,Z2064,Z3848,Z186⟩,⟨Z614,(R u45 Z2331 45),(R (R Z5032 u56 56) u120 120),Z614⟩,⟨Z1099,(R u49 Z2699 49),(R (R (R Z5721 u56 56) u93 93) u120 120),Z1099⟩,⟨Z1583,Z3395,(R (R Z6917 u16 16) u70 70),Z1583⟩⟩,⟨⟨Z331,Z2155,(R (R (R Z4354 u56 56) u86 86) u120 120),Z331⟩,⟨(R Z776 u111 111),(R (R Z2485 u111 111) u128 128),(R Z5269 u96 96),(R Z776 u111 111)⟩,⟨Z1215,(R u127 Z2827 127),(R Z5780 u96 96),Z1215⟩,⟨Z1778,Z3495,(R Z6959 u70 70),Z1778⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1890,Z3670,(R Z7327 u16 16)⟩,⟨Z463,(R u43 Z2244 43),(R (R (R Z4809 u56 56) u86 86) u120 120),Z463⟩,⟨(R Z983 u87 87),(R u113 Z2551 113),(R (R (R (R Z5427 u56 56) u86 86) u87 87) u120 120),(R Z983 u87 87)⟩,⟨Z1409,(R Z3100 u128 128),(R (R Z5863 u56 56) u120 120),Z1409⟩⟩,⟨⟨(R u65 Z126 65),Z2021,Z3760,Z7570⟩,⟨(R u107 Z548 107),(R u45 Z2299 45),Z4929,(R u107 Z548 107)⟩,⟨Z1026,(R Z2650 u56 56),(R (R (R Z5568 u56 56) u87 87) u120 120),Z1026⟩,⟨(R u90 Z1455 90),(R u64 Z3280 64),Z6430,(R u90 Z1455 90)⟩⟩,⟨⟨(R u1 Z195 1),Z2079,Z3875,(R u1 Z195 1)⟩,⟨(R u109 (R u78 Z648 78) 109),(R u109 Z2356 109),(R Z5045 u126 126),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1107,(R u113 Z2713 113),(R (R (R Z5734 u56 56) u93 93) u120 120),Z1107⟩,⟨(R (R (R Z1619 u87 87) u93 93) u96 96),Z3417,(R (R Z6921 u16 16) u70 70),(R (R (R Z1619 u87 87) u93 93) u96 96)⟩⟩,⟨⟨Z353,Z2203,(R (R (R Z4540 u56 56) u93 93) u120 120),Z353⟩,⟨(R u78 Z814 78),(R u49 Z2496 49),(R (R Z5288 u56 56) u120 120),(R u78 Z814 78)⟩,⟨(R (R (R Z1253 u86 86) u96 96) u120 120),Z2946,(R (R Z5792 u56 56) u120 120),(R (R (R Z1253 u86 86) u96 96) u120 120)⟩,⟨(R u43 Z1789 43),Z3538,(R Z6974 u70 70),(R u43 Z1789 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1849,Z3614,(R Z7175 u16 16)⟩,⟨(R Z377 u16 16),(R u43 Z2225 43),(R (R Z4660 u56 56) u120 120),(R Z377 u16 16)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u113 Z2521 113),(R (R Z5307 u56 56) u120 120),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u94 (R u90 Z1338 90) 94),(R u90 Z2976 90),(R (R Z5824 u56 56) u120 120),(R u94 (R u90 Z1338 90) 94)⟩⟩,⟨⟨(R u65 Z63 65),(R u109 Z1918 109),Z3684,(R Z7357 u16 16)⟩,⟨(R (R Z485 u14 14) u26 26),(R u43 Z2251 43),(R Z4863 u96 96),(R (R Z485 u14 14) u26 26)⟩,⟨Z992,(R u113 Z2557 113),(R (R (R Z5490 u56 56) u86 86) u120 120),Z992⟩,⟨Z1419,Z3105,(R Z6050 u70 70),Z1419⟩⟩,⟨⟨Z160,Z2050,Z3793,Z7683⟩,⟨Z568,(R u109 Z2316 109),(R Z4963 u86 86),Z568⟩,⟨Z1037,Z2662,(R (R Z5694 u56 56) u120 120),Z1037⟩,⟨Z1492,Z3325,(R Z6766 u16 16),Z1492⟩⟩,⟨⟨Z266,Z2093,(R (R Z4035 u56 56) u120 120),Z266⟩,⟨(R Z746 u16 16),(R u45 (R u43 Z2383 43) 45),(R Z5214 u86 86),(R Z746 u16 16)⟩,⟨Z1173,Z2734,(R Z5753 u96 96),Z1173⟩,⟨(R u113 (R u65 Z1714 65) 113),Z3462,(R (R Z6928 u16 16) u70 70),(R u113 (R u65 Z1714 65) 113)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1863,Z3632,Z7274⟩,⟨Z387,(R u107 Z2230 107),(R (R Z4712 u56 56) u120 120),Z387⟩,⟨(R u113 (R u65 Z875 65) 113),(R u49 Z2526 49),(R (R Z5359 u56 56) u120 120),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u94 (R u90 Z1345 90) 94),(R u107 Z3035 107),(R (R Z5847 u56 56) u120 120),(R u94 (R u90 Z1345 90) 94)⟩⟩,⟨⟨(R u65 Z70 65),Z1969,Z3712,Z7415⟩,⟨(R u90 (R u78 Z502 78) 90),(R u107 Z2272 107),Z4880,(R u90 (R u78 Z502 78) 90)⟩,⟨Z1006,(R u49 Z2591 49),(R (R (R Z5503 u56 56) u86 86) u120 120),Z1006⟩,⟨Z1432,(R u64 Z3169 64),Z6298,Z1432⟩⟩,⟨⟨Z165,Z2058,Z3823,Z165⟩,⟨(R Z588 u16 16),(R u109 Z2327 109),(R Z5016 u96 96),(R Z588 u16 16)⟩,⟨(R (R (R Z1090 u86 86) u87 87) u93 93),Z2674,(R (R Z5709 u93 93) u96 96),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨Z1575,Z3352,Z6806,Z1575⟩⟩,⟨⟨Z310,(R u109 (R u107 Z2139 107) 109),(R Z4116 u126 126),Z310⟩,⟨Z758,(R (R Z2482 u111 111) u128 128),(R (R Z5254 u56 56) u120 120),Z758⟩,⟨Z1209,(R (R (R Z2784 u86 86) u120 120) u126 126),(R (R (R Z5770 u56 56) u96 96) u120 120),Z1209⟩,⟨Z1754,Z3488,(R Z6936 u70 70),Z1754⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1882,Z3653,(R Z7321 u16 16)⟩,⟨Z398,(R u107 Z2240 107),Z4776,Z398⟩,⟨Z936,(R u49 Z2532 49),Z5405,Z936⟩,⟨(R u94 (R u90 Z1352 90) 94),Z3067,(R (R Z5857 u56 56) u120 120),(R u94 (R u90 Z1352 90) 94)⟩⟩,⟨⟨(R u1 Z100 1),(R Z1994 u70 70),Z3739,Z7449⟩,⟨(R u43 Z522 43),(R u107 Z2276 107),(R (R Z4894 u56 56) u120 120),(R u43 Z522 43)⟩,⟨Z1019,(R u113 Z2614 113),(R (R (R (R Z5547 u56 56) u87 87) u96 96) u120 120),Z1019⟩,⟨Z1448,(R (R u127 (R Z3262 u111 111) 127) u128 128),Z6410,Z1448⟩⟩,⟨⟨Z189,Z2067,Z3861,Z189⟩,⟨Z615,(R u45 Z2334 45),(R Z5034 u126 126),Z615⟩,⟨Z1101,(R u49 Z2700 49),(R (R (R Z5728 u56 56) u93 93) u120 120),Z1101⟩,⟨Z1586,Z3399,(R (R Z6918 u16 16) u70 70),Z1586⟩⟩,⟨⟨(R Z347 u87 87),Z2175,(R (R (R Z4356 u56 56) u86 86) u120 120),(R Z347 u87 87)⟩,⟨(R u78 Z804 78),(R (R Z2486 u111 111) u128 128),(R Z5272 u96 96),(R u78 Z804 78)⟩,⟨Z1218,(R u127 Z2830 127),(R (R Z5781 u96 96) u126 126),Z1218⟩,⟨Z1779,Z3496,(R Z6961 u70 70),Z1779⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u45 Z1892 45),Z3671,(R Z7328 u16 16)⟩,⟨Z474,(R u43 Z2246 43),(R (R Z4845 u56 56) u120 120),Z474⟩,⟨(R Z985 u87 87),(R u113 Z2552 113),(R (R (R (R Z5469 u56 56) u86 86) u96 96) u120 120),(R Z985 u87 87)⟩,⟨Z1410,(R Z3101 u128 128),(R (R (R Z5864 u56 56) u120 120) u126 126),Z1410⟩⟩,⟨⟨Z141,(R Z2043 u111 111),Z3762,Z7574⟩,⟨(R u107 Z551 107),(R u45 Z2310 45),(R (R Z4933 u56 56) u120 120),(R u107 Z551 107)⟩,⟨Z1027,(R Z2651 u56 56),(R (R (R Z5577 u56 56) u87 87) u120 120),Z1027⟩,⟨(R Z1487 u30 30),(R u64 Z3283 64),Z6434,(R Z1487 u30 30)⟩⟩,⟨⟨(R u1 Z213 1),Z2080,Z3878,(R u1 Z213 1)⟩,⟨(R u109 Z659 109),(R u109 Z2357 109),(R (R Z5047 u56 56) u120 120),(R u109 Z659 109)⟩,⟨Z1108,(R u113 Z2718 113),(R (R (R Z5743 u56 56) u93 93) u120 120),Z1108⟩,⟨(R u64 Z1643 64),Z3418,(R (R Z6922 u16 16) u70 70),(R u64 Z1643 64)⟩⟩,⟨⟨Z354,Z2204,(R (R (R Z4574 u56 56) u96 96) u120 120),Z354⟩,⟨(R u78 Z816 78),(R u49 Z2505 49),Z5289,(R u78 Z816 78)⟩,⟨Z1254,Z2958,(R (R Z5807 u56 56) u120 120),Z1254⟩,⟨(R u43 Z1792 43),Z3553,(R Z6978 u70 70),(R u43 Z1792 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z1853,Z3616,(R Z7183 u16 16)⟩,⟨(R Z378 u16 16),(R u107 Z2226 107),(R Z4688 u126 126),(R Z378 u16 16)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u49 Z2523 49),(R (R (R Z5308 u56 56) u120 120) u126 126),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u94 (R u90 Z1340 90) 94),(R u90 Z2987 90),(R (R Z5832 u56 56) u120 120),(R u94 (R u90 Z1340 90) 94)⟩⟩,⟨⟨(R u65 Z64 65),Z1956,Z3688,(R Z7390 u16 16)⟩,⟨(R u90 (R u78 Z491 78) 90),(R u43 Z2252 43),(R (R (R Z4864 u56 56) u96 96) u120 120),(R u90 (R u78 Z491 78) 90)⟩,⟨Z997,(R u113 Z2558 113),(R (R (R Z5495 u56 56) u86 86) u120 120),Z997⟩,⟨Z1421,(R u45 Z3115 45),Z6118,Z1421⟩⟩,⟨⟨Z161,Z2053,Z3794,Z161⟩,⟨Z579,(R u109 Z2322 109),(R (R Z4998 u56 56) u120 120),Z579⟩,⟨Z1041,Z2663,(R (R Z5698 u56 56) u120 120),Z1041⟩,⟨Z1572,Z3326,(R Z6767 u16 16),Z1572⟩⟩,⟨⟨Z300,Z2102,(R (R Z4036 u56 56) u120 120),Z300⟩,⟨(R Z747 u16 16),(R u45 (R u43 Z2393 43) 45),(R (R (R Z5218 u56 56) u86 86) u120 120),(R Z747 u16 16)⟩,⟨Z1202,Z2754,(R (R (R Z5757 u56 56) u96 96) u120 120),Z1202⟩,⟨(R u113 (R u65 Z1720 65) 113),Z3463,(R (R Z6930 u16 16) u70 70),(R u113 (R u65 Z1720 65) 113)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1875,Z3633,(R Z7294 u16 16)⟩,⟨Z389,(R u107 Z2232 107),(R (R (R Z4714 u56 56) u120 120) u126 126),Z389⟩,⟨(R u113 (R u65 Z876 65) 113),(R u49 Z2528 49),(R Z5374 u96 96),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u94 (R u90 Z1346 90) 94),(R u127 (R u107 Z3044 107) 127),(R (R (R Z5848 u56 56) u120 120) u126 126),(R u94 (R u90 Z1346 90) 94)⟩⟩,⟨⟨(R u65 Z71 65),Z1981,Z3721,Z7419⟩,⟨(R u90 (R u78 Z504 78) 90),(R u107 Z2273 107),(R Z4881 u126 126),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1009,(R u113 Z2602 113),(R (R (R (R Z5504 u56 56) u86 86) u120 120) u126 126),Z1009⟩,⟨(R Z1437 u26 26),(R Z3183 u30 30),Z6350,(R Z1437 u26 26)⟩⟩,⟨⟨Z184,Z2060,Z3830,Z184⟩,⟨(R Z590 u16 16),(R (R u109 Z2328 109) u111 111),(R (R (R Z5017 u56 56) u96 96) u120 120),(R Z590 u16 16)⟩,⟨Z1096,(R Z2677 u120 120),(R (R Z5712 u93 93) u96 96),Z1096⟩,⟨Z1578,Z3357,Z6825,Z1578⟩⟩,⟨⟨Z320,(R u109 (R u107 Z2140 107) 109),(R (R Z4240 u56 56) u120 120),Z320⟩,⟨(R Z772 u111 111),(R Z2483 u111 111),(R Z5260 u93 93),(R Z772 u111 111)⟩,⟨Z1212,(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R (R Z5775 u56 56) u96 96) u120 120),Z1212⟩,⟨Z1755,Z3489,(R Z6938 u70 70),Z1755⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1885,Z3654,(R Z7322 u16 16)⟩,⟨(R u1 Z414 1),(R (R u107 Z2241 107) u111 111),(R (R Z4780 u56 56) u120 120),(R u1 Z414 1)⟩,⟨Z941,(R u113 Z2549 113),(R (R Z5408 u56 56) u120 120),Z941⟩,⟨Z1360,(R u64 Z3070 64),(R (R (R Z5858 u56 56) u120 120) u126 126),Z1360⟩⟩,⟨⟨(R u65 Z115 65),Z2018,Z3756,Z7489⟩,⟨(R u43 Z531 43),(R u107 Z2277 107),(R (R Z4898 u56 56) u120 120),(R u43 Z531 43)⟩,⟨Z1021,Z2628,(R (R (R Z5555 u56 56) u87 87) u120 120),Z1021⟩,⟨(R u90 Z1453 90),(R u64 Z3276 64),Z6422,(R u90 Z1453 90)⟩⟩,⟨⟨Z192,Z2076,Z3866,Z192⟩,⟨Z617,(R u45 Z2335 45),(R (R Z5038 u56 56) u120 120),Z617⟩,⟨Z1102,(R u113 Z2708 113),(R Z5729 u93 93),Z1102⟩,⟨Z1589,Z3412,(R (R Z6919 u16 16) u70 70),Z1589⟩⟩,⟨⟨(R Z350 u87 87),Z2176,(R (R Z4498 u56 56) u120 120),(R Z350 u87 87)⟩,⟨(R u78 Z805 78),(R u49 Z2490 49),(R (R (R Z5273 u56 56) u96 96) u120 120),(R u78 Z805 78)⟩,⟨(R (R (R (R Z1249 u86 86) u87 87) u96 96) u120 120),(R (R Z2836 u87 87) u120 120),(R (R (R Z5783 u56 56) u96 96) u120 120),(R (R (R (R Z1249 u86 86) u87 87) u96 96) u120 120)⟩,⟨Z1781,Z3498,(R Z6963 u70 70),Z1781⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u45 Z1898 45),Z3675,(R Z7330 u16 16)⟩,⟨(R (R Z480 u14 14) u26 26),(R u43 Z2247 43),Z4846,(R (R Z480 u14 14) u26 26)⟩,⟨(R Z988 u87 87),(R u113 Z2553 113),(R (R (R Z5477 u56 56) u86 86) u120 120),(R Z988 u87 87)⟩,⟨Z1411,Z3102,(R (R (R Z5869 u56 56) u120 120) u126 126),Z1411⟩⟩,⟨⟨Z156,(R Z2044 u111 111),Z3763,Z7593⟩,⟨(R u107 Z556 107),(R u45 Z2311 45),Z4946,(R u107 Z556 107)⟩,⟨Z1028,Z2652,(R (R (R (R Z5582 u56 56) u87 87) u120 120) u126 126),Z1028⟩,⟨(R Z1488 u30 30),Z3317,Z6442,(R Z1488 u30 30)⟩⟩,⟨⟨(R u65 Z232 65),Z2084,Z3881,(R u65 Z232 65)⟩,⟨(R u94 (R u78 Z700 78) 94),(R u109 (R u78 Z2359 78) 109),(R (R Z5051 u56 56) u120 120),(R u94 (R u78 Z700 78) 94)⟩,⟨Z1111,(R u113 Z2719 113),(R (R (R Z5747 u56 56) u93 93) u120 120),Z1111⟩,⟨(R (R Z1646 u16 16) u30 30),Z3432,(R (R Z6925 u16 16) u70 70),(R (R Z1646 u16 16) u30 30)⟩⟩,⟨⟨Z365,(R u43 Z2216 43),(R (R (R Z4576 u56 56) u96 96) u120 120),Z365⟩,⟨(R u78 Z818 78),(R u113 Z2506 113),(R Z5290 u126 126),(R u78 Z818 78)⟩,⟨(R Z1278 u26 26),Z2963,(R (R Z5811 u56 56) u120 120),(R Z1278 u26 26)⟩,⟨(R u43 Z1793 43),Z3581,(R Z6997 u70 70),(R u43 Z1793 43)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10859 ok10859)
