import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s31344 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 130307900154029) (lf 1071947981517602854) (lf 57349)) (node (lf 84122774184073) (lf 3375457) (lf 84122774184073) (lf 84122774184073)) (node (lf 102816485367955) (lf 14227767324) (lf 102816485367955) (lf 102816485367955)) (node (lf 44535523155985) (lf 14228095060) (lf 44535523155985) (lf 44535523155985))) (node (node (lf 40133852209159) (lf 17114783975) (lf 40133852209159) (lf 40133852209159)) (node (lf 1351717) (lf 1144021518340046878) (lf 1351717) (lf 1351717)) (node (lf 100067639099544) (lf 6862999535715749363752) (lf 100067639099544) (lf 100067639099544)) (node (lf 1728711) (lf 122606687879206) (lf 1728711) (lf 1728711))) (node (node (lf 7527046280383705464964) (lf 3457287) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879653513) (lf 86871082516496) (lf 11879653513) (lf 11879653513)) (node (lf 860289795624386718) (lf 116559910174766) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101305045) (lf 1099005866588143720) (lf 15101305045) (lf 15101305045))) (node (node (lf 114909770817673) (lf 3227955) (lf 114909770817673) (lf 114909770817673)) (node (lf 61026049810471) (lf 10201071640) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560262142083443769480) (lf 112162668904506) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443547845) (lf 1062937482385784844) (lf 16443547845) (lf 16443547845)))) (node (node (node (lf 1138823) (lf 140203773485231) (lf 882803394237464626) (lf 1138823)) (node (lf 3959676955) (lf 3178861) (lf 3959676955) (lf 3959676955)) (node (lf 1387172460461588500) (lf 783713204902936606) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 123709085573265) (lf 950349690455752712) (lf 123709085573265) (lf 123709085573265))) (node (node (lf 92919001325703) (lf 8389615675) (lf 92919001325703) (lf 92919001325703)) (node (lf 125906229502117) (lf 13087719478) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819325083) (lf 9371873823335123632168) (lf 12819325083) (lf 12819325083)) (node (lf 5973286937) (lf 134155385176180) (lf 5973286937) (lf 5973286937))) (node (node (lf 113809185431691) (lf 3522833) (lf 113809185431691) (lf 113809185431691)) (node (lf 102815948431499) (lf 95667175669776) (lf 102815948431499) (lf 102815948431499)) (node (lf 97926681079912863791333380) (lf 7527172400960118521908) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976714764496) (lf 6124985639985762959368) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 12013756563) (lf 3522875) (lf 12013756563) (lf 12013756563)) (node (lf 96218744414351) (lf 136349643374616) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114947140) (lf 109959484866624) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15503777959) (lf 792721504877281294) (lf 15503777959) (lf 15503777959)))) (node (node (node (lf 4630618117) (lf 16846315699) (lf 6567788577942053109796) (lf 4630618117)) (node (lf 10551960965571011592206) (lf 3375481) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16443154581) (lf 900806791725056030) (lf 16443154581) (lf 16443154581)) (node (lf 1990867) (lf 950352989259120652) (lf 1990867) (lf 1990867))) (node (node (lf 5033517067) (lf 1148555360443678942) (lf 5033517067) (lf 5033517067)) (node (lf 127005875364007) (lf 13825761358) (lf 127005875364007) (lf 127005875364007)) (node (lf 12483723436) (lf 7822320301741961707564) (lf 12483723436) (lf 12483723436)) (node (lf 1007709) (lf 950367284655325222) (lf 1007709) (lf 1007709))) (node (node (lf 1187857) (lf 3359007) (lf 1187857) (lf 1187857)) (node (lf 59926672416781) (lf 7822320286348798918672) (lf 59926672416781) (lf 59926672416781)) (node (lf 13893181639) (lf 8264979114614571089974) (lf 13893181639) (lf 13893181639)) (node (lf 1892581) (lf 6494001586253917896712) (lf 1892581) (lf 1892581))) (node (node (lf 117110136316053) (lf 3375433) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737416622121) (lf 783720896249823260) (lf 35737416622121) (lf 35737416622121)) (node (lf 8707854109071898132676) (lf 16643981376) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136904835670185) (lf 765699907515662356) (lf 136904835670185) (lf 136904835670185)))) (node (node (node (lf 1006706695) (lf 1117027414004498612) (lf 8707655927592038826022) (lf 1006706695)) (node (lf 123705863954585) (lf 13087473688) (lf 123705863954585) (lf 123705863954585)) (node (lf 12819292311) (lf 9371900839435329765406) (lf 12819292311) (lf 12819292311)) (node (lf 9003002018649834406036) (lf 122606285127700) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 24740957921293) (lf 1729451534196670528) (lf 24740957921293) (lf 24740957921293)) (node (lf 57727649128457) (lf 17046683715) (lf 57727649128457) (lf 57727649128457)) (node (lf 69823216705567) (lf 7527109347266800336942) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056403) (lf 950367285460631602) (lf 2056403) (lf 2056403))) (node (node (lf 88520417992845) (lf 3309863) (lf 88520417992845) (lf 88520417992845)) (node (lf 130303739076749) (lf 711652308303462424) (lf 130303739076749) (lf 130303739076749)) (node (lf 99135754527527676485877768) (lf 113261912113206) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852597349) (lf 8781532959386884407304) (lf 7852597349) (lf 7852597349))) (node (node (lf 10671562903) (lf 3293521) (lf 10671562903) (lf 10671562903)) (node (lf 797232803100295312) (lf 1116992771199516700) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 131405666967755) (lf 123158993305676) (lf 131405666967755) (lf 131405666967755)) (node (lf 15906726059) (lf 792723705108496420) (lf 15906726059) (lf 15906726059))))) (node (node (node (node (lf 90119) (lf 1067481769849749676) (lf 882798996190953514) (lf 90119)) (node (lf 88520954912905) (lf 3514795) (lf 88520954912905) (lf 88520954912905)) (node (lf 133603213598867) (lf 1015836) (lf 133603213598867) (lf 133603213598867)) (node (lf 53331750395977) (lf 15033401440) (lf 53331750395977) (lf 53331750395977))) (node (node (lf 40133852274697) (lf 2039929) (lf 40133852274697) (lf 40133852274697)) (node (lf 55528894308389) (lf 1008913530189774888) (lf 55528894308389) (lf 55528894308389)) (node (lf 136351657033880) (lf 98967321215016) (lf 136351657033880) (lf 136351657033880)) (node (lf 1630359) (lf 122607358967856) (lf 1630359) (lf 1630359))) (node (node (lf 1171471) (lf 3178765) (lf 1171471) (lf 1171471)) (node (lf 1400875) (lf 7379454313390888255504) (lf 1400875) (lf 1400875)) (node (lf 1144019320927797406) (lf 9371954891426951331886) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 794719) (lf 5239505895649074839560) (lf 794719) (lf 794719))) (node (node (lf 7674638247921714299016) (lf 3375413) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 91277957943850287122137102) (lf 7822320290746845429784) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5302214667) (lf 116560715481146) (lf 5302214667) (lf 5302214667)) (node (lf 7449944167) (lf 6493992581253686394892) (lf 7449944167) (lf 7449944167)))) (node (node (node (lf 1204363) (lf 1144045712696983758) (lf 1071954578587369522) (lf 1204363)) (node (lf 12550627475) (lf 3162479) (lf 12550627475) (lf 12550627475)) (node (lf 16443154611) (lf 9150395795362336374814) (lf 16443154611) (lf 16443154611)) (node (lf 123709085524113) (lf 1004399483054063624) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 110510650499205) (lf 17114816699) (lf 110510650499205) (lf 110510650499205)) (node (lf 8412526040113757855906) (lf 1116994973108994106) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 16845856947) (lf 1008898683830009896) (lf 16845856947) (lf 16845856947)) (node (lf 16711885013) (lf 950357388916310052) (lf 16711885013) (lf 16711885013))) (node (node (lf 113810124972175) (lf 3293461) (lf 113810124972175) (lf 113810124972175)) (node (lf 8633859947400709554314) (lf 810727106085814288) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 125908377215173) (lf 112162266251316) (lf 125908377215173) (lf 125908377215173)) (node (lf 1013431976446263456) (lf 765699906710355976) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 46730922074131) (lf 3408193) (lf 46730922074131) (lf 46730922074131)) (node (lf 131403384971407) (lf 756691601501437980) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306155323595) (lf 112158508154944) (lf 130306155323595) (lf 130306155323595)) (node (lf 13282196222757368004680) (lf 1098966279539032078) (lf 13282196222757368004680) (lf 13282196222757368004680)))) (node (node (node (lf 9463472261) (lf 68727597867061) (lf 6494019616045590200356) (lf 9463472261)) (node (lf 86441664369572064459407374) (lf 3187075) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638307680279) (lf 1116979577060065310) (lf 34638307680279) (lf 34638307680279)) (node (lf 64327672045589) (lf 950349690858405902) (lf 64327672045589) (lf 64327672045589))) (node (node (lf 13624254603) (lf 9408965512754617893054) (lf 13624254603) (lf 13624254603)) (node (lf 8486322021408760414342) (lf 116561319788628) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 35738356244527) (lf 113261241024556) (lf 35738356244527) (lf 35738356244527)) (node (lf 679963) (lf 1071972720931880998) (lf 679963) (lf 679963))) (node (node (lf 26939175854089) (lf 3490079) (lf 26939175854089) (lf 26939175854089)) (node (lf 130304007577771) (lf 113259361976336) (lf 130304007577771) (lf 130304007577771)) (node (lf 13893165191) (lf 9371783759039157452854) (lf 13893165191) (lf 13893165191)) (node (lf 1876131) (lf 8560036922513145774088) (lf 1876131) (lf 1876131))) (node (node (lf 954862087250813074) (lf 3539273) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 35737416605713) (lf 95661806960668) (lf 35737416605713) (lf 35737416605713)) (node (lf 8707854107422429315212) (lf 1144050653250650176) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9150634525732254580904) (lf 882793497827508244) (lf 9150634525732254580904) (lf 9150634525732254580904)))) (node (node (node (lf 79187223900077411688054791) (lf 1117027413064843444) (lf 8560172046994641551398) (lf 79187223900077411688054791)) (node (lf 123156108132504) (lf 116561319460892) (lf 123156108132504) (lf 123156108132504)) (node (lf 100617327796375) (lf 10604216350) (lf 100617327796375) (lf 100617327796375)) (node (lf 729159) (lf 950357387842568212) (lf 729159) (lf 729159))) (node (node (lf 42334217805837) (lf 3219847) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879653543) (lf 139651063988348) (lf 11879653543) (lf 11879653543)) (node (lf 69823216607263) (lf 837765196524503086) (lf 69823216607263) (lf 69823216607263)) (node (lf 2056347) (lf 1071972721737187378) (lf 2056347) (lf 2056347))) (node (node (lf 97316511015049) (lf 3244331) (lf 97316511015049) (lf 97316511015049)) (node (lf 26941189349415) (lf 7822176175558769311768) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912455614601) (lf 136351656640566) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693637) (lf 9002947931467330224136) (lf 7315693637) (lf 7315693637))) (node (node (lf 12282159251) (lf 3473749) (lf 12282159251) (lf 12282159251)) (node (lf 1466419) (lf 109955995140124) (lf 1466419) (lf 1466419)) (node (lf 131405666967695) (lf 139651667968076) (lf 131405666967695) (lf 131405666967695)) (node (lf 15772246187) (lf 936838893184614436) (lf 15772246187) (lf 15772246187))))) (node (node (node (node (lf 548875) (lf 1957999) (lf 1098971778305130538) (lf 548875)) (node (lf 10805780617) (lf 3228003) (lf 10805780617) (lf 10805780617)) (node (lf 8929061900174174208146) (lf 756691603112132638) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12396576851988690042896) (lf 16644014200) (lf 12396576851988690042896) (lf 12396576851988690042896))) (node (node (lf 79791760533807327459983364) (lf 16712130805) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88255274378863047984037892) (lf 954870335466537012) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 34638576115739) (lf 927833887450071080) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510288981) (lf 122608298491966) (lf 6510288981) (lf 6510288981))) (node (node (lf 43432789811215) (lf 3162383) (lf 43432789811215) (lf 43432789811215)) (node (lf 90067113590792198824411146) (lf 92368640737296) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 565315) (lf 1116988373421981742) (lf 565315) (lf 565315)) (node (lf 1843423) (lf 7674476113383164837896) (lf 1843423) (lf 1843423))) (node (node (lf 1204243) (lf 3522869) (lf 1204243) (lf 1204243)) (node (lf 131403519221931) (lf 918817895189413912) (lf 131403519221931) (lf 131403519221931)) (node (lf 13893197963) (lf 136351925076026) (lf 13893197963) (lf 13893197963)) (node (lf 7449927719) (lf 6494019602851450667020) (lf 7449927719) (lf 7449927719)))) (node (node (node (lf 7158066364012550996100) (lf 1144045712428351662) (lf 1098982773421408318) (lf 7158066364012550996100)) (node (lf 51129237020685) (lf 3342703) (lf 51129237020685) (lf 51129237020685)) (node (lf 1482917) (lf 100066161770526) (lf 1482917) (lf 1482917)) (node (lf 1008921229322158224) (lf 1004417075240370184) (lf 1008921229322158224) (lf 1008921229322158224))) (node (node (lf 7379454313395251101828) (lf 68727732084845) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1368103) (lf 548928) (lf 1368103) (lf 1368103)) (node (lf 105015911211163) (lf 6641611587432091074604) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272217) (lf 1044951123033391140) (lf 15101272217) (lf 15101272217))) (node (node (lf 96217938911367) (lf 3473689) (lf 96217938911367) (lf 96217938911367)) (node (lf 26941055131685) (lf 837748699823554576) (lf 26941055131685) (lf 26941055131685)) (node (lf 8412670172896167502018) (lf 1008905280899776564) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 827459) (lf 1044923083607834632) (lf 827459) (lf 827459))) (node (node (lf 46732801187861) (lf 3547567) (lf 46732801187861) (lf 46732801187861)) (node (lf 131404458745999) (lf 900806791724777500) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306155323589) (lf 113258019799104) (lf 130306155323589) (lf 130306155323589)) (node (lf 13282196222757367775272) (lf 8560036925811680657422) (lf 13282196222757367775272) (lf 13282196222757367775272)))) (node (node (node (lf 10000375941) (lf 112434528969722038816768052) (lf 8707655926492527198244) (lf 10000375941)) (node (lf 105014032031887) (lf 3441021) (lf 105014032031887) (lf 105014032031887)) (node (lf 11437512784544503578662) (lf 109961766567966) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 102762974726248130400632852) (lf 950363984509779982) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 13624500363) (lf 8523817057) (lf 13624500363) (lf 13624500363)) (node (lf 22542605918217) (lf 1117015865977405536) (lf 22542605918217) (lf 22542605918217)) (node (lf 35738356211743) (lf 139649520484396) (lf 35738356211743) (lf 35738356211743)) (node (lf 104576584825608356753915930) (lf 950363986388828202) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 44531361882121) (lf 3227941) (lf 44531361882121) (lf 44531361882121)) (node (lf 15906218155) (lf 136349106503696) (lf 15906218155) (lf 15906218155)) (node (lf 40136939708425) (lf 1008906378532094006) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892515) (lf 8560054936911655288840) (lf 1892515) (lf 1892515))) (node (node (lf 1237015) (lf 3490125) (lf 1237015) (lf 1237015)) (node (lf 11215841098488869093392) (lf 95665833492508) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 61028331806735) (lf 116561655005256) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449976939) (lf 1098966279941685268) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 11208351879) (lf 8523800631) (lf 7010555475006696325162) (lf 11208351879)) (node (lf 303139) (lf 13087244316) (lf 303139) (lf 303139)) (node (lf 16711606453) (lf 94569274638376) (lf 16711606453) (lf 16711606453)) (node (lf 679959) (lf 1062965520469164052) (lf 679959) (lf 679959))) (node (node (lf 81000834017453136398098436) (lf 3285391) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 15637749927) (lf 711647907975233552) (lf 15637749927) (lf 15637749927)) (node (lf 140200551866551) (lf 954858784151830574) (lf 140200551866551) (lf 140200551866551)) (node (lf 8389402717) (lf 1071972722542493758) (lf 8389402717) (lf 8389402717))) (node (node (lf 114910844559503) (lf 3457327) (lf 114910844559503) (lf 114910844559503)) (node (lf 34637904994343) (lf 98966247473176) (lf 34637904994343) (lf 34637904994343)) (node (lf 128107668906181) (lf 900822184887844922) (lf 128107668906181) (lf 128107668906181)) (node (lf 6778560549) (lf 720657313635139596) (lf 6778560549) (lf 6778560549))) (node (node (lf 6715326495144419672198) (lf 3424599) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 32439284424723) (lf 136347495432220) (lf 32439284424723) (lf 32439284424723)) (node (lf 131405532684431) (lf 123159127523406) (lf 131405532684431) (lf 131405532684431)) (node (lf 59930564993069) (lf 1098968479770247204) (lf 59930564993069) (lf 59930564993069))))) (node (node (node (node (lf 1138821) (lf 13503516619794991923246) (lf 1044931881311469616) (lf 1138821)) (node (lf 2080612379) (lf 3211625) (lf 2080612379) (lf 2080612379)) (node (lf 64324987412517) (lf 94568603549726) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709085573325) (lf 116009483362340) (lf 123709085573325) (lf 123709085573325))) (node (node (lf 79791760605869320014209028) (lf 16712016089) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 125905692598437) (lf 1008913531129298998) (lf 125905692598437) (lf 125905692598437)) (node (lf 11585104751532957909018) (lf 92367298756648) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510288969) (lf 129757338665068) (lf 6510288969) (lf 6510288969))) (node (node (lf 81604190059559036492267526) (lf 3375377) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 90068884532267569981440010) (lf 6641602564839673528336) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1663171) (lf 12080119860) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 6493893499862860808200) (lf 1843297) (lf 1843297))) (node (node (lf 10134659219) (lf 3506487) (lf 10134659219) (lf 10134659219)) (node (lf 105015240155279) (lf 9150539907251877609496) (lf 105015240155279) (lf 105015240155279)) (node (lf 59928820162629) (lf 918844280247222336) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257831) (lf 8707655913298387664908) (lf 15638257831) (lf 15638257831)))) (node (node (node (lf 2483101701) (lf 16577896691) (lf 1098992669026058320) (lf 2483101701)) (node (lf 1279072873654468620) (lf 3277173) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 16443154597) (lf 102265185058846) (lf 16443154597) (lf 16443154597)) (node (lf 942163) (lf 1071972718918615048) (lf 942163) (lf 942163))) (node (node (lf 1138699) (lf 8523735103) (lf 1138699) (lf 1138699)) (node (lf 88859811120685952419553314) (lf 139651063988288) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12483723436) (lf 98967589650476) (lf 12483723436) (lf 12483723436)) (node (lf 9150593986187708924056) (lf 1098994318561935396) (lf 9150593986187708924056) (lf 9150593986187708924056))) (node (node (lf 7600842263877932630150) (lf 3440925) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 59926403964965) (lf 927820693310537744) (lf 59926403964965) (lf 59926403964965)) (node (lf 8412670172895966150788) (lf 1144013269855338548) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 942187) (lf 6493992579054663139336) (lf 942187) (lf 942187))) (node (node (lf 99516071190675) (lf 3260741) (lf 99516071190675) (lf 99516071190675)) (node (lf 8781505959783715618958) (lf 1144001175226662940) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306960629957) (lf 1117009263874179136) (lf 130306960629957) (lf 130306960629957)) (node (lf 128108608430249) (lf 8707718964792682594318) (lf 128108608430249) (lf 128108608430249)))) (node (node (node (lf 13221666949) (lf 136905641205941) (lf 7010555472807673069606) (lf 13221666949)) (node (lf 8191210140627843104910) (lf 3277185) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12282388647) (lf 9371873817837565493278) (lf 12282388647) (lf 12282388647)) (node (lf 121510330671253) (lf 1062965520066510862) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 24740957888523) (lf 8389599297) (lf 24740957888523) (lf 24740957888523)) (node (lf 57727112241161) (lf 16644595832) (lf 57727112241161) (lf 57727112241161)) (node (lf 69823350956063) (lf 100067235512366) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810587) (lf 1062965521945559082) (lf 1810587) (lf 1810587))) (node (node (lf 10035389090457605750796) (lf 3162407) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 15906250925) (lf 83567178907672) (lf 15906250925) (lf 15906250925)) (node (lf 57729259970569) (lf 1144014369366474806) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990851) (lf 7674647250169005228040) (lf 1990851) (lf 1990851))) (node (node (lf 2080563219) (lf 3457359) (lf 2080563219) (lf 2080563219)) (node (lf 97318524493969) (lf 1116991671687872540) (lf 97318524493969) (lf 97318524493969)) (node (lf 100948774286038799349235726) (lf 139651399532616) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7181262891) (lf 8560036929110215540756) (lf 7181262891) (lf 7181262891)))) (node (node (node (lf 7305658333200028598407) (lf 16712130791) (lf 8781532981377116962864) (lf 7305658333200028598407)) (node (lf 1351843) (lf 10940039198) (lf 1351843) (lf 1351843)) (node (lf 12148088985) (lf 8264925063722461151272) (lf 12148088985) (lf 12148088985)) (node (lf 1777875) (lf 116009483894820) (lf 1777875) (lf 1777875))) (node (node (lf 112711552868493) (lf 3350935) (lf 112711552868493) (lf 112711552868493)) (node (lf 128104984289445) (lf 1116971880478375952) (lf 128104984289445) (lf 128104984289445)) (node (lf 105015642808479) (lf 95665833639982) (lf 105015642808479) (lf 105015642808479)) (node (lf 6241820701) (lf 1071972722945146948) (lf 6241820701) (lf 6241820701))) (node (node (lf 97317584773261) (lf 3260721) (lf 97317584773261) (lf 97317584773261)) (node (lf 61027123601455) (lf 102264782405656) (lf 61027123601455) (lf 61027123601455)) (node (lf 8560262142083443769540) (lf 12482773050) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241445) (lf 792721504743063564) (lf 15638241445) (lf 15638241445))) (node (node (lf 1261056275853262868) (lf 3440987) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 92487031301390908245950482) (lf 13422362652) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8781650092016033906830) (lf 1144027563506499662) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429788191944845590572) (lf 855775199403425830) (lf 13429788191944845590572) (lf 13429788191944845590572)))))) (node (node (node (node (node (lf 90117) (lf 130307497500845) (lf 1098969579281874982) (lf 90117)) (node (lf 10268893333) (lf 3408225) (lf 10268893333) (lf 10268893333)) (node (lf 133603213615283) (lf 116556554731548) (lf 133603213615283) (lf 133603213615283)) (node (lf 53331750412361) (lf 139652204838996) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 13745036271621) (lf 17114783927) (lf 13745036271621) (lf 13745036271621)) (node (lf 24741763391493) (lf 783718705078321192) (lf 24741763391493) (lf 24741763391493)) (node (lf 136351657132200) (lf 810740296198815784) (lf 136351657132200) (lf 136351657132200)) (node (lf 2023635) (lf 116009886548010) (lf 2023635) (lf 2023635))) (node (node (lf 918828891648401546) (lf 3227913) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 15637815465) (lf 6346436645261274316816) (lf 15637815465) (lf 15637815465)) (node (lf 1144019321196298414) (lf 123156980039726) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15101305037) (lf 1071986467847127148) (lf 15101305037) (lf 15101305037))) (node (node (lf 114910844690577) (lf 3277107) (lf 114910844690577) (lf 114910844690577)) (node (lf 34637770743823) (lf 1116976278525181976) (lf 34637770743823) (lf 34637770743823)) (node (lf 8560262142083443753096) (lf 918836586887086138) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547813) (lf 1071944681640542220) (lf 16443547813) (lf 16443547813)))) (node (node (node (lf 1204359) (lf 140203773452495) (lf 936846589766008882) (lf 1204359)) (node (lf 10671579283) (lf 3244397) (lf 10671579283) (lf 10671579283)) (node (lf 1482931) (lf 6715425577628246376478) (lf 1482931) (lf 1482931)) (node (lf 123709085556937) (lf 1004392885984198664) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 110511187370119) (lf 8523833403) (lf 110511187370119) (lf 110511187370119)) (node (lf 125905692565637) (lf 1008913531397734458) (lf 125905692565637) (lf 125905692565637)) (node (lf 16845889723) (lf 116559507521576) (lf 16845889723) (lf 16845889723)) (node (lf 8120901657) (lf 950350791846445092) (lf 8120901657) (lf 8120901657))) (node (node (lf 87420906365063) (lf 3358995) (lf 87420906365063) (lf 87420906365063)) (node (lf 129205167055019) (lf 9150368766067990708240) (lf 129205167055019) (lf 129205167055019)) (node (lf 97926681115941660810297348) (lf 7822320306140008218676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8302034753247350751392) (lf 7674512142180183867400) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 7748434236364146507923) (lf 3162431) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131403384971431) (lf 10201563160) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344237589254090412032012) (lf 927853678659469376) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9076870068535266164902) (lf 801728704132038670) (lf 9076870068535266164902) (lf 9076870068535266164902)))) (node (node (node (lf 2483200005) (lf 9224480056519836713138) (lf 7674593222366639472676) (lf 2483200005)) (node (lf 10551960982613777399830) (lf 3408249) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 134702322458773) (lf 918821190502973470) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728659) (lf 950357387305697292) (lf 1728659) (lf 1728659))) (node (node (lf 9597722763) (lf 1148555360443547838) (lf 9597722763) (lf 9597722763)) (node (lf 6715398561535624495238) (lf 13826023502) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1474732) (lf 109962706092076) (lf 1474732) (lf 1474732)) (node (lf 761883) (lf 950373881725190182) (lf 761883) (lf 761883))) (node (node (lf 9346855575561) (lf 3408159) (lf 9346855575561) (lf 9346855575561)) (node (lf 59926403915789) (lf 109960827043856) (lf 59926403915789) (lf 59926403915789)) (node (lf 15503794375) (lf 102266795671606) (lf 15503794375) (lf 15503794375)) (node (lf 1925349) (lf 6567788562548890320904) (lf 1925349) (lf 1925349))) (node (node (lf 117110136283269) (lf 3408201) (lf 117110136283269) (lf 117110136283269)) (node (lf 26941189333009) (lf 819749693805658140) (lf 26941189333009) (lf 26941189333009)) (node (lf 8117504253868195217548) (lf 1015872) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1117020816129425608) (lf 792721505279934484) (lf 1117020816129425608) (lf 1117020816129425608)))) (node (node (node (lf 2617319431) (lf 1117027414004367540) (lf 8560090982201348735014) (lf 2617319431)) (node (lf 123705863954577) (lf 107212987154460) (lf 123705863954577) (lf 123705863954577)) (node (lf 12282290327) (lf 123155906297886) (lf 12282290327) (lf 12282290327)) (node (lf 9002984002601856041108) (lf 950349691261059092) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 42333143965709) (lf 3162371) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318121824421) (lf 17047249022) (lf 97318121824421) (lf 97318121824421)) (node (lf 34638307647519) (lf 7822257252446690033710) (lf 34638307647519) (lf 34638307647519)) (node (lf 1728667) (lf 950373882530496562) (lf 1728667) (lf 1728667))) (node (node (lf 97316511015053) (lf 3326247) (lf 97316511015053) (lf 97316511015053)) (node (lf 15906218125) (lf 86871619387416) (lf 15906218125) (lf 15906218125)) (node (lf 114912455614661) (lf 927841587118587958) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047258181) (lf 8560226073697495678984) (lf 7047258181) (lf 7047258181))) (node (node (lf 10268893319) (lf 3375445) (lf 10268893319) (lf 10268893319)) (node (lf 97318457409680) (lf 102258876825628) (lf 97318457409680) (lf 97318457409680)) (node (lf 114912858300559) (lf 1008918475039309900) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846282987) (lf 801730904363253796) (lf 16846282987) (lf 16846282987))))) (node (node (node (node (lf 155655) (lf 130307833036972) (lf 936842191719497770) (lf 155655)) (node (lf 10805780629) (lf 3539297) (lf 10805780629) (lf 10805780629)) (node (lf 6863008549520194945170) (lf 17046683676) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 44535388905489) (lf 139653010145376) (lf 44535388905489) (lf 44535388905489))) (node (node (lf 40134926016521) (lf 8121131113) (lf 40134926016521) (lf 40134926016521)) (node (lf 55528088969221) (lf 1008913530592428078) (lf 55528088969221) (lf 55528088969221)) (node (lf 136351522816152) (lf 7600878305864728363048) (lf 136351522816152) (lf 136351522816152)) (node (lf 2023575) (lf 116010423418930) (lf 2023575) (lf 2023575))) (node (node (lf 17043571204103) (lf 3244301) (lf 17043571204103) (lf 17043571204103)) (node (lf 25841543503883) (lf 7600815242275805528080) (lf 25841543503883) (lf 25841543503883)) (node (lf 9371806279240076607646) (lf 136351119769646) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 778319) (lf 720652915320127496) (lf 778319) (lf 778319))) (node (node (lf 7674638256168252850316) (lf 3391797) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 97318524510375) (lf 109961363914776) (lf 97318524510375) (lf 97318524510375)) (node (lf 13893214411) (lf 123157785346106) (lf 13893214411) (lf 13893214411)) (node (lf 7986815079) (lf 8707601870102859120652) (lf 7986815079) (lf 7986815079)))) (node (node (node (lf 1597579) (lf 1144045712696983726) (lf 1098976176351641650) (lf 1597579)) (node (lf 12550627467) (lf 3211631) (lf 12550627467) (lf 12550627467)) (node (lf 12148170917) (lf 810734802667208734) (lf 12148170917) (lf 12148170917)) (node (lf 1008921229322191048) (lf 950357387037261832) (lf 1008921229322191048) (lf 1008921229322191048))) (node (node (lf 110512261177481) (lf 16846315707) (lf 110512261177481) (lf 110512261177481)) (node (lf 8412490009117514285188) (lf 123158389325888) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12550758555) (lf 136350717116456) (lf 12550758555) (lf 12550758555)) (node (lf 14564368537) (lf 950363985986175012) (lf 14564368537) (lf 14564368537))) (node (node (lf 113811198713999) (lf 3375385) (lf 113811198713999) (lf 113811198713999)) (node (lf 8633913990596238000266) (lf 819734301314039824) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 117111478853765) (lf 113261777895476) (lf 117111478853765) (lf 117111478853765)) (node (lf 843877) (lf 792721504474628104) (lf 843877) (lf 843877))) (node (node (lf 29139004497941) (lf 3440961) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015105872015) (lf 774706000279355420) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886871749) (lf 1144026463994478656) (lf 130305886871749) (lf 130305886871749)) (node (lf 13282196222757368004648) (lf 7010501416418004992014) (lf 13282196222757368004648) (lf 13282196222757368004648)))) (node (node (node (lf 10000343173) (lf 66528305913909) (lf 8707628904894762926116) (lf 10000343173)) (node (lf 105014166282395) (lf 3219847) (lf 105014166282395) (lf 105014166282395)) (node (lf 65425170161715) (lf 86869740617758) (lf 65425170161715) (lf 65425170161715)) (node (lf 64327135043605) (lf 950350790370050062) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 11476787339) (lf 8523849849) (lf 11476787339) (lf 11476787339)) (node (lf 8486322024707295297670) (lf 1144030866671910996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 35738356244511) (lf 123156845821996) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007691) (lf 1098994318696153126) (lf 1007691) (lf 1007691))) (node (node (lf 44531361898505) (lf 3522847) (lf 44531361898505) (lf 44531361898505)) (node (lf 11611234469) (lf 927820696397660176) (lf 11611234469) (lf 11611234469)) (node (lf 8486430125394151096454) (lf 900819985864589366) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925351) (lf 6494019600652427411464) (lf 1925351) (lf 1925351))) (node (node (lf 7822230218758660702340) (lf 3375437) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737416572945) (lf 954858784151683100) (lf 35737416572945) (lf 35737416572945)) (node (lf 8707854109071898083468) (lf 7822338331533634011208) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1117020816129196200) (lf 936836693356052500) (lf 1117020816129196200) (lf 1117020816129196200)))) (node (node (node (lf 9597689991) (lf 2023543) (lf 8560226090190170095654) (lf 9597689991)) (node (lf 123156108132496) (lf 123158389325852) (lf 123156108132496) (lf 123156108132496)) (node (lf 9076653868811560468630) (lf 139648580960286) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 974937) (lf 950363984912433172) (lf 974937) (lf 974937))) (node (node (lf 80999653353768227677749252) (lf 3227907) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318121824393) (lf 7822104113566684741648) (lf 97318121824393) (lf 97318121824393)) (node (lf 96114251527134608856891438) (lf 9371783754641110941742) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 9224371956932425629850) (lf 1098994319501459506) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 114908697059465) (lf 3260715) (lf 114908697059465) (lf 114908697059465)) (node (lf 34637904994347) (lf 92369177608216) (lf 34637904994347) (lf 34637904994347)) (node (lf 128106595147913) (lf 12214829110) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693605) (lf 720654015100207116) (lf 7315693605) (lf 7315693605))) (node (node (lf 10671546503) (lf 3490133) (lf 10671546503) (lf 10671546503)) (node (lf 32439284441139) (lf 113254932676636) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405532717255) (lf 9372062994310682837068) (lf 131405532717255) (lf 131405532717255)) (node (lf 9224444023324234301610) (lf 1044925284241702948) (lf 9224444023324234301610) (lf 9224444023324234301610))))) (node (node (node (node (lf 548883) (lf 69826438324303) (lf 801737501433020464) (lf 548883)) (node (lf 14563942553) (lf 3309923) (lf 14563942553) (lf 14563942553)) (node (lf 8929061901273685835922) (lf 7600815249972386922526) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12396644407632502259728) (lf 139654620758136) (lf 12396644407632502259728) (lf 12396644407632502259728))) (node (node (lf 79791760605864921497911300) (lf 16712130793) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88255274414891845003001860) (lf 12080930868) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 67624193450035) (lf 954855485616947240) (lf 67624193450035) (lf 67624193450035)) (node (lf 5973385289) (lf 116011631378500) (lf 5973385289) (lf 5973385289))) (node (node (lf 43433863553039) (lf 3211535) (lf 43433863553039) (lf 43433863553039)) (node (lf 90068884532267570048622626) (lf 9150341744470226436112) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 581699) (lf 1144009971320455214) (lf 581699) (lf 581699)) (node (lf 1827023) (lf 8559919828922833928200) (lf 1827023) (lf 1827023))) (node (node (lf 1543675923) (lf 3359031) (lf 1543675923) (lf 1543675923)) (node (lf 105015240155303) (lf 113259898847256) (lf 105015240155303) (lf 105015240155303)) (node (lf 8634004080183119200394) (lf 12483264570) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040927463) (lf 8707628891700623392780) (lf 16040927463) (lf 16040927463)))) (node (node (node (lf 1089541) (lf 9372022478413690945710) (lf 1062957274937262148) (lf 1089541)) (node (lf 1279038238836817932) (lf 3482023) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1482901) (lf 9150404802561591132190) (lf 1482901) (lf 1482901)) (node (lf 1008921229187940496) (lf 1044951121154342920) (lf 1008921229187940496) (lf 1008921229187940496))) (node (node (lf 7379454317793297612932) (lf 8389566573) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 30239724216359) (lf 1597504) (lf 30239724216359) (lf 30239724216359)) (node (lf 138001528610987) (lf 95669054717996) (lf 138001528610987) (lf 138001528610987)) (node (lf 16711885001) (lf 1044957720103157796) (lf 16711885001) (lf 16711885001))) (node (node (lf 113811198828687) (lf 3522841) (lf 113811198828687) (lf 113811198828687)) (node (lf 26941055131661) (lf 102264245534736) (lf 26941055131661) (lf 26941055131661)) (node (lf 7822338331541218279556) (lf 136351522422836) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 876647) (lf 1062937482117349384) (lf 876647) (lf 876647))) (node (node (lf 83418980840614172431630340) (lf 3178821) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7010555477762724118670) (lf 10603446300) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912724033677) (lf 1144027563506122816) (lf 114912724033677) (lf 114912724033677)) (node (lf 13282196222757233557544) (lf 7010528438015769264142) (lf 13282196222757233557544) (lf 13282196222757233557544)))) (node (node (node (lf 11074117765) (lf 112434676543674628493180980) (lf 8560226089090658467876) (lf 11074117765)) (node (lf 105014031999119) (lf 3359103) (lf 105014031999119) (lf 105014031999119)) (node (lf 11437512784544503578646) (lf 112160789856286) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 102762974708232082422267924) (lf 950367283044712462) (lf 102762974708232082422267924) (lf 102762974708232082422267924))) (node (node (lf 7453250302387237781643) (lf 8523817025) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 57727112241189) (lf 123158389555296) (lf 57727112241189) (lf 57727112241189)) (node (lf 69823350956087) (lf 7822230230848925761582) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810643) (lf 950367284923760682) (lf 1810643) (lf 1810643))) (node (node (lf 44533509398541) (lf 3260709) (lf 44533509398541) (lf 44533509398541)) (node (lf 130303739125901) (lf 9664692240) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729259986953) (lf 12214337590) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990891) (lf 7010555456314998652936) (lf 1990891) (lf 1990891))) (node (node (lf 2080579607) (lf 3359055) (lf 2080579607) (lf 2080579607)) (node (lf 11215908654132681342992) (lf 1144009971319816220) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 61028197556239) (lf 1008916276016054344) (lf 61028197556239) (lf 61028197556239)) (node (lf 7315742763) (lf 6125057704176870785044) (lf 7315742763) (lf 7315742763)))) (node (node (node (lf 13355835527) (lf 7986798647) (lf 8707655929791062081578) (lf 13355835527)) (node (lf 319523) (lf 954870333990141982) (lf 319523) (lf 319523)) (node (lf 12282306713) (lf 6641611585233067819048) (lf 12282306713) (lf 12282306713)) (node (lf 581655) (lf 1071972719723921428) (lf 581655) (lf 581655))) (node (node (lf 95117487743115) (lf 3293443) (lf 95117487743115) (lf 95117487743115)) (node (lf 128104447402121) (lf 837748699420655632) (lf 128104447402121) (lf 128104447402121)) (node (lf 105015911243935) (lf 1008901980485582894) (lf 105015911243935) (lf 105015911243935)) (node (lf 6510321693) (lf 1098994320306765886) (lf 6510321693) (lf 6510321693))) (node (node (lf 88520417976457) (lf 3178801) (lf 88520417976457) (lf 88520417976457)) (node (lf 26941189316623) (lf 819738699360550936) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595131529) (lf 918836583665762362) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906709733) (lf 738678309214519308) (lf 15906709733) (lf 15906709733))) (node (node (lf 1253401) (lf 3473751) (lf 1253401) (lf 1253401)) (node (lf 63225610002451) (lf 8322023452) (lf 63225610002451) (lf 63225610002451)) (node (lf 8781650092566125297862) (lf 136353267253326) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68726792429645) (lf 765703206855852070) (lf 68726792429645) (lf 68726792429645))))) (node (node (node (node (lf 1204357) (lf 13503584176538449985582) (lf 1062946279820984368) (lf 1204357)) (node (lf 1946378259) (lf 3228009) (lf 1946378259) (lf 1946378259)) (node (lf 64324987412501) (lf 783713200876404766) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912858316945) (lf 116009886015530) (lf 114912858316945) (lf 114912858316945))) (node (node (lf 84122371432583) (lf 1121531563521933528) (lf 84122371432583) (lf 84122371432583)) (node (lf 99517145063557) (lf 12214255651) (lf 99517145063557) (lf 99517145063557)) (node (lf 11585104751532957843482) (lf 7822320299542938452008) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8120967257) (lf 130856044986478) (lf 8120967257) (lf 8120967257))) (node (node (lf 81605370723237347941498886) (lf 3408145) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 102816082665643) (lf 774698305040252944) (lf 102816082665643) (lf 102816082665643)) (node (lf 1613893) (lf 1116991671687970868) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 7674485120582419595272) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10403094675) (lf 3359035) (lf 10403094675) (lf 10403094675)) (node (lf 131404458762415) (lf 123155503644696) (lf 131404458762415) (lf 131404458762415)) (node (lf 44535388872717) (lf 954873077803057216) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911047) (lf 8781442889593360089100) (lf 16040911047) (lf 16040911047)))) (node (node (node (lf 4630585349) (lf 16443662515) (lf 1071986464424575084) (lf 4630585349)) (node (lf 1279072873654419468) (lf 3309941) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 16443154581) (lf 9150422816960100646942) (lf 16443154581) (lf 16443154581)) (node (lf 679955) (lf 1098994316682887176) (lf 679955) (lf 679955))) (node (node (lf 1006739467) (lf 115457101795695841518534718) (lf 1006739467) (lf 1006739467)) (node (lf 88859811084653856798556166) (lf 13423108168) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12483723436) (lf 100067101294636) (lf 12483723436) (lf 12483723436)) (node (lf 778333) (lf 950352991003951142) (lf 778333) (lf 778333))) (node (node (lf 7600842271574581174410) (lf 3473693) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 59926403964941) (lf 9664200720) (lf 59926403964941) (lf 59926403964941)) (node (lf 1630279) (lf 837769590544482358) (lf 1630279) (lf 1630279)) (node (lf 876611) (lf 7674584199774221926408) (lf 876611) (lf 876611))) (node (node (lf 117110136283283) (lf 3293509) (lf 117110136283283) (lf 117110136283283)) (node (lf 8781505959233624260750) (lf 92363272028188) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121509793800333) (lf 116556554731584) (lf 121509793800333) (lf 121509793800333)) (node (lf 136904835899593) (lf 8781505941087655018510) (lf 136904835899593) (lf 136904835899593)))) (node (node (node (lf 13221798021) (lf 136905641074869) (lf 7231916401692590342182) (lf 13221798021)) (node (lf 8191210140627843072142) (lf 10939924496) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12282388631) (lf 116558836432926) (lf 12282388631) (lf 12282388631)) (node (lf 134704470204565) (lf 1071972719321268238) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 42333143932939) (lf 8389402689) (lf 42333143932939) (lf 42333143932939)) (node (lf 26940786647049) (lf 1335420) (lf 26940786647049) (lf 26940786647049)) (node (lf 34638576148511) (lf 9150404811357684154414) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827019) (lf 1071972721200316458) (lf 1827019) (lf 1827019))) (node (node (lf 10035389090457605750792) (lf 3211559) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 130304007577741) (lf 10200776728) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729796874249) (lf 109963377180726) (lf 57729796874249) (lf 57729796874249)) (node (lf 8929278100447367282850) (lf 8560090965708674318344) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2080563207) (lf 3490127) (lf 2080563207) (lf 2080563207)) (node (lf 97318390276241) (lf 1144013269854748700) (lf 97318390276241) (lf 97318390276241)) (node (lf 100949364644900102929465358) (lf 1144024264971616328) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040960235) (lf 9002758786880050085908) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 1122313) (lf 16712130743) (lf 8560226095687728234544) (lf 1122313)) (node (lf 1368227) (lf 10603749406) (lf 1368227) (lf 1368227)) (node (lf 16711590057) (lf 95668786282536) (lf 16711590057) (lf 16711590057)) (node (lf 1777863) (lf 90170691674148) (lf 1777863) (lf 1777863))) (node (node (lf 112711552835717) (lf 3514795) (lf 112711552835717) (lf 112711552835717)) (node (lf 11342749833) (lf 79173158928400) (lf 11342749833) (lf 11342749833)) (node (lf 140200551833775) (lf 1144009971319963694) (lf 140200551833775) (lf 140200551833775)) (node (lf 8389369933) (lf 1098994320709419076) (lf 8389369933) (lf 8389369933))) (node (node (lf 114909770817677) (lf 3309873) (lf 114909770817677) (lf 114909770817677)) (node (lf 61026184060943) (lf 9150422813661565763608) (lf 61026184060943) (lf 61026184060943)) (node (lf 7969930299079227113608) (lf 1116994970222854202) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443613413) (lf 855771899526365196) (lf 16443613413) (lf 16443613413))) (node (node (lf 10330573011789929414664) (lf 3490139) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 92487031319405306755432466) (lf 13690830876) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1712209) (lf 123159530176596) (lf 1712209) (lf 1712209)) (node (lf 13429720636300764741676) (lf 882796797167697958) (lf 13429720636300764741676) (lf 13429720636300764741676)))))) (node (node (node (node (node (lf 155653) (lf 130307833233612) (lf 792727003643379754) (lf 155653)) (node (lf 10805780631) (lf 3440993) (lf 10805780631) (lf 10805780631)) (node (lf 102816619585683) (lf 15033171996) (lf 102816619585683) (lf 102816619585683)) (node (lf 44535523123217) (lf 1144030862041382996) (lf 44535523123217) (lf 44535523123217))) (node (node (lf 40133315338245) (lf 16577781943) (lf 40133315338245) (lf 40133315338245)) (node (lf 55528357437477) (lf 878304193193394216) (lf 55528357437477) (lf 55528357437477)) (node (lf 136351657132184) (lf 7527082322370501181480) (lf 136351657132184) (lf 136351657132184)) (node (lf 1728663) (lf 122606956314666) (lf 1728663) (lf 1728663))) (node (node (lf 918828891447050372) (lf 3293449) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 15637749897) (lf 6862945479326081286160) (lf 15637749897) (lf 15637749897)) (node (lf 1144019321196298398) (lf 9150593962542034059310) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 14832804045) (lf 1099008065611399276) (lf 14832804045) (lf 14832804045))) (node (node (lf 6493974569610265067656) (lf 3309875) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 61026049810447) (lf 83571205734424) (lf 61026049810447) (lf 61026049810447)) (node (lf 1663051) (lf 113262180548666) (lf 1663051) (lf 1663051)) (node (lf 15369543845) (lf 1098966279404814348) (lf 15369543845) (lf 15369543845)))) (node (node (node (lf 1335431) (lf 140203773452463) (lf 1044932980823097394) (lf 1335431)) (node (lf 10671579275) (lf 3309933) (lf 10671579275) (lf 10671579275)) (node (lf 12148170917) (lf 810734798640676894) (lf 12148170917) (lf 12148170917)) (node (lf 114912724066449) (lf 950350789967396872) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 84122371432581) (lf 17114816755) (lf 84122371432581) (lf 84122371432581)) (node (lf 125906229436549) (lf 12483584058) (lf 125906229436549) (lf 125906229436549)) (node (lf 12550824107) (lf 9371900844932887904296) (lf 12550824107) (lf 12550824107)) (node (lf 15101272277) (lf 950352990869733412) (lf 15101272277) (lf 15101272277))) (node (node (lf 113809185431687) (lf 3178773) (lf 113809185431687) (lf 113809185431687)) (node (lf 6862972516324592599178) (lf 783705508321542160) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 97926681115943859833552900) (lf 109963242962996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1013431976714764448) (lf 738678308946083848) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1220629) (lf 3350935) (lf 1220629) (lf 1220629)) (node (lf 105015105904783) (lf 139648178307096) (lf 105015105904783) (lf 105015105904783)) (node (lf 100344827939109294114947084) (lf 13690830912) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1908841) (lf 855771899660582926) (lf 1908841) (lf 1908841)))) (node (node (node (lf 4630683653) (lf 2007157) (lf 8560036937906308562980) (lf 4630683653)) (node (lf 10551960982613777399822) (lf 3449251) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1499191) (lf 927828389891932190) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 1098994316951322636) (lf 1744981) (lf 1744981))) (node (node (lf 10403029131) (lf 1148555359906676926) (lf 10403029131) (lf 10403029131)) (node (lf 8486322024707362447522) (lf 1008922877850550356) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1564735) (lf 7822338316140471222316) (lf 1564735) (lf 1564735)) (node (lf 778267) (lf 1044951123167608870) (lf 778267) (lf 778267))) (node (node (lf 26939175854093) (lf 3440927) (lf 26939175854093) (lf 26939175854093)) (node (lf 11879686315) (lf 112159850332176) (lf 11879686315) (lf 11879686315)) (node (lf 13490512007) (lf 9150422830154240180278) (lf 13490512007) (lf 13490512007)) (node (lf 1990885) (lf 7010510420318724866056) (lf 1990885) (lf 1990885))) (node (node (lf 810731505810817156) (lf 3424585) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35737416622097) (lf 11543085084) (lf 35737416622097) (lf 35737416622097)) (node (lf 8707800064226900869260) (lf 17046683712) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1117020816129425576) (lf 801728704534691860) (lf 1117020816129425576) (lf 1117020816129425576)))) (node (node (node (lf 1543626759) (lf 9150688575524852891828) (lf 9002812839971183280166) (lf 1543626759)) (node (lf 123705863905425) (lf 10939269148) (lf 123705863905425) (lf 123705863905425)) (node (lf 16577388711) (lf 9150593953745941037086) (lf 16577388711) (lf 16577388711)) (node (lf 9003002017000365523092) (lf 950350790772703252) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 42334217707533) (lf 3187075) (lf 42334217707533) (lf 42334217707533)) (node (lf 11342766245) (lf 136352529088632) (lf 11342766245) (lf 11342766245)) (node (lf 69823216672815) (lf 102266258800686) (lf 69823216672815) (lf 69823216672815)) (node (lf 2056395) (lf 1044951123972915250) (lf 2056395) (lf 2056395))) (node (node (lf 114908697059469) (lf 3162411) (lf 114908697059469) (lf 114908697059469)) (node (lf 8707655931444491223180) (lf 9150296712871999160344) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128106595147973) (lf 116560447045686) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258149) (lf 8707800026287440527368) (lf 7047258149) (lf 7047258149))) (node (node (lf 12282175639) (lf 3391829) (lf 12282175639) (lf 12282175639)) (node (lf 97318457376912) (lf 12482723868) (lf 97318457376912) (lf 97318457376912)) (node (lf 131405666967751) (lf 136353133035596) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943819) (lf 855774099891798052) (lf 16040943819) (lf 16040943819))))) (node (node (node (node (lf 548871) (lf 1067481769849749676) (lf 1044928582776586282) (lf 548871)) (node (lf 10268876937) (lf 3162467) (lf 10268876937) (lf 10268876937)) (node (lf 8929061901273753084066) (lf 136347764326428) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53331750395921) (lf 1117015861212676192) (lf 53331750395921) (lf 53331750395921))) (node (node (lf 40134926082057) (lf 13872496543863466164312) (lf 40134926082057) (lf 40134926082057)) (node (lf 88253503491431971867082756) (lf 11678277678) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1531963) (lf 100066832859176) (lf 1531963) (lf 1531963)) (node (lf 9076798002143725928598) (lf 122607493185586) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 43431850270727) (lf 3293453) (lf 43431850270727) (lf 43431850270727)) (node (lf 32438747488267) (lf 7822176171160722800656) (lf 32438747488267) (lf 32438747488267)) (node (lf 4362592305) (lf 11677958190) (lf 4362592305) (lf 4362592305)) (node (lf 1040479) (lf 6124949611188743929864) (lf 1040479) (lf 1040479))) (node (node (lf 7674638256168252850312) (lf 3424565) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 105015240155307) (lf 7822338305145354944536) (lf 105015240155307) (lf 105015240155307)) (node (lf 15772262603) (lf 9150593969139103825978) (lf 15772262603) (lf 15772262603)) (node (lf 7047274567) (lf 6494001588452941152268) (lf 7047274567) (lf 7047274567)))) (node (node (node (lf 1335443) (lf 1076488969238724782) (lf 936853186835775550) (lf 1335443)) (node (lf 837756402512576650) (lf 3244399) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12148170901) (lf 6863008537417445982238) (lf 12148170901) (lf 12148170901)) (node (lf 941365585509941392) (lf 950363984107126792) (lf 941365585509941392) (lf 941365585509941392))) (node (node (lf 6198790635083801870468) (lf 16846250171) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8412526037914533249156) (lf 524323) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16845856939) (lf 11275305000) (lf 16845856939) (lf 16845856939)) (node (lf 15101272265) (lf 950367284521107492) (lf 15101272265) (lf 15101272265))) (node (node (lf 96217938911371) (lf 3408153) (lf 96217938911371) (lf 96217938911371)) (node (lf 8633913991695749628042) (lf 100065222246416) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 125908377247941) (lf 116560312827956) (lf 125908377247941) (lf 125908377247941)) (node (lf 876645) (lf 801728703729385480) (lf 876645) (lf 876645))) (node (node (lf 46731190542357) (lf 3473729) (lf 46731190542357) (lf 46731190542357)) (node (lf 131404458746023) (lf 819741997224149020) (lf 131404458746023) (lf 131404458746023)) (node (lf 112713566560397) (lf 13825065024) (lf 112713566560397) (lf 112713566560397)) (node (lf 13282128667113555558440) (lf 6494001589552452780046) (lf 13282128667113555558440) (lf 13282128667113555558440)))) (node (node (node (lf 11074084997) (lf 68727329169461) (lf 7674638258362913259556) (lf 11074084997)) (node (lf 105014166282391) (lf 3391869) (lf 105014166282391) (lf 105014166282391)) (node (lf 30239992635415) (lf 1144001175226941470) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762974726248130400632900) (lf 950352989393338382) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 13624270987) (lf 8523849825) (lf 13624270987) (lf 13624270987)) (node (lf 1384489) (lf 15033720928) (lf 1384489) (lf 1384489)) (node (lf 69823350956091) (lf 136350985551916) (lf 69823350956091) (lf 69823350956091)) (node (lf 614427) (lf 950356289807319082) (lf 614427) (lf 614427))) (node (node (lf 44533509398543) (lf 3178789) (lf 44533509398543) (lf 44533509398543)) (node (lf 130303739125925) (lf 116557896908816) (lf 130303739125925) (lf 130303739125925)) (node (lf 1646665) (lf 918834384642506806) (lf 1646665) (lf 1646665)) (node (lf 1990887) (lf 7010528434717234380808) (lf 1990887) (lf 1990887))) (node (node (lf 954862087049461892) (lf 3391821) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 91880723694654925561987088) (lf 11677319196) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1695823) (lf 112163608428616) (lf 1695823) (lf 1695823)) (node (lf 1117020815994978472) (lf 1062937482922655764) (lf 1117020815994978472) (lf 1117020815994978472)))) (node (node (node (lf 10134560903) (lf 8121147447) (lf 8707908129171172032550) (lf 10134560903)) (node (lf 1008894837821472912) (lf 1335324) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12282405033) (lf 1116979577328959518) (lf 12282405033) (lf 12282405033)) (node (lf 729111) (lf 950367283447365652) (lf 729111) (lf 729111))) (node (node (lf 81000834017446539126980612) (lf 3252619) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 128104984289447) (lf 83572547584016) (lf 128104984289447) (lf 128104984289447)) (node (lf 96114251527134608856825886) (lf 918829986595995694) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1810525) (lf 1044951124778221630) (lf 1810525) (lf 1810525))) (node (node (lf 97317584773263) (lf 3309867) (lf 97317584773263) (lf 97317584773263)) (node (lf 26941189349391) (lf 95667712540696) (lf 26941189349391) (lf 26941189349391)) (node (lf 128107132035269) (lf 139650191573046) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564549) (lf 6493893502061884063756) (lf 7852564549) (lf 7852564549))) (node (node (lf 12282224791) (lf 3539285) (lf 12282224791) (lf 12282224791)) (node (lf 63225610018867) (lf 116553870213148) (lf 63225610018867) (lf 63225610018867)) (node (lf 113813078204559) (lf 1144026463994871884) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941613) (lf 1062939682751217700) (lf 1941613) (lf 1941613))))) (node (node (node (node (lf 77978150488493595035746308) (lf 69826438094895) (lf 882802294725836848) (lf 77978150488493595035746308)) (node (lf 7969714099905612644488) (lf 3342691) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1482805) (lf 92369580261406) (lf 1482805) (lf 1482805)) (node (lf 12396644407632368042000) (lf 17046683772) (lf 12396644407632368042000) (lf 12396644407632368042000))) (node (node (lf 79791760605869319544422404) (lf 16712114409) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 88255274414894044026257412) (lf 13087703092) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 32439015923739) (lf 1008898681950699560) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120901717) (lf 127557510103144) (lf 8120901717) (lf 8120901717))) (node (node (lf 43432789794823) (lf 3293455) (lf 43432789794823) (lf 43432789794823)) (node (lf 90068884478223274941366282) (lf 756683910557270032) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1614019) (lf 100067638165556) (lf 1614019) (lf 1614019)) (node (lf 2089183) (lf 720654014831771656) (lf 2089183) (lf 2089183))) (node (node (lf 3422724115) (lf 3408183) (lf 3422724115) (lf 3422724115)) (node (lf 97318524477583) (lf 8265096191712208519192) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679437) (lf 139650460008506) (lf 1679437) (lf 1679437)) (node (lf 16577798375) (lf 7674638245168773726220) (lf 16577798375) (lf 16577798375)))) (node (node (node (lf 872488965) (lf 1990771) (lf 1098986071956291652) (lf 872488965)) (node (lf 10478164980977407000588) (lf 3178869) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2007221) (lf 9371765731446508404766) (lf 2007221) (lf 2007221)) (node (lf 1728595) (lf 1044957718224109576) (lf 1728595) (lf 1728595))) (node (node (lf 7379454317793767399558) (lf 14020088513050675347548) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 30239724199943) (lf 136352529055808) (lf 30239724199943) (lf 30239724199943)) (node (lf 9224227823600260169882) (lf 810742495222071340) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564270233) (lf 1062965521542905892) (lf 14564270233) (lf 14564270233))) (node (node (lf 6420178585566483398790) (lf 3375389) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 59926672416811) (lf 837748703850086416) (lf 59926672416811) (lf 59926672416811)) (node (lf 8412634141899923931268) (lf 12080611380) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942183) (lf 1098966279136378888) (lf 942183) (lf 942183))) (node (node (lf 83418980840616371454885892) (lf 3195205) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8781505959783715651750) (lf 1116979577059786780) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306960662733) (lf 1008922871206674496) (lf 130306960662733) (lf 130306960662733)) (node (lf 136904835915977) (lf 7010555459613533536270) (lf 136904835915977) (lf 136904835915977)))) (node (node (node (lf 13221601413) (lf 136905641320661) (lf 6494019617145101828134) (lf 13221601413)) (node (lf 8191075032088930599054) (lf 3383707) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11437512784544503480342) (lf 918821193724297246) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 102762974726246480931749908) (lf 950373880114577422) (lf 102762974726246480931749908) (lf 102762974726246480931749908))) (node (node (lf 1155085) (lf 8523620417) (lf 1155085) (lf 1155085)) (node (lf 26940786663433) (lf 1144037463741677664) (lf 26940786663433) (lf 26940786663433)) (node (lf 35738356146207) (lf 98967723868206) (lf 35738356146207) (lf 35738356146207)) (node (lf 1810635) (lf 950373881993625642) (lf 1810635) (lf 1810635))) (node (node (lf 44533509398537) (lf 3309861) (lf 44533509398537) (lf 44533509398537)) (node (lf 11879686309) (lf 139647641436176) (lf 11879686309) (lf 11879686309)) (node (lf 57729796874309) (lf 1116992771199598646) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925315) (lf 7674638242969750470664) (lf 1925315) (lf 1925315))) (node (node (lf 1677910023) (lf 3408207) (lf 1677910023) (lf 1677910023)) (node (lf 11215908654132547092496) (lf 98960341893148) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 61028197523471) (lf 136352864600136) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449960523) (lf 6494001592850987663380) (lf 7449960523) (lf 7449960523)))) (node (node (node (lf 11208417415) (lf 16712130803) (lf 8707718983484380266544) (lf 11208417415)) (node (lf 352291) (lf 1008913529518686238) (lf 352291) (lf 352291)) (node (lf 16711606441) (lf 783718698434543656) (lf 16711606441) (lf 16711606441)) (node (lf 974871) (lf 1098994317488193556) (lf 974871) (lf 974871))) (node (node (lf 112711552835723) (lf 3318163) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879653541) (lf 79169132396560) (lf 11879653541) (lf 11879653541)) (node (lf 140200551866543) (lf 11677466670) (lf 140200551866543) (lf 140200551866543)) (node (lf 6241820749) (lf 950373883738456132) (lf 6241820749) (lf 6241820749))) (node (node (lf 97316510998665) (lf 3211569) (lf 97316510998665) (lf 97316510998665)) (node (lf 61026184060967) (lf 7822239225953552613400) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107668971721) (lf 927843783054721082) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443580645) (lf 747685508469276684) (lf 16443580645) (lf 16443580645))) (node (node (lf 1261021641035644936) (lf 3359067) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 92484965266054652776169490) (lf 139646432968732) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8191291231262545068174) (lf 13825441870) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68726792233005) (lf 792724804620124198) (lf 68726792233005) (lf 68726792233005))))) (node (node (node (node (lf 1335429) (lf 13503584176538181550126) (lf 1098975076840013872) (lf 1335429)) (node (lf 1946378251) (lf 3309929) (lf 1946378251) (lf 1946378251)) (node (lf 64324987297813) (lf 7600842271570151194654) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085573321) (lf 950337595827666952) (lf 123709085573321) (lf 123709085573321))) (node (node (lf 92918464454791) (lf 2056315) (lf 92918464454791) (lf 92918464454791)) (node (lf 125906229469349) (lf 12215148598) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819325107) (lf 109962437656616) (lf 12819325107) (lf 12819325107)) (node (lf 6510288921) (lf 130856850292846) (lf 6510288921) (lf 6510288921))) (node (node (lf 81605370723245044590043146) (lf 3440913) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 96218878664843) (lf 7527046280379342618640) (lf 96218878664843) (lf 96218878664843)) (node (lf 46734412161093) (lf 98964368523316) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709890896033) (lf 8559928836122088685576) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 12013707411) (lf 3391803) (lf 12013707411) (lf 12013707411)) (node (lf 131403519221903) (lf 9150593950447406153752) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928820162573) (lf 13422362688) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911015) (lf 720657313769357326) (lf 16040911015) (lf 16040911015)))) (node (node (node (lf 1409392645) (lf 16846348531) (lf 1099008062188847212) (lf 1409392645)) (node (lf 1302559) (lf 3342709) (lf 1302559) (lf 1302559)) (node (lf 12148056213) (lf 837756400431480862) (lf 12148056213) (lf 12148056213)) (node (lf 1745107) (lf 950340894631034892) (lf 1745107) (lf 1745107))) (node (node (lf 2885787659) (lf 140204578889919) (lf 2885787659) (lf 2885787659)) (node (lf 88859811120682653817520134) (lf 13691543628) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1523892) (lf 11543248940) (lf 1523892) (lf 1523892)) (node (lf 761939) (lf 950357389050527782) (lf 761939) (lf 761939))) (node (node (lf 7600842271574581174406) (lf 3490077) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 26941055082509) (lf 1116971880478670864) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302198343) (lf 7527109351664846848054) (lf 5302198343) (lf 5302198343)) (node (lf 942147) (lf 8560027915313891016712) (lf 942147) (lf 942147))) (node (node (lf 99516071190661) (lf 3342661) (lf 99516071190661) (lf 99516071190661)) (node (lf 1450033) (lf 11274616860) (lf 1450033) (lf 1450033)) (node (lf 130305886822541) (lf 15033172032) (lf 130305886822541) (lf 130305886822541)) (node (lf 136904835899561) (lf 738678309751390228) (lf 136904835899561) (lf 136904835899561)))) (node (node (node (lf 7231862348606289805445) (lf 134705544077493) (lf 7674638259462424887334) (lf 7231862348606289805445)) (node (lf 8191210140077751713934) (lf 1008913529116033048) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16577388723) (lf 9150539910550412492830) (lf 16577388723) (lf 16577388723)) (node (lf 9003002018649834406084) (lf 1098994317085540366) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 42334217674763) (lf 8120967233) (lf 42334217674763) (lf 42334217674763)) (node (lf 57727649128485) (lf 1597564) (lf 57727649128485) (lf 57727649128485)) (node (lf 69823216705591) (lf 819750798014988334) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056415) (lf 1098994318964588586) (lf 2056415) (lf 2056415))) (node (node (lf 10035389090457605734408) (lf 3227943) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11611185293) (lf 1116976278524887064) (lf 11611185293) (lf 11611185293)) (node (lf 99135754527527676485877828) (lf 112162400469046) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1876069) (lf 7674701293364533772296) (lf 1876069) (lf 1876069))) (node (node (lf 3691241495) (lf 3539279) (lf 3691241495) (lf 3691241495)) (node (lf 797232803100295312) (lf 100059853537308) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 100949364644900102929432590) (lf 113263388508236) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846266603) (lf 747687708834709540) (lf 16846266603) (lf 16846266603)))) (node (node (node (lf 13745036271623) (lf 17114783987) (lf 13745036271623) (lf 13745036271623)) (node (lf 1400995) (lf 13087522846) (lf 1400995) (lf 1400995)) (node (lf 16711590041) (lf 9150368779262130241576) (lf 16711590041) (lf 16711590041)) (node (lf 2023641) (lf 122606553661476) (lf 2023641) (lf 2023641))) (node (node (lf 774698310208405636) (lf 3547567) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 15637749925) (lf 6346391609265000529936) (lf 15637749925) (lf 15637749925)) (node (lf 140200551833759) (lf 7527172397661583638574) (lf 140200551833759) (lf 140200551833759)) (node (lf 6241755165) (lf 1062977069569114216) (lf 6241755165) (lf 6241755165))) (node (node (lf 114910844559501) (lf 3162419) (lf 114910844559501) (lf 114910844559501)) (node (lf 34637770743847) (lf 918817891968090136) (lf 34637770743847) (lf 34637770743847)) (node (lf 8560226109437932765320) (lf 102262903406650) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676933) (lf 882793497290637324) (lf 15906676933) (lf 15906676933))) (node (node (lf 1261056275853262856) (lf 3539291) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 92487031319406406267060242) (lf 1117004865827602460) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 44535523156041) (lf 9150593983432754987092) (lf 44535523156041) (lf 44535523156041)) (node (lf 110016824868412175078228012) (lf 936839992696242214) (lf 110016824868412175078228012) (lf 110016824868412175078228012)))))) (node (node (node (node (node (lf 548869) (lf 130307833233580) (lf 801734202898137130) (lf 548869)) (node (lf 10268893321) (lf 3490145) (lf 10268893321) (lf 10268893321)) (node (lf 133603213631667) (lf 16643981340) (lf 133603213631667) (lf 133603213631667)) (node (lf 53331750412305) (lf 136354475212896) (lf 53331750412305) (lf 53331750412305))) (node (node (lf 22541666230281) (lf 9372063017957968363702) (lf 22541666230281) (lf 22541666230281)) (node (lf 29139809902597) (lf 954855490918711336) (lf 29139809902597) (lf 29139809902597)) (node (lf 1116992775226982552) (lf 7822230227550390878248) (lf 1116992775226982552) (lf 1116992775226982552)) (node (lf 2023623) (lf 116010289201200) (lf 2023623) (lf 2023623))) (node (node (lf 918828891648401540) (lf 3326217) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8560081976655523119240) (lf 756683906530738192) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1144019321196232862) (lf 1008901982364893230) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 123160135106764) (lf 1099009165123027054) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 7674566190327676371080) (lf 3326259) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 61026049777679) (lf 1143997876692058136) (lf 61026049777679) (lf 61026049777679)) (node (lf 5302231115) (lf 9371873833230728282170) (lf 5302231115) (lf 5302231115)) (node (lf 1892455) (lf 6272631652368769122316) (lf 1892455) (lf 1892455)))) (node (node (node (lf 1597575) (lf 140203773255855) (lf 1062947379332612146) (lf 1597575)) (node (lf 12550660251) (lf 3342701) (lf 12550660251) (lf 12550660251)) (node (lf 12148170901) (lf 98966650126366) (lf 12148170901) (lf 12148170901)) (node (lf 123709085556881) (lf 950352988990685192) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 92918464454789) (lf 17114816747) (lf 92918464454789) (lf 92918464454789)) (node (lf 6641602578041397330052) (lf 13087752250) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12550824091) (lf 123156577386536) (lf 12550824091) (lf 12550824091)) (node (lf 14564368585) (lf 1004399484933111844) (lf 14564368585) (lf 14564368585))) (node (node (lf 96217938927759) (lf 3277077) (lf 96217938927759) (lf 96217938927759)) (node (lf 8633913991695816810658) (lf 98965710602256) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 117111747322053) (lf 7822338320538517733428) (lf 117111747322053) (lf 117111747322053)) (node (lf 1013431976714698912) (lf 747685508200841224) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 15944596496403) (lf 3375425) (lf 15944596496403) (lf 15944596496403)) (node (lf 131404458746027) (lf 1143997876692549656) (lf 131404458746027) (lf 131404458746027)) (node (lf 100344827939109294114897932) (lf 1117004865827602496) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66527500509225) (lf 1062937482520002574) (lf 66527500509225) (lf 66527500509225)))) (node (node (node (lf 4630814725) (lf 68727597867093) (lf 9002758795676143108132) (lf 4630814725)) (node (lf 10551960982613777367054) (lf 3539321) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 34638307680295) (lf 10603724830) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327403610133) (lf 950340894765252622) (lf 64327403610133) (lf 64327403610133))) (node (node (lf 11476770955) (lf 1148553160883421374) (lf 11476770955) (lf 11476770955)) (node (lf 8486285992611741450374) (lf 14228676692) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 35738356244535) (lf 112161729380396) (lf 35738356244535) (lf 35738356244535)) (node (lf 680011) (lf 1062965521677123622) (lf 680011) (lf 680011))) (node (node (lf 44531361898509) (lf 3473695) (lf 44531361898509) (lf 44531361898509)) (node (lf 97318390292621) (lf 9150503874056812068880) (lf 97318390292621) (lf 97318390292621)) (node (lf 15503843527) (lf 837769594571014198) (lf 15503843527) (lf 15503843527)) (node (lf 1876163) (lf 7674593206973476683784) (lf 1876163) (lf 1876163))) (node (node (lf 954846693886673028) (lf 3457353) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 26941055115281) (lf 1144008871808172060) (lf 26941055115281) (lf 26941055115281)) (node (lf 8707854109071898132620) (lf 136347764326464) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1049465172316979368) (lf 855771900063236116) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 2617368583) (lf 1103514964915290292) (lf 8560145025396877279270) (lf 2617368583)) (node (lf 88521290481808) (lf 116559171977244) (lf 88521290481808) (lf 88521290481808)) (node (lf 105015642841255) (lf 136350046027806) (lf 105015642841255) (lf 105015642841255)) (node (lf 778329) (lf 950352989795991572) (lf 778329) (lf 778329))) (node (node (lf 42333143932933) (lf 3195139) (lf 42333143932933) (lf 42333143932933)) (node (lf 92919941079177) (lf 139648916504700) (lf 92919941079177) (lf 92919941079177)) (node (lf 69823216672799) (lf 9150422825756193669166) (lf 69823216672799) (lf 69823216672799)) (node (lf 1663131) (lf 1062965522482430002) (lf 1663131) (lf 1663131))) (node (node (lf 88520417992841) (lf 3195179) (lf 88520417992841) (lf 88520417992841)) (node (lf 1433647) (lf 711652312329994264) (lf 1433647) (lf 1433647)) (node (lf 128107132035271) (lf 123157516910646) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852630117) (lf 8781587002582412951560) (lf 7852630117) (lf 7852630117))) (node (node (lf 10671546515) (lf 3424597) (lf 10671546515) (lf 10671546515)) (node (lf 97318323159184) (lf 102262903357468) (lf 97318323159184) (lf 97318323159184)) (node (lf 114912858267791) (lf 13691224140) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943787) (lf 882795697656070180) (lf 16040943787) (lf 16040943787))))) (node (node (node (node (lf 155659) (lf 130307430383788) (lf 1062942981286101034) (lf 155659)) (node (lf 14563877013) (lf 3195235) (lf 14563877013) (lf 14563877013)) (node (lf 8929043885775664726162) (lf 139646433460252) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750363153) (lf 1144037459111149664) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 79790579942186610048679940) (lf 136905775554793) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88255274414894044227608610) (lf 13087653934) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 34638576115755) (lf 102265856147496) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777753) (lf 116011228725310) (lf 1777753) (lf 1777753))) (node (node (lf 25840603766799) (lf 3326221) (lf 25840603766799) (lf 25840603766799)) (node (lf 58827831894059) (lf 8264898028930557345808) (lf 58827831894059) (lf 58827831894059)) (node (lf 175926223028272) (lf 139649654702126) (lf 175926223028272) (lf 175926223028272)) (node (lf 778271) (lf 6493884492663606050824) (lf 778271) (lf 778271))) (node (node (lf 7674638256168252833928) (lf 3506485) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318524510351) (lf 112160387203096) (lf 97318524510351) (lf 97318524510351)) (node (lf 13758980235) (lf 1008908579434659898) (lf 13758980235) (lf 13758980235)) (node (lf 7047274535) (lf 8560036924712169029644) (lf 7047274535) (lf 7047274535)))) (node (node (node (lf 1597587) (lf 1144045712696787118) (lf 1062953976402378814) (lf 1597587)) (node (lf 15944730714125) (lf 3285391) (lf 15944730714125) (lf 15944730714125)) (node (lf 16443154611) (lf 819741997895434270) (lf 16443154611) (lf 16443154611)) (node (lf 1008921229322190992) (lf 950373879711924232) (lf 1008921229322190992) (lf 1008921229322190992))) (node (node (lf 7379382255801213173892) (lf 8389615725) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8412526040113556504708) (lf 1335360) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 105015911276715) (lf 139649252048936) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711950553) (lf 950373881590972452) (lf 16711950553) (lf 16711950553))) (node (node (lf 113810124955787) (lf 3424537) (lf 113810124955787) (lf 113810124955787)) (node (lf 1417261) (lf 819734305340571664) (lf 1417261) (lf 1417261)) (node (lf 117111747289221) (lf 123157382692916) (lf 117111747289221) (lf 117111747289221)) (node (lf 942181) (lf 936836692550746120) (lf 942181) (lf 942181))) (node (node (lf 46732801155093) (lf 3506497) (lf 46732801155093) (lf 46732801155093)) (node (lf 131403384938639) (lf 86865713807388) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871693) (lf 1117005965339246656) (lf 130305886871693) (lf 130305886871693)) (node (lf 108807751456828358694338600) (lf 7010510423617259749390) (lf 108807751456828358694338600) (lf 108807751456828358694338600)))) (node (node (node (lf 13221568645) (lf 112434676557187077582389300) (lf 8560081973902582349860) (lf 13221568645)) (node (lf 105014166282383) (lf 3416479) (lf 105014166282383) (lf 105014166282383)) (node (lf 11437260579116744491030) (lf 7822320294045380313118) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 102762089264516544363790356) (lf 950357387439915022) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 11476885643) (lf 8523849793) (lf 11476885643) (lf 11476885643)) (node (lf 26940786663461) (lf 15033983072) (lf 26940786663461) (lf 26940786663461)) (node (lf 35738356211759) (lf 11543740460) (lf 35738356211759) (lf 35738356211759)) (node (lf 1007643) (lf 950357389318963242) (lf 1007643) (lf 1007643))) (node (node (lf 26939175837705) (lf 3195173) (lf 26939175837705) (lf 26939175837705)) (node (lf 11611234445) (lf 123154966773776) (lf 11611234445) (lf 11611234445)) (node (lf 57729259987013) (lf 954863182198341686) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892547) (lf 7674611221371986198536) (lf 1892547) (lf 1892547))) (node (node (lf 954862087250813060) (lf 3457357) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11215908654132681343016) (lf 1116988373152940060) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 44535523106831) (lf 113263120072776) (lf 44535523106831) (lf 44535523106831)) (node (lf 1925227) (lf 1071944682177413140) (lf 1925227) (lf 1925227)))) (node (node (node (lf 11208302727) (lf 7986896951) (lf 6567833617236861780010) (lf 11208302727)) (node (lf 123156108083344) (lf 1597468) (lf 123156108083344) (lf 123156108083344)) (node (lf 12282405017) (lf 1144001175227432990) (lf 12282405017) (lf 12282405017)) (node (lf 680007) (lf 1044951121959649300) (lf 680007) (lf 680007))) (node (node (lf 81000834017453136196747268) (lf 3260675) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11342766217) (lf 684626316519211024) (lf 11342766217) (lf 11342766217)) (node (lf 105015911309471) (lf 927837185984954414) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321741) (lf 1062965523287736382) (lf 6510321741) (lf 6510321741))) (node (node (lf 114909770817679) (lf 3326251) (lf 114909770817679) (lf 114909770817679)) (node (lf 61026184060971) (lf 810731500105793560) (lf 61026184060971) (lf 61026184060971)) (node (lf 114912455598217) (lf 1144014369366966326) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852564517) (lf 7674485122781442850828) (lf 7852564517) (lf 7852564517))) (node (node (lf 12282159239) (lf 3359063) (lf 12282159239) (lf 12282159239)) (node (lf 32439150206995) (lf 524316) (lf 32439150206995) (lf 32439150206995)) (node (lf 131405532717199) (lf 116562057658446) (lf 131405532717199) (lf 131405532717199)) (node (lf 68726792478797) (lf 1071946882005975076) (lf 68726792478797) (lf 68726792478797))))) (node (node (node (node (lf 1106053) (lf 13503584176538450182190) (lf 936845490254381104) (lf 1106053)) (node (lf 1269787) (lf 3178857) (lf 1269787) (lf 1269787)) (node (lf 29140480991253) (lf 756691607138664478) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912858317001) (lf 1144050653250683000) (lf 114912858317001) (lf 114912858317001))) (node (node (lf 79791760605869320014209030) (lf 16712114393) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 99517413531813) (lf 107214464319540) (lf 99517413531813) (lf 99517413531813)) (node (lf 67623924949035) (lf 11274813480) (lf 67623924949035) (lf 67623924949035)) (node (lf 5973385241) (lf 129756533358700) (lf 5973385241) (lf 5973385241))) (node (node (lf 43433863667727) (lf 3326223) (lf 43433863667727) (lf 43433863667727)) (node (lf 90068884532266470469812234) (lf 9371702673355143708688) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1630403) (lf 954862082686713908) (lf 1630403) (lf 1630403)) (node (lf 1826975) (lf 6124958618387998687240) (lf 1826975) (lf 1826975))) (node (node (lf 82814444134824463330082835) (lf 3424567) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 131403519221927) (lf 116558433779736) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928551710789) (lf 1144016568390221882) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257863) (lf 8560081960708442816524) (lf 15638257863) (lf 15638257863)))) (node (node (node (lf 1409359877) (lf 7852679219) (lf 1062963872007028816) (lf 1409359877)) (node (lf 1279072873654468628) (lf 3228021) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12148056213) (lf 837756396404949022) (lf 12148056213) (lf 12148056213)) (node (lf 696403) (lf 1062965519663857672) (lf 696403) (lf 696403))) (node (node (lf 7379454317793767399556) (lf 2089087) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 88858040197222780681601030) (lf 13087244352) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12550840493) (lf 7527082324569524437036) (lf 12550840493) (lf 12550840493)) (node (lf 16711884953) (lf 1071972720797663268) (lf 16711884953) (lf 16711884953))) (node (node (lf 7600770206283894702214) (lf 3391773) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 24741897609229) (lf 918813493921579024) (lf 24741897609229) (lf 24741897609229)) (node (lf 8412670170696942895236) (lf 139650057355316) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 843843) (lf 6125057697579801018376) (lf 843843) (lf 843843))) (node (node (lf 83418980840616371656237060) (lf 3227973) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8781505959783715651726) (lf 86869740339228) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306155323533) (lf 14227767360) (lf 130306155323533) (lf 130306155323533)) (node (lf 136904835915945) (lf 7674638246268285353998) (lf 136904835915945) (lf 136904835915945)))) (node (node (node (lf 11074183301) (lf 136905641205973) (lf 8560054953404329705510) (lf 11074183301)) (node (lf 8191210140627843104918) (lf 3244417) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819292339) (lf 113260301500446) (lf 12819292339) (lf 12819292339)) (node (lf 134705007206597) (lf 1044951121556996110) (lf 134705007206597) (lf 134705007206597))) (node (node (lf 15944059559947) (lf 8389599329) (lf 15944059559947) (lf 15944059559947)) (node (lf 57727649128487) (lf 16644333688) (lf 57727649128487) (lf 57727649128487)) (node (lf 69823350956079) (lf 810743598760230958) (lf 69823350956079) (lf 69823350956079)) (node (lf 2056413) (lf 1044951123436044330) (lf 2056413) (lf 2056413))) (node (node (lf 10035389073414974177288) (lf 3326245) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11879686285) (lf 1143993478646038544) (lf 11879686285) (lf 11879686285)) (node (lf 44535120437257) (lf 100063880151094) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925283) (lf 8560081958509419560968) (lf 1925283) (lf 1925283))) (node (node (lf 3691192343) (lf 3440975) (lf 3691192343) (lf 3691192343)) (node (lf 97318524526737) (lf 12080021532) (lf 97318524526737) (lf 97318524526737)) (node (lf 100949364644900102929465414) (lf 13422788680) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449960491) (lf 6567788569145960087572) (lf 7449960491) (lf 7449960491)))) (node (node (node (lf 13356032135) (lf 17114800375) (lf 8707746005082144538672) (lf 13356032135)) (node (lf 417827) (lf 10603487262) (lf 417827) (lf 417827)) (node (lf 16711606425) (lf 7600842277067709333544) (lf 16711606425) (lf 16711606425)) (node (lf 103367511432038938879508502) (lf 90170691575844) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 95117487743109) (lf 3326211) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318121808009) (lf 9663905808) (lf 97318121808009) (lf 97318121808009)) (node (lf 140200551866527) (lf 1116988373153087534) (lf 140200551866527) (lf 140200551866527)) (node (lf 8389369941) (lf 1062965523690389572) (lf 8389369941) (lf 8389369941))) (node (node (lf 114908697043081) (lf 3244337) (lf 114908697043081) (lf 114908697043081)) (node (lf 34637904994319) (lf 100065759117336) (lf 34637904994319) (lf 34637904994319)) (node (lf 128107132035209) (lf 954865381221597242) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241477) (lf 765699906978791436) (lf 15638241477) (lf 15638241477))) (node (node (lf 10330573011789929414664) (lf 3391835) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 92487031319406406334308386) (lf 954873077803057180) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8781650092566125297806) (lf 139651802185806) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13429788191944845590604) (lf 801732003874881574) (lf 13429788191944845590604) (lf 13429788191944845590604))))) (node (node (node (node (lf 1597573) (lf 140203773485263) (lf 855781796473192498) (lf 1597573)) (node (lf 3959660571) (lf 3342697) (lf 3959660571) (lf 3959660571)) (node (lf 1387172460461703188) (lf 95668115193886) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 114912858284177) (lf 950340894362599432) (lf 114912858284177) (lf 114912858284177))) (node (node (lf 110510650499207) (lf 8523849851) (lf 110510650499207) (lf 110510650499207)) (node (lf 125905424130181) (lf 12214362166) (lf 125905424130181) (lf 125905424130181)) (node (lf 12819325099) (lf 7822338313941447966760) (lf 12819325099) (lf 12819325099)) (node (lf 8120901705) (lf 134154579869812) (lf 8120901705) (lf 8120901705))) (node (node (lf 87420906365067) (lf 3457297) (lf 87420906365067) (lf 87420906365067)) (node (lf 129204361732267) (lf 783705504295010320) (lf 129204361732267) (lf 129204361732267)) (node (lf 42336097181701) (lf 1144013269854847028) (lf 42336097181701) (lf 42336097181701)) (node (lf 123709622460577) (lf 720657313366704136) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 12013723795) (lf 3506491) (lf 12013723795) (lf 12013723795)) (node (lf 105015105904807) (lf 1008889887736987672) (lf 105015105904807) (lf 105015105904807)) (node (lf 59928551661581) (lf 1117002666804314176) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781927) (lf 738678309348737038) (lf 16577781927) (lf 16577781927)))) (node (node (node (lf 2483134469) (lf 16577880243) (lf 6494001601647080685604) (lf 2483134469)) (node (lf 34636696838159) (lf 3252619) (lf 34636696838159) (lf 34636696838159)) (node (lf 16443154597) (lf 9371783745845017919518) (lf 16443154597) (lf 16443154597)) (node (lf 1728707) (lf 116009215295500) (lf 1728707) (lf 1728707))) (node (node (lf 2885804043) (lf 140204310388927) (lf 2885804043) (lf 2885804043)) (node (lf 88859811120685952352403462) (lf 112163273277516) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1523884) (lf 7527172396562072010796) (lf 1523884) (lf 1523884)) (node (lf 761931) (lf 950363986120392742) (lf 761931) (lf 761931))) (node (node (lf 7600842271574514024582) (lf 3522845) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 59926672416805) (lf 79173159223312) (lf 59926672416805) (lf 59926672416805)) (node (lf 98531217785703672605851654) (lf 7822257256844736544822) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 106994141370981130044981282) (lf 6272640657369000624136) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 117108257235077) (lf 3293511) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737416622125) (lf 92367298560028) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306960629901) (lf 1117015860944044096) (lf 130306960629901) (lf 130306960629901)) (node (lf 128108474212521) (lf 747685509006147604) (lf 128108474212521) (lf 128108474212521)))) (node (node (node (lf 1105927) (lf 1117027414004498644) (lf 8560081975002093977638) (lf 1105927)) (node (lf 88521357598865) (lf 10939990040) (lf 88521357598865) (lf 88521357598865)) (node (lf 12819292327) (lf 954849990743326750) (lf 12819292327) (lf 12819292327)) (node (lf 8117540287063797563540) (lf 116009215361044) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 15944059559941) (lf 1729451534465302592) (lf 15944059559941) (lf 15944059559941)) (node (lf 57727112224777) (lf 17046683683) (lf 57727112224777) (lf 57727112224777)) (node (lf 34638576082975) (lf 9371765740242601426990) (lf 34638576082975) (lf 34638576082975)) (node (lf 1728715) (lf 1044957720908464176) (lf 1728715) (lf 1728715))) (node (node (lf 79724190736521) (lf 3260711) (lf 79724190736521) (lf 79724190736521)) (node (lf 15906218149) (lf 83571205439512) (lf 15906218149) (lf 15906218149)) (node (lf 99135164195684672269221896) (lf 918834387863830582) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315726437) (lf 7674728314962298044424) (lf 7315726437) (lf 7315726437))) (node (node (lf 10268893331) (lf 3244369) (lf 10268893331) (lf 10268893331)) (node (lf 97318457409704) (lf 12214255644) (lf 97318457409704) (lf 97318457409704)) (node (lf 100949364644899552838074382) (lf 116561923440716) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906726091) (lf 765702107344224292) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 40133315338247) (lf 16577880247) (lf 40133315338247) (lf 40133315338247)) (node (lf 1466531) (lf 107212987924510) (lf 1466531) (lf 1466531)) (node (lf 16711491737) (lf 783718702461075496) (lf 16711491737) (lf 16711491737)) (node (lf 1777815) (lf 116009618112550) (lf 1777815) (lf 1777815))) (node (node (lf 918813498284261508) (lf 3424519) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 128104447385737) (lf 711647910256951312) (lf 128104447385737) (lf 128104447385737)) (node (lf 140200551768223) (lf 927837189072076846) (lf 140200551768223) (lf 140200551768223)) (node (lf 8389369885) (lf 1071984268823871592) (lf 8389369885) (lf 8389369885))) (node (node (lf 97317584773257) (lf 3195187) (lf 97317584773257) (lf 97317584773257)) (node (lf 25841409253391) (lf 954846689523925016) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560262138234951729288) (lf 109963645616186) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676901) (lf 1044923083876270092) (lf 15906676901) (lf 15906676901))) (node (node (lf 1261056275853246472) (lf 3318163) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 102816619602099) (lf 13825064988) (lf 102816619602099) (lf 102816619602099)) (node (lf 53331750412365) (lf 136353669906516) (lf 53331750412365) (lf 53331750412365)) (node (lf 13429788191944442740780) (lf 1062940782262845478) (lf 13429788191944442740780) (lf 13429788191944442740780)))))))
set_option maxRecDepth 524288 in
private def p31344 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2032892d127224a3d7a894c7f105fa3d8c1728f470f1e445414c8f59059a10541528f5504f20abc3a1875d0efe1e143c18f651ebe3da42888837141e3d3c89480c7065603f424f81411eba0f442238977057244ae476895ca25309e415787851ebe1dfc892cf65221f3c442e2859f198d283e88e87d312de1cfc47c8a148fe310541528f5504f20cbc3f8910f1e9d1fc619782fd1ec60b947a3878f222a0a647ac82cd082a09e489287f11ece44a415787430eba1dfc3c2878306563d947af8f690fa2144441b873f093e283c7ae88e9088e256c15c5129865e0a947aa8053053e3c441a08f65224f1f8440347f1882a449419782e51e8e445414c8f59059a09e43f3832907520e9c78d8f5d00ce111c15b895912b6239447489b3142e239c4bf8a0f0fe20abc019805300b6015c7888f5f1e4602ec288819500291fc617e8f6305ca3d1c3c782991eb20b343ae877f0f0a1e0c7b28f5f1ed2144441b87ab0e7e0ff442587f1000a1492892c32f054a3d5413c8019018e0abc788877f06823d9288ac2a5222a0b943e6511586ce0a947aa8279222a3d741728f4706ea0dcc7b38f1b0fce032c24f832ca247082c797511b8a2e01cc2f8879b0a9544561528f5506e20b947a34299882a09e414c8f2300ae446c1578745222a41fa890c335223f12947a75115833a105488a511d8fa60c4a88dc2991e460b3420a82a504f20d2c7a782e505fa444c7a387cd1ec61114888878f20fe259441d88e51ed2285c3b087ab11123cbc10584848fbf20143ee87df0dd5444619782a522223d52233cf4f1eaa1f341b584671eb9444e7a7832f059a0a948898f54a23325645248972a22b11cc0e2429985323d3c1a5841504f244543a18745094a1044014832aa22b105413c82af0032006c25284110ea60caa87cc0531e2200641528f5504f20d047b290d7894a43e214cc415054a3d5413c829921ae443e19983351e223d94029877f055d435e20a910f088a0a6417e8f6306120a9417287cd1e8e0b347aa8279222a1d143bf8785053e435c2078f651ebe165401487d30b3e0c4c7888965020223940a0911792e60f4288ac415222a3da43b0878f04f20abc00d803300a6016c2078f111ebe1d4c28890db0b2a167c4068f64a22b09e43c1883b055e006c207429986120b3420a82a5065e0a6417282fd1e8e1f347b1878f06be3d943e9875f062625944728a1714421eac849888910923da441d8860a21f0c2416682a51eaa443c197911385ca0bf47a387cd1ec61e3c15c895b11d2259c888d10b06263c443e983611ec9443e20a910d86120b341528f5504f20b9417e8f470f9a3d8c3c782b912b623a44b3910b1e22014c157877f1eca1f4c19a8312a21702f41998310854b0d54152510992b6441e5258966a20b005c00c82c70e960ca2881c85112fa292451a5101832a0fd287fc0bd06321f3c3e988071ec923c64788982921343dc48450fd8a2a016c3c28534a1f7145402d87850a6d43e63f0832a925323d449450f79492259287ac2b907ee43ce4ad90f1949625fa2e5c021065117162e586d50b8943be4ff890ca1db242c872ca3f136d0a9617a827921c23d7c87282a521d710c415450e7871a0c92152c0571e46014c78880330036006428882790e861d143ae87790efe1e0c1528f631eca3da42cf864b0a4a26cc472895912ca28348738f4f04ea1f4c05e833b062e43a624684c0a1cf0ca41b38391071e0e2c7b38f1b1e8e1f443c4806704e61cfc15f8837088a103c7ac50e585ea438e13c8431054d438613c805b0f0a0aaa86fca3f12a143763b580430529436e05e90d911ca25644b282b9062211141f5848d08163d6286cc909136603bc0d88524a1af1d743bf8f650fa60c4c86ac7fb12ca29245104b1d9e220ef478d8189028a2c72405c80b0e86203a869c359100d434613a806706fe0aea867c39b07c5433648c90cb94aa2502864c3bd02b504f633b8945148a27c209dc13b004204f27a6cc6716a204446f94dcd9b9a3d345a285fd169137365a18dcd0c02373a7a9c8cb11b237127a6c60b0c0a37727a5c0630f1e0aea7a2cf451e7e3d2c1b88f4c9e8b3d4c7a2836b1e813d4e1be83691ea5271e51989c68f9b3d1c7aa83691e9d1f2e3e687410f95431e1e28b6ca18b1c4431e86a50d193cf616b82cf1e79430e38886af0e49430638886190b1617d285fc3a3217542f62b885650d1942ee3f3882c910f1f8c414483d8d1a1bac41e875b114e221a85cc8ad11561d6a85bd08f04ba160e11280308afb160c33d857c8fcb145432d87810a711f8e3f287e30dd51ece52789e48f631ecc39587b0a16b089406950b38df2193c11a90b193ce42be5228938a15b161c2d150ab9fce0bd480a49db9ee60bd47bc48bd8e2a1a3445e86ea91f723ec4ed50a98d5a1c4430e90a50daa1c82853c7130a82162c30b85f4a14b1504851c7110c3a17d2850c8a91189427e38886230e061c82418c7e7065920be418874b105d42760fe909b9282295449545079106141a84cc21f0931425e3f486eaa12b12ac067832aa1271f4c3fc50918f121f5c40c508f83ce088c12e508d875e0b2a845c7750f85422638782190d75421e1138256a10b131c841c3eb08a542061f5841e8d77134406446678c6e199c35d86508193077412140c5818a0324375507f833a103a83ec2710521) (ReplayFast.packedGroup 6 0x1e3c3a282b9088a103a476c5b91eb2003405c801922420a943e68f4f04ea249413c895b11d2259c18a87d31eca1dfc21282ae8b73003405c801922420a943e68f4f04ea249413c88ed12b623a44b383150fa63d943bf85b891db02e4507800d228e006489082a50f9a3d1c7a78275124a0a7c166829904f20ae415d90d1088a111c0058f1b1eba04b41d88f670fae0c544b3896911d223b45158981102e22dc282848d07f643d441b82af0f063da2006cf47053e452489082a50f9a02e40068f5922a225a4476898112ce23a4515895b12ca239450b8973228e3d1c7a78275124a0a7c16682991eaa0ae415d90d1088a111c0058f1b1eba04b417e83b11ec63d9c3eb8817079e22dc282848d07f61cbc46987aaa2a344847a78275124a0c548a7c7d306be3d92889c96922564342507cf4722920a7a006c29f017200a489082a50f9a3d3c13a892506be3d943e9831512ce23a44ad800d088a444a006c35f1eca0a7c14b9121054a1f347a38f4f124a0b3413c840b081e123441a883b1ed21d9c8a48275057600345075147853e448415287cd0532451c14b8cd4a29b0a7c14b9121054a1f3414c8cd4a2971f5c7b351498f1e0bf47b15147a2420a943e6914491c7238c00a5145924a0a642188cb0a28705141e6514186f20f3a58ccf11124a0a641528f551e3606240a28b18a24310c4890513f91ce005289ec189028a2c9a65cc425124a0a6465c513b849e3cba890c92505320d2c65c50f5853e0b947a38273053210e421b8f691e4620dc0ca83fa874b09cc1b382b90576111c0338f5d074a3c6a492c29f059a0a641528f5504f20cbc49287430ef21dfc3c18f631eca3da41a083351e223d3c063832906560d9c2469121093e3d647ae8277106e0b947a3878f088e43d2492c32f04f2249401985b8924b0cbc1528f5504f224947b28341227524961978279124a44ee78880530b7144e6029913784f216e289ac515226716f429c50f98a221db43258524924b0cbc8758f23124a3da421f84c2a1d709e402b843d055d249619782a51eaa0ccc7a782790fc224942dcc431055d16ae2dc85ab0dd524961528f5506663d3c197829904f2006402d90f906563d7c7ac848d0a221db43258277106e06541fd897d11ca24944d981b501d2149214fc279053e0cbc875829f054a3d543bf8f6506823c44898c43121b544be524897c91fb23f44994a3b925228ea896c981147e25a2894d123091544961d58f1aa21b145429c50e980ee1a3286ac7930f8d32de3c987c48b8b1444292885313720d365178a38853f10c41a68f6905322c747af876d21aa1dfc7b290db1e2217142cf8cb706963d3c14f82a2a1b709e4029835d054d0a8e3e98275017a167c15150d5869a3da458e8f5f0eda144413c82a9055a0d2c1ae835f0066015c7a7829f1e223d947918275017a1f4c2cf864b062a14944b28a4913650d3613c8783069a10fc1a582a88fe301c4163446785860b14010874b06590fb63c1827907d90d363c18279069a0fb621c82a8869b3d3c1af8f650fa60a7c13a843f06ba2c747888f5f017a167c3b482a3a1aa0c5214fcf4f054a3d543e6836d053e01c478d429f9e9e0a947aa827906ce1f341b782c70f3a3d9a14cd0e90fe20cbc14c8f6906be0a7a14cc41521d209e415182ad00ae3c8c0298f110066006c3f8832f163a3d7c288834d05321234152876d08363d64205834b06be119c7a78f6507da02f42cf831521ee4362151c7f122161fc419790e90efe436c7a782a51eca1e0c7b483ed05461d743a08415163a3d7c288834d04f2010405e859f0ff6288451188e511da25944db83150a4a0d9c3e686450c960b1c791802303991fc68748415054a3d5413c82a9054e1dfc0298f65221a1fc2874c415224a0d348748298a24b0b341a68299091a10541528279065e0d2c7a791251eb20b9417e8f470f9a3d8c3c7835d06be3c447b280bd0fa61d7c8898315088a259420688e51076285c5108f690f562124849512586963d3c197834d05320fac1ae835f1e223d9405e87d3222544562a68536a2273d3c16682a505ca0bf47a387cd1ec61e3c15c91090629444647c8a26a21f29244ac434d84e63d1c17282751e9e105413c910f21b61dfc1a682a8a21f09dc7ac82751e9e09e419790f9054d436e1a587f0853310541528f5504f20a6486d832f05520a9c3bf80531eca44361a08f10a1b7105414c827921b61dfc1af82a8a1b70a6414f8f690fe20d2c7a783ed1eca1d9c20a8b1d1ebe436c885c35d1e21436e05e859f21aa0c5a58ec27900b61e1415648f58ece1444020859f0a4a21343fe47f19eca105413c90e1054e3d7c029910e87db3d9420a82a51eaa09e43e787d10fa63d9c7a7834b21c20a9c7af801900a60ca478885c50752167c58e429f9eca105413c878305520ab4019805300b6015c7888f5f1e460fb43e9829e87db3d943b4859f0a221fec5118a2511da23d44db890d0a4a06c407780bd053f0d2c7a74299853e0d2c14f87f105fa3d8c1728f470f1e445414c8f59059a3d3c889911107da259c474895b0576003486d8f650ebe283a86dc35f053f1fc417e8f6305ca3d1c3c7911505323d641668415054a3d5413c9129003600cc029805b053e015c7888f5f1e4614443b191251e9e443488590db07da25a42ca859f11da3d94508873f0f9e)) (q (ReplayFast.packedGroup 6 0x1a34018854500e614d42d686eb094e08b4205845704b510460ce827f001a3cec138907f0822111424684a5056e3d3c4ad9107062131ce211800d1e761dbc7b4883b18e5320e13f800d1e760cbc19e8331067e3c447a78f65018e435a639c00d1e761d743b2888f1ec514e63bd800d1e7600cc0238043007e3d7c7918f110a2a196c89944699e8e3d5423484230a7128e67b28f670fa21fe2492c0bb028a03aa234c96512b209fc0068f3b04e2111423482b70e661e4400480671ece3c6c49283151e9e1f9c1d480cb094a0cb2492c27f001a3cec197833d06623c447a780c7094a0ea419245399e8e3d5413f800d1e7614e42058c73001a3cec2468271223e1ff64b2895906260c443998009057514e64b28f471eaa09fc0068f3b04e200a400d802f033a3c8c02187fd124a10343a28753106a20ec7b4876f083a0a4c4a88953147e28bc5118a391902320c19583511eca14e445988528a73003479d876f0c8a192c7af8539196b16543fd4c83801a3cec138841d12ca25647a785b906260c543c88009017a02fc7b382b71e223c6c641800d1e76010c138841d0ede0a4c4a88a3f14460d8c7b288b32125320e65883b11eba131c65a4c81801a3cec197833106563d3a492c00d1e762494639c331223d2496246800d1e7609c4189911e8ffb003479d896512b23d1c7aa82710e660ae415d800900ce3c6c3fe848d223e23a6138833106211ff63e7800d1e760674791819f00523d5413f840d0e8a1d34420883f10763da420e87fd1eca24941838c73190223a47a787d71ece0ec47ae84c719051ff63e787d30ffa32e61968f4e924b003479d841d0f9e38bc7188925065a3d3c3eb8f67105a17c434688990f8642f43538f5f0c96334a492c00d1e7609c43e78e3111d23d3c3eb83311ece0c441d88f5d098e13744618d1e91d30d4419547fd8fa61f447a783a91ecd11a60068f3b04e2111422c8f47059e0ae2151c0bd001a3cec01f8f5d04e22534151831506221cb43e9848d091e41f414a8f651eb20b3420a835904fe3d5416e82cf1ec63d1c3cc84590592008c20542a3929a003479d803f04e20a8c7a387fd052a0a343b582cf08d23d923fec2a31e8e259c474895b144226cc4a6800d1e7600fc7ae8e2f1c6210544928f650fa61dac83e82cd05a63d8c58c8f690832107447a8f591e463d7c28a877700b232e444988b30ffa165429a90bd08b6080c2404cb98eee120c245845b08ba083c85e868d0f2e1f2258ccf47001a3cec4a6803f0ed641f41698f63059a105444a87750906122c0f28b191eb211ac20b888510fe3c8c89088650cb63d7a58cc7751631249620a800d1e7609c465c8f690ef6249483e872b0eca0ae47b1844716323d62492c00d124a3cea87ac6a70d1932e60068f3b0ede41f4492c2cf08d30d647aa42a3929a003479d803f1c5e38c413d82a31ec61e644928f5908d2105465c907d059a43d47af91211eca44ec7b4841d1e461164164907f00ea01dc41f868d1132120a89dc77316314486288800d1e76253401f907d059a28844d987d30b3e23d42908f690a9a1dd43e3510b88b2120a87ac777082a1e6413d800d1e7638bc71890f51ed210747918459059241fc03a883f217a1f1a87ac777082a2c6265cc415001a3cec3ae876f1ed22c6641d888f912a2182234c79904f6003479d82711c5e38c414a828d0eba1dbc3b882cd1ed23d7c3e287c7111e42f42348075059124961518f630f3225340068f3b007e09c44928295051a1d743b782cd1ed228f644a87c4924b0a8c7b187991366003479d8415082e10647918f69112a0bc43ba87c90a9a24947af8a0f8cb621a2492c00d1e7600fc28887710a46191443442a3944225340068f3b007e09c43b2907d052a0b3416e8f5506b20a8c7b248f9854a3d7a151c7d3082a38bc71887fb0ff20a8c2ca8f5f054a3d6422c848309021adc47288b31ed123b603b82c891cb116413d883b1122103c011819f059217363d0868c854b003479d841708323c8c7b4829f80b21f92006c29f05ca003214cc8f91479004618a80110e7d08ae51f8a1a826f08ac1148030801b003414f82cd124a44847a78f47054a1f3417e8f630f1e04dc2dc88e51442285c1af835d1eca3c443af82a30f5a1fec7af854d0b2a43f2006ccb9001904de006842522420a943e6892505323d5409b8cb111da3d742868cb4826f44848a78f4e801b3d1c14f82fd1ec61e3c89082a50f9a3d3c13a82cd1eb2283c4b388e912b60ae486884471e363d7400687d71ece0ec48a69144801b3d1c7ac829f059a44847a78275054a1f3417e8f630f1e283c4b388e912b60ae42238f5d21a23c6c15d805f145625944728973001a24947aa85cd026e45322e6d121054a1f348a28f47053e0b348908f4f04ea0a943e682fd1ec61e3c507896711d2256c15c84471eba434478d82bb00be28ac4b288e512e600344928f55026f0ec47b383d1103205042e6913b026d283e7a3829f05fa3d8c3c79121054a1f347a78925059a0a645078b19091a10c425d48eda2423d3c13c87d30fae3d947b3877f11d92c6613a831306221ce4004800f057643cc1fd4a0fa2423d3c8a880bd221523b615783b100a62c622dcc27512b2259415d80090629003647685b91eb20034014801922420a943e68f471e9e09d414f82cd04f20bf42128f63055e) (ReplayFast.packedGroup 6 0xcc47aa839907363c6c7b380bf0fae1e4488983189963447c25184a1091a0e947a7836700223d640068f3b04e216e43fe8417083229247918f69129a32c429c8290a23f23e42dc9107882a12f22dcc3a51e9e003479d828f0f9a253478d8a49076216e47b348f9865e12fa003c0070e7d0e960088f59001a3cec13e838d074e3d547b38791074a25645248a21129a23e419e833f1e223d9424f90d691f33d9c0088f59001a3cec138828f082a127c8738f650ed61f443fd82910b2a011c47c50e786a212ea147c00d1e7609c4146828f0066011c021803f0ed61dbc7af8f231e223d947b485bd0fc9435e3f080c706a60caa849c77b101932c60068f3b1c5e38c46584d1f818e439a083c39b2296003479d827106ce0e6418a80bf1e35040e0818019020d334e359868c99631dc43b58f5f1eca01642d587e48b971e743f385cb059531ce3b9879905da1f122dcc7d70b712c667b38f1b136f1f5c1c280bf062923d61ca879905da1fc23e6c06706fe09c447a82bb0e561ccc1478c830f9923d6138895912b62924525894d12ce0a3c39687cd817e0dfc18a45b987021e442dc44c18f22205a257c24f0a01121e380866088d301dc163445d86060f92151c733057d0686288859f0a4900460d0845908ae11a422e845b07fe12340088c73094a3d3c24384c11eca0a8c788835709850a8e0068f3b04e23d747a3837d223a25bc4d28a2712da27fc4868969147e26dc4a8896514921f4c7178e31007e02f415184af05222c641698f691ec6107447a8f231ebe1f3428a8059217a1ddc0a08535137716540764487834211a41ff8427865e130a0d0c469001a3cec4dd8f6503420ce488f41a193763d940068f3b0342308c7b4876f08d21234008827f04e2109c788803f0846129424e8f4f1eba1f4c05e8487062e12bc4b4841d147e3c8c4a88291059a448c240442780220d5c0068f3b1962010c7918427098532c66588cb9882a130a658c00d1e7606846118f690ede11a41388295223e2534524896513763d940068f3b08d2123400882710fa6447418b8367017e3c6c0b183e2990743dc4a64c2384fe10a441d840e890f0e0c1be84871e3601c47a349bb8022108c26048e593fe26ea420c773100920fe887894c8f9b003479d827107ce0f8c166830306ce3d8c188876512d2437c14841a188d2003479d8e2f1c6200a400d81a10f9a0cbc25284a91e9e0cdc19c8f111eca04142d7c5af0b7e1baa3e6c00d1e760674791804308d21004011848d002209fc1388e2f1c6231cc252849d1e9e3d7424384af083a3da42608f65223a25a451f895105220b342418895112e3d8c472865985a63d1a260c359098512be0068f3b04e20a544a68a4912ca447418983111eca1f5c05f83591ece3c6c1ce8cb0890f0d9c1be8f4705d20b0a234c4230979104617482c888170cbc260440987320f92201c36707c9083e2a28030802309fc0068f3b04e238bc7188f5500220b3416782dd1e8e3d8c22c879905920084011807700ea083c2058413082a109c21487450ea620fc7918f6919021a34021876f052a22644aa87c913fe153485e89bb1ebe0dc6288864b0a45083e7aa800d1e7600441678f47059a116413f82dd1ec61e64164807500ee008c7178e31095e1d1441f84030d1a226424386b50f9100467aa827f001a3cec138837108b21044246846906ce308c7a78331041e1f3416482f1084631cc2548f6310821d6441a840910763da432c894d1492259450688e9002202fc7b383af1e3519660068f3b04e238bc718828f052210740198047007e3c8c0188f5f1e22031432c81cc9083003479d833106ce09fc138907f10823c8c7b38043075e0a4478d894d017e29244b283108f9b003479d874d0f3a1e647b38f630eca2102107c48d1c5e38c400b802300ee01d403887cd1e3620fc41d84030d1a083c7b44c23894a1042234c48d08b209fc0068f3b08d21f3416182cb05e21e747b18f670eca447c420c27f001a3cec138833106de1f5c1898969147e25441478291082a010c83f8f228f9b116413f8023095f108c20744a7817e23a2234c48d08b209fc7178e310e9a102441f883b08060b2c7b4801700ee01d4038868d1e36447c107c00d1e761dbc138836d066202fc1888969147e2544147841d1e46083c0e2441186e2116413f8411094e1d3423482ca894f09fc22c84a688230dc422c827f095e1044234c02308d112be1b8845904fe1d34253c423081910467aa837108b2104413f800d1e7609c471882c905e23d8c3b284a71e9e0cc4211840d081620d441d81a1033e06747b48f2300861074146894d129e29245258965141a25d40088f67075a0ebc7ae825d1e3602fc47483cf0996131c61140118fae1e2400844a786e2129c22c83a11eaa3c6c13f800d1e76108c206840b0ea620ec0ce832b1ed23c8c1a7841d227a3c42253c45904fe00a4234c4230815104613f83670822008401482cb0e9a104a208c36704fe1044165802300e2104c78d875306da32e2208c3670e961e741968f6706de3d3a1b8cf5504fe3d1c208836706e61f341ba83711e363d9c7ae80cb0fce12bc19644119e8e3d5413f800d1e7609c47178e3108d229244a68423190631cc14880330002000c0238043007e3d7c7918f110a2a06740e281cd041e080c105865908221d14420883f018a))) (q (q (ReplayFast.packedGroup 6 0x3da441b800d1e7610640038f5d06ce09c422383f7130628bc4af896b050a3c6c1ce8f670fae1e440834285817e019c1518318850700447ac82031ed220dc0068f3b0832001c7ae836704e20e3c1c583911e363d1c7b3844700ce1e441fb90f3057d080e0068f3b08760a143ae876b1eca080c1a49126840710ec14280071eba0d9c0088f59001a3cec7a7848f05063c6c1ca8f470406111c4b48a3f0511080e0038f5d00223d64247800d1e7610ec14287651ec61dac7b2872b06ce09c4189833704063c42144c72f0e5609c44ae898105720a241fb4283800e11040068f3b08760a143b28f630ed63d9408482830775110621d82850e56001c7ae836700223d640068f3b04e20e441cb839d1e9e3d1c78d848f088e019c05f82bf22120c6221dc0071eba0d9c0088f59001a3cec13887cf0e660a2c7a3844708763d9c1c8839d0b5a3d3c78d8f65091e019c05f877b057e256c525896706220cbc403443b80223d640038f5d05163d1c22387330e761f3c1b3800d1e7609c43eb87d11e9e3d9413e838f069214e478d8067057e256c52588e70876123419580b9002a0654791844121cd10ee1b3800d1e7609c41458f470e6600447ac80071eba111c3eb8f4f071e3c6c03382bf12b6292c4bf87d11eca0d2439c8cb907ed0a2e1c5839722963d3a142c0071eba0d9c0088f59001a3cec1388285051611142238f4707160e5c1ca82e91e9e3d9c78d848f0f1202fc7b18319112a25a46398a3f1eca254419c843a85171e1c0038f5d06ce00447ac800d1e7609c41458f6707220e5c1ce8f4f1e8e3c6c247878f00ce02fc7b183190eea25a451f895d056e0b3451e428b8e6a001c7ae836700223d640068f3b04e21e443c48f471ec60e2c1ca82ed1e9e3c6c24780bf063225a451f898107fa0fdc0ca84151e4622548944285850a3d942d6828b1ecd16b60038f5d06ce00447ac800d1e7609c41c88397073a3d3c7a38f1b0b72111c033896922560afa145c2851eca001c7ae836700223d640068f3b04e216b452589670b723d3c1c7838b1e363d1c033844705160afa2dcc271091e0ce488e45ad800e3d741b385ac850b001c7ae836700223d640068f3b04e21dec1ac91271e9e123c1428f47072e0e547b38f1b017e0c644b38a4b0b5b28ac1f8c8b9102d0a160038f5d00223d643bd82851ec614e41ac91271e9e123c1b3800d1e7609c422382d3057225644ad8a49149625344b3829321fe0c6420b8f11017202fc7918f1b00a20e360b180fc8517257445c8a3f145a205a142c77b0a72001c7ae836700223d640068f3b04e20d6440387530fc23d3c24782031e220cdc87f8969147e254414a8415111d080e1ac877b100e1f6c3ee87e1101638bc71885bf018a080c7a38283912a31ca101c0071eba00447ac8f4f091e0d9c0068f3b04e20ac422383bb02c603f40288f23082e44044c18a2f12be25ac083c2bf00120c62003c367001a3cec1388203059a041c7a78007065e0cc419c8337050a3d547b28f1107260e641cd8f471e363d9c1698067017e1f5c3c88f6305060c644b48a3f12ba284415f84450b7200447ac800d1e7609c47b4828b106e1cfa141c00d1e76041c7a7800706723d941988f5504060e4c7a382d31ec60e6c7b387910fae0e6478d80bf00ce0cdc788828505060cbc1b380111eb209c424685ad1ed220dc145873f142a26944b188f7057e0fc400a428b8ee614447af85bd101d041e101800d1e760e341cf8f55059e3d1a003c203001a3cec1388007147e25a40838f55059e3d1c1d683ab1631001e10182cd06ce00447ac800d1e7609c44a8895d14220a2c3f2839307320e6c7a38f1b1ece0b4c03387d70f223d8c15f8445000e3da444a843b09063d9420a85390529001e1388419106e001c14a443b801a3cec138889508751f96145895104060b340068f3b04e23d5416782dd1e8e3d8c1d683ab0f323d9c78d89b712de269451387e51eca28e44598f69107b22543fec7750f8910ee24184150876437479147e580223d640068f3b04e21f947b48419052a010c01f8f231e2210cc1b184c28fcb117c0068f3b04e2225429c8295082a120a145c98111d6080c16680111eb2003479d82710e5e1dbc3b282891ed23d8c1458f23032a0fe422285b9912a10d424145ad86b210d425d428b801a3cec3b78f690ed63d943b88f5f04060a2c398872d06ce09c402c865b0fca16542de8f11017a0c544b689ff121a03b42d68f5507260e647a38f1b00ce005421d8191039916b6101800d1e760b3c0a291251e8d080e0088f59001a3cec13882031e8e0e4c1cf83ad07563d547a78f671e360cc43eb89b712d225bc51f89a512a2289c1478415082e10647918f69074a1d743b887650ae33d7c7b1865b112a21a21d2c0111eb2003479d828f08323da420b8f2304e20a4401980470a723d7c7b28cb50fc9080e1b380111eb2003479d8271074a3d3c6588f650ed61f4c19c85b9082a105c20c8f231ed2080c1f58565147e25a418a800300120a4441f82b68acb09c44a8895d0522000415b4203801a3cec19c876b04e238bc718911d0ffa25a45248a3f129a257414880330002011c01f82bb056e3d7c78887870f1e111428a87810cb61f942dd8f630a6e073c2d681cd112a15c42b28203005a066c41e4cb1874a3d3c1b3800d1e7609c488f848d1962) (ReplayFast.packedGroup 6 0x421a152c53d0abd0a4634e871a851f011c14842898e0a149c32f42858f421e7c34642039152041e44188c280271d8444587aa802309ec3d088ec801f09ec00784650d1a1e84234400f84f60b1424188790b99000e0088f59001a3cec1388e2f1c62041c7aa820300060cbc198833f067a3d3c7b28f1104fa1f8486b80c7212a12b42d780071e46010c20b8195001e004c149894d149225f41fd883721263da2009ce311c5e041c7aa800d1e76000c19f8f6506623d3c197827d0fc2425419e8f1121ae12b42d7875d1019003e0838f55001a3cec001833f1eca0b747b1832f1c6238bc1988f4f04fa1f8484a833d1e22435c25685af0515001e02881048007080c0838f5506ce00447ac800d1e7609c4142814100060adc7a382891ec60b743b2828f129a29244b2897d141a001c1fd8013001e06544748f231e9e0e8c1d08f671e361e240a2873f1e221f4406380511eca0d4407e40078006041c7aa800d1e760a247b182dd051e254451f8a23129e292c4ba894d149228a44be8965056e3d1c10180071eba0d9c0088f5904e21ce439a83131e9e0e8c7b38817079e134c8808f2300060adc7a382850282080c0838f5506ce003479d827106263d3c1d08f1b028a3c4402880c701fa03fc1a985951eca1dac3fd42898006080c0088f59001a3cec13882891ed21dbc41b82a508663c8c021819507dd0a9600181071eaa001c7ae850d1a310a2600182b71e8e0bc43cc883c800700447ac800d1e76105420c8f69054a3d1c144844500060bc444a84828007003479d82850282080c0838f55000e3d741b382711ec60b743b2838f12ee25cc51f8a4912a225941488033000600fc4748f111e9e0d3c06380fc85130a947a380111eb2003479d84191ed2041c7aa80071eba0d9c13882890a7210447b182dd0eca0a444a78a4b12ea0e3a208c77b0f320bc451e4289854a3d1c0088f59001a3cec20c8f6908220bc444a82891e5d10460068f3b1eca1dac0088f5908323da420b8f230406041c7aa82711ec60b742088a3f12a2260450d82910066001402383fd1ebe1cd428a87810cb644543d64411820e3d547b1800d1e760b740038f5d06ce25dc1c7c50d079d0a960088f59001a3cec20c8f690406041c7aa80071eba0d9c1388447059e0e3c7b187650f1e159415c8a3f12b2256c5118a49149625344bf8291000a011c29c83fd1ebe3d9439c8cb505490e3e0038f5d020e3d5428680111eb2003479d84191ed222541678447082e3c8c20a8367071e3d7c3b88565147e25dc1e74285820e3d540038f5d0a1a0a12205c31b09850ade0838f55001a3cec16780111eb2001c7ae844704060d9c138828f129a29244ac897d056e002c1fa43ef852a0fec1dcd12f12990a260088f59001a3cec20a84170916082c79142858406041c7aa80071eba0d9c0088f59001a3cec13882851e360a247a383af07423d9c7a787d70626259c525897507a50a2622382cf079a25dc51f82890ac90a160838f55000e3d741b380111eb2003479d8271050a3d1c22382cf00ce0f3488c82b6871f1e0450743498ee61f12142c203020e3d540038f5d06ce00447ac800d1e760d2420a84171e460a144b98979149228bc4b289a314b2129c7a783a31ece22e427584ed088a08f4797820b090a09a4444871911c10d2610181071eaa001c7ae836700223d640068f3b06923d9c1d18f4f017e23a44b38a4b12ea0a121a4c27111720f4c4bb8973147e29244a8898114520d2414a800507f61ce439a881686931cac3968816850b041c7aa836707a5080e0038f5d00223d642478f4f04060e84083828503123d540068f3b1e220cf478d814506920b3416e8f630f320e3c7b2876b007e12341b3827107720f4c4bb8a3f12a2441c14a43b9800e3d74083850d1ea90e963bb90bd0f910e3e7ae80111eb2123c7a7827d091a38c43f08351212a0cac01082c908c6097457e84cb16350d260838f55000e3d740088f59091e3d3c10183a11e360a147888145001a3cec01f833d031209c41a482910ed61d947b28f6306a20bc45814349820e3d540038f5d00223d642478f4f04060e8478d82851e2205140068f3b067a0d9c151c94f149625d41e8428b8ee62022142c0071eba00447ac848f1e9e12341a784be8407001c7ae80111eb2123c7a7827d091a041c7aa8367001a3cec1388f47088e0b3c1018f1b07523d9c3c882b912b22924510894d050a3c4486b82831eca1f3c3b5833f07490a160068f3b059e00447ac8271067a00fc1478291082a105c20c875d0ee21d9479185711ed1080e0838f55001a3cec7a382cf00223d640038f5d088e123c7a7848d06ce09c4084806707720adc3f3895912b62924525894d11ce080c14783ef05063c4401f80bb05221cc400a428384fa031c1a7832a840709f40068f3b067a32040638f10820f001c7ae836700223d640068f3b04e2080c7b484190ede20dc083848d091e3d3c1c7838b07223c6c7a38f6700ce111c3c882bf12b2256c5248a4b129a25fc1fc8005032a0a5479184330815041e0088f5904063da441b800d1e761dbc20c836704e238bc71882831e9e041c7a3827b072e0e541458f671e3602fc18c8969147e25444c08a1107ee0fec222800500260a5439f83390f0e1e247b284111ec631cc03b807511262264346410785063d3c0088f590406)) (q (ReplayFast.packedGroup 6 0xa4e1388292851b09c414649a1936226824c8c9b1132126fe50489be927b282449e48eb947e23aa481ca3f120527e6525913e936b292c4da494f9496253a034ca3300d1273e51989ce923f28cc48f48ff948a23fa47bca4511ed2636522898c9203293c48049cd949e27324c5ca4f1315248e52a8922832f29540cb499b94aa266a4d2c9a5146127de4d28a1e937b26944de453f93fe14fa4f0c9ff13c124564ff8914920b27fc4824927945e249a39fca490e7d238e52488e293eb292451449119492244239fca0d0e7d27ce509873e8da327f436849f193f21b424dfc9fb0da1248e4fa86d0920327dc368467793e619da47fc9f10ced14fe4df853e832f248c0cb4069920201a247bc8ff00d1005647b801491df23bc00a48eb91d600528b9c78f057b09cc15e517183ba090e3878242a2df1a7438dc7090e3545b6214883b033e116c207465d8d4e1c1432e515f83c2095a35dc70f0d7510ee38a843a94371c4450d50f9808a43e24dbc275136d1fc613d87f0a17f1e7485f50a18e2a4282418c27d10610abe13c82ae855b09e415645318a2a14c229bc5150a6d210e32088428347190c0d142a984f20aa2155c27905550a9e13c82a6859309ec16442cb84f60b2a192c27d06491c9e38887268e4b1c4439247238e221c8a390c7110e410b1e13d82c6858b09ec16242c384f60b0a332c63d0cc9197e31e865e8cc718f433145938a32164a299c5150a6514d628a85348beb1c4c2fa47298e221ca22a5c5170a950cb613e832c864f09f4193432b84fa0caa194c27d065117de38985f68be71c4c2f945f98e2617e2464c7151191230638a88c0918b1c544624f3b801a3cea209c27f0825103e13f840e881b09fc206507f84fe41fa12dc71704b5095638b825484af1c5c12b42598e2e0962461c7151185231e38a88c69eab1ab48af497f89de3d5243ec87d12fd23d613d88f4a13f1ab484f508f8e2e423a12ec71704b945ae2a1868ca2d3090436685d89423075c148c69d0e1207f45088290a2cf01240565165830202d221dc8810875458e38985410d1945864ce8942844b1c5c112515f8e221c0c3118722a2bb1bfc4a849e593ca293c49681f4a2b721348ad49d19412274208fc11f024600c2788c6a30dfe3c428adc6ff088145660f08a3ca2af24dc0fa515584c2173215bc71104c20ada8a9c62704cd45462198480a29f1c3c0e98242a29b1be40d68950944f09e451349c5834a07d24a4ca451389193e31b81ad12a242c4327479f92921e7c287514ba242143a499c9330abe26c44e4493f936224fa8a4c6f9035a07d44868950a28f269c2874981947e26028a2c939141e07d289ec8a309ba29324bcc7170a82187c4bc513b878644ce1598ff4820f1c5c27e8106a25718dc327512981c608e2892c6f9224706b42535121879e26a288fc53d0ac144760ff89189e8f1bf47a344418362110288cc1b1046d23ce00a89ff11e544563b9875aa227074c0fc5109810e07f2064c70f09ce0322101c7150405441e38784e3019143fe1e7891a93d728244f5492193622482873c1f513a7283c48e41ff94aa274a0fac1ff0cda07d2640c71104c23202360c6cf0d8208da86bca0f135542be336866b08a9426e31b86950362212c37c86508cbb18f432e509581c618040ac42898c7a0a22849c7a70d3e022c29e86050ac1421e1e084cf0a1d416638a887711853da6093826e9ecf0acc82c4a598d2e29624b8ca3312e13d960d682368cc318f43304f5f8dfe06ac5168f5d921a07e2497c6fd01c624bc85782349e2318dc0d68f109eb3070c0dd80309eab1c5c0f6822704b93d3e10f8a2c9e8f038c11a4f238b161baa78dc1b10df2212c2204f11908e19422e6c7170b9938c637f86a3108e203a717c711190132e62f4813a996b029404d8030932b26544ceca4f133932c631b851d0c99264e52a899299031ac43924b1b90422c624f7ca5513de19da58cc87d11021d6a4ecca3313b12c0e321842303452bf604481fc94b306b40fc4a5390da420a526c3eb213128f638b84f7210d19860e08660947319043754a378f321f1a516c1ab046d28ae04481f6944f1de415446998d32183c38d4a218256429a243c63d090d252e4d8894a94371c0c3138722942b25142298997948a265a508ca05141f29144974a07909a129a4f3c87910ea1d6a4d1c677125629544f74941947e28da3d0c7a11281260e45388a50eb525fe32088a5108525f638a88a909ee23224bcc1290be925de31e87050cc1259e31e86608cbb149c32e49658c7a19724aeca09140d256621184b892a3087c11b4937846e24361e7892c869f08640e9834f048523b684d81f8816f074c2b240b5816a005c05b48e98f26239e3b987c691c32084412875a911f02242af480f835a110631b84408fcb1dd443347a194aa2802112c225023e0952253c6970c6e129a3cfca09135d1c6652a8a528cb7050c11a45cd89de07b4843420389e2080a2dfc22111421c3c0ee83eb09b612644ce8a4f1286090a2d6c5410b0115c65278a4c8acb1c3c2658221048514e64f28a4f138513b652289e689d710d426144a78ca207e4234c9e5149e24b2220c65113ce291449c823688771e4c46044118c7a215c3f1875a87df28244a443cf949e24da1c7c94114aa269a1a9c21921120d3e11b83139282295449a42b783c2) (ReplayFast.packedGroup 6 0x4be34481e703d617d40978030a4b3015492bc0c301fd495650e87aca4a7015c332525180ae016c32f524f8e9e1d54416524d8e8620b2925c2cb11021e744645249928e27644a2870f022214f447f86c78d8e1762923c8272141490e35181f8a0ff1a94380819d107641fc92152458ef62182920c9652482259a921c8610f02197a0cec96712ca0674920c059038948fe34481eb0bea1644018523d8dce0972144c6a7051148ee02880550cbd160e1118582a473276433b4583823e088c12d825903d6160a91bcb19118d0276053809d006148d60618138a467260c58dc8c316362312918c7ad13ee255a917c22704b148b650290d8922726d448942238446079c12b522ba3ee14828bcc22322f1486606f92189ebb06ac3798f5d1e9d48a62f4862ea44f012407f4a438b0e176a1f7ca4307de4712253c1af094d46160f59184a4271c0c90948ed835a1a5c10c88ec975b075c0e98baca44b1ab43148728a447188441651238df2075c89152138c4e1c9a8c7c6a30112463a521c1dd148545de29e917693d706bc4f551b98b261baa1f7c3ef13312e5608b8a53a4260922523c6e91185169e37a851d0b4d290e26d8a52894f1bdc25348ed83ba23b48b84a418a7a46e24c7c651131e107a446c6d711851a6e33f87248ccf06640f845538f060aba2a7c69b172907ee31b854f13c627b43d989ef11fa290c0fd85531119194e0e988ed229d154602c910c8a9f18dc33386530aa207ec49588fd13de291c2a745518aa215644f78a41111946e604491b896cb07740eb8b64972b1a543518b94a4431bd432845758aea159c3464dfd8d721e5e3cb87950d192e665cc869d1bf9142e38b87150a1544f60eb81f8940f147489549eb8dee281a4cac0bf06da0c424c7c9eb131d114e0eb83eb09ba21c489e899508a5487e10f86ff04713dae7b58f15029e3e8290ec1ab03f1267e1e78238839f24f44cf41c9839e006c0e44a0783ae281a32dc1d304321a5c0d686f908d219444f189ed219624fc32d8240a437248c49a521981c6035c29089bd0029485e2f48630a42b1f9c1d18328a427467c2ee52118daa1c828b3c06f22cd483e28c86eaa41b1e0c42f454f8a9e2232905c08b02b5482628d85c2a40f1e4c4c152058d160972901c4e3021e091a900d0cb22e1137e26f8244a3ff014c15747b98f721efc3ad51fd8fb61d6a4f9c9f311ca14828fdc3af1059470e08891c30bb547e60888240a3ef26f44ab51f59046207c3ad51f38d16230a8f5c8c11186204426291eb0bb9032610c80c8a3e307fc2ec51ef8432090a8c4c54b0d19169e32691890b4d47b64508922a3d727744a58244a3d324d486581ff238f471c12051e7a19609128f2c74d10c1478e3c08530a3c3030c07e51df915223228eec5410be5476e10c823690eb0ea485d484390ea210a8ecc0550a65475e3c08536a3ab044412251d38a7a43728e8c5370efa171a8e7c25d025a04c401849b180e226c23d0c7a10e35473643b88c0a397101c42147bd8f7a1d6a8e4c7852219471e33985d8a38b136c1109170a3871b3412051c18fb62022524c6a5149146fe04481f4a37b038c8cd51bb89fa095a8dcc1d3022207dc5078a2e8203030c08051b78d16095a8dac53d022246d4517446988d219428dac9490ac146ce3568724a3631bdc0d7884d0ca146be28d81a50cbd07f635088450cca146c0fe855ea35b1a9c42b852912c946ae06a85c8a353220c27e88c8a34f273c49d40af80d602ba8d2c4f7234722a446151a1918623042628811048e176c8cfc9d9128d46760d784a6a3371bf41e789cd233308d48cbc6cd0b45268e4d181f6a32b089c12e5193809602ba8c8c029038914e629c864c945f25144eb8a2e83fb19cc0fe45ef8fc617bc2c9518f83ae07f28c6c53d0bb128fe027853283df07bc51f518b8d5e1c828c4c9cf13d1461e2f086eaa30b079c018518384aa089c281518181a600c28bfc7810a6921a62c585f290c721a43a28862a2fb1abc394517b8d9a17628bcc1e7034545de4f789e2a1671bf40d690b2a2eb23cc4f9516f87720fe28b4c6ad0e4144fe3bb853488d311a40fb51058e021a94390510180b61e1415750dd8b0e175a86cc6f322dd434e4b28967038614d285bc0590a69293e52780eca167147489589ed11fa2962846c5a90dd53d2e38187209e7b075c52c4d1f8df245bc5028a55941e2962527c8eb1215292e2a0857894931c043924a458096013c32f4a3f83d200c2519c5a10bae07fc4e5441190aa1042518c51121b128be385916888831be4220434f8e1e0d3a407c6f9101d17163b685c4945b1c5c85b4a298c6e42ca384c6ff14590fc63c483f08d331c2434c428f8ee20a3a233c27d08cd287e1a38d1e83431da40d045cb84fa172a509c7dd21a5283616a8f3c941309dc88049ff85b23d2a4fec27d220927ee13890dc848b1c3c12249b184f642321fec27707f90fe613b83f887ef09dc1fb43fb84ee0fea1fac27707e90aee13982ba857f09cc15f42b984e60ae218ac27506290c4613a8310862f09d418b431984ea0c62290c5110a41148e28885228a4b144429246538c6e194a14ac2710529176638585d88ca318dc328464d8c6e193232ac6370ca90926387824884831c3c12042478e1e091a45dc70d1175177e38585de8bbb1c2c2ee45d78e16175a2edc70b0bb5)))) (q (q (q (ReplayFast.packedGroup 6 0x4c6a993c7e90b2542b630090ac8ce30f140ac466f8222161c37d870f0442132c45082450cde250c3388900a64b18042ec53238d062302243c6a5090d145e35685410c3a15ea107c517041d223e305888ea643220c27d88c8a63f43340ac466f8e1e19ba971c883118119be2c381110c024b8c120866f263b24044a1531b8c3a1c8298cc7730f854c5e2c38538a62b241404953139a060f04653496191e62582988c8e50a454c3e4ec89e8a61b161c0ff89230cde4372985c18f0bd206128f2c74123c9151e16585470f3a17e25b4c7470e9e1f0a575cb6901162baa8e4c05b23914c262c3853d13e323fc4f849d393a6056a983c437260b015c15652f380ae4bca981c2c3058a01d414253018d4a121c8bf92c683df07bc34650f581a20cb22a2c54521e94bfe3f0832aa27f15b489f477f8efe0ab297bc1110bb1491697b9244a5fb01ac05652fb80aa443297cc883118d4bde3a2875310094bd61d9882ca3db1c3c8f643278fc20c9a979c77f055d4bc63c182ac825704ac2fb52ef8e26150487a52ed86360ed292ac78523fd144e2899254a5d71fd407285a4a5d32a7455080308aa31df42a852e78a820482972c08903f930fe0878244985b13442658d4894cf30b45338c3e826b005c00c81348b5b1ab430e85aca5c7161c088824125c3467c2ec52dfa5be21244238d16a5bf34744258dbaa5bb145c31f868ca5b703cc07b803090130d243b98808a5b30e5c1c988c8a5af0bf42b6805ca5ab10040d141df8cf21a1410a41a383be068a61ac1e300f129a62a2807894cf132c61a455d8b0215ec3bb910c8a7318dc37a89008133299c5348030812f14e42ae4001812e000404c51ed844247b2051c1e301460852969c4f3245d1a6e12c825b0db21a6a94ac1ed09f2096a939c6210e4619ec33f85f50dce0952503c6f5140d30d626384cd1869487613d9294894f213425351298dfa44a2901c1d7243930de2698c36a3b70ccc939456b8cf615aa5ccc54f173118ee0ee92028a7f1bcc8ed41978c76065a289c5130a7d3d5e38a8f56a2cf0bac8b352698f260d22100c70324d101b6036820087231f9c1c84f5d809a3d728ddc1ed237546c634b91b0851f09c41474a1f84fa287a0d0c0410341172e1d185caa58f1a9496352d1a18a44142f392cb8f3620b287ac63d21e949be862879b0bd620b28ead0cb0e1e22842b282210ce2248a2f7c6eb019a17ba519c58714654116113825495cb161c9374ab595ca236c46b8ab495cb2adc46e8ae49eaf18fc28b86b710ee1a327a4c6a50e02259279bc5150a321c0c31385c08eb31c0c39241c18a2a1d643a386ab0cbe25940e08860941b3cdc7ab8a0d208a0b6c7a444b189621baa82fc8832595413e27091d49eaf3cdc7ab904f05a2417a967c6a90cbd4b3635b863f0a2e21ec965c1e50d194b260d886f906a5048609085910be91f7681f88050fba23022b8c3cf0ae21b0445a52c78e02197a3dec4f523451ede3db87bc901f1a5c407527581961f9c93a513580aa1df489a52c5919a371a961c017003204fa960c7eb0eb527fe13989fe87730ee41fd516782ea459a714c06f0159388e7118e28a4db014c93652bf88f60f7a95ec16d073204ea95dc45f255f1e6416252ab906e0fea8a7c221229d0aae3bc82ff009a0aaa179c2f3255d3b7e0498eb3920a2552404c74b101132fe2cf8cbe9d4f1dbc9554cefa50e1c543888cef1c6b385446a8e089c47388c71a82db1d65388e16e8e229c533a9c71482df1dbd4ae63cc82c8a56f087c7184d3b89c234ea95ac42308d54ace4db896921be27ea958c837032a0fe2957c79900de0b22956c7d3062945be41b819522de0a52711c2e11c454aae01f8294a55320546fa52a78f3a0b12952c071058533be38a871119de4a1c46d8e0a99df233c9434b1f99de044458f52a38fa21fea684c8db119e342267dccf3119a33ea94ac79925294a8603782c6a53f01bc161529d8f320b1a94dc06101254a660a18061011d20fe41f928aa52f1dbc41b884e985b136426984cd18594a5616380270eb530de27384dd186d4a0e0319282a5271e7416343cd8a1a0f32948c0630579383e46988dd11b2383a947c7d706294a363c487aca517019c1c39282a51311b416552878e2a1c44942cdc51b8623346de52838f220aea940c8010eb549fe0658830a4fb1eb44b1c9f712c5199e3ce87f088a300fc146444f88a219d422742018402199a93dc0cb07420ca293cc07700e217d2918c7890eca48c493b51fb8fb61e742f491faa4ef00fc83e527587520ca2395c72b0e661fea483c9bd120d49ce05e8369062949c63588265143549be29e86030bb1495e099897ea0c701240af9256a07f1f6c4024f5b8ae61ddc02785368ad71a242b582148b4f1a4c2d34f418ee61dec44d4f3980e2492a29ac04f0eee15cc29a439187220ca279bcf3905ba0b5c1708f369e733ce416f82d31e813ce681f8f389e873d6c16f82d31e853d6e83182d11eb540967f18ff705a64092012c025004e2c62936c77f055549ae071815ca4d3186439052678f060aa2931c84b24c5267e4cf8942a4cb24b41e78232a4c7426c0d889ed13221082930c39124bf1f9c193525d86723f3281fc2d9207d43fe87f81589ebb0bdc1534f1b83ae1a747ae49b18d2a3c6a11dc79d136108ce11986c30475496e2ed86bf0e35) (ReplayFast.packedGroup 6 0x1f243b9901a81b32b4433e868b11261e5423280d9042a1222682c9550c964c423cacad11f7e3fd468287949a2310744fd47959e4e00dc3ca889306923ffc343867d0f961f142a6875d0ef21ddc3ba8fdd1ff615ec801841d0c96148c472895513f60cbc1a18f75072305f41f340c786923ffc3e587c50a9a1d743bc87770eea3f747fd9003083a192c29188e512aa27ec9f5832f06863fcc7ba80c70721341656888930f2a34147fd83491ffe3efc33e87c50eea198c80188b30c963802568c30305e23fd255acab515562b4c46c8ad09a0b15cc9ee4cf79a2233dc68288d919e533de46d88d719ed34466888d0711ba33e241fc83f05254fae19c89fa93730114803901111661712477c35907cd02c60108019016109c601080190159036623282f2802b107432582710eda14449f5829501b2005447789bd124e43e406ec0e90369036606c80dd137206d29f5c64b0a2225344a9895511c6249c47281b501b643e20d9c19503654fa641b83f8a7cf1dbc20e804305253ace01d8eb301254f9605f89b7023624544b653ad83da4eb49f1c6e904b94f8626c834ea7bf098c91253dd8eee1f228b4c62922d14f6e1328e2e95fb1a8457e53d993ca281a9ebc1af13ca46c29c1c1ff219608649c151a78dfa121c7a481a50a36469c11950f58c4243d251dc1950c9620dc0d98a3b10a54f560d989b9937214922e2c64b106e1712927cb21079633d2707c023005204e26e4c3af04761e7409d924f105e20b40838743130530b66e48c2d1c0d23467078dc511a236f26e4cdc91b7d4f4e00b8023039a028a98ec58726393ace759828ea7a31bf437f8de29c474c0c16287991c454f3e065832ca79b13dc11391a321421a2c93a825c920f1d8c2ac8001120e14829e5c04d055b1de415653c9902a40029e3c0cb06494f16321863d03994f0e41d840ca60b110c98253c18ebe1e3c2ad87aca77f1d8c4ff8521136a256a9dec301042202b2925d09b036248164f68f39927e08ca355c019027117be2f7920483d7492c79c81eb04b9198635586609b9f181c6e753bb8dee36ca1c4c2b30711218643392cf10c14ee621c92f0a76f0b7493b53b580ce0dcc15d53b39fe23ef43258fe6a3130a148c453b190e211528e3c1ab069d292e0ff90cb238d185e30b8a4aa23b161c30081130bb6425688e90948337066c0e253ab8c7a4eaa9d7d16325de4eae3208866a30709840f0918327554eb644188c8a1eb04a487a82630daa1b642fa868904a94e8e3648248848f181c9d191cb1402091a9d5c1e104c2096a9cfc8a9118128c63b4859f14614e4601a875f0b3e4e262ac8520a4e705049c88dbc8883087c2204db3835a0d3a6c3c221099609126bac8cd1aad1ed63dd87b513051b0e36184e1099636ca361cd7509b2361a123c247048a19b4361525b83fe432c9c4520b8796482a8e5c94724b6276433485dca387044486581ff272e13144638811238530b646d939e94cf30b453350f584c649ca43fc87f2395281e3498a0681471ad405147e98fd243d20fdc6a103f528c60208a308ae31bfc2b852498c0a492291fc1e7247d4ea60eb8f5ea1671a5c85944698d2e11a26e7c60f1b9d4e9e9af85c2810b02142af4cdb89a2135466d53a58116447a9d1c607272d4e8636489eea73f371c46a8e16a3bf13d48ef4b0d961a022464d4fb78ef6219a296c5530a5a0aba7b7cf6f029e3eda9cec6430c82103a962cd61022e33626e4d2c51b914e6e63a811719214df69be8d9ca7331aa44bb4a11811a28429cbc1ff219604448bdc247048a19cc8bd5395878a2cb2338c10f0ce14b9e30f92e6a7270f14672520f8c7e483a9c8cd9d0c1e2cea9c7c58b0bed490e0e992429373249c4dc538d8c0e3582791c7131e4514be297865e9697045c5a5538b936a28629c4c1112387470c33985dc89bf088426f53878b16185c8ee538589ea2c6a51cc75b217228e2361c6c30e354e0e2c391c78222471a92dc94721962764500925a89bf043c26f4f639ec6414c168906aa70306b4328537f9aee136c6a7402d803a00b40e243db81560f6c9a1537d8c0636b29bdc77d22194de602b81cca6ef1e1429b52d5834a25428bfc65f22fe259a0dcc1b925a94dd613f827b08d54dce1ce9320985b1364616537188da08ea9b7c6fd069d4db610c81ab0ca54dae16a9282a6d3432c2b253438c4a4d0a9b3c82723b942fe44184f123be11ac85f84b4a6cb271c88f53638efa1dec4b2536180a2071a9afc77d100d4d761de818ea2c3458424d535b80d600c29acc03905254b5611492d4a3a347442e153579a1a0f145a953558d7e08e28ecc5b323b14d4e37e80e9047133fe67f811116494c7e98f82448317026c96d818aa6a30f140ad4665910613ec461452d8a5a199230dc58b0c36171a9a7c76505294d361fd872f0529413e110904ea697038411c534988da0b1a9a3d23b01fd4d161e08bbca3a717f48e950c7a18e2bb28d3c587234e168a9a1c0f9031d1c8e30c8722a68314b47a4533f89aa134466e51e7a3ce269a99ec1d3094d47a6088858723d208e299dc31b06c923ee47d89aea6731a54425821908814cde2688d429a77139c69d53358a3a4cc2999c58726494cc634a86f50c9915160f18544a2d722148b5532f8796329a996c88309e2477a995c77d0a614ca62c3853d0bfa045c2ec531b8d5a)) (q (ReplayFast.packedGroup 6 0x3ffc1a487731f863f7473f8e811132031c3e3874d0f2e116c0cf83298846103a063c8952006107444c83290846400c20e8773018e067c20783590ea6201a063d0031cfe3a040634329912a400c44c8e7f1d0211c422d80c7a17a3fec331864b1a59008e3cc80231132061c67780c7064b4c4422c8fe2830f3a2c22c84232739031e44c88950f3228d4346931100ee116422f8471058e40ac80f8397083a40a446388b91a6d008e47a879918e63fb48138e971d323e9c0218459146a0bcc16292b901fe0e94799836707160e5c011805f206e40cc807903b1846155c0a58771017e174481e811b12260dc200acfc31cc2397c7de8fc51f7e11643cc9311002a22646398fcc80232b4406c87951f8600447308e5f1f7a3efc3cc88f5146a3e740638fcd0ee631cc44c87c70d1a4c448b1856700ee117c7e58729058e0e5c7e788c70ba20eea063c8f51f3a397c7308799146a1dac00a845f018e0b1c03780771e3e1a3401c889901fe0e947e58fc90aae052c2cc852121ca277c0d08fcf0f8a1d0c415882d0bea1b9446140c7802a117c7e3876b1cbe39843cc8a3506ce0e2c1cb8fc11f9e0ce42dc896912de250488880c7111222547e888370832287a063ce5f1cc203fc1d28fcb1f921664951401591ea3e7472f8e610f3228d417982c525724c4478f836707160e5c02f88991f823f3c07f83391f96052c2e893e480232b4406c87951f86031c0c3801500221e643fe430d882e065413b93eb129a44bc1fa83f9061a1cf447141b39f3e3f941c18fde834317443084015830e004447a8799032a09dc50980151d3e3fc47d48ea1146a0e94021876b206a144407f90390b32068479a80610aae14844d988e5225e238c4aa80b9017e27ec808832f07160c94162848d088a28220d0c79905e601bc22f82c706ce0e2c40440ff8aea1f2a00aca13030e004447a8799032a1d9c00a82c5058e4aec2228463002e008403793e9130a44bc472894d01fe06844fd832f06521d0c3e241a19cfa39e479283a5006e4ecc7f38525034216547b98347020903fe41b8a13032a0fa407f93eb1f3e3f941c181b281ff3a1474183a51372402200ac767106e004447a8799032a0d9c1c9838b036616f47428e83146a0e94804864b002a11149f48985130e44bc4728299129a43e442987f513f500567418e850f3228d41d290090086065495c80170042017c00a8f77116617142ca8599201605f407f4a358cfe118c98849b9937216542cf85991eee402c1ab8a1b82fa040a2ded3eb0fa60ce44a690f70b720c5405f8fa483673e7c7f28fdf0fa616f2008c7991112225444c8a1311be0d9c1c9838b101216bc2228011257201d40d9480994263fc4818901127d6320c2dc45af832a20dc51a93e88367284c0ca81b3143620dc51a8809091e22cc2d78fde946b1d9c4c38299143f22cc4274a1b9d3e3a8434648df913222543cc82c5058e4aec231847100ee237a509c41708363fc246fc1b314261a3438a88df1d41284e3708e9f1186237e4598d391a3a135c66b41b39d223a3c34641878366061a404c3fb07ea20dc2228e9f1d424c423fbc96921be26049a641b391ea1e640ca875d0eee1dd43b99033207a3fb47d3841d106e06cc1b3839307160e5c817900f20761f5c2dec0bf091e0c6489683fa836710743258045032a0b14163844500de4fa47998985225e2394494894d0a4606cc04693e6830f1e640ca81871fda105c3e288f51f4e3a6474b8799112a226481e9311088a11c4231845f27d2003c81788f106ce0e2c1cb896b201e40ec3eb80bf091e0c620c3c359030e202a2d7d0111d0a3a0c94b9311146a111489793e8877736b46f888d51bed061e47787990f8e1894639889906b223d41dd818705e611c426143bb8c4a0d642de81750af6130c2388010818f2b443ca8fc31fba031c7ff877311de0d641ef83491132202c50d8359142639fc74088070fc21f6c7f983bb1eea0cdc6678cbd11b6332a1ddc3590b5e058c1dd84a1097d0d261ac877314261f2c1a488091eaa10ec46840c78f2a2b4406c8fc31fba105c1f488df018e400c3ba84350906122c22281f303ca11ac3fb93eb13f63fcc1a1849f143e3dd23fbc417008606544a68953225e249c1fc81b3106a191443240c795a21e547e18fdd0086237c06390010fa21dac20b8a5712ae444445987f70ff1295e7e18fdd0086237c063876b082e27ec3fbc32f06863dd441b90010fa2065445984bf091a0fec4c3911105321fdc42985950c8a192c7fd877725f5237e3b58417032a222444a9003106e22cc4278a35069a2504897895314ae4fa41fd93eb13f612347f9832f068649847ba9001143e3fe445c84c711bd23464688c2c818f1e4c0634fc38ef23a261aa843105513a1e05e87d3062d1e5606c8ad11f863fd43ca87790f321f143cc8e891d0e222444a8899203a4c44222845908e2404c58e841b032a20dc80a93e90eda192c88147959fea1e647448e871f8603645688fe100861e5444a8899203a1dbc20e9311088a11642389013032a4fa4897894d084e0a52988c011059201d434647959f863f847fa879901b22b443ca82c90147122405187ca8f2b1e647448e87088a118c22c83a5202640543ca87fd20391e563b88195082e010c325883727d226144c3912f11ca0a644a690f90a46214c14a854d0fea) (ReplayFast.packedGroup 6 0x2f7a06bc1a51e8d01a66a980691d02359a042c7970f8d01a65ef8085165a01a40f08261147a350c6b583471c5e17ec36c870304ae09546ae84ff0212038c4ee90ff243d02165ef806903c2098451e8d43043e35ac45083470bf649c46ae90f51ac2161c385826103c24f6c52492250db235946ad82550a7214f408489d50bb101a65ef8a9f153630c46f88d671aa633bc6a18069165a49c41328d5d0dfa35ac45088d91ad245f48618a49244a17ec31086d71aca356c6b091cd0c6e14f406d851d10221fd45194069986233bc6a18df11ace1ac45ef80690bf61c8436a87031ad6357407186010c163a146b08d5b26ce3362034cbdf1aa633bc61889411be2359c358821900d2021466c8f4b1aba1bf407182391a3624d46b090cb104e091408492110bed02165ef82190ce2038c74e406982822f7c6a98cef1a8630c44a08df11ace08640348367021e137c1e286710a02250c4a380df01c2038c1e7899d13b2247c65d8d5d26a2188c30c8d5b1ac204ec29e807f1f6a4bdc1ac8355068a1b2c35f8fb91f563ecc24c830d12a101a65ef8d5319de350c61889411be2359c10c88b7153e2a6c04280df01c2038c06b8d5d0c4618646ad8d610a7a04449cb8d87126a250c4a3899d13b2177497b87d50d961afc24d849912a20c540ca896912de23ac4d2807f03b6130403440859aa633bc6a18c31128237c46b388f91ad62f7c10c8a9f15361bfc450921f126a24e4865899b272e47544a482450aca126c6b080c10fb2042c336867303b20c5430c861d12d235746ad88eb0a3e021247cccef11f13a268a5823899df33bc6b54671987e43343384cef9d2230c46a98df11ace1ac46774d1b8432038c30091e899df2f7c37f8b2d115208646778d61040235740718239126a432c61f8d1b1d123362677cb2d19de17ec3008e9d8e421c0c6ae4cef99de2cb408888a917be086443b91cd0f7a47ac4088cd913ba14f488e8d5b1d33427c6ae4e9191522f7c6188d531be2359c10c82651ad623646b488770f7a0d1c91285fb0c42356c6b092c50a7a47aa744c82711893a1626f8313243d3a0646d8d6a9be335ac6dcc8db1aa5351642a885711c130fe26a8c3e9a372f7c10c84c509ea09140878cd89a0b23546b64cef91b235a266bc12725a51cb60e9872c99a7236c6b34ccb8eee226a641c7410f26219c44d4c738df225046d94a5594aa24e262ec3cf185b45746b54c298b664962611c5e9105d2e563c19304911b21dc44690c297131d8c9c44b4186061f1a586cb0d20860b647b14b0d85020b7c7b14aeb8b0e42542ec4ad18e0a149c2e0468989fe04cc46486e50dd217e4344825c94af2924105848687130f0c1c44a5380e20e8416148d79b82235c6e14a358c5e19743184a1f89a2132c6a24a1384fe09f425a4a0990da077426d869f02220884124d249049127ce68583c516a127769ca8cd893732b7446c8ad8936f309c61c83eb186121264248c28819b033409c4849909231b44268c5c909321244258c5e93433de40a18f2a9283132c99b49138e2a417a46fc33b2091219696f8dc71b72213468d483b8ede4d62415c68d0fc64b2a404c6a1227911a629e870b0d4218dc0d686f908d207dc422892b126227bc4e3886b223e1e9444d46bd83ae480c0d5892b125a27bc1e786c90d7a08da3fec7c70f8a21ec66947958d2e08640d886528e7b0c4c308472d810e1a5c84e914e85f30be451347238a7a18140888a528d6b08648ad86110cda4da449a46118df244622dec25f22b116e635b887703c21c5c1308e2f0da61b5c36c868d239a446c12a456b84c20d1a2b3c24f257912e617892b88427084c102868c89070bd4744445b86aa3d72007d30308c6003a1ffc1e104c241121fac7030e450ee602581cc874b14f45ca438b914242621a4c70f13ae277447f894b2745064e30c938e822b11dc28240db8996161c37e82190e1e248c3688901126a252c4d089d5047225446c385650936474c01e80db032604544db88f312d90c96357887711350a863cf917081f70ffc25a40f58542200c1b280f501f600c20f2c2571ed209720cfc51113e5061e43b88c681ff1cb439c83b9052903661d087990fe1031e31f86410dbe1b84960408d818e2c3404680871681031e5758b8881471ddc29b40238b32155c290401595a203643ca8fc30022005401180c7030e028c07f8799112a22640f2841d20563a840cf41e59cfa0c920cfc459262103fe051841501fe442c7f140ff882a061c3cc841d0916120c0f284591d1a40ac3ba819f0f91028e1a480ff01464ae207fc349030e23d43cc845908c63a347f18fa301fe0e94021876b204640842cc838b058e00840378f2d0aae052c29088e521ca25544ef89fb27d606841979007242a40a21c5c38b072e116a1a4c18711ea1e6444a889911be0e4c1c58397118e0fd41a4931108b23f8c7d1845ba00e40a419c92b286933a8474e8e9111660d221fac47119de4c42063c023002a3fdc21180c6870715b42984349917234e2063c0c7112a400c7e18fdd083a400c4598d34868f1ac4394419f8d6a15ac34640c79f863f7473f8e810f9615341a390030692031c7fd8777217a1f1422d819f0e9a0ca21a4c32f06723fcc21184a509710d1e3e5877522da10a441d87c50f2e1a9c43240c78ed6010c6828d10804700547e180231fee))) (q (q (ReplayFast.packedGroup 6 0x2f7c0c98d5d01c6035c001806916ee0a442d28d650d2e481491045a581ae19d46b483458d5e1c0442d82a58866259a148c6af00d22ddc5ef81a5035a3594380885b12cd09060d581fda28a08ca0c9cd5303260d146b4419381ae427c6ad81fd1aca1a941008d610a7a2cb40348b7701121c0c0c98d5317be08d468a81ab03ea24b41e78d6b119e45746b687d91a8508d6350885b01b625940d2851b116107f6596806916ee035c84f8d5b01121a840018bdf0df206b44f293808327035c0018b2d00d22ddc5ef8c3104ce196c5248d6482af238c4d9852481b7216c9cc40d79be2359a001cbdf00d22ddc59680db1862074c10c80d70006055c6b386f321b2280450190cb079e09040a1823882af2cb40348b77000602246ad807b01ae036c61888451d322f7c10c806916ee038c0c98d65035a1a5c51481570a3624d428b93831ac1064e5ef80e30dfa08640348b7703a63d24243851b034a46f47a3894312760a9412089cf1ac204242d185852149000e06b8bdf01b630c410c806916ee074c4228b2d032635940018d5d0dfa038c0fe8f49090e146c0d291bd1e8e250c4e1892d12760a9412081f7139e358408486a10b4616946ad8585214507f65ef80031aba1bf406b80db186201a45bb81d30522359a001cb2d01b630c406b81931aca01a45bb81d3108a2f7c32e8d5b0d42000c0fb81a5090e07f46b389492459000e59680db1862035c0c98d65108a19745ef821900d22ddc0e9892b141e432c50291f9048243646b08109021e359c860861919b2121c2a491930005064e5ef821900d22ddc0e986f9035a1a5c0fb892b125a283c86583cf0f6628148fc81571e8e44ac86c8d6101aa357428d8d670b161c0c30c85c281af2f7c06d8c31043201a45bb81d3108a2cb406b81931aca06b434b81f7125624b486583cf0482051c0ab4193965a21142fd85f7220a359a06bcbdf043201a45bb81d3011205440a58d5b0482250c1e781571aca17dc32e8d671aba035c24341578df206b411a40db9aa6036c6b28845165a35ac4238d6919a61abc36584de81b7036c084884517be01a45bb8b2d0326359c0ab81330bee43645028a0b1aa62524507892113ba07f40ac80e31ab917de307860d0bed055e0348b771ace21145ef8b2d1ac24e3451a90d9140a283c49981a502ae357432e867082af01a45bb8bdf21b2282c4908a03139a28040ff80e30b0e147c9928ae502ae146c29d8d5b00f61a9c2bd493380d22ddc5ef938d21b2281450789491406273450081ff1ac221140fe8d5d0a3e2b9428d8d5b0d4e198a0fec84500d22ddc32e870503f9064e4228f49090e069428d87010d4a036c0848bdf165a064c119893b054a247c6b081331aa627740ac85fb0e41064e4228487034a2f7c0348b77165a038c6ae865d1ab602248a2884517be121c0d28d6b0dfe08dc3668d53165a21142438bdf01c6357432e8d5b034a036c596806916ee022408481f5125624c40ff891f032604cc6b084698c0a46320c9cb2d19b2223c9a840db908a036c0c98468916324cc0fa46759aa60d1646c8d6a83272cb40c98d431e92121c0d2851b0e021a941a28939054a283c6b0806916ee1c8430e8671a37e356a1a2cbdf090e06946164193890e06947a4851b0e022f7c0348b77165a2a745508227068a08cc36080e31aba19740c98d5b1ac21a8404486050a7a157c4e089c313921c6447e867103ee465433a84c509ee13cc6b68cd9102a22ea1a2c2271aa63d2428d87010c7a1c5c5968a9d154224ec4e782a51ac2064c6ae8345111f17ec882434597be038c37e85a30b0a1bac45483451ad916960348b770a7615046ad86a1111d064e380863d2682064c79190c10f3642e2152c93b139e24e44a4806916ee2f7c28f8d5d0cba356c35080890c0a0a9228fc6fd01c642b2234c0db17be01a45bb8b2d1aca18dc37c81ad08d21b543818d6b1aba211c0718d69046624d449c893b09da273c5038d5b214a358438586010b0e16944588923043e350c28f87d990ee469228fc7031aba1b545ef806916ee06b40718233127213b45038d5b214a358430087d91ad911a606d8d651aa62114596851f08d235a247cc7a526c911a635787210bf62f7c0348b77035a1b2c6b688f91ab602248a481f527b2350c4988d5d123e18646b0846903a246542798cd902264d4247cc6af0e4217ec5ef806916ee06b484f861d1aba358407185870faa350c11987d980d22ddc5ef8935127207fc5078a5903a219cc8ca90dd09e6205466c47d58e1a1be431b821f229a228c90d46cb80d22ddc5ef8877234a226c6a191490112021c6ad87c11919147e6b288471ad5036e28f8d65165a359c09d80db1a862f7c0348b770de61a7438d8a05141e09bc82281d114b1036e5ef806916ee06b4379869d0e36036c50141fd9ab602244e281fc8a3f147c6a9467183a219fc5ef806916ee25944b3851b034a07dc8de80890bef357432e8d5a8a3f359c596813b17be01a45bb86f30d3a1c6c5028a0f1292280c1e7826f0a3e350c113825909ee341228fc84517be01a45bb821f12a244a40d28d5d0cba1c149728d5a80d301a46b683451aa513a686591ee89bf233c6b6413b8276183c6ad434784ca0d1a260c94b0c6e1b421a2c8cf1ad50c36087810a83b3216c330413b8c1a4e348538d5c821713a412240db98ba) (ReplayFast.packedGroup 6 0xbdc3c78427000e0cec7b981010f4a1da43e9832f02ea01241ee836707e63e7c08180fd0b2a09c40c8820d1f79064603380bf0562144413a819f0a4220d44d9910f11c6434415f8191032a4094194c44506510e368f08f9e85ef109c003833b1ee604041978033007601147928fbd02ea03f410682708203001c213810100760bdc1c683011e490e3617a82f7866a3f84173c2fb1e5504060038335084e04043c7838d05ea109c080878f05cd0b8e50d8fe88203001c19a842705c6040417b838d9fc20b947fa42f785ea109c171810105cf0ba47ee42e3859a06a43b480070676109c19790d1071a286450e89b5120a14842ca82e705ee01840498141087a0b8c0818f72887b040c7ba42e7859a001c19a84271fc23fd44ee82e702824a6c795438d859a10f217bc2f71e4e0b8c79242f785d60bdc7ee41a98ed249f2080c2cd02020af4003833b066a109c19781a9071a0bdc7b98f9f07e701240ba91e0871b0cbc7f08f791f42013454e4101859a1da4003833b0fa60cd413a8427065e0c2c1bf8381032e06a43d68a19136a14842ca8599020227747bc8177202d040617b8f731f3e01240ba810083530cbc7928f2b1e163c54029838c832f1da42888063087a285c50c8a1d221e1cfc47189b5120a4a4431c80231712148c04a809303ae0fcc43785970d2e06a40ac8919123e07fc0cb85db0d8a144c33b443d8ed21eb215ec78f0ab21da493e89fe800f14b48048769087a109c7ef87ed065e10c451482bd05f60bd417e8f291392403454f89c5000e2a8215ed01108621da42a682a721b60aa400b801b00ae01347bb87410e8a1de47e08f290b3e403432583711366443c89782bd202216ec16c8ff30592111422c92b1200d16ee642865d190d001e50c8fc100a6001a1b8c04506e114b62138fdf00b60cbc3c29136887b109c7ef843d05ea14b2003c9b5000d14b621e84271fbe0cbc296900d08620be2296c4271fbe0cbc296843780ae10dc153452d948a3ca42138fdf065e438480485591f8214b47bb859f272226cc88790e3003610c493382a920221d1432585bb057b106c803840f088a11647f980630f1e0b6415e45bb9a46348438289208a5b014c871443d884e3f7c3f6832f1392271402990e3065e109c7ef87ed13922714029843f20221d9c5228f290a5a43ac21e87790f0a40348048ae5000f00ec2ac8523171219142ca81cd0052001a296c32f084e3f7c3f689c9138a014c5228f291f822a7c80490fd26ee16ec218852c953f0cbc2138fdf0fda27244e28053087e40443b38a9f15cb239450e8aa095a31de48ff4aa1859a0b9417e8ff3201a1e3c2ac87ac953f00dc19784271fbe1fb44e489c500a610fc808876706e2156417e900c948b109c7ef82fb14892a760af91e0948b0cbc02690e2946f10c47ae4427865e0cfc19c8343200a3ddc2138f29146705d4505c30107cd281602480b101f90bb61768a36884f0cbc3f6833f067228cc5228a0509d6282c20e93e7129a44bc2138423200e292c54dc48d097d292e0ca92aa948b0cbc5224a339466291621984c294670b7c168801520190e36061838c94530cbc933878323fe28a417a89c894530bd44e24a0ba0220ce481e4a05a4ba3f023d4c76111161ea2477c30311dd27962cf864b171903964f280e101ca2ff24f2cb4701d22be24eec553200a3de419b8fe1065e10c42614553865e040a21fc43f0aa527264e48341067640124e4d00f0666406a4e2cf791f020cd47bb491b8222086407083c902b2246448d8a4b079e4d524e1c8d91bd920e613188388b9b098c2e6494ba1ae143a4a4c6ad0c3a48448ee494193aa250c8bd49338ee2148c8fb828e8ce319c4503492180b6494a476d1bb0dd2041a458d1bb0dd246a241cc12725291e7e137826b03c24652365c4d111d91a9e37c81ad09960d3a33ac4cb0f3e4712124c1dd10e2139c12445dd8a7a18142ee465b8dc247322ebc9d513ae1ecc4cb85ada15e194226fc58725d504ee27982b681af0efc2874069835a44aa001cd6b027635ac2eb8d531ad6035c6b285ad0dae1c0c6ae865b09be2f7c0348b77035a000c8e6922522fa20446ad8621140e3584338c9e303fe474a32dcbdf00d22ddc06b8d65035a35ac37f800304c6354c61893bb18e64f8426285f71ad9183e26285f790ee468a2d6cd6b0b5a175e6b488d91aa516b600191691ab6035c6b2806916ee2f7c35787250e42098c3138c311aba074c85940d79ad6000c0348b7717be035c3809169220a29246ad862704c61a846a98c31119e23640e982191ada35a443b85ad1ebe34522d6c7010d4a216c7a48ccb21a5169610c8f5e8327069406d413b9b72359a001ca9d15422cb40c985fb000644146b3813b0c1e18349c685f71ab635742c58541270e149c35382890e0a2b4430b857b0b861dec3ed8793148a01ac061875b25d23d6441c8199275d000e6b280d71ad601a45bb869700062f7c37c81ad0ca213b452889ed127e064c2fd8b2d0d8208cc45a80d501c61fb46ae8703213e171c6ad858b0c0a3582148c6f92701064e6a980d717be01a45bb8b2d0326357407186751ad21abc1488d15035608cc49a893912760f3c0ff8a0f139e26a40fa807b0112021c6ad8c8d0f8216b46b085870a3e146c2bf853b264a175c0a488110a1e131445c81871ad90a4633a8d69165a)) (q (ReplayFast.packedGroup 6 0x7b49f14139875e04e2502c85b0cb91e863d091ee939729548ae499f8bfa193204ccab315ba026453089d30e224b34001899f14fa16fc23e8a948c9b1bec31b851d0d2647b44e589e30b4222cc3264a018796143a4cfc099133e29824fac8cf15a5267e4cf89dd95c6276e4678adc933f07847ab40998132267c4e9cacf11b62b724cfc1f308b6267c563846314dd267e35789630e13075c001409983e6274c4ed88db01322a0453a8877133e0744531845b08c629ca04cc9db11b62b3c4e986af0e2202dc4a183cf044207cc00f802f0056009c22d89dd01322b2c3848877152211c40f849dd8d4e29ba4edc1f314fe276c22d8a710d4e2b224edc0b72196280426581d315862b4c34e81f9157e29c435386f30a7e2b248e381a501b62a5a0fcc5ff03f1274e4678a7f119e07cc4e9845b14e21bbc56449d3919e2354569445b8a2a007c01792c708b63d224e4c219126f24dc88949c5878a143a4dac717044e483a0e0c7010381267e38886af25b90bfe17f93ca92c721ec4acc71703da4b72490c69322b51b7637086dd0d19245e4238596903b2d5463581111bed206e40d87331039240e2658d9491f70d541f6483582f6040a40cc3950fe11fb63b0855906e11f4e17d93b88f931f4c8ed46ab828a3c2a0e6c1cd002e1aaa3e2c9d923a503ee4bf8227265a22a493a80fb09851ea627e81ed03ca1ba4332479183ae420a3b3c39d07c5092608882488d93492447f86c923f11cfe0d791128e6b1a8451546ef89b20be235dc4fd25f119de4f789e32669196e30291b48ca318841a34639846e243492145db8df23d922e7c6fd01c608644cf86ba8b771a7c0ee9248857b044c15e45afa1d2462204bc6930a3a17f429e80968b2f0864407402d803a00b4980457da20a3d243bb856d0f8d14fe10c853f04870c4c121452da12e12d211fc6f7047d144e48681f68977262c496446593264212231ca552299116e42d81c483e3009c01781f125b910364a58afc847f1a4c328419f90ee061c90388c282fb067c11f887702fa1ef425f417d833e103411f817d18e232cc65e83c1178a116c65d8c19099e0e3e287838f2111116e43b91a5097d10f61e79128884f138c1bf440d833e08fc101847109750fce88d825c87e31c54953865b26050f8602c853287bb075c57e4391810e452211fc23f19790e360eb910886ff1bfc8e3433b8eea217c3a687c88633021c8ab430ba3ce143a17cc6f91b650bde37e8d1a85cf243489e42e39e7a24348a642bf8432194a15ec08913a62bf20beccbd02fa11ec261423f999e233c668422b91f6143a0fcc6ef0e3506ce1e28815223906a6350853d0d7905f60be8cce833f333c65e817d91b233320bac49d084610320b1c56d1681040667a8d0301fb236c686409198fe31d446d8c7880af16cc89f4015872e4a4a003c17d01f9001602b800706760cd4213832f000a00547be89db21c1005621891ff21b61e148554005802a3f847b98fe7012200147f480fd8b66040a002c091000a282c7924005812201543af87d3071a01ec08480bf00c2052c00240918ebe1f4c0a0817502c605f47928f9f1fd202fc0308005800a3fbc1c285d1212206a408d40059e4a3e7c2ad80fd1fba0ba403080bf1cee39ec73e8e79072e1e7495382c7088a119422c846308be01dc7f18fe503661a34247868f063225a44b689810456240c48a811b0232173c11f81010e6a1e2c1fe89ef000a065449581f9012104063d4819e81fb1e3c16c87ad12c6434200ac7d301fa04047f08f731fd63f9c181877707223fa42618415086a10cc2118ff11f7a00547f1806307ce05040b18f9f017e0dfc1ef82bd1fde1e4c1cd87c51fca222422385ae857b1e442e8811b103206a64d28916820310c415e901524aa3de202bc00706760cd4213832f00ae04040d48431057a3de45689018857b10c417a82f921b63dfa0d4c03b0ed21f4c7f08f731fd60c0c1c88fe90b32155c01189b321ca43dc4ef83e707be05040b183671f3e02fc0d083191fde12341cd8fe5091e25647f1419f89d63fc20cbc275017e018447141918c961da40ca8a3b0fea4f52080c00706760cd4213832f01fb04047f08f7314663c9202bc00706760cd4213832f00ae15342ac855501fa0406218810121b60a9c0268f0a82030bd417340fd9fc23dcc79280fd0602281207ec17502fa3cba02bc00706760cd4213810100ae3f848988f7880af040407e9131000e040407e819106ce1da419d87d30fda0cbc2188a29054e116c7c280571e163dc41b889b3221e27d44ff8f7507260e5c7bd83f11f05064619783de81fb0404003833b084e0cbc7b980fd1fba06447cf819f032e06a41c281b31fde09c622f92a68353065c3d2851b07ba05d40be8fe90afa166467e419783520d9c1c983971fca3fbc0cb859905c5065e3b481970a4106a601d8f2502ea040a0cfc427000e0cec7b980fd1fba1da42ca819f06ce0e4c1cb8fe51fde065c290803b008a3c947de820d22cd065e3e981971365067e2ca8007084e0cbc080833b1ee603f47ee81911f3e02fc3e9819f028205d40be8f251fd200ec5c489b321ca43dc4ef81a11fde4a9c22f84bf0366123418c419f865e04041ee419793ea0fc20c8c163072a0f8207ec00706761f4c19a8275084e1e3c17b80fd1e4a0b640d482bd21a20c2c1c0819681fb) (ReplayFast.packedGroup 6 0x2a521dcc63d0a450a4e325859f1989011631e864308660ee201dca4b1d05001e275884505261a0c33c817d000e00ec468889b060601141f38ed906861f92022c03b000e13ac42282930d0619e4468889b1e820c0c47783df008a16dc76d8293000e00ec36f86811daa17cc1dd85d11c9a05d60b68e82808b1f6c3c991c116822884414403b89d619043708683118605d4767841911820a4c1cd88450cf20f7c16683030602226c7138a75107610cc4a68e67225e2a6a003c2930dc21a0c36986790e4a1c840c180071182433c4614007852619e436987210e4a060c275800711663b644778a6b10160f9c76b83670b2a16c418082e91da6389c75d85590075001e14986790da61c84392818302fa13ac54e8ed90686390408184c3000e165421184331da63b3c0228e66953b19e436987210e4a060c422868311de3b5c44d888b1b8e1c4c70b47e58fca390254ac72503061c82259c435096513ae2758edc8fcb05e474147558c8218f43f2433f84223a0a149cecd05263b7421a84b30eaa3b62149cecd02fa0cf419f8e411db20a4c16682dd059e0b6c76b8ebb1c4e09ec3cc82f32542277c54b845f076d0a4e1498415083a2a3c7334293952a1dbc149894d225e130c21184331d9e399c54dca9b08ad2a662118ece952f190431f877323f92a5631e8047007e3b4c89a8e408b6f060c74140b380921a0433c80b3015a05dc2bc45238a9a15642ad8ed323b23b52063c63f0c8609ec03880c30062014473387990b6e3b643b5876d02723b4c06385230eea192c76e483580c2052404945b786c616dc41a4a9186ca05f202bc63d00aa028c02b854d1daa05540004a8f80a24f12545c1731d0529fe0a1814f1c9a3a0c1cc8ecc8413082474149df809218fc32180c326b51c763168dcd1da9082631e86430412071a2f3c63d0c864d822ccc14b0b32277a19ac335067a0d04199904a866b0cd47c583311f250cd619a833f1f0d178e19e83411d69159e53f8daa89671dec9d544098b3a3bda1ccc409049e05b41cc826707ca2a2c25984730a1112ce12783990ace179c0b6826b0e3a1a0c13386b10d1612cc25085e29517093c0b68399081232e45458509273e1402545c24f073205b4133847307c92a263498cb0950b319446d8c6c94e7384c389c8cf1c2110260b6824f04ce1024127816d0ace1c4c1358a730d621c8436a86d7150a23042f88212950b1a1c45f85f29503086498f45ed8e261a042f686ea94ff270c6f54409849e0e64284816d08e6102253acd331a32236469a45e3917a178c3904a738dc21a0c369816d049e099c13586b10732230465c87208a0f186413544b38a0e1402258c703207d0bae25984b0802b0bac00a49df8046155c87289df034129c65a783c51a0529ae1ac83e294c733fc0878b4a8a6314c48f18cca8273030c0b285e900e204e2003c357000d29764549384807700ec9df49078076241a52ac27b1b910a3e023828e806b00d494c44df8df6137a04bc6f5012d110e35084429267011c49940698d2e01a2011c7690045292e0bf93bc948b0cf49db42478222091a05fc335017d09c61d6827088af106c525417588ae05d23b6c16518510a4634b829086e31db41b84a4185e24aea51dc6f327a11f4e02687d286c30d8493640d181a24c9a519c3a10fe21d2c93d4a2b8a2248624fac6a30ca527be45490be93bb1c2c98649db860a4b5a4eac4d91a7522ae10883068a17142c165807521d11e8637987a08a7f077429f487f915621fa286c50d22810a3e3b8922b051d005603780148ccf0ebc33348cd8ed641f205fc36d017e4ab2419c03f0b3a051c076452f8e0a14ba3acc62d0eb218c23cfc33d02f91d5619f817c8e9f1d3c3aa904d05ae414a3aac2d3059e41ea3a7d06b20ba0b748214689824e4f1a26fc60109bd19de1d4927e8cbf000c1598cac8bb328f4345897c8b47209c344420fa30a00c41078078870f045c26a8244803f007c1c38ab289cb1a5431b870b0a7a19da221c60514810e0634591a4845f21b40eb89ee827f2594221865e81331e7c917402f89ee089c3de868b03c9009e8e989d5139a1bf42c3870b0a3a19c429c822f0b45007e5158a7d1566026455389db003e080c571401f803e00bc0158027027e4ba20f8c219048904fe04c8aa7027e2b6450d89dc827f2a3c013874f059600ac515813f09a22b642ec86af0e2202645618755022e1394280832d1f5e3ecc1598381150a3eec23f883310ee07c2272cac3022e13944678ae315b21d543a788cc89cb2b6451587550e9e23340158027027e2b0c3aa874f106614242728ae88bb328ac2ec8ad901322a8c4fa8ad5146613d42788a8b155629ac54c88770e2a29d484490cb134e421c544847f14ba07c436586a9158928ce2ec809915462b644fa85f715a927d62ec8aab0bb227d2515cab315b2026455389db0fb22b8a514c70304c6430a2eccad90bb20264553410b822e042a4dcc705259d17664dc85d9143721dc3de49b98eaa1d3c2ec88cd915220b48e64747835a44f22ecc5d911aa236c57445d9956e233455c45198a2a14643aa87470c4e3cdc38185d90b85139640a84e51f7519362c3864c8bb303e440345c5852e0c1a1c3c8d915b9026604c89b91565011602284170b890e162fe85870a7a474c2ec838706f60e1482a4a1789fa4eb2505c4fd020e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f9422e405780123b3401183031c4e00e402b817111ea3aec168881d129a443c3f283e480af389c7268061004600247668303000200e4003832f0dc61b7c340868500ae0f9402a8e83103a255448280711da6023c2a686330c6217e41cd825d0a0d023e01c86e30dbe1a043428095051e07cc2ca826d0c5e09741cd85f880e31b7c340856d0eee058c31887930bf1015e00485b71d99015671380091d9a008c181839707c9008e0048ecd1c4e00e476b876505be20744aa8957120a27dc02a80230772022472080351c9a17cc3c3878f00e23aea011ced71c4e00e416f881d12ae27dc3b280231daa015c063402380aa389c01c82df103a255c4fb876500123b34003815102963904726835b1db24f04011407185d2206202bced700aa0504713803905be20744aa89050002015c7268061012a3a0c0f9826e80af00247668ed700aa0504713803905be20744ab89f712aa24144a6910f0eca00043f292290272390453f8ed107ca0ba475d80630f1e45cc04a87af088a111c0f988891532121202ace2700720b7c40e895713ee255448290ef0eca00247668001000e0cbc02a8ed500ae3b6c038809300c2018c7268ebb05d21e7440c40719c4e15341dc8e4100e2165407680bb1c9a05c490b40718a9a16dc31940579c4e00e43b282df103a255c4fb87890be501562ad809300c2018c72680239d760ba440c87870f5900267138039000e0cbc16d881d129a255c4a7910f13ee25d40048ed502aa008c76d837507a23aec1b383791da2290476b87650ab64a32011ce2700123b540aa803905b620744a7897512ae27dc4aa89e1120a001c1978e1b0c6a008c76b855b0c261ec446e83d48047389c0048ed502aa00e416d881d12aa241431e879300462a5c13d801d1d76018c049854d0aae028c76940239c4e002476a803905b620744aa890511ca0ef40008007050218f434086791db20d940118ed30eee015402b85370aba07cc07c826f1d050026713803905b620744a78975077a001c1408009011e3b5c061879300e239340a483bb1d7609ec1bb8a9706c90eee003832f02cb0dcc1e840718012030c2a680010bd201c431840c39c4e0ef4004808f1dae3b6c3c5814907763932004ce2700720b6c40e8955120a0ef40038281106a39340048e4106ca053c04980631d76030c8fd83ba8013389c16d8039103a255448288351c9a00040b28009027248a41ddced71c4e0f3476d4139800e0cbc2d9400985b600e440e8955120a20d4726895713ee1d9400440518f1e1eb2000ce2700720a041dd8ecd05b620744aa8957120a27dc30a80511dae1d9404788350002393418380c30272031e9468eda8187001c19782811c820d948fd92311db5023e003828107721eac1b240019c4e0eec0288ed70eca3b3430a803905b620744ab89f712aa241441a8e4d00020024720814f161201c60b78e8280131eb43c787891d7604e476d400187763b3471382db007220744aa8905106a393402886150d0219e431486230afe1db401c8ecd05b620744aa890521de001c19782810c7a39041b2814f0aa2024c0008b4d1cce00240d680ea80a33b3430a803905b620744aa8905129a443c37186e1011e20d472685e71db60dd475d82f10f3201c416482c708be11649908ed1096a031c31480511c82053c5838b17099a2c12028c03905b620744a6910f0bce3b6c1ba8ebb05e21e644aa8905106a3934038827b0c2a18fc32180c30062014441d8e66818f3b3401c82db103a253488783751d761e641788955120a20d472688e5000e0a044738365018e3a0a2f3c2db007220744aa8905106a393430a88e5000e0cbc3c985e90f1a3aec0318093012a05040a781f31c82179c733883b0f7e1c742d9c5950b660a3c76947bf8c8218f43df87c10ada3b4c1b8885f1db920ee01c82db103a2554472883b0ada3b4c1b8883d1db920ee16d8c9c8f1b0bc4333408f9d9a023c030806300fe393475d878b05e209fe3338eda811f1534766861500720b6c40e895722222554482894d221e001c197808f0282053c0a480891c82393402b8ed30ee209fc76c83cd1db61e4c2f481391d761c742ca872b0ff60aec3e7836710590f3601c82db103a253c4ba894d221e001c19783750a1a3aec76883ab148109fe1b18006811f3b3401c82db103a2554482808f0f163b6c3c983cd11ce2a5c98c827f08f622547678edd08322a4a1e6c615000e0a041b281f30c7a1b4c33c872502f6179c5a68af7035a399a1bbc007065e0bc409c82711c9a3b441bb83cc8f1700e416d881d129e25d44a6910f000e0cbc1ba8ebb05e21e641e8836706f61fc4726437586ea4daa30ac6d30cf21c82309c15505b600e43b2855b106a1eb43d886130126000430a87890f1a1e2c351858703aa23fc4eb85de8777389c1dd82cd06060ba476b8ebb0f1e00e440e895713ee1d942f947ab8c7a15342ac8ed30b624caa2f9c6410c7a1eb43d580130ab2222476e8ed30f02217a1ddce27077617ca40ec007065e41f4146876f0eca105476e87551dad1f961b3839d072a3b6c9418eba8be70f940038397162217cc1ab8e408be71b843418a7f02863b444618e4d073a3b6c45c8cae8a471e4c54b43978dc61b8436f86810d061a1416f82d11dae3aec47a92d9072e0e4c7268edb0bf213ae768825d117220721ddc6d30cf2) (ReplayFast.packedGroup 6 0x10c0038eb680871e749b887f0807303fc3fb831680670ccc05e84151cc610d401f8e750ede0a544a690f70066001c739403786be05f2019d0f7225e0c5c18889950e720da41fb83fb088a0654723823b1cc9008e48480ec800f0dbc947400180023a94011800708620bfa003c0011d4a008c02680071d9a1b7c320863d0c861b4c76b80331da600dc72087d31dba011421882fb1cce1dfc3258ed90b92167c64f8d2705ae106c75d8ecf08b2103a01bc0011d4a10c40008ea500460bec86d403380023a943c2803306ba44e2019c63d00023a9487d80230ade472436f86d30b8e0d7c21891008047001c76680011d4a1b7c320863d0da6389c218803303e600e476b803705c2008c1af8e411db2053c0218ed3239243ec58e85c708fe18949068b51164e2d344258edc8087167c483403980023a942188e27000e3b3436f863d0da61de402a82fd00163b7486d8a27163a4c1c00b8e4106be3b4c2e48e671db2167c3258c9f1a4e0b5420d8ebb1d9e116425c403380023a942188e27000e3b3436f863d0da600e43bc805505fa002c76e90db144e2c7498380331c820cbc1af8ed30b92399c0a78ed90b3e192c4f290f91a4e26f40d5890f01e100e60008ea50862389c0038ecd1dae0b840118e41029e00dc197835f1db21d7c01c8ed30ab24e442cf88e5144a287439587ac8073000475286df0c7a190c36991c921f6016c2e381cb0c4a399c5768b27035e2d3201bced70046000475284311c4e1a0433c91011da615fc2ac803909664bcc76e80371ccd00e67698e41000e3b3436f86d31db217241a08cbe806f389c0008ea5086244047698559000e3b34170863d0c961fb464d8cc113660b948878d9b1d760efc4ff4023800e3b3471382e100023a94218805306ba0ee486d8a8f055e10fc88082e51cce1d7476e8ed31d761fb43c7938b0f5900560b392fc80170bf415640098c7a190c9bc400780023a941aa80011d4a001c1f6800105ea3a92003c0011d4a3b7400382f5000210dc752400780023a940038ed70ef2120a003ce6700023a9417a90e11da6192c0038e27006e18f434086850cf21e942ac857f198200240f98215001639040298361054e3b6420a842503223b3a005c63d19821b7c36980d50016372c2e1818307cd002e0748bf680131a0433c80070f4a15fc7138ed30ab21b7c31e86d3011a3a0c0bc81831c823b542e1859b1b95001e0008ea5146e00041aa8ea4800300040258e6680033a0c01c8e4d0086008c76b8001000e0c040bf80091d760b4c3c78067103a2534887840305750026000817f06021b7c34080151db617e472686e30dc21a0c34283e507264b6427540078002084401c8e4d00123b7402180231dae001c1408ecd00160b740248173103a2534887803b1d760bbc714403b8f1e4ed201cc0091dba010c0118ed70002001c140803900763a0c10880511d9a0b7440e895713ee002c02489df015e09ec2a680471d75014600082110502001c01c806b00463b5c1978301016a02cc2a68e4107ca0e741ca8edb1d760b4c918403b8002002476e806b008618f402791d70a9a00ec0118ed70eca000476682dd103a255c02b89f71d764a34177827e807305a40af800b89660d92004c001001600240b38e828013002c003832f0086008c76b8765083a0a544aa88e50002002401c8ed306e2155476a81811d0500e600080070dc61b7c31f8643009e015c75d827b00de4b6c8c0400980160024000400b800e0cbc02180231dae1d9420e8295129a443c000800b1da6014475d8057060200e202bc0231dae1e3c1698001009e255c4fb894d221e001c140863d1d9a4ed472680570a6e153402340578e921df44ef83648073008c76b878f05a600e47268067276a0aec2018ecc80730004027803880a3000402782ef00de0cfc05640478eca0b4c028400b800e0cbc02180231dae1d9420e829512aa23944a98927129a443c00086410c7a190c32590f906e22d342a68047059a0c041778ecd1d761e3c9da8e4d00ae02bc0248e4101c606d4005819522e60ca4767405780020bbc1808023050222ac74140478b2a18f402b8b4c80470004003832f0c7a0c147ad8ed3008e1dc4011804b1cce015476e864b169a107414a895511ca24a487c83710b2a153402bc0b5016207cc0db80e3244e390202ac4350ea9012e000804b041100e619f92fc80470004011863d1eb63b4c7418281000e00040228e671c820504023832f030205fc0b38ed506ca39342cd84b301763b7407690ed21f1008e5458000801305fc74140018002023c02a4001811e015c76a8e2700e239340a580610d021b7c2fa80091d9a008c1818001007220745858b0f12aa180c98a408f80ae3b5471380711c9a052c0308039011e153404a8edf1039025601186790d02015c047857b0eee001c0048ecd07ae1b7c03885f50606389c37086410c7a1a0c1688ebb0f32290490e82c71186005c417910d10021faa047c00700123b341eb80571daa389c0388e4d0296018434086df0bea008c01c832f0dc21a0c0478ed30aae3acc1688ebb14820bb44618773105e3b642cc8eda811f008c0048ecd06061f2c44a8edd0ede01c47268e27007218f43bb80a305da2d0402c8ebb0f26399c1688edb083a20fa038c0091d9a05d4713802300123b3447a8ebb05a200e440e894d221e)) (q (ReplayFast.packedGroup 6 0x3b2c75e8e4b1d8e02ec0a28d11129a25544a78911225e43bc482897508ae03b441985950b3e3b0c76080630032013c1968e2506ce0e9c16d806122863afc265811880c718f489f85331d8a15342b782dd106a389202fc79d074620c40109289058d00ee2188007000200ec02b879f1d45015e3ce83a3242a172c0109348807710c40218007000209f406a86df0c7a1b4c01d82cf05aa0b5c7588e21086a148c7ad8eb90bc6015c75a403b8fce09f401d80d50dbe190431f863d0da610d43cf8eb91d621e4c291875b0bc63ad43bb80578b920a4c756403b882a108c21a803b1c92393c72e833d051a06544a6912f197a115c9f4848d098e497c1d38e50807700d43c793b512b6253c8788a451d523ae40ca84570076123475583a724bd015617282708077111c16b803b21e64fa2025c34b02f90126738859f1cd9011e9a782950ede3c02021c03f007a398a003c423000d00d63b287611d7100562cd8408800f001c00a8e69007a0ccc05e80d508623aa401c895512ae43bc4fb8035124a03bc0758e4f0b2a05040a9814f1dc638ac2f480490c5a47ec2a685771d7a011c7724035866600f405e803912aa43bc31e86810cf200d40218ee302a603b42ca859d1dce4dec995801d009e148c2c04043806a0ccc21880d5008601243be903e80930c241de8a9080870ccc18483bd01aa16c45484035866610c4754803d082a3b843b88295129a25544728905006a10d477540358a223a2c01e863d0c9643e4071859b169a3b8c0c0816f1c56393c16d8197034e00d2003c043002a00f42118333017a3ba4003896921be00e620a8431086a3aa401c8eea8087005419980bd082a39a47398007084a10a44b48e631cea437c75340398ede0a52019c3af0085005619980bd082a00cc246848f007200fc00a8e6b086a39d43b78295129a255c88790f7122227dc0038e730092399416783690f9a1f248ed8e470e660ec415c82bb088a018c02a4049817a09c41d6879d08be0bbc02182cb0a02387c723805f047a053c1b68118802b00e401f8333017a09d420a8195002a001c4b4896d21be2604146829505ba0b3c39787310ede0fe4479844500be10d478084b91d9500560ca80390066123c2468333082a1b843418065002a3bc47648435059e3c1c22887cd129a396c89793e9088a3a6c1278056802b123c2468071082a0124199841508a2253487b910f086a00547658ef31d3e39741b491db049e0ec43998501088a0ae200ac03f066602f420a845112ae27dc4a6912f21ee065413a93e9088a012c1b487c923b61cec39988e300c602347288e8f1dde38b410880131dda0c14291801d0029023602a83b11cb2387404680131cad023631e83051eb6148c729864b150d01562808055049e396470e80131cae0c14541852280ab1b4c33c8725012211ec67b404b9d7e392c0258e7e8093065401f833305ba0b3c7628ebf1c9601541d88ecb0ede0a544a6912f27d211140244071807e0ccc20a863d00e20b3416e82db059e3b1471280551eb63b2c76088370ede192c14a894d12a643dc1a680bf10a23b1c444926880e305141b68333082a0a8c2284065832a00e401f8033091e0ccc05e841504f601c477884351de61dbc14a894d129e43dc897897527d21114032836d017e0c547778523011a3bb2038c195007200fc0198333082a1b7c03883ad012a11440478955120a43bc1d68333017a09d431e845f04e2010c177806b1c3a005c02f814f11e6024c07685110a9a16542998e52812b0b34138408f86da04243ce803f066602f413a8451129a43dc89783150f9e1cec39c88e307f220b402f84450a8d01c60ca803f091a0ccc05e8275082a117c21a8f070ede0a544a6894f21ee25d474d80711cb60db418a873b11c6017c25c8eff011b0b740a28333061e0f42038c3ab095d01ae3ce83ad05950196728823b1de101262578e7e807310c401c8033091e125424b848d066602f420a8e631d5610d422f8eb9106e0124281806506de0db475b823b1c9101965208eb1116e117c0288eb7254e11ec4458d0a80a31f5c003878912de269440b40499d56117c0ca803d1c320ac419980bd0c6a0d9c1d683ab1d6e39243eb8007028a25a44b6896f130243bc48a89a507f2249411880490a0a08f408c811d00be01942e984b9137e3ac44cc87892762205a024c6e1264500e6019848f091a0ccc05e86e10d0610c47518e631d560da421a81951d7201240288eb7000e25b448a8e790072015e460850480a320dc0ca803d06d2123c7558e19092a125c2468333017a105431a805112d225b44c090ef122a0fe42268e79007214041d88e49028a019c08d892501da0464118931d23dd00e611e824f00723922028c03d06d20ccc05e8275255a476c75a873b0e6601444ad8a1900ae3ac429187730f262a341d88e4900ce4ed447182cd05aa26cc3e38e210a9a15cc1b88eac80af0b5c0094051807a02f413a89f900ce39e4724804b876212ba024c369066602f420a844508da11c49f488f112be25ac956800723b63ad475b873324d20ae4022c2d71d6100e60a28067023100ce19980bd008a00cc2188ea31cc60da421a83111d7225a44c0845680670ccc05e8415050200fc01c8195006501162188333017a1054019803d032a00e40228969086a260422b8eb8808b0c444ca83671c92) (ReplayFast.packedGroup 6 0x32b46e18e1508f6013e4698712808f233c6054045808a00d6218800700020cbc2f18047000e000421885e30fc200ec19e8eb71cc60cbc00a827d0c8218fc3408683006a013c3ad87a31466015c724837b18f5013e19e8431000e000401d8015065e178c01a804f1d5a398c31e877b1d72192c6514057809e3ab475b87e104fa1b84320863f0c7a1a0c1cf88c91d56015c3ad877b1d72192c45c8ca480af1f843a08806809f1f8475b827d0dc61b8436f86410c7e1a0434186850efa1d6c3d18a330bf239241bd804f05820e7c4648eab04ba015c2e88eaf0b62203202bcc8b1942139c609404f9466392431e89fd18ee4dec2e885b11d5d00d619e84311d62001c00085e30fc2398c1978043002a00ec20a804f1d5211b421a8eb9006a4d7c0ca8277065e3ab4325805f130a115c2468057064d017e472892901ba149202bcead0a223adc97f80b90196392402b8ea32516019c4b040579d5a18f475886e30dc21a0434186850cf20bbc1cf8e210afe2324755825d0ab2299c9bf8c4e809f190432184a508da104a024ce711e0a192c77b4015802a0124022c007000200e61a8817c802b012400a82d5059e00ec31e84311cc6011475b8e211d6a3d6c75687690b3e00e451190e521f210d475c4049809210c42f14049865e0054003800108620114023c773224d005621880151cca00f401d8ec9059a001c00084150c7a3a8c19e82dd05b63b147128f5b1d821dc414a8957222200e476387e1008e16544204047882a3a8c732803d0ee20a544aa88e50c7a148487c854d1d96225419d40398fa2167c3fd4015859a00ec0038001082a18f4024803d0862011c06c879900ae178c01c82db009e0bcc7ad844500be27ec00a89551cb63be487780bb028a167c076405f882a3bdc21184350ee23b9c8b78f04802b18f47ad84150ed627ec3e8895722221fec2cf80151dea11bc2bb91651d25013e20a8e391c6e10d43b589fb0fa238ec4ab911111661fe201cc79900ae178c16680d9007a105431e8eb71c9205141bd804f144a25544bd89851d6a1f441e980611d5a3d6c211843500723ae40ca845727d21234263844500be0e7c233406180c21da43fd405784fa190431f8056809f051405d803d04fa190431f90ef11ca013c756806121f203b475c85e30ef61f843ad40618b2a167c75a87e106a20a2a027c91521de0dec0a280bb04fa190431f863d1eb61ddc710875b00c21f8408d85e30ba203b475785950705011e2188049059a00ec0038001082a0194023832f067a178c1e38a331d6e3ac47248423086a3aa475c8035032a20dc03193e9130a261c47289e1053201c4756877d009d018e41b86810dbe17e47248e191d6e01bc16686e30dc21a0c3428445253e0b241cf874111923aac12e806308ae26144c388e513c20a640278ead00e30dc432587a710a1013e31e804f0a6e4dec2a6856f0b2a068475740638892112c31a863d09b6124424984dd18c2316432386490ba617544f84047886201940378049007a0b3401d8007000209f420a86e30c8218fc342804725420b241b383a1073e111412e80630eb61d740388eb71c923aac05d8145084610d42378ea91d7206549f48985130e44bc48a89a512e60f4c73c826703023abc2e8811d09b2206a038c41505ba0a544a68423086a44bc77292b11e01018e2188065059a011c950800700020c8c18f84be808f10c40328049007a0b3401d800700021b8431e868300e2011c75b84351d72018c160845f08e22324755837917822f2c5e98bc9179e12dc266884719d1018e37186e10d061a14529929f1c920d9c1cf8145124a2324755825d21de018c4bd831b14ce0f4a023c03d059a105416e8423086a3b940238f01032a25344aa912f21de4fa4492844514a6395a038c43100ca012401e82cd0076001c00084150dc61b84341868500e20b7474a8423086a084477280471e02065441b894d12a61dbc897834d08ae4fa4246844514a64a7c244839f11122324776825d10a2299c26e81ad170d01c63a58065059a3adc73c821100e20b0422f8eab06f202340658a33096e0cb2046ceab0d061b844648eb70dc61b7c34086850bf2392412e826703023abc65985d1096e1b0c60e407184221b8c34286d314a64a7c244839f04ba099c13481812315019603282dd05b638ca032ce2105c23ac2031cbc3178e139c5d5405f9d560b6c7164049882a001c0008431059a09f4320863f0c7a010c731833d05ba0b6c7378e1f01b21e647ad8e471cda02ec0a28771052a255487780ed0092015e3f091148077001c00084310076398c02b82cd059e0b6c7328e1f0f3a0e8c9504057800e000421880430076398c19e80631c8e1054146894f12ea01947328057096e017a031c00700c6000201dc007000200ec031d275096e19da022c2cf008900ee2188043000e000431e803b065e018c13980711c92108c75480bb028a019c1a881951d6a023416a82d71c423ac47ad8ead0a22167c527408d86e6051405d911700ce09cc88788e30e6e4ed2038c32f082a0b3c146894d12a6255c4a7912f069a44444ba806506a212dc21184351cb2393c72e876b032a20dc9f484471ca20e9c41880191166214c3ff884f0c9616542ce888b1ca6395489f8e5680cb05140b2406380760cbc2188043000e00041a884b70fce108c21a805f1d46))) (q (q (ReplayFast.packedGroup 6 0x21dc37c84ff0b46073c46388c30232204436b86e508f621647a0872116d60c942fd83cb0f6a1ddc74491ab004d08ae11585dc86970d2c0d686970fb20dec151800303ae44f42318a0f19ca2ccc4d584cf2726143a1bdc7d9035a1a5c357887709fe0a642d188c71186007c41288210dae1b94390800303ae44f48928463125a211455283cf064a051411987770f6a1dcc06a85c90c590dc659a82e3165d0d0e1a1837086e7452c308434382560e4c1c1820306861a9c17c84d519c90d0e095837b06e60d0a1c1c37b06e60e0c2fb84c511b60e5617c8c6886f70dcc1bd83730bee131417c8c6287270dcc50d82990707000c36581d708c630e21bdcc630d4e362a1b9c26f10ee4694476800303ae118c1a08d8a825704ac1b987d90d5e098c87a93df06de1ca444690c30bf613f436b91cd10220dec5bc802797262e2c5d18b8f1142009a1c0d1cd064a11ec21d924d0f8d0dee86186d7239a204434b81ad06f6453449c8a0f227a000a1bdcd851afe19c46c0437382560dcc1a8837317350dde3a9882c86e721dc8d2837706e60de60eb846306810dde0d6869710ee46946c5914d1272283c89e83738546000a095c12b06e61abc1b7837718a61abc1b78b8f0d4e1b2c17c860f1a790dde357836f0532080c62986af06de2e3c35382f909aa33821b9c37306eb0d0c6314373867a0dc61a88b9a86df189c7a5435fa29625421add14b1e9d04ae1a58b6306960d445cd86af10ee08641ad812b06ce2de45d186b511422dc41af8b930c421c8436b88c306c311c4280435f870e09fe13f894282570d2c1ad82190e1e0d445cd86f90c6e2db414c8b791746000c4509089128609fc4808b930b0a209c095435b9436080c5b6800321124b248658b71134e421c23d8b6a86a3236c5d1434b8d2e0cf41a58351187231a410f915b08e2309a1a8cc39069b0b8c001429989f60a621a5c33d035a1a5c50d8203183e31a400189eb227a309c50789ab210e11ec60a434391b631a21a0c8db1b250cfe413812b0dca473219ec2190df21a5c0d6893680df13fc64086d900dd0cee0718e8886731c2c351918f0c0a14f449581ff0d8e08ba19bc8d918bd0cd618990888667463c263894a86632364702432d8bfe07f2194c1130bb90c9e10f8238813313dc04c406380c646ca191c133247a429218fc26319ad0c6684f8dd0862336dc6ff88d91c010c3e47684fd03da220c311871f020e1aec37483f30db90c0623f8ca285eb07741d242f38c3a1ca2177c62d0e410bb643b8f410fb90bae088853d0c0a47aa174c25f11d90b9610f934a85b343dc51842cf84062342164c1d309aa47ba163c431060d0b0607082328577380446d8db685730e0451e42a791520a52151c4fd053311c40e74295844e1c5c27b91a502f24282068c0d105d504fe87e813e852712ac147c0d10dd50a36358826103c208520aec08921ce057206ec7031e45033603986810dd617b406640b981ba02e45ac428b8daa1b6406942818dea2a2213fc70b262d09de13b82d705aa3c4a13bcf0d05c23e3a13ac2751f620b8478b427585ae0b5478e42739e1e3e3416c8f9684e305f4002c00504e609c480d4273800a403a138c3311fd9068619a81a0819f033c12a41a1834209c41a188de84e33e2419c8f9084db08848b091c4847701341534231877a05540a48f6e83372ef45b58c8f195a4adc65140d981b2066c8dc4209904a22048ef41fd83a61a743d041f39162199c12d41cb839632b20e7c877039b025446141cb994e236c64b41b79c1e07320dac6fd06a506be0d6892f14b1069e45484b483430cd48289073066e3e620cbc0e3127a27448cb91288323287c61984c7187505fe1e58b5082f31a0c2f741758d061f8c4f341739e9242dc2434165a162281a0b1c89b08f64eaa0afc6b30af503f607e8cf4828b007c4169233105104e642e896682571884095411d9732153c34886971739046e7a493410a5218b208cc8a5114e238491b40ff8d4a4902078c9350cda13a2075c1ab0631017e5ca805e81bb06c40d58b7e81b300648c840cb850a11aa063c8d71b7d030e0d5808903f902ee35480ba817f150c10940bb816a215c44d40b9835e2fb205ac7770eea2592059c21f0dfa277449a8f4e8163277449a40af88fe3222056c2850a15025645484bc812745740e7838a812332d410a408f91b62364703408d90ae121a038c8d9176901be0f0826104ad019646d8d4080c745a41334061899613446a3405f963a1e0c4304045835627d2021d3a7101500ee901866b0f2100e64cd89a6806b07b412e401589e6473a009c4cf09a6343a003c035000e000401c80350076011420a80150862010c1468957222227dc030806300261dac370868311821b4c33c847b086a234403287210fa2017c78388b30ffd004e37086831182004a033cdc51b86232c6e0401388f610d403287330fa23bfc0098f0680cb1dac3fc8f531b82233c709406380c2105400a8431008600d4022828d12ae27dc01d8f0302fa12dc0318efd0f12004c21a8f0480c700d420a80150862010c022828d129e25d401d8f030a1a3bbc03183d1029e0c1471b40638dc21a0c460836708da140a030c03b002a1b8434188c100ad017e31e85950b3e3be43bb838280af325c65688cf195d011601d86e10d06230421a8431008a3ad400a8eb91166) (ReplayFast.packedGroup 6 0x10d4211887d156a000c5d091f503ae118c554402b8cfa19fc0574019804209bc07c80210052207c3c9802700321dcc98c90a71009006604c882704de009c002827d1062033c00c802b03a248fc2fd8ba108c6347c6c64005804e001404e409984de0ae2014c793004209bc013809910ea0ae4014882d0fb60014236809c805313fc41080270f2600a43b98ad7028900a6010826f09fe088c04c8131025a2084013879310ea0ae4322811d0df200a41b280d502f22b5c0a28745003e1e4c0a287b901ea373405540998f2600841378027014620b485d87db000a026404e80f989fa07b412d409d8c8a047404e817c8147008413784ff006b096412d86e923e500a619582708043009c01087cb014604a44bc86e7005213f401a4029804200a2051c021004e028c09380f30d761222079c793249a32da051c0270042028c50b848881af03cc4be40ab879e280c38d8e0681471e4c0138021196e1d0c41680658f5200a601384888043009c56b8029004204a40324029803e00a405187730042009c38a86450156035c34188811632260c40088c50e0e09443ef40d78ee61c5446388c10fba093c12986e113060f6c6fe40ab81ee12fa014c0290146049c01080270c8a035c07b93cf0fd21d0c3a588a70f86230446280ab0cfa1a2c3418687049e094445e93430e0d03de27b90a081af4f3434440a38042019650b831d004e01260018ba103ae0412014c2fd003e008401481270246012426284f704a60944032836525b610cc5814049918e4284462868b0dd2095c25f816106c900a601086bb004e191408e831d005201242628065013b0d9406a820e80cb009c0be81a101aa05e41e789a901ae33da024c8c7118a1a2c9f1402989fe0eda010c02715ae02740948793004e008498c8773214e40fa010c0270f26027409480f9103e209c38a864501ee0c743f48831050625e400c80290d72422c05181c7004213f445f83052616062412685e50d1a01240018ba100ca0de44598e0c804300ac00c80210252009c51681d103da000c5d0810586f2118c6c640f9853a0a5c14d82ab0f86187c85392e7020a062207bc09d0252009c322811d063a0e5c1b280f701aa03e4383812f09fa083e0bc8939141e000c3a38ba082f31be4107412f825205e437286e912f2096412e8b6902f604ba0bcc1290e2a230c345868702f2096c373817b0be90e5e04e8129097e0c768d280f389ee1a2c8ca409d8f26027413d827d0eae20b427f8127076502763c9809d0ee61f6c0a284ff105902763c9809d105a42ec45380f308560a5c25f82f189ee089c25a40f3804e1e4c04e882d0e861f0c05588a72176007c32282f106ca03dc07980f9230a443418e8a410866108c8bc92db024629a218ec8c30b0619f4343817b0af50bc63c990bb03ca12fa107c233064e06b45bd41e589ee089c21181a6813b007c3c984ff1042049c0a2908f0ef21ddc017820f07460a0c25f831d013a10cc02e8031230a01e40f28687148d083e17883b2823f047c85a820e8713086417540cf906219dc067412b83422a42057c8c30dd2095a032c69700ca448c407821f1a8d01960d6880f0522087c4f688fd227a0192013c02702560e5c1d7847d07a20f4c43b8095118220440e784c521124b244a38cd512e2043c1c480ae87a7086443b809511820a644138003259234ac17b82eb1a52427c69243d190ee11f404a88c11022073c26283af0c8a0ba435b8c2703620f4460f83c50a1e269c4d481ff079e08cc0718c530402427c62b832918a10f460e784c514360a6461c89b7012631a21e6c8110726209c5608abd0e46427c55d43af8c8a0ba443b847d012a23044088397075e49c41328651244a0f3484492c9128e34a469587c51a490f366138c5318ae31441d6c1b10ce10dde3a6837686b30d640be4393904e007c47042e98d6e21dc38a81e10b720984037856b19024f7c30e86d30db21a3412a856908fa06dc146412b804e0ba41d6812b07250ebe58092c9164d0e4e1c9847d07720eec3ec83ae878f0f2c1e2847f18f50ebe07e88db06820f141d78d34877711f41c143b991b62d4a1a1c4c706850eb61748027169e11f469783ad1a060ee463182190e7a30fa1dcc3ad14e2340c23e8d2f0fb2362c1d7c21f09920dca1d6c47d1a5e0e0c63183aba5920e5a1d0c095020d0e7e264914a870713fc0e742e9804e0ba4095838307270dd41c9839788ee000a1c9c8db259234d21c1c5bd09790d0e2678ce485d3009c0958d2f03620e0c6c586f91c121ad44268c6305d20d0c00143838b7a318c23e8d2f06f74b241a5c20300050d0e1f59081131e2624336866b08c90cee36c8254845725448909086825711f401340ad88fe32a2013c12b06860d2c5768027218e2db4056826716c6430c8be8219021e135438185fb263e038c5c740ad8696009c8638aed0fb20a8c5bc8003043e131c1b98b7106f608ac5c787032186093c12680ac84570a8c00187d916f2131c10f86f9067502b6863800316f2131c1bd8b6d15da1abc43b87150402427c5c98b8b022608ac40888c10dc202b423d8b6d07ca2dac1598fac8457044c263822a86f7000c5b686af08f60f945b583f11ecd009e1a58aed14360a645bc8003043e131c013826716c6430c8b88703128610f45c740278532000c50d8b79098e087c5308a5f0d5e)) (q (ReplayFast.packedGroup 6 0x252c79e407d89a6143a014c1ad1e7a243407c4013802601f45a980291b2604140798ba282530f2c08ec47f195904168a68939141e3cf40018475072232b203ec02901e601f206bc3cb08fe32ba03ec005005201f4467821f174a1a5c8a6915b127234dc5078f3d08e2000a03ec8cf1b2900ce1cf914c805300a4009800500fa00cc70a8b5308fa34d406b93571a1a135c0828c6904321cf418641058362143c4d48c81079e1c0c11980e31bcd035e09d83ab18d1026630c886880670014009802900fa233c041847d1a6e00cc1d58c6a806721340d88adf0df204ec15b91551a1e131400183c50a1e0dcc4d4821b00660f3c4c587b30ae20ad41198421047e19543b58a2a8107233c5aa407d80521abc009800501ae01f45d18b53035a11c469a809918d225fc0848475195a021c1e581f5125a24c41e7891f0466056c07185fb1e96379a03ec8cf0df22e945aa8ae115be06b434b84711a6e21348d8915b13da13b49eb86cf132224fc03e8a51010e020c210823312aa22d407088cc81af004c00280d71c2a2e8c0018b53035a134c4388f3d03ae1b2c495892d141e31a44c98719079e26ac9d880f905621b0428788bb077a4d5c40884f325d903e6160817c81af004c0028003119e2e945aa89eb01ae34da07ac9c51a1d035e5d281ad1e7a24b41e7823301c212dc668407d91fa24fc11b8233043a086c06f88f303aa01f40fb40138026035c079c47d0979035e06b88cf174600a406b88cf0d5e03cc35387d506de31a46f390f50b0e37d2079c01301ae233c6c940d780521abc00980050df20dbc6ca8ba51bd21a9c34b8c6b0c9e4f7c28e8dd88067269c4d489930f6616b2009c01308ee00cc01480130b9a001406b80f30dde2e8a079c029002617340198c6881af2e9c637809908e234e204cc2190d2e0262019c01308ee233c01480130b9a001437c8ba518d606b434b89c8802700a43578711000a18dc009836f000600cc132865127b648943698e151bea375c349853d01ae31a418f847f105e4c0c686865f2791035e438870d0192033e0ee813c806700cc9ef8ba31bce033c6eb40c19bda2e9c0678dda806700cc2698395174500ce5d386cb18dd004e0148005119e000c06080330006004c68786af06de37a437c90f504c64f7c6fb917d1bb2161c2fd80cf174a460c23f847d021232bc69b918d056606c442685d6819f075c85940c1863e00ce63592c90d9634dc23e8ba480530014013ce3511b6233c7054005806612f40608005005201941bd802718cd0306019802714e900ce002846f0065028e21581a0811f023c708405184324224189934a8067000c0138e110052028c067803300a2030401385cf18cd03060138b5080a300a402880271bc901460138191000a1ac445b86f90c6e427c7a5820116a236446338dd50bf63d346f9821f11421c3c84481dd0d261c8c4a0891b249209b44808811079e21ac06088c7047214041b3830b00a2053c8da4033804e2d44708800503c2098464086d904aa04242b585fb00de009c06b80e31b22487c01990fe81af32043818de4819f00a4002802724e2099432893db068e489436c85fb015e319c6c88e111bca37cc3268dd4815f09940f0825502d602ae219828c814700a4001800500ca009c6338027000a019405186f90d62029c4548219211207744a190cb079e269c11c80ab1bca038c591908708f22c4a055d09f04022d446ea8df30d260bac4359248814f13d45a88c67214208640ee84d11022209c6f982f70e46379484f8dd48147001403280270df249c41328651068e48942fd8c671c2237946f98dd50e1e086484485870a3a250c29c89cd115e1682019c005004e00ca04ec803250101961309158809310c41b240298052009c708403388f200cc1e283cb18f900ce59183c1162500a6013808e800b009c5d08005004e191401480330742012449a8939219613b4148809d00ca212204ec029000a025433240998e7e2434308403384060012014c033000a009c101802918cd019635382c919cd01260d686f9229a08dc10c8c3a806700140f684fd1106041c35d86e904ba00cc95a403582fe32aa010c26311d9006627e84b701f500160138485004e2e840028003004e1b2c6334005804e001400182e31b2100160d68697000a009c15c82630032000c5a88d0b227a0f14267894a80330c7407b88a907520062002c021000a009c1678ba106ea00a63538d9080430014013800317421b2c54240058052009c00286bb03da13f444180210cce11ac211848a805f09bc4764029800a13f4441846d039900865058005804e01240108203004e121427b82271152009c002802f03d612241638035005217640b380d6806b001427b82271152009c01781eb09120b1c0f28a130132029c01a90bb1102468a01ac129232a48bc0c08ad9247d006621182f0800b001404a8027020e1212002c027000a006435d80490bb2035c0b6826e8033006400280270042012427e81ed06061f2c1f280f3025248f44bc4021857209bc0b6831c8033019427f800507b209bc00c84ff000a0f64137839d00690016002802104de009c244888309fa07b40f992b4800b0bf4010826f000a176401386bb1b22009c1a68ba0805309bc00cc8c70d16095c37488c4800b008413788ed004200a404c80190cee09bc00280270ee6) (ReplayFast.packedGroup 6 0x20e22d808301cf1c0431e871710ee430c0738095039e2304125824d0fc649bc37540e78e0221dc05d90c30c7a1abc38b885b08f60c942be87510f2e09340cf40df805e00e4002811f01be00ec00a80e708ea11c409788cf0dfe365410f8d3701d632ba073c03b01ce04be4678ba481cf00ec00a88cf01ce3654049cd37000606ac1f584c70125039e37f885b090e06946ca821f22ba24d449c83cf1326283c4d4800303ae131c89e91570a1e2bf4857807b010e0ef41e48dd9056232bc0be87c10b89037e017803b023e020a01dc4ff039e061c42d847b104a15f41924039800a380400280df000a047c01780150072039c01d8b4c81cf00141c180ac8073001401c80df854602b64678e02807300e4002811f169a00bc00a803b8dfe2e5c0018d891a02075c1a1821f078a143c74489ab01c6283c6ef8afd063100e62388005005e2e5c01d8133215200e201dc8cf000a00ec1518e0280771bfc002811f169a00bc00a8b970072427c6ef80e31c0636246f784ff043e228490f8601030e24d440889dc8073001408f8b4d005e00540018d891ba2075c2638afd08f6283c09e8ca2802b037c3808c8101be00ec0568015068a1c0431e86af0e2e039c0f684ef007212a40e640e78e021abc5a98ba301ce4c6c9ab9105040234d46f38dd70bf606ac071815c81cf2e8c5a9935701ce427c0ba887109a634d40d5807d03ce4aa468640e7a6ae000c8828dd71a1a37d40eb85fb0579005638b8227068a066492b847509e621ec0f6937512fe04245a990c50a7604b422d87010c7a1abc0d481e501ce46b48b590b909861bac18d8593096a04bc3a9840500be005491d8365077a44142fd8de715d637d20d4c717044e0d140cc925708ea13cc43d81ed26ea25fc0848b5308b61c0431e86af213e16bc23583e9080a067400a8845220a14bc2fd81a51a6a32b46eb920b083e263448e4199868a2d4c5d187010332000c26981d71a6a379c0d580e3046624d449c83cf03fe283c4d4920303ea2bf428786690292375c999931b1be9066635780030e1a21c484f82011a6a375c0d48df482eb357c66e81b31ac5055e88285fb10b63d2438086af0a4e08046eb8df5011214f411a410d9c1e423a073c7010d5e0bba06fce01015b233c01dc7d9007609845248e0280771f645d2803b015a1f6470a86ff220a17ec38087d901be37a407180e71a6e06ac11989391276263450789cf03ea021c0448dd9263637dc8d384df0a3e2114499842081cf038c2fd87d908e2216c00184871e92469c0eb81a50a3637dc8cd861d125a039a06fcae115be44142fd87010d5e165484f82011bb237dc04486a10a7a08d469b81ab03ea455c495892d12621b3410e821b03fe0f3c4e3918d0466157c2b0810d01be1d8c0ab40e78e6a3762040c6a1220a17ec0d58701275244f435e821d043624b4498886b10e621bc1e789c7017608cc0b980e7108a15c43f987ef0b3e45d4040855e825f1c048d684f308b618f411387d90d5e1c5c24380ff033a066425a832302ea22b485c89e70f2e150c14287a2815b1f645aa403b8fb2380a01cc2270e2e04ba017c1d503d6009c08f8039007602b4017403b80761bcc1dc834111b6087c26393570a1e0d7c4d78e89034a2574071869903a20a246eb403b877600be01d802f04de07cc1a081f711b6071c1a841f78d52236c07e847b26ae0fc41f2865f1fe907ce137887709fe168c1dc8341098e12f442d8a35205a18343038dcf0cba377201cc11f007200ec056c47d012a041c001403b805e000a01cc03b08fa0eec08280391b1e341c69884c707d6143c4d38993089e0acc056403988fa362c45084c71a5e143c01c8a4c807707cc08f81f714e207e46c78b9f043e131c0eb850f134e26a44d58993079e283c894803b15fa378c6988a051ba507e637f8d8b0686087c4508e890a1e038c4d389a91bc2266c1e78a4d12a2064c69741f790ee168c00f84ff11862b3436b80bb023107ce08f8b4e83d700140bf412f90f604ba0eac7d9004d05d60ba88870f361a3208fc11f03d6001470088cf03a907ae1318a48839b21ec354863d0399079e4d389a90e320f3c36088ba83ab047c1318a4903a9079631e93630fbd0756002811f1c06098c87a87d9111a4f7c27f84bd21861b5c21a8380839b11ac23a800e823f047c013403b898e00ea0c0c6091421047e0c0800510ee46940bf84bd03a21aa443b91a51476216c23e847b08e2226c00181cd07e2047c1a888db068203f434e8343195a197c843822b0782269c4d781a5132625744b38663089e07e436b8777002237d4461843b0f8e0934977411f8c7a469451d87171b164c4c10f84c71d12143c06a89a9079e25440d289670cc61b5436b85150a6a1ddc460843b0f8e25e485e852b105a42ec0f38757023d07466f088db1bcd0736354887710b613fc46186d7054906f6264835a83030014514802710ee46940c081bd0979071e78d8d34837b10cc06d4181945205fe15d8dfa82f309ec13e83b28027146c0bf4005800a004c3894005802600147094123824609940f0822521ea007c0bc417f8b0a17020bcccb5006206f414641678d264e920a2c0e3028905960b28d490992337a0b2c4cf098e33aa0a7c60b011649aa0a2c165046504f64d58a00818303046b7412f92fe0336066868c820b11fc98940f9899e)))) (q (q (q (ReplayFast.packedGroup 6 0x29cc44184fb0406230c00a8d91012a04e426581a50109020600380050622001c68580110102001c046408181020044352800718ce0dbc100821909aa27cc7a6830a8103001c6858011000e0204046c1ed14e6220c27e81070d761ba445392d104b902060038de5000e02344f980810123001c5a8408d80221c04352800718ce1c848b493db0bf618846ea8ba11be614f416481170b0e4b82042cde526de319a040c00718ce13540038011111e342c6f28c67021e038c540407d902a0ca2016d179005901662378094807748ec9288364805f161c01d402d83c2097c1128090802b046458d4011811e001e0168477002a0044003802d005e1c0402c885b010a02040758d3700fa06ac5d2408589b2233c5d18d3501a24db2040c29900b2216c0178701174a385469b81d30b4a1a840318dd880fb2e9470a8d0f0dfe13541a7402f88ee31a4017885b00fa309c5b1887b0e02430c04a91050406099c46085fb0c4230e4313881118ae22840598c52805f01f443d87010c7a1abc388802f064a018c05d81cf08ea1184042407d919e31aa02cc87b0d5e121c7a480591492441444d82670c4e44fa024d0b90a5a1d6a016c011000e005401680490006422486589a701022b74046809300fa3852049c1290e024f6c5a9408d8006134410c870103b221dc04a8a5711824f6c56d8d4526ae0a82040c00309a2086438088cf01020a849ed80d716a9020600180df034a121c42a92c70a2a023484490cb134e251c4ec81dd09a2086438081d910ee0254460910527b617ec04085cf079a0f1c28740819022215452d8d4523ea2c845a48117074a290c5a18289168901ae26882a08093024c38081d914fa29e443b81cf012a295c05d93db098a230442a8b01102247d46a28c57183e0f14089850f223a269c62981ff213e1774628402d8022001c00a808100921c040019089128a283c016806b174634d490180d18d42018c6eb406b89a2233c5d2837f1a6d00b60019089128e276422d87010c7a1abc3888877039e025486180bb220a018c46082670c4205ec0c1836f0fba05cc0168d450a02034403581a501be02b60568dd680d74b1c98090fd002e0d940d0806b198e330c6648385196502b68448945141e20240da8b908103004400387010d5e00540248c6900062d8c6138a7714f6430c882806304ce31441b7862118a6315c385853d010101260038345002100be42d848703863d2438086af21860c94882826706de44fa003c011002a0014003847718b61abc5cb802f0532047c10180ad069e11c402440ad899613546714007802a0014003802f18b611f400180ad1436362470085bf1a5902b684490cb134e34048438300800f00443578015000a039c01780f5000e047c07e8049972e06ac696402f815a3802003c435000611ec192802f01ea1abc08f80fd034a21dc10c90891286432c1e789a70472143c06a83bd000e3624097850102661b5c38188c11bbe0e9c0829353009205f2099d0892196269c28783bd023e08644a183cf04720354031872504ce0dbc6ef935302fa04cc44e88a704da210418480488267230421d83a711d21f1c3bc8364825f21dc3578711111a061c46182670f261b5c44e88a726221c84136862102de0c2497a402f8d5e03d450d802f0005047e37686fd0e4a1c848a98dde805f0864844894321960f3c4d3850f005e2d341b78ddf26a6047625b817c820b21dc3578f41096103f61a9834f16e903d626284cb09a217dc69f40e7802a001462d4011804e004407380eb840612f2073c4710023005400880e706ea03ac0138219012a000c46d83b9239a134440882471bea0a84413935681d7009c0738015002200140bf837500062d3c2e781d11c12134404a91cd04321bfc1a98acd159e069415093991a8a29c2073c011000a039c0bf80eb0de60ee400185cf06a6064c0e840eb800613448448b4f08f6432c997914681cf00541ba40df8dfe0d4a030c6a9113500ee2fe918c8023009c00a803b00c2004423b83750432236c00180fd267e0a841e0811c8023004450d84bc812731ac4678c68810706fc29740618076004400a8027039e34bc23b8e09004e21dc26283750432000c2df82a11b161ef4082403b804e0054008806106ea1bcc46d8351039e00ec69a40619c12318c37f8b9b039e34bc01dc4c5238d004623e8027002a00ec0f5847106ea004443b82690de6216c35488db06820d44001889b00c202dc1a981fd1286432c0d285fb079e269c4bb8663064e143c29a80d526b9004610c887704d2216c354847111b60d44001889b08f6286c686933f195a1a74844865f078225143298997034a0044227403b83d6216c00a802706ea11c4001847b09a242244a183cf133a00ec50d8d8b1c121aa443b889b22ba0e2c56681a507d2259c331887d0dae1ddc1c991cc8077422486589a709a24c4c28740398a82057a017c3c51a0100560178005002a09845248e0105d202b200ac005023e00bc00a8039010600ec23884bc807700ec5a98e151b262e8c049800308a634d2049c21f10b6121c0d281571bce1bf48ab847b010e32b201dc45b0076039a041c02f0072001408f80df01d600540418093119e03ac37f80f508e2343c5d28d37078a06f207ac0eb1b29024e46781651b2a2e94049885b090e06948ae83cf135203d2075c45b01cd) (ReplayFast.packedGroup 6 0x236470a402f800a004400383110d2a1be40d8884b131e498c20a81c9014e218c2458485097a130c1668445091a0cbc7e8803f11b216540568263040600ba056c20316ad00fe4d8924b0436087401f80ed1216437c4c092770e5e0ff2053c00511a6029c0568415016a12f2065c011018b001c18840b5800a02d492580e3138623640328c54816b00440028337002200140328330815b029c00284150022001c18886951096492c22080e3138623640508d82814f00144698141000a10540088007014e0c4434a81b11096110446c886318d2364c358826102760ffc1fa81b71fa1029e0028011000e0c440d8884b213626c44f182170d9a07fc46c8415039205044318fd11cea12f4242826712fe042405a80ad08d2427c05340b58e063c8c04a8e14815b080c6fc40a78406376a00cc387022e00644a340a18406121204ec0272509024e45482f080d31be40344091a6720012046c8dd0009001e4448006810b1a8c117408380f62c32040c4cb0e5900460088a4880e700140018c691bae37d443685bb211101ae7b589a102921aaa017c02f174d01260629346808b4e84495402f800a222469c8c6f0122159a012c7010d4a1c4431e819d01fe21fc9a0822903d2012444280ca803327640174011800a004400c8024806b234c0024019800a3d4c008c01104c20994002888903821c04352806315b62d4c63480190cc22174237800310da134484481dd128a265c22a803514ba364c2e78de7213e08046eb8a091be900d668684790cbd0066008826100c631a410c826516a62b6c002888903821c04352863d012a34d48828019000621b403584d12112077401a83ef0b9e0ef49ab83cb128a0fa46c98de7195a265c0428a5d0106115409b9341016a1e0c15880a1060d00662fd888312264b8c461853b0bca13ec6fa8a6323d500460028019000a020400880450282099c38086a5000a2224351806315ba2b6c6c9821f00e6379c37e80e3011a000c24284c7014e3a240d2935702720052046c01100c6364c10f804500e6379c07186fd0282099c0468e890992024c686408d8282099c049935680e700440318d9315b62b74022814104ce0014444807300061214075909f002a375c9ab833280e701140a08267061e4412022c0050102001403980050d4600440318c691b2608642658045057e023469a409183561bf410c8638810323645d1407384c623645a940118022001400cc019004b234c70a40199ea60012008c701000a2224008826700e60a9c00c84f7044e22a4380863d004a3c8c06f810c80e700441338701000a2224153826709ee22a411387110e0218f43758f230b1a01cc06b810d01fe479441680f680e713dc454822714261c0435287110c7a25fc441809d03da0332008c263069601cc008806317461c043528005220a45a456e8c691bce2b6c6eb85fb0c42086426890891bea27d44a38587034a27648c68139022e297468640738022018c5d180630e0200144448a7522d206ac0568c6880c7236400240118d4a0dba002c011000a001c188403583ba2854844401180c6001c0408011149201cc130819104ca36440018c672112432c4d3809114ea143c0038479006902462df8e1080e7004452480910282099c0038063220a17ec38086a5010229cc6c88003043e131c2428ad701ce37948948073127227cc5078ad9002a034442e85291e91039e56b8a730d4a427c10080eb003e00540a089f30a1e26ac50780d197420f746ea401589fe0052053c2e712a1024600380630022292488280811b22000c5a882630c4e2d94633856512860f3c2428de50dfa2544046c1a501a1018e031800714e501ce37e80e3011a143a031c09100c605040088081000e01cc0328007028202044f9800318ce336c1c7407391522924380826700e60a52048c06302820204008800701ea04ec053800280c7018c0088a4904ca0242031c0070022020407d910514921c0407e82a704ce018c633862101ce42244a389d91a1637946f993291ba903f652491050c4e01cc13340fb949203d41328b5081eb13d48508827003e22a452491050e021a9431e871101ea0a9c1338063030605bc0bd817914ba4d8c242813f096e05f414981a081eb2924882862701be099a05dc42d085e121a039c2270e0218f445484f71e46043424280258e221c0431e822711521bac2c6858f09ee284c4da86a501764614018919500e6431401280eb90ba4d0206fc4f3044e1c0445489b5142613cc09d82270e021a9431e87111152035c37580bb0b1e46148e781bb01bd039e040800281bf10048bc40d7a0fe0212059c43301a1021627a840b034d020600280070622004404080070166021205dc1c30a5d02764bf8131025a495c00f822709f207b444188a9265a08244f7937301f602ec1d48405080e027401d81c4810b021400886a50102001c524836f04ce016453940d1886a121a05dc63d051214bc2a581ee810b00440408085000e02ce53980938d4a1c04390883909f207b44418093020e25649ba8095002a217408d40939106168a02cc88309f6016446140858022021452482670e02001c0088b5118ce08646f282f7225237cc49d931b123e37542398035029e32aa046c9a9135e0f3c0cb91af0465021600887010d4a1c849ed8621003e001c5d08ad70022020463387010d4a)) (q (ReplayFast.packedGroup 6 0x2fbc073cb8100d227b449f85db043e35e205dc1d1213e02ec073826714920c445c08bef035a03ac59e8d9f1b5e110c62440eb81d606f448b8b3e81d706b407c8db11b42110c62540e783a22e040e88dc1030e00fc0e880bb097a2fbc6e18059003e039c07c831101d62abc6d68003002a0ce40898cf481f34adc6bc40e7a13e367205dc1d1007e1c0c84f82030176099c5248725062219f43de91a301ce13145f78b8105f2071c62440bb807e22a410181d10e06427c38891a5044e0c7407b867d0d0621ac44086eb02121c8407c85850bf6024c5f780bb06222e0431b8697038e367c6d78d550e1614f48c681d72471071e0ea8f1113da061c47e81c683ab2cfc6d88da10672355a02cc6bb1416295402c41d18326073646c81c8817702ec83f41c9800a30220e3cd9d231e000a0e2c8a30935070e0718d72838317041b185c2837f2cc40028af2837b2bfc0028af0837731040028bb081cb03947c0401384321c3c18885970026228406640138c6e1be40d68013046e0d8c49a8939124613b42c2920900d106e634b81ad0a2645720dbcf2b20320b7c7f041b393aa06ca0dacb85067a312a0d9cc37185d06a60d686ff043e069c8ab81d70112352a0d3c1ad139506860d6926514b1004e0098f64833b32f425b8d78833712b4147419987c6406a009c939127e13b40094153829a054c784415182a23db20cbc8d916bd023e0ac808e832737040028c0680ef1aa442a889a80eb4abc3cc929d00ee01d20c8c877013906363ec803483172f340028cf4830f2bdc0028b3a82ff0134978417b834632d20bcc877239a0e6c46140b981722dba0bac00516b505ce0028da482cb325c0028bbc82bf36f40028c0480eb01d43fe415d8ef243520accadb159a236c55741578b1649e20a7c6b70901046608c8d091a0e2354689408f811e47d20a4c1d11b4905160e58101027f0acc001413d979a4d145f7410f821e302a09ccc0113d62d6a023cbef008e3022099cbc9179e23645e84131981a303c4698bf281fb0dd4623402f805e03f492783c3167500be588802f192d04be3a68c82825b2d3c1dc8b3a82532e044678ba2823710e402f408f93a62aca01ac11b006a023a04cc0990cf60802033cdb71702370c4f58d18809f2cec5aa88cf16a500fe033804f007e29ca053c261014d049e5f78c0711b23022091cbf317e2232c5fa411f980a047660488db17dd046e46b8dbc823333ec67c41058f322264082410f919e2fba086caf7179a0f145f7410591264c4207fcaf717f202245ad40fd8782493a07dcd5119e60acc64a40f98bd221d207ac6d90dae13fc8db88c281db1ab417940a783c2029a073c0e7163e043c08b8b3881cf2bfc62281131835038657a811117d5037e07080df12063712070cc4718d6133461c40df89b213846bc40d7978a2fec3fa8c0881a3001437e86ff1b51033e0028dc0802718dc03480130da103366bb8d7b108e35f2065c00515fe038c62140c585663e32060cd9d0a3a369205ac00501c203a459b40af8fea169a024c63d0091024617b8dae811b36b440a8cf480e706b40a2404583ae21c490180452751018e68c884d1b6d00d646e803480b307b427e88832569001e21193cd012500160468007000a00d646c8e08805f0f1463d4019947e0f841464007800a234c003401183160632003c005019618dc34a80630022001c3878e15003201cc1328651244a37d46eb80590a7a000c43680cf211100660318011000e086400c8072800f018c0398c69002200bc0038a7500534f6c1a386d9015d004603180cb00a2018c6348073006a004413184ff024e1a6a008c02900c6032c0178035002202440108b67185630f4610914d09920f3c4d4850f078211b460b40918052018c06580031b260b8c5d140118052018c00880cb005e2bbc5948b35164a0dc48a684c9079e26a428783c108da2c5201ac02900c60044065800516ae31bc5d38d9704c606b48a6893909da4f7c9098ddb140e270a014c063005e001c01a802904323854039927114ea12dc6f3820302fa000c19a935280e700440318b52803349c41328d0d1bce19449128df50032375a014c063006a00a409d8c68805300bc031803500e60044014806518d101ce8aa846f185500a65ab8c6f15ce34e40149182806b018c065803500a30cf45d1403580c6004401a8c6900662d4a01ac06300222d5c63785cd00c600440658b5718de098c9ef9213018100ce13182b8805306e4091401181961be40028011047a236419e8035006600a41e58ba3195a1ac423980030b9e379c100909f00e500a600288d9005e001c0144033805e001c1018a750006014408e4029805229d42378ba28053001446c8d930cea000a008c0cb000a00d446c803318d2001446c806f0052364c0178011000e29d45d182e32292000c043846d033500a6037800511b200bc003820314ea2e8c00184b7005100ce00288d918d2001446c814126ae001446c86f9012200cc0f08261190215ac36c87030bf6457c12a84c50212143c4d489ad079e247c0ac815b01c601ec6c192d5051900ce048800511b22e8c68680331b2502b61ab817c8123001446c8203000601945d180f91a1900d601f8004805f00440178091018900be01a802e814f0cec640402f805e105405680a7097902b600288d918d1029e0028065007f) (ReplayFast.packedGroup 6 0x1a60718005007a08cc49a893903fe283c27680690a3607d452c807b010e19cc28b9333192102e60d58233234e090449c893b108a021c4c689cf084224cc28f4099988e36dc10c870d000a370c44f800310e2077431b8d9d013236b203ec03f08fa01f205bc043043208e449a90cb0192000a04cc693261101f60948047000a071c023807d0132004c00280b7017212dc65e80e9015d02e600281b305f2311a05bc0051a9a310c27382f8813301f40238013013243d49ef8263149204a405ac0051b6e1a5c31b870d000a000c0608d9d1b5a21c40eb917700d102660948047000a071c03e8047013202bc071804e815f1c240d04099808e00140098da481170a444f6893f035a00144078233043e02d465e84b7038606fa042c0050b2e311a03fc2910b2e06b44f680cb1e7101f6238803e80bf02dc110827e808b03a4057403d8c8a00140d680b8804b161c4cf401f9a32030c6ce40138e06004c9ed807d003e0114002802501e62cf200fc03d008a001401280130d62080400f87030e4217ec640909f1b82311c5578d9d1b5a017c43b91c3114a229c04a89c1011207643d287b71b6e059c64b407d80261c0c9ed8187007a22a4022802500261ac410087031902427c02fc0051b82311c6ce8dad10ee0e2201ec0130e064f6c0c3805f008a009438180130d621c842fd82011902427c0028dc11b8a311c5568ab11b3a36b46bc80df043214f408888a3209e4e5c03e8941128a251c48c8935031626744ec81c5093217748c683091022204c35f858905ca08dc11c8315007a06544b488eb00fe076c47b815b05620ef408a83b480bf1c0c00993db030e004c3588201008a00146d680850222011410c8005004a004c35887030e4217ec84f8dc11b8a367403e818b08ee000c27380c904924e5c4a38693123224d44ec8db7231a11f435f84c3046e08e40d280d5090e4b1c42a85b108fe325c02f808b21924cea03ec07d233e042a042c085008b009400986b10402007c38187210bf64f6c84f8045008e02ec5f88af514ca2fa45f580e110ee02645f1822105d62294453809508ee02240ec8bdd0f4a1edc5f681dd17761a4c045865a8133080c454809917b902ee009870327b62bdc00986b104022ffc02281110176011c01280130d62080400f87030e4217ec84f819314da2fe45f288770442470c1758919114a229c04a920b01121edc5de40bb8e06004c9ed818700261ac41008bff008e0114012870300261ac439085fb213e0444454820303262fe400188770133077417586cd23410116381801319022eca012c01d01320114002870300261ac439085fb04024f6c84f81871b3a36b408880250006080c23784bc81330074042c00500261c0c6408c46808b007484f870300264f6c64086b10402010c10c80050e4217ec0c38dc51b3a36b434f8249000601144e0909308e6325a021c005188d009629e869f0e1e077443686c9145d00760e68bee802700941b786af002600745ae800517050076009801d000a2e0200ec19716b1006e38581fa802700941b786af2426098c31391050026006c188801d0086001443285971891010e5ec933d1769006e0129213002612f41b786af0d1e19f433c82630c4e4414381909f0e22006c021820311521ef48d1939f098a128440886eb1e460212021c311108e026400285970085026637b88470132074c8ce8bdb119e2f5204ccbaf119e2ee200dc311014202ea009c02506de1abc0c9802506de19ec33c921304c6189c8828703213e026400d80252426037425f8627220a03fc1b786af04c61c0c0e68bef0026311a06ec09901fe00941b786af0d1e19f433c921304c6189c8828703213e1c4410188a90f7a468c9cf84c50942204437580858b0a0c4431b88d901ba0be47888e310376311461789e30d8a14f404240dd975a04cc5f58baf17ba2fa408b853d10da0d242ef409981fe00941b786af2426098c31391050622211c04c859711b2048a04cc8d90087232c626401d981a00146e3401b8132162c090881f1046430428c81610c36170c8e880430efa007400d84b7130608b406e40ff8392370a07ccc4b000a2eda05dc131000a06d2044c4350649011692d88b9272d009638180bb0d5e1c941338025008a2e0438186af0e420c3c3ec84bd016602245a68af5167e06fc59581d7034d02263ec84bd0e061abc390830f213e03e40448bef1b8635e400181d70372075207cc4bd1b422fa46b880b30352366a022c00516b601140028af6808b02ec01287030d5e1c843928267061e17ec100909f0fb212f40028bff17f203fc00186a103ae03e457e8859126223e41924025821e070425e870301761abc39282670e4217ec100909f008e00140c38dc51b3a36b46e18d190e1a1a84044853d004a01140014025800a34640d58dad1b3a2abc00f86af0e2221ec27781ed12fe04240f08db70c7a00942d7884508d60fa40fa84bb083d078629e91b11242278c36691f083830704087c10f000a04a45c3410f821e2d7a0e0c0bb008e061c84f86af040207040eac005038f02cc6db41c1835a1a5c31b80051b8a36746d6870d011214f4238800303ae21c44d141bd800a370a07cc01f14da2ffc001801503ae043415e818a81d7075c263840c81771c0c01f81d1017618642c582010e4e441433e82670622469425f81c10a36))) (q (q (ReplayFast.packedGroup 6 0x960028267149200ac0128d4f16fe345c6dd802f884e33c2015c00516c203e46178c2513d6316a010c007003612f400c80130142017c06781730142010c01091050432080c0c38047000644a4316893500e2432c883818a8043001496f8311008e00a200dc0210036001c23e80ce805308640028187007e3672010c007000a071c0038021000a0cf45c040218042006c00380051b82311c131802a8043006c00380050032004c010823d0432099c52480251bbe0c445bf8b4d111a074c89484c50485009611e8267000a00a4012888d098a0be45c04025847a099c0028b3d009e03b40124029800a2df46d382f9098a2232012c005170601cc6cf40218036001c00280190026064c6d28c47030e2e0405987d908e236dc6bc80490005006e4448029005e006c003800500420144328801f068e17ec07f88471b3a36b4022802503390146010801b000e004c07f884700a208640028187018244a4858933080a300bc003801b0032011e3588219000a061c17b91291b5a24d498d89492152150486586d3104e0424489818b03e2138c001402f800e006c0028051108e165c5c0401b9112006c014c0b3062100860098173000d006e0038005005e311c01493df0032008487a8007000a370c5c080031b5a367442381ad10da075c00d402f800e001462380070032004c0238261015601bc05388ed02e600bc0718186805f418c0028479254a0f94001818b192e00bc062404780b2001c0028069197a12dc03280190026011c08386d7263603040734059800e00140348cbd096e019400c8059008f001c4448005008e2e02034c01900260cbc25f810310160c7407b93cd0ece028c0494065800e00140098b7d0116211c6d4405f8032019425e40478c8a001c002801301160334423821f1aae011c59f404f800a024459e4049843e011e0eb81ae803b21b40ee84e4800f00740038019012a004c26184bd0092049c35781cf239a0bb4250849f01fe2f5c40886af17f6011c9ed8651003e1c046008bff17f221348e9930f0501011e09c803b8e2218f48828a490e0218a431081830fc600ec06c917e803b061c0098019000e007425e804700922ecc0c981cf143613140868bef0a1e269c865863b1799012600c8007069612f2023c20300ca1f641538b5d17b230345f0870103ae129c1884007808e01a45248049024e45f43108c09000e013c25b8bef08fa017a027c0690092489400c8127011245f431090c30dae473421d84bf1436013a024cbef00ea01a4003804700320744044847d21861b5c8e6888d22fa1abc524823d0092209c1b040498eb21f040248be718062bec5af8081177d01d65f78013096e035c405801900d201d450d810d033101d600984b701ae202c0818069181205f446c80e480d3001c11e8047003201a413281270d5e21dc04480b300ea11c403b85011186231c36b88a70f26488c39040778e1e302437d833f00ee2fac5ac8be317ba2fb42c388a10442136c260914e80ef0cfc02fcb5b17ca30045ff88a100bd01d600c81270112004c35782ed016621dc0348047040612dc50d80d717de1abc03a853118022fe40c58bc50a3a0efc95f907680eb1c448b487bb0f821b4c03a83df0316000c09e8bbd05664182038c4f5248d01a6003823d04ce11f4093404997ca2ffc3378af6800f001c0938049176600ae8be8621244a0064044887721861b5c460843b0056013e416874308f61f1a024c127000e2ecc00c82b911da00ac086804f0b722fbc5ad8af70092000a027c019011221dc86186d700562234369843b0d5e23b415c850b0f820f940868003031644cc5de402b89fe03d40158724800f001c1318bb280932f940758bf8800f2fbc0938007176600640598089002611c40c3826110ee012436b88c3098a13fc086800316b62f9460080eb0d2e143c5fc89ab0f82283c1c68bbc809309840018b5b0d5e1c8443b8be5009218b45fc85a3021a03aa024ca6f14da1abc390887726361ed43dd87c10aee2ffc4618015177a04f4127818b07ca021c0898f18800f006400387d91765001e25b80190092001c5d74049809201c425b80070031012625b8019000e03e2023c01317f500fe14090b12251007e31483468033011c0028dc50026011c0688005007e01f400c8da51a32007c024847727b60d1c32887010c520262024c005025206ac0248db7220a17ec31081bd113e311c6d6821906fe08dc45c80b080930014042884d0369007e0028da501a2007c02780e308ee02da00fc0051a3204a41338a491b6e01fc4268dc28033011c03e84bd000a00fc0098da51a32007c87a93df04c6173418f808d105e45f45248db7016a04a46e180a708fe0064426817102d6325c0608d9d1b5a025c83c82e11ec1007e023800500fa34640098da5097a034401f804f01c6007c2b580a71902098409d85fb0e02308c6db80490362370c42680c11b3a0a044f489ed139e24fc8cc4049800a187423f93d3011a0f9491a802f1f35007e00980051b4a038c094801f0252004c0028da501c6130c197854d009202bc6db91050bf6187468c80b91b5901260948013000a369407184bd044e130c357871110f613bc4bf847512c607b49ba810900d236dc31e91050e0246b40f292ef218a45ac2fd85750336158c85c889b00ee4b1c024811b034a0d9411983bd21fd) (ReplayFast.packedGroup 6 0x2c74898802b0d6e001c034809d00a204b41b3871510ee4e7c44d815d05fe0ab400080332586010c00682050ae9008e02080bd1d0e167c011404d803a0132037c09d00db17dc015405b9fba3fdc20c900280b3007464c405388323cd2006c189001a061a026cbdd05662f2201ec09d012a47341d89058806f001c1b38069005500d601a905705a23d4201ac2df05a63cfa00dc007011e35d46a8400b90ce01b40bc837680131b8c36f80d3006d000600a863d000247243408679163a0bec02d800b0b02188c3c2864110ce1a0c44d80348003005401e807d04f2014c01e804d0d0219e417f8579009601bc00080110fa6001c00480590422001c008801a80df1b8c36f8643013e05ac069803080b309bc00d403d801200f40ef86790d0215fc36982fd09021c94037403d8cf21a042bf857b0012014c01e800700be022400882fd0eaa02340158091273a016403c807f0b3e0522048c477059d0236003826904de12040b7897f005502263bc808d13b6024203fce3d1c8a106c72140799ce23c1420d8ee680b33bec736841b1dc1006e71f8e971d26167c00d405380a61a0433c8059001615fa02cc6810cf20bfc2bc8177007a154c044403d805e00f200dc63d1c7e3a4c74f8e5f017a006a01ec6df0da6022400885c8806f1a143408643006d00ee04d8058806f01e4018400d806e003403f803d1e3100de01d803680ff01fc118800c811f00746ac40858b7a1ef4961407f8462054a03ec2fb012501c6271853e8043017c01081ab003101a6053809c80cf053c44d4061859a28341068480807b05340a38f0e8077052c05040379ede05540a84029803a2eea008c0b9006e0d6400a804f000e027401a871510ee01a403084b3112e02dc03e802b273e01448d188a9094216ac008870500e226e43ce879b007a00ea008c007013a1c5403084b3005600d443b91a30942005405b88a90b56007424e939f06b200dc05c802900d201f40018897009e3edc09783770c2e01fc01d806708fe083410382110396068c346874f0be249cc008812c80cf007400a806680770c1c01d407f82ae0b2a01dc1cb0076283203ec00700df028c04e40618056001c01a8069013a21dc44d86b700c20054101801d00ce000a034c007013a00d443b804f0ee6225403e87dd011e00ac251849d0876210c034402980520b3400a804f000e027401a802b0e2a21dc04a81cf094213c49cf84810fb61adc0598f410b6a16a405d807b0c7a04ba014c0070052027401a80b3016a19e4359862b10ee1c5400a800700561c1c04a81cf0942461c9cf4029800e02140478013013a072c38a804f00fe00ac037939f0a4600a200dc04121f2192c4de890f01de0016002801a80df0054027806f2346025425080bb8b6a423205cc007013a001c01a8a1b005502de922889705d902d601a86a90167027417680348163007464a4063800e007403140af9cf2397c20b8e8a815739f473084171d1902a68238fd308364102053ca1b0201028e101802a80bf005402f40a184623dbc0a18f94813341d4830837d20e5025e029804d03110046008817c81270cbc11d4091865e289a03bc07702f9023e400817c811b0cbc157408b86aa05f2044c35d02f9021e19782a8810b200c0be402f865e00ba041c32102f90206003815e80a3063404e402d80a200b2008c051002101fe02889e680fb01440cf407b80a228e203bc05125b501d6028813680e701448fa407180a21042037c051163101b6028898280d301443ad403180a200c2032c051041a05ea031d37d1b79017e68c800517ad01662a4812518690146559800514dd013e557800514d9012660880051751011e0418f630cb23cea022d15b01e2184201cc1b700723c941708fea808702a40c2818f0c3e4b0a01fc2c5255e4c0c3a088792756226a01ec06d0d1900ee94f8e22807306dc16e82db1e6100ce30f803880531a0c014402f802a130a015c015097900a633c8162804b09dc139402182ea2e0200ac015003f001c04e4015802a00760028019800e047a00ac01508fa006200dc2bb1b69006600c8007018d0056003801b003236fc23880148037005423888d6802b001c6de8b8101fe1bc434e801d10ee001c08f801501fa0cf44e48db7034a216c354801f01b6259c33184231b4a1b5c3bb887d1186473404784c5065a36b200ac01b000e072c6a981d715660564378801d10ee1c548d28d79034e36dc31e885b0d52007c08291510846036c4b3866310fa369436b87770302230c8e6808f002a36746d68145217a15b42ff824d1ff9007e42d8060803b122400dc01b0032001c23d8dbe803711ec46b40199112004e01a8007800e006400d8095000a004c26184bd04060084019801d039e473450d84c50942127c408802527b6194400f83470e0217ec6238219005236dc0028d191b3a0eb46d640299a9a368c6cc82f519d900960e784c5012a473435782ed01a200ec0158025005200146a78b7f005e345a014c219000a00f419e823716e6480449a4025800a34745c287951b7500760198203000a02849ed8651003e1c044328311188e37046d28d9d000600746d640218032001c00d84bd0406025400987110042222443b81cf239a286c3ec84a1004a010c014863d220a292438086eb0fc6178431680bf105900a60028da51b86011c03180291b6d)) (q (ReplayFast.packedGroup 5 0xb40a08001112a11dc23f8007006a00148988b1d0f06021c47d93b90096005c161800900ae1424012800b0032006c1b481188037001c08c8f4506d60b8483340198a12004400380270232006c04c82b30046416a005c50900320074005907120de111c00d400b85ae0b547a8400988fe11dc00093b9002e0b0c00a8783010e4eac02588fb163a44c444a88910e2a4e7c00482130016025c2f2879b105a1f3c008848d00be001c034800303960acc012801900520db47ea905b20c202f416c8316805309d47d640199e7e415c170905480174e7c2f8808480134e7c0c2930b0109001600f847f000e072c00c8001112200ac9cf8033006a00bc00a81cf0942068c02786b7005a20440148077001201743c08011093e04ac23f8477112a0fc402182050e2a4eac109879b001601cc42a80070bd6207c03d86ed0a36211402f8005036219544f6899100d2000c21082b3007d002e00080150f024eac38a86b7009e20ac32b800a805311dc35b847f07e2000444a81e3007608540148a0d02da060c5348063008d00a600a81cf098a1c54000889108fe017c00380b100b20124014801d043201149cd8245192632448e5854500c50026019802b002a073c25081a3093e11dc35b847f07e200bc0088035009e000444a800700ee04ac004839900990026017802b002a073c24f80330942068c0278077006211dc35b847f07e20004448939f0e2a00d444a80070012034c145859110560814026c1cb0087017c003806900060acc7ee803f9e86105c7ec82df1e4100d601586b7002a013c019802d0002224423b847f02fe029404d820700ea068c032802f002201dc041812b02d2034c14586df0db61b942c884b5105623042844033841a082c00080b908fe2e540a0889508ee1adc00a8007005600bc246801f07e2073c24f816500c202b4034800305663f74008805f050e00d401982df1e4d00ce8368f8f1d0e02f4011896d20d243bc4dd829e800301e401f8043034a01540198001005611dc23f80070416083403e802f0022017c003804d003a03ec0298ff11fda22cc07c8d5700e233e2029c2d100a63cb201fc04300660004015847708fe1adc02f8015000e027400e92871436082c01f805a8087010c0198001005611dc23f805f000e01e403780670f320b1403ec36700d101e623f816480df001c09f806880cf02a4033841d082e4192033cfdb08323f5a02ac02b0fb2007a021c47708fe0054003819100cd01062fb801e806700ac006c49d000e01ba000c001028200bc045802b08ee11fc00380690396000c04e806f00a20acc1e18877273e01541358ff4800300bc045801508fe) (ReplayFast.packedGroup 3 0x7013a004c03680050146020408e801300da13140008003000e008429f80fc800b13dc015400188ee000400a8005001a4f0a002c02b002a0004004847f277205fc47d9131000a001c005826b030e01ac01e81348017001c028400988fe0014004803707c90026017800900222a44015849f008100260178001112a11fc05680090016083401c8164801700bc35b847f000a00240158477030e001c056805f002a007c05580af1436072c0018101001e44ea004c02b000e001413587d90139001601580051436007a002c02b091a1adc00a804f0066))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31344 : (runProg 6 (evenMask 217) (s31344,get4 s31344 0) p31344).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [17] [40, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  intro h16 h56 h64 h78 h92 h94 h96 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31344 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2770,(R Z7317 u16 16),(R u1 Z3 1)⟩,⟨Z593,Z3758,Z593,Z593⟩,⟨Z1286,(R (R (R Z5179 u56 56) u78 78) u120 120),Z1286,Z1286⟩,⟨Z2053,(R (R (R Z5858 u56 56) u120 120) u126 126),Z2053,Z2053⟩⟩,⟨⟨Z150,(R u107 Z3042 107),Z150,Z150⟩,⟨Z883,Z4252,Z883,Z883⟩,⟨(R (R u92 Z1460 92) u96 96),Z5341,(R (R u92 Z1460 92) u96 96),(R (R u92 Z1460 92) u96 96)⟩,⟨(R u107 Z2232 107),(R Z6240 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z296,Z3345,Z296,Z296⟩,⟨(R u92 Z1032 92),(R (R Z4780 u56 56) u120 120),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R Z1619 u96 96),(R (R Z5573 u56 56) u120 120),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u109 Z2356 109),Z6682,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z397,Z3557,Z397,Z397⟩,⟨Z1161,(R (R (R Z5017 u56 56) u96 96) u120 120),Z1161,Z1161⟩,⟨Z1888,(R (R Z5728 u56 56) u120 120),Z1888,Z1888⟩,⟨(R u113 Z2556 113),(R Z6928 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z2828,(R Z7346 u16 16),(R u65 Z24 65)⟩,⟨(R u45 Z634 45),Z3810,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1333 u28 28) u30 30),(R Z5233 u126 126),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨Z2084,Z5970,Z2084,Z2084⟩⟩,⟨⟨Z175,(R u45 Z3115 45),Z175,Z175⟩,⟨Z927,(R (R Z4500 u56 56) u120 120),Z927,Z927⟩,⟨(R u94 Z1495 94),Z5402,(R u94 Z1495 94),(R u94 Z1495 94)⟩,⟨(R u43 Z2251 43),(R Z6288 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z330,Z3399,Z330,Z330⟩,⟨Z1076,(R (R Z4822 u56 56) u120 120),Z1076,Z1076⟩,⟨Z1754,Z5617,Z1754,Z1754⟩,⟨(R Z2482 u128 128),Z6750,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u65 Z449 65),Z3596,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1186,(R (R Z5051 u56 56) u120 120),Z1186,Z1186⟩,⟨Z1964,(R (R Z5759 u96 96) u126 126),Z1964,Z1964⟩,⟨(R u113 Z2617 113),(R Z7056 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u113 Z2937 113),Z7400,(R u1 Z42 1)⟩,⟨(R Z746 u16 16),Z3858,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u94 Z1352 94),(R Z5268 u96 96),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6050,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨(R u1 Z213 1),(R Z3258 u128 128),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z980,(R (R Z4658 u56 56) u120 120),Z980,Z980⟩,⟨(R (R u94 (R Z1570 u78 78) 94) u126 126),Z5475,(R (R u94 (R Z1570 u78 78) 94) u126 126),(R (R u94 (R Z1570 u78 78) 94) u126 126)⟩,⟨(R u45 Z2300 45),Z6374,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z353,Z3460,Z353,Z353⟩,⟨Z1111,Z4870,Z1111,Z1111⟩,⟨(R u107 Z1815 107),Z5658,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2506 113),Z6794,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z501,Z3652,Z501,Z501⟩,⟨Z1206,(R Z5088 u78 78),Z1206,Z1206⟩,⟨Z1990,(R (R (R Z5783 u56 56) u96 96) u120 120),Z1990,Z1990⟩,⟨Z2674,(R Z7175 u16 16),Z2674,Z2674⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z2994 u126 126),Z7508,(R u1 Z89 1)⟩,⟨Z810,(R (R Z4108 u56 56) u120 120),Z810,Z810⟩,⟨(R u92 Z1392 92),Z5302,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨Z2204,(R Z6172 u16 16),Z2204,Z2204⟩⟩,⟨⟨Z261,(R u64 (R Z3289 u56 56) 64),Z261,Z261⟩,⟨Z1008,(R (R Z4719 u56 56) u120 120),Z1008,Z1008⟩,⟨Z1588,Z5534,Z1588,Z1588⟩,⟨(R u109 Z2323 109),Z6506,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z381,Z3505,Z381,Z381⟩,⟨Z1140,(R Z4927 u96 96),Z1140,Z1140⟩,⟨Z1862,(R (R Z5689 u56 56) u120 120),Z1862,Z1862⟩,⟨(R u49 Z2524 49),Z6866,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u107 Z545 107),Z3694,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1250 u120 120),(R Z5135 u78 78),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2025,(R (R Z5828 u56 56) u120 120),Z2025,Z2025⟩,⟨(R u113 Z2714 113),(R Z7295 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z2783 u120 120),(R Z7325 u16 16),(R u1 Z8 1)⟩,⟨Z602,Z3763,Z602,Z602⟩,⟨Z1299,(R (R (R (R Z5188 u56 56) u78 78) u120 120) u126 126),Z1299,Z1299⟩,⟨Z2060,(R (R (R Z5864 u56 56) u120 120) u126 126),Z2060,Z2060⟩⟩,⟨⟨Z159,Z3052,Z159,Z159⟩,⟨Z898,Z4296,Z898,Z898⟩,⟨(R (R u92 Z1464 92) u96 96),(R (R Z5348 u56 56) u120 120),(R (R u92 Z1464 92) u96 96),(R (R u92 Z1464 92) u96 96)⟩,⟨(R u107 Z2239 107),(R Z6248 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z300,Z3372,Z300,Z300⟩,⟨Z1042,Z4790,Z1042,Z1042⟩,⟨(R Z1623 u96 96),Z5580,(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6713,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z402,Z3563,Z402,Z402⟩,⟨Z1173,Z5023,Z1173,Z1173⟩,⟨(R u45 Z1905 45),(R (R Z5739 u56 56) u120 120),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2576 49),Z6934,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z2834 u120 120),(R Z7350 u16 16),(R u65 Z28 65)⟩,⟨(R u109 Z663 109),Z3818,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u92 Z1337 92),Z5244,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2093,Z5984,Z2093,Z2093⟩⟩,⟨⟨Z180,(R u109 Z3147 109),Z180,Z180⟩,⟨Z931,Z4542,Z931,Z931⟩,⟨(R u94 Z1499 94),(R Z5410 u126 126),(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u107 Z2271 107),Z6306,(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨Z335,Z3418,Z335,Z335⟩,⟨Z1091,(R Z4836 u126 126),Z1091,Z1091⟩,⟨Z1771,(R (R Z5628 u56 56) u120 120),Z1771,Z1771⟩,⟨(R Z2486 u128 128),(R Z6766 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z463,Z3615,Z463,Z463⟩,⟨Z1190,(R Z5057 u78 78),Z1190,Z1190⟩,⟨Z1972,(R (R Z5766 u96 96) u126 126),Z1972,Z1972⟩,⟨(R Z2649 u56 56),(R Z7066 u16 16),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2959,Z7411,(R u65 Z62 65)⟩,⟨Z750,Z3866,Z750,Z750⟩,⟨Z1372,(R Z5274 u96 96),Z1372,Z1372⟩,⟨Z2174,Z6110,Z2174,Z2174⟩⟩,⟨⟨(R u65 Z227 65),Z3263,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z986,(R Z4688 u126 126),Z986,Z986⟩,⟨Z1574,(R (R Z5490 u56 56) u120 120),Z1574,Z1574⟩,⟨(R u45 Z2308 45),Z6390,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z359,Z3465,Z359,Z359⟩,⟨Z1125,(R (R Z4885 u56 56) u120 120),Z1125,Z1125⟩,⟨(R u107 Z1828 107),Z5662,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2510 113),Z6801,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z508 u78 78),Z3660,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1215,(R (R Z5105 u78 78) u96 96),Z1215,Z1215⟩,⟨Z1994,(R Z5787 u96 96),Z1994,Z1994⟩,⟨Z2678,(R Z7181 u16 16),Z2678,Z2678⟩⟩⟩,⟨⟨⟨Z113,(R Z2998 u126 126),Z7547,Z113⟩,⟨(R (R Z826 u78 78) u96 96),(R Z4168 u78 78),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1400,(R (R (R Z5308 u56 56) u120 120) u126 126),Z1400,Z1400⟩,⟨(R u43 Z2212 43),Z6190,(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z267,Z3320,Z267,Z267⟩,⟨(R u92 Z1020 92),(R Z4732 u126 126),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1592,(R Z5540 u126 126),Z1592,Z1592⟩,⟨(R u109 Z2327 109),Z6522,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z385,Z3521,Z385,Z385⟩,⟨Z1149,Z4946,Z1149,Z1149⟩,⟨Z1870,(R (R Z5702 u56 56) u120 120),Z1870,Z1870⟩,⟨(R u49 Z2528 49),Z6872,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u107 Z554 107),Z3712,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1254,(R (R Z5148 u78 78) u96 96),Z1254,Z1254⟩,⟨Z2032,(R (R Z5834 u56 56) u120 120),Z2032,Z2032⟩,⟨(R u113 Z2726 113),(R Z7301 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z2787,(R Z7330 u16 16),(R u1 Z14 1)⟩,⟨(R u92 Z608 92),Z3769,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1305,(R Z5198 u96 96),Z1305,Z1305⟩,⟨(R Z2072 u56 56),(R (R (R Z5869 u56 56) u120 120) u126 126),(R Z2072 u56 56),(R Z2072 u56 56)⟩⟩,⟨⟨Z163,(R u92 Z3082 92),Z163,Z163⟩,⟨Z906,Z4448,Z906,Z906⟩,⟨Z1478,(R Z5375 u96 96),Z1478,Z1478⟩,⟨(R u43 Z2243 43),(R Z6264 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z309,Z3382,Z309,Z309⟩,⟨Z1063,(R (R Z4795 u56 56) u120 120),Z1063,Z1063⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5584 u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6725,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z406,Z3570,Z406,Z406⟩,⟨Z1178,(R Z5034 u126 126),Z1178,Z1178⟩,⟨(R u109 Z1931 109),(R (R Z5747 u56 56) u120 120),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2588 49),Z6959,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z2838 u120 120),(R Z7375 u16 16),(R u65 Z34 65)⟩,⟨Z689,Z3825,Z689,Z689⟩,⟨(R u94 (R u92 Z1344 92) 94),(R (R Z5254 u56 56) u120 120),(R u94 (R u92 Z1344 92) 94),(R u94 (R u92 Z1344 92) 94)⟩,⟨(R Z2100 u120 120),Z6008,(R Z2100 u120 120),(R Z2100 u120 120)⟩⟩,⟨⟨Z190,Z3163,Z190,Z190⟩,⟨Z936,(R (R (R Z4575 u56 56) u96 96) u120 120),Z936,Z936⟩,⟨Z1506,Z5418,Z1506,Z1506⟩,⟨(R u107 Z2275 107),Z6330,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z343,Z3436,Z343,Z343⟩,⟨Z1096,(R Z4849 u96 96),Z1096,Z1096⟩,⟨Z1778,(R Z5645 u126 126),Z1778,Z1778⟩,⟨(R u49 Z2493 49),(R Z6774 u16 16),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z478,Z3620,Z478,Z478⟩,⟨Z1194,(R Z5064 u78 78),Z1194,Z1194⟩,⟨Z1981,(R (R Z5772 u96 96) u126 126),Z1981,Z1981⟩,⟨(R Z2653 u56 56),Z7090,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2970,Z7430,(R u65 Z66 65)⟩,⟨Z764,Z3876,Z764,Z764⟩,⟨(R Z1382 u28 28),(R (R Z5281 u56 56) u120 120),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2178,Z6138,Z2178,Z2178⟩⟩,⟨⟨(R u65 Z239 65),(R u64 Z3270 64),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z992,Z4700,Z992,Z992⟩,⟨Z1578,(R (R Z5505 u56 56) u120 120),Z1578,Z1578⟩,⟨(R u45 Z2312 45),Z6418,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z366,Z3491,Z366,Z366⟩,⟨(R u94 Z1130 94),(R (R Z4898 u56 56) u120 120),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z1841,(R Z5667 u96 96),Z1841,Z1841⟩,⟨(R u113 Z2514 113),Z6813,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z512,Z3677,Z512,Z512⟩,⟨(R Z1224 u56 56),(R (R Z5113 u78 78) u126 126),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2006,(R (R Z5803 u56 56) u120 120),Z2006,Z2006⟩,⟨(R u49 Z2682 49),(R Z7186 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u43 Z3018 43),Z7570,(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4184 u78 78) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u92 Z1443 92),(R (R Z5323 u56 56) u120 120),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u43 Z2218 43),Z6218,(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨Z273,Z3324,Z273,Z273⟩,⟨(R u92 Z1024 92),(R Z4751 u78 78),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1611,(R Z5545 u96 96),Z1611,Z1611⟩,⟨(R u45 Z2332 45),Z6618,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z389,Z3540,Z389,Z389⟩,⟨Z1153,(R (R Z4987 u56 56) u120 120),Z1153,Z1153⟩,⟨Z1877,(R Z5708 u96 96),Z1877,Z1877⟩,⟨(R u49 Z2532 49),(R Z6901 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z559,Z3719,Z559,Z559⟩,⟨Z1266,(R (R Z5154 u78 78) u96 96),Z1266,Z1266⟩,⟨Z2041,(R (R Z5843 u56 56) u120 120),Z2041,Z2041⟩,⟨Z2744,(R Z7305 u16 16),Z2744,Z2744⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z2810 u56 56),(R Z7338 u16 16),(R u65 Z20 65)⟩,⟨(R u45 Z622 45),Z3794,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1316,(R (R Z5218 u56 56) u120 120),Z1316,Z1316⟩,⟨Z2077,Z5895,Z2077,Z2077⟩⟩,⟨⟨Z167,(R u92 Z3098 92),Z167,Z167⟩,⟨Z922,Z4496,Z922,Z922⟩,⟨(R Z1489 u30 30),(R (R Z5380 u96 96) u126 126),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u43 Z2247 43),(R Z6280 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z321,Z3392,Z321,Z321⟩,⟨Z1068,Z4800,Z1068,Z1068⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5613 u56 56) u96 96) u120 120),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2435,Z6736,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z434 65),Z3578,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1182,Z5044,Z1182,Z1182⟩,⟨Z1955,(R Z5753 u96 96),Z1955,Z1955⟩,⟨(R u113 Z2605 113),Z6978,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u113 Z2921 113),(R Z7386 u16 16),(R u1 Z38 1)⟩,⟨(R (R Z695 u16 16) u30 30),Z3847,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u92 Z1348 92),(R (R Z5264 u56 56) u120 120),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6018,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩⟩,⟨⟨Z194,(R u64 Z3220 64),Z194,Z194⟩,⟨Z958,(R Z4588 u96 96),Z958,Z958⟩,⟨(R (R u94 (R Z1566 u78 78) 94) u96 96),(R (R Z5439 u56 56) u120 120),(R (R u94 (R Z1566 u78 78) 94) u96 96),(R (R u94 (R Z1566 u78 78) 94) u96 96)⟩,⟨Z2294,Z6342,Z2294,Z2294⟩⟩,⟨⟨Z349,Z3454,Z349,Z349⟩,⟨Z1102,(R Z4861 u96 96),Z1102,Z1102⟩,⟨Z1782,(R Z5652 u126 126),Z1782,Z1782⟩,⟨(R u49 Z2499 49),Z6781,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z488,Z3637,Z488,Z488⟩,⟨Z1199,(R Z5072 u78 78),Z1199,Z1199⟩,⟨Z1986,(R Z5776 u96 96),Z1986,Z1986⟩,⟨Z2664,Z7148,Z2664,Z2664⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2987,Z7504,(R u65 Z70 65)⟩,⟨Z774,Z3890,Z774,Z774⟩,⟨(R u92 Z1388 92),Z5297,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2199,Z6154,Z2199,Z2199⟩⟩,⟨⟨Z255,(R u64 Z3277 64),Z255,Z255⟩,⟨Z999,(R (R Z4712 u56 56) u120 120),Z999,Z999⟩,⟨Z1582,(R (R Z5528 u56 56) u120 120),Z1582,Z1582⟩,⟨(R u109 Z2317 109),Z6434,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z377 u16 16),Z3498,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u94 Z1136 94),(R (R Z4911 u78 78) u96 96),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z1853,(R Z5671 u96 96),Z1853,Z1853⟩,⟨(R u113 Z2518 113),Z6833,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u43 Z525 43),Z3684,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1233,(R Z5124 u78 78),Z1233,Z1233⟩,⟨Z2018,(R (R Z5813 u56 56) u120 120),Z2018,Z2018⟩,⟨(R u49 Z2700 49),Z7210,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩⟩,⟨⟨⟨Z139,(R u107 Z3033 107),Z7670,Z139⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4238 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u92 Z1453 92),Z5335,(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u107 Z2226 107),(R Z6234 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z289,Z3328,Z289,Z289⟩,⟨Z1028,(R Z4765 u78 78),Z1028,Z1028⟩,⟨Z1615,(R (R Z5549 u96 96) u126 126),Z1615,Z1615⟩,⟨(R u45 Z2336 45),Z6642,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z393,Z3548,Z393,Z393⟩,⟨Z1157,(R (R Z5008 u56 56) u120 120),Z1157,Z1157⟩,⟨Z1884,(R (R (R Z5713 u56 56) u96 96) u120 120),Z1884,Z1884⟩,⟨(R u113 Z2552 113),(R Z6920 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z3737,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1278,(R (R (R Z5161 u56 56) u78 78) u120 120),Z1278,Z1278⟩,⟨Z2048,(R Z5852 u126 126),Z2048,Z2048⟩,⟨(R Z2756 u56 56),(R Z7312 u16 16),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2779,(R Z7318 u16 16),(R u1 Z4 1)⟩,⟨(R u92 Z594 92),Z3759,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1287,(R (R Z5181 u78 78) u126 126),Z1287,Z1287⟩,⟨Z2054,(R (R Z5859 u56 56) u120 120),Z2054,Z2054⟩⟩,⟨⟨Z152,(R u107 Z3044 107),Z152,Z152⟩,⟨Z895,Z4258,Z895,Z895⟩,⟨(R (R u92 Z1461 92) u96 96),(R Z5342 u96 96),(R (R u92 Z1461 92) u96 96),(R (R u92 Z1461 92) u96 96)⟩,⟨(R u107 Z2233 107),(R Z6242 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨(R Z297 u78 78),Z3353,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u92 Z1033 92),Z4784,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R Z1620 u96 96),(R (R Z5577 u56 56) u120 120),(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨(R u109 Z2357 109),Z6690,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z399,Z3559,Z399,Z399⟩,⟨Z1162,(R Z5018 u96 96),Z1162,Z1162⟩,⟨Z1889,(R Z5730 u126 126),Z1889,Z1889⟩,⟨(R u113 Z2557 113),(R Z6929 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2830,(R Z7347 u16 16),(R u65 Z25 65)⟩,⟨(R u109 Z657 109),Z3813,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u94 (R u92 Z1334 92) 94),Z5235,(R u94 (R u92 Z1334 92) 94),(R u94 (R u92 Z1334 92) 94)⟩,⟨Z2086,Z5972,Z2086,Z2086⟩⟩,⟨⟨Z176,(R u45 Z3121 45),Z176,Z176⟩,⟨Z928,Z4536,Z928,Z928⟩,⟨(R u94 Z1496 94),(R (R Z5404 u56 56) u120 120),(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R u43 Z2252 43),Z6294,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z331,Z3401,Z331,Z331⟩,⟨Z1083,Z4823,Z1083,Z1083⟩,⟨Z1755,Z5619,Z1755,Z1755⟩,⟨Z2483,Z6758,Z2483,Z2483⟩⟩,⟨⟨Z455,Z3606,Z455,Z455⟩,⟨Z1187,(R (R (R Z5052 u56 56) u120 120) u126 126),Z1187,Z1187⟩,⟨Z1965,(R Z5761 u96 96),Z1965,Z1965⟩,⟨Z2626,(R Z7057 u16 16),Z2626,Z2626⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2942,Z7405,(R u1 Z43 1)⟩,⟨(R Z747 u16 16),Z3859,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1353,(R Z5269 u96 96),Z1353,Z1353⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6058,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3260 u128 128),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z983,(R (R Z4660 u56 56) u120 120),Z983,Z983⟩,⟨(R (R (R u94 (R Z1571 u78 78) 94) u96 96) u126 126),(R (R Z5477 u56 56) u120 120),(R (R (R u94 (R Z1571 u78 78) 94) u96 96) u126 126),(R (R (R u94 (R Z1571 u78 78) 94) u96 96) u126 126)⟩,⟨(R u45 Z2301 45),Z6378,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z354,Z3462,Z354,Z354⟩,⟨Z1114,(R (R Z4872 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u107 Z1818 107),(R (R Z5659 u56 56) u120 120),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2507 113),Z6795,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z505,Z3653,Z505,Z505⟩,⟨Z1207,(R Z5090 u78 78),Z1207,Z1207⟩,⟨Z1991,(R (R (R (R Z5784 u56 56) u96 96) u120 120) u126 126),Z1991,Z1991⟩,⟨(R Z2675 u120 120),(R Z7176 u16 16),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z2995 u126 126),Z7517,(R u1 Z91 1)⟩,⟨Z812,(R Z4124 u78 78),Z812,Z812⟩,⟨(R u92 Z1394 92),(R (R Z5303 u56 56) u120 120),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2205,Z6174,Z2205,Z2205⟩⟩,⟨⟨Z262,Z3317,Z262,Z262⟩,⟨Z1016,(R (R Z4720 u56 56) u120 120),Z1016,Z1016⟩,⟨Z1589,Z5536,Z1589,Z1589⟩,⟨(R u109 Z2324 109),Z6510,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z382,Z3506,Z382,Z382⟩,⟨(R u94 Z1141 94),(R (R Z4933 u56 56) u120 120),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z1864,(R Z5691 u126 126),Z1864,Z1864⟩,⟨(R u49 Z2525 49),Z6869,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u107 Z547 107),Z3707,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1251 u96 96) u120 120),(R (R Z5138 u78 78) u96 96),(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,⟨Z2026,(R Z5830 u126 126),Z2026,Z2026⟩,⟨(R u113 Z2718 113),(R Z7296 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z2784 u120 120) u126 126),(R Z7326 u16 16),(R u1 Z9 1)⟩,⟨(R u92 Z603 92),Z3764,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1301,(R (R (R Z5189 u56 56) u78 78) u120 120),Z1301,Z1301⟩,⟨Z2062,(R (R Z5865 u56 56) u120 120),Z2062,Z2062⟩⟩,⟨⟨Z160,(R u64 Z3063 64),Z160,Z160⟩,⟨Z899,Z4404,Z899,Z899⟩,⟨(R (R u92 Z1465 92) u96 96),Z5356,(R (R u92 Z1465 92) u96 96),(R (R u92 Z1465 92) u96 96)⟩,⟨(R u107 Z2240 107),(R Z6250 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z305,Z3375,Z305,Z305⟩,⟨Z1045,Z4792,Z1045,Z1045⟩,⟨Z1624,(R (R Z5581 u56 56) u120 120),Z1624,Z1624⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6715 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z403,Z3564,Z403,Z403⟩,⟨Z1175,(R (R Z5025 u56 56) u120 120),Z1175,Z1175⟩,⟨(R u109 Z1918 109),(R (R Z5743 u56 56) u120 120),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2577 49),Z6942,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z2835 u120 120),(R Z7351 u16 16),(R u65 Z30 65)⟩,⟨(R u109 Z664 109),Z3820,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u94 Z1338 94),(R Z5245 u126 126),(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨(R Z2096 u120 120),Z5986,(R Z2096 u120 120),(R Z2096 u120 120)⟩⟩,⟨⟨Z186,(R u109 Z3150 109),Z186,Z186⟩,⟨Z932,(R Z4572 u96 96),Z932,Z932⟩,⟨(R u94 Z1500 94),(R (R Z5412 u56 56) u120 120),(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u107 Z2272 107),Z6318,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z336,Z3432,Z336,Z336⟩,⟨Z1093,(R Z4839 u96 96),Z1093,Z1093⟩,⟨Z1772,(R (R Z5634 u56 56) u120 120),Z1772,Z1772⟩,⟨(R u49 Z2490 49),(R Z6767 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z471,Z3616,Z471,Z471⟩,⟨Z1191,(R Z5058 u78 78),Z1191,Z1191⟩,⟨Z1975,(R Z5767 u96 96),Z1975,Z1975⟩,⟨(R Z2650 u56 56),Z7074,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2962,Z7419,(R u65 Z63 65)⟩,⟨Z753,Z3868,Z753,Z753⟩,⟨Z1373,(R (R Z5275 u96 96) u126 126),Z1373,Z1373⟩,⟨Z2175,Z6114,Z2175,Z2175⟩⟩,⟨⟨(R u65 Z232 65),(R u64 Z3265 64),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z988,Z4692,Z988,Z988⟩,⟨Z1575,(R (R Z5499 u56 56) u120 120),Z1575,Z1575⟩,⟨(R u45 Z2309 45),Z6394,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z360,Z3467,Z360,Z360⟩,⟨(R u94 Z1126 94),(R Z4887 u126 126),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z1833,(R Z5663 u96 96),Z1833,Z1833⟩,⟨(R u113 Z2511 113),Z6806,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z509,Z3671,Z509,Z509⟩,⟨Z1218,(R Z5109 u78 78),Z1218,Z1218⟩,⟨Z1995,Z5790,Z1995,Z1995⟩,⟨(R Z2679 u120 120),(R Z7182 u16 16),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2999,Z7552,(R u65 Z115 65)⟩,⟨(R (R Z827 u78 78) u96 96),(R Z4172 u78 78),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1412,(R (R Z5309 u56 56) u120 120),Z1412,Z1412⟩,⟨(R u43 Z2213 43),Z6202,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z268,Z3321,Z268,Z268⟩,⟨Z1021,Z4745,Z1021,Z1021⟩,⟨Z1594,Z5541,Z1594,Z1594⟩,⟨(R u109 Z2328 109),Z6526,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z386,Z3522,Z386,Z386⟩,⟨Z1150,(R (R Z4948 u56 56) u120 120),Z1150,Z1150⟩,⟨Z1873,(R (R (R Z5703 u56 56) u120 120) u126 126),Z1873,Z1873⟩,⟨(R u49 Z2529 49),(R Z6885 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u107 Z556 107),Z3713,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1255,(R (R Z5150 u78 78) u96 96),Z1255,Z1255⟩,⟨Z2034,Z5836,Z2034,Z2034⟩,⟨Z2731,(R Z7302 u16 16),Z2731,Z2731⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2801,(R Z7332 u16 16),(R u1 Z16 1)⟩,⟨(R u92 Z610 92),Z3773,(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1306,Z5201,Z1306,Z1306⟩,⟨(R Z2074 u56 56),(R (R Z5870 u56 56) u120 120),(R Z2074 u56 56),(R Z2074 u56 56)⟩⟩,⟨⟨Z164,(R u92 Z3087 92),Z164,Z164⟩,⟨Z907,(R (R Z4454 u56 56) u120 120),Z907,Z907⟩,⟨Z1479,(R Z5376 u96 96),Z1479,Z1479⟩,⟨(R u43 Z2244 43),(R Z6266 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z310,Z3384,Z310,Z310⟩,⟨Z1064,Z4796,Z1064,Z1064⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5586 u126 126),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6726,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u1 Z408 1),Z3572,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1179,(R (R Z5038 u56 56) u120 120),Z1179,Z1179⟩,⟨Z1939,(R (R (R Z5748 u56 56) u120 120) u126 126),Z1939,Z1939⟩,⟨(R u113 Z2602 113),Z6967,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩⟩,⟨⟨⟨Z35,Z2839,(R Z7379 u16 16),Z35⟩,⟨(R (R Z692 u16 16) u30 30),Z3830,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u94 (R u92 Z1345 92) 94),Z5255,(R u94 (R u92 Z1345 92) 94),(R u94 (R u92 Z1345 92) 94)⟩,⟨(R Z2101 u120 120),Z6010,(R Z2101 u120 120),(R Z2101 u120 120)⟩⟩,⟨⟨Z191,(R u64 Z3169 64),Z191,Z191⟩,⟨Z941,(R (R (R Z4576 u56 56) u96 96) u120 120),Z941,Z941⟩,⟨Z1507,(R (R Z5427 u56 56) u120 120),Z1507,Z1507⟩,⟨(R u107 Z2276 107),Z6332,(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z346,Z3439,Z346,Z346⟩,⟨Z1098,(R (R Z4855 u56 56) u120 120),Z1098,Z1098⟩,⟨Z1779,(R (R Z5647 u56 56) u120 120),Z1779,Z1779⟩,⟨(R u49 Z2495 49),(R Z6775 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z483,Z3632,Z483,Z483⟩,⟨Z1195,(R (R (R Z5069 u56 56) u78 78) u120 120),Z1195,Z1195⟩,⟨Z1982,(R Z5773 u96 96),Z1982,Z1982⟩,⟨(R Z2654 u56 56),Z7099,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2971,Z7474,(R u65 Z67 65)⟩,⟨Z767,Z3880,Z767,Z767⟩,⟨(R Z1383 u28 28),(R (R Z5288 u56 56) u120 120),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2179,Z6142,Z2179,Z2179⟩⟩,⟨⟨Z244,(R u64 Z3271 64),Z244,Z244⟩,⟨Z993,(R Z4704 u126 126),Z993,Z993⟩,⟨Z1579,Z5515,Z1579,Z1579⟩,⟨(R u109 Z2314 109),Z6422,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z369,Z3493,Z369,Z369⟩,⟨Z1131,(R (R (R Z4899 u56 56) u120 120) u126 126),Z1131,Z1131⟩,⟨Z1847,(R (R (R Z5668 u56 56) u96 96) u120 120),Z1847,Z1847⟩,⟨(R u113 Z2515 113),Z6821,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3680,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1225 u56 56),(R Z5114 u78 78),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2012,(R Z5809 u126 126),Z2012,Z2012⟩,⟨(R u49 Z2688 49),Z7188,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u43 Z3019 43),Z7574,(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4232,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u92 Z1447 92),Z5327,(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u43 Z2223 43),Z6222,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z276,Z3325,Z276,Z276⟩,⟨Z1025,(R Z4757 u78 78),Z1025,Z1025⟩,⟨Z1612,(R Z5546 u96 96),Z1612,Z1612⟩,⟨(R u45 Z2333 45),Z6622,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z390,Z3545,Z390,Z390⟩,⟨Z1154,(R Z4992 u96 96),Z1154,Z1154⟩,⟨Z1879,(R Z5709 u96 96),Z1879,Z1879⟩,⟨(R u113 Z2549 113),(R Z6917 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z565,Z3721,Z565,Z565⟩,⟨Z1270,(R (R (R Z5155 u78 78) u96 96) u126 126),Z1270,Z1270⟩,⟨Z2043,(R (R Z5847 u56 56) u120 120),Z2043,Z2043⟩,⟨Z2751,(R Z7307 u16 16),Z2751,Z2751⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2811 u56 56),(R Z7339 u16 16),(R u65 Z21 65)⟩,⟨(R u45 Z625 45),Z3795,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1317,(R Z5225 u96 96),Z1317,Z1317⟩,⟨Z2079,Z5903,Z2079,Z2079⟩⟩,⟨⟨Z172,(R Z3099 u128 128),Z172,Z172⟩,⟨Z923,(R (R Z4497 u56 56) u120 120),Z923,Z923⟩,⟨(R Z1490 u30 30),Z5384,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u43 Z2248 43),(R Z6282 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨Z323,Z3393,Z323,Z323⟩,⟨Z1070,(R Z4803 u96 96),Z1070,Z1070⟩,⟨Z1731,(R Z5614 u96 96),Z1731,Z1731⟩,⟨(R Z2457 u16 16),Z6742,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z437 65),Z3589,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1183,(R (R Z5047 u56 56) u120 120),Z1183,Z1183⟩,⟨Z1956,(R Z5755 u96 96),Z1956,Z1956⟩,⟨(R u113 Z2613 113),Z6979,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u113 Z2928 113),(R Z7392 u16 16),(R u1 Z39 1)⟩,⟨(R (R Z697 u16 16) u30 30),Z3848,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u92 Z1349 92),Z5265,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6022,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3237,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z959,(R (R Z4606 u56 56) u120 120),Z959,Z959⟩,⟨(R (R (R u94 Z1567 94) u96 96) u126 126),(R (R Z5450 u56 56) u120 120),(R (R (R u94 Z1567 94) u96 96) u126 126),(R (R (R u94 Z1567 94) u96 96) u126 126)⟩,⟨(R u45 Z2297 45),Z6350,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z350,Z3455,Z350,Z350⟩,⟨Z1105,(R (R (R Z4864 u56 56) u96 96) u120 120),Z1105,Z1105⟩,⟨Z1784,(R Z5653 u96 96),Z1784,Z1784⟩,⟨(R u49 Z2500 49),Z6787,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z495,Z3639,Z495,Z495⟩,⟨Z1200,(R (R Z5078 u78 78) u96 96),Z1200,Z1200⟩,⟨Z1987,(R (R Z5777 u96 96) u126 126),Z1987,Z1987⟩,⟨Z2668,Z7149,Z2668,Z2668⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2988,Z7505,(R u65 Z71 65)⟩,⟨Z775,(R (R Z4034 u56 56) u120 120),Z775,Z775⟩,⟨(R u92 Z1389 92),(R (R Z5299 u56 56) u120 120),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2201,Z6158,Z2201,Z2201⟩⟩,⟨⟨Z256,(R u64 Z3280 64),Z256,Z256⟩,⟨Z1001,(R (R (R Z4714 u56 56) u120 120) u126 126),Z1001,Z1001⟩,⟨Z1584,Z5529,Z1584,Z1584⟩,⟨(R u109 Z2319 109),Z6438,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z378 u16 16),Z3500,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1137,(R (R (R Z4917 u56 56) u78 78) u120 120),Z1137,Z1137⟩,⟨Z1856,(R (R Z5676 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u113 Z2521 113),Z6834,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u43 Z530 43),Z3686,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1239,(R Z5126 u78 78),Z1239,Z1239⟩,⟨Z2020,(R Z5816 u126 126),Z2020,Z2020⟩,⟨(R u113 Z2708 113),Z7213,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨Z141,(R u107 Z3035 107),Z7673,Z141⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4239 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u92 Z1454 92),(R (R Z5336 u56 56) u120 120),(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R u107 Z2228 107),(R Z6235 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z292,Z3337,Z292,Z292⟩,⟨(R u92 Z1029 92),(R (R Z4766 u78 78) u126 126),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1616,(R Z5550 u96 96),Z1616,Z1616⟩,⟨(R u45 Z2337 45),Z6646,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z394,Z3550,Z394,Z394⟩,⟨Z1158,Z5009,Z1158,Z1158⟩,⟨Z1885,(R Z5714 u96 96),Z1885,Z1885⟩,⟨(R u113 Z2553 113),(R Z6924 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z589 u28 28),Z3739,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1279,(R (R (R Z5168 u56 56) u78 78) u120 120),Z1279,Z1279⟩,⟨Z2049,(R (R Z5853 u56 56) u120 120),Z2049,Z2049⟩,⟨(R Z2757 u56 56),(R Z7313 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z2781 u120 120) u126 126),(R Z7320 u16 16),(R u1 Z5 1)⟩,⟨(R u92 Z597 92),Z3760,(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1292,(R (R (R Z5183 u56 56) u78 78) u120 120),Z1292,Z1292⟩,⟨Z2056,(R Z5862 u126 126),Z2056,Z2056⟩⟩,⟨⟨Z154,(R u107 Z3045 107),Z154,Z154⟩,⟨Z896,Z4272,Z896,Z896⟩,⟨(R (R u92 Z1462 92) u96 96),Z5344,(R (R u92 Z1462 92) u96 96),(R (R u92 Z1462 92) u96 96)⟩,⟨(R u107 Z2234 107),(R Z6244 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨(R Z298 u78 78),Z3357,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u92 Z1035 92),Z4788,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R Z1621 u96 96),Z5578,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u109 Z2360 109),Z6694,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z400,Z3560,Z400,Z400⟩,⟨Z1164,(R (R Z5019 u96 96) u126 126),Z1164,Z1164⟩,⟨Z1890,(R (R Z5734 u56 56) u120 120),Z1890,Z1890⟩,⟨(R u113 Z2558 113),(R Z6930 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2831,(R Z7348 u16 16),(R u65 Z26 65)⟩,⟨(R u109 Z659 109),Z3816,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u92 Z1335 92),(R Z5237 u96 96),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2088,Z5974,Z2088,Z2088⟩⟩,⟨⟨Z178,(R u109 Z3143 109),Z178,Z178⟩,⟨Z929,(R (R Z4538 u56 56) u120 120),Z929,Z929⟩,⟨(R u94 Z1497 94),Z5407,(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u107 Z2269 107),Z6298,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z333,Z3412,Z333,Z333⟩,⟨Z1089,(R Z4824 u126 126),Z1089,Z1089⟩,⟨Z1756,(R (R Z5621 u56 56) u120 120),Z1756,Z1756⟩,⟨(R Z2484 u128 128),(R Z6764 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z459,Z3613,Z459,Z459⟩,⟨Z1188,(R (R Z5053 u56 56) u120 120),Z1188,Z1188⟩,⟨Z1967,(R (R (R Z5764 u56 56) u96 96) u120 120),Z1967,Z1967⟩,⟨Z2628,(R Z7060 u16 16),Z2628,Z2628⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2946,Z7406,(R u1 Z44 1)⟩,⟨(R Z748 u16 16),Z3861,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1360,(R Z5270 u96 96),Z1360,Z1360⟩,⟨Z2155,Z6094,Z2155,Z2155⟩⟩,⟨⟨(R u65 Z225 65),(R Z3261 u128 128),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z984,Z4676,Z984,Z984⟩,⟨Z1572,Z5482,Z1572,Z1572⟩,⟨(R u45 Z2305 45),Z6382,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z356,Z3463,Z356,Z356⟩,⟨(R u94 Z1123 94),(R (R Z4879 u56 56) u120 120),(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨(R u107 Z1819 107),Z5660,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2508 113),Z6798,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z506 u78 78),Z3654,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1209,(R (R (R Z5098 u56 56) u78 78) u120 120),Z1209,Z1209⟩,⟨Z1992,(R (R (R Z5785 u56 56) u96 96) u120 120),Z1992,Z1992⟩,⟨(R Z2676 u120 120),(R Z7177 u16 16),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2996,Z7520,(R u1 Z99 1)⟩,⟨Z821,(R (R Z4150 u78 78) u96 96),Z821,Z821⟩,⟨(R u92 Z1395 92),Z5304,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2206,Z6178,Z2206,Z2206⟩⟩,⟨⟨Z263,Z3318,Z263,Z263⟩,⟨(R u92 Z1017 92),(R Z4724 u126 126),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1590,(R (R Z5538 u56 56) u120 120),Z1590,Z1590⟩,⟨(R u109 Z2325 109),Z6514,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z383,Z3517,Z383,Z383⟩,⟨Z1144,Z4934,Z1144,Z1144⟩,⟨Z1866,(R (R Z5694 u56 56) u120 120),Z1866,Z1866⟩,⟨(R u49 Z2526 49),Z6870,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u107 Z548 107),Z3708,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1252 u96 96) u120 120),(R (R (R Z5144 u56 56) u78 78) u120 120),(R (R Z1252 u96 96) u120 120),(R (R Z1252 u96 96) u120 120)⟩,⟨Z2028,(R (R Z5832 u56 56) u120 120),Z2028,Z2028⟩,⟨(R u113 Z2719 113),(R Z7299 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z2785 u126 126),(R Z7327 u16 16),(R u1 Z11 1)⟩,⟨(R u92 Z605 92),Z3765,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1302,(R (R Z5190 u78 78) u126 126),Z1302,Z1302⟩,⟨Z2064,(R Z5866 u126 126),Z2064,Z2064⟩⟩,⟨⟨Z161,(R Z3076 u28 28),Z161,Z161⟩,⟨Z904,(R (R Z4406 u56 56) u120 120),Z904,Z904⟩,⟨Z1466,(R (R Z5359 u56 56) u120 120),Z1466,Z1466⟩,⟨(R u107 Z2241 107),(R Z6252 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z307,Z3378,Z307,Z307⟩,⟨Z1056,Z4793,Z1056,Z1056⟩,⟨(R u64 Z1634 64),(R (R (R Z5582 u56 56) u120 120) u126 126),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6717,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z404,Z3566,Z404,Z404⟩,⟨Z1176,Z5030,Z1176,Z1176⟩,⟨(R u109 Z1924 109),Z5744,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2578 49),Z6947,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z2836 u120 120),(R Z7371 u16 16),(R u65 Z31 65)⟩,⟨(R Z665 u78 78),Z3821,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u94 Z1339 94),Z5247,(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨(R Z2098 u120 120),Z5998,(R Z2098 u120 120),(R Z2098 u120 120)⟩⟩,⟨⟨Z188,(R u109 Z3151 109),Z188,Z188⟩,⟨Z933,(R (R (R Z4573 u56 56) u96 96) u120 120),Z933,Z933⟩,⟨(R u94 Z1501 94),(R (R (R Z5413 u56 56) u120 120) u126 126),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u107 Z2273 107),Z6322,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z340,Z3433,Z340,Z340⟩,⟨Z1094,(R (R Z4845 u56 56) u120 120),Z1094,Z1094⟩,⟨Z1774,(R (R Z5639 u56 56) u120 120),Z1774,Z1774⟩,⟨(R u49 Z2491 49),(R Z6768 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z472,Z3617,Z472,Z472⟩,⟨Z1192,(R Z5061 u78 78),Z1192,Z1192⟩,⟨Z1976,(R (R (R Z5770 u56 56) u96 96) u120 120),Z1976,Z1976⟩,⟨(R Z2651 u56 56),Z7083,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2965,Z7428,(R u65 Z64 65)⟩,⟨Z756,Z3874,Z756,Z756⟩,⟨Z1374,(R Z5276 u96 96),Z1374,Z1374⟩,⟨Z2176,Z6118,Z2176,Z2176⟩⟩,⟨⟨(R u65 Z233 65),(R u64 Z3267 64),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z989,(R (R Z4694 u56 56) u120 120),Z989,Z989⟩,⟨Z1576,(R (R Z5503 u56 56) u120 120),Z1576,Z1576⟩,⟨(R u45 Z2310 45),Z6402,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z363,Z3488,Z363,Z363⟩,⟨Z1128,(R (R Z4890 u56 56) u120 120),Z1128,Z1128⟩,⟨Z1837,(R Z5664 u96 96),Z1837,Z1837⟩,⟨(R u113 Z2512 113),Z6810,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z510 u78 78),Z3672,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1222,(R (R (R Z5111 u56 56) u78 78) u120 120),Z1222,Z1222⟩,⟨Z1996,(R (R Z5792 u56 56) u120 120),Z1996,Z1996⟩,⟨(R Z2680 u120 120),(R Z7184 u16 16),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u43 Z3009 43),Z7557,(R u65 Z116 65)⟩,⟨(R Z828 u96 96),(R (R (R Z4174 u56 56) u78 78) u120 120),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨(R u92 Z1441 92),(R Z5310 u126 126),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u43 Z2214 43),Z6206,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z270,Z3322,Z270,Z270⟩,⟨Z1022,(R (R Z4747 u56 56) u120 120),Z1022,Z1022⟩,⟨Z1596,(R Z5543 u96 96),Z1596,Z1596⟩,⟨Z2329,Z6610,Z2329,Z2329⟩⟩,⟨⟨Z387,Z3524,Z387,Z387⟩,⟨Z1151,(R (R Z4975 u56 56) u120 120),Z1151,Z1151⟩,⟨Z1875,(R (R Z5704 u56 56) u120 120),Z1875,Z1875⟩,⟨(R u49 Z2530 49),Z6889,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u107 Z557 107),Z3715,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1258,(R (R Z5151 u78 78) u96 96),Z1258,Z1258⟩,⟨Z2035,(R Z5837 u126 126),Z2035,Z2035⟩,⟨Z2734,(R Z7303 u16 16),Z2734,Z2734⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2807,(R Z7336 u16 16),(R u1 Z18 1)⟩,⟨Z613,Z3774,Z613,Z613⟩,⟨Z1307,(R (R Z5204 u56 56) u120 120),Z1307,Z1307⟩,⟨(R Z2075 u56 56),(R (R (R Z5871 u56 56) u120 120) u126 126),(R Z2075 u56 56),(R Z2075 u56 56)⟩⟩,⟨⟨Z165,(R u92 Z3093 92),Z165,Z165⟩,⟨Z908,(R (R Z4456 u56 56) u120 120),Z908,Z908⟩,⟨Z1483,(R Z5377 u96 96),Z1483,Z1483⟩,⟨(R u43 Z2245 43),(R Z6274 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z318,Z3388,Z318,Z318⟩,⟨Z1065,(R Z4797 u126 126),Z1065,Z1065⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5594 u56 56) u120 120),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6732 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u1 Z414 1),Z3574,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1180,Z5042,Z1180,Z1180⟩,⟨Z1943,(R (R Z5749 u56 56) u120 120),Z1943,Z1943⟩,⟨(R u113 Z2603 113),Z6976,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2893,(R Z7381 u16 16),(R u1 Z36 1)⟩,⟨(R Z693 u16 16),Z3842,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u94 (R u92 Z1346 92) 94),Z5257,(R u94 (R u92 Z1346 92) 94),(R u94 (R u92 Z1346 92) 94)⟩,⟨Z2102,Z6012,Z2102,Z2102⟩⟩,⟨⟨Z192,(R Z3183 u30 30),Z192,Z192⟩,⟨Z953,(R Z4580 u96 96),Z953,Z953⟩,⟨Z1518,(R Z5433 u96 96),Z1518,Z1518⟩,⟨(R u107 Z2277 107),Z6334,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z347,Z3451,Z347,Z347⟩,⟨Z1099,(R Z4857 u126 126),Z1099,Z1099⟩,⟨Z1780,(R (R (R Z5648 u56 56) u120 120) u126 126),Z1780,Z1780⟩,⟨(R u49 Z2496 49),(R Z6777 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z484,Z3633,Z484,Z484⟩,⟨Z1196,(R Z5070 u78 78),Z1196,Z1196⟩,⟨Z1983,(R Z5774 u96 96),Z1983,Z1983⟩,⟨Z2662,Z7110,Z2662,Z2662⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2975,Z7489,(R u65 Z68 65)⟩,⟨Z772,Z3881,Z772,Z772⟩,⟨(R Z1385 u28 28),(R Z5290 u126 126),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2180,Z6146,Z2180,Z2180⟩⟩,⟨⟨Z247,(R u64 Z3274 64),Z247,Z247⟩,⟨Z995,Z4708,Z995,Z995⟩,⟨Z1580,(R (R Z5517 u56 56) u120 120),Z1580,Z1580⟩,⟨(R u109 Z2315 109),Z6426,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z372,Z3495,Z372,Z372⟩,⟨(R u94 Z1132 94),(R (R Z4900 u56 56) u120 120),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z1849,(R Z5669 u96 96),Z1849,Z1849⟩,⟨(R u113 Z2516 113),Z6823,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u43 Z521 43),Z3682,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1227 u56 56),(R (R Z5117 u78 78) u96 96),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2015,(R (R Z5811 u56 56) u120 120),Z2015,Z2015⟩,⟨(R u49 Z2693 49),Z7203,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u107 Z3028 107),Z7663,(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4236,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u92 Z1448 92),(R Z5330 u96 96),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u43 Z2224 43),Z6226,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z283,Z3326,Z283,Z283⟩,⟨(R u92 Z1026 92),(R (R Z4758 u78 78) u96 96),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1613,(R (R (R Z5547 u56 56) u96 96) u120 120),Z1613,Z1613⟩,⟨(R u45 Z2334 45),Z6630,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z391,Z3546,Z391,Z391⟩,⟨Z1155,Z4996,Z1155,Z1155⟩,⟨Z1880,(R Z5710 u96 96),Z1880,Z1880⟩,⟨(R u113 Z2550 113),(R Z6918 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z3733,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1275,(R (R Z5156 u78 78) u96 96),Z1275,Z1275⟩,⟨Z2044,(R (R (R Z5848 u56 56) u120 120) u126 126),Z2044,Z2044⟩,⟨Z2754,(R Z7308 u16 16),Z2754,Z2754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2812 u56 56),(R Z7341 u16 16),(R u65 Z22 65)⟩,⟨(R u45 Z627 45),Z3799,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1327,Z5228,Z1327,Z1327⟩,⟨Z2080,Z5958,Z2080,Z2080⟩⟩,⟨⟨Z173,Z3105,Z173,Z173⟩,⟨Z924,(R (R Z4498 u56 56) u120 120),Z924,Z924⟩,⟨(R u94 Z1493 94),(R (R Z5386 u56 56) u120 120),(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u43 Z2249 43),(R Z6284 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z324,Z3394,Z324,Z324⟩,⟨Z1071,Z4805,Z1071,Z1071⟩,⟨Z1742,(R (R Z5615 u96 96) u126 126),Z1742,Z1742⟩,⟨Z2476,Z6743,Z2476,Z2476⟩⟩,⟨⟨(R u65 Z440 65),Z3591,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1184,Z5048,Z1184,Z1184⟩,⟨Z1959,(R (R (R Z5757 u56 56) u96 96) u120 120),Z1959,Z1959⟩,⟨(R u113 Z2614 113),(R Z7037 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u113 Z2930 113),(R Z7393 u16 16),(R u1 Z40 1)⟩,⟨Z724,Z3849,Z724,Z724⟩,⟨(R u94 Z1350 94),(R Z5266 u126 126),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6034,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3250,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z960,(R (R Z4634 u56 56) u120 120),Z960,Z960⟩,⟨(R (R (R u94 (R Z1568 u78 78) 94) u96 96) u126 126),(R (R (R Z5469 u56 56) u96 96) u120 120),(R (R (R u94 (R Z1568 u78 78) 94) u96 96) u126 126),(R (R (R u94 (R Z1568 u78 78) 94) u96 96) u126 126)⟩,⟨(R u45 Z2298 45),Z6358,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z351,Z3456,Z351,Z351⟩,⟨Z1107,(R Z4865 u96 96),Z1107,Z1107⟩,⟨(R u43 Z1789 43),Z5655,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2502 49),Z6788,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z499,Z3641,Z499,Z499⟩,⟨Z1201,(R (R (R Z5084 u56 56) u78 78) u120 120),Z1201,Z1201⟩,⟨Z1988,(R (R (R Z5779 u56 56) u96 96) u120 120),Z1988,Z1988⟩,⟨Z2669,(R Z7173 u16 16),Z2669,Z2669⟩⟩⟩,⟨⟨⟨Z87,Z2992,Z7506,Z87⟩,⟨Z776,Z4104,Z776,Z776⟩,⟨(R u92 Z1390 92),Z5300,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2202,Z6162,Z2202,Z2202⟩⟩,⟨⟨Z257,(R u64 Z3283 64),Z257,Z257⟩,⟨Z1002,(R (R (R Z4716 u56 56) u120 120) u126 126),Z1002,Z1002⟩,⟨Z1585,(R Z5530 u126 126),Z1585,Z1585⟩,⟨(R u109 Z2320 109),Z6442,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R Z379 u16 16),Z3501,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u94 Z1138 94),(R Z4918 u78 78),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z1858,(R (R Z5683 u56 56) u120 120),Z1858,Z1858⟩,⟨Z2522,Z6857,Z2522,Z2522⟩⟩,⟨⟨(R u43 Z531 43),Z3688,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1248 u96 96),(R (R Z5128 u78 78) u96 96),(R Z1248 u96 96),(R Z1248 u96 96)⟩,⟨Z2021,(R (R Z5819 u56 56) u120 120),Z2021,Z2021⟩,⟨(R u113 Z2712 113),(R Z7293 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩⟩,⟨⟨⟨Z146,(R u107 Z3037 107),Z146,Z146⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4240 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u92 Z1455 92),Z5337,(R u92 Z1455 92),(R u92 Z1455 92)⟩,⟨(R u107 Z2229 107),(R Z6236 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨(R Z294 u78 78),Z3339,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u92 Z1030 92),Z4769,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1617,Z5551,Z1617,Z1617⟩,⟨(R u45 Z2338 45),Z6674,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z395,Z3553,Z395,Z395⟩,⟨Z1159,(R Z5013 u96 96),Z1159,Z1159⟩,⟨Z1886,(R (R Z5715 u96 96) u126 126),Z1886,Z1886⟩,⟨(R u113 Z2554 113),(R Z6925 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z3741,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1280,(R Z5169 u78 78),Z1280,Z1280⟩,⟨Z2050,Z5854,Z2050,Z2050⟩,⟨Z2759,(R Z7314 u16 16),Z2759,Z2759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z2782 u120 120) u126 126),(R Z7321 u16 16),(R u1 Z7 1)⟩,⟨(R u92 Z599 92),Z3762,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1293,(R (R (R Z5187 u56 56) u78 78) u120 120),Z1293,Z1293⟩,⟨Z2058,(R (R Z5863 u56 56) u120 120),Z2058,Z2058⟩⟩,⟨⟨Z158,Z3047,Z158,Z158⟩,⟨Z897,Z4290,Z897,Z897⟩,⟨(R u92 Z1463 92),Z5346,(R u92 Z1463 92),(R u92 Z1463 92)⟩,⟨(R u107 Z2238 107),(R Z6246 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨(R Z299 u78 78),Z3359,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1038,(R Z4789 u96 96),Z1038,Z1038⟩,⟨(R Z1622 u96 96),(R Z5579 u126 126),(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R (R Z2381 u78 78) u126 126),Z6702,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z401,Z3561,Z401,Z401⟩,⟨Z1167,(R Z5020 u96 96),Z1167,Z1167⟩,⟨(R u45 Z1892 45),Z5737,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2575,Z6933,Z2575,Z2575⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2833,(R Z7349 u16 16),(R u65 Z27 65)⟩,⟨(R u109 Z660 109),Z3817,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u92 Z1336 92),(R (R Z5243 u56 56) u120 120),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2090,Z5978,Z2090,Z2090⟩⟩,⟨⟨Z179,(R u109 Z3145 109),Z179,Z179⟩,⟨Z930,(R (R Z4540 u56 56) u120 120),Z930,Z930⟩,⟨(R u94 Z1498 94),(R (R Z5408 u56 56) u120 120),(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u107 Z2270 107),Z6304,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z334,Z3417,Z334,Z334⟩,⟨Z1090,(R (R Z4834 u56 56) u120 120),Z1090,Z1090⟩,⟨Z1768,Z5626,Z1768,Z1768⟩,⟨(R Z2485 u128 128),(R Z6765 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z460,Z3614,Z460,Z460⟩,⟨Z1189,(R Z5056 u126 126),Z1189,Z1189⟩,⟨Z1969,(R Z5765 u96 96),Z1969,Z1969⟩,⟨Z2648,(R Z7064 u16 16),Z2648,Z2648⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2958,Z7409,(R u1 Z45 1)⟩,⟨(R Z749 u16 16),Z3864,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1371,(R (R (R Z5273 u56 56) u96 96) u120 120),Z1371,Z1371⟩,⟨Z2171,Z6102,Z2171,Z2171⟩⟩,⟨⟨(R u65 Z226 65),(R Z3262 u128 128),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z985,(R (R Z4680 u56 56) u120 120),Z985,Z985⟩,⟨Z1573,(R (R Z5484 u56 56) u120 120),Z1573,Z1573⟩,⟨(R u45 Z2306 45),Z6386,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z357,Z3464,Z357,Z357⟩,⟨Z1124,Z4880,Z1124,Z1124⟩,⟨(R u107 Z1827 107),(R Z5661 u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2509 113),Z6800,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z507 u78 78),Z3656,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1213,(R Z5101 u78 78),Z1213,Z1213⟩,⟨Z1993,(R (R Z5786 u96 96) u126 126),Z1993,Z1993⟩,⟨(R Z2677 u120 120),(R Z7180 u16 16),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z2997 u126 126),Z7541,(R u1 Z100 1)⟩,⟨(R (R Z824 u78 78) u96 96),(R Z4166 u78 78),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1397,(R (R Z5307 u56 56) u120 120),Z1397,Z1397⟩,⟨(R u43 Z2211 43),Z6182,(R u43 Z2211 43),(R u43 Z2211 43)⟩⟩,⟨⟨Z265,Z3319,Z265,Z265⟩,⟨Z1018,(R Z4730 u126 126),Z1018,Z1018⟩,⟨Z1591,Z5539,Z1591,Z1591⟩,⟨(R u109 Z2326 109),Z6518,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z384,Z3519,Z384,Z384⟩,⟨Z1148,(R Z4935 u126 126),Z1148,Z1148⟩,⟨Z1869,(R (R Z5698 u56 56) u120 120),Z1869,Z1869⟩,⟨(R u49 Z2527 49),Z6871,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u107 Z551 107),Z3710,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1253 u96 96) u120 120),(R (R Z5146 u78 78) u126 126),(R (R Z1253 u96 96) u120 120),(R (R Z1253 u96 96) u120 120)⟩,⟨Z2029,(R (R (R Z5833 u56 56) u120 120) u126 126),Z2029,Z2029⟩,⟨(R u113 Z2720 113),(R Z7300 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z2786 u120 120) u126 126),(R Z7328 u16 16),(R u1 Z12 1)⟩,⟨(R u92 Z607 92),Z3767,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1304,(R (R Z5192 u78 78) u126 126),Z1304,Z1304⟩,⟨Z2067,(R Z5868 u126 126),Z2067,Z2067⟩⟩,⟨⟨Z162,Z3080,Z162,Z162⟩,⟨Z905,(R (R Z4408 u56 56) u120 120),Z905,Z905⟩,⟨Z1477,(R (R Z5369 u56 56) u120 120),Z1477,Z1477⟩,⟨Z2242,(R Z6262 u16 16),Z2242,Z2242⟩⟩,⟨⟨Z308,Z3380,Z308,Z308⟩,⟨Z1057,Z4794,Z1057,Z1057⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R Z5583 u56 56) u120 120),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6719,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z405,Z3569,Z405,Z405⟩,⟨Z1177,(R (R Z5032 u56 56) u120 120),Z1177,Z1177⟩,⟨(R u109 Z1925 109),(R Z5745 u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2579 49),Z6954,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z2837 u120 120),(R Z7373 u16 16),(R u65 Z32 65)⟩,⟨Z676,Z3823,Z676,Z676⟩,⟨(R u94 Z1340 94),(R Z5248 u96 96),(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨(R Z2099 u120 120),Z6006,(R Z2099 u120 120),(R Z2099 u120 120)⟩⟩,⟨⟨Z189,(R u64 Z3160 64),Z189,Z189⟩,⟨Z934,(R (R (R Z4574 u56 56) u96 96) u120 120),Z934,Z934⟩,⟨Z1503,(R (R Z5414 u56 56) u120 120),Z1503,Z1503⟩,⟨(R u107 Z2274 107),Z6326,(R u107 Z2274 107),(R u107 Z2274 107)⟩⟩,⟨⟨Z341,Z3434,Z341,Z341⟩,⟨Z1095,(R Z4847 u126 126),Z1095,Z1095⟩,⟨Z1775,(R (R Z5643 u56 56) u120 120),Z1775,Z1775⟩,⟨(R u49 Z2492 49),(R Z6773 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z475,Z3618,Z475,Z475⟩,⟨Z1193,(R (R Z5063 u78 78) u96 96),Z1193,Z1193⟩,⟨Z1979,(R Z5771 u96 96),Z1979,Z1979⟩,⟨Z2652,Z7087,Z2652,Z2652⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2968,Z7429,(R u65 Z65 65)⟩,⟨Z758,Z3875,Z758,Z758⟩,⟨(R Z1381 u28 28),Z5279,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2177,Z6126,Z2177,Z2177⟩⟩,⟨⟨(R u65 Z237 65),(R u64 Z3268 64),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z990,(R (R Z4696 u56 56) u120 120),Z990,Z990⟩,⟨Z1577,(R (R (R Z5504 u56 56) u120 120) u126 126),Z1577,Z1577⟩,⟨(R u45 Z2311 45),Z6406,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z365,Z3489,Z365,Z365⟩,⟨(R u94 Z1129 94),(R (R Z4894 u56 56) u120 120),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z1840,(R Z5666 u96 96),Z1840,Z1840⟩,⟨(R u113 Z2513 113),Z6812,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z511 u78 78),Z3675,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1223 u56 56),(R Z5112 u78 78),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2003,(R (R Z5798 u56 56) u120 120),Z2003,Z2003⟩,⟨Z2681,(R Z7185 u16 16),Z2681,Z2681⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u43 Z3015 43),Z7567,(R u65 Z117 65)⟩,⟨(R (R Z829 u78 78) u96 96),(R (R (R Z4176 u56 56) u78 78) u120 120),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨(R u92 Z1442 92),(R Z5312 u126 126),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u43 Z2216 43),Z6214,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z272,Z3323,Z272,Z272⟩,⟨(R u92 Z1023 92),(R Z4749 u126 126),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1610,(R Z5544 u96 96),Z1610,Z1610⟩,⟨(R u45 Z2331 45),Z6614,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z388,Z3525,Z388,Z388⟩,⟨Z1152,(R Z4981 u96 96),Z1152,Z1152⟩,⟨Z1876,(R Z5707 u126 126),Z1876,Z1876⟩,⟨(R u49 Z2531 49),Z6895,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u107 Z558 107),Z3716,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1260,(R (R (R (R Z5153 u56 56) u78 78) u96 96) u120 120),Z1260,Z1260⟩,⟨Z2038,(R (R Z5839 u56 56) u120 120),Z2038,Z2038⟩,⟨Z2742,(R Z7304 u16 16),Z2742,Z2742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z2809 u56 56),(R Z7337 u16 16),(R u65 Z19 65)⟩,⟨Z618,Z3793,Z618,Z618⟩,⟨Z1315,(R Z5206 u126 126),Z1315,Z1315⟩,⟨Z2076,(R Z5872 u126 126),Z2076,Z2076⟩⟩,⟨⟨Z166,(R u92 Z3094 92),Z166,Z166⟩,⟨Z920,(R Z4464 u126 126),Z920,Z920⟩,⟨Z1484,(R (R (R Z5378 u56 56) u96 96) u120 120),Z1484,Z1484⟩,⟨(R u43 Z2246 43),(R Z6278 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z320,Z3390,Z320,Z320⟩,⟨Z1067,Z4798,Z1067,Z1067⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5611 u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6734,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z429,Z3575,Z429,Z429⟩,⟨Z1181,(R (R Z5043 u56 56) u120 120),Z1181,Z1181⟩,⟨Z1949,(R Z5752 u126 126),Z1949,Z1949⟩,⟨(R u113 Z2604 113),Z6977,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u49 Z2902 49),(R Z7384 u16 16),(R u1 Z37 1)⟩,⟨(R (R Z694 u16 16) u30 30),Z3845,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u92 Z1347 92),(R Z5258 u96 96),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6014,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨Z193,Z3211,Z193,Z193⟩,⟨Z957,(R (R Z4584 u96 96) u126 126),Z957,Z957⟩,⟨(R u94 Z1550 94),Z5435,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u107 Z2278 107),Z6338,(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z348,Z3452,Z348,Z348⟩,⟨Z1101,(R Z4860 u96 96),Z1101,Z1101⟩,⟨Z1781,(R (R Z5649 u56 56) u120 120),Z1781,Z1781⟩,⟨(R u49 Z2497 49),Z6779,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z485,Z3635,Z485,Z485⟩,⟨Z1198,(R (R Z5071 u78 78) u126 126),Z1198,Z1198⟩,⟨Z1985,(R (R (R Z5775 u56 56) u96 96) u120 120),Z1985,Z1985⟩,⟨Z2663,Z7112,Z2663,Z2663⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2986,Z7496,(R u65 Z69 65)⟩,⟨Z773,Z3889,Z773,Z773⟩,⟨(R u92 Z1387 92),(R (R Z5294 u56 56) u120 120),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2198,Z6150,Z2198,Z2198⟩⟩,⟨⟨Z249,(R u64 Z3276 64),Z249,Z249⟩,⟨Z996,(R (R Z4710 u56 56) u120 120),Z996,Z996⟩,⟨Z1581,(R Z5519 u126 126),Z1581,Z1581⟩,⟨(R u109 Z2316 109),Z6430,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R Z375 u16 16),Z3496,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u94 Z1135 94),(R Z4903 u126 126),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z1850,(R (R Z5670 u96 96) u126 126),Z1850,Z1850⟩,⟨(R u113 Z2517 113),Z6824,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3683,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1230,(R (R (R Z5123 u56 56) u78 78) u120 120),Z1230,Z1230⟩,⟨Z2017,(R (R (R Z5812 u56 56) u120 120) u126 126),Z2017,Z2017⟩,⟨(R u49 Z2694 49),Z7204,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u107 Z3031 107),Z7669,(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4237 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u92 Z1449 92),Z5333,(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u43 Z2225 43),(R Z6233 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z285,Z3327,Z285,Z285⟩,⟨Z1027,(R (R (R Z4764 u56 56) u78 78) u120 120),Z1027,Z1027⟩,⟨Z1614,(R Z5548 u96 96),Z1614,Z1614⟩,⟨(R u45 Z2335 45),Z6638,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z392,Z3547,Z392,Z392⟩,⟨Z1156,(R (R Z4998 u56 56) u120 120),Z1156,Z1156⟩,⟨Z1882,(R Z5711 u96 96),Z1882,Z1882⟩,⟨(R u113 Z2551 113),(R Z6919 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z587 u16 16),Z3735,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1276,(R Z5159 u78 78),Z1276,Z1276⟩,⟨Z2046,(R (R Z5849 u56 56) u120 120),Z2046,Z2046⟩,⟨(R Z2755 u56 56),(R Z7309 u16 16),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2827,(R Z7345 u16 16),(R u65 Z23 65)⟩,⟨(R u45 Z628 45),Z3800,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1330 u28 28) u30 30),(R (R Z5231 u56 56) u120 120),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨Z2082,Z5962,Z2082,Z2082⟩⟩,⟨⟨Z174,(R u45 Z3108 45),Z174,Z174⟩,⟨Z925,(R (R Z4499 u56 56) u120 120),Z925,Z925⟩,⟨(R u94 Z1494 94),Z5391,(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u43 Z2250 43),(R Z6286 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z328,Z3395,Z328,Z328⟩,⟨Z1072,(R Z4816 u96 96),Z1072,Z1072⟩,⟨Z1744,(R Z5616 u96 96),Z1744,Z1744⟩,⟨Z2479,(R Z6748 u16 16),Z2479,Z2479⟩⟩,⟨⟨(R u65 Z446 65),Z3595,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1185,(R Z5049 u126 126),Z1185,Z1185⟩,⟨Z1962,(R Z5758 u96 96),Z1962,Z1962⟩,⟨(R u113 Z2616 113),(R Z7053 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u113 Z2934 113),Z7399,(R u1 Z41 1)⟩,⟨Z741,Z3854,Z741,Z741⟩,⟨(R u94 Z1351 94),Z5267,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6038 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3255,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z962,(R Z4644 u126 126),Z962,Z962⟩,⟨(R (R (R u94 (R Z1569 u78 78) 94) u96 96) u126 126),Z5473,(R (R (R u94 (R Z1569 u78 78) 94) u96 96) u126 126),(R (R (R u94 (R Z1569 u78 78) 94) u96 96) u126 126)⟩,⟨(R u45 Z2299 45),Z6370,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z352,Z3458,Z352,Z352⟩,⟨Z1108,(R (R Z4866 u96 96) u126 126),Z1108,Z1108⟩,⟨Z1807,Z5657,Z1807,Z1807⟩,⟨(R u49 Z2505 49),Z6793,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z500,Z3649,Z500,Z500⟩,⟨Z1203,(R (R Z5086 u78 78) u126 126),Z1203,Z1203⟩,⟨Z1989,(R Z5780 u96 96),Z1989,Z1989⟩,⟨Z2670,(R Z7174 u16 16),Z2670,Z2670⟩⟩⟩,⟨⟨⟨Z88,(R Z2993 u126 126),Z7507,Z88⟩,⟨Z808,(R (R Z4106 u56 56) u120 120),Z808,Z808⟩,⟨(R u92 Z1391 92),(R Z5301 u126 126),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2203,(R Z6170 u16 16),Z2203,Z2203⟩⟩,⟨⟨Z258,(R u64 (R Z3286 u56 56) 64),Z258,Z258⟩,⟨Z1005,(R (R Z4717 u56 56) u120 120),Z1005,Z1005⟩,⟨Z1586,Z5531,Z1586,Z1586⟩,⟨(R u109 Z2322 109),Z6476,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z380,Z3503,Z380,Z380⟩,⟨(R u94 Z1139 94),(R (R Z4919 u78 78) u126 126),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z1859,(R Z5685 u126 126),Z1859,Z1859⟩,⟨(R u49 Z2523 49),Z6863,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u107 Z542 107),Z3691,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1249 u96 96) u120 120),(R (R (R Z5134 u56 56) u78 78) u120 120),(R (R Z1249 u96 96) u120 120),(R (R Z1249 u96 96) u120 120)⟩,⟨Z2022,(R (R Z5824 u56 56) u120 120),Z2022,Z2022⟩,⟨(R u113 Z2713 113),(R Z7294 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨Z148,(R u107 Z3041 107),Z148,Z148⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4248 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u92 Z1459 92),(R Z5338 u126 126),(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨(R u107 Z2230 107),(R Z6238 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨(R Z295 u78 78),Z3343,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1031,(R Z4774 u96 96),Z1031,Z1031⟩,⟨Z1618,(R Z5570 u126 126),Z1618,Z1618⟩,⟨(R u45 Z2339 45),Z6678,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z396,Z3555,Z396,Z396⟩,⟨Z1160,(R Z5015 u96 96),Z1160,Z1160⟩,⟨Z1887,(R (R Z5721 u56 56) u120 120),Z1887,Z1887⟩,⟨(R u113 Z2555 113),(R Z6927 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z3756,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1281,(R (R (R Z5174 u56 56) u78 78) u120 120),Z1281,Z1281⟩,⟨Z2051,(R (R Z5857 u56 56) u120 120),Z2051,Z2051⟩,⟨(R Z2760 u56 56),(R Z7316 u16 16),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31344 ok31344)
