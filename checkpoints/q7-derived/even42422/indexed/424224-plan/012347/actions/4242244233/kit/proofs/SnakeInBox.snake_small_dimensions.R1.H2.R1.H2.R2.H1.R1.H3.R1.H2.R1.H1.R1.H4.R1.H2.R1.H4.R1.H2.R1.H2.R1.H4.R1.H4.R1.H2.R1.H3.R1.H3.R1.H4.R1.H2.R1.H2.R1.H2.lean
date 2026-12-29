import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s33019 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 215355) (lf 8316453114640420) (lf 3589)) (node (lf 14910510631) (lf 17349571573872) (lf 14910510631) (lf 14910510631)) (node (lf 15187877393) (lf 15420031537180) (lf 15187877393) (lf 15187877393)) (node (lf 15195756111) (lf 8881057976854606) (lf 15195756111) (lf 15195756111))) (node (node (lf 44899979) (lf 205711) (lf 6697972791801898) (lf 44899979)) (node (lf 15719492117) (lf 17336668022800) (lf 15719492117) (lf 15719492117)) (node (lf 6165082517612825622) (lf 8951007962242078) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 32407659185) (lf 17620550615082) (lf 32407659185) (lf 32407659185))) (node (node (lf 47001235) (lf 34142485528) (lf 8386962519522364) (lf 47001235)) (node (lf 50165423) (lf 23368064024) (lf 50165423) (lf 50165423)) (node (lf 59095757) (lf 12805191789614) (lf 59095757) (lf 59095757)) (node (lf 17346914877) (lf 9020136803563528) (lf 17346914877) (lf 17346914877))) (node (node (lf 91811) (lf 15416559452206) (lf 91811) (lf 91811)) (node (lf 31325522569) (lf 21220047900) (lf 31325522569) (lf 31325522569)) (node (lf 29151847) (lf 17342305170486) (lf 29151847) (lf 29151847)) (node (lf 67494625) (lf 7330601346556948) (lf 67494625) (lf 67494625)))) (node (node (node (lf 6836920372497540) (lf 216393) (lf 9023576535522340) (lf 6836920372497540)) (node (lf 32124526223) (lf 10877012555792) (lf 32124526223) (lf 32124526223)) (node (lf 28105874065) (lf 16521157978140) (lf 28105874065) (lf 28105874065)) (node (lf 32409243311) (lf 8954177916565600) (lf 32409243311) (lf 32409243311))) (node (node (lf 10615529999) (lf 217469) (lf 8601227433662506) (lf 10615529999)) (node (lf 5658706694147429402) (lf 8880637338491920) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 111193) (lf 15416541862952) (lf 111193) (lf 111193)) (node (lf 15733664309) (lf 16383604743228) (lf 15733664309) (lf 15733664309))) (node (node (lf 8139287) (lf 28476196380) (lf 8601229849581628) (lf 8139287)) (node (lf 96945) (lf 30089963544) (lf 96945) (lf 96945)) (node (lf 33866321) (lf 7895341500241966) (lf 33866321) (lf 33866321)) (node (lf 34021431997) (lf 8315213211259918) (lf 34021431997) (lf 34021431997))) (node (node (lf 15828877395078) (lf 34134096948) (lf 15828877395078) (lf 15828877395078)) (node (lf 8247326714725514) (lf 27400359964) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 12674084653025320) (lf 17349552955446) (lf 12674084653025320) (lf 12674084653025320)) (node (lf 206095) (lf 9021512803721236) (lf 206095) (lf 206095)))) (node (node (node (lf 3936775) (lf 217429) (lf 8386134933005350) (lf 3936775)) (node (lf 8386960790473870) (lf 10877018323984) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 32405562001) (lf 17338547064862) (lf 32405562001) (lf 32405562001)) (node (lf 123505) (lf 12116661395492) (lf 123505) (lf 123505))) (node (node (lf 27824823947) (lf 13423689620496) (lf 8597929704060976) (lf 27824823947)) (node (lf 6697975103968410) (lf 27400353816) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 42571) (lf 16517668303912) (lf 42571) (lf 42571)) (node (lf 126707) (lf 6696318960945160) (lf 126707) (lf 126707))) (node (node (lf 49102491) (lf 26213902366) (lf 9023582441102416) (lf 49102491)) (node (lf 30789702341) (lf 14593515615256) (lf 30789702341) (lf 30789702341)) (node (lf 120551) (lf 8953346571952174) (lf 120551) (lf 120551)) (node (lf 6885977045520137278) (lf 6203739358644244) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 5372024291182003210) (lf 14044994508858) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 62235341) (lf 17340694551580) (lf 62235341) (lf 62235341)) (node (lf 29152811) (lf 8951424037201978) (lf 29152811) (lf 29152811)) (node (lf 199973) (lf 6204153822991396) (lf 199973) (lf 199973)))) (node (node (node (lf 4757210232804084740) (lf 215393) (lf 8389845784776742) (lf 4757210232804084740)) (node (lf 32258743440) (lf 17336668016656) (lf 32258743440) (lf 32258743440)) (node (lf 6128138514200037396) (lf 7190414955148318) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 17343763025) (lf 15348109172774) (lf 17343763025) (lf 17343763025))) (node (node (lf 12853769) (lf 51144728) (lf 8175717504284722) (lf 12853769)) (node (lf 32799261) (lf 15414394371096) (lf 32799261) (lf 32799261)) (node (lf 128715) (lf 16520352668712) (lf 128715) (lf 128715)) (node (lf 128635) (lf 6626362533106696) (lf 128635) (lf 128635))) (node (node (lf 8141337) (lf 42757160) (lf 8141337) (lf 8141337)) (node (lf 8106588688450694) (lf 15420836846616) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 28625477) (lf 16520084232244) (lf 28625477) (lf 28625477)) (node (lf 26405625716832) (lf 6626364143719444) (lf 26405625716832) (lf 26405625716832))) (node (node (lf 28604977) (lf 14595952257100) (lf 28604977) (lf 28604977)) (node (lf 32132402831) (lf 28476206108) (lf 32132402831) (lf 32132402831)) (node (lf 32823885) (lf 8952250549977160) (lf 32823885) (lf 32823885)) (node (lf 216367) (lf 8174890991509540) (lf 216367) (lf 216367))))) (node (node (node (node (lf 75397) (lf 205119) (lf 8316590553594916) (lf 75397)) (node (lf 14910508559) (lf 10877012553744) (lf 14910508559) (lf 14910508559)) (node (lf 13040392721) (lf 14183613110300) (lf 13040392721) (lf 13040392721)) (node (lf 15195741743) (lf 8952251355283534) (lf 15195741743) (lf 15195741743))) (node (node (lf 53813899) (lf 216433) (lf 8316453919946794) (lf 53813899)) (node (lf 10844766129637396) (lf 17474107501584) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 126681) (lf 8951420279105566) (lf 126681) (lf 126681)) (node (lf 9023792654426288) (lf 14526162438192) (lf 9023792654426288) (lf 9023792654426288))) (node (node (lf 7121154581) (lf 51138588) (lf 8317006091683900) (lf 7121154581)) (node (lf 66944687) (lf 14179586563096) (lf 66944687) (lf 66944687)) (node (lf 66435789) (lf 17478134033454) (lf 66435789) (lf 66435789)) (node (lf 6849983639570135100) (lf 8389841758244872) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 5263726380768838660) (lf 17343526271022) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 7614145052117128) (lf 14039999593500) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 62771943) (lf 14595931543606) (lf 62771943) (lf 62771943)) (node (lf 199555) (lf 8175713477752852) (lf 199555) (lf 199555)))) (node (node (node (lf 18098693) (lf 216397) (lf 6626366559638566) (lf 18098693)) (node (lf 25681548943) (lf 19341522960) (lf 25681548943) (lf 25681548943)) (node (lf 32405562063) (lf 17347405463580) (lf 32405562063) (lf 32405562063)) (node (lf 34288293583) (lf 15346759126024) (lf 34288293583) (lf 34288293583))) (node (node (lf 4865508142411944966) (lf 211867) (lf 6697286402335792) (lf 4865508142411944966)) (node (lf 5660817756472759322) (lf 8881874289082384) (lf 5660817756472759322) (lf 5660817756472759322)) (node (lf 25473609) (lf 14182440) (lf 25473609) (lf 25473609)) (node (lf 6705727163172169780) (lf 17624990548084) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 41758343) (lf 30107549724) (lf 8387375104821310) (lf 41758343)) (node (lf 34409642160) (lf 24979729432) (lf 34409642160) (lf 34409642160)) (node (lf 17622443342040) (lf 7895478939196462) (lf 17622443342040) (lf 17622443342040)) (node (lf 9024618900871356) (lf 6909075267811342) (lf 9024618900871356) (lf 9024618900871356))) (node (node (lf 5513169417) (lf 27700010038) (lf 5513169417) (lf 5513169417)) (node (lf 11687544482993220) (lf 32241635356) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 12674084652486696) (lf 8458018190561338) (lf 12674084652486696) (lf 12674084652486696)) (node (lf 213273) (lf 9023986704902164) (lf 213273) (lf 213273)))) (node (node (node (lf 39654023) (lf 213335) (lf 6909078489036838) (lf 39654023)) (node (lf 6589010449) (lf 7188488930737168) (lf 6589010449) (lf 6589010449)) (node (lf 8459670569717904) (lf 21220583454) (lf 8459670569717904) (lf 8459670569717904)) (node (lf 17343766121) (lf 14523743364132) (lf 17343766121) (lf 17343766121))) (node (node (lf 6132957785691270) (lf 14044983498768) (lf 8316592164207664) (lf 6132957785691270)) (node (lf 8809037429298330) (lf 32241629208) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 63003) (lf 14183076237352) (lf 63003) (lf 63003)) (node (lf 66973415) (lf 8385168833792008) (lf 66973415) (lf 66973415))) (node (node (lf 16005653) (lf 13770109259806) (lf 16005653) (lf 16005653)) (node (lf 8036632798268098) (lf 17479744648216) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 124651) (lf 13768878748724) (lf 124651) (lf 124651)) (node (lf 34291445487) (lf 7329639273875476) (lf 34291445487) (lf 34291445487))) (node (node (lf 16105367754402) (lf 16517681700922) (lf 16105367754402) (lf 16105367754402)) (node (lf 62241485) (lf 26862446620) (lf 62241485) (lf 62241485)) (node (lf 62248619) (lf 7262026287585352) (lf 62248619) (lf 62248619)) (node (lf 197927) (lf 6907841270010916) (lf 197927) (lf 197927)))) (node (node (node (lf 27015844485) (lf 200035) (lf 6697148158074922) (lf 27015844485)) (node (lf 32529540770) (lf 6556269740055568) (lf 32529540770) (lf 32529540770)) (node (lf 32939281045) (lf 8879264827995166) (lf 32939281045) (lf 32939281045)) (node (lf 6633810031209914416) (lf 14523476500522) (lf 6633810031209914416) (lf 6633810031209914416))) (node (node (lf 38084233) (lf 26221245464) (lf 9020142440708146) (lf 38084233)) (node (lf 8471211567) (lf 23365963800) (lf 8471211567) (lf 8471211567)) (node (lf 113245) (lf 17345794844712) (lf 113245) (lf 113245)) (node (lf 66976507) (lf 6697143594672136) (lf 66976507) (lf 66976507))) (node (node (lf 25443865) (lf 30107549736) (lf 25443865) (lf 25443865)) (node (lf 10890807817) (lf 15421642156056) (lf 10890807817) (lf 10890807817)) (node (lf 26511909) (lf 17344989535284) (lf 26511909) (lf 26511909)) (node (lf 67501809) (lf 8596688995374100) (lf 67501809) (lf 67501809))) (node (node (lf 89647) (lf 17482178690124) (lf 89647) (lf 89647)) (node (lf 8389164252630158) (lf 34124360732) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 34019333837) (lf 8458432923343948) (lf 34019333837) (lf 34019333837)) (node (lf 211253) (lf 9019315927932964) (lf 211253) (lf 211253))))) (node (node (node (node (lf 75399) (lf 200005) (lf 8599302482993188) (lf 75399)) (node (lf 25682075307) (lf 19341520912) (lf 25682075307) (lf 25682075307)) (node (lf 15187874321) (lf 17344721098780) (lf 15187874321) (lf 15187874321)) (node (lf 6597218146260130862) (lf 8459670947676244) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 27418236036) (lf 203659) (lf 7331428933073962) (lf 27418236036)) (node (lf 10915272581735462) (lf 7472850127589392) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 108183) (lf 8882975679766558) (lf 108183) (lf 108183)) (node (lf 30729779) (lf 16795918460976) (lf 30729779) (lf 30729779))) (node (node (lf 4974933053048890372) (lf 51144732) (lf 8317830725410876) (lf 4974933053048890372)) (node (lf 34275686047) (lf 17340694551576) (lf 34275686047) (lf 34275686047)) (node (lf 65119) (lf 7894104549651502) (lf 65119) (lf 65119)) (node (lf 34560407277) (lf 6203738553337870) (lf 34560407277) (lf 34560407277))) (node (node (lf 30644978820) (lf 26221245492) (lf 30644978820) (lf 30644978820)) (node (lf 8177645701662856) (lf 16513910193180) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 64872167) (lf 16520352668726) (lf 64872167) (lf 64872167)) (node (lf 222127) (lf 9020138414176276) (lf 222127) (lf 222127)))) (node (node (node (lf 43324037) (lf 213327) (lf 6626778876502054) (lf 43324037)) (node (lf 32128196263) (lf 14175560022032) (lf 32128196263) (lf 32128196263)) (node (lf 32401365705) (lf 17488603052060) (lf 32401365705) (lf 32401365705)) (node (lf 32138698415) (lf 15971274248200) (lf 32138698415) (lf 32138698415))) (node (node (lf 27821153931) (lf 219519) (lf 8597242509288496) (lf 27821153931)) (node (lf 25416263323) (lf 8954167179147280) (lf 25416263323) (lf 25416263323)) (node (lf 56994505) (lf 32241641512) (lf 56994505) (lf 56994505)) (node (lf 34021435093) (lf 6273006981097480) (lf 34021435093) (lf 34021435093))) (node (node (lf 23343625) (lf 32263430172) (lf 9021518440865854) (lf 23343625)) (node (lf 104131) (lf 28476206104) (lf 104131) (lf 104131)) (node (lf 54887) (lf 7895891256059950) (lf 54887) (lf 54887)) (node (lf 9024618093459644) (lf 8386818906552334) (lf 9024618093459644) (lf 9024618093459644))) (node (node (lf 14103629321) (lf 30115938358) (lf 14103629321) (lf 14103629321)) (node (lf 31864494795) (lf 23368064028) (lf 31864494795) (lf 31864494795)) (node (lf 63296229) (lf 7895343110854714) (lf 63296229) (lf 63296229)) (node (lf 211229) (lf 6626091413294116) (lf 211229) (lf 211229)))) (node (node (node (lf 52240007) (lf 210267) (lf 8386822127777830) (lf 52240007)) (node (lf 29647401) (lf 8947707548285968) (lf 29647401) (lf 29647401)) (node (lf 42515) (lf 15414394382366) (lf 42515) (lf 42515)) (node (lf 17343766065) (lf 15349719267364) (lf 17343766065) (lf 17343766065))) (node (node (lf 7259959083209862) (lf 51132440) (lf 7331842055243824) (lf 7259959083209862)) (node (lf 8202775069) (lf 11978407427096) (lf 8202775069) (lf 8202775069)) (node (lf 113355) (lf 17344184225832) (lf 113355) (lf 113355)) (node (lf 67496681) (lf 6203875186985992) (lf 67496681) (lf 67496681))) (node (node (lf 16530959) (lf 15419376713758) (lf 16530959) (lf 16530959)) (node (lf 8036632797480068) (lf 17344184225816) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 124579) (lf 17342305170484) (lf 124579) (lf 124579)) (node (lf 9024756338244798) (lf 8596276678510612) (lf 9024756338244798) (lf 9024756338244798))) (node (node (lf 12867109) (lf 17480968371258) (lf 12867109) (lf 12867109)) (node (lf 14918913551) (lf 30089963548) (lf 14918913551) (lf 14918913551)) (node (lf 65918635) (lf 7895482428857416) (lf 65918635) (lf 65918635)) (node (lf 207143) (lf 8385584908751908) (lf 207143) (lf 207143)))) (node (node (node (lf 26879528068) (lf 202089) (lf 8315629286219818) (lf 26879528068)) (node (lf 8201201189) (lf 7893275889392656) (lf 8201201189) (lf 8201201189)) (node (lf 8599858840176788) (lf 8950595645378590) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 32409246385) (lf 15349720840234) (lf 32409246385) (lf 32409246385))) (node (node (lf 46473865) (lf 28496930840) (lf 9020279879662642) (lf 46473865)) (node (lf 17062196783) (lf 26862440472) (lf 17062196783) (lf 17062196783)) (node (lf 25475613) (lf 17349552955432) (lf 25475613) (lf 25475613)) (node (lf 66975475) (lf 6626912288924680) (lf 66975475) (lf 66975475))) (node (node (lf 25442833) (lf 33874049064) (lf 25442833) (lf 25442833)) (node (lf 5912387943877872708) (lf 16522768597016) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 61196965) (lf 17483234322484) (lf 61196965) (lf 61196965)) (node (lf 67501809) (lf 6697145205284884) (lf 67501809) (lf 67501809))) (node (node (lf 14911036971) (lf 15421659725908) (lf 14911036971) (lf 14911036971)) (node (lf 13040393805) (lf 14593515615260) (lf 13040393805) (lf 13040393805)) (node (lf 34019330765) (lf 8951426453121100) (lf 34019330765) (lf 34019330765)) (node (lf 220469) (lf 7330603494040612) (lf 220469) (lf 220469))))) (node (node (node (node (lf 83595) (lf 209221) (lf 9023164218658852) (lf 83595)) (node (lf 23802498703) (lf 15412515319824) (lf 23802498703) (lf 23802498703)) (node (lf 6056785156821782544) (lf 16520352668700) (lf 6056785156821782544) (lf 6056785156821782544)) (node (lf 32409245391) (lf 8953351672225876) (lf 32409245391) (lf 32409245391))) (node (node (lf 73231) (lf 211325) (lf 9020691122784298) (lf 73231)) (node (lf 8471737907) (lf 8950593766330384) (lf 8471737907) (lf 8471737907)) (node (lf 126663) (lf 23368064040) (lf 126663) (lf 126663)) (node (lf 64874163) (lf 16243057796668) (lf 64874163) (lf 64874163))) (node (node (lf 28493292676) (lf 26221245468) (lf 8389848737566780) (lf 28493292676)) (node (lf 67468989) (lf 26862446616) (lf 67468989) (lf 67468989)) (node (lf 130783) (lf 8880229048160302) (lf 130783) (lf 130783)) (node (lf 34560404205) (lf 6626088460504078) (lf 34560404205) (lf 34560404205))) (node (node (lf 5299825134215644166) (lf 30107549748) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 54368971) (lf 13651996) (lf 54368971) (lf 54368971)) (node (lf 8671741968485542) (lf 17483234322486) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 208137) (lf 8598063384919060) (lf 208137) (lf 208137)))) (node (node (node (lf 100997) (lf 209233) (lf 8385997494050854) (lf 100997)) (node (lf 8386960926004390) (lf 17336668010512) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 32401365649) (lf 13765120643102) (lf 32401365649) (lf 32401365649)) (node (lf 8460704723606702) (lf 14523470733332) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 23529857679) (lf 26210218000) (lf 7331292299425840) (lf 23529857679)) (node (lf 25684694683) (lf 13645848) (lf 25684694683) (lf 25684694683)) (node (lf 111305) (lf 26862447656) (lf 111305) (lf 111305)) (node (lf 34021427925) (lf 5992631513925640) (lf 34021427925) (lf 34021427925))) (node (node (lf 15481371) (lf 34142485532) (lf 9023442586228798) (lf 15481371)) (node (lf 5840188786643076100) (lf 34124360728) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 120549) (lf 8459665847402542) (lf 120549) (lf 120549)) (node (lf 6886012574028586078) (lf 8390117441460238) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 14105727497) (lf 34134096950) (lf 14105727497) (lf 14105727497)) (node (lf 62233291) (lf 14179586563100) (lf 62233291) (lf 62233291)) (node (lf 16524007557320) (lf 8458430507424826) (lf 16524007557320) (lf 16524007557320)) (node (lf 220445) (lf 8314941286140964) (lf 220445) (lf 220445)))) (node (node (node (lf 5509489161) (lf 221531) (lf 8598065800838182) (lf 5509489161)) (node (lf 46489233) (lf 14038120550416) (lf 46489233) (lf 46489233)) (node (lf 108179) (lf 14039999605790) (lf 108179) (lf 108179)) (node (lf 15195230769) (lf 16247770109988) (lf 15195230769) (lf 15195230769))) (node (node (lf 10876100105) (lf 51138584) (lf 8601228238968880) (lf 10876100105)) (node (lf 16793237021) (lf 13765120637976) (lf 16793237021) (lf 16793237021)) (node (lf 114331) (lf 16520084232232) (lf 114331) (lf 114331)) (node (lf 125657) (lf 8174200038640648) (lf 125657) (lf 125657))) (node (node (lf 15281266963606) (lf 17480961031198) (lf 15281266963606) (lf 15281266963606)) (node (lf 60658375) (lf 16520084232216) (lf 60658375) (lf 60658375)) (node (lf 28627557) (lf 16519547359284) (lf 28627557) (lf 28627557)) (node (lf 17347443313) (lf 8596414117465108) (lf 17347443313) (lf 17347443313))) (node (node (lf 28595749) (lf 16519569137736) (lf 28595749) (lf 28595749)) (node (lf 6020685853485730830) (lf 24979729436) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 32823915) (lf 8881057171548232) (lf 32823915) (lf 32823915)) (node (lf 211245) (lf 6626778608066596) (lf 211245) (lf 211245)))) (node (node (node (lf 73355) (lf 200045) (lf 6626916852327466) (lf 73355)) (node (lf 15717393957) (lf 13763241601040) (lf 15717393957) (lf 15717393957)) (node (lf 42567) (lf 8950870523287582) (lf 42567) (lf 42567)) (node (lf 32408720081) (lf 15971283161130) (lf 32408720081) (lf 32408720081))) (node (node (lf 13380115) (lf 32255041560) (lf 9023440975616050) (lf 13380115)) (node (lf 17062194719) (lf 32241635352) (lf 17062194719) (lf 17062194719)) (node (lf 32815693) (lf 12805191788590) (lf 32815693) (lf 32815693)) (node (lf 65918651) (lf 8175711867140104) (lf 65918651) (lf 65918651))) (node (node (lf 22051) (lf 13425308103726) (lf 22051) (lf 22051)) (node (lf 31325523653) (lf 17486992433176) (lf 31325523653) (lf 31325523653)) (node (lf 64342725) (lf 17349552955444) (lf 64342725) (lf 64342725)) (node (lf 131837) (lf 8597101312237588) (lf 131837) (lf 131837))) (node (node (lf 8468585999) (lf 16522781974624) (lf 8468585999) (lf 8468585999)) (node (lf 15187877449) (lf 17479744648220) (lf 15187877449) (lf 15187877449)) (node (lf 17349582640332) (lf 8953350598484044) (lf 17349582640332) (lf 17349582640332)) (node (lf 219447) (lf 6697971986495524) (lf 219447) (lf 219447)))))) (node (node (node (node (node (lf 4650039322884967428) (lf 217403) (lf 8386821859342372) (lf 4650039322884967428)) (node (lf 14914706987) (lf 17487010528368) (lf 14914706987) (lf 14914706987)) (node (lf 13040392777) (lf 16519547359260) (lf 13040392777) (lf 13040392777)) (node (lf 15195754063) (lf 8951426721556558) (lf 15195754063) (lf 15195754063))) (node (node (lf 53288587) (lf 209263) (lf 6909079025907754) (lf 53288587)) (node (lf 15717386773) (lf 15412515335184) (lf 15717386773) (lf 15717386773)) (node (lf 111315) (lf 7895889108576286) (lf 111315) (lf 111315)) (node (lf 34557239985) (lf 17622161227818) (lf 34557239985) (lf 34557239985))) (node (node (lf 47003283) (lf 21918923804) (lf 9020281221839932) (lf 47003283)) (node (lf 50165407) (lf 12805191785496) (lf 50165407) (lf 50165407)) (node (lf 66437853) (lf 14591905000494) (lf 66437853) (lf 66437853)) (node (lf 16807942717) (lf 6909211901459464) (lf 16807942717) (lf 16807942717))) (node (node (lf 84517) (lf 15419380908078) (lf 84517) (lf 84517)) (node (lf 31327621769) (lf 21220572188) (lf 31327621769) (lf 31327621769)) (node (lf 27577895) (lf 15420031537206) (lf 27577895) (lf 27577895)) (node (lf 131825) (lf 8597238751192084) (lf 131825) (lf 131825)))) (node (node (node (lf 9703941) (lf 211277) (lf 9023988852385828) (lf 9703941)) (node (lf 25681548967) (lf 19337852944) (lf 25681548967) (lf 25681548967)) (node (lf 30253883081) (lf 17345794844700) (lf 30253883081) (lf 30253883081)) (node (lf 34288819919) (lf 8954180064049264) (lf 34288819919) (lf 34288819919))) (node (node (lf 10611334667) (lf 219517) (lf 9023439901874218) (lf 10611334667)) (node (lf 5660817894048293930) (lf 8951006083193872) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 25473621) (lf 16516057685032) (lf 25473621) (lf 25473621)) (node (lf 16807930421) (lf 17620555333692) (lf 16807930421) (lf 16807930421))) (node (node (lf 14430743) (lf 28496930844) (lf 9023442317793340) (lf 14430743)) (node (lf 131773) (lf 32241641496) (lf 131773) (lf 131773)) (node (lf 6345578553394901072) (lf 8458291457857582) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 34021423805) (lf 6626775655276558) (lf 34021423805) (lf 34021423805))) (node (node (lf 30913938566) (lf 25007256630) (lf 30913938566) (lf 30913938566)) (node (lf 105037) (lf 27669319708) (lf 105037) (lf 105037)) (node (lf 6489131342348980264) (lf 7261749530628154) (lf 6489131342348980264) (lf 6489131342348980264)) (node (lf 208143) (lf 8390118246766612) (lf 208143) (lf 208143)))) (node (node (node (lf 10228231) (lf 218453) (lf 8597241167111206) (lf 10228231)) (node (lf 12869161) (lf 10877018848272) (lf 12869161) (lf 12869161)) (node (lf 8459670569720008) (lf 17475986542622) (lf 8459670569720008) (lf 8459670569720008)) (node (lf 15195757161) (lf 14523474927652) (lf 15195757161) (lf 15195757161))) (node (node (lf 23529856647) (lf 21915265040) (lf 9020142172272688) (lf 23529856647)) (node (lf 8809175004832938) (lf 27669313560) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 63059) (lf 17342305170472) (lf 63059) (lf 63059)) (node (lf 130807) (lf 7329637663262728) (lf 130807) (lf 130807))) (node (node (lf 49100435) (lf 21918936094) (lf 9023586199198828) (lf 49100435)) (node (lf 30791799493) (lf 15418152481816) (lf 30791799493) (lf 30791799493)) (node (lf 124647) (lf 8954171205679150) (lf 124647) (lf 124647)) (node (lf 34560931567) (lf 6274108103346196) (lf 34560931567) (lf 34560931567))) (node (node (lf 31590276779) (lf 14594750326842) (lf 31590276779) (lf 31590276779)) (node (lf 31867640517) (lf 17478134029340) (lf 31867640517) (lf 31867640517)) (node (lf 62773995) (lf 8459667458015290) (lf 62773995) (lf 62773995)) (node (lf 204069) (lf 6274522567693348) (lf 204069) (lf 204069)))) (node (node (node (lf 4758336132710927364) (lf 217441) (lf 8390120662685734) (lf 4758336132710927364)) (node (lf 7933291059) (lf 17474107494416) (lf 7933291059) (lf 7933291059)) (node (lf 6128983214411523092) (lf 7471889933956126) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 17343762993) (lf 14525086070822) (lf 17343762993) (lf 17343762993))) (node (node (lf 21242377) (lf 42757144) (lf 8316454993688626) (lf 21242377)) (node (lf 66419387) (lf 16513910193176) (lf 66419387) (lf 66419387)) (node (lf 104091) (lf 17482429013032) (lf 104091) (lf 104091)) (node (lf 33356411) (lf 6696731277808648) (lf 33356411) (lf 33356411))) (node (node (lf 8141329) (lf 25007256616) (lf 8141329) (lf 8141329)) (node (lf 102985) (lf 16520352668696) (lf 102985) (lf 102985)) (node (lf 28625445) (lf 17344721098804) (lf 28625445) (lf 28625445)) (node (lf 67501821) (lf 6696732888421396) (lf 67501821) (lf 67501821))) (node (node (lf 28604965) (lf 14595960645708) (lf 28604965) (lf 28604965)) (node (lf 8389164252632262) (lf 30089964572) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 6561611630829422668) (lf 8953350061613128) (lf 6561611630829422668) (lf 6561611630829422668)) (node (lf 198961) (lf 8315628480913444) (lf 198961) (lf 198961))))) (node (node (node (node (lf 83589) (lf 209815) (lf 9020278000614436) (lf 83589)) (node (lf 14914706959) (lf 19337850896) (lf 14914706959) (lf 14914706959)) (node (lf 15187876369) (lf 14595931543580) (lf 15187876369) (lf 15187876369)) (node (lf 17074804303) (lf 8882982122217550) (lf 17074804303) (lf 17074804303))) (node (node (lf 53813893) (lf 218023) (lf 8386822664648746) (lf 53813893)) (node (lf 8470160935) (lf 7894100523119632) (lf 8470160935) (lf 8470160935)) (node (lf 111255) (lf 8459663699918878) (lf 111255) (lf 111255)) (node (lf 9023792653377712) (lf 15972895346736) (lf 9023792653377712) (lf 9023792653377712))) (node (node (lf 11416121877) (lf 23396637724) (lf 8387374836385852) (lf 11416121877)) (node (lf 66944671) (lf 14591904996376) (lf 66944671) (lf 66944671)) (node (lf 17347430951116) (lf 7049679613228078) (lf 17347430951116) (lf 17347430951116)) (node (lf 6849983639568037948) (lf 6695220254615566) (lf 6849983639568037948) (lf 6849983639568037948))) (node (node (lf 43336836) (lf 17480965225518) (lf 43336836) (lf 43336836)) (node (lf 8177095005538440) (lf 14177439071260) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 64869095) (lf 15420568410166) (lf 64869095) (lf 64869095)) (node (lf 203659) (lf 8316450967156756) (lf 203659) (lf 203659)))) (node (node (node (lf 18106885) (lf 218445) (lf 6696735304340518) (lf 18106885)) (node (lf 32128196267) (lf 12801165244432) (lf 32128196267) (lf 32128196267)) (node (lf 30253883025) (lf 17484844941340) (lf 30253883025) (lf 30253883025)) (node (lf 34288293551) (lf 14522662278152) (lf 34288293551) (lf 34288293551))) (node (node (lf 4866635141830415366) (lf 213375) (lf 8175030041076784) (lf 4866635141830415366)) (node (lf 25685227187) (lf 8952243033784336) (lf 25685227187) (lf 25685227187)) (node (lf 25473561) (lf 27400366120) (lf 25473561) (lf 25473561)) (node (lf 13097123361892404) (lf 17624993693812) (lf 13097123361892404) (lf 13097123361892404))) (node (node (lf 21246059654) (lf 30115938332) (lf 8177093504442430) (lf 21246059654)) (node (lf 35395) (lf 26862447640) (lf 35395) (lf 35395)) (node (lf 17622443342032) (lf 8458428896812078) (lf 17622443342032) (lf 17622443342032)) (node (lf 9024618900863164) (lf 7331287736023054) (lf 9024618900863164) (lf 9024618900863164))) (node (node (lf 14103629349) (lf 28496930870) (lf 14103629349) (lf 14103629349)) (node (lf 11688643994620996) (lf 33855393820) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 63296231) (lf 8880230658773050) (lf 63296231) (lf 63296231)) (node (lf 217369) (lf 5992772710976548) (lf 217369) (lf 217369)))) (node (node (node (lf 43848327) (lf 214359) (lf 7331290957248550) (lf 43848327)) (node (lf 15179472425) (lf 7892176377756688) (lf 15179472425) (lf 15179472425)) (node (lf 8459670569193616) (lf 12803044304926) (lf 8459670569193616) (lf 8459670569193616)) (node (lf 15195755089) (lf 12941295122468) (lf 15195755089) (lf 15195755089))) (node (node (lf 7259957204161670) (lf 15415078076432) (lf 8386960908909616) (lf 7259957204161670)) (node (lf 8809174868251802) (lf 33855387672) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 6237280849675981850) (lf 14595394670632) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 64875241) (lf 8596275067897864) (lf 64875241) (lf 64875241))) (node (node (lf 9998691925767188) (lf 14044987168798) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 7473132551373956) (lf 14595394670616) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 120515) (lf 14043757704244) (lf 120515) (lf 120515)) (node (lf 34291441343) (lf 8174064210298900) (lf 34291441343) (lf 34291441343))) (node (node (lf 16103756350602) (lf 16518895689786) (lf 16103756350602) (lf 16103756350602)) (node (lf 8318658068976836) (lf 27400366108) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 65920747) (lf 7895344989902920) (lf 65920747) (lf 65920747)) (node (lf 200999) (lf 7330053738222628) (lf 200999) (lf 200999)))) (node (node (node (lf 19363335300) (lf 207203) (lf 6908254392180778) (lf 19363335300)) (node (lf 32527697042) (lf 7048850952969232) (lf 32527697042) (lf 32527697042)) (node (lf 8600134121530564) (lf 7472852006637598) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 32409246441) (lf 15348110221354) (lf 32409246441) (lf 32409246441))) (node (node (lf 46473871) (lf 26894700568) (lf 7331430006815794) (lf 46473871)) (node (lf 8471211551) (lf 13651992) (lf 8471211551) (lf 8471211551)) (node (lf 25475669) (lf 16522768597032) (lf 25475669) (lf 25475669)) (node (lf 66451187) (lf 8174887233413128) (lf 66451187) (lf 66451187))) (node (node (lf 25443857) (lf 30115938344) (lf 25443857) (lf 25443857)) (node (lf 11964549641) (lf 16521157978136) (lf 11964549641) (lf 11964549641)) (node (lf 62247653) (lf 17482429013044) (lf 62247653) (lf 62247653)) (node (lf 67501793) (lf 9018901463585812) (lf 67501793) (lf 67501793))) (node (node (lf 6589011495) (lf 14596229081166) (lf 6589011495) (lf 6589011495)) (node (lf 8389164117101710) (lf 13768878748700) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 34020383461) (lf 7895895282591820) (lf 34020383461) (lf 34020383461)) (node (lf 212277) (lf 6626916047021092) (lf 212277) (lf 212277))))) (node (node (node (node (lf 83591) (lf 202053) (lf 9021514951204900) (lf 83591)) (node (lf 23802500751) (lf 12801165242384) (lf 23802500751) (lf 23802500751)) (node (lf 15192072721) (lf 17482160576540) (lf 15192072721) (lf 15192072721)) (node (lf 6597710796860988462) (lf 8881883415887956) (lf 6597710796860988462) (lf 6597710796860988462))) (node (node (lf 53551242) (lf 215971) (lf 8316591358901290) (lf 53551242)) (node (lf 10915272581735446) (lf 7895062595801104) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 114375) (lf 8953344424468510) (lf 114375) (lf 114375)) (node (lf 64875251) (lf 17620552712242) (lf 64875251) (lf 64875251))) (node (node (lf 39134340) (lf 42757148) (lf 8388199470112828) (lf 39134340)) (node (lf 17480431525022) (lf 17478134029336) (lf 17480431525022) (lf 17480431525022)) (node (lf 48671) (lf 8879266975478830) (lf 48671) (lf 48671)) (node (lf 34023009005) (lf 6625951021549582) (lf 34023009005) (lf 34023009005))) (node (node (lf 30644978820) (lf 26886311988) (lf 30644978820) (lf 30644978820)) (node (lf 104011) (lf 17338547059740) (lf 104011) (lf 104011)) (node (lf 62770887) (lf 15421642156086) (lf 62770887) (lf 62770887)) (node (lf 198921) (lf 8175850916707348) (lf 198921) (lf 198921)))) (node (node (node (lf 51712645) (lf 215375) (lf 6697147621204006) (lf 51712645)) (node (lf 32123997839) (lf 14587878455312) (lf 32123997839) (lf 32123997839)) (node (lf 28105347729) (lf 11978407432222) (lf 28105347729) (lf 28105347729)) (node (lf 34288279215) (lf 15972884860936) (lf 34288279215) (lf 34288279215))) (node (node (lf 21378702983) (lf 221567) (lf 9019454977500208) (lf 21378702983)) (node (lf 25416259227) (lf 21214279704) (lf 25416259227) (lf 25416259227)) (node (lf 111317) (lf 33855399976) (lf 111317) (lf 111317)) (node (lf 66448101) (lf 6624850704607240) (lf 66448101) (lf 66448101))) (node (node (lf 9857674860046344) (lf 33865660444) (lf 8600955240108094) (lf 9857674860046344)) (node (lf 100933) (lf 30089964568) (lf 100933) (lf 100933)) (node (lf 58983) (lf 8458841213675566) (lf 58983) (lf 58983)) (node (lf 130687) (lf 9020137608869902) (lf 130687) (lf 130687))) (node (node (lf 6587435529) (lf 32263430198) (lf 6587435529) (lf 6587435529)) (node (lf 54893259) (lf 12805191785500) (lf 54893259) (lf 54893259)) (node (lf 32407669449) (lf 8880505536682042) (lf 32407669449) (lf 32407669449)) (node (lf 215325) (lf 6696460157996068) (lf 215325) (lf 215325)))) (node (node (node (lf 43855495) (lf 212315) (lf 8597928361883686) (lf 43855495)) (node (lf 29647377) (lf 11976528384016) (lf 29647377) (lf 29647377)) (node (lf 109267) (lf 16513910204446) (lf 109267) (lf 109267)) (node (lf 15195742769) (lf 15971281588260) (lf 15195742769) (lf 15195742769))) (node (node (lf 74257) (lf 21918923800) (lf 9020691928090672) (lf 74257)) (node (lf 16793237045) (lf 21220047896) (lf 16793237045) (lf 16793237045)) (node (lf 128733) (lf 17481623703592) (lf 128733) (lf 128733)) (node (lf 131829) (lf 6626087655197704) (lf 131829) (lf 131829))) (node (node (lf 5155429569463331854) (lf 16518888349726) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 101959) (lf 17481623703576) (lf 101959) (lf 101959)) (node (lf 100003) (lf 17479744648244) (lf 100003) (lf 100003)) (node (lf 9024755801373886) (lf 9018489146722324) (lf 9024755801373886) (lf 9024755801373886))) (node (node (lf 16015915) (lf 14045667956808) (lf 16015915) (lf 16015915)) (node (lf 6020685853485732934) (lf 32241641500) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 61707947) (lf 8458432386473032) (lf 61707947) (lf 61707947)) (node (lf 208167) (lf 8596691142857764) (lf 208167) (lf 208167)))) (node (node (node (lf 26881364614) (lf 204137) (lf 8385998030921770) (lf 26881364614)) (node (lf 8201201173) (lf 8878438315219984) (lf 8201201173) (lf 8201201173)) (node (lf 8600133718083732) (lf 7473126884546590) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 32409244369) (lf 14525355555882) (lf 32409244369) (lf 32409244369))) (node (node (lf 54862473) (lf 28505319448) (lf 8599304362041394) (lf 54862473)) (node (lf 17062196767) (lf 27669319704) (lf 17062196767) (lf 17062196767)) (node (lf 24422989) (lf 17486992433192) (lf 24422989) (lf 24422989)) (node (lf 66975467) (lf 8597237140579336) (lf 66975467) (lf 66975467))) (node (node (lf 25440785) (lf 23396640814) (lf 25440785) (lf 25440785)) (node (lf 5911824443228325896) (lf 17347405463576) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 64346853) (lf 16522768597044) (lf 64346853) (lf 64346853)) (node (lf 67501793) (lf 7330463907602452) (lf 67501793) (lf 67501793))) (node (node (lf 8468586023) (lf 15421668114516) (lf 8468586023) (lf 8468586023)) (node (lf 15187877453) (lf 15418152481820) (lf 15187877453) (lf 15187877453)) (node (lf 8882986311862476) (lf 8459669873934412) (lf 8882986311862476) (lf 8882986311862476)) (node (lf 210231) (lf 8315765919867940) (lf 210231) (lf 210231))))) (node (node (node (node (lf 99979) (lf 211273) (lf 8390120394250276) (lf 99979)) (node (lf 32124526247) (lf 16512031141904) (lf 32124526247) (lf 32124526247)) (node (lf 28105874121) (lf 17344989535260) (lf 28105874121) (lf 28105874121)) (node (lf 32409245359) (lf 8954176305952852) (lf 32409245359) (lf 32409245359))) (node (node (lf 10607664647) (lf 212349) (lf 8599303288299562) (lf 10607664647)) (node (lf 8471737899) (lf 8950868644239376) (lf 8471737899) (lf 8471737899)) (node (lf 102039) (lf 12805191785512) (lf 102039) (lf 102039)) (node (lf 65922739) (lf 16246165788732) (lf 65922739) (lf 65922739))) (node (node (lf 28493292676) (lf 26894700572) (lf 8600954971672636) (lf 28493292676)) (node (lf 97969) (lf 27400366104) (lf 97969) (lf 97969)) (node (lf 114335) (lf 8950597792862254) (lf 114335) (lf 114335)) (node (lf 34560400093) (lf 8314938333350926) (lf 34560400093) (lf 34560400093))) (node (node (lf 5299825684776764422) (lf 30115938356) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 61709003) (lf 14176284) (lf 61709003) (lf 61709003)) (node (lf 119401) (lf 16522768597046) (lf 119401) (lf 119401)) (node (lf 197903) (lf 9020275853130772) (lf 197903) (lf 197903)))) (node (node (node (lf 43330181) (lf 211285) (lf 9019316196368422) (lf 43330181)) (node (lf 8385998717799566) (lf 17474107488272) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 32405562057) (lf 14039999598622) (lf 32405562057) (lf 32405562057)) (node (lf 8953355324464302) (lf 15346766466084) (lf 8953355324464302) (lf 8953355324464302))) (node (node (lf 27824824975) (lf 21915252752) (lf 8175717235849264) (lf 27824824975)) (node (lf 33738815147) (lf 14170136) (lf 33738815147) (lf 33738815147)) (node (lf 47691) (lf 30089964584) (lf 47691) (lf 47691)) (node (lf 17350255036628) (lf 6203737748031496) (lf 17350255036628) (lf 17350255036628))) (node (node (lf 15482395) (lf 11979107884062) (lf 9023580025183294) (lf 15482395)) (node (lf 5840189336398889988) (lf 13768878748696) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 124645) (lf 8881878315614254) (lf 124645) (lf 124645)) (node (lf 6886012574028577854) (lf 9023436143777806) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 87595) (lf 34142485558) (lf 87595) (lf 87595)) (node (lf 31864494789) (lf 14591904996380) (lf 31864494789) (lf 31864494789)) (node (lf 120427) (lf 7895892866672698) (lf 120427) (lf 120427)) (node (lf 217375) (lf 8385310030842916) (lf 217375) (lf 217375)))) (node (node (node (lf 9804456457) (lf 207763) (lf 9020278269049894) (lf 9804456457)) (node (lf 63267503) (lf 14587878461456) (lf 63267503) (lf 63267503)) (node (lf 109141) (lf 14589757516830) (lf 109141) (lf 109141)) (node (lf 17343765073) (lf 17620549042212) (lf 17343765073) (lf 17343765073))) (node (node (lf 12853775) (lf 23396637720) (lf 9023440707180592) (lf 12853775)) (node (lf 16017949) (lf 14039999593496) (lf 16017949) (lf 16017949)) (node (lf 108235) (lf 17344721098792) (lf 108235) (lf 108235)) (node (lf 131817) (lf 8385306272746504) (lf 131817) (lf 131817))) (node (node (lf 15281266963598) (lf 23396637736) (lf 15281266963598) (lf 15281266963598)) (node (lf 60661447) (lf 17344721098776) (lf 60661447) (lf 60661447)) (node (lf 30724709) (lf 17344184225844) (lf 30724709) (lf 30724709)) (node (lf 17347443297) (lf 9018626585676820) (lf 17347443297) (lf 17347443297))) (node (node (lf 28604971) (lf 17344202864712) (lf 28604971) (lf 28604971)) (node (lf 6020685853350202382) (lf 26862447644) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 16806894157) (lf 8951425916250184) (lf 16806894157) (lf 16806894157)) (node (lf 215341) (lf 6697147352768548) (lf 215341) (lf 215341)))) (node (node (node (lf 79499) (lf 207213) (lf 6697285597029418) (lf 79499)) (node (lf 15717393941) (lf 14175560034320) (lf 15717393941) (lf 15717393941)) (node (lf 60999) (lf 7473264323501086) (lf 60999) (lf 60999)) (node (lf 32408720049) (lf 16246161070122) (lf 32408720049) (lf 32408720049))) (node (node (lf 39660179) (lf 32263430168) (lf 9023990731434034) (lf 39660179)) (node (lf 17062190623) (lf 33855393816) (lf 17062190623) (lf 17062190623)) (node (lf 24418845) (lf 13767268132910) (lf 24418845) (lf 24418845)) (node (lf 8954181570909370) (lf 8316449356544008) (lf 8954181570909370) (lf 8954181570909370))) (node (node (lf 84643) (lf 13770113454126) (lf 84643) (lf 84643)) (node (lf 31325523593) (lf 17488603052056) (lf 31325523593) (lf 31325523593)) (node (lf 64342693) (lf 17486992433204) (lf 64342693) (lf 64342693)) (node (lf 34560402145) (lf 9019313780449300) (lf 34560402145) (lf 34560402145))) (node (node (lf 14911036943) (lf 17347415701600) (lf 14911036943) (lf 14911036943)) (node (lf 10892382737) (lf 14045636759580) (lf 10892382737) (lf 10892382737)) (node (lf 17349179197644) (lf 8954175232211020) (lf 17349179197644) (lf 17349179197644)) (node (lf 220471) (lf 6909078220601380) (lf 220471) (lf 220471)))))) (node (node (node (node (node (lf 69253) (lf 219451) (lf 8597928093448228) (lf 69253)) (node (lf 14910510607) (lf 17488621141116) (lf 14910510607) (lf 14910510607)) (node (lf 15187876425) (lf 17344184225820) (lf 15187876425) (lf 15187876425)) (node (lf 17075330639) (lf 8459670142369870) (lf 17075330639) (lf 17075330639))) (node (node (lf 44906123) (lf 211313) (lf 7331291494119466) (lf 44906123)) (node (lf 10840916898629652) (lf 16512031157264) (lf 10840916898629652) (lf 10840916898629652)) (node (lf 114393) (lf 8458839066191902) (lf 114393) (lf 114393)) (node (lf 9023792654438608) (lf 14525088692272) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 7400970914441363) (lf 26213891100) (lf 7331843665856572) (lf 7400970914441363)) (node (lf 66944699) (lf 13767268129816) (lf 66944699) (lf 66944699)) (node (lf 58043085) (lf 15416541867054) (lf 58043085) (lf 58043085)) (node (lf 6849983639570143324) (lf 9020274242518024) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 13914661) (lf 16518892544046) (lf 13914661) (lf 13914661)) (node (lf 31329718921) (lf 12803044293660) (lf 31329718921) (lf 31329718921)) (node (lf 29150791) (lf 16519547359286) (lf 29150791) (lf 29150791)) (node (lf 131809) (lf 9019451219403796) (lf 131809) (lf 131809)))) (node (node (node (lf 18092549) (lf 212301) (lf 6204154091426854) (lf 18092549)) (node (lf 23533014671) (lf 11976528377872) (lf 23533014671) (lf 23533014671)) (node (lf 32401366729) (lf 17483234322460) (lf 32401366729) (lf 32401366729)) (node (lf 34288819887) (lf 14521856968712) (lf 34288819887) (lf 34288819887))) (node (node (lf 10611334663) (lf 221565) (lf 9023989657692202) (lf 10611334663)) (node (lf 5660817894048293914) (lf 7895887229528080) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 23374409) (lf 17340694551592) (lf 23374409) (lf 23374409)) (node (lf 15729994293) (lf 17622165946428) (lf 15729994293) (lf 15729994293))) (node (node (lf 14433815) (lf 28476212764) (lf 9023579756747836) (lf 14433815)) (node (lf 67467953) (lf 33855399960) (lf 67467953) (lf 67467953)) (node (lf 9022690991124688) (lf 8880503926069294) (lf 9022690991124688) (lf 9022690991124688)) (node (lf 34019326653) (lf 6626913094231054) (lf 34019326653) (lf 34019326653))) (node (node (lf 15828877395078) (lf 26894700598) (lf 15828877395078) (lf 15828877395078)) (node (lf 14651005509) (lf 28476198940) (lf 14651005509) (lf 14651005509)) (node (lf 12673603213496360) (lf 7472855764734010) (lf 12673603213496360) (lf 12673603213496360)) (node (lf 206101) (lf 9023436949084180) (lf 206101) (lf 206101)))) (node (node (node (lf 10231303) (lf 221525) (lf 9019453635322918) (lf 10231303)) (node (lf 12869137) (lf 6555170228419600) (lf 12869137) (lf 12869137)) (node (lf 7895689420968080) (lf 11978409008158) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 17343766125) (lf 12116664541220) (lf 17343766125) (lf 17343766125))) (node (node (lf 27824823943) (lf 12803737941008) (lf 7331429738380336) (lf 27824823943)) (node (lf 8809175004832922) (lf 28476192792) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 63051) (lf 17479744648232) (lf 63051) (lf 63051)) (node (lf 126695) (lf 8174062599686152) (lf 126695) (lf 126695))) (node (node (lf 49100427) (lf 26213903390) (lf 49100427) (lf 49100427)) (node (lf 30791801541) (lf 16517668303896) (lf 30791801541) (lf 30791801541)) (node (lf 118467) (lf 24979729460) (lf 118467) (lf 118467)) (node (lf 34560931519) (lf 6625951826855956) (lf 34560931519) (lf 34560931519))) (node (node (lf 31590274699) (lf 15418170064954) (lf 31590274699) (lf 31590274699)) (node (lf 58038981) (lf 14182428) (lf 58038981) (lf 58038981)) (node (lf 65919723) (lf 8881879926227002) (lf 65919723) (lf 65919723)) (node (lf 207141) (lf 6626366291203108) (lf 207141) (lf 207141)))) (node (node (node (lf 4758337232222555140) (lf 218465) (lf 6274935689863210) (lf 4758337232222555140)) (node (lf 32664020627) (lf 11976529959952) (lf 32664020627) (lf 32664020627)) (node (lf 6128983214008076308) (lf 7894102402167838) (lf 6128983214008076308) (lf 6128983214008076308)) (node (lf 15194169905) (lf 15349719791654) (lf 15194169905) (lf 15194169905))) (node (node (lf 10884489737) (lf 51145752) (lf 8386823738390578) (lf 10884489737)) (node (lf 66157242) (lf 17338547059736) (lf 66157242) (lf 66157242)) (node (lf 128667) (lf 15421642156072) (lf 128667) (lf 128667)) (node (lf 32831035) (lf 8315212405953544) (lf 32831035) (lf 32831035))) (node (node (lf 25443869) (lf 26221245480) (lf 25443869) (lf 25443869)) (node (lf 9816541705) (lf 17344989535256) (lf 9816541705) (lf 9816541705)) (node (lf 30722629) (lf 15420836846644) (lf 30722629) (lf 30722629)) (node (lf 34560932577) (lf 8315214016566292) (lf 34560932577) (lf 34560932577))) (node (node (lf 20630354288682) (lf 16520106008652) (lf 20630354288682) (lf 20630354288682)) (node (lf 7825252091006094) (lf 32241642524) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 34020383467) (lf 8954174695340104) (lf 34020383467) (lf 34020383467)) (node (lf 203057) (lf 8385997225615396) (lf 203057) (lf 203057))))) (node (node (node (node (lf 99973) (lf 222127) (lf 9020690317477924) (lf 99973)) (node (lf 5444222897855681574) (lf 11976528375824) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 15192072777) (lf 15420568410140) (lf 15192072777) (lf 15192072777)) (node (lf 17074789935) (lf 8953350866919502) (lf 17074789935) (lf 17074789935))) (node (node (lf 37819524) (lf 205173) (lf 8597928898754602) (lf 37819524)) (node (lf 15988452903) (lf 8879262948946960) (lf 15988452903) (lf 15988452903)) (node (lf 108231) (lf 8881876168130590) (lf 108231) (lf 108231)) (node (lf 9023792384942256) (lf 16246162642992) (lf 9023792384942256) (lf 9023792384942256))) (node (node (lf 11422413333) (lf 26218093596) (lf 9020693538703420) (lf 11422413333)) (node (lf 25684696735) (lf 15416541862936) (lf 25684696735) (lf 25684696735)) (node (lf 49759) (lf 7190417102631982) (lf 49759) (lf 49759)) (node (lf 6849877879488034876) (lf 5851894829828110) (lf 6849877879488034876) (lf 6849877879488034876))) (node (node (lf 59853474) (lf 42757172) (lf 59853474) (lf 59853474)) (node (lf 8177644761352328) (lf 14589757504540) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 61198023) (lf 16520084232246) (lf 61198023) (lf 61198023)) (node (lf 206083) (lf 8386819711858708) (lf 206083) (lf 206083)))) (node (node (node (lf 70277) (lf 221517) (lf 9018903879504934) (lf 70277)) (node (lf 32123999887) (lf 13763241588752) (lf 32123999887) (lf 32123999887)) (node (lf 32401366673) (lf 17349552955420) (lf 32401366673) (lf 32401366673)) (node (lf 34288291535) (lf 15348101308424) (lf 34288291535) (lf 34288291535))) (node (node (lf 21378702987) (lf 215423) (lf 8315767530480688) (lf 21378702987)) (node (lf 25685227179) (lf 8882973800718352) (lf 25685227179) (lf 25685227179)) (node (lf 23368217) (lf 28476205096) (lf 23368217) (lf 23368217)) (node (lf 66448115) (lf 6624438387743752) (lf 66448115) (lf 66448115))) (node (node (lf 6565385) (lf 32241632796) (lf 8317830993846334) (lf 6565385)) (node (lf 101059) (lf 27400367128) (lf 101059) (lf 101059)) (node (lf 17622443339984) (lf 8880641365023790) (lf 17622443339984) (lf 17622443339984)) (node (lf 9024618898766012) (lf 8175712672446478) (lf 9024618898766012) (lf 9024618898766012))) (node (node (lf 6587436553) (lf 28505319478) (lf 6587436553) (lf 6587436553)) (node (lf 11688645606021706) (lf 34124353564) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 32407670473) (lf 8950599403475002) (lf 32407670473) (lf 32407670473)) (node (lf 218393) (lf 6203878945082404) (lf 218393) (lf 218393)))) (node (node (node (lf 52236935) (lf 217431) (lf 8175715893671974) (lf 52236935)) (node (lf 15179472401) (lf 8455126335372304) (lf 15179472401) (lf 15179472401)) (node (lf 43603) (lf 14039999604766) (lf 43603) (lf 43603)) (node (lf 15195755057) (lf 14525085546532) (lf 15195755057) (lf 15195755057))) (node (node (lf 7259959083474570) (lf 15419373043728) (lf 8598067143015472) (lf 7259959083474570)) (node (lf 96829) (lf 34124347416) (lf 96829) (lf 96829)) (node (lf 114397) (lf 15420031537192) (lf 114397) (lf 114397)) (node (lf 126709) (lf 9018487536109576) (lf 126709) (lf 126709))) (node (node (lf 81439) (lf 14594742986782) (lf 81439) (lf 81439)) (node (lf 8036082504795268) (lf 15420031537176) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 120483) (lf 15418152481844) (lf 120483) (lf 120483)) (node (lf 9024756340350174) (lf 8314801699702804) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 16105366963338) (lf 17342315427898) (lf 16105366963338) (lf 16105366963338)) (node (lf 106063) (lf 27669325852) (lf 106063) (lf 106063)) (node (lf 62772939) (lf 8458294947518536) (lf 62772939) (lf 62772939)) (node (lf 202023) (lf 8174478674646052) (lf 202023) (lf 202023)))) (node (node (node (lf 13763258682500) (lf 199017) (lf 7330466860392490) (lf 13763258682500)) (node (lf 16655124874386) (lf 7189588442373136) (lf 16655124874386) (lf 16655124874386)) (node (lf 7755433910044820) (lf 8458014432464926) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 34557255405) (lf 14523744937002) (lf 34557255405) (lf 34557255405))) (node (node (lf 54862479) (lf 27431573528) (lf 8175854943239218) (lf 54862479)) (node (lf 17062196791) (lf 14176280) (lf 17062196791) (lf 17062196791)) (node (lf 25475661) (lf 17347405463592) (lf 25475661) (lf 25475661)) (node (lf 66451179) (lf 8315624722817032) (lf 66451179) (lf 66451179))) (node (node (lf 7614993) (lf 32255041576) (lf 7614993) (lf 7614993)) (node (lf 14112033289) (lf 17345794844696) (lf 14112033289) (lf 14112033289)) (node (lf 64344805) (lf 15421642156084) (lf 64344805) (lf 64344805)) (node (lf 131839) (lf 6274932737073172) (lf 131839) (lf 131839))) (node (node (lf 8468586027) (lf 15420862808142) (lf 8468586027) (lf 8468586027)) (node (lf 107089) (lf 14043757704220) (lf 107089) (lf 107089)) (node (lf 32408718029) (lf 8458845240207436) (lf 32408718029) (lf 32408718029)) (node (lf 214325) (lf 6697284791723044) (lf 214325) (lf 214325))))) (node (node (node (node (lf 99975) (lf 204101) (lf 8319476771639332) (lf 99975)) (node (lf 32124526251) (lf 14038120542224) (lf 32124526251) (lf 32124526251)) (node (lf 6056784125626454032) (lf 14596199980060) (lf 6056784125626454032) (lf 6056784125626454032)) (node (lf 6597710796859939886) (lf 8952252160589908) (lf 6597710796859939886) (lf 6597710796859939886))) (node (node (lf 53548164) (lf 199555) (lf 8386960103603242) (lf 53548164)) (node (lf 10915272581729302) (lf 8458012553416720) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 126687) (lf 8954169058195486) (lf 126687) (lf 126687)) (node (lf 65923827) (lf 17622163324978) (lf 65923827) (lf 65923827))) (node (node (lf 28493292676) (lf 51145756) (lf 9021518172430396) (lf 28493292676)) (node (lf 97981) (lf 14182424) (lf 97981) (lf 97981)) (node (lf 115423) (lf 7472854154121262) (lf 115423) (lf 115423)) (node (lf 34023008957) (lf 8314800894396430) (lf 34023008957) (lf 34023008957))) (node (node (lf 85543) (lf 27691621428) (lf 85543) (lf 85543)) (node (lf 20748875) (lf 17475986537500) (lf 20748875) (lf 20748875)) (node (lf 62770855) (lf 16521157978166) (lf 62770855) (lf 62770855)) (node (lf 201993) (lf 8316588406111252) (lf 201993) (lf 201993)))) (node (node (node (lf 76421) (lf 216399) (lf 8174891259944998) (lf 76421)) (node (lf 32128196239) (lf 15412515321872) (lf 32128196239) (lf 32128196239)) (node (lf 32405562061) (lf 21220053022) (lf 32405562061) (lf 32405562061)) (node (lf 8953355324476622) (lf 14522663851022) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 23526186631) (lf 205185) (lf 6697973597108272) (lf 23526186631)) (node (lf 33738290859) (lf 10500120) (lf 33738290859) (lf 33738290859)) (node (lf 59093705) (lf 34124359720) (lf 59093705) (lf 59093705)) (node (lf 66448085) (lf 8595175556261896) (lf 66448085) (lf 66448085))) (node (node (lf 79387) (lf 33874049052) (lf 9023167708319806) (lf 79387)) (node (lf 11428729413) (lf 32241642520) (lf 11428729413) (lf 11428729413)) (node (lf 6381115388755739682) (lf 8881053681887278) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 17347440239) (lf 8317824551395342) (lf 17347440239) (lf 17347440239))) (node (node (lf 14105727525) (lf 33865660470) (lf 14105727525) (lf 14105727525)) (node (lf 31863445189) (lf 13767268129820) (lf 31863445189) (lf 31863445189)) (node (lf 61197001) (lf 7473268081597498) (lf 61197001) (lf 61197001)) (node (lf 217373) (lf 7329778860313636) (lf 217373) (lf 217373)))) (node (node (node (lf 52252295) (lf 215387) (lf 9020140830095398) (lf 52252295)) (node (lf 15179469329) (lf 19341004816) (lf 15179469329) (lf 15179469329)) (node (lf 108227) (lf 17338547071006) (lf 108227) (lf 108227)) (node (lf 17343765097) (lf 15972892200996) (lf 17343765097) (lf 17343765097))) (node (node (lf 4464137) (lf 26213891096) (lf 8599304093605936) (lf 4464137)) (node (lf 16021021) (lf 21220572184) (lf 16021021) (lf 16021021)) (node (lf 113307) (lf 14595931543592) (lf 113307) (lf 113307)) (node (lf 64344793) (lf 6696456399899656) (lf 64344793) (lf 64344793))) (node (node (lf 25677344399) (lf 17339227109406) (lf 25677344399) (lf 25677344399)) (node (lf 20746823) (lf 14595931543576) (lf 20746823) (lf 20746823)) (node (lf 8530729332999330) (lf 14183076237364) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 8989227831901374) (lf 6274245542300692) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 28598827) (lf 14183106911304) (lf 28598827) (lf 28598827)) (node (lf 6020121941324106766) (lf 33855399964) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 8812479994762410) (lf 8951013599386696) (lf 8812479994762410) (lf 8812479994762410)) (node (lf 197931) (lf 9018903611069476) (lf 197931) (lf 197931)))) (node (node (node (lf 26881364612) (lf 207209) (lf 8597104265027626) (lf 26881364612)) (node (lf 15719492147) (lf 8948807059921936) (lf 15719492147) (lf 15719492147)) (node (lf 45639) (lf 8458289310373918) (lf 45639) (lf 45639)) (node (lf 32409244337) (lf 14526160865322) (lf 32409244337) (lf 32409244337))) (node (node (lf 54878865) (lf 30107549720) (lf 9021516830253106) (lf 54878865)) (node (lf 8470158879) (lf 28476198936) (lf 8470158879) (lf 8470158879)) (node (lf 32815701) (lf 17488603052072) (lf 32815701) (lf 32815701)) (node (lf 66975419) (lf 6909074462504968) (lf 66975419) (lf 66975419))) (node (node (lf 18979) (lf 23396641838) (lf 18979) (lf 18979)) (node (lf 5912387943877872648) (lf 17484844941336) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 62245573) (lf 17347405463604) (lf 62245573) (lf 62245573)) (node (lf 67500785) (lf 8315626333429780) (lf 67500785) (lf 67500785))) (node (node (lf 6589009423) (lf 17345813477460) (lf 6589009423) (lf 6589009423)) (node (lf 10892384785) (lf 16517668303900) (lf 10892384785) (lf 10892384785)) (node (lf 17349582640356) (lf 8881882342146124) (lf 17349582640356) (lf 17349582640356)) (node (lf 213303) (lf 8597240898675748) (lf 213303) (lf 213303))))) (node (node (node (node (lf 83603) (lf 213321) (lf 8601226628356132) (lf 83603)) (node (lf 25682075279) (lf 17336668008464) (lf 25682075279) (lf 25682075279)) (node (lf 30253883085) (lf 17482429013020) (lf 30253883085) (lf 30253883085)) (node (lf 34288819943) (lf 8882984538136672) (lf 34288819943) (lf 34288819943))) (node (node (lf 6316368399) (lf 213919) (lf 9021515756511274) (lf 6316368399)) (node (lf 8202774059) (lf 7895474912664592) (lf 8202774059) (lf 8202774059)) (node (lf 126615) (lf 13767268129832) (lf 126615) (lf 126615)) (node (lf 8813030826419378) (lf 16243057802812) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 55650948) (lf 27431573532) (lf 9023167439884348) (lf 55650948)) (node (lf 131775) (lf 27669325848) (lf 131775) (lf 131775)) (node (lf 115297) (lf 7262022797924398) (lf 115297) (lf 115297)) (node (lf 34560400061) (lf 6204150870201358) (lf 34560400061) (lf 34560400061))) (node (node (lf 23397745798) (lf 32255041588) (lf 23397745798) (lf 23397745798)) (node (lf 61710027) (lf 24979722268) (lf 61710027) (lf 61710027)) (node (lf 15194165801) (lf 17347405463606) (lf 15194165801) (lf 15194165801)) (node (lf 200975) (lf 8598475701782548) (lf 200975) (lf 200975)))) (node (node (node (lf 51718789) (lf 212309) (lf 6626916315456550) (lf 51718789)) (node (lf 8386960926004366) (lf 10877015178256) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 30253879953) (lf 15414394376222) (lf 30253879953) (lf 30253879953)) (node (lf 8953355323415726) (lf 14522669618212) (lf 8953355323415726) (lf 8953355323415726))) (node (node (lf 27829019279) (lf 26210220048) (lf 8316454725253168) (lf 27829019279)) (node (lf 25145726619) (lf 24979716120) (lf 25145726619) (lf 25145726619)) (node (lf 63069) (lf 34124360744) (lf 63069) (lf 63069)) (node (lf 126583) (lf 6274106492733448) (lf 126583) (lf 126583))) (node (node (lf 41760403) (lf 13423693290526) (lf 8390124689217604) (lf 41760403)) (node (lf 5840189336935760900) (lf 14043757704216) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 117443) (lf 8952247060316206) (lf 117443) (lf 117443)) (node (lf 6886012574026480702) (lf 5851895635134484) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 15490603) (lf 13768902611002) (lf 15490603) (lf 15490603)) (node (lf 54893253) (lf 15416541862940) (lf 54893253) (lf 54893253)) (node (lf 29153899) (lf 8458842824288314) (lf 29153899) (lf 29153899)) (node (lf 218399) (lf 8596416264948772) (lf 218399) (lf 218399)))) (node (node (node (lf 9808650761) (lf 211297) (lf 8177090283216934) (lf 9808650761)) (node (lf 32392961681) (lf 15412515328016) (lf 32392961681) (lf 32392961681)) (node (lf 15725791765) (lf 15414394383390) (lf 15725791765) (lf 15725791765)) (node (lf 17343765041) (lf 17622159654948) (lf 17343765041) (lf 17343765041))) (node (node (lf 21242383) (lf 26218093592) (lf 9023990462998576) (lf 21242383)) (node (lf 32799285) (lf 14177439071256) (lf 32799285) (lf 32799285)) (node (lf 128723) (lf 17482160576552) (lf 128723) (lf 128723)) (node (lf 119513) (lf 9018624975064072) (lf 119513) (lf 119513))) (node (node (lf 15281266961550) (lf 42756136) (lf 15281266961550) (lf 15281266961550)) (node (lf 54365831) (lf 17482160576536) (lf 54365831) (lf 54365831)) (node (lf 27576901) (lf 17481623703604) (lf 27576901) (lf 27576901)) (node (lf 17347437153) (lf 6204151675507732) (lf 17347437153) (lf 17347437153))) (node (node (lf 16015909) (lf 17481641819208) (lf 16015909) (lf 16015909)) (node (lf 32132931215) (lf 27400367132) (lf 32132931215) (lf 32132931215)) (node (lf 32825965) (lf 8459669337063496) (lf 32825965) (lf 32825965)) (node (lf 216365) (lf 6908253586874404) (lf 216365) (lf 216365)))) (node (node (node (lf 87691) (lf 197999) (lf 8315766725174314) (lf 87691)) (node (lf 8201194005) (lf 15412515334160) (lf 8201194005) (lf 8201194005)) (node (lf 36375) (lf 7895476791712798) (lf 36375) (lf 36375)) (node (lf 34557254321) (lf 16247771682858) (lf 34557254321) (lf 34557254321))) (node (node (lf 40708755) (lf 33874049048) (lf 7331431348993084) (lf 40708755)) (node (lf 11197297449266222) (lf 34124353560) (lf 11197297449266222) (lf 11197297449266222)) (node (lf 32815645) (lf 14591904999470) (lf 32815645) (lf 32815645)) (node (lf 129661) (lf 8386818101245960) (lf 129661) (lf 129661))) (node (node (lf 85667) (lf 14044991363118) (lf 85667) (lf 85667)) (node (lf 31327621829) (lf 21216902172) (lf 31327621829) (lf 31327621829)) (node (lf 60132005) (lf 17488603052084) (lf 60132005) (lf 60132005)) (node (lf 67500785) (lf 6626913899537428) (lf 67500785) (lf 67500785))) (node (node (lf 8468059687) (lf 17347424090208) (lf 8468059687) (lf 8468059687)) (node (lf 15192072783) (lf 14183076237340) (lf 15192072783) (lf 15192072783)) (node (lf 17349582637260) (lf 7895895551027278) (lf 17349582637260) (lf 17349582637260)) (node (lf 210235) (lf 7331290688813092) (lf 210235) (lf 210235)))))) (node (node (node (node (node (lf 71301) (lf 220475) (lf 9020140561659940) (lf 71301)) (node (lf 14914706983) (lf 19334705168) (lf 14914706983) (lf 14914706983)) (node (lf 15192072781) (lf 17481623703580) (lf 15192072781) (lf 15192072781)) (node (lf 17075330607) (lf 8881882610581582) (lf 17075330607) (lf 17075330607))) (node (node (lf 53302923) (lf 213361) (lf 8175716430542890) (lf 53302923)) (node (lf 10844766129644564) (lf 17336668023824) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 111303) (lf 8881051534403614) (lf 111303) (lf 111303)) (node (lf 9023792654438576) (lf 15349722413104) (lf 9023792654438576) (lf 9023792654438576))) (node (node (lf 76309) (lf 42749980) (lf 8176268602279996) (lf 76309)) (node (lf 50159263) (lf 14042147085336) (lf 50159263) (lf 50159263)) (node (lf 66435797) (lf 17340694555694) (lf 66435797) (lf 66435797)) (node (lf 6849983639570143292) (lf 8177086256685064) (lf 6849983639570143292) (lf 6849983639570143292))) (node (node (lf 13912581) (lf 17340704815150) (lf 13912581) (lf 13912581)) (node (lf 8177645701663940) (lf 13765120637980) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 29150759) (lf 17344184225846) (lf 29150759) (lf 29150759)) (node (lf 67494625) (lf 6697969839011860) (lf 67494625) (lf 67494625)))) (node (node (node (lf 9710085) (lf 215373) (lf 6274522836128806) (lf 9710085)) (node (lf 32123999911) (lf 19340998672) (lf 32123999911) (lf 32123999911)) (node (lf 28105872017) (lf 16522768597020) (lf 28105872017) (lf 28105872017)) (node (lf 32409231023) (lf 15346490689544) (lf 32409231023) (lf 32409231023))) (node (node (lf 10615537167) (lf 210303) (lf 6626917657633840) (lf 10615537167)) (node (lf 5660817894048289818) (lf 8459661820870672) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 23374361) (lf 17478134029352) (lf 23374361) (lf 23374361)) (node (lf 13097123365570612) (lf 17623895038035) (lf 13097123365570612) (lf 13097123365570612))) (node (node (lf 41758355) (lf 28505319452) (lf 9023992073611324) (lf 41758355)) (node (lf 131761) (lf 34124359704) (lf 131761) (lf 131761)) (node (lf 15491736383696) (lf 8950872670771246) (lf 15491736383696) (lf 15491736383696)) (node (lf 9024618900871388) (lf 6697969033705486) (lf 9024618900871388) (lf 9024618900871388))) (node (node (lf 6587436581) (lf 27431573558) (lf 6587436581) (lf 6587436581)) (node (lf 5984586550283113540) (lf 30089957404) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 12674084653010984) (lf 7895068232945722) (lf 12674084653010984) (lf 12674084653010984)) (node (lf 211225) (lf 9023574388038676) (lf 211225) (lf 211225)))) (node (node (node (lf 37556871) (lf 210263) (lf 6697972254930982) (lf 37556871)) (node (lf 29647407) (lf 7047751441333264) (lf 29647407) (lf 29647407)) (node (lf 8459670569719952) (lf 7893277768440862) (lf 8459670569719952) (lf 8459670569719952)) (node (lf 15195757137) (lf 15348108648484) (lf 15195757137) (lf 15195757137))) (node (node (lf 27829026447) (lf 13770105589776) (lf 8175854674803760) (lf 27829026447)) (node (lf 8809175004828826) (lf 30089951256) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 38427) (lf 14045636759592) (lf 38427) (lf 38427)) (node (lf 66973427) (lf 8314800089090056) (lf 66973427) (lf 66973427))) (node (node (lf 12803069781130) (lf 13425303909406) (lf 12803069781130) (lf 12803069781130)) (node (lf 28642216581) (lf 17342305170456) (lf 28642216581) (lf 28642216581)) (node (lf 118435) (lf 30089964596) (lf 118435) (lf 118435)) (node (lf 34560925375) (lf 6696320571557908) (lf 34560925375) (lf 34560925375))) (node (node (lf 12805221467274) (lf 15419384053818) (lf 12805221467274) (lf 12805221467274)) (node (lf 62233285) (lf 24979728412) (lf 62233285) (lf 62233285)) (node (lf 62248651) (lf 8952248670928954) (lf 62248651) (lf 62248651)) (node (lf 208165) (lf 6696735035905060) (lf 208165) (lf 208165)))) (node (node (node (lf 4758337233296296964) (lf 220075) (lf 6626779413372970) (lf 4758337233296296964)) (node (lf 25011504274) (lf 11976530484240) (lf 25011504274) (lf 25011504274)) (node (lf 32941386389) (lf 8457052359783454) (lf 32941386389) (lf 32941386389)) (node (lf 17343750705) (lf 15972892725286) (lf 17343750705) (lf 17343750705))) (node (node (lf 21258769) (lf 25007256600) (lf 8597929972496434) (lf 21258769)) (node (lf 97855) (lf 17475986537496) (lf 97855) (lf 97855)) (node (lf 8811378329097370) (lf 16521157978152) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 33355323) (lf 6626774849970184) (lf 33355323) (lf 33355323))) (node (node (lf 8139281) (lf 27700010024) (lf 8139281) (lf 8139281)) (node (lf 14114132549) (lf 17482429013016) (lf 14114132549) (lf 14114132549)) (node (lf 30722597) (lf 16520352668724) (lf 30722597) (lf 30722597)) (node (lf 67501821) (lf 8385582761268244) (lf 67501821) (lf 67501821))) (node (node (lf 20630354288676) (lf 17344739735628) (lf 20630354288676) (lf 20630354288676)) (node (lf 8389164252632206) (lf 33855400988) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 32408721101) (lf 7895482965728332) (lf 32408721101) (lf 32408721101)) (node (lf 207153) (lf 8597103459721252) (lf 207153) (lf 207153))))) (node (node (node (node (lf 71303) (lf 198981) (lf 8177090014781476) (lf 71303)) (node (lf 23802500775) (lf 19340996624) (lf 23802500775) (lf 23802500775)) (node (lf 13040390673) (lf 16520084232220) (lf 13040390673) (lf 13040390673)) (node (lf 6597710796861000750) (lf 8954175500646478) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 27418236036) (lf 207221) (lf 9020141366966314) (lf 27418236036)) (node (lf 10911423350197270) (lf 7261743893483536) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 126675) (lf 8952244912832542) (lf 126675) (lf 126675)) (node (lf 124531) (lf 16247773255728) (lf 124531) (lf 124531))) (node (node (lf 11422415381) (lf 42756124) (lf 8177093236006972) (lf 11422415381)) (node (lf 34275686063) (lf 16516057685016) (lf 34275686063) (lf 34275686063)) (node (lf 48719) (lf 7471892081439790) (lf 48719) (lf 48719)) (node (lf 6849983638762731580) (lf 5992632319232014) (lf 6849983638762731580) (lf 6849983638762731580))) (node (node (lf 30644978820) (lf 25007256628) (lf 30644978820) (lf 30644978820)) (node (lf 8177645701663880) (lf 15414394371100) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 61197991) (lf 17344721098806) (lf 61197991) (lf 61197991)) (node (lf 207763) (lf 8597925945964564) (lf 207763) (lf 207763)))) (node (node (node (lf 39129733) (lf 210255) (lf 6274935152992294) (lf 39129733)) (node (lf 25681546895) (lf 14038120544272) (lf 25681546895) (lf 25681546895)) (node (lf 30253882057) (lf 17486992433180) (lf 30253882057) (lf 30253882057)) (node (lf 34288291503) (lf 15349711927304) (lf 34288291503) (lf 34288291503))) (node (node (lf 23526186635) (lf 217471) (lf 8386136275182640) (lf 23526186635)) (node (lf 25416263339) (lf 8953342545420304) (lf 25416263339) (lf 25416263339)) (node (lf 59093717) (lf 30089963560) (lf 59093717) (lf 59093717)) (node (lf 64349909) (lf 5780425768183816) (lf 64349909) (lf 64349909))) (node (node (lf 6564361) (lf 32255041564) (lf 8388199738548286) (lf 6564361)) (node (lf 102083) (lf 27669326872) (lf 102083) (lf 102083)) (node (lf 52837) (lf 8951010109725742) (lf 52837) (lf 52837)) (node (lf 8918858818762940) (lf 8316450161850382) (lf 8918858818762940) (lf 8918858818762940))) (node (node (lf 14105727527) (lf 30107549750) (lf 14105727527) (lf 14105727527)) (node (lf 11688645606021700) (lf 23367539740) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 61198025) (lf 7473130642643002) (lf 61198025) (lf 61198025)) (node (lf 220441) (lf 6274247689784356) (lf 220441) (lf 220441)))) (node (node (node (lf 43851399) (lf 218455) (lf 8316453383075878) (lf 43851399)) (node (lf 12866065) (lf 8877338803584016) (lf 12866065) (lf 12866065)) (node (lf 58963) (lf 14177439082526) (lf 58963) (lf 58963)) (node (lf 17343766097) (lf 12941298268196) (lf 17343766097) (lf 17343766097))) (node (node (lf 7259959083474566) (lf 42743832) (lf 9020279611227184) (lf 7259959083474566)) (node (lf 16021045) (lf 21216902168) (lf 16021045) (lf 16021045)) (node (lf 113363) (lf 16519547359272) (lf 113363) (lf 113363)) (node (lf 126697) (lf 5992768952880136) (lf 126697) (lf 126697))) (node (node (lf 8138255) (lf 15415081746462) (lf 8138255) (lf 8138255)) (node (lf 8036632260609156) (lf 16519547359256) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 124611) (lf 16517668303924) (lf 124611) (lf 124611)) (node (lf 9024756340341950) (lf 8385170444404756) (lf 9024756340341950) (lf 9024756340341950))) (node (node (lf 8245948290253962) (lf 17343529416762) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 14919441935) (lf 28476205084) (lf 14919441935) (lf 14919441935)) (node (lf 62772907) (lf 8950876160432200) (lf 62772907) (lf 62772907)) (node (lf 204071) (lf 8315216164049956) (lf 204071) (lf 204071)))) (node (node (node (lf 13763258682500) (lf 201065) (lf 8174891796815914) (lf 13763258682500)) (node (lf 16655124874386) (lf 7259957187075088) (lf 16655124874386) (lf 16655124874386)) (node (lf 8600134121530516) (lf 8880226900676638) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 32409246417) (lf 14525087119402) (lf 32409246417) (lf 32409246417))) (node (node (lf 28097979023) (lf 27700010008) (lf 8316592432643122) (lf 28097979023)) (node (lf 8471207455) (lf 24979722264) (lf 8471207455) (lf 8471207455)) (node (lf 32817757) (lf 17484844941352) (lf 32817757) (lf 32817757)) (node (lf 66451131) (lf 9019312169836552) (lf 66451131) (lf 66451131))) (node (node (lf 25442841) (lf 32263430184) (lf 25442841) (lf 25442841)) (node (lf 14114132489) (lf 17483234322456) (lf 14114132489) (lf 14114132489)) (node (lf 61196997) (lf 16521157978164) (lf 61196997) (lf 61196997)) (node (lf 34560926433) (lf 6626776460582932) (lf 34560926433) (lf 34560926433))) (node (node (lf 6589011471) (lf 17345008171086) (lf 6589011471) (lf 6589011471)) (node (lf 10892384841) (lf 14181197181980) (lf 10892384841) (lf 10892384841)) (node (lf 34020383437) (lf 8881057708419148) (lf 34020383437) (lf 34020383437)) (node (lf 219445) (lf 6908391025828900) (lf 219445) (lf 219445))))) (node (node (node (node (lf 75403) (lf 206149) (lf 8389845516341284) (lf 75403)) (node (lf 25682075303) (lf 14587878453264) (lf 25682075303) (lf 25682075303)) (node (lf 6056785156821784592) (lf 15420836846620) (lf 6056785156821784592) (lf 6056785156821784592)) (node (lf 34288819947) (lf 8882982927523924) (lf 34288819947) (lf 34288819947))) (node (node (lf 53551236) (lf 201607) (lf 9020278805920810) (lf 53551236)) (node (lf 95803) (lf 8880225021628432) (lf 95803) (lf 95803)) (node (lf 114327) (lf 23367539752) (lf 114327) (lf 114327)) (node (lf 64349875) (lf 14527776202812) (lf 64349875) (lf 64349875))) (node (node (lf 55650962) (lf 25007256604) (lf 8319479992864828) (lf 55650962)) (node (lf 50166449) (lf 24979728408) (lf 50166449) (lf 50166449)) (node (lf 114383) (lf 8458016579948590) (lf 114383) (lf 114383)) (node (lf 34023004861) (lf 5992769758186510) (lf 34023004861) (lf 34023004861))) (node (node (lf 7394316839) (lf 27700010036) (lf 7394316839) (lf 7394316839)) (node (lf 28089931) (lf 23365963804) (lf 28089931) (lf 28089931)) (node (lf 60657319) (lf 17345794844726) (lf 60657319) (lf 60657319)) (node (lf 206089) (lf 8386957150813204) (lf 206089) (lf 206089)))) (node (node (node (lf 84613) (lf 203089) (lf 8315628749348902) (lf 84613)) (node (lf 6697148857535630) (lf 16512031143952) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 30253882001) (lf 21220577310) (lf 30253882001) (lf 30253882001)) (node (lf 8953355324476590) (lf 14522665423892) (lf 8953355324476590) (lf 8953355324476590))) (node (node (lf 27821153927) (lf 21915250704) (lf 6909079831214128) (lf 27821153927)) (node (lf 25684698795) (lf 23365957656) (lf 25684698795) (lf 25684698795)) (node (lf 115417) (lf 24979729448) (lf 115417) (lf 115417)) (node (lf 64342741) (lf 5851894024521736) (lf 64342741) (lf 64342741))) (node (node (lf 8141339) (lf 34134096924) (lf 8390123883911230) (lf 8141339)) (node (lf 13576213061) (lf 33855400984) (lf 13576213061) (lf 13576213061)) (node (lf 118501) (lf 8951422426589230) (lf 118501) (lf 118501)) (node (lf 17347436095) (lf 8388193296097294) (lf 17347436095) (lf 17347436095))) (node (node (lf 14103628297) (lf 33874049078) (lf 14103628297) (lf 14103628297)) (node (lf 53843653) (lf 14042147085340) (lf 53843653) (lf 53843653)) (node (lf 63296201) (lf 7895480549809210) (lf 63296201) (lf 63296201)) (node (lf 218397) (lf 8174203796737060) (lf 218397) (lf 218397)))) (node (node (node (lf 70153) (lf 218459) (lf 8386959566732326) (lf 70153)) (node (lf 10703752285147152) (lf 13763241594896) (lf 10703752285147152) (lf 10703752285147152)) (node (lf 124627) (lf 17475986548766) (lf 124627) (lf 124627)) (node (lf 15195230801) (lf 16246159497252) (lf 15195230801) (lf 15195230801))) (node (node (lf 6581132809) (lf 42749976) (lf 8319478382252080) (lf 6581132809)) (node (lf 32799291) (lf 12803044293656) (lf 32799291) (lf 32799291)) (node (lf 128735) (lf 15420568410152) (lf 128735) (lf 128735)) (node (lf 125673) (lf 7329775102217224) (lf 125673) (lf 125673))) (node (node (lf 15277104901262) (lf 17343522076702) (lf 15277104901262) (lf 15277104901262)) (node (lf 54366919) (lf 15420568410136) (lf 54366919) (lf 54366919)) (node (lf 117349) (lf 15420031537204) (lf 117349) (lf 117349)) (node (lf 131713) (lf 6626089265810452) (lf 131713) (lf 131713))) (node (node (lf 16012837) (lf 14595423774792) (lf 16012837) (lf 16012837)) (node (lf 6020685853485732878) (lf 34124359708) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 121453) (lf 8458844703336520) (lf 121453) (lf 121453)) (node (lf 199979) (lf 6274934884556836) (lf 199979) (lf 199979)))) (node (node (node (lf 11279883) (lf 209257) (lf 9019316733239338) (lf 11279883)) (node (lf 7126927893) (lf 19341535248) (lf 7126927893) (lf 7126927893)) (node (lf 61017) (lf 8880501778585630) (lf 61017) (lf 61017)) (node (lf 32409232049) (lf 14527771484202) (lf 32409232049) (lf 32409232049))) (node (node (lf 14317311564936) (lf 30115938328) (lf 9023166097707058) (lf 14317311564936)) (node (lf 17062194735) (lf 30089957400) (lf 17062194735) (lf 17062194735)) (node (lf 24422941) (lf 23368067118) (lf 24422941) (lf 24422941)) (node (lf 65922747) (lf 7331286930716680) (lf 65922747) (lf 65922747))) (node (node (lf 20003) (lf 26218097710) (lf 20003) (lf 20003)) (node (lf 5912387943877871624) (lf 17349552955416) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 62245541) (lf 17484844941364) (lf 62245541) (lf 62245541)) (node (lf 67500769) (lf 8385995078131732) (lf 67500769) (lf 67500769))) (node (node (lf 14911036967) (lf 17483252431956) (lf 14911036967) (lf 14911036967)) (node (lf 13040393801) (lf 17342305170460) (lf 13040393801) (lf 13040393801)) (node (lf 16524545476812) (lf 8952251086848076) (lf 16524545476812) (lf 16524545476812)) (node (lf 214327) (lf 9019453366887460) (lf 214327) (lf 214327))))) (node (node (node (node (lf 99987) (lf 214345) (lf 9023439096567844) (lf 99987)) (node (lf 32128197295) (lf 17474107486224) (lf 32128197295) (lf 32128197295)) (node (lf 32401366733) (lf 15421642156060) (lf 32401366733) (lf 32401366733)) (node (lf 32409243343) (lf 8953353282838624) (lf 32409243343) (lf 32409243343))) (node (node (lf 10611335695) (lf 215421) (lf 8390121199556650) (lf 10611335695)) (node (lf 8471209515) (lf 8458424870280208) (lf 8471209515) (lf 8471209515)) (node (lf 8670640303869078) (lf 14179586563112) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 125557) (lf 16247776401468) (lf 125557) (lf 125557))) (node (node (lf 77335) (lf 27700010012) (lf 8390123615475772) (lf 77335)) (node (lf 67468977) (lf 28476205080) (lf 67468977) (lf 67468977)) (node (lf 33866333) (lf 7473129032030254) (lf 33866333) (lf 33866333)) (node (lf 34021432029) (lf 6626363338413070) (lf 34021432029) (lf 34021432029))) (node (node (lf 30915776162) (lf 33865660468) (lf 30915776162) (lf 30915776162)) (node (lf 54367883) (lf 26862440476) (lf 54367883) (lf 54367883)) (node (lf 12674084653025352) (lf 17484844941366) (lf 12674084653025352) (lf 12674084653025352)) (node (lf 203023) (lf 8599300335509524) (lf 203023) (lf 203023)))) (node (node (node (lf 51726981) (lf 214357) (lf 6697285060158502) (lf 51726981)) (node (lf 8386960926002318) (lf 6132957760207888) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 32401363601) (lf 16513910198302) (lf 32401363601) (lf 32401363601)) (node (lf 8953285932850350) (lf 15347303339044) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 23529856651) (lf 13421542128656) (lf 8386823469955120) (lf 23529856651)) (node (lf 33737762475) (lf 26862434328) (lf 33737762475) (lf 33737762475)) (node (lf 47643) (lf 15418152481832) (lf 47643) (lf 47643)) (node (lf 33353271) (lf 6625950216243208) (lf 33353271) (lf 33353271))) (node (node (lf 41760395) (lf 21918935070) (lf 9023445002147920) (lf 41760395)) (node (lf 28642218693) (lf 14181197181976) (lf 28642218693) (lf 28642218693)) (node (lf 117411) (lf 8882977827250222) (lf 117411) (lf 117411)) (node (lf 6886012573489609790) (lf 5992633124538388) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 28079659) (lf 13770116599866) (lf 28079659) (lf 28079659)) (node (lf 58041037) (lf 16516057685020) (lf 58041037) (lf 58041037)) (node (lf 28628523) (lf 8881055292500026) (lf 28628523) (lf 28628523)) (node (lf 198949) (lf 9018628733160484) (lf 198949) (lf 198949)))) (node (node (node (lf 9808654857) (lf 213345) (lf 9021515219640358) (lf 9808654857)) (node (lf 63267473) (lf 16512031150096) (lf 63267473) (lf 63267473)) (node (lf 6128983214411523140) (lf 17338547072030) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 15195218481) (lf 14522670142502) (lf 15195218481) (lf 15195218481))) (node (node (lf 10884489743) (lf 42756120) (lf 6697973865543730) (lf 10884489743)) (node (lf 16793233949) (lf 14589757504536) (lf 16793233949) (lf 16793233949)) (node (lf 108187) (lf 15420836846632) (lf 108187) (lf 108187)) (node (lf 17625267687640) (lf 6204150064894984) (lf 17625267687640) (lf 17625267687640))) (node (node (lf 7824008685366414) (lf 51144744) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 60657287) (lf 14596199980056) (lf 60657287) (lf 60657287)) (node (lf 27576869) (lf 15420568410164) (lf 27576869) (lf 27576869)) (node (lf 17346912865) (lf 6274520420209684) (lf 17346912865) (lf 17346912865))) (node (node (lf 28598821) (lf 14183643782220) (lf 28598821) (lf 28598821)) (node (lf 32132404879) (lf 27669326876) (lf 32132404879) (lf 32132404879)) (node (lf 29678157) (lf 8881881805275208) (lf 29678157) (lf 29678157)) (node (lf 219437) (lf 7330466055086116) (lf 219437) (lf 219437)))) (node (node (node (lf 104075) (lf 203119) (lf 8597241703982122) (lf 104075)) (node (lf 15719492133) (lf 16512031156240) (lf 15719492133) (lf 15719492133)) (node (lf 60951) (lf 8880639217540126) (lf 60951) (lf 60951)) (node (lf 32408707761) (lf 16795916888106) (lf 32408707761) (lf 32408707761))) (node (node (lf 47000211) (lf 34134096920) (lf 8316593774820412) (lf 47000211)) (node (lf 11197297449262110) (lf 23367539736) (lf 11197297449262110) (lf 11197297449262110)) (node (lf 59095765) (lf 15416541866030) (lf 59095765) (lf 59095765)) (node (lf 17346914925) (lf 8597924335351816) (lf 17346914925) (lf 17346914925))) (node (node (lf 87715) (lf 14594747181102) (lf 87715) (lf 87715)) (node (lf 31329718981) (lf 11978407427100) (lf 31329718981) (lf 31329718981)) (node (lf 8601235784829092) (lf 15418152481846) (lf 8601235784829092) (lf 8601235784829092)) (node (lf 67500769) (lf 6697282644239380) (lf 67500769) (lf 67500769))) (node (node (lf 6319525391) (lf 17484863044704) (lf 6319525391) (lf 6319525391)) (node (lf 13040393745) (lf 14595394670620) (lf 13040393745) (lf 13040393745)) (node (lf 122479) (lf 8458845508642894) (lf 122479) (lf 122479)) (node (lf 212283) (lf 8175715625236516) (lf 212283) (lf 212283)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x237c8a623748d722988d58e8c8a68e851134459111946ca122f78e4d945c9ce393a47e2f78741944cd8a2d58dbd82ce07e82c84f27d9650f24f8dbe2db86c1942ca12393650728c8ec63618e9d237cd6a23762ab28da2a9940c32e81964ff3baa3fd93eca1239664f702b871d93cc32e14a64ef212a2ed3f0d1163f064eb1cc89cd939cd622aa64e33db90ce45164df1698e11936c7ba06664d728a8f0e92a64d309da4cf149a4cb152a4c73faa4c344e8ffd92fc89a19a88bd92ecdc68fb4fe74548fe5315cc5692d508f454908e24064b73638d922aa64b328a887625a8a4992bd15e41ad11641a64ab2208a55929e0f619083d685462b3131a2b1928ca36188a2a9927ca06294641728885f6905649b254881a291649705da2cd924c8ae273648f2c78b71922cdd6395648721687d1920cb6291f8aa9916c5c6916647f2f28dda393431b2b8831991dca3691d647b24a893a91dc6068aa48df28388dd91cc17a8b36373229a37191bca0221b8a4d91ac9ca395646713f9fed918c5263fbd1263fb645f3628d822aa645b3778e55915ca321858e9e27282b1914cde63788aa9913c06a089a44b00b8129911c8ae3788d39910c40a85f4eab28c8dea1888ea990fc1761f2643b2298a0a237643722988dd235c67e23564332b58be990bc8a623550cb43390c990acb86335a39503ac1fe13340e7039800a03a63b72d8a3b58d1cb122b5a345909cc563178aa9908cada35d641f17584d216984c686f641b30b8c3a2aa64173038e79904c27e05682ad3fdd01a3fd640f2e48395902d15245364072db8d19900cdde8ffca122f78e598fec6068fdc28228da2aa162824e13563f336986518fbca2235f85f239d63d728aa3d58facb6e34563d725989fe8f563e7174a1e18efca2a8ef63e31ab871d44dd13a44d63df44fa3ce231507f41f8e12449913d8f6c4c614363d73c28a511bbc6ee41ed07a8f4d13a40e63cf449907d8f2d1368f1d13a4554f5341e913a3d463c337a8d8628c8eda1828e9d8efc96e8ea63bb2c48e998edcd8628c8b562aa8de630b8e998ecc8a635b8b522aa63af3568d662aa4f7b4338f798eaca063bb8a518e9cdc638463a3282867e23663431cfa2c52fec0fa1138bf92d0cb9e31b4ab72ad8b412cbc2fa2cba3418cfcd8a8cf639f1e481298e6c06a04a4f5b4338f598e5cad62fb638f0bfa38d307ce6e3248c1d8e4c1d60464f9b3e68e6e44890fe307638f03e83998e2ce422b98bf58bec0fa8be412f2b98e55049c126003812d8e1c4322c7a3218e0d5ee0b895698dfd4460b794b98ded4be52e8ebe53063772c48c6d8dcc9fe237636b040a3691dbc9ce8a6876e04a63130c0a3118dbc30234d84d540bd0b640b636b10983953dfcf923df636704aa3631dc87922735daf0d59dad8d7d70255ca35b0b497a18d5c1fe8d4c06a0894f4b03e8f498d3c65622e86758d2c07a23482358d1ccd62dc634302a83458cfcb2e24f62d701ea2d5438d122438633b2e18be98cdc28a0a180418c2ca1239563032a48c6d8a4c44a027a309447caee2fa4f5f2e889cd0c9c2f60c94f238c084ad1a8c65a1e386a13c7c6562b288ba19e47870bda2911dac7861da89cd354cf223d7422335482223c7911d0c8c2f62bb83218cccf063464e633bc8e5339489a6398632f19686a18cacb122dc6327195867a354902b40a911b44091198c8c09e0d0631f0ce833e0078a820e7631b0bd83193e4d12a3e463170bd8af60c6631334b84d53c4cf123e44f173c58f99028c65e02887c22c986c18c3cb8a2e389cd8c0cf9244a8fc53ebd12e3eb431f0bd841e8c3831e29b8a728c0630f002800e8c2c3422a0839533eccfa2fa4afb196807e2be86993d2cb920e64f1f3c78f493ead12a3ea63072e48bed8c0c3420078395409d12240944db34b84d98bfc06e0c562fb108838d0c5c2f60c562f70bd807e2be831d8bcc06e0465e972e9810e0e64f133c490da2d04bfb2e783952fccbf229c8bf9067c2f202283fe0cc419b066801e0675dd37749e961409ffd774c4fe1419f1176ac0862c18331767ddaa7679dbe0f99dc576addd276a83da7685dd30fe83d67745d972aa8c3e2fb50434459041762ca2a25a887a2935d6b0d7834e7625d5f7579d6a13b9d95757c4f613c9d5d8bbca2e8b262eb03e81198b9c6fe1bc893d8b8cb9e31c62df2e883958b6cdf237b8aa91c8c27e01047171c8890e1c562d719688d22bc86a12d4cb9a2e589cd2d3d13a41e4a5f2d48a5e2d34f6741f91263d962d31ca87518b3ca2e1ab873220d87c98b2c6ae1f462c71ab8a2a21187c98b0cdea3a8485f28a885e2808a498afcdde39762bb37a8d361364c7b2e7839d31dcc7a2a08c758adcf7a43391618acc27216885492e0cba62734587159810a0e6458316189ca16044672c08b82308434b11983498abcbd22f88aa98aac2820ac62a713185258a8c24608682658a7cc96323a22d8a6c0f603f89cd8a5ca9a29ca29301d83258a3c1fe135628b01a811d) (ReplayFast.packedGroup 6 0x9acc43631c61a786988ba7bd4c533168c522aa66af2ba86999aac6c224f66a70879f219a8c8be971875d9a7c9e68b4a5c622f669b41591619a5cdca4286693351821e16f9f1d9a3c24a92ea68b35f90964566687152a683403914999fc0f2046667b1ab87c599de2ae9518e4d99cc98a1d6666f1ca90a199acd8234e66672f78872346469701c8695998c6aa92050bf2758946201866a42f417f05f8186010434b0278349997cec6374a65b3618e99995cd7e96f50c741a90c5994c6ae223664f902905e3718c0a39c88f61ec664b2e18bed991d06a4578e7d1bbc66a27986ee2306643091826598fc0721a6663b288824635f909e4588e7198dc7a692b8e7198cc93a0ac662f212a5f998ac9ea0868d4623166272eb8d0d988c622986661f0088225986cdea3a74f7741a8f75985e54627366133038e79983c79601c869d982c06a04666072628e71454c95e45466030a082bd97fc02e089507b41e88bd2d4c8fa1b947bf2d487be1d065fb1ab87c997de51297ce54639565ef1aa87a997ac0661a565e72b98be9978c73627365df03c8129976c96e3c0cf0229665d725ba46d3bbc96e3bb8a49974c07204a65cf92b87a5972c66a230874e971d05242050bf2308b4e42f8a45955c9e619aa55623063d31b8a3d21d365c3093804196fcdc639d65bb2ed8cd196dcaf21a665b31cc87c596bc72a1ea65ab41e86e5969d08e41d65a32ca8341001c00629a659f2b78699966cc861e9659727e8dca16c8e11964c0fa04a65272e78399921cdd23a664831ca87a5907c98a38563b71cc87c98eccc0e17b8e7d8c9cc0a1e9631f371a415448d12234562a31ab870d8a4c0e276ac05e01988d9765c09a24f5d6b1a2a42d45acae62ba8dbe24c870d454c9fe292513b1f98bb61d387a6417904544bcb56920512b357a3b1449c52e90751232e19d95445caca8c9510735fa525440ced28ed4c1f2c08c1d43ec94e8a850f328ba48543bc2fe8c750cf0bfa291406c35a75a43830d89da90d2c2fa0d243330bb83310cdc2ee0cd42f30bc838119cc65619c4677195867519ec65619e47ab28787a9231c89a23148bf22688bd232c89a2324a472868a4539dca2239d42a728982a539eca2239e4e732888e713a0ca223a047b728787b51ecca1e1ec47a728787a51ebca1e1eb43130ba8311403d01a4034fe34068fe1429d0ce429509f433909d3dbd0ce3db4f2b4488f2942bd12e42b502344b90213e0d12e3e050d744b90f1414d1164144fbb4458fb9425d1264254fdb4498fd9426d13a426504b44e90493f5d13a3f550a345490a13fed1523fe5017405910542dd01643b5073405907140cd01640c4f4342d8f413cbd0b63cb50d34409169404d10240450b344a90f93cdd12a3cd4a6b4358a6942bd0d229a499742c899542ad0aa26550a742b8995428d0a2265509b4298995240d09a24050974258901427d09e24050934248901926ca1a926658f34b820213548d72588a0a2354e7f2888e7d8eeca328ee646f28aa46d92acef692a40eb0c080e98eaca2a8ea4f1f0148f1d8dac2fe8da63230bea3212fec2fe2fe44db0c084d98b7c2fe8b762c328ca2c18aec3028ae4c7b0bf8c791a4c65a1a4469f196869d34ec8ae34e45870bf8585082c8b208243470be83450e3c2fe0e34a5728a8a55293ca2a2934a4b28a8a490d0c2fa0d0433f0be833d0cec2fa0ce48e722988e5236c8a623648e322988e11d0c6621d0469719686951a6c65a1a647cb28b87c9296ca2a29646c319786c10e7c2fe0e743930bf83910e6c2fe0e643970bf83951f3ca2e1f347c728b87c51f4ca2e1f447d728b87d53a6ca323a64ea328c8ea1761e2fe76144df0c084dd135c30213544cf0c084cd134c302134628f0c0a28d0aeca360ae42af28d82ad0acca360ac4e9f28c8e9d3a9ca323a96507374a505911cd8e9114f4b0bf8f498e1c2fa8e15e970bf9e95217c96a2174a5328a896a294658b28a896e29442bf28d82bd89fc80e2eda27d961c9723baa5832db8dbd95fc17295ec28218682b728d82b595dc05a03563bb364a3b995cca2e1ab893d904ca36904656f1bd893d748c8ba74863df351a3dd954ca2a25c8f02954656b451905743390558f7c89a27e85be8f765674219145958c6aa8b486e68f4e3d2412655f2b88b718f7ce12087a3dd956c32e82a655741e86e1954c876296654f0568166010654b280883a1e5431b0bd8319951cdda3758aa940fd12640f653f2f5a53d950c34e1424f734068f7194aca0694a64ab281a4a994fcbca2aa514f4548a224538e75927ca2a927653b131a14d8f1cdce28885da35f8e753ffe3c63ff653737385da8ac64ab28aa4a990fca361ab884e90f6533417903576dca3676d62cb045804176dc18e8b248c322688c13c6ca2a29446eb1aa86e9237c966237400700190b63c64f574108f55421d0ce4215d937849d920d59db5417d152417652f0168119903c2fe903652b3bda4b1949c5ee93c652302f9d9d947cdbe911a3b5)) (q (ReplayFast.packedGroup 6 0x148c21e9e6451f14888fe147697325c80e1a5bc102112839502ac0aa02787c9a5acb928da696711683959f4c60e9f469633068e79a25c6aa1fb87a94f1cc121fe87ad4f0d3c64f080419adca96a21a6b631a5bd301681d2a255b9ba589b9a1fb9bd16e4c80e6e45b971f987f26e55b931fe881a6e469631f888066e9695f2e18be589fcebe89f695b2598a0e35aa42da55cc3e1ad87c5a54ca0a1cc883e2f6868b1a28795985ca1298566a3252a6a1a53cad62b98dbda52c9521fb8a45a51c952a50c9de2916613373a611a4fc7fa302a93a39c88ee23d8a4643187a5a4ed15e458906a43287a623a8a45991cc0a8c98d7e9916937254881a45347030198ade1c08699a4ccb922bb8beda4bc06e04a692b5caa9270b795cda48c2de57168cf10a8395817ca0e284a32d813c2fe0be8302817a0f681383e68325da32ba8af23945d6f768836a0d7837275b5da3a33836e0d59da1a33e8ce75d60df837a10e7ff83a285d60df83783a60ee9f99837dfc20eba0dda47cb9e9b7691b01780e1633d8ce0b09689a45c1d607a87c9a44c4be194690f0d5835e7ec690b00d801a04a690757c82d261f69031e0888da3fe0d27ed83ae85a68fba3ea8fe80483c27fc68ff0ee83be87f68fb7eda1920f1a169a04c0620c8674352a97320b8995d522e742a0482e60b49489a3dc32e174837a81568f30058119a3bcb9e8e368eb0b29891a39d08a3f885117e9dfa680e83aa7f35f5313c9f51a38de962e78586273612f84ba19e0e883aa805a84289c68df5f282de59a68db2e78391a35c2c662868d30ea9f55a33c3627d661f38599fee0efa1f17f9e8cea34a15a0e89fe5a34c3aa0ec9fada33e0fa83283be7e1605fa3383da0fea05da33e1520f5a07da32d7620b79601a31e29aa158119a30c06a08d68bf27d82950d2cb2a0d268bb27f895e3c668b70b79229a2cc226010865a23668af0b89571a2aca0e2f58d7239368a70b9944da28c9da291689f185a54d062c9da2038a45060c18a0608041a26c072a25c0f2047689334f88d5a23cd1a1ee8d0da22c07601f88d9a21ca8a2a58c71a20cbba2ef9ac5a1fc3020bf85824c7687b0ae89c624d87d59a6c72a302875a9a68e71a1ce42ea1ca43534cc4d234d8d323a7687790da42e07fa87301e8225a1bc9a626a858da1ac93609487caa19c73e01063a3258a3a1a18c9621c7685f0e58b9e2e48d11a16c5ee973685701a807223665cf30686aa1caa5ce3a0654fa02a54da14e5c20ab684f76f825e7ae654f9538723a0282ba0ad82521c8684b306a275a11e4b63a9416b057816a010684301b8321a0fc0f20654c579148e9e3158ea1a0eca7613468371fe914da0cc606194682f05c815a31e682b181828216268270a082b5a08c5ee67f681f24589361c6416f1ae816e1f2681b0ef9f8da05c2de5e2681356b82d6509680f0b5940da02c27a09382b1149c4ea14968070e8a14d9c5c24e91d63db231a7168f6680359b84c65a367ff2d180ca9fecf2e43a67f737aa47a3a767f394d8ffe8f167ef1ee888d9fac0fa9f9c05a04767e31ca87ad9f7c4d616267db0b682de54167d70b79661972c21e7c765c3094a5c18c9c80a1ca86aa8c9659b202872a966a5c99f4c1720ad67af280a7ad9f3c85629566333b9a6319f2c24609097059f1cc1269b67c318381720ae663398c8f1a915c912245a45598cc9aa269861698ca7bf1858e9d551ca2228795459eec2c26436713280a7119edc96a21e8a59240d04224067b353f886e6b067af21b8a559eacdca2ed8e159e9c96a21d8a599e8c18e0ad65a71aaa5a59e7ca922fb4f773dd82a59e6cd467cc66a3279866a9a867970b9949d9e4d0a6451678f231a716143678b2f08e159e1e7169c367832458f199dfc3a20ef83ba844677b0eb83b285e677707d82559dcc0769dbcaf60c9676b303a2759d9c456343676305e81ed9d7c9e61caa55632aa5c99d6cb1a2c5893d9d5c9d623163db167a3d91bbc80a1bb6753251894e25296999cfd6e29cf99159bbcada9bb674f13195059d2c2d60b4941d9c6c3ae0eea0ed919e71a9d2a466874674b13a84f2803671b811a71a89367472f78121453d14e291674363296860b395159cfc2ce553673b53e98a20b396419cdc66a2306733959a3a59cbc2d262a672b34ba28d9c9c58a8b785819c8d13e386671f2148a559c6c4e287d51671918f193fdcff645967174218fdd9c4c86a295670f169a3d99c2c21a7c16707902a3c5918e3c617682461318d7e91891599c0c246931c4c61768d7e94da4c614966ff3128ea5453d14e42e423b2848bde1e5422f08e801208b66fb25ca6f72db870d1a0c6822f687959bcc94a97250cf04090cd9bbcad639466eb185a5059b9cdc68f7511f2e4911d3ddcf761ec66e337385e239d66df03e83959b6c09695d66d719889cd9b4cc461f166cf351a4dd9b2c6123198ea59b1cb1291466c324e82bd984c5e298466bf2b9a6bb2e18aa99adc6123a764df372a4dd29aca6a40b8671) (ReplayFast.packedGroup 6 0x78adfc69dea0e114dde5e78a83ae790453314ca126877853a87f453314da11214ca0f914dc53e14da1c5a80ea020e66ab319788aa24f626787687e25fe61db1f7880660b5f278769f2613da2657e9dfa6850eab20ef83a28506ab386c83b283a6aaf85ba18222e9eddaaac08e01680ddaa9d1569308549aa8c89a2799099aa7d246493804141ed22a48980411b8d07a1b86a9b313a67992bcc0a39fa4ae9f8669709da6954a2d2864a280414aad2aa4ab80419e0c2b60ae89aa9e06a97213a5f9aa4c21a9556a832158a4e24389161f2aa7727182ad9cdc9e69cd693f2a382fa0bf8a9a31a8471a4bcebaa4f67ab27ca7a91bbc94a1bb664f3aca64d955c94a955516b2b591696e6db926e65b971fe9b958eccd7e8ec68cf09382ad9fdc6229fd677b0e8a7798c7ceb28c765bb275a5b9a25cb9ea33686703ea92d9adc0620c5662b253a6298bec2fe8be461f257861d3bbca063bb4d8f1f487ce1aea8651efcd92363a4529068ea11e9c7ee1aa87a5041c9ce04187bd44ec72a27c91399a6c28228d8dde28489cd952c2820ab5f771caa895784c95625393e541fcd4641f88c5775c7e69a65db319686629525d931988a961978a8a215aa821f25d6f3c2896e3c689a6296801a2a58a8a29e802a7db9dd69ed885675ba6b631a9db2302aa760388b720d183267849d920d8836e7dd6a8f3c2aa8b25b8a023c666b72a28d863b6a6b5aa1cdce371939daa0c17a31b87c5a9fcc6e1f56a7b2728e599ade6b63a66a7746c82c248460c3306930980bcc123029315784de12830835280b5f6f7db91a20b391797dbc2c20b19171775d1f60b0926176cd2720b0920175bd23e0b091dd406dd6e775901a7db836676c6a738efaa43a90aa6f0b4aa6b0b291a1a99ccf20799d6e8376a630068036046812a08ec87208e6a5f47baa5b0b6925515cc5722736a57a8e8651a92cdde3966807a019fd54efc7da9be823a4ead3be1f888064ea53bf4ef87ee4e9423b196866208e66d3216a06b198865e9b45dd775b9dd67f0835281a66fb196865e9be61c3870aa4a2aa6a5325988d9a92cebea92926a0b791f9a92ea4a9418616a94920a0b491a1a94e50618582caa93c2de46a6a4b3aea8b349ca70b0b792018fec21a084924d870caaa4cda8b22aaa3fa190803e137938e18d801a0c98eae196802a0d192d64d884c6a9293fe9418d864fea70a3a785a625989a681e9fd690b835636ba1c1a92c4c6196801a00f8eb217693fa86f9fdaa5684fa08c9efd8fee3c24ff8eb24fe8dde171a3faa91d2a2a90d1eea8fc2c249568b32aa801a00f802a13593360c992d60d19362a2c93060cb84960c29f59a2cd3363ab801a00f803600aaa3e4fe8eb24ff8d868f086124e38e9e13189a69c28966a2c670b4fe91ee4cd801a00f93e635d8232351a709a8fd1ee4cd865a006803ea5693e608c821a4ee84c64e385c6a83c60219453bb7b69e860d39ea91cfd3d24ee866a4fb4163058873e1f269673b4a659a57e95e2f98b8a3a6659b1aa89f6256866a08588c29559076417a59996ec9462914e1f205a5b9187c9fe2364547187a619150c54626485412e5cb122e58aa9383ce0e25e8e1d738c1022e7a965735dcd6a839ce20ee9c7da83c3a6a835cd77439c8e0eb9cd5a8ec0fa90386023d26a370078119717dc5e7436a33002aa070078121747ea06a8c83ba0f19d1da8cdc8e0f09cb11a8c0722ba86a1a8bcc4230d8aa9741dd060eb9d49a8ac13e621690328b8a2aa40530f4c393122aa6a2750482e2559680f0b282d2a036a2303ea40da87cd3a2aa5d3fa879ce20ec9d3da87c3ae0f19cf90e0dc8e74783b273542ef0bb8381716c1e29b65c4f7139c59a86ca820e56a170798119a84c2fe0e68a960106a0f0e89ca1a82c01604a6a0774f9d0e0ef9ca1a80ca720c969ff03e838da7ecb1e0cf69f72b89cab0188325719ca822fb553f1e7953d717dc5e0d99ca1713dc4e719836672a5c4f0da9c4da7cd7c25f885da61269ef0b795c9a7ac2ca5b969e72ca8345a78d91aa77c2c25b95d17510946a0b4940d716dc8e716836e74569db2c78345a75c0960238475a74cb1e0258345a73c2d25645c4f0dc9c4da72cc0a6965c173069c15730cb2a0cf5c770278339714dc527309c5a0d49c8d714dc520d3835a7135c53714836671d69c76a08eb63ac9a71119c79e11969c355b82d25bf5ccb7289d0e0d39cc9a6fc0960d069bb0258339a6dcb1e0d05ccfa6da9ba71d836a73369bb0d7834e72a69b77239d160d59cc1a6cd86665082d25744f7f3dfa9a1a6bc086a66697fa5f9479a6ac7829fb4c9b326a9a72c08b45a68c08a104a999a67cb1228b8a322e18cd631a699b2c38331a65ca2e28c8b9e2c48c7da64c10231e698f1ff8826670698b0cca9872d1a97b42d8fa59e6ca2aa5e88ff9e688fe5d3697b28da97a5be6983a5f987a56782e651e697fa5f82d20b59415a5fd5ee0b394b99e6c2c29e6697b28a8a3661ea9770b7959d9e6c2ca57b48ff0b49569))) (q (q (ReplayFast.packedGroup 6 0x13e84ee8736ceb007800e0356ce7078ace3016a2e9b37c70a0396cdb2b385060138311b35e89a6f487119e8c60e9e86cd335f824a09d859e37384c69336ccf3138d11b32c08ea0f6cc709e82adb30cbb61ca89fa8c990624128759aa0c856aa064af1f9a4ad445cd224456cbf0d4836681d6653b2aa652225674f545a74e53e6cbbb2eacbe7a984e67fb6cbf13e84e27c26cbb8039f2213ba1d1b2dde021b6a219b2cc6b21c66caf00c80160484af32bca63db2ac97225b8895b29c1fa0a365cb351a5c961dd88261f8bb661d528b4a282ca41e607b18aa079b28d2620b292a5b27e2f60c98ae21c665bb040839d89ad146432a5b9782e19e82d835e0d6834e89a9e0aa7da015b26cae20c96c97040838db24c8b22298235b23cd2e13464e7283a8aa9398e4db22cab22c186de32b8b45b21caba0bbac8319c8f834088f9519dcad23e0902219d83119b0c1069b06afb0e4aafa0e66c7f2e88399b0cc7feb0c6c7ba9c92a5749ec1274947b3417a40a1ec6c773b9a8b91aec7c61f386ba0646c73a948d75b1bc08a0fa8331b1acdd22818eca3956c6735f85298a8cba20e4483720da2a1b18ca0e3748e4dac8eb225ae6c5f07e8225b16c8a622b8d751ecc7b21eb88f69816a8305daa8226889aa1f2ac5724d82adafccc4eafc6c533c3a7ad82bc5ee0cba0adb13cdea3a646770868675b12c39a2a484ddb11c6da19c6c4315b8c79b0fca0e35aa459b0ec8829766c3725b8ed63c64ba72e98395aedcb6a2d7a45175acd6e2599d6945ac97245a64ff171a4fd9d5c9469d56737252a735aaac1d2aaa68cf09ea8cd943e5129436a6707aaa65945e6d694568c7229a8c59d7c7f29d7512f3ba912da4dcebaa4d65cf1f7a5cda16cd7ea16686b093a8699a3ca229a365631f7a5618fdebb68fd659b1f9a599b0cc8262079ba59bfcd863b6a6fd1ddcd161dd8d0db0bcd6a23554f735194f5b0acb5e1ac870db02ec0a5bd6c272f68d19b08cbfeafc6c1f2bd8d75665c5bab0054b752d80b66656c1b3718e1593fcdde93f6c170efa00db04c8b222b84d56bdec126be8ebe6bd6c133ae8eb66bc6c0fb0296f23af96f5b02ceba3ad96edb01e2ce110a679b00cbba3856bff259a439ab4c84eab466d722aa6d5afec9de3856bf7277a3a5afcc17a210aba31cc87cda55cdca2eeaba1924c8a628b873220fa95692464eb28ba4e9afbc68e2366a9b1ccaa99afac14e5506be71e087721f16b6740890dd387c49a38769530de848e83b667b1cc883699e60bb28ba95682e6493a54ab6582ecaaa8b6a491807c6aeaec5e0f783a01e0d4a0b9af3ebce4556be31ad893daf7c5b6a2f62b78ad82a5af6c07a1c46b1f276ab1d40fd06640f86e5af5c01600e8225af4e29a04a47bf1ef8e9daf3e4c21536bcb0118ac60c46bc74058fa5af0c0760c5637334fa371aefc35aa6b6bbb5eb821a6126bb70c082fe1606bb305e8c4e43c6baf2698e9d1b9c6aa1f786e5aeac09e0d164f309285ea93c4f570998f561ba4f771fc86aa0538f758edc8428ed5b732a08be96d1db4620687ee6dc5b476d187fa6d445872e48585ae9ca9a2fa4f771778c123dd4e0f16e8e0dae8c5ae385507f27a907dae7c242092966dae6c0460c462c7268a2c5ae5da5a04f94e5429d0a64024e0f2ee8e0d9c7d7fe1f7982999cc09e06466639c78c4621489a226987c624c8e99452cf6a3dc9052452a671051c7de99840070518005ae4c67e1c54a4f20e8a4dae3e3362736b8b3f6850dae1c87e3466b834069751adfcbb66136b7b2ba8691426e1e27cd84ee80547271c99099addc96a2118a49adcc58eadbcba61d06b6b1faa2d1ad9e2da2736b6329b8c718dcc95e8dc65b7257a85696d6b5f2ba8ad61c36b5b2058bbe1d6671f3b7a71d92ccede92c507f086907dad5c3a28036abb213a2ed428c7e6053aab923cc72a41790a223ca481ad4e6869376b4f8cf8345a9fca8a1978a96198aa7dad2c00a0486b476cf85ea69e66ff184a6fd57ad5ea02e942dad0c72a1aa909642a6b3f01d8321acec1fe1376b3729f8a9a2fb679f0ce833e029a33d86ce24286c83ba80e65b7257a37296d861d79dc2a279d497729da79d1d7cb920e647571d589761d76b33acc85e61759b3daccdb8e17c9afd967c6fa9676b2f07f8589acac0be7804d2b34a8df5ac9c08e0356b235b7866a5a9669724289cd896cae62ba88e579ade6a0a8a259289ca269a56b1f1ca87e2306ab1ba4e8e7dac5cb920e46b131f8a8a1ac3c0fa0486b0b29b8325ac1e11e83b83ba7ea6b030b39551abfcc4e05e87cdabec10211f6af71828651abcca7613766272cda625abbc60a8b06aeb0b99481ab9c6b22cc686f2698ee21828ea2a1b8c4aa476ae312d8651ab7c60a9866adb2f08759aa6c84aaa666531c6a6521c56ad7371914dab4c6ae0586acf02580ddab2c7ce1f586ae2256ac752f80b66676ac3184a505aafc37a1536abb304a7e1aadc00a003819199cde4238560fb442910e902904a39d9e4325ea671) (ReplayFast.packedGroup 6 0x5da956eb85972d429c2de581960e57f9612373827294d872a4296e2f181860e6829a22b8ad61ab89d9feb88e7025de6e1f183ae1e9ebae21b87e00e1838616b87ae23b88a00e3ae86367ec84a26506e235df9a720b7961db87ea8231da0068ef8bf28008c8a6918bc269f6e1b75f835a7d86e171b180be75f805a04a801e0386e13251914db83c25e78067279c983962a484d5b82ca3605ca57e9f4a7c212ca08a26f827e245893a0298a822ca839a11e608b05ca57e9f484b211b847e09fa525816c2fe0be817218384b211b453b0cb85d2822a05a82d853a18aa0a9b81c27237385a2aa96e03255914db7fcc0ab006dfb181a825998cd7e998a3c5b7dc5eeac76df38ea891691d6def0038325998cff68a94edf3b7a6618a9c2468a96deb302ade7b009131b78cdc627c8bb6205872a302ac0241187599e4e7929ea644b01aa44a08a6ddf3c2a7b53c0c8523c065ab27b895a96a9b09b76cdc6973cd7e17ba5cdad8cb86ad8a6491b8c94a19a87de1aa86e1225c7062254fff35f8dce94d8ffe3a04b832e085959afcd1a9af8d15b11c246441630b375a30a25d6c27012ac452d9cb66b096ab300a803e095aab19e1cd469e166c736194b69b18e9db75c9a6b0d4ce7339ad29b74e06279183fe833656319aa561b73ca32730a79eb72c9ba9966db70cbadb5b71c4627306d1b18da505924ca0a92465f7a568d6a2839da297d458b37786060a085c6163858a91da826194a58eb46607fa0284ce81f6dc3171aa0d932e4ca1474d930cf9cc2364a485b6fc2ba0ad893a272a7bdb6ec33e71d833a2a2800a1c86db7174a07da83c4b6a836db300d803e0a3a6d5b6bc2da50b6dab0b1942db69e842b68e3163946d9f08fa7c1b66d54a2fd6d9717286513d4cf5209964d3131a4d19e1c21a9e1a629b64cd5e9066d8f086a51db62e94e2fd6d872b58cd62fa6d8302086da032a7fa2976d7f0ff808a06781523d08fa1b5dcb86338a5e5a62cb863388bed967c77a967698707a877a049476f01c876d968cade98f658b10da5a18e4cb068e463972c08b464368f9210082ed8e4cb46a5e819d3e1c3623e1511b01681e299f4f8f99e81213e1cb061b6804a2b0ac860bb8bbea614d4f02480d52d2c3562c1808aa624acf03ca391299cace1b6836e9628f863e3911a42d8d4e2998b4919dccf68e540cf43790ea19d8f2e0336d732c18f11019c0669ab6adb36f8d8213568df2a48d75348eb6629742232a48bf507cc8ba01481f234884f6088687734fa8759e2e2f6238660734f896690d496325880e5947ed7e9cd5b430b696416cdcbc21d55b2b1caaad96c8cd869475b1b27e85c29e247a7a528c1a42e905e902a6061e95b0b08588c11daca0e22988de35aa95a393807a1daa6ad5f2d50aa37a3be6cd566b178aabd542d66a5f2ad728b98a026c697ca59aad766ca82166d089fa5428f0a9edad2a6c287da2159b221ca8bc29bc6d7f41d905e051661b361a619b5de3d6b5d6d7ba15a54d95ae56a3856d775f2966ab5cc2de6cd6d6f0a089cda81c05aa8180d9542d7ca59a82da5426d6b25b8f0a2966d671fda5edadac9f6ada6d6328389cd938e4e20a54287160858e0a1a311b57c5e2455a4c2aaf6d5b31cad5729b8b1235d8dbda58c9da1f8a961b54c116b17a3a1b53c5e23068dce3a0471f25c871da26c77aa266d4b1ee8c75b51d4be5318eb23ae94c28ef94b9aebcd86aebac35b50d4a665082e25cb6d3f5d6972e17b9735b4eceba3ac99d9b11cabab116d370a08dea188858db4cc9262438936246a75a1bd8b717dae10e82683fe79643070c19f6a0d89e0d0c1c3060db9e0d3c4cf120cc6d2f282867e1e56d2b25b8a59b49e24a847840282a6b9b3ad9475065c02600c8195863e18e8658c868645b7329b9b71962caceae662e73c2a5892c5cb169d6a2e6259869d8a7ed268a7a21e321a221b49e22688c8cae88f677bb49a77e9dea0cdb49dfb280083aa7e26d233ac9a75b47d88e0b09619b46e96a1938e51b45c60a9416d130fb8c21b00d05e902a48223d8e71293ca02293546727e85c2b00542f519942db43cbc27c55467519ad0b25b8f0a3c68a020496d078f2a7a9ab8c60eab8554b3c3a711519d54a0b79465aa9c4c6aa9a3c5aafc27216aaabdb40cdca16baabdb3fcdca16c8272152619f18a8646190a19db3ec6368816963306872aa4ea961b3de5e22aa6cf34408de2a596687372a6863846b5337284c6169ab5110ec43a11a8d15b3be246803a34f0eca11d896cbda2aa5feb3718eb239c4a6b1958a6957ac3961808399548ccaa2ad54b73618ea5239e25a239a4361e3896298f4d572b28d5540ad02a52d80be02c952140ad5ea5a546fb1d286d219c46931be86913dfc78e8c14d5722ea34e40a8d5520acc8e1e7882913ec916029cb2e0d180a624f43133df8311139c4e613ea1ce13f84e27c144eb51397a20b59701139c4ea139a00a13d9fd5139c4e61409fe913ade867a284ea7a861cf13e9efa13c9f1d13ec506)) (q (ReplayFast.packedGroup 6 0xd84be12c92de0e7a8f64c25193196801a00f803600a929aa5692a9463c2ca498500f403925627e89ee4cb517f16ca7a942ac01a00f803600a9289403c9de4b3499725b8232006803e00d802a9698f0a48f919240389964a6aa9eb5aa6328ea87da95093ee8b9935a26a82da50ba7b69f493aea1692fd265d192279889a08ca5a6403872a3c2896e287801a00f803600aa3aab4a899648292aa09c821637290aa8f382da9cd917e21e9291265c2329698f0ab4a87da25ba3aa464900e006803e196803600aa632950899641e9272176918eb0e93de45e80da48d866a02da85a5429e05463d27249a874608c8a962a28a7a31a8be64988bb63ac8c0a8a1499725ba3aa98ca542279889a1ca8a1e09c8216aa8899642a91563dca3ce9cd918e4d49402502936e30285da35f8e814d4c216279827216c8295463ec3a4f782da463500f1ca923e25b8a1e47991a246a889a279827298ca3aa95092024728996176900e8ac91c1464d192aa391d9464c232969923e4d4aa8e48e82da46453533c2896e287801a00f803600aa3aa91bac3a9ed93ce4a593c24f293a698c889a25386aa4d393d23ac9351969dd6e7db513b3029139966ec3a50b65433738dca50263231f687fa9be91f54b3c9e227592cd40fc66a253a51e051825e40f53bf08c87ee1f693be9be93b589ac4c67be53df21da6f94f6c0b278053d721fa6f94d4c2469a2a3c54cbc65a4fea95a4f952cf196801a00f803600aaa9ea56926948fc65a006803e089861d477cdde354ca360a0a6d508cd3524cba26a4f5801a2a7803e2a28a7a00a91de08c821a253923e4f78d76351a62a4228d524b383460c9a6427ac83527a8523f477a3be48f93d975bec3a75b626b8f593da477923f0b7923d727c9ba26b893d30acb92a5b4c2726aaa79298cc262988c29697ca0e91fa42e1968aa968cca0e90b4a4b2808a4968ac5c62fc5a1f10ca321686e30e90c5a1725b8ed636f513b1aa866a44e5a03277a26a9b3550b28f9509536c2e650b4a3f28fad09534d4da181860e64d960628f860618394da534950a3c3a7a668580baa2e9a1e9c49a1a680824668a8f532528f529cd5a2b0859765536d50a5369a27214ad69536d50a53689aa8b954db5428f0e9e98a3e183862aa2ea7121859a320ab891608fa3aa08b94d9551e76e36f54db55180e65369602589956e93195fd536da2a25394da6899a3a1699a4f0869d65692ddce691c1b67565a3b5d782da57f5a371f6ad6968cd50a3c38a3e183a7125375a2f29b8a822fd5547582902a506894e53654df03cab4aa0f49031aa89021b954db53394ea512941a50b94d6536954653782463738d7e09c889a27bab4168ada0668c9a4a5dd560b58295d202d9939689d7820b69621582c0b202e960967dda0ab8a9a79542d50a67d860e55b860e28f99f60b99449684cd469e35a0f727865aa5659f728f860e0b782e2506550b183961a181860e6889a0a67f8616b889a7928fc606183861628f9a2a5429a0a688ae2669e550b6838dfa68a860e185aa8267d950a091ac3a6a09a562888d7e8f58f0a699977e9eda7ae226894e0859a2e691a5a69cd550bb0e950967dda0e68a8606183861667d9a026848dce3aca3d6681976267b894e8f759f7aa09a0e68a860618386161739a2667d8eae3aca7ae6979a3268da59a69359f768e9a3699591562d38f0a67da62a58359f73c2a7b667d5a37b779a3568ec246256a5420859a3a697a59a3c2a7ae6935a3b2268a2235fa656455915a2d390969cd86aa9759a39950da328f59a1e692e70267e5a338f59a6d689d7865d98eb2998975d683da2a28f860e1859a0e69e9a86aa0a3aa92a8efe697896a2579a829eb9a3669b9a4e9669785683da2a28f86061839a0e682ae2668850931f786aa22689e619a9092412a2d1683da263ab8a2268a860eaa0a8ba9eda7ae8ef9a0e6969a6a68c9a4a0918d7e226894e27986aa19a90922d39b0a5e05a2728f8606183a542688a3be689654368a8a3e18385ce950aa828f58f0ab0ea3be69a97829eda7ae6969a7e68ca59a6926543682a66267f5a2b28f860e5869a2a8ef962168ac6161839626181960628f961a58085ce9509a2a57f65433acac3a5875a2bb81956d28fc60618386161739a2a28fa54255b8616183860668a85ce28fa5425e18616183860668a85ce28fa5425d79a2a28f8eb61738616183860697da5430b7960658995fe3adae0528fda2a181860e18585ce28f9606589962257f84c6a0ea536168ae064008eae3ae8fda3fb961e18a84be57f91b646e9c9e08b9616574851e087a5427b7683b183956e28fc60e0b7975e185860e0b79786183860668a8a3e0b785ce97de6625d94a3f0b78a3d727c96697d4a3f18a860618386165d797825e1976628f972d725cdae3434a3f3abada6167830a28f5a2b183a8c9583e8ba9ed9a29231d0028f388c5429e83a0c94a3fb87ac3ab8b860ea32ae1e8038a427fe887221f885a28f86061839c9e72590a6) (ReplayFast.packedGroup 6 0x1818bb689b41a3302a0c1052c1a247e814a0a7861a1fb828208c872a28e8a962a78aa62a28a7a23d8952501a1c2181a7d20ad92024c5813225593c64318189254e57e4f048f74eba8b11fbc26a006802a4e891d21858eda52dadbea0b81720d292ca4bca8864f584be4df80e2948461b06891fa052829e186823209a88f639987e2196801a2a5803e2a289524fbaa86a568ef24e193221fb937e4f5923208d8c6a4c3495328d88aa2a28bfe3028c1a4e592f253484be05ca7c211f84fb24e84f923dca3a287865a2a58a9e2a98a8a29ea1c23ad93964e793d6a56937e4e1932225487ee3068e6a4bcad9e42447ef947821e48c461b39981a247e814a0a782321868eae1fb88f616293751fbceb63ab8282306a7d21fb48f73ad8a962a28eae399802a95f8c7e0d087ee181858a82b92e11fbc58a4c4461b1f889da1ca90aa4638d7eac68d7e42a88f61f889da2878c0a18689560918a4645390ba261908e1aaa57e1fb461b42a88f646489521aa87e22768a1e291914e42e90c2261905e7dd909604c823e980861a46e519347d93d6475518f23da57e4bb50ab17388f61f889da95fa82646e81322558a4642e905e1ec9f7630287ef1fb92f523dc7e230688f6ac785ce17ba82604c87b242eab1225591c923dc7e227688ee23d8a46431a4810a7c26a08c938242aa57e4d393c24be93d230685ee35f918e0a78e7e45890ca2918956476518f3ab8eb616293cd42ac2321fe93aa4f593c90a7ca3a274897a27791de4d4414b068829e42a814a0b29239052c1a20a790aa09a918e78440070528005463c1a20a7a3c242a918e42a91920b29271464c232488aa720b2926942aca3a09a8232196801a2a58a9e00f8aa62a28a7a4a5928e4a9a1c28f08c6a4ac922230292ae464a95a3bc91aa482822a0859f4d0a7d3be08c826a06891fa4f593aa79b82ca48c82ca50092724f582ca48d923a25486aa0b28a1ea9c93fa7e590ba4179f760a790aa9028d7e8fb89864235f97254a8a2a5193cd79bd3d609a82322ff9e6ea9b92964a489da051905e42ea94a3ab8a962a2a3c231f92b2b708eb64ab5e6f4a39e130b29231500cd863b4ac4d4fbc9da1caa93ab008e7242e88ee29152cf4a58bb64ab51fb47e92cd488c9da1ca8dc6a4b41a347e81a24b351fb0b99221468e1c2498500f3028d7e39c41a309a81a248c826a06882de47447ef4f593091bacb3a1ba41a38f081a228e8232006803e00d802a40391fa4fb87ee49c907a17c8d7e5008dc64685403a9c92694fbc2ca47ed1fa4efea4e482530f0879f4d151c65a006803e089823b282aa51068ceae068823a361854508eca9e2a98a7a28e8a962a2a1c247eaca208e93fa9c28eb60b292ad068d1fa8f08a9e2a98a7a28e8a962a2a1c231f81a250192b208e82ca4fe41a32a78aa629e8a3a2a58a8a8708eb6068823ab1e41a300d802a06882322a58a9e2a28a7a4ab930e500814e30688724ef9e6d47ec2321988a9622a8a8a9a6a57e4f08c7e4fb93fa0b791fa3ad92014fed26a3ad92714ddd36e3ad93754fbe57e19888aa9a693ee4fe82de47253fb19888aa9a6a57e4fba70a4fe9e070b791b94fecd7e28e900e17b8c1a1e982de47586068c8886689753ef28e900e006803e00d802a49a87ee49c907a4868d7e37185ee468ee0246853c336193aea218ea94ebcd863b4a621265ca329ba89954e9c2e250b535b006803604753534fe93cea5894094cbe11683983ba7e852ff842a0da0ee9f954aacdca287872a9e4473f9eba8ba1cf523f00680360464f77847a1860eaa245265cdd2b6c439f09d8f7509ac99609aaa5e09a839e488c2e2468439f0b9826b265826a0e792024ff82de49c439f0e7923e48852570b4920946cc01a00f822646c523f0e791c2265839e0b793350e7c9964bf900e14b801a2a7803e137822646c839e8fe9e1248f93624f9925613185a29e39efa18a8d4694193f90e7c03e14b8a9e137801a08991b23b68a962a980362a28a7a00a91ca47991a2131821e7c2a1c247da6fe12f839e0d091ba7b69ebe0f59ea948fc03e006822646c89964bfa3fa0b7803e14b8a9e1378eda0068a962a980362a28a7a00a907a13182d27c2920a87086160d192120c9923e4ee51b33618eda28c865a25988da269a7beaac47ef1fb87fa48d93d6498426b09a935aa2d932d09ad32e4d6935246c92aa1768d7e0918956373899608c8a962a78aa62a28a7a40393a64eb8f060b7920a486a7d2ab8826a166a4ce13192214ebc2de49853a7870a8354d6d32e26592564d8a7024cd532f46c917246e932e9f0823e46891ca93191c14d4c996a9052bfa9a91a946cce6608c8a962a283d231f92be30683d214b8a9e00f8a8a00a84de472834246c935282051b30cb91b14d4c4c6470532f265aa4246a52bf08c89964af8246a2d93614afc01a00f803600a92be4d882de41e52bf1788d7eb53915a3fba2a644192bd4bfd19a4b3d1724aac2de45e528b3b694b548fca8a00a834614b8a96)))) (q (q (q (ReplayFast.packedGroup 6 0x58b82de6a64f130228b060fa8f11729d976131997d6a8daa28265c7b086958d71bc9fa09ca4e29655c6b00f801a1968226a945c630b79681715c34a82a5c4b8bd8af6b1c5b430ff840a8285b2b792a5ba83c5b0b773836285d5aa30db9f6168dc83a1cca60d685c22e9a95a0f112ac951a4cade1a4595b36b8e55534d4d20da836671854d37128372729540b0d793fd501cb862b98e322fa445f1179c75500cb2a11883411c6eb662d144e31389c7a8c59cfe1c684e2af09c791c6c4e271e871a0c69cf11c6dc6e1389c7a8bd9cea22e891a24194022cd871a7159cea1b688a60979695500c4e29ad9c794ffcb06b1b53eb2af83562c18b454f7c1aa0a894994f2cad633c8b714f0c3eeaef48ab2c488a9380ca4270e44ff1b693c1138c4e234f93ea26f89ba26d891e267863619386427398e9e163923a7408e567378e0213f98aa6be85e66a844e373f93ca2b9ac5a8ef93ea4f293de73f8dae73c88a622b8da6740927a73786a273a93fe22c84d64a084e273653ff06981ea07581e273b9c6a7158cc20dbad814f2d3ca73786424fa53fb5e982166b753eb73493ea4fe9cfe49e83be73d53fb73483be73d93fa0da834e0d99cf272fa9d271553fb4fe88a61a89cea229995a4f388ba71b53fb14193ce71b53eb0ee9cdd22ac8ae22a8ad69ae53df22980561a89ce94f5cce22e18c714f4c08206b80c94f3c06ab24527b39092794f2c3c60eb9cf54c1c9069a5482b06c874a20a52fb2c3a9a2af18c2149ecae6b16521b29b8a7231b403700a8036064506f252a4bd15cc57615c482b1be86d2409906e20a51bbae5813aafa518305291ba48691824c1885a4f25183460921a4c1814a198865e1f2817649e521b0529a2646ec14a4f391ba48692fa20e8a023b98a55486c74646e93ce052801a00d8ed6b4a885604751bb4f39376460d18246e82da486527b49e82ca48653cf4c19e0648653cb46082e248653c76b9830a6754d570148d554f0c04ab21534b175acd146ac6aa4d24eeb27c91a92b2ceea6834997b45899507ccaca07c46e327986e13ffc5da3ff53bf185adbd4edcefab7053b32539b091becac21be52f72b492f54eacd8668553a32e1ad854e7ced6aeb5397076a8994e1c456b1053833bcac3d4dfea7e052537776481494dbc0629db410f043ab6d2e9c10e2e953672829d694d8e06a052535b9b481494d4ddb2052534f052a50d3d5c95a3d548f328788f14d2c94a9d7532328ea2654c5c9e69bc53133adabf54c3c9ea9b3530b27fa5b54bdc05619e52f32a083414bbc8623c1a4054b8c05a99f52d759382165eb52cf01680faa8552cb8c5a7894acc09696252af01c86a21e3a8629ab528f4a382e60b698514a9d42e56282e25b4529b4a6954e5b882da613529b47594360b89591475c2e6475529761696ee0b79c394a4d78269d82de588528f55482de51c52834a0927353e927250752834a09b425e85283a2b92730b982de513523313b84f6811464b282abed0e3e1a686e4187192864247d862a061805a40691fa0e3a08a04982fe0e68a722a08a92006864648d923149ac172b2541870bfa80a47eaa120e3802a061872148eca3627389220ac523728485c948cc5ca36ba67548ac8de172520b29ca8dd47ec2fe0038036040872147de31a0c58a720038399477ec960e3827e0ad51db596958259ea7f25ae51d755382de51b464b192a3be17251ab1fa9b29192c64ab258172464464b18a8a360ad89aa26f89ca09fa8e20e3847e12c864a9e09193464919b8e082da0b9974d464e37e505518f463a0c60fd9e35463c3ee0fa9e71453df5a7f2841278850c753194ba3ad94c1430c2de57550ab5ea97a23ad97ad424c45aa644eab18aa809354c64680f49875cc832e5e249531818176a0948f7251a3dd1fbc3d20cfadb51d4c6021cfc4b2194461b2818a550a7c91292142333aa893a92841a39bca626955414b196801a2a7803e29e81a2052829e482823255293de4a592928ef92ae8f5929a19a928208d8d76351821e7ce426b051906241289f61ca866a1d442330a781a2052826a4a3a3c24ac82322a58a8a4a98c6a302aa8e4a9a3c24ac8f0a2a58a7a8ef92ae2f992ce186429f7db9d6e052c14aa9181a3068829e8b98a024d6429f068814a47baa5a46641a3052826a08c8a962a2802a068938e0a086068f0a7d24ff93624c18c7e0d08c1a82b92d5068c96e91b81a20a7a3be29e8a9625ba46eb0e8be609a82321968a8a98c8f0a4e88c6a501940a9ed873e95fa02e2eda2790a7e6324f441a325ba46e8efac3a09a82322a58a8a3998c6a06893ca4f393824d386063c28c0a3aca57e89d85ee4be41a38ef8a7a2a5896e91bac3a2f981a295f93964e78c0a1fb41a3b0e9a368ef8a7a2a5896e91b8be606888f60a793961fb939d23dd30a4c487ef3c28bb6186ceb28a1429f8ef8a7a2a5896e91bac3a2f9adde0a793664db922ab3093490a7c65a17b829ea168dc23718d5227f86064fa866a894429f4ec93b6) (ReplayFast.packedGroup 6 0x20d853a37a8a463a59b860b796893a5c83637a8a4614ea6326334a47269ac36291853a37a96860b098ca7378e911a0c9661a04e930b6951500dc65e052935a00d8c461f54a4714e8dea0b882ca0b78a467379425291cdea56b483714e8dea20d8a46625a63272f4a47269ac3614e8dea20d82ca6a64837269ac3620d853a0b28a453a1c2127c84a4720d853a37a82c25a1483709a853a16f8d863208de23798dd237a89ca2698836b0d938a4e398ca3b693be185a4564a296866bf834a0b69516a27a7d205d9a2231c997e29b8b120cb8dbe35d9daaa22901a190830a7d846831a08d6e36f483709a853a16f826a3af853a37a82e20b795ae3b68dea18593be4a2942659481720d2960657784960cba0aa190a0751fbd8960b0962d14ecdea14e957a37a8de2134826a20d85a6b75853a467958e55d84c63618eda1fb95923afa1d22918e9645d956e9b295861a187fa6809589291c62a4a247ef14e8836b75958e09a95761318dea37884d21698de69bf956e1fb928a1859566a0384be3a447ef14e957620da6fe55b84c637a8de21348e9630e87ee55a483755c853b734826a3788dea3f8853a73d85a613488363a58de637a89a618d862ab0d977a5f184c63a1483737a8de21349cd23f8853a73d8eda26994b6b0d977a5f184c6730adb65d3453b3f88eda09a8dea272853a5d982e60b494565c297b21859cde0ad94b65fa834a05d8ebe5f7973a1fe832e125a0be077a07514ec53a734826a1698fe23b68de23798dea27284d220d861652d8a4613182e60ad834a96e907a5df9cde512507b174a1be929a07d291d7ca73782e6514483720da7860b4970520ddcea1698eda37889ba28c9ce646c89660b497225bf97066c884c635ba41a9e796fa4a2832e81e453b3f88eda734826a3af82d214e80260c08032005803a485920641e861645d453b7348eda3f8826a3af8dc2169895641f82d2475896646c8c822778de237a8b161348d3e35b8e1245190ca9268a4606287fa14e970e5c59712aed867e20d453b3b68de23798dea27286160ad94b60d2a5ba31497725ef853a5d151d73788dea5dd971a18584d25f09177131a3e52c5ceda36189ba2698a3246c896690da42e36fa87201eabb61a081f62c58b713f8c9ca3f8a7d273b91d60b99175475dcee2728fe29f48dea4759cff0b99455475ceda361a6ca18494b61a19cee2728fe29f4a6329bf9cd209a8dc216994da255907e3af91d573bcfe298c8eda361a6ca18494b69bf9cd209a8dea37092525f9984e1a185a660f89ea351a62a8f3913e2ee8e193f8ceda361a6ca18494b62699cee3f89cfe1a1ac3660f5cff73b89a6b0d92513f8dcd209aa62a4228fe20868d4673b9cf6269ac369c397c573dcdea269ac365f95cef37a9cee0b4970973be6fe73b9cf30b4972173bdcd209a85a62558eda361a6ca18494b63708ebe41f9ce61a19ceb0b492051a1c966317814a3618de227289a628ca42644a868690d5ce70b49719734edd65e88eda09a9cd25c0861652d9cea73b97a63af9ce65d79cc2261a0b573bdcd25c0add65e8a8a6737cdea3b686163749cdd73acdea5e39ce65d785d25e25ce7b759cd25c089ca736e7d24a05cd3b75a3596cac2ce51a5a5b21c879546ec2d25c9426b46e8dd209a959637a9cd237884d23748dea5fb97ce13197563b694b637497ce37a97ee27289a6b0d98524a382d25c993be9f4834ab6d97815b2d7260b3947146ecdd209a959618597260b4add66144e9318a8e87872a14e0f883f66ca4adf0b8949d1a0cade2b6a42d09ac6820b7826a1a08dd2b7582c2646426b09a8e851a0c26a37486825728e8718592891a0cdd2b75a9e9147c2ca572426b7348dd21a08dea5a3826a5b989ca370966e57d82ca572851e17496229f4886f0b89439147d68e59ba8020b295ca8ac90023fb851e0b8832e50ea7d2588426b2698dd22ff8e861a0a63257282c6295a8ba294943a1f6886e21596da5a896b609a96c91a0cdd237a82de1a09b8a98c82c263446830b78e863a59cd23788dd237a89ca1a0add64a382c2646a7d24ef9a761349b3a424834a13185d283da07e87583d6077a1511a1ca6e26e89a6a1ca42e00881f61a1a6a91fac2da0b0949d1a0c7ea1e6814a1a087da73485a20b782123a48e863798dd227089a62959c3a4fd87f21f99bbe6fa91ba70989ee253abb625c9b3a36f84c634fa78d46eed2e97988d51fac2de3a18dd21fa9c0e374928e0b0991a05d93bd1fac7da2698a551a0c7da0b79cd20848e863a58dd22698c4a31186827039a5a98ca4d645498fe06691ba08b85de78546831f682de3a189a61a087f61f78a564d88e863788dd227089a64fd95526faa41a12f8bda3468ade1e546831f682de3a18e963748dea73686821fa9552737c4beb655cdb98c82c273646834d88de237489c226993f66fa86826ef5cdb37489a6646a4b293598de1fd949d1a0c6829065cd337497aa73498aa98c964a0b79ae9734cdd25ea82c25925cbf)) (q (ReplayFast.packedGroup 6 0x1a1822eb75855200d853a09a88363b685b23788dea26984d22c5854a1319f0a7bf9efa1759e065708ebe571454b37089a65f29f06598854a5994b17084821e1acdaa256f4553269ac3614e83da2729cda583450f14391be1548539143c3da14e89ca14382de0b291a69f482e245b450f269850eb0d91e9143c26a20dabd614e80361ac89a6259a43634f8eda3708dae3c682120c085b24d793f2131850e1909ef91acc9a6b0d935e47aa7864f8454b3af88f50f6c3da14e854a46f85531af91be98c9ced152c3daaf582fe29f830200d853a09a883616c8de2374854a15488b6351821e35d8fe218a9ce9154c5b21548eae1ac91eab1d91e11acc30208486b22c59356a2e935d2c5c4c61749e127be46b34c082c298c9275154c30209c89fa26985520848b1613186b27c28ee64c04b170bd83024d5935e3b9895e459acb91acc4c61749f0a3a29efd154d1b647191ea47885d28dcab51152c27227e8dc226982de15291f246d91c64788ebe174a606ad443db00d883614e826a3788dea37098961ac83da0b284d20b7854a56fa7d65b596161858ebe3b69175152c2de351821e23da7563af907658797ca3fe986d0f6c6b2625883614e826a26983da0b0854ab0d96d1152c9a6152a2e6599454b0878d4637085490f6c6b208b98963a1803614e826a20d8b16b7583da641a78662e43db0848dea37884d216c82723798dd22728dc218583da1319b26253907e9f68eae0ada456361928a05dad590f6defe7b6912a6c99a0a98a83da41d8ffa154512b174a7866984b1737a8de2134add6570961a59996d218584c6174821e7bf46b344a86b24758b16b1d95c12c5d1d61ac80362c5ac765b84b1737a8de213491d61ac98963a1803614e826a20d85b209c89fa48184c6175824ab3f900a3feac763de913247b961a0a98b1605396c234f8d863788dc2269a6863ab8e1a1a08cba3228c528575207b1d9665475c6b244a989600d853a09a883616c827227e8b1634f82ca56a95c656884c63af85d29a146b314e82de14e989644a803609a883637089a62c58d3eb0d821216c827247584c615286b1475c2c262e512b6258e8600d853a09a883616c82723788dd237a8dc2269861698c912a13482de481928a71a8b162598d3e36b91d6730850e65d82da4069c4a541450f08485b227e84c61438fda44fa5963868cba32aa155481da725f284c648199d544aceda98c989614e826a20d85b209c912a586a6323709e4a599512b625803614e826a20d85b209c8dc244a8ebe58797ca73dc4c648195f144acdea378883600d98961348e8637489a644a9602131a1662c58dae47595d287b836a7fb512b185803614e88363788dd237a89ca2698a321349176472928a2c5896644a8dae47582e22ca95da508901a712ddaaa2758973a1853a20d9e36185a6326258eda4a29cc273d82de57f962a71295d573dd9fe6a3995e712c5d2782589778da6324a08eae78da6321858e8600d826a3788de637489ca26982b20ada45624e8176b73928a0528c729538b12b559daaa22901a6588ebe657560f6259cf65694e8719086363a1512771295c13a1cdea379839200d84c275a853a09a883616c91263a1960e56995c6568959e2ee837a0c2a112a109f89583cdea379839216c9d0258795fe5748bba0c2960e14ca0028ae80120c5560f57495fe5878dd227289ba2698a32a109a1a8029ffe0b28d462ce961a3b9960d740c37a177a1013a1cdea379839214e82c200d853a09a883616c8de237a89a63a19d020848b1608b9d92134a269740d8a63af9d013a1c5b23788dea3b6a11e5ef837aace8e866225127b758dd200d8de69798dea0e49d6a20d853a09a8de213485322ee97ca4499e170b782c2645512757191265915d6b185803627282b6737c1d613057bf88197be8745b230be82fe11c586f174a2b14a1cde2379a41aa11403700d86164a28c469bf89ca73782b6440e67e002a83d1afc2de4cc403714e89a675aa6fe14e826a20d85b209c8dc200d9e6e56a95a275b959d00dc9a6785a6fe14e826a20d85b209c8dc20b08036131ac360b786b3623920661e403725989a63618ee21a089c29bf803637a8de21348dd24a19102906a4526c8928a18d986e475adce2cc901a1ac86be8a45e177858dea37884d214e826a20d85b2269822e78d9e720849efa1319f070b09d9179cc5b279c95be56a821e89a5e7316c9e6f9bf827237089a60b2ac36599961a792dd6e57b5e3714e89a675add6a56982cab0d964175ac53a0b089a675a5e173748dea1725e1318a9efd781dd920b7a7866419db325b9165764c2deb0d98b975bc4c64815d6b0b79d03b0d98a173dc2de6285cef0b0927d73adf327b4853e7c15ce7002a61d734c2c2712c2ca0b194316a8c2ca5b458cf0b082c650758970b082ca59057bf14fa11d4e3c2da5205207174832e932454b16c827213185d6152ab8a40051d79dc9c49467daa27694fe308b8d767c74e97a2e822d291c00e97f4837) (ReplayFast.packedGroup 6 0x1948dae9d9499f12fa9fe67e8efa18aa27aa3b80fa343839a36b8dba3678b5691f899a26780a6076847d67ee2521718f49567c0fa3d2ac7e39653bbacc98ba63285da6474ddb16785b65f941a33be9c961718dda0688a0e91f839a29188dd068cefa72585c6a3b822e3769c4a0689a5e28e84be18aa292a7fae0a03e875e0e6899a3438a8291f8dba367899e02982ca815a0be56a95ae567821e13193b9376e2ba7254b373be8e5212f8d1273b8d191a4cc422d68d15068da5e8ad84be3be95828c88dda2f28b9e8c08d0e21f885a2cd957e56181a23948e5a34f8a0e1b89589068da5e8c88bca8c08efa12f8b9e343a2b656089da0688a0e35aa47d068c5c655e957667e84c6712a2b6560885a561872a21f957e1aa8b361f684be3be958a1a481a21b8866a141a2927f7632303e83964ed83998c0e2b612f8efa3449ce207ba0f703ea0f58adc4be3bea4fe21c8bde89e5cef2e782fea989ced697da5e725e2523be8e5212f865203e95ea2e79c95894cefa12faa55697c5c63d2a2b618a82de67e85c671282fe12f8efa89e887221f885a052a2baa7f8b6236e8b56367ae0a951868a9f29a5e28e82d2894a0825c4970e02f821a3d462bb36ba2b717184be3bea2b6390a8ee34362b712f8efa18a85c67a5a8ee3438bca3928e2e1d7aafa007834694485864c1629317191f589ee8ee344626f171aa4989ac0fa57a62673438bfa40662530b782d25be506f279906d87bc2c264161dfac5a2a239661d73448b1234661cb2838dd63588e557d5df567d683a67d861bf812a0520e8a061812c3ba0eba04986ec65e7db8149869e44e239619f0b09641857cc4e052aa2d855c032a825123216912184ac02e0048129784de127a060f70168129839c3ea81460db4bf8a4283b60d3575995e0b49869831d74e57ba0c30b0987982fd60e8d759ef08babd667b60b7a10831a8c68d0ea238a6e29c8c7d82bc8a6b58608b7e0853e7eb6083562971a0b4983d81fe05681ed90681ac2c25b460570b782ca56f5e0713c84f67814927249870d80be0ee0efa1457cce92a0b29f317e5dfaa79b9fd17d3ce4238b9f4d7dded1e5de5f6f21687c908dc01600e82357d3cd3a94f59ef951a4e5261c98667b99f97bfcc0e84a59fb26199fa7d397a567ed9fa128973167ed9fa7bf89865c085e67dd97a67dba19d7ddc9867d3df7692a9f4d7ddc9868d75f6f3aea3be5e85f4f5c0944e0b3957167eddc667e97ad7cec2c25ba5f330b495997c7c2da5555efb0b795ad7b1c21e0849681740c17e1c85c6b71a9d0179cc80a19a8755771c62a94159fb26199ef8ef960d53bd75e0b799fd4bcc2de5d7498719085c626190c3061862a67b49872618eaa7bf85c618a822e8efa6ea67e90c27be94ee7b19dc64a0825eb8295d61219951430e6ea43099f9261e3be9ba85c64bc898667ed7ae6bb82de59352f3061809667b860e4bc839167bda0e28d91fa0ad82ba0e689be2a084f9261ceaa8ef9efe171862a26190c30de90c267b85da58aa8166a359ef08b99ee7b850c30de822e0e894ee43099ef654ae0a4a050c379c9e8d261c22e7be94ee7b19282b82a9ba81599521218986430995d654d9fa5d7821657f54ef17699ee654ae0a12794ed7bee0d27be92817c1cdce0de85e2af3a6e17bfc5c68ef9a9a5e382de58b5efbb8299ed3aaca0e35a89663aaa8717b2c21e08496dd79cdee20eaa8427ca5e6f0e883aa80f59f32e18cd68dd59ef6a299f217699ed6a2c5e217b9a89740dd027ed5e4b2f7812578dc21658b420700482068d95e1368083aa7a65e077a09e9aa3b83aa79f5d930ef9f4975ac02e0048119740e1920eca0d1729dca68545cef2d5a3ad736ceba5de5ca77f683be0e8a1de3d2a0f571adc6a80483a28495c6b0eaa819719c37a1239eb9712c4d21338a9200b8399266c99a26b8e4d6a8c3b27ba5a037b29eba0ef9e7d662c30a61e429f0a7a49d65ec282163596f3afac0964dc2d665059333af9a01625e8ba08d586f5d497563ac975952cca868c0547b160a36e163481320494be20394b1204c82620499b1505d4aa5cc82c661a535761a95d60b09731481cd863a751f347c993264d85da65351f347c85e2174997947cd96e17b9989475eac657c51c736180363a75177466ad45459cebe67a512b44a9166567512b44a9166505512b0b39129459d1660b382c2511516751e82da5be512b0b1956941eca6e2a0a8453f8ca0a259a42d3c6e3c616cad053a2d97665f9942370907923fc8fe61ea9765be469b1a688e13a1c7c61f28bfe04ca2b63a04a4f25b8a4d378e88a0c54dc3729995d315c62e941428b0e58ba60e4828a2734b178a6a399272c91e9b0483725c8d863b4a581030c25e030471329b9c651a2cd5a34e4687075a83d154c2fe4e1aa1d152c2c25d7453b25c8711143c14a31c8c5631a43db263899295a875909ac9c2269868900dc3da18489ca00d82b60f686123b6928a37a8dd2110ad9500dc3da184850e3b68d869b2928a))) (q (q (ReplayFast.packedGroup 6 0x18a834a941a45e7d38d3a2d5a512448890a245a29a04aa516016828eb8282bab6e81da4068dc247ca12e290a1210d2df8683f85067af425b8bf80c617181a212f8efa0969fe6134ac8e098c4ce375802e004a51a04a425b031a2fe06884bea9889861718efa096826268084ee7e0862a9419f8e36b8d5a359a6663468d0e7e6a156079aa2e75c837247c42630318e4638aaa6212f8efa08ba44e234a8aa21c8796875873667b425ba98899a7e984f213d9e7e01a822eb17a44eaf5ac2e259a5121da936695140c73beada6031422b0c8815f9db8e51031c4be3be815e99981a28378d7a3b0843a0318d1608a9e22074834a406422b12f81a235e8ec27ec8efa057a666837843a0319a5e3459f8267e9c9673581324399e2a07ba4aa2908efa194950a0169fb27218bd637ea15604a9f76007802e31093b6a8b80e29518dda87286c68a686a208a8e3e7ee9e823559fcd031c4be7229c820689f8267e8bd63be9c9632081a6220887e2168cde07681e6a99a63e7f286527889d760ca9fba17380ee1028aba1b6804a031aac236440c72c080c66f0969a6c19ba239a825a09887a24278ff214a40c72cf808243690ea3cd8f2e05482d2031443b06884be35e8ec27e08efa05799fa2f58bae837a666320940275d843a1f6888221f885a33781da98f86527889fba1738aba1b6a392276443b3b08d7a0578439439c3d20ff9cc27d5443b12f81a27ec9a5e3bea66683799fa2f5940275d90e67e09c9692a865207b843a290994257b999a0de825e1c5997e7a08072817a2d6916540306884be7e09fb28378efa72581a607981d292a86523459a5e7888a42b7180ee57b9f562c1ad7e0b0974d3b0cd7a05784be0688efa8378c820698ec250081e607486523459e1eb719f56578c35e4ffc3ea4ff54033b084be0688efa057a6668378d7a7258c820699d720dc940257883ea78780f292a81da75c92fe29095ee097a39a79f55e30dca0d5500c15e12f81a23bea0de3b08d7a75c837299999fa2f594027d58b2e5788d164abadc67308716941ae0a61c9f8d578cbae12f8efa1f6888221f885a337865217389d93b0c4be0688efa057a66683799fa2f58d7a5008c8206983a67e49d7e0dca1a27d59972220887e07695e266686528128ec165ccb2e12f8efa345adc673092ae941ae0a7fc871661cd9a661c9971868c3720f5a0d73c882ed7e4c4be8378c8206981e60748652345a04a789adc67d5a90e4ffcf224ff54031b1a63e50083a67fd86ce1b69ffa0799d7d500df921b386da4bf81e675c4d7b06884be3be815e67e8bd6837a66635e83ba0e894021b1a63e84186ce1b692fe0799dc1500cefa0578d7a0e883ba12f81a28378c82500887e345a0d686fa0dbb718651835c36a2af81a64fa90da3e493fe78f81d2770998f01190d1500c15e12f81a23bea0de35e836a0e883ba2af99fa2f5a66632081a698f95e284180565008d16663a1be43493ea77090da0748f924ff9e3d663d972b719cc2941ae0a84099a661cc5f261c540312f888233781da6669f9e1948ec354282d261c4d7b05784be0688efa8378abe67e8bd62eba66632081a65008ec276f804683687da220887e2168cde98f86521738d7a1b690d22764d7b85b83ae83549db6669992578998e65c872a27682461d690463f9852ab198d7a92199a5836c4be0688efa0578ec276f804683794022af99fa2f5a66632081a634590e6434a1be2ca8346831c00a0078129439c6c61b786da98fa1a1434c0862c1a7fd3b0cefa06884be83794022af99fa2f59c969998c8237e81e60748652345adc686f8b0683192fe290a0da2d190e64348ec1836c6c61b3a63e83560c72af83ae7918b368e486c61b3a63e85b540312f83560dba1be5009dbf77383ae76f540307980961949402345604b7899fb20f79f897f7dede0e89ec17e7e1160fd9e3d78ac66286e415f0c6815d73be15e11c5a5f4bf83a67ef4b3784283a285c415f12f81a23be9c966978cd62f78b3673ba4aa1949e2a7e79fb27d89f8a7fe8a420f5950a7dd847605781d28e69d7e7f79e897e7df9e0e8932e4bfa05229083ee0d3950a8315f9f833a17285fa06229084025429f7611d815e074a39a7739ede0d49f9d73bcb366978bde3359cee12f81a23be9c9692a865278a9f568129f827ef9fca29084025429f7611d815e074a39a75d9e820a4825e563604b7d583a67e892fe0fb8a425429f7611d815e074a39a75c9e7e7f7c35a7e7c25e57b5cef12f81a23be83ae0ee932e92a865278a9f9e836a04a1629cee8315f9f0eb932e0ee86528369e2a8129cee5d385aa65f5e2b2c7a9d2aea81ed73bc32a0d49dbe6f4847678e84125429f75725eb06725ab568615c979c683a67f447c719786621f18149697c1a212f99fb9de99fa69783a60f09f9d697dfc60ed9f8167ee77a9df83c678a4b373be8cf2267cdae39441a392a99fa06884be3be899e171858a3948b36831ada636b92ce899499f67e84be3bea9fe2678e52) (ReplayFast.packedGroup 6 0x6118e469ba984a2f5ceba2f598414a1d002370983e5f8958a3af9842697a081400cdc25f890026118e469ba984a6c1979d400cdc260f958a25597e23648bca39197c269798420629a3e42ea7066124e478208dc33709c623708e464009286815a6ea49394014a1d4d268fa055400cdc28159a3e4ed4e470b78dc35b49b763709c8a81e4e0b26889c23954dc36dd96d26c98dc23ab82c26419ada9c08e0a70a4dc36c99c265b48dc270882c26419a5a3c18e09370cd922f28f1a6f09c29364ea8e1d18dc2364983e5b482c2641adae18193e64f88e45364c74637096d260f9b5e7209b5e1d18dc260f9b765b48d923ab8dca72999063829c2ab6b9286178aabe4008fee6f89b25729c746370a06a60f5b5f1d18dc25b4983e7089b5e709a1ee6dd9c8b9ba9b2670aa7026b65b5f1d18dc260f8d923ab8eb26d79c29720dc266f5c0c6b6b5a076ff9c023ac9c053a1c27637385e63a158e70b696d5364ea8e36453af8f09c29364c746370983e6f59b765b48d92681a4fe70993ae70a8dc66c98d7e6399a6217b8e766fed15a3fb9be3b1199c9639c6066394d931d18dc25b4983e6f59b767089be21819b2608b9ada0849bfa8f08d9270a9c2616f9f0e17b9c816fedb266b682821719c2627ea3c270a8dc66659132902a3b24039a629e89bf9720c2da698a57e50b5be31d18dc268158e7639adad4a1da6254298e51efd2861ef4e8b3a2942d6f7d90e0b096d93a2ce8a0b695bd6f5ea8e6f55bdb3a2942d5aac27227e96a96f5c74637096d260f9a5a6f0ceda6d7c2c23829905696da5a6b65b13b57a6116c1d58a91897c1696d6d270aa4626c95a075b4a1ee60f4e8b0b382c6562439f092839d38adb329849a05370ce8a3708a3a8208e2a68fc6164794e2b562984a38a98423ae9a5a5f04e2b5629a3e6118e2a697cf0638297c26128eb6696e4625e75a3f2f5958967bcd7e7c159ab951a3fd65cc61247958e712d8872afc814a816a54e05c876961cc60e19458173738dca70d52a75b58ebe5b6524f03192a5370ce8a370924d5aae9569a0ad01493d8165aa8eda49358174ed96ab5aa82de5b58ebe5b6a6ea81556ab0b7940135ecd7a3ae8eb670b54035b78eba5b553b74ed9401536c5d2aaf4dc33a28dc24e954d35b68eb65b754030b796dd370cf06370924f49393b70b792ff598a7f258f4dc33708f06493c2de8158e0a5b74dc30318eb6370524700da965479ceda47151e33aea3b146bcbce896512f0eca1b5448ea2272550e71f581491ecc7fa1ec4b672188b653b0c1128b24e8b2f28ec243997e2491924e28ea0820b98e8943ce3c261250e70b78ec32f2958a5a091e6478a0560b88e8b181942e391c1169534e2b28ea081364c5c61818dde2848ef2364a459382c6164714dc30b796d9364cd5a8fd4d7b70c8ebe70d4d5763182c25a04c335b7ad165a04bcb2f296a92f5c0c65364bcb6058bca0b79bd52f2cf0a2f249cb37a89c92f2ed6a2f298e65aa8c3268f950a9e081722f54c3330c9bda8ef9bde2f298e698c9be23ac96aa35eadfa3559b5d35ecc326f68bca639a6326f88c0e0f4a3be6f78eb2b528d7a6d786066c485ee89d4d7b2f298e630c9bda8ef9bde98c9be23ac96aa355e6124568fee6c4ac4666a4bd72f5942d30ccc329664bcb2f296a930cd6aa2f5c2da6054bcb0b09815272c28228d862298889ca8b04bab0b682c250baa826444b370b09911149cdc635f824a17ca3ee455915a44d8fee382852638549db98d898298e46eb25680be1ba499b2429c1e3049a85242cc0ea7249078c68ae28c58dbd187c61e1de91511e8ca3613584ceb048d36b5b473713584e51afde02803836e88e42af05d885a0ab84be1da469f8eb8e510abc1760ab89367db89c227187361cc89a22488c3228d869d0abc85a05d9e2a1af80260ab89c690f84be03881ed1dac05a07b474305b8732831473705d885a1f390f2271ac551afc176010a86aa9d816d1a7c9ce1d0885a12f81ee016abd1164c6be46f452b0b791ad140cdde91689aa164443b7a085027f3434b4bf834a0eb8b350d2da5e7fe426b03ea399098e0c6a76425b5349c85068c50685840c7031a2fe17181a212f8efa0968e4238a8e460d2862a9419c6a36b8d5a359a6663468d0e85581e6a8b9cc240691f1096c4be3be825a08b8a0e91faa6291388722f7a51a875826a67b425b12f8efa10ea66609680c6261a2fe92a85c616681a232081a6a988262855a12a18aa50614a8bd62f28e4a38ba45e1a28dbe448890624289168a6812a945805a0a3ae0a0aeadba076901a47c8e8a84ba0b27c99ca6757a1a2290a18914adfa67f99e06343443b03189868bf85c606884be3beaa620988d9e96188de2d88b5610e89a62708e2e9518016855869e696443b2d58b62367aa62946868a855912e2aa9f4e2689fa67f99e062ea426309884d10d2c14a78a8a2e05dadb1096c0c60968e2e3928bca2f7a38a2f581a213889868bfa4aa17184be3beaa62913a15684a84ce)) (q (ReplayFast.packedGroup 6 0x2f2860e062a78260aa71e04c872a97b90663fb97c2a7c979e35fa2a5014c14604180528ef9845014c1466108106001a6326128d922f28eb2014adfa04c97c235f839e5dd8c0e8ec85ee457a4ae444982aaa0823d0e7c146041800698c984a01497c235f82826108d922f28bb63718eb227ca7a27759829014c146041800698c984a6108eb23648bca5f880525dda61245591369ea85a65e7423f387942d014c146041800698c984a6108eb201481063c28d922f28146610942e041800698c984a3ac818ab789829014c146041800698c984a3648bcaaa0a7d260a89aa5f0a9f2762a6465ff4007041a3be051971a001839e6f64007051971a6f6814600197e25c6810608f84b25ddadde051974a04198425628d922f297fe014880a428a5321ba423f05198460519842041a3c26128d922f2823e5dda31e457906a428805108fcd922f2814661081068f0984a3ac8bb63c29842364875268aa1b61289749001c1465c69bda041ac3a04181465c6adde05198425ff98460418006014ca3e60a40071aa8d922f2872a2028146562895a2ed827637289f2090924a490974a02f86ea2ce90363d5a3d24178a2623c805219ba5ee22788a23008c0600141470418d922f2814608f8f0e2cd8baa0a08606b7cadfa0aca5525b68132245969629687da220885250b96be355c72a97b90624128ee92eacb36041823e37a95bd2cdedae08f839fb0e810508fcb3650b98e63648bca2cd942e041814608fadf20a0a63227d88162ea96da0e796de5988bb63718d7e77596be9e896161268c0e17ba0fa3344babb6b8b37051810608f890b3c286068aa8916b7e81da296423f041a3be0518106364890a56fadaa56f823e2cd96150e7d6da8f0839d2cdd6d62f296da8f096de8c7915e41a90a25af8a3f215ad6908fe3c25b786025b695be5b58bca2fc823eb77969508fcbb6202823e5af885605e9e69272c846296490bb6b890a04182c2b7798d5242c1063c281060518d922f2a3c20b0990e642991208f98f61acc856b4a423f1f9acc1062c60e063a781051c1468ef8105051c106242818a05196da6dfa6326058eae3648bca8b989aab6b9b2e98c9c36aa0a7b69f49c026eca5ce69a4147041818a2428d922f2814608f89ca5a0423f041a55298c8d922f28dca1ac96de5a5a2e668989aa5af96629738a3e0ac823e931963d1acc9ca041414798c839e0519b7a3ac9b810e7d6de3ac96d5051edae372a6328b989aa3abaa829eda7d2681839e70c9b326ed9a6e1748c120519062930a2b26b8439f3ac8e29062dbde2428106062839e3ac8baa5b5418b041818a0e7ec3a50b89ca1ac418b355818a242839e3a246b30b195bd0e7ceae041a7b6b4a88561ac95be5b796d65a596be4e78612598839e58546b33abad2a2158dca3648bca1ac8b361ca8eaeb4a87da8b989a627da65a2ff88f24118d7a2ed8ba935eceaeb4a87da27d87592eac2c2642490b041890a2eaac3a35e8106b0eadae4bf4d7bb6b96812eac10635e890a98c89ca5b7490b0418d7a98c8d922f2890a5a096da5b796d63c69661242c10635ea6323648bca3c2a2e626a8baa6df9c2e6cb9c368f1915e41aadae98c9c36aa0a7b69f4890a70081466ec4bab8b989aab5a87da2f28baab6b8dc68b989aab5a87da3c2a632aa0a7b69f48e2a3709b6ab309b4938ad7ca6ff9bae9739a65370c5b23c6a7aa8f28e292eae63227d9c326e0827216c8dca2eaa7aa0b69c0644c942e23ca7d29f14d7b0418d7a5a096da56f8dc25b58debb0e9bd9370cdca16c8d922f2a7aa44c8ffa59885d68ac963d35ec106272a7bab6b810625b8f0a0628d922f289f6b4a88560b098c664298b663d85b22ed8f1a4aa99127538c333618bd7a53a95d272ec3ab6b46b30b098f5062c26e09c98c5041cdc2041983e562818ab45984a2f58106370818ab45984a562983e27286b1062c10660f8dc2611818a3ad90f1062c1063648a16562983e370818a1ac900261289cb5f08d7e18182823648bca0b9a82650ba7d205d9776b7d9829062c106611958a60f89563648bca370984206290ba90286b20a097c28f0984a488a3b260aa7a25dd46b3820810737081061ac96d2272924e8f094d1272d2a6b4594011acc6b26f582de3648a160418eae370a1ee272adae37086060a086b20418eae9f484bea099a6208b9ada6c999ca71d821282d832e0c29e791acc1063ab8dc21ac858a37a46b31aca3c235e46b37099c223ac93ad041c106370852e4e98c325b48d922f286b24a196611acd3a61ac53e335fadf54edeaca22353a7370810637a8e473bc858937ae05687b41073648bca3708a1681f8e465b496da59881064ed96d5041d3a6181828228d8bcaa0982b225489225af92225b78dea04182314edd0025b7928735f9286585adf65af82e2254942d4a1c2829f493a5391c2de39150033b889c9391cdc25b49c266c98e46698a3c270a85ee35f9bfa96f4e47370a07e5b482829f4adad370cdc260f958a4009286) (ReplayFast.packedGroup 6 0x443cdc641f4eeb03389423ba85c6283896635aa87218aa80a0b0817f05f991d3baceea25988a6033894219186424b2910e739a7760b0987a0c29fd272e84a2ad399167df835e0d6a0327668b6ea46510f0849ea6421c2c266250570b096d93bac5ca1818966033894208486469c5a8263baa57e1909c764b2a3523d5df367bd9ea67ad830a5a04eeb0338212250864625992ca0b694ba0c2898e7a94e770d69f7d378cc0a694498f291a609250c21225b8f0a8ef85ca8f5822e23bad0ab0ea46e0b08bf27d298760c2a2fe7a948efb5aadfaaa388cb0768125149c98617240cf0339816590417f62ea7f263240cf033981644340cf05f981603388ca59988ee00194da27b8f063bc96e25b98bba14948ef25993825b989fa1498bba2f096e25ab95ee3c18a0a0c28de280348cb05f9816033966617196e627e85262eb8bba2f096e25ab84be3c192ee23280069d4a6e5232d5ee0c291ea47b89664b2862a805811617ca54e57045273718e161499132570a40a95f88c9088ca7608848eb04680fa03d858d199c27267b417f60594320b19816590866660595c205f96ae50c80ce5b98dc66c69132451a40a4158eea5b0910e0a0a7a259988cb58687ab17ba65505fd81650c82c6605964250c95c205f96e6199cef203a85c6443417f605964203389fa371817e001821e9b9958a351894223a88ee9d491324519c6e417a40a3db90865a18e720a588ca181a476a098bfe263866624d966604ca67a5b0900e1ea96e21f6a6f505fd816033910e282896637189fa47a91ee181a716a09a872599813234f8d7e4c39132451905e9028f6e39d8e7217b8bfe58695be05f96c21929daa403820e5b882963d5898eb599699605c0ce8ef98163c2982a5928dc6aa396362f09b1a45198ce415a3d6b0ea7b6001964679c963160acf0aaa381268f5ac3a001822e2fc97c20879f49605e3be8f5800608b8f0aaa397fe2fcad6a5f0a2467d285ca08795a604981dab7e57c35f096ee2f096b15ffea8e5f8ec3a04957c32ee8bbe5ad579f569a6e6572577707fa8c10f6cbc29a840cf59396ea8f58006087896e033a3aa5bd40cf27ead6aaa387da5ae8bc203383daa2f4d5735595555d2cd7e8ec8ff693c40eb536938203a88dd1b8cb3a35186e15b6c2da52540eba568d6a03a807a768832691956d335a822d5afca36542860e18ea79e861a0aa0fa83d60fb9e668479092892569767d9a215a0c3e6650510b2299109598c00608b82167c849db1fc895a35f89d958fc18ea0949db30286aa27656176e39aee577cdca8f755bf183a7a2063a879562cd464c3c9fa8e94e1f9b9930e23b8e1e44c510f5ba96664439685536da1600154d38929c567995407773a1721b4a16d500e16613b9fd14dfc14a05d9e2a4df53ef00ca8f14f9c126282a8c54c2cdc651947b330287b13bdc9ee27d8bc9186cef621a861927fd1ae1e540bb02d80ba57e495f25789fea15811e29193094ecc0b602e95dd4ebc7e24fb53a72c3ad114a9cdce4a94d8f1f18d8d20ac04a20a52cbaf092c94e7c60eb824467325846513ec92213e4ecb0d8ac890a7ceca0a752e307492e1336ccda50152ff27b93b11bec04a1be52d701ca59d452c5d693440cf27c9149013c04e03352ab0d8a3954a9c5daaa952870beadb92d2cabe2d2524f8c28e51119c40a119430702b830541fc94e41f524b1e784124be4f1b05c8f1ab5e4ec71978662439469baff86991a2e2da2e08aa91a0e33643c42af5b882ae70f4557a56865a2378d6a2838966361a5069978dd23b1ac621a08dbe3958b868ee85561a2abd62aa455715580e9488cd863b4924620d9222b645243052885a1f152232598d6e2d88dbd457e7025f251137059a7d443e7f2590510b8cf90f32299366282a2dab3d4f572188f55428cd8a917a2da978506b93a8df28b6a45eaf842af5f29ae69c09b85058c1620ab50370e4a779400d7ca69c832e6754fbf1f281493d5cb6eae44f1b0be82fe11b4e8b219ac2938ae30e2fa4e1f902a5bd05ac14a05a4a1f287a66d37aecc60ab4dc36cf99de0cb9a79364e21e7fe8356825493b245893a36f4d7b1d98125227c8b62274d5753e95069fc9515334ca1299d4c0708782165914c030b294112eac21e78d4b372809a35296e2c6add4a3f08792d51bbd92663c98861bb98e1289c6aa1f7905e96b46ef2ce86ed23cc6aa1f7a555228edee0e5489f08799511ebde46910a0cd1d4c7661df89cd1bac21e46a466f914a659169db466e19b466d39b461fc9b6d0f2c97236f439f05da3b508fccd2442910e417913690787ad062c34e7fe414703c81ed041c85aabf405316a8bbe0de848e0f28fb23ef8ffa4159e4253640073648bca041814600180523c3a5525ff818ab7cadfa91d984604c891629687da220885250b8d5660a418b0518106014818a6899829062cd922f281460418006014a5525ffa63261297e2373818a5dda5ce5f0418b05197e20418006014a5525ff8f0e98c984a5628d92))))) (q (q (q (ReplayFast.packedGroup 6 0x2959252606812660096fe07981d2016a22a87687e69aba21a1b3a23a3358b2384a8d8d1f9e22a8918d1a1d287e5221caea98f480b1b786d288e87e7968a219177c73a2958126177880a1f9888688a47e7861884e0768b221f99e65221ca56613873a8618cbe3328ca6891a23a8928ad6992480b295984e1cea18660681261779802202a22a076888679996be1f9e57a5c782a2180a2051ceca5604981e21ce974e1f98cf658547e7295812607aa22a60685de8918bc21d298528868dde39680727688a0e8cb473b04981ea88a81e20758a566069d46752984e20287e6600982eaa589a227089c61ce8e5e19d876e1c54e5f295a2463968e5d2c8d82e613977a5198c1289291eaab7a11e2c8a2e15afd77a0f783f684796be89256ff2959e02600974e02f958d295c1262958882b4a50871e79831295ca561779d4675290862818dde395abd23968ae601b96db2fb8b927254a57049908628181ea29556c30f7a11d5afc7ba79983ea0fca0aa8818b2a1828b415abde0280386be0d48ad6923a0a95a6d44655a80b65cf56830d5a23958fecea047512736780a5177d1265f885dd562c616a4449cb02c958925ac96a272538f4e38c0a3039771177c5de049963e1cfc60e1cf563f5de97e65f185d25a054d76e59ba22029bcd519d46631da24a378d4d63038de1535dc123049a79519dc0a70f8c768928c1a69c53db6e39b3e1749a793b7d4d602f94a5177d126177963eb0ea55268993da12da1863b7946558fd8565f9971e09d97c64a997a1519d12a039945aaca940d3b7c1b60709e66aaa9e01177d1269bf85de3b7ac3a4f6d63e51945df449a6fe4f697e65de85de5a0e2065f1977a5d3832e82aadc671d90ee8929e66102a11d585e8421af558b02d99994f6d1269bf988e62e95c24f684be86191ea61ea11e0cb96154f6e6fe525987a56293d9598d4460b3956958fc19a799963e518814e512563f04e813e5dc561b1848651519d6fe5c594420669465585d0ee82a558b61e98ba623a9ba95654d35c4970e19a9719519c1427995127421a3be449538f617978630498394cdd82619a980d449d126563926b61597e65f1a4625e85127421a3be44951eb0f583de0f894d1449d086613aac25dea50618da186125974d2f5cd86b2a8bd5445c9f2b0650872fca246415d0566078bc261650572ee8bbe6084f570b397213bad4725c982ce5654e9756097120b3945d397d852adf981938acab2b5c4d6f415912527ecbba2f09bf1250ca762a48be9187cba237d431747e875d03ade1268083a26a840cf05f807637e861e7529d4603a8316033822e739abd622d8a0ea2e9336913806a1d18ec208aac5e07fa00e87488ce1e3a3628868e26015911689348cf89ba246567a34d033c31603a861e01d817e0339f22598a8ba0319ae62338d6e86148cf078ae0d0c5c0ea187817e033898e5988316049a3a223340eb187807605f80e918ce2be397ac7e67e461f3bc807705f80ce18c8076598861e8f5894286189fa6b98d6f128995d27ec63205f80760339662187a3d625989fa58349436ba9aee12c84be67f9ae63038bba892a246486a339187c61e04988ce263a3a1233d4fa6ab80b60399e01187c98e0c5c61e049407705f863203382127c88e9601d822e7519d4a01a8226b17831607fa00e919830a4f18d6e23399da2ee8e2a891407725080ce05f86320849f223a5822e12f896627e8076421a00d01dca4608ba2f69dcab3e01da29690b8f76089ac5e57a89a6acbaa0127ec4be751a8325af8651250c0ce05f8632084898e7c846333c286326ba9aee3718f066b9946644ca40a4a0960e3c19ae64e799fe8ec9a8d18cc0ce3c28632001894e0b0894205f80ce3c2821218c822e0018f061939ede27e929612899d927ec0ce253817e972a6e68fc860658546333baa44e03382c23ba8f0618c817e3c285464d98f56646991664789fa371999644ca40a62ea3b235f900e6239feab0898f93d5c786282abd673988a628d864e01a8ec2b17a8ce9c58e2a49a99f93bacf06033821205f8f0a3ba8bf27c588ef23b92962ef9be93bacda6aff48ef2ee8bc26f946330338f0a3c182da415928e4a6955627e8dc6665913290286327fa8d7e9f646332ff8c0e30294e256f953905fc17e2618eea00180ce085817e18c88ee6bb822e1729a8e4a0960e18182829f4a8227cd48ef00189ee17288ee0b0aa8eb5a938e62498aa62b989ab0e885635f8dc62f098a6775989d18cc5ca05f86323c29aee6ba8dc63c19ae651991329029a8e371a3b292e900e67f98a258f9ac93bac5ca05f8eea8f5960d3bae71691d89168f59aee6ba9a8e4a08dc635f895295f9aca67f8c1a39c915644d930e6c68d3e6af8d57282a871250d91e9b9991905fc0ce08489423ba822e3d585c619182da35582c205f862a190939e7cd9ef65a5848647c4f5717280ce3ba822e0018942084864618a86420b682c247a8f56646910e6474f57a09a57e71da2fe3d551eb4a39556) (ReplayFast.packedGroup 4 0x203980633d86be5cf582b32f91eb07a812532fccbea10971932fde0204991ea32f982a1c580729649c9560accbe88aa18680383665c685de2b59c96a888b922fba01e397d7421f8974532fc6c65c6a186803836601181da79993d23c98f323e490b632fa23a2af940a3268e5e72551eb78091ea88aa18680383665cf836617788065d051eb5c6812622181da7998cbe47aa239605c43271d57e38bda2195c6e2465c6812607a81d6078a22a7999e025f8831a88e86de8bda21a1c5874a5fd57e3780a00e0eca11e03ea89604aa24a01c882a886571b5bfa8663dd56ff861ac1689156db01681e6ac39c95225ccf222552fb1e792f95afde02886acb64e95467337a6494e9c04a2ae93d29fe8c9947ae00e2af9e028618366011acb64f48f263cc9c963e490b65028c9a397e0aa2fea24932fcad633c96d9295d3c2af193a51f9c3d20e5473b321a9a51c0c6ce19c46f32c4a55d177c126295981a1cea18617787e61bc974e1c0a842803836a0d3a23aa74a0a91c0c87e88aa246ae1874a1c0a2191bcc73a8618a5678086f25d386ffa10836680346f378085de04987e621fa22a1cea186295981a891ab861d2974e886836601c86fe1bcac9e80347e7177873a)) (q (ReplayFast.packedGroup 3 0x5b097691bdc80a6f48cbe88aa00e861971a0498b221bd8b5a90a9e6688aa24a1f48ca64214b5b799971a1779d4a3358b5a93ba24a0fd879e5dc9746561834e0b4a0aa5c584fa9f04b2320285de5c68cbe88a8ad66f4805a3639b9a855a64a2c84d8f2029bd2799805a32fa22a5c685de335a24a1e7a15684a8d8e4c8981132fd6da202d71aa10982a88a9e02803804632f971a04981a60759e66020880a1b1983a88e86be1c580ca01c8aea3c9812aa6290b203ea24a119a11d60ede6688a971a1778cf690aa24a8bb879e604880e60c480b5c68cbe60aa22a78085de20297f6) (ReplayFast.packedGroup 1 0x88aa00e20285de01686f688e836a019812604aaad23974067861a22a88e8cca2029bd2799971a177806688686ce5fd98064c88d16313aa22))) (ReplayFast.packedGroup 0 0x1bdc9a2270812e2fb45df0788125019c80a5c6a8128618cbe)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,108628),(13,130811),(19,3330936772472681533958),(20,2038447080671567389),(25,4618876573251041308),(29,8954165023766557),(40,32130567823),(41,8671190866568359),(42,14321487269511),(46,17471677669897),(48,4757210026645654532),(49,66445969),(51,17471952156701),(57,52502665),(58,8315629300951060),(65,16589230005905),(67,27702433451),(73,104592),(75,4620604876304791740),(81,14317311563400),(82,105667),(87,9024617007106692),(88,4348802641728185489),(90,3717134510257938052),(91,14321487258247),(95,8949835696732189),(96,3735817413582200452),(97,13012990512287),(98,1921853866328222618151),(101,14179608895631),(102,14179607584911),(103,10351220562611727),(104,2253715536025596480021),(124,4370911592200213),(129,4511953607512106634),(130,12252775786643),(136,33886689996),(138,17626192497284),(139,108693),(140,34288006815),(141,55658133),(142,28642216084),(143,158759091127364618314132250638),(150,4186776473385849380),(152,61184167),(154,53565077),(161,8812954844755626),(162,4511848055746157739),(167,34291965153),(169,10066995192540174),(171,4584116888866439197),(172,25543128214),(173,25543128206),(174,25543126158),(175,13078081645710),(187,20217631100425),(188,10492234943714826),(193,4186670233060135433),(196,1025597568283200200196),(197,16312066201247),(198,119461),(199,23801450149),(200,62212740),(201,59853444),(204,10351220965264902),(205,10351222040579590),(206,45698694),(207,60382375),(208,30915776134),(209,60378758),(210,7331292323072080),(224,8318859923245104),(227,2365585662922591349296),(228,31455796395),(229,31452649098),(230,31455794826),(231,14252498304657),(242,17625267687625),(246,4406029399923273),(270,2253679091545940451364),(279,50155151),(281,12885122160547343),(307,48850578),(308,63534259),(309,63530642),(310,32932193938),(311,32529540754),(312,55399466),(313,8597929985124405),(314,15414406965276),(318,30928359063),(319,3699591022661129),(320,4620604457400231082),(323,1211143742593697291271330),(327,8877336112151064),(328,2253930728597795400221),(329,49640500),(330,21902938141),(332,4258096022131628091),(333,4258024414550480910),(334,14320680929416),(336,11052161512006698),(337,55941827),(338,11964180348441),(340,310080955790626680631388362378),(341,66976469),(348,4006951489216804523),(352,13081982624938),(353,31859234459),(354,34426156703),(356,30107527197),(361,4331351124728128058),(375,53568137),(390,34020377293),(391,8954181570884779),(396,2337916957215948884106),(402,14872049166469),(409,2310315555570867741),(411,4620674419475448994),(412,11406618723912196),(413,16317984118961),(414,11406619798702596),(416,586208292417425756234779780),(417,14180014431878),(418,153671001157223430222937863046298),(420,4620181354269991087),(421,28507738309),(422,4403550145197713540),(423,2365749203880813099170),(424,62236869),(428,34418826897),(430,2198916836731160961162),(431,2365369207839256508457),(432,15833181032070),(440,1154960127749238581801),(441,5911824375046506504),(442,1191853615896657685021),(443,615269569496463356733171720),(444,16524813635749),(445,2365749344824999384764),(446,22279761463817),(447,2365459277347681489417),(448,5840366358980758020),(452,32274501324),(453,15970888681608),(454,5858627394517110824),(455,15970888682632),(456,6838846670838916),(457,7519155002404807706),(461,4404040795671307317),(462,6489096433257451560),(463,17617464934033),(464,27971625607),(468,8811376986659482),(469,22829382801988),(471,31858448010),(474,14317311564933),(475,8811378329094810),(477,4620181838528613040),(481,59853461),(488,15145443868306),(489,1182883607762180018735),(490,13449243309403695),(491,2198555455842092605487),(492,7444458926609047054),(493,11759150042745870),(495,4620674625356528802),(497,62496963),(498,14321487285390),(499,16383207117966),(501,16383071587470),(505,31451845679),(506,8877338803583513),(507,12803044304925),(514,4618876567882332188),(516,8458287427396136),(522,3912966614556169),(525,34289607369),(535,34418825929),(539,8876374039476760),(545,31863181509),(549,4277625826711773321),(551,11968609532437),(552,16111004898981),(554,16455825729186),(559,11970670340647492),(560,11969020535539732),(561,11091061038426644),(562,54892687),(563,2365749202913085913125),(565,32805067465),(566,15147331848340),(567,66431636),(568,16796599290004),(569,16799419706004),(570,8809175004815492),(571,8882984559106656),(572,3665026476184084),(573,2310249452542388765),(575,58801192),(576,285751209015147019488996360),(577,34424336549),(578,30248091281),(585,8178127813579460),(590,34423820439),(592,33886691565),(596,27832172177),(599,15490524221584),(600,29181157513),(602,34418826953),(605,32677944012),(609,66419252),(611,76432),(613,34291955907),(614,4584537862773465711),(615,17626205115068),(626,7895056134709769),(630,1182883749597433589273),(638,8953350598490733),(639,586260312361920717789430946),(647,7444245411029359130),(649,28391767314958),(655,17471680821781),(657,76427),(658,17622441763021),(659,59088589),(660,34418833609),(661,2021525393110224393),(662,17622439400078),(663,24754071572520),(664,12886153900104750),(665,2237909211529890313),(666,539329297475363698656260),(685,12674429190720552),(690,17418430019746),(691,46472836),(695,4545197467452587037),(700,32936923333),(702,27432946341),(709,8811378329098389),(715,102055),(717,4259435575464794824),(720,8953355323399339),(722,2021311946117892623),(723,213845),(724,5911824443227778568),(729,9023791438336688),(736,1182763120097559780877466),(741,4530145099213014178),(745,53304491),(746,12793246398997),(754,28507678796),(757,2365785796041045809296),(764,33885903564),(766,62740135),(768,5569039421419536),(769,16507729099285),(775,6597816280586419758),(777,17626205091995),(778,31854513807),(780,4620675382892671180),(788,4602202692574348450),(789,34291940017),(797,17487022103726),(798,16448965138058),(806,6489096157701104168),(820,1211263736783643927217314),(822,34558303981),(825,17624595288801),(830,9059732806027441),(840,22348889886760),(842,8954181571695802),(844,17626461467827),(846,17212950832818),(851,20304695940),(852,8316521839384612),(853,16796599294610),(859,15414406987805),(862,54892176),(868,2143575933531698788393),(880,8952247060316199),(886,15418152483381),(888,4583552700352093792),(890,4348764152375090314),(896,4548088084200218705),(898,17626207196860),(899,13378874294460981),(903,1182883853224119134749),(906,2021454951349243398),(913,66418335),(916,17626207213756),(920,34021169340),(924,13449243308649582),(925,2364179410627099641865),(926,13449243308645438),(927,13449243307596862),(928,13449173917031486),(929,984165112332262958710294),(930,8142460926920849),(932,4041779467837258265),(933,14040017442844),(934,17626477227246),(935,17626477227198),(936,17626477223102),(937,17626476174526),(938,34013018783),(944,7226149638316678),(945,62490254),(946,12673878489058825),(951,3609011684425080841),(954,17338552350748),(955,66437840),(957,28507683357),(960,32405565647),(964,2021313870666157583),(965,203559),(966,1040916718497013652340369),(967,22280833894933),(968,10387092936347664),(970,203529),(971,207625),(973,199439),(976,207631),(978,62223531),(980,1533938089839831048),(981,8455122018382353),(982,219929),(983,4241209726855632538),(985,174877),(987,219933),(988,221981),(989,4620002473168928828),(990,219935),(991,16524543888043),(992,166695),(993,3842321375841801),(995,8388132504409220),(996,199463),(998,2723222556571671756334),(1002,199467),(1003,201515),(1006,217901),(1007,14320815146638),(1008,217903),(1013,213813),(1014,215861),(1016,32805067460),(1017,211767),(1019,215863),(1021,196407),(1022,211771),(1023,4475982331013661),(1024,8459665847402535),(1027,6886012574027259447),(1028,204607),(1029,208751),(1030,8174891275718697),(1032,201541),(1033,203589),(1034,14595410405385),(1035,207685),(1036,208709),(1037,2180937797416389265468),(1039,3876132708717081),(1040,217929),(1042,213837),(1044,217933),(1045,17349573925404),(1047,211791),(1050,144787524064071941262715971515542),(1051,23380213668425),(1052,208721),(1054,4620674419600751778),(1055,2310249450925222425),(1057,4330711334426785807),(1059,7444104811786046486),(1060,32126883471),(1061,7588219999861902358),(1062,2364612251259747990581),(1063,7732335187937758230),(1064,598288106006883776978568346),(1065,25011505796),(1066,8954177917315100),(1067,7083676930625537058),(1068,199535),(1069,208745),(1071,4510276845343252),(1072,25415997087),(1073,4584539095698788368),(1074,220001),(1075,44912271),(1076,529875304121149771747844),(1077,201581),(1080,203625),(1081,16382399448718),(1083,25010198183),(1084,1144938071127784680146074),(1086,9857472736277000),(1088,27694538895),(1089,10915890115400214),(1090,300119274570409255908219106454),(1091,2310320025827830297),(1092,2328620468884596645999),(1093,6849983777409636924),(1094,46472841),(1095,17349582608037),(1096,4620037657542084736),(1097,8213794029413543),(1098,41492520),(1099,4620001642060731941),(1101,213885),(1102,2292234433945442889),(1106,1127379202644571864598),(1107,2198338930803937926692),(1108,34418830032),(1111,4327931762045106713),(1113,4584532564928414248),(1114,17624055783625),(1117,8953353287565864),(1119,6849983638351935005),(1120,51207214),(1123,4295741783590068783),(1124,58794024),(1126,58740753),(1127,2143214871364120891942),(1128,586255627069774972821504540),(1130,2327839093548159508),(1131,4367980190407951522),(1132,66955971),(1134,8877336112150553),(1137,67239614),(1141,8458012553400329),(1142,4582847632337037848),(1143,13081710778015),(1144,13449172703538735),(1145,130750),(1146,54892721),(1148,17479757233704),(1149,48846501),(1150,25546276491),(1153,34426713278),(1154,33887213268),(1158,17487022115502),(1160,8988604917712034),(1162,28638016660),(1164,4620282292405036565),(1165,29715954362),(1166,8811238468959898),(1167,99984),(1168,32408962705),(1169,66970350),(1170,2021525393510518287),(1171,9024618095304892),(1173,13421529806873),(1178,4583551319784044569),(1180,30102546448),(1182,32945579709),(1184,58794036),(1185,25547067039),(1186,66968766),(1187,17347410720793),(1188,17347418585134),(1189,17349579176048),(1190,32271048816),(1193,2310315555570870810),(1194,1035020967602979360265),(1195,8354667072948872),(1196,32124522121),(1199,26213925400),(1202,56732325),(1203,54875785),(1205,61186757),(1208,73353),(1211,16593123119792),(1212,11970221726745),(1213,22276404709925),(1214,1035021001478190943759),(1215,23376048437785),(1217,17209454072986),(1218,13378874565255709),(1219,6849983777411725341),(1220,13378805574976060),(1221,1948551218563944980),(1227,4294053624697379882),(1229,4582848594143644188),(1234,8735306836511),(1235,620133976649548905773083782),(1236,31734471363),(1237,41445416),(1238,34288797329),(1240,34288804035),(1241,60140237),(1243,64309897),(1245,17487018428049),(1247,17480965242513),(1248,66431675),(1249,16449637537418),(1251,4584115650305515036),(1253,54889103),(1255,45956753),(1256,33885641449),(1257,1025688345957397175817),(1258,34289602785),(1259,2310319823034555981),(1260,12791635780105),(1261,2217904611379554885774),(1262,8952248679317567),(1263,34426666638),(1264,20218437193225),(1265,16522768597029),(1266,16317849117384),(1267,108181),(1268,4758337853920645636),(1269,8425382369387182),(1270,4583551325965959231),(1271,4329024683719269897),(1272,2310318100881632815),(1273,17209722251920),(1274,12674084645129765),(1275,83600),(1278,8458832876417557),(1279,2021310364764610575),(1280,2364396008106186006549),(1281,1921998832548505221168),(1282,20217631886863),(1285,21244176424),(1291,28491950096),(1305,16455824417484),(1310,6697975101863058),(1314,15418168778810),(1324,17487425035950),(1325,34426707134),(1332,3826243861036153884),(1333,4042487292420735057),(1334,4619158041767471645),(1335,14183638311055),(1339,15416530328601),(1341,3716041248194468880),(1346,50150958),(1352,6489730302249061416),(1359,2217325329199181078543),(1361,9024135441238660),(1362,63292109),(1378,9024755117145745),(1383,9024614859633835),(1391,31998172831),(1399,2310247114462751261),(1400,3947871805906959),(1402,31457105546),(1410,13767261299209),(1411,30106216477),(1413,2365460829593443268649),(1414,17626460938415),(1423,27418235524),(1432,19337854492),(1434,11056636599492125),(1440,2365369205355131981349),(1445,8952248683511854),(1446,13763233200137),(1450,2310248829362658845),(1451,620105577147257239013193769),(1455,317387438039933417214336847887),(1458,8877338803583001),(1460,66448021),(1471,4620002473167355964),(1490,2310319197164163615),(1501,55666325),(1511,1191495956782456847743512),(1519,2364612604068494342203),(1520,17349573925400),(1522,62971958),(1528,9020140695881788),(1535,123617),(1541,46485135),(1563,8954180064792604),(1564,17617465204383),(1573,17622424167556),(1612,2255782324950038069),(1613,7893262721367569),(1620,14591896607765),(1622,9024618897979580),(1627,4584540193192985112),(1628,130735),(1630,8809175004828831),(1635,529875304121149777256457),(1637,6849983639569348661),(1642,1211263682318095404857506),(1659,2310315555570867738),(1660,17486887375534),(1662,16243075667108),(1667,25009409679),(1668,1154581931343685641236),(1670,2328621563667356427418),(1671,30916562575),(1673,63292111),(1674,16524537592507),(1675,33885114060),(1676,17418833472196),(1678,23367539729),(1679,130719),(1681,3391712454533980680),(1682,3392909145705292296),(1683,1736664864831927759368),(1698,12798884866095),(1725,8954180064821812),(1730,2143215221273492738599),(1732,2310319823427231261),(1734,13378874296015389),(1736,16380783058595),(1738,7891207845591065),(1741,22831664503364),(1744,4294052922707957263),(1756,33885903591),(1764,7262026296771153),(1766,8458432946422353),(1810,48850603),(1811,8178122433302569),(1812,7858231926919209),(1814,46485129),(1815,4023837646242478121),(1817,3176525666588581396),(1818,8316592180512830),(1821,45698703),(1822,7887907840079893),(1829,9020142183336064),(1831,17281662946454),(1834,59853449),(1839,15418142517277),(1840,62741671),(1842,4023837646518253609),(1843,8178122433841193),(1844,30102535709),(1845,15349722469540),(1846,4041356228755217436),(1847,32258743439),(1848,62740111),(1849,76423),(1850,2253931787229804394004),(1851,1145039635495345162112162),(1852,8455122036471833),(1853,580861556226543803529180184),(1855,6554201847511065),(1856,3501490389229839492),(1857,9022548975616037),(1861,15414406952976),(1863,16247776436388),(1864,4402949244878872597),(1865,34415116338),(1871,16247776433189),(1879,4401293662086260232),(1882,75408),(1883,1126334332071501910554),(1889,14311925762056),(1892,4619999717915642388),(1893,4439367835568378503),(1895,3428939870916075016),(1899,1921456566119264700936),(1900,59095229),(1901,8388202044153503),(1903,3392911069847505416),(1905,66976445),(1908,4185966406041653301),(1922,4618383166065900585),(1923,2143575159334322085929),(1925,8459663699884569),(1930,32397664910),(1933,6550142162319893),(1938,34020383376),(1947,9023439096537643),(1949,4619999305614261791),(1957,53310635),(1969,7471876504042005),(1970,8951415964973589),(1982,6555163920186397),(1983,2198591270574049746474),(1991,4583548433297586713),(1996,34132786273),(1998,8952240609967645),(2004,2365583970761425308180),(2005,3392911073904446500),(2010,2143215012239865051183),(2013,15416558141486),(2021,4620001647728328740),(2023,2198555242800705986090),(2025,8601228253153396),(2039,3392911071461263892),(2041,8315767546791986),(2059,4620001647718847525),(2067,13080365655087),(2070,23530913425),(2071,17416687291012),(2082,1644936749319539417124),(2091,8918855859934362),(2094,298910405483810527054027113626),(2095,58801204),(2096,7892169920625177),(2097,104583),(2100,30106216488),(2102,17624313454759),(2103,8175717253204072),(2105,1737062235410834150415),(2109,53565065),(2122,104595),(2123,9020279622271038),(2128,8601228253128741),(2133,104611),(2135,8531211577286306),(2147,2199422118674351553584),(2151,15406061338141),(2153,16799419706060),(2156,4403829691053566060),(2159,6626779441155109),(2160,2236279510273802961521),(2163,4402140150213143077),(2167,4620602808132525227),(2172,4620001785972588594),(2202,61439659),(2203,17626205108411),(2207,4620003840698401357),(2210,27419549834),(2211,63530645),(2214,17209723298955),(2215,4295746327954907708),(2216,33737497771),(2217,5588619562386745881),(2218,25550470806),(2219,4566173758384342178),(2220,5660817893913029149),(2226,3699788614818141318),(2227,27836912270),(2228,11687544483519044),(2230,8847113526539938),(2231,33734350474),(2232,8460704180427947),(2233,115420),(2234,44900484),(2236,43327626),(2237,101029),(2238,25684435627),(2239,165),(2241,16524543891627),(2243,8354875116201114),(2244,64317074),(2245,125605),(2246,116901),(2247,13449174318341663),(2249,11760322838567497),(2250,16524813650120),(2252,16593130201264),(2253,6838640511356036),(2256,15489718099083),(2257,32140284616),(2258,32935062162),(2259,4618312379899607077),(2260,76434),(2261,91797),(2264,8812409389685402),(2266,31453435535),(2270,4548088086214758416),(2273,31319215759),(2274,16868142848189),(2275,61437099),(2276,1034912703362023575055),(2278,53553802),(2279,31867606148),(2280,28642218644),(2281,6849983777411741756),(2282,66437848),(2283,8918513877615778),(2285,14252498297486),(2287,129761),(2288,130747),(2289,26268053304887),(2290,196477),(2291,215893),(2293,115413),(2294,1071571583011858967060),(2296,8177645703238280),(2298,9023792647082672),(2300,32933247152),(2301,8812748686325407),(2304,9024617682663611),(2306,211839),(2307,31855302282),(2308,21380014731),(2309,6886012574027243039),(2312,17350255039188),(2314,32140284620),(2315,16797136956100),(2316,17349582640361),(2318,16796599294612),(2319,14252096437905),(2321,34289608370),(2322,55679125),(2323,104597),(2324,8989294401258658),(2326,17626207205563),(2327,17005177570466),(2328,4512334934207001),(2329,4620283948412502069),(2330,9024618089248923),(2332,14252499099281),(2333,49102486),(2334,64845471),(2338,9024618095294652),(2339,16524007018663),(2340,2226677025043123094682),(2341,14252499091089),(2342,12393710260369481),(2349,8989020060222626),(2352,213819),(2353,4472477100292630),(2358,8423450695245967),(2359,6849983638758520373),(2362,8811239547181722),(2365,8177645701663753),(2366,9024618898758332),(2367,34020367035),(2368,1755617066013845118505),(2369,66976446),(2370,9024618900871373),(2372,17624998465240),(2375,3876132708717076),(2377,32126883466),(2378,34020377289),(2379,37819529),(2381,11056628142729757),(2382,1737206702443975174704),(2385,8918925657080994),(2386,25140472974),(2387,6838846670840452),(2388,63292105),(2392,1660426739395105288),(2393,195413),(2395,2273154701721233337481),(2396,8670227180917398),(2397,37819014),(2398,25144671886),(2399,25144671889),(2402,32124522118),(2403,64317079),(2404,53565060),(2405,13378874294433309),(2408,31326310597),(2410,785430348292074779144),(2412,16383207119558),(2416,6836922120737924),(2417,174925),(2420,53578378),(2421,59087505),(2422,63292112),(2423,53550724),(2425,17350254516970),(2426,14595962014345),(2427,11757088458445326),(2428,1211263736361292946569378),(2430,14321487286926),(2432,13081841052814),(2434,39133322),(2436,13449243306260015),(2437,612804715951486085588665498),(2438,34426682555),(2442,23381421615641),(2443,16589230019214),(2444,66962079),(2447,30655221957),(2448,9857678887364616),(2450,16524814698700),(2451,7444423604793548302),(2452,2217796524988496421000),(2453,13449243309407287),(2454,34426713326),(2455,66976494),(2458,33618519730),(2460,6133578140294794),(2462,31998188233),(2463,37822084),(2464,195387),(2467,1182883853432964804127),(2468,4402138085548386845),(2470,8916104796272287),(2471,2092772303757417028),(2476,4331880818486633127),(2477,84617),(2479,620129235836674767940313250),(2481,4620674075600714914),(2486,43851913),(2487,61430955),(2489,2310320026237037085),(2490,66976415),(2491,17626204326588),(2496,4472477100292633),(2501,49102483),(2504,7570453819867314236),(2505,1755833985379951256714),(2506,64317077),(2507,8877336112162841),(2508,6147422235541944380),(2509,23376050819604),(2510,15414406987828),(2511,8459663708315744),(2512,30102546472),(2513,8918239379788932),(2514,19352807455),(2515,7894100523116048),(2517,23380216818196),(2518,8213862748890262),(2520,7332597994431112),(2522,2365477362123944524847),(2523,64309892),(2525,21246061190),(2526,8316454741559356),(2529,4403895599917593),(2531,1071571583011992658964),(2533,4545197467452587033),(2534,114216),(2535,15284770004135),(2539,34418825873),(2540,4331386503418636304),(2541,34418823825),(2543,17626477227167),(2544,23529860241),(2547,17622442811025),(2548,23529862289),(2551,4512127327398605970),(2552,11759150178277902),(2553,27418236041),(2554,27425317001),(2555,4331880128472752271),(2556,4512334934207005),(2557,34426680991),(2561,3392981854669792299),(2562,49888915),(2563,37798431),(2564,62212745),(2567,15969947823752),(2569,25550470798),(2570,17205151229087),(2572,17617468088479),(2575,14179603914374),(2576,121509),(2578,2365477362123935611951),(2579,3176525669672703001),(2580,3500504126221522052),(2581,29584632453),(2583,4620179769419978378),(2585,53565093),(2587,17555871070395),(2588,16797136956050),(2589,15147331839605),(2591,13081976271924),(2592,17344718232116),(2595,4620181701090173071),(2596,28642218613),(2599,8985368246166148),(2606,67224277),(2607,9997661133616148),(2608,55650962),(2611,41756302),(2612,3068299637015464996),(2613,7892169923770897),(2614,32126885035),(2617,12005850408568852),(2618,10870710626333),(2619,62747819),(2622,8316593792698430),(2623,3429362496242220080),(2624,16524542583440),(2625,16513910227496),(2626,104643),(2627,3392910653373043239),(2629,14252095660689),(2630,26882675334),(2631,62741675),(2632,8455122036472861),(2633,8947705124764701),(2636,16524537583269),(2637,1173570164832963957310),(2639,4584115652469546659),(2640,12393711870980176),(2641,12393711870976073),(2642,12393708111568457),(2643,17625265851096),(2644,4617890167435589167),(2646,66431684),(2650,31856088719),(2651,31451860623),(2652,29161229444),(2654,185127),(2655,15414406959120),(2656,30106263592),(2657,54889137),(2658,16455824414897),(2659,8458418553901073),(2661,16455286217899),(2662,10351839440555526),(2663,32140284639),(2664,20218434833935),(2666,4331881023840526479),(2667,10351839440555529),(2668,15416558115880),(2669,31318429318),(2670,45698697),(2671,30915776137),(2672,11978420804636),(2673,2347067846277272494126),(2675,16507732246044),(2676,61165193),(2677,8385998717784711),(2678,61165190),(2679,8881871597354525),(2680,8881876168130589),(2681,62738054),(2683,8877336112151581),(2685,61164169),(2686,61168807),(2687,48848043),(2689,27432919177),(2691,17624581895855),(2694,31049995914),(2696,62217387),(2697,10877030120472),(2698,4581225021466223119),(2700,53551239),(2701,37817988),(2702,62226091),(2703,15419360427545),(2709,17624045019307),(2722,67224269),(2723,115405),(2724,960764735757185739289),(2725,14252096430734),(2726,16589230805679),(2730,52502153),(2731,2254040225876890908720),(2732,16934844335774),(2733,11978433175173),(2734,16383071298190),(2735,11056284949044765),(2736,66976431),(2739,13766347526788),(2740,27835835019),(2741,605636534014242895994942),(2742,9023998002292370),(2744,17624581889695),(2745,8671741968487078),(2746,5569039427451929),(2747,34426707131),(2748,30784710290),(2749,17626460944048),(2752,4547519636010188313),(2754,60639876),(2755,27425316996),(2757,31858449579),(2760,4583130353941121560),(2761,19364909700),(2765,32274487459),(2769,4583550494881906207),(2771,7825802240273542),(2772,605617924223379307260442),(2774,11688989202617361),(2775,8354461990884038),(2776,8460705119967406),(2777,185157),(2778,11686650724760081),(2780,1182495317449808838210698),(2782,16315023724741),(2784,2217794833178314203164),(2785,4620181701088600209),(2787,605513308098504043514104964),(2790,4580732652604373008),(2791,33855389207),(2792,16383207119502),(2793,17349582637219),(2794,60378767),(2796,16589228957329),(2797,8989294796833954),(2798,8951415958417941),(2800,84629),(2802,10281334062729737),(2804,8811378329098372),(2805,83605),(2806,3898442266671648901),(2807,9997660194092052),(2809,16387099433670),(2814,6849983639568040508),(2815,32805067412),(2817,14252499100335),(2819,8954180064821784),(2820,108211),(2821,4618311967582746673),(2822,6849983777409644604),(2823,17350255028389),(2825,22279223282185),(2828,8458432382542353),(2830,63292049),(2833,10915890115400217),(2834,12805892547722),(2835,17626476174523),(2836,32405559953),(2838,33887209683),(2839,40708740),(2842,17557487731388),(2844,4548265256324008084),(2847,33737496202),(2848,10386271933336068),(2851,64320691),(2853,25010198159),(2854,61164164),(2857,12803069782666),(2858,16521854556304),(2859,53560976),(2860,8178677567555720),(2861,2364720687567690043964),(2863,4617889892538796553),(2866,14179603914377),(2867,4620181697868947631),(2869,3898442473245581455),(2870,20081801185813),(2871,31329689737),(2872,44900489),(2873,46487177),(2874,37820041),(2875,4620002472362049596),(2876,8988608281543842),(2878,9020142306491452),(2882,115344),(2883,4258022897470437396),(2885,66976443),(2886,66976433),(2888,2328331109516158746670),(2889,2365477294646656792623),(2890,67224272),(2892,16524007018121),(2893,17548748608671),(2894,8881872276611624),(2895,17478117511196),(2896,15416554445864),(2897,8953342546169872),(2900,14664815949457),(2906,115408),(2908,2021313870263504390),(2909,17350254254769),(2914,4620569417056104652),(2915,1984579946863159833),(2918,8883055031339233),(2920,17626205092005),(2921,34426157221),(2929,62750375),(2930,34426707155),(2932,1737170469836129591343),(2933,66975457),(2934,2292232096407907887),(2937,3516415065864699682381),(2938,3516415065865102335565),(2940,34016163487),(2943,3811562971044455161421),(2948,605636479971047366762558),(2950,1736990112672209195556)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s33019,get4 s33019 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s33019 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7ff9ffa2de8ab22c086de32690da3e490b24f080aa4339e260fd879e30840c301183be888a22e07286de2af8c9a43490ea02a8f2e4f490ce10a404f9de80fa0139fb285ea17e85d80462b181260769e4602088ca03090e9232cb021ce95221b186da40ca181013e77a03e870a3e6804e7ff88ca78992b29749ff5013e77a0efa22e2af8b020139e5e06b83f64aca21212b8fca4388c9a2ad86c62bca2414acc6da4e9404f2af83be076ab0e01a80727c5a2121b68c9a013808643380a9463c44a99c50332bca16d3e0e5a2884432b0ca8d129de80fa3e0a17285ea17e323812a60780721d2a16d3e9c1ca06b9e553e0c0661c2832a1c0cd125d4432b9de80fa1c080860ca9fb285f80463e0408f141808d0cac702019870a23283293e6e23e0efa0053e0c8ca32fde46a688fa2030cf2e049a39a06980c27b74a632c383d2114a9ae3e6a8f9295c2fe8b6ac7d0cac32a2959e5e463a23e06b8f22a684a570efa00678993c20fb81ae3c847d39de87d288f93c20fb8a563e98b764058396298845239ba8f91f4c3be8018b7a29540ab02a9f611c2ccba328a23d1c0e77a1c09fb28019f624339e260fd870a5cb47039de80aa1c0870b11186511c0cb1e831834110ade4602bc3be79740ab81883be827408f36ba181019d2f6a10808e1f492f633880667519d4a80380aa02b9e024aca0aa0d5a23a2b5ad328d1870a367893e01681e235340af8038b8633880ae0d486be5aba0aa2c4a3868b3a6b102ad2f602387d201980aa7808cbe10aa11e4aca0aa803877207892e2799903288e8b061c08f8206750332e18ce22b58b124e8ad32130aac21f28c693ccce2691940ab80392f601980aa82a8cbe88a808601187461e3a21a2b486d219c90323cc81c6032442b4bd808e1f4842aa8840ab02392f61f4806610d8b2a4f5873232f80aa0d04cbf32f92f702387d2891924b492a2fe803524b8d38b4710aa91d2aec436730482b2c09e021d187821e3a22a886acb63258aba1c6c71ab09408f20aa84220aa24a019a00e492a23a023a0aa1e0878e1c0a22a886902e32586ce43a93e91c0cabe1d187821e3a22a88680561c0408f892924a88e8b028038abe20a87d201987464bda11e1e0878e88aa21a32580561b38672407902e42c90ea1198b46799808e1af52f720a87d2107aa21492e00e20aa24a1f480661d18cf6492a0aa4bdad261e0878e88aa21a4be932332c9e014becad2015835202186d2b20a9994bdc7d220a8cf62e4a4320198a121f4882aa5a9e668929d4675287821dc8f4a88aaba29a685721e7a2060a89715492cad633da24a1d1a3869239e661b18332847840a03b87821e3a22a886879e0158ad219c901e3cd911aa749e01446c08206c815542dc05a0789087b3a811932cc1e2130911a18d848120ac7d2891882ab39a11e0eca6b680349ff0228ac62de8746a668f9632ca21a27f877a323a22932cd0222c382ea19580564bd90ae0c488b63508d1e908a24d20ae2fe780a24a8918b7a1f480661d1a00e2b18cb282a835220aa23a3218b2227fc77a421a22a4929e6520ae24a2c3835289183b284780462b18b7a01989fe79984120c4a9a23e5882a886877a88a8c8e4be482b408a2462b182ea2de8746195882a4bd90ae88a88b63508d1e1dfa24e233a42127fc2fe1f480660758426b25a36a2e98a822a48a9642184c234089fe18da86eb4fa205421c0722b34cb3891a00e0eca11e2b1a24a1f480661d18cb288e86be32190b67998b221dea22aae88d0a4214b237808b2288650b703e841e0e58a826874cb389183b232ca11d023c432023868699eaaa9397c7060394cb31f48333107a9f9000cb063328aba1b38b4643690de3e490225028672799800273883311f4c7d242d8cb11f4c7d2397a22a32ca186019a00e4c8a23a3329c962fe9ce21e3aa2282a9e6688683d21b38b494c8ccb21f48b8639780667519d4a2b58b123359c964e89ce21dc87923d282fe15c8dde1438e561f2865e8eb47d3397a22a32c87d2019a812892a1861d19d46752a00e725878e88680562b4932288e836a1b38672ad98c994c8c7921dc8f4a15caa22a7492e211f50b72bb9caa1f44e5f32c8cbf1e0806532cd32288aa246397a23a2aca18632c96fe1f48cbe5b0a0aa0d78b063dd9ce2799940a3e990b62d186ce5f856c32caa9be1138f7532fe2464c88e5e346a18688e8cb21f496fe32f81d2018ab254c8c7d23b2d2ce3dd4e5f5bfa9f61f44d8f2ca844e0d04cbf892a22a0199e662d6eba242147d32d6a8421f443330cc83d684743f30fcadc68814b5b89187d2780a1863dd8cbe88a8b5aa478bfa0f4a0aa0c6a23a0bba97a3b24b5b892a2f62d64cbf78080661d1877a8868b5a892a91e2fe83d282a84fe0c6a2392d6e21a2b09e0201987460c6a23a0dc8b23b2d880bb09ab661ce47d378080665bfa186803836601187461e0878e88aa21a0728ad21b4867272590323cc93d20329e660218c2a82a45df0efa185019c0661778809) (ReplayFast.packedGroup 6 0x8bf88c906dc1b60138066b0e90122dd8f9a34691c618588fe079a3163c7851a4a44f9b0c690112ddc06606dac3a3e284863e748772e78b122d88b6e038802a36b8d9e154474b07683dd06dc04e2ff806606d8c4e1d2954a61c8b7640c8d1a21d90662578f9a001983660897aa565ad8e602506759896f940cc1b60c68b77232804d1d2c04e06d8c4a0198ab63e7874a0c68c991d2e77a3e5844e4bb8b7506dc04e06d874a30ba3c240d88530c6a3164ea474b06d954a0139012730831a346885221d80e61d297565cb975a5d0973e5d1adda5cd50130138fa7a47a77906dc04e0198fa630ba3c2311903673091c6185819a23f831a06d9d153e9cab63e284923e7d7565d38eb65d64f9b8c5aa061464f979de844e03ea7e610a4f8b5e097863ad97793d7c06ea47811e03c83dd3c7cc4aa479cc20f781da0c68d19347e77a2e78c4a3474b372cd834e0d79ffd2cddf620daa09920ec85e31d921a20e91522cd4e5f9de8b9e347eaf640d4c9b194846a11881b5308ccba331a22d2ddc0e610a4b0f53a94e63ad94e120de76e20d407f25c8b0e01f8b75305d43e50e8eb650c4b7725cacb20188b0d2d6c45a9364b0f9dba5110afe5c20af4ac72b18f11232c8ca9de4b031959ffd2bcc01e0e541b706d9e5a0d79e310f7c3de78f83d678c4adb11a86510f7c3de83948cb115865106fcfa677b81be75647671b68ad9013c8ca1d9a17a019a17e322804e2bc985a37fa3168604af3b68804d2b6d36e7734ad33ad82e65bb48cb013831a343476701380661c287662b4ada261688caaa3984d2b4c76601382f60198d12343886a20f88722b8814a2d5acf266a8ab636b8dba1e1a43a42aa9f620280060709a4d2add46aae69471298d55e5568eb65534a4b0929149272c61252d48eba719a7d232ceb6617803699643e367883e2675480b56395963ad95990bac2ea82883ea79847d3617984e3ad98591e6e0a682488ba7ab4767019870a013806e1d9879a34387d2074a8660c4977ea758476ac283451f4c766013806e58f479b1d9a9f60134767013806e019870a1d98d0e5d4a76e394985a146c79a146837288d479b1468dfe0dca22d1d9c31a013474b1ce9df20d79da51cec3720d6a0991cbc90e36f4703759851a77f9dea22e99d11bec0b6668467b15c89ca02d85ff3ad99a515cd5ee3ad95f9146ddf637f9dfd114c1c269143e33ad99e50e6cb1e36e91250cad86664d94a50c4df9e0f883de798404f019804e0caa17a85f8c8a11483120e6851a818a90e85dacde3978d1285c8a4a51b984e20787fe601a67a60c439b0c484520caa17a019a17e32281e6344839a85c451b9b684510c4c4520caa17a019a17e3228312344a172146981e1d28a4285b984e454a7b697a451b14684510c4c4529de80fa0c444530ca9dce0caa77a7ec804e0d4a0620db845285d432b01380661c285fe15c867a02a834e1be81e6344832a7fe46fb01686d78baa77919ec06601385fe15c8f9a1c2a77a433ace2079a9d2344aba219e9832789879e7fe467b0da86570efa22d17fe77a013842a11483670d99d7e0dc9ffd0d9c36a0d99df117ee77a114c0c2194442bb8683660d39da5013c066013845285ea17e7738c8a15c85fa344a1724b8842917ed2ce9de4573016a5929de451b9faa779114c0661c28702013a77a11492ce75f44539de83be4b39df5015cad20158672ad993e90c4c05a079811d0bac3ee0fd9e31030c446a7e404f019804e0308d120c4a17285ea17e323839a0ba442b2d69e450e6c0660cae7ae290984d0badfb285ea17e85c8c8e0ba832a99f910201ca67a85b86d2601432b85e8b7a9de844a298a0610bae17a85fa1723239e4606c82e90c4c0660308d121c297510bac42aae8953d030c04e1d1877a0ca9fb285ea17e85b8ac6030a1761b68809030c32a019804e1d9877e85f87467eca17a2de8c8a0309e461dea16e1958ac601182ea0e6a0622c3a9a20c48f96435902242b8bc619e8d1e3508dfa22da422860439b013832a85ea17e0198c8a11480669de804e1d9877e0ca9d0e74287467eca17a85f85722c780c20e6877a85b80fa75aa60a7b7851a3e2902e3c7a1822b68a5617e45731118572a7f45fba3e8ea239b9759146ebcab3684ee860a312853439b19790e5030e17a3228b7a7429d0e9de80fa07680c28188a628b7a9fe273857223a8282aad432b019870a013877e1d9877a1d1832a146839a789451b10a839b0e6845321c97510e6c1ae511432b3e69d1e1c287da9de80fa076832a726a0020308b7a7d88a621f4879a440432b3e69d1e1c2a77a03e80460ef9d3674e9d328848ad2030a09e4f087d23e5879a40886721b286d644093c23e790120fb813203e8452298a8fa2dd872e305839a97b852e41985fe17e824a1469095030da0ea5b918e0a08f5d013c0669de832a013a29e030a1727eca17a85fa1761b780462b1873a43790ea4088f2e1bea16e01cab0e06990d203280aa02090ce79140c38a78f9a030a002)) (q (ReplayFast.packedGroup 6 0x12f84b63428b6e03990ea3b794e718d8405339c1263208d0a218877a0af80e63395167b4e916667754af10d842e52d540b25c80e53a6cd863a653eb0b996f120ecb46abba2fa20e53a750d82d657152f765b96e63ac96e94acd2b24bd535374f9ca14bde22e322a23120eeaee20e52b33248caa88f519f18d8849463c1e2016aacd43dd9423af99492f1d02e32d8bc52e6cb1231d8c6e4868b9a97ea329436ca4255350d77b09e8a0ec9f1542cc1aa43a502f4ac9ded407c1aa30b4fab825a10a100a2250ffccb60ffa111363cbb23228bc7800a09e0d49df52ece0a2801835277e4b4b2d2a226322a2212d2cc9e32da23d2cfed7203988690cdcc2e01990ae0d5918d050d17a0198b064608b3e43790d64368faa3e4808a18d8d8e2d283364199f8a2f185162df80ee37f9fd60bca00a14bac8d027d17a46084b61d18c82342883e1de809e0af8c2eb0986da407902e42c90f6050836e18da0028018f9a7fc8bc62ec8c1d050d93a664814252b4bc78009f8a2df8bc517fd99a17f99a11b3c6ce4674883770888277e471b45e80660af91822c186da1c652b37fe835282552ab80183b2845526329b834101bc06e8254edf5828ede506409f0278685339d17a019926233986da77d52633e190e74399d7d0afc2be88452131b3a20e467c6de77a46cf1b386d277c518f06e8a4252e51832ac8abe800517b396a22d454c06630b9f6a42b83fe2af9dc206c86de663514b8879ffa0db9ded449ddd288d50eb75f9df6439c3b277050af7e29f620ff9e25429c1f2888507b88ca10e1029e59419e1027fc83b287f50333ca90fd404c33e0ce8a6e00283253e6e00678984167fc486b21a919d20dc8360d5a2321049e593e5c33a0cf801ea864e9b3a6ac4e8a84f1f10b907a0d14067019a09d396dffe0eca10d363e22e8008b4a827486b21a83560d89d7d339e23e88ba0028449df68278abe4aa4c9b54b8eb6549457315c95f530bde5e309de260ec9e3d2bdddc277e840a75648831009da521adffe77c8352826440721a840682883fa845486b840a202100a08d212edca28c8ea6244a79d103eaaa212acc9101c40e101a05120eec7e3a84837801841278947f78259da606c9e311d9c766828a0521029e311d9c7666d084027984767845841278f42bf7fd83b284141f384283b27fe406f889841279540677d883b2814404f07c8c2e9eb806601ba17a01384aa21a81f22818e5a30b9352326a17632a8836374883a3099d0a74389c239482be2bda6163189832217980651b87f685c877a1d9a16d0afc86a07c8a063968dde20d8066013806e85e84aa30b9352326a17632a97ea374985e20e8c269de80fa116845622082be85a4c2f21a8e528c58066013806e07c886a20d8a063968dd23778c2685e84aa9de851a03e845a115a16a30b8c9a85d8caa61797ea22082bf17982be5c84c9b375a6ee2e54c2f0069376047486b07caa8a21a4883002805a363ab8121ac06e20d905685e483707c8836346886a220812520dc1f2339804d07cc06e85e806607c8c9a85d8caa20d806601ba17a326a17632a8c2e07c985a37fa3c286097ea5e9ac8e94e97c9326cc2e1c0831a30b804e8f0851931fdede2ddc8e230f48373948d6a00197a6564822e0869edd07cc06e85e80660138c2e3128d868f0851a2dda17600da2f6730a7be85ba06223f836277380624db883603890a68609ce68538dfe07c9edd2ddcb7630be2fe30b4c3f22e800530bc04e232804e30b8e528c58fa530bc06e01380663e28f9e730a0620cb97ce5f48eb65f14b7701384aa311814a2d8a6c60c684aa30e8c460528b629148d8630ba77a03e8dae1544a5b2c48492126407f01f884a31f4a4f791a062b74808ab5c495fa43ad71222c35277346b332aa17506dc1b2791406f01ba3be01986b2308806e394804e06d92625d4849a1248b2a8c58b3506dc06e12680c601b8e5212a8d660138d5a85781b61ac8d1a1248b2a30f888a01f8b364669445222c88a284a40256746b3267806d12ac2f60bfa779126eda69de44930bf8b9e1a741b7484917a124918101bc4aa1c081b601986b2308985a12a849a8f097ea564806e613a3d65f280069e197a501be3c2564804e1469262497806ea279cf11acc4aa1c0804e21184ab06d806612a86b2308985a6178dc661c972219497ca1808d7e5e98a4a5fa46b312a849a06d804e019986e2328ae28caa7b612887d112ac49a06d804e0198c7612a8c221ac87d112ac1b60138b122d0831a9de449b12684aa1c0c61247144ab12681b6013806661b84aa3088c9a51b44ab0c6804e2c4806606d84aa126a77a2e7845a03e8c6a2938a5a36b8f96968811ea81969a257806a1c044ab2ad8f9e12a87d1126c1b6019849a308946e2dd977d126c04e12688478f0831a146e77a2e79035126c1b6013806631d849a25b8a4e1468846308946e2ddc4925d448474868c768ca8a5a21186aeb35451b5df97823ac9785126cab63e2849a1f441b701381b6) (ReplayFast.packedGroup 6 0x3580663208d1a0a880ae069ab8621c80aa01283d60ba91c50f5c336a478749012e0620128afa3e940ab023806634680ae21cab8606980d61e18c820f4849a12b8fca43883d6769a09a02a8a5e2be86da82443d70f484ae3f28f1611682ee8bf8b0102bc066035808e1e18d1a320804e02b87028f0851a8bd867221183d6769a09a82486da29790de408ac261d18f5d0f5c3d60f9a91e267a101211d9420b795d119ccc8227f849902bc066035808e1e182a234690c602b833627f8846769a09a06b9e32a239396a0fa092a8c86da4bb8671211c1c20f58d1a2119dc127fe91eb74a88e44040af01980d602387860a890c6320a2fe02b445b77d9df22ac8f12756845a0ea9dc1126e17a8189dce85d808638a40af0f4a77a116849a02b9da606b9e3102bc9fe06b80ae78949ff77d9d7e77c8ac6756449b85ea062773a1760218ab225742a312680c60a8404b85e9dce85da16e2ac86da01290d1267c616936a91e0f7484711486522d68606424478702380d6019804e34392b267586d6997996267982ca61fa832660915e57c408f02380660c680a9023c0d6019808e1c28b1212482f21c08845124c4aa3948d5a359849a2e78482124470b26786d70bc88fe18594b5023c066023831a2d88b5636b8dba36786529de8b9e03e8456a65851aa0c8576aac85510bac61623f408f0c6806634480d602386d607682ea194950a23f46d701980d6013899e491867b15c82da431467319e99a1023e77a03e8d127739fb285f8086011808e21c81da32f43eb1c283ea85e408f7ec86d601a9ede023a7410a8c2a204940d701980d619c8786827a06232e8a5a2cd936e27f4a5b0198786818a09e32e80d636b89ff39489fe829478719c80d60198786296835e3088b3688b936e39489fe88d4a5b85ea17632aa90e4db8e5286089ff37f92951e1c672a7d87851e5cd9636a87951e1c6720358066732805a1e1834e8009c9a32e8dae2338e5280281e637f8e027fe47870169d0a85e8dae394a18237f88ce079878685c8cb670e48cf3678dba353879795b80e519cc06619c8795222db0a0d7835a77c43eb322a17d035c06603588ce22288ce01983eaa7d80a9233c0660fa87978189da610a831a1ce43eb035806619c888a19ca9f601980d619c87960d3a0022cd81e60748d127fe9e2a7898a420fa8dae296a00a37f88ca69d47971e5888b0798d191e6dce6a464797a7da17a9de9fb201681e6074878603e8d1278a8b6e36b8a5a8608dfe1949aea0389386739a1cd1e1c1e6290a17119cc0661e584fd035c06619c888a1e19da6018832603980d62d9aa311e1c066222a06219c873a2b8878636b8dba8bd879a2388005222c6720198796018888a0d7936e8bdac9a03980d6883a23625c9ce62dd9f11222c796018936e860a2f603980d685b89727398c7d1e5c7960d7835a0c69df11e5ddce0d8831a85d4673019a77a03e8672818811e10a4673019a77a03e84fe047c05a04792ee03944ff10a888a7ec44bb73980d5120e1c24b7443f0188d8650295450ffcd8618d8e9d054d29a4bd928e3ac8ebe7c79855022dcda5e1406f39b9a81019c08a0198b4601ba24682aa24a05481d607a84b2799a22a2e984121e78c8e1f39a55054e2462d1a24a82a80fa8ba84c2049a2f201c805a0f484261d1843e803a21a7809e6613f835227fa23901bc06603e8b46022883a05481d607a81e212c8b4a9b78ba629c87ce8c683fe65182f267599c201b82a21f899b10ffd02e18d8a4269c93c63e6415301980fa20e808a04981520bc82a3284a26e5674153019a2ea01680fa8bc8b4602282a1019c15207581ea0788066891a0aa8479e6688a9e020eca00e0c6a2f688e8ab20d88caeb2da391019c15207881ea075808a12ca2fe0198c2e42990ea290848267583fe65044832f1835242b9a71054c08a05484c204983d2b3b874682aa2460c6a2f688ea21a13f924a4c8443f3948a128c588ce80343e318d91c50bcd1660f841538bf871a12ea9860af8066049874602284c20f490ea13f917a05480f298290d608e800622e8dae846a2420eca0090a8cd8e4a6415343a84baa6182be049874602284c275a81520a8843e46691c6b5142a313084824078612b51415330b83d201990ea13f917a01280860d490b218da0027e284824198ac203b8b7e0a881523cf8f3a4098fae19c82f21b1852e14fa32aabc9fd512ec08a12e871b016908512ed0a643a81c613084ba52e94be3af8eba530aac253144bb2f190d9022c4be02280fa2d181268bc811a01684ba342886a20f84b6a7f910218da826a6044bb02280fa049811a01c9d6a34084b69b7a9fe2e9a2de1e589aa2a481410cdd9426528eb6653414318da7dd022e2feb3b8ce633b8cea320808a07581e212e886a42991522909941022cce633b8cea32081261d1917a429871a30b8336019808a45e91823208b3e1b181411c6c1261d192e299f886a43a80721c64ce712f812612d8ede340883e33991021d94edf))) (q (q (ReplayFast.packedGroup 6 0x3aead210afda7a3af9a85059ccc2327a23104bcbd22f8a2ae917872e2cc408f4ed808e26889c204b40f3356924d023cbee2e393b5022c08a02380f2059831e07782a20af81da0fa8fa90c7c16603c808e022847611c81720768612180831d0faccce0aa431f0d2831e333987e67997ca660934a658431f0c7a17d0aaca42675416703c808e02292420fa816652d8616a6c82a20768d163eaacf229092d1059c0f2022808e03183ea0cd85720a884060af81da1118d163ea8dae36e8d9e290974e9e6a0c20aa8176059934d0fac47605c88fd03cc08e022800210b83ea07782a210182be03c8452997a65a18589c206686ba122c7822f544531228189111dcc60fb9d41062d4be06294b90cac6160ca442f022808e0fa842e52d8616a60442f000ad420af848a79290c50fac08a02384720f4950aa60408f022808e12f84b207781d61d9431f2908c9e67541df650994643d8eba997994d023c08e130808a02389ca45d40af02b99d652e8802205882266f99aeb01999902bc0ae209818b3ae94c502bc81252fa98e207ac06667408f022808e12d805a02b8766aaaacca03c8f8d023c08a0008cfe02380af12dad41023cfaa2208a4207194b9022c08e022811e02b81e6074818a0a8847610b8a4285f8cce69c40af022811e01681b6732831e2339cc60d39c99022c3ea02384b253981e218d928a2ec842e02b81de0229696a099f75022c43e3ae808a0b7962510fd61e0b7977d10bcc9e2909a7110ac42a4bd8ebe3ae82e6558442b2988ad24fa4403555954e3ac9551037cbb2037902d0fac08e32c80022ec80de40b83571e091e9037cc9e290954e4f181c675f408f00080de04781b633c818a02381d20a88476194950a2909f75023c0de06d808e04740df0008cf633f84b612f886a0138d9218d8406290930253881ba01680de69e8e6eac99e4d037c05a1f187be3a98bda2448932a8cab5e037431f06d811e7329d0a23342bf818a0ce100a17d062e172062a09506dcb36818a90e85d411f13f842a81840c38eba5f102bc1e240b404f828a2320d5a005000c04e02b80020c780fa8c68a72047404f013a00e89185de00080ae2fe800202b841e013a246892843e03082be88e8c860fa99466798c1a670841e06d90ce2e981ea1f343eb12f81b50afc0020cc80ad030c00202b841e013a9faa6e86bd02be2fe013aced027dcc20c4404f8bf82be02780029de804e0fa842e1138e5d013c09e9de80fa000804e1c0a3c231e8451013c0020af809e9de842e01380ae126844610380c29de449b0278651124c6123a84453361a77a52da65ab138446379903510fcbfaabb90ed10bcb2a1138b410c4c3121eb440fa6e83670d99fb2773836e85d42bf00082be027a0d90f9c46219442bf0278d0e0c6809e34385fa00040d706f80d6773406f105806d07cca6e29c8af20d0409f000809e1078f95027c1f2844809e06981e207581ea77d9e5e8888a420af8aba00042bf02080ee888a23e2d2840a1e781563d19072405883220b84661b186d21d18f8288b409f000809e0af843613042bf00082fa0f7809e13084323b18f1e07ca23e10ba1fe39b82be4ac84524fa9c3d0afc0020f7a9d9027c3de000a58a07c82be049800212d849a3428862463809e77d42bf0f9800107cc0022ae800210f84924ac82be07881d607aa2fe3098e5a4aa90e607c86de1e78a42702aaba6ee42bf8bf800210f84920af9c5a43a42bf39692b213092aa2de81261d183d210b8432419840e307a98643f82be409ac25124c4be12d812612684922ca83de0d0449b8bca31a0079261124cd0a218918e12f809e439445b290914910fc0022ae9c5a0c680028e18c2643a92aa32283e610f81ea12c81f2a6d879e2908742702443f0f9831a4aa8c8a4d4a3863098b1e130842e10f9065114d28a557443f130842e13e82ba4f7440f4aa8c2607caba206c953d0f9c4be12da9b60f7c00aa8d43d7284a26d06dcab2a4781268baa24a1d180720168b21057cf224f0411f57a865102ac0aa69240d706da17102ac45206a9e45019c6da348ac25012cf363c94003019804a82a80aa88e80d6861835e5bf80623dda2f60c9a21a29c8eca4b880faa19a22a0e595ea1d1800211f40d778096fe8918f768bda21a8c680fa3e18a721f940ab019804a86180aa89140930249d9502ac3be01fc31a803404b01980d601f804a02a40af67586d63948d6a9978d3e6588006679821e9d590763fe82ca61f858a660a5365f2404b01f804a03580661c28b1212482f21c0a3c2a7d851901fc04a01980ae34681e601980ae343804a01f843e347407f01980ae3438d1a01280d60f5811e018815e0cd83de2e7807e03943df10382a1047e77a03e811d0f5c4aa0138c4e30d8c42052869e19e40af019804a02ba9f60f5a77a146805a03e865215d88750f5e9f623242a30f7add102bc04a0198d12079808f2db80e5012c066035808e01280ab02a99d601382de57c40ab30886b285e404b1e1808e) (ReplayFast.packedGroup 6 0x22842eb85c9ffa0daa21d0aae34622a8d9e36ea571074c7461e3806606641b70598c92889419b8859e52102a105065d64e5928eb6590413775f9d6613b9de1023c46247140570f98011013c012118a505004c00201380560048c4a31181d202381362f694dd04dc05601380123118c4a023800233781d206681964d88c3a2e1a45292da7bd023c04e00080123358ce20ba81b60158c4aa8881d23118cde32082a2529994264f87fe795a21e7fea09604d808d074c056013801231280023358ce20aaa842a8881d206d82a20c7d3bea6c42eb0aaa81200042ab015804e00480023388cd60fa82ea194428f074acc9095db9a6ee9be61f79c09047c90e24ca94d004c0120f88055028cb862c4a34631c87c214e40130478012028804e0008452a8893a20d2842e06d82a9047c11e00480560008dd29ba8a12395a84236b842e06d8481080dd6a0a3412f654889e086956d047c0568f08012000804e047a42a10b81b657c998204b8c32678896667399629e197c904be6ea120411f2bba649030e1067b088ba84640130288056000804e03080121e08d8628c80022e1888e2f5acaa9fb8c5a9ba8dbea53aab204b82028eb401301580c202880020138b86004884231c8a6e471812e0ba40130288002013ab6201580c2000804e2e187ba21380122f98aee06d93be23f40130138056316a3c2028800200481b60478a762b9a8da0a8831e64b411f01580a206d82029ba80020138b86095896636cab7a120800608baaae33191264d540133168b862bb8011030c0568f080a2000804e2e18ad62c48c721ee80c24f287068b38be69ba801204780aaa5f42030bf82a24ad40130bd8326004801a1338c528eba445030c04e0008b860288b1231c884e8d140a301580020138b86ab086123198c5e02880c211093a22fa820212c800245a93be039886aa604203015aac200080c2013ad764e884b2319889236183c9030d61a01540a32e182f62bb850d026c2021334057000a842030809a015804e000842206d92e202881da10b865211a8c7605d8481028c2f2000818aa6a800210b99d64b68446028999e4ab881e8879dee1b6a209111cb8625c916a1c78b2609544232b699f1030c002a108476015844610880c20268002079842e194aa3a0a8950a1204477015844610882f237e80c2026804e000847629d8aea2b9921a4e78002194aa3a180a0de13484823319fb2773a18285ba14e13c8a65126cd6a1a84483a4199d511dc056030809a0138002992878207b442f10b8cce330a175111c422026800206d8aee04b442f85c8cc6887442b6e494d5108c0c201580020138b862b599f22c4a34631aa472aa5849a2f940c3000a842030809a01581b645d42571118dbe35684828eb40c30268056000804e2e18ad667ca99e2c4a34631a89721aba2ce2f980c2108811e36782f6a4cac9a22a846e002801295c860e0954423000804e2e1809aa678b120158c6a8d186ae8b38ad62f980c20a2c0aa06240c32b5889602287ca26889b627080c239580163538795026c28a07580990a2c056000804e2e1809a12c8c7631b86b68ed8711026c056000828aa1091760268869100c42a100409bb3a805a048878e1e080990a2c056000804e2e18ad667c8b128d18c6ab01a98904bc1b672a83e9015c002015a812000804e2e18ce23358cde01581b604b828a1e3809a07485721948f9ea8e82a254282de830409b039a57625c809a1c3428b2fd8ae629d831e05441bf2f781430318125015c45204b804e0008cd633883ea33781421e387160a280021e387460138cd633883ea3378c8201581ee431405706f87f67eca176501805685b414301380023358ce20fa812e3378b862fd8aea45a81420a2dce2837834a1b385fd050c0020138ce233781ee0504153659996a3ad995d050c04e0008cd633883ea04b8b862fd8aae3378c82431842e06f8a4e837412f0319e4a00040df2598d5e36f408f2af895d022c65e1988fbd013c476022804e52d84223a6406f2e4828aac5404f11d84aa037808a000a96a023806e44784b20bc804e0af406f023808a00084aa12ca40eac5802e0428dde03c8141013c04e20d86368269e328238c9201b408f12a81520228002a5a8ec612a80de0bf808ea4c80f28c5812d023c08a000a96a3b184aa0378b920bf80f214680e60238be28aba45eab9408f2fb808e45a451b21a9175037c002a1080dd13fceb26bb40df000808aa9580deb39808912ac00210b8089126c9a22709959037c0de11dc08aa958001037c0022b5808a2e482fe33da96a19d8bea3b18a1203c8aaa2d78b1a03787621f5889212ca1de36ba459037c0020228b922fa80de12ca6dd037e96aae884c2037842202b818a74ba226795a1fa39b8f4a1dc99c69a6aa290a2cdde0a2442f3d2aa0ea884407101842d114e84200044473608482917408b000a84202243eb22283ea818442f85f8c9285d44073288cc688c43eb222873a769431f913a12a1cd42bf23a82be)) (q (ReplayFast.packedGroup 6 0x23dce2a094087a029d01020cdce6c44067019944d01fcd46131a78d01bcd4698a906e5a9406798a942d013cbb6445404b279a561011c9f22f2402b02e99a5000c012000804600a84be3388cf6892a23a01980a500ac04600a804a10c9cdd012c0460049e020009e6601380120009d46752802a011806e847804a019c0120008066585406f2e4841e07ca3062fa8a1201b404b0049e0200a8046799807e892804a88e8082021a22a1b7846640c80ad021c15e011404b02080120008ad692386c60cca11e03b840a057a22a1e780ae012911901fc0462ae8029013c1b20d5a229011c012780800286186fe004802a011804e799404701f8c82004a18600a9e0200081ae023a24a0fd84ae3f28f2a028a23a5af87768bda00e01180864f440a302080120008ad633ca22a02b86c61b4a21a1e3a63d023c1ae0208c8200480023378cd688aa23a1b780ae3cb8fce0fc84ad021c6c6221407f00a804e004a186780806688e837200a8002799808689296be2ba807e20aa306000407f004807d021c0122fe807f1149c95019c01200a9d4a751839900ac012780800282a807e00a84b612f8ce233f8cf6892a22a88e83620199e66a5aad26023406710481b2529402b01f8c82004a0aa780a1860d6802a89283ee4f08f923f181c212b402b004a0aa780807e861802a88e835a3208002337a22a07293fe0199e6500ac35a00480023358cf2892802a88a407f004a0aa780800202a807e88e8362028a24a0219e6607580a5021c3620218012a68815e3e8a22a3cb81b21b780ad028c0a21109cdd028c01278083622c180860009e66057a22a06c86de02b8f263e482ee06783d2a88a11d01fc0aa0049e0282a8002035a96a01fa24ab49815e88a808f0048002075a8422b3812680380721d192fa886407f0048002a5aa11e2b59e0211080ca67c807e1ee80a2196808e11086364ada6c5035c0022b580aa004a0aa7809e66035a24a057a22a01f879e06c84120218012000a9ae3e88f2e3d080ae05586d203ba21a3dfa11d057c35600040d70008ad602aa346032a2cea6240cb2c48b864f58c6aab093a101fc0120d4807d02bc01200080ca011a84280340ab0048002a10aa5672540a720a8125023c3fab3e402b07283ee00a40677388057a109c9500acca6057401300480566058029015c01200a804f117865100ac0120198012000804e0298166015802a02a919e33d8cfe320808e02baa22a1080d60cd8af6074aa3268b8341035d14a07181ba756408f4318b0e33d8f962bd907a0dba8420da404f0598ec602a802a01580120be800201380d6212acf2023aa220c48329035c18a035aa2233c83120238335062d0c62c383120c9a9fa0d9416700a83c902bde5a77c81b288740ab015800279280a700a8056130804f0008012015802aa7e804ea10836602a842e52f404f1e0a902994acaa1a888a69e7402b013802a716801100ac04e12d801210d802a01580020298bf21dc87821f3800212d8bf21e0878e1c5a842004843652b818a0bc914a059ac3206640a7000804ea1084b6004843600a805602b80a61e0914a059929902beac201384b6004843600a805600080ae077878e1e0871677ba21e06d91d5077c0a6000418ba10818a0298782452845a059954d029c712a8c8345013c0120138067025805695d404f00a8002019804e34587820158125023e8420d9406700a805600480022ca804e3378c4a03580120008346002801e0c883669d190c5013c00200a8056a108366019804e0a2406701580020bca37a12280d500ac066000802a3358ec633c8cf60048b1e01582fab3ca9daa74800a00780d6431a842717812246b88ae0e6406700a800200480562f7806500ac012a74800200a8bf20048b1e2b58b72023878e0ba408f000802a1e08bf100ac01200a84362c7800201582fa3b180f28ab8067a8ca9d900ac0020048b1e2b58b7201582fa2cba9daa74800a00a806619b808e035853a100a05e951849a395408f0048002015a9da1e0aa31019e9da00a8b1e2b58b7225c82fa2e188aaa67a45e029405701584be0008012015808e2ae81ea078a9faa88a8422cb833e1c792ae1c48746019914a1168166066d2126ee4067077907a2bd819a06d8065023c4b2015c002a10808e01583e6a8883120988d1607983660c780c60cd43e70988002a10808e0158d1607983661cf88fd098c08e000801233ca9d207b405702380020048b2a3378056a6f81ed023c002a108012023aa22098808e0f2dcc200442630c481dea7e840d023c262272808e004404f013a65d098c002a10801209882f22fc81161e0878e0f28366025a9722cb83e31c380e10f2cb1e2b58b72a7482eb2cb85390abde166134263000aa56004826201584065f2939e000a84211e86020f2836607982ea29082ae61343cb679998261f99620aacd7e3738a49098c0020be8b1e03c82aa3b1a2ae09842ab2c78b8631a8a2e2ca82fa13e82a90dae006789840a7e243272e48aee) (ReplayFast.packedGroup 6 0x191862a4714047059864628e859a0bba3be011804ab4aa8ba1f680063bd806605f806e02a82c202bac3a215813e0559ad6706821e3518bb69cd93168f3898a9c8415728f91aa5bc413f6be9c461ba9c1d02bc04a011813e02ac64605982ee8ef8046012806601ba8ba001ad2a1f6992a09898ad01bd8f20b096b9019c646a2ead2a1f6804a011a3be0bb816628e859a05f8066069a7b6b0e885602b9b9e6f29bc66ae9baa2ed872a0b0806d019c1660128646a2e8ef6001ad2a011a3be0bb859a01980aa04fc2c60b0943d02ac7da528992a63898ae067896a0878d4664999022ed872a1d6905a4148f72450818a0a5406763c82c654d404b191a8ba00180468ef98625eb8d460599826012980e41b90824149336b4a87da6cd404b191a7b607240471918a3a166806602a817eb4aa8ba1f6800604f826e01181563718eb2012ac3a215866a22689f60f681ba3519acd012c0661668a3a05f81563ac80aa191a8ba001813e01182c2b4a87da012896e0578f0250d415f371826e19a889a27d83da06e94f5055c06602a8646a2e800604f80460b0ad2a1f6804a8ef943ab0e885619a96ee2ef8756411904e417a3ce8c9a7360879ad1011c06604f826e191a8ba001889ab4a859a28e817e02a89f601280468ef815eb0e885606a8dc63ac9ab26e9821e05541ab8ef8046019813e0b096a1057c89a27d94f254b821e3718eb254a9a2654781572878f620a5413f191a8ba001ad2a1f680661668a3a05f80aa01280468ef82ee02b813eb0e88560558eb209898a5055d92262a86ea63f413f0bba3be011804a019859a28e817e02b8646a2e8006b4a87da02a9482098949d02bd48e057ac3a63640ab019a3be0598a3a16680ae02a817e0b082e902ac0ae019a3be0bb816628e859a02a80cd02bc04a01982ee059ac3a52482c250a404b01982c6019804a8ef82ee28e859a0b6817e5728eb257140ab63b8eb263a404b01982c601980aa02b8646a2e80060b69a260bb95ba19a894a012ab6a06a8a2641140af01982c601182ee01982da56c40ab01982ee05982da0b195b5019c0460bb8166191859a02a8066b4aa8ba8ef800607c80ae055832604f41571f6945a60298062158dc63ac804eb7a97f902bc64605982ee01180aa01981f2a2e8006226ad2a1f68a22166894e07482ce02b824207788560c881ae086a62a3ac907660c86aa055a51d0c8d7a644e9799077d46e077944d0b3c1d219181660bb804602a806607ca8ba001ad2a8ef9472616885660d8c0a947821a5ea41d31918046019a8ba001a3be16681d260241f3a2e8006226ad2a8ef97f65c4981e608945e2528eb221598121aaa68e5ee406702aac3a50380aa0bbac3a510816651780465168a22191859a2568242a2ea3be689800651c946222686aa513806606b907640f815739a908d02ac046191859aa2e800602a81560b381f20c8432755c81de564432302a813d0b3c0aa0599581055c0aa191a8ba001ad2a1f68166689958204f815619a894a561832255c415701180aa55f413f8ef959502ac646a2e8006b4a87da01182ee16680aa04f81560b380ad074d8065e48eb244340af5c8970e5c08eb202b41578ef81a60bb8ee904fc1a60c940ab0b3864605982ee011a8ba001894e68980aa8ef97265c3971653480b61b9903a2d3a62a07440ab0698e95011ca3a16680aa011813e055832a191a5529ed9435055c6468ef804602aa7b650e413f01180aa191a7b6503404728e859a011813e0ca804602a82c695482ee571413f01182c60bba3be02a95c9011c0aa191859a0558dc6011ad2a25a87da04f804e3ac9132b7f958504fe5525644047055a5520bb8166191859a5c4981ea2e8eb20018046b4a896a1f6981204fa64e44ca3a63519795055c0aa95482ee0598646560ad2a8b9a3be25a87da274972661698361ca813e302a7e2418904aad640ab28e859a02a8332055832b3ac80cd055c32a0554333191a3be02aa7b60bb87e90cac2da02a41570bba552191a7b652682c202ac32a95486469ed859ab4aa3be25a87da055946251c946e3028dc602a4157191ad2a1f6896a8ef832a9ed82ee16696ca37183323ac804e44cadfe05543330bba5523d5432b05982ee191a7b60ca82da0b094910cac6469ed83270bb81663a54323351a69d0bbc96e8ea82ee172431f6089b1e6b1a7026d942ef24281c90bad6b60a2ceb25ac426335183d907cd59255c957e077ceb206b41d32538a2222697925e2979a19a824602d8d7e24041cb059812502aceb202a404f3ac804d06bc9f206b41bb1f78a1e411a2d106dc66a08592fe3d9a8bd06cce1a959a62906bc66a2528d469cc88bd067e5520b198e1066d0422d4418b2648e19059ca0276c415f6378eb263841570b39715011c9ea011406f5ae89f2ac896de1d3a5c601b40af2ed821a02b40ef2ee8bc263a40d739e8e7e3718dce35f9b01032cdce15340af27ca7364c5a3ce262913e38540abb79804d029c0be3d440a38f2ac19)))) (q (q (q (ReplayFast.packedGroup 6 0x27937e02080a259c962691d892224584be28d8f0657ea79e0cb848681d40a391d89222458606a09809e12f80c628d8f069e780a202b80ca30685ee89d9ce284b40cb91d891618191b658895d29538dc623d830a00192ca7f49f7e0d6805a76640af580966e5768dc623d84860c280064b29fd1028d61259795e617b9e09020c0c607780825bd969209f9671027c85a02789360938161027c1769048de9020cf0607784be03189e2027808247396525a38d7e4f88dc623d87a659e800612688722db88d619f80de114a6bd020c1de0278c1a27882ee3738ffe035846a59b915645888f644d90ca001a4dea528d3e020409f597a7f259f405301384be278964e014a57e1439629014d1be59391c257f962a0148606254a54e58e93e20459635020c8d6126405359389e201395fe58a80c659285ee9959156930962e12b8272032837644dac1a2eb91be12f805258e8176216840618a809d014d64e58a8d7e27893e21e996364bb8499013c2de4e7804e391805259196f25f2961e5a285a209c8dce73d40530138e464df80823ae96265a4967259391fe17484c616880520de96ba1508a124018fc20288176210839eae8891a1ad921a9518279028d6265a4837a123967217496ce304841a0cb95f9020c04e3bc804e02080a25a4964e168967213181de17480ae52c84d2878862a87440af05d85a213185d2278aaba126a49a42e8ffa0de8541028d69259385a259c81de1748c765b38c123bca27618aa249020c0a205d81de4df89e202091ce59491e245890ca926849a213897290faad2aae8b9a8f889c6034a851028c04e31d81de3bc808230389e259f96521fe93e235fa28259e87a62198499013c9e204f804e0a08606254a57e9c582b604c815a0f2859a0b78c7602896f25f296ee58783f25b18eb6a1240a331d8a3a11880ae0ba83ea02896f50fac5ee9da42eb28e84620ba404f0b78a3a0fa8462013860e05ca05a12c8502101851a1f684f90fad6f25f296ee3ad83e9013ca3a11881de01396f65a49672593827f10f82723729d6e57e404f28e846207789e209f84aa35fa7f20fb91e25a3915637185be44d88f6a4d804e3848006126a89259e44ab07796520bb84a9077c1de580427f28e8462278962a57f84ae09f413f0b7813d13ed6f65a4964e48084f9146c9e2143a7f25a391d237181ae23d8005143cd7e816860e05c84061f691c258b81ae1768dceb848005140e05a183817210187da59b96525f291ca58a84fb64c81ae00144af58b85b259244ab278966e59497ca59c962a9848e1e45591620019136432917e965a49a5968d3e235965510fd6f616f964d0fbc5ee17496910fad6465bca7f25a241df57f96269fc960504fc3ea07740a31238bba028813e5b3427f593827e59242eb28e929258996122eeac1a1ec913109fcbba02840af59b97ca59c96025978bba1238c0e02b41df4e7937e077abd618e806a95341df09f80060ba843e1728eae0fb81de18e8da6a0291deaff84ce2fc97c214c42eb4e782e909fc27e0fac282181a57e9c5a82605686460f2e72651e427f369827d0baca3a0f2965109fc8b608b8a3a4e7827e0fa82ea10fc5b616a962d0baca3a09f85ca3ab84aa7c583ee2ee81de592a7f20ba43ef0fb843d12ac9426dca842134833e1399eae575832e57f43eb3ab812e28f8c060879a8a0fa427f09f9651126d6325a996569fc96750a8c9aa91a408f188808d028c0a2478409f02782a1122c32e17ba06511edcc2a7e8d0d11dc5aa0f6446b580965e5968c1a4eb41af183a7c206ba7d1119cee2562423317083d9023c232023ad35118cc824bd412f22d812d080c0f6080442b3739669095c42a095445f3ac9309116c04661c445325c8e89111c7420f740df36080dd110c92e13e44371e3888510cc046b1a442f28b9069108c91e42842072e7855100bc02e081441337c8b81103e1be7d5440b1718501101c08a1daa54d0fddc760ce825298043f35bc85ee5874013004a1850fbd68a19996f10fac2de07796aa02082e90f9c99a4449c45077d68e07796910f6ceae00443cb0b7827f5f292f659c8082580427b1cc884205ba4ea09f827a8b240cb17880c9072cfba3da40532038051059c166072439b31395bd0dace925a143631e2876d0d4d70a0b49579098c2620cdc2e20b794250cccb2a345432b21c8d123458b5646b43270c982de0b994750c9d59a0b8943d0bbc5da17896010bad8620b796f50b3d44a06394610aec2ca7be426373f9579077cd7e37189de4c282e244c914690290ca40391e239ca49a0b7967e2ff9676509884e077423f07ca9ce5c841f30b2a921077d67e5819db659d41d354b80be53041cb5c982d651c41bb121a50106bc9aa2458f19067ea260b982de510418706782d206141ab0b29591062c18a1479595067d57a0b295ad062c2de46e41870b79709059c2ca2b7415f05d839e24d82b904fcc1202bc7fa08f40ab86d9e6e851406f03e8839019d0ce0614047011804b) (ReplayFast.packedGroup 6 0x54494a217a94e9116d3da17685e2682441b11896e10c8c5021f483223ae9861101c2c2525439f0e785ee17c988d0e7eb46647433f13f9ae50c8c5023af87d1059c166614417f166817d0bac5f20ae42d70b582ea0e742d750e82d65b9428b0b99499066c5a209f415766c8eb266e407f0118f0a194ad6a1f6822eaa3a3be0018a3a0cf819a01f82160b0828a055845a6ad9bca9c09b0d055c2c208581565f282469e180a66ac428b0a281560c79bf5055c21616c80ce0559edd0a2d7ca6b0a7026fc41573ac8496542840501fea8e8ef8f0a28e85de16c80ce0a2832225281563ac97ca5918c0601f415705596cd0c8d69e3ac96a50a2c28a5ae419b0d7841a066985a60297aa60d8b3a1aaaa91066c94e15d80be19a83229cd80a606690810c8c21a0c8abb915dd80e60197b615d9791106d8225eea7865e5435f564958255c959655f86e2561433f08b800619885fe188894e0b0835e0cf841a116c0be029866a23ea5a9106db5a6d49a921069b550cfc96e3c2804628aa63218498d20cf85bd0d7c96e3c2804628a9b666309a960d7845a0cf46235a2967a59d862259f46635e3957a5ec97d65f6821a196c24602946232ce88f117fdec678d45fb5f1a46261545e709f85a253e45df09c96f6592966e37385a29319d6eae7962211695c916fc7ee0d7dec60d745773aca461154d7ae3ac97a5153c5e6176970514ec50e5d885e25f4451f9c09505146e462503450f14385d217b97f1143d7661769785140d8526138eb261544af09f84ae13edb8a1689ae912bc5be16c9a9912acefe194449b38c86510fbd58e5648eba566434f0d383eeb2f8e7511acef2194443f5de8c0e613441b3aca6e50d7c5be9a49ede7ab8dae0d79f11101d8e202f86ed0fcc60a3b986510cfc33ea7ea79e29b8d8ab168dbd0d3c3ee766834e76e43ef777acbe7f4439fac099190c9c6fa53042eb0b4a7950b5c2d657242bb53385f652142af4a3959509fc3da033427bb1185ee3fda655093d74a55d419f1fe8826518415b056a80e7349b2a563419708f82ae5b8415b0678d6e5c7409f0c981ba3b691c60278a3a09e85b209382ca37281ae3b691c6173804e46c81960b795aa46995a68ac922240290ca0564197372804e28e81960b7960e56a95b68aca68245f424f18a83d906ec27a0b282ea0b281ba3ad804ea49415b56d815a56c409f0b282ea02785ca28e8231027c27e01382ba0b281ae28282ea16c827206b91e63b68036996896601389e228e82de58395aa18a809d06bc2e2035c2ca09382ca03581ae8f083ee031804e0fc839e64a43f30fb80c60358eb60c943ef03581ae0fb82cab45804ea498eba07c43ef06ba3c2035804e0b282970a5992a3ae99210dde3c26bd40d70b283760fb8ef206b85c6035437701383750fbc1ae8f08006251804e0b7979e7cc43eb3ae9f310a5cebe3ad992506bc1ae09e41df0139ef906bc2ca06b8006013829607791e61738dca251804e2788a3a0b7960e56a821e35188c68ac42970a5839e01381df0c980c6077439f0138eb67cc4297093829603182e90bbe7f252141af09e822e0bb81ae001804e08f8ebe0c982ca479861200d8eae996804e28e82de58395a208785a20f68c56a369c650c9c04e06242ef09e81ae013823e0b291e618480363b6a65a001804e0a582ea0bb832616883770b795a50c9c04e0b794da56942ef0138c560b7a8daa5495a10bac04ea7b4297251804e0b795de56941af09f81ae07cc04e07c41af3ae81ad09fc1ba09ec04e0ae424f01381df0b7941106ec2ca06b804e28e82de583a7f256a41af0139f31065c04ea48416301382de0b295b9056c806a51413f9d69019034cdb640640871838085013c2de01340cb6a98eba6a740af1498475028d59e725404f02b860647980ca0b880ae17180a228e83da01385b650740cb028804e03240a302b860647980ae03485c64e08ef202880d716d94d9034c0d2013886d034c2e2028804e50f8dc623d8006259942245b917216f80ae1818a369c580d217b941a02180d626993e5035c966a1540d3371a65645591364c39b1a34f8d5650a40af68f80d202b80d65a491ce3ae8eb65a2968e3aa8ac9035c0ae03480a228e85a20f6804e3aa80c9034c04e09880a2001804e168827208789e20b88326508a5364028f6e0a540cb28e82e230540af0138262028804e0b883269fc9421028c04e28e9281027c4c61738e8ead4a876874404f68f804d020c5b60f640532dbab85013c2de02080523ab804e12f80c628d8a3a027860695fa47691e8916248a79e15c830a0289672589832e12189067d640a33ad966e58885ee06e409f01380c60148082027814a12f89e228e80a25bd969259c843e13180ae06b80067b2894668440af031843e09c96f637296725899d6e15c40a30318a3a3ad968e16885ca0f64083014804e0318a3a0b78195014c2de013809e05284be01480821838172816a57e06b8406001887e21c821e12690be4764083014804e)) (q (ReplayFast.packedGroup 6 0x18a864217189860bf803a03684f213b80b683a9eba048e34aa568235036c2fe0bd82fa0c09fb682286627d640b718a864217189860bf82f60c284f24b1853e71a8e4286640ab009804604e802602d80aa18085c902ac0b602a80da00981226c882fa0bf846e0bd83020c292e240693a27f981370bf82f60be9c6a1459f72a349f5902dc0da00980460bf82f60be80b604d830a0fe9302485804e0b2927504dc026048c0464b4852a48340b718a802502ac02618a80da009804602a935e4da82fe0bd82fa4b0830a0fe92ea11b9b2231293723ad92e20d340ab03680260118a9a29f8bea0bf82f64da80b65f28bba02a40db190802502dd35e5f28ebe4da40272a882f600e801629f8302048802602d80daa2e989635d84e5036c02602d864e03640b704880260bf830202d85820cb8a9a0bd8a7e0f68136178849a17797be7f583b233e853104dc12200982fe0c080b6160832e0f682f604d9c950cbc5ba167939904dc2fe0bd99fa29f8a9a0098f062fa40b7009812204d832e18e82fe0bd99fa29f8a9a2fd87820d280b672585ba29093f50cbc136009812218f80b616e85b649941370098636036ca9a0bf82f629f99fab668be9009c12200980da167863a8ef80b5036c026048863603682fe0bd99faacd87823bb863a7258082494922e18282fe0bd926e4978eba18e9c95036c2fe0bd801600c80c618d865d02dc2fe0bd83da164402704882fe0bd80160c08026160832e0318726186918a4e2a52a4de91ce036abd648b80b616d8135186c32e3be80c60bf8302048859e5ef83da186acad1c9cefa0bf830228e872616783da5ef47270bf8302160872628e8efa0bf82f60f686ea031801600ca7450cbc2fe0c08582048832e178872716d922d178c5e20bf830216082f60be92c60c29ff27d886631459345178c2fe0c085820bd9fd60c292c50cbc1220bf82f60c0859e0cb849a1779fd60ec8532acd87823bb83da19397bd177c49a048859e0bd803a005853e7fc864e13b814a6259f0d126c12216782fe0bd803a005830283c9f8a13b9ec219397be62583d90cbc12216782fe0bd830267e832e83c9f8a13c849a846432f0bf82f60cb853ea3f83a27fc432f0bd8302a0141230bf82fa04893ee0cba87e177a50617884b205ee93e05e846d178d34206d8a9a0bf8a8e4b98c6e0de85e27bf45df0cba87e04881b62a682fe29f83024cf8bea2ee85310cbd3ee04881b62a682fe0bd8a7e0cb933e2fa99fa18f81ea1ba8ebeb5a93310cbc12206d82fe0cb9342ab0860a4b9931e123837a18da0ce16a921d0cbc1220cb863a0bf82f6164c636725432f399a3be19841231778a9a0bf82f629f933e04884be67e8bf6b14813b164921d048c032009918604892e61c9931ea1f86064c6927e064813a1ca832e4ae472b0bf82f60be9e2e78c83ae786472704892e60bf82fa16b837a81492ba0cb9319048d1860bf82f6005803212d99fa0488782552834a4cc87fe207932aaa69325197e74667e45df03193ed125daf60cf9ae906dc1b612597a506dd64617798a61519ae6a2e9ade1888a063bbadf22949a9e6ac97a616a827206d82da9ec46236bc96461519ae601197a608b93fa17082da53fa5d66b08bf2b4345df17797a5125c5466b98efe12585c26bc45475e9804e62982ca5e9416b377a2a1052c3da88140d716a9a99022c5b6033403f1819979006e90a15180d648f814a0068a962a7803e2a98a8a29e884202287c605a9ce231ba3c23b6865e2fa85ca2b386ee870862208c9295197ca122654547035923e05288564dd8ed6b4a40d70529a26197814a48fabb24d6937e0698726a428546035aa3e4a840d703592551c9d1ee197814a48fabb24d6937e4af471f0f19fd11c3c046056470b3bc8e528c599f91c1dfae7f384f67a046ef1bb8f7683b83b686d470325c84be21f8f062db80523458b86b6246ff3738d7e09282761c98e850f2c6060f240d3034834d155c1ae8f0855602743f301183f11bec9deab546ef3dd83a60f0a1451baecee1baa03e0ed9fa91bac3ae0f1a1450c1c3067839dae76146e701380cd1b8c3b678746df0ad81591b6c5e61b5c2d20fb46d35fa859e5e946cf0c284a27f446bf2e9857a4c143fb1219fb67e083fa7d646bba7f99f91acc8a62828116ae346af8ba99f900ac02a531469fa7898510aad7e65f1971e0aa985514ec53a14397b1175c04e583454f15397d2175972919fc956a50467b5fa880e5f6419b06681ba49a467319f845106ec1ba12b416b05e8169199cdc69958e7a5f28c0e68246634d093323ae9339189ec8e92284d1188ca7a2a28aa62a591a117fd75a5d48eba5d345eb5eb97a63ae97a1179d72a5c78eba5c845df0b09645118d7ae0139aed0aec2ba118419b5639686066964116fd452013950516cd5760139665168d6ea013959915dd6e20139591140d46a179951513fd382189428b9cf93a60b48289125ca3a3ab8ee601d42eb7a29ff622ea0090aec2ea51f85ee0ae4463) (ReplayFast.packedGroup 6 0x3c286529eda7ae66899b60b0a7366209076a0c950a3fe842a66140db055a3d60118516aa380da5ad826e3c38bf25bb97c212885920a4a17909be3d6001826e087964909be7b65a88046194a3d6001a73641d908a3fe8f7209ba832542842a5a3426f572826eaf79649036ea8e055a3d600180460858f0a194a7b60b080da121950a16898ed036cf0aaa38516055831eb0e80d9168d8de19698bd036cf0a9ed8046194a3d6aa380da16d86210c7e3d600180460b082163208bf216498eea0c831d164cbbe9129ee9145ea8e8f5800605596f608580460b0992a4e79a86121851616d9af9055c156aa385c28f58006011ac3a2fc89fa08b8a3e7c545179129edd055c5c28f5800601185163ab8eb29eb8592b0e8bf20558c0608bad0d164c5163aba7ae9ed80461948eb217080db8f5800627b8046b0ead6a2fc885608b8c0601f9f1618180d9145e3d6145456329faba514cc5c26ef452b14a9ffe195a17514ac52a0ee83c686b452b80a83c27f043d30e99d710e3c38e0f4451717081ae03344d3802a03a0f09fcd10ec43a7ec44a72fe849ba768d0d113c22608b807a68c441b247892a8d843eb7449d2271c438f23980060e383a2811a01a22e9ea50f4e14a7b588ba84c43cf6458eb264643b3522859e9cea74aaba95a50eac5aa16b82ad03bc01a6dc8bea2a68b8619b40db03697c20b09055036c0ee0364377a0281590cfc60a47142970b0829500ce2fe00c432f9cb96490bcd78a013a8e9077d642175957104dc526261a3c2019c0461254033019898606da88200c8046190862a191813689ca1b612384a2129992e52a995665799664e7a27e61a81da79d4137191862a190898606da88200c8046077995e6ba84a20cfa19252da3c204d9a9a6a3a15a174851614f99fe81b844e83841df261837614941cb07783b20ef8646072a0ed077cd52191a1b60e8a146072c55e09a81de87c406707286420198032011862a191a44e0bc9f9603a830a07785067f9a142158a58e0ac88fd0bcc0660728032190864691385c6157a0f687c81de80f9ea6766825e5f041cb019a3c201985c601183220aa82de00c8066171864207280460c882aa0c288ee7f181261288486785939e0af41cb01985c601181ca0bc430308482abb038419072e3c2019c06684a84cd04dc0461338d32a0281c9019c06600c8136190a44e03a82aa17241cb07293b90aae44e18a804694188de001821a08783ed08ddc7e72c83aa723413719086467f99f9691381dd019c13601941df13b9d927bd41378e3a9fe83da0c60498a821908dae0d1901a04d41cb0a582d2b03417b0fa823d04dc0464e788fd048c30a23f40db6488bbe63b406700c85ca19180660368a0e3938a46b1f40db08b806700c806648a80da18a91de4e78125036c0060c285ca18aa506191804602d81ae04840b7011859a4ee80d9019c046172864618a80b6b1f8e4e26a88fe01982b502dd1fa23f40332fc9dc600c80b62fc89863908e4a68a80464eea842166862a869a44a23f80060c280db0aa821e7a340332fc897668a80b603684d22fc897668a80b6a1081369ba89862eb804616680326e19afe5a19b8e65f8212091830a12883ce3ec8fb63f98fda441850a68882da4e7a74d00cc0322fc897668a80b6a1081369ba8a362618e4a38b8bae011827205e84c604e85a267782120c29e867248b1505ec04616697ca16c9976084830a128abde07283cd04ec046166a5363ffa70240196e257b8fba328830a0f341379ba8986011984e5f998565d3830a12884d25f184c61769fae18b9fd9036e6ea261804616680ce5f985fa56340b7a1080da00180b668a89761348bf226186460118126912862a94181224e7853a42683ee17f821a0c29e8d048c35215386da42640db2fc8e4a390a1a502dc04e02d82ca0b795a902dc2ca2fc81f218aa506013898602d82de03695cd02dda2a077403319080b601180326c5804e0b298b100cc0b62fc9a2a25d804613480326f9804e0b298e900cc9860118032131812100cc04600c81236d8804e0b298c100cc986011812200caac26fb817e3ff8e6e328862a8544033ac58032690412326180da771804e0b298f1036ceba9fc40b72fc89861919a2a25d8046166981e60697da13497ba13180da02d83d2ab098263ae85da4a9a1e209d950a5c440db261804660697ba131864618b8c566098eba176a1e102dd7daac5976e00cc48e00c40ab017abd900ec30a80f40330dea0c9009d2327d49ea5005c026191802601182fe0bd801600c830202a864218aa50600ea04e7f9a15604681be1e380b64859302a5681ad02dc2fe0be817900ec0aa00985c6261804600e801602d92c6131822604d92d102dc0da02d80aa009862a19085c6261804600e8016128849e048822604d93f2031919504dd22623781ad048c4c604d81be4e440db02a802618a85c626182fe0c0830a13c84ee4b180da390abd673a40db00980aa19082fe0bd803a850812203a40b702a8026))) (q (q (ReplayFast.packedGroup 6 0x9fd85c908ac19608a984e0de9c3e0f28032181950a6e197ca16a82720f699ed0dec3ca00c8eceb45aac26e19a720de984e16a83da000a0f684743cb06d984e16d822a0f3862e0f2ad1609f43cf06d984e16d8a120f3827e3b3ad1601843cf18a822b06d984e16da50602d827d018c3da028800201882290f2c1b66e1859e0f6863e000a6b64f1a00d0e7e1aa7b985067ef438f138838e0e983a2726438f74283ae721436b18c80fa67e423f078a52d072dc7a5e841c38c580b6a108e61063c8fe44a843201f417b7dd81aea70413b0d497e500fcdde00f40b78bf813a03180320028642261804623f830a070818e1e38e421719236191862a941a95a001822e02d817a0e3418f19185c60119f9618aa5060639c69070c62a190813a03185c600c9236011800a23f8112b1f8f4a1918e4e5b4a9feab0a8ee261830a35a8dae00180b608f81ae128a18e1538351063c17a4ee413b1c3800b19085c6050923604e90c28bfa6ea0058986011800a18aa80a133865626381c238b877206f923a03da52e06341c371a9fe603a84ee07241430508031002c01600283de18a842904ec5c6183a80a133864604e8642005808600281c206fa9e612641c326185c61908016021805a4e7860e430a2fe011818f464820e4a6830a1289fb60709fad04ec6424e78126183a80a19185c604e839e13784da375a50904ec5c6430860e11b818e11c836a4e7812648d8016021805a01a80728bfa6ea19189860118bae39088e606f800631a8b12406838e17f804e65d99de04e997d0e7c5c6430860e11b818e11c836a4e78016021805a01aa2fe9ba898601180ea7f984f67e9839e310826d0e7cc6a2c4901a0a9d19a0a9436b4e781260058086016a2fe191804629c8a822a4861a1908dae4069191098c4be083c26208342a752e804e511420f0da97e5070c4c614fa08a16f81c275c41cb0ce91f214e83fa013845a688419b6289aee17c9a8d054c3da891412f4e7a2fe67e86ba03ea71695f82820f24053011803217184be066812e014862a077825e82f939e91ea8264a18702aaa9d9e53b40538f0803212f812e831819a08385c60118646072815201482a636ba5a236e88e2001821a08788090a9cd1a34381e6a799019072c6460729f9504bc0fa04b864600c84be83184a504bc19a04a807283d8646157856a159855a00c84be17180460a9812e23f415305485720848f9d04bc20e005901a7148dae36e8d9e2d88b5634e88e20338a160018386104812e12183e9094df2a0ef9ee1066c03212f819a15691e6191855e15a856600585c6011a12a831a0f691380fa01084a601c82a623f82524069c5236b8dba3678b622d58d3a23880ce28583861979f761219c710a9c0fa12f939ea0981daa17425323f818a7cc8eb603442432e780cd066e44e03a414f057807e053985601f9f39053c15e01f814ea77819a44c8251066e40a0b0a31e5b8414f05785f6066807e61483226138dc6905915645891363de958e09092525e885ba41f8e0e665800634f89d225f88a625993663f8a43aa1c82a61a381f6b17814e10b982d066c19a172807e12b42530b096e611796e1066c07e0c885ca066415f022807e5c7807e614815e17297e606685ae0f6415f01f860649480a70458429022c07e02280a60e793f6094815d0e7c07e08c85ca005825391da7160948655029c08a0298eae01f991a08c85ca18a807e57098a208485c24a784be0e7987a0c283f60f3800698a8d46a3943cf4d9abfe35783cd0fdc4be08b806a4d9822607f83ce3578d8237b8d390f3e15e0ca439f01f98a212f988e64798ba61e839e0c2848612290127ed40a701f80a60f3991d029c07e019815e181a57e029415f17284766e240a701f82be01980a60578c760fd80826ba43f701f9c3a303848e6ce85ee190a195019c0a601f82aa08c8eb21728066181895295f82125f28c7670282be17b8c1a7cbabc20fd93c64009f65029c07e7109c3e08c85ca254a57e31d8de269e848e18183f6370864281c408b022807e0299ae9199cdc619991569309136aaf845e6e1401b00686b1060c01a060408700680850cac01a0ca468b0068a5519bc01a19b46830069109198c01a1a0465f0068689108c01a108465b00690f110bc01a10b46570068ec1081c01a081462300687bd186c01a33445fb006a6c5178c01a9af45df006a5c1175c01aa2745d3006abb516cc01a82e45a3006a491164c01a2e54553006a615145c01a8cd442b006a54d0d7c01a1c8431f006a54509bc01a8eb4217006a2d9036c01a8ab40cf0068aa9010c01a01040a717080cd01fc07e07aad6901fc0da8f5807e5d6959a001ad6aaa397d221eabba6098246029980d01fc0da8f58006011ac3ab5a8f0a8b9a3beaa3885621e8652274822e4158bf2085835e01f860209b831e616980a6089836266903d0c7c55216e821a7c5426f7d2a1b6121812d085d56a5cc975661b815716e910d036e3be8f58006011815603695f667a8216) (ReplayFast.packedGroup 6 0x38c81ee97780721c582560d2aa223d2844a95f901a063435704786510c1dc960d28cc283742a30a8835604981d6047864e14b84b22fc863694185ce1f3800a83187120d0aa223bb8976a10a12a135a44e16088de1a88716095830647c83d10a8c35604981d6047864e12c8bf218daa223bba84284a867636b8dba2e282a2113858e13382b60f8c4e682f43d3898a25e324a2550e7c73606e42b3808839e0e8a135097c4e606e41430f882b2050825e0f49d750f8c3e2121825e7f7448776f83a277043e37a2825e75f42b30ee83aea1341437a083a679f411f84a814208884d618a864600c812612fa0c605085ca68ba84201183460ac8bf62b584da04742b32e48485047cad62ba811e0f8901a23f82b291e8916a5343e3016a97207983e1136c016011828214588fe0169019121c03204984be9138076a1084da068862a05085ca08880160118a722e29cee16589aa0a0a1a623f848605e44db18a80320508222172812684a864691384be8e28ae62e28b86136a31210d859626aac7117fdef20e89ed1026cdba026893d153cf060a2c5fe368864e191854e17f8e320a2807e2fc87820d28cda837861a065428b153864617f864e38c8bf21e0834a3368f0a368a0de0a2861b3328c964cb861a85f461f4cb861b0eb9fc917fc02e0bacf0a05641ff07f8bf2388abd100bc02e01fa0bd07fce361e48bf1030c8e600186a2aab80c20e882e900bc646193807e735854e17f861a07f802e00d88fe0c28f0610e84a2002461b153864617fa12a1e384e6184cfe208b45ff191a352139854e17dcf063bc8942135454f193864667e4183a0281820d7453315388262088532600454f153881a55485c251a45cf486a64915fcace1f2419f15f819e200982d01fcee601f457715d92990b8e2aa47e85dd059c2e216d85ba05945b316c87f22069ac916cdaae1fe9aa915fc19e51a4317109a8260c5454f54b85c251642e30b884ea53e82ca15345773b98009150d28e0ab804e5b9453715090650fcc53630983c60fc454f51085c2527454b75c83b676343f31b885350a7c04601f83f219486121ae8bf2281829e9f3ab61151e13e88f83ae80d452f2fc8b8e1bd41bb14b81ba0698509119c466725454315083b60eba011150df8e0f1a1250b8c1a613a82e2a35453fac586b914bc1ba0699281149ec160044467a1086ed06ec5263c1846601d84beb0e80c682faae2a0c812e8bf81baac590aa725446701dac3a119a0bd149d272142d54a04944f78c69c95137d5fe68e94ca4bc99fe01fa6321529889136c87e8fa44c73b5a65912bc80e209881a1fe97965139792925979912ac9661a644a73ad86f9126c57e1af40af14b80ad0e4c39267e448b01184a911ccd3611c42430bf82410fcc3f201f42fb0be8681108c92a108402f22c802d11dd38e00243332c7833111cc57e187446f11b9c8672b83c2726446f11b83ba0f19d1911bdd360ef9d09117c46e11c845e75d44730ef83c275f446f7769d8e0ee9df5118c7322f685b1117c3c677342432c48241092c672092ad52196445ba368e9910bcb56033441315aac7d0fecd3637d43f73b48621068c7060689eda13c9ef1068c4ee06843eb01d8e4238e80250f3c0767499cb613c9d5106cc0761668d4627a81b10f2dd2a72e84f2755437f34bac710ded4027bd42f30858595009c0267fb82f287d42c70b1a0227f884f67a442c70b1a1e613b9f3d0c3e0267d084ee87a42f31419f090b1c4f21419f0109ec9bab048595092cd5e23541737de9e7a13d9f5d04ddd5e75e407705c804604d859a26197a201da3c2149413704d824a0b1804605c89866ba85264a0a3c20a0a47a057a7d225487021189a8e6af99fe6b2adda6ab41730b19a3e0b1804e14980464a0828218182b605c975e55c82f226197aa11890aa09e9731092c29a0b1415735f824a455815645642c7011a0bd07cc1f260b87f260041f320687fa5fe41abb33a85d019c06657181f25bca63215d406706a943601996ee07c96f256485c20f280463b9a3d69eba7b65b596b22fc97c25a7866a1a5a21106ac2c656440678ef81aa01941f33998009055d0961a986fd002c00a00181f2617827228e95920c3985a0c88156151430f07c97a609c97ca07c9592002800627589466178a3a286837a3ab830e1629cf10c3c21a091889a35f925a5fa86d213185da373a2a68f683da3fa8ff23fb8d4a35080323f5a4c22d38f5a427915a1d1850a15088c243e8e820c3837e1b28b0a29a437b56497ca0b4a4625c88e465fa400b07c82720f39722564854661797ca28e837a4e097ea1b4a46200283d90dec2725f2854607c83ce5c895926178a3a616832291897ea4a6a57e0de977d0f3c27228e83cb0a6819507cc1f209c437b09e975109cc06608ac07eb424067613822a70e93f217096e2065929a019827200c8bf223b837a10a85d602185ce181950a1999c3d0dec05a01a9df60979f1509cc22a065929a5b882c268f8089019ceae08c8066)) (q (ReplayFast.packedGroup 6 0x35f867a129853a4e79cfd069c0be5fa81765f98ef25e3973a070830a04ea6ea5fc80223ae802e5f68bbe80f413b05d813902fc0be05d978e05b83da16e97ee03181a502fcf0602f820605b81dd081c17609841df11980fa3d281dd02fd73a5e3830a05d97e655e8f060c68b6e36b97d602f82e676694561e680c612f80261729c4a725417703b822905bc0b6172402300881765f5822a5f9922e219957a0d4895605b82060458085081c22a5f997de1fe97f23028eba32097b235f850e31d84a68a08ef25fb41775fc822a5f98eba5ec8d7e48b802255e835205b97de276897a1e9939e5d9416f1cc884205d816ea338655008c22a083401f0078022b12413704d9d5e779850675841b706e81b5080c2020ef83c2801420388f83ba80d41ff01191e60c8418f5b4801636c8dae06381fe172822e1e680ba2348866249824907fc05e12e418f36b86428c58db2263939e011a35223f9c4e0639019077e526343418f00888b207dab4d062c2f60bf99f905feb7227340bb00ba31601440b321c805100ac02a02e953202c96a504cc54604c83b60f19fa1058d0ea15283c60eb9dc902ec02a02e80be02a414b805814a0f1a27104cd2aa151407b01e947504ac04601e9555040c2028d840ef04a97fe3b58d8625ba3be040a94e03b41038f0997204080468c586b9040c12a04093aab75a3c25ff8ed60119206131a32a8d186f229c99fa115839104aced6b7583fd040d3aa0058ed62da85fa18d8d865ff93aa2da8b5e00585d23b585fa19b810225b84322178c32011885267e4103115a2e208181028d040df6d593b254640ab02aad0a50c407b04a807a02ad40e0138c0101ec0de04a813205885c601d859a0b482de51094720a08606371910e50b896691da7160ad893605f822601e80aaafe93122f08d3e3f8945d02ac9de03782d25109132451a40a43287aa19f82ce1f6a94a02a945905fc132037812a05882d201d82de51086060a082b616685c651c910e50b8966005817e44c914690290ca1ea867e51282ce02187e2192945d05fc1321719472371812a16680deafe93122f08d3eaff945d058c04651485be52182c2508413304c812a01d8046037817e058804e14685bd05fc13204a807616680de09d82ca4a99451058c0de0bb944104cc12a0cd945504ac0460378e6605f9469037c0de0778e66305943a28e8eb21428271037c1de39980de06e800a3ac9501037c126aa381de05881de07f82223998ab602085ca0a086060ad813291e821216d84020058eae2888d7e091818a39b85ee04a84b60e6818e431830a0378c9a25686aa02fa6423d3905e42389821ed418b0918d7e07781fe0888e662ad8082172828218182b691d891691e804e5548dc616d84020058eae288825212d90c60c280de32680e606280be29d8b624d99d82b078dbd094c21200582522eb81b2095942d094c016095942e08b8522190a3160949e8d095c5a244042235278eb652541ff0778e660a68126aa38ab60b28405077ce66077802e2f7800a3ae81fe8ef946907fe3be39981de00b8bde0028eba53e808217181fd077c0b607741ff50c946a1479515077ceae39981de0028eba07f8dde93e812507fe3be14041df06e81a693f8125069e3be0f6859e08340df25c8b6e2188dbe1a485e234f80de50b889a253821a1448fd23f7908e3d686a693d8265063d5423ad9539062c0761b18c1643180e68c680be0c2862a76041635418eb65434147056a476038414362b8eba62840cb0329a9904ad44a538804e0ae411f72d9cba27340ff062869d038c3aa08340670028c1211d8162378402f049a0c6047a15600b81e2016a0f64b881e604a80661c480e228d8086175835e904950a0d0800a17389220c4848e07fa8420d291224538c9e0eb932d038c12600b81e60198bf23bba0f6078811e038a8421539c960f681960c18c9e333a42a18740e3a108349019c02e016812683da156019a84218e842a153406706f822268b8c8200b805a04a80fe04981e64b8a0f607881a6855811e8318652a109c960d280e2954a62e0f68a42019814605083ba787879e4cb93a2b71a0de578840d050c34a78e879e050932d051dc960f6834a0eb83a6788879e7f281432e1916a0334067703823260b402f855811e8318126a10802e06f9a2e0198ae62fd8b922e184be3c1ac3a36b866e00084f60d181ba40685b63e7406700b81be088a842047a12a913839d00bc2a22fc811e00baa3a11a402f049802e0a887122fca842855811e735838e0198ae638c8e2638f94660a79c962c5814219b83ee02081dd019c2a2047a84225d8bf284aa3be91384d605084e6077402f0a889762fca842047a12a00b8ad690a8bee3bc8eee9978dae2e48002119a44e135800a0d288de10284e63278cce00185ea7bb85aa2ea402f0a88bf204781260198146194a84238c81ee9d88176a88802d051c18e019c2a2a108126047863aa8e81460c1a39a0508065063c2a22fca842049811e1228356) (ReplayFast.packedGroup 6 0x36b80c1009c032012802601180b62024033006862a190805a01780ea0058076011821a0018032049815a025807208e403301d801a017864201680ea08680060128026191808a172803201e89660148d1a36ba439022c05e237407b006805e190805a03a804a00985ca02c8031016c62a017804a0098076011802e02d805a07f8f9e202830a02282e601e88721e3823a001821a029408b012804600980b6016880a00b8bae01798526158dc606c800608ea3a210d405b02d802e017804a016808a1e3823a06b82c20578129022c05a02d802e18a805e012802601d804602a85720c2878e08e800606b821e02296ea59985f27a3405b02d802e190805a012802601d80460b685720c2849e75d81c61e09fbd017c06a0178a46046405f017802e1e4878e02e862a190a3568d4822e07d802e0068016191816e4d989663f8a95a1658422085813a357832a6dc40bb07ea351017c01618a806a017809710a8255017c01a19093ce01a805e18a805a005804605b822e739a44e8d5ac5e1658dee23fa77625986620be813d017c38208d83be0e89cf9016c096016805e006801618aa44e8d5822eb17816e165879a26b8249025c05a017804618a8376089405b025862a190816e02e801a02f80b636b8d9a36c8016016871a07981120308ae61e3a39e0dfac722a18dee069859626c8091030c04a009801a19180ea346803102ec0ba0494097005804618a816e025802e0148086056409705b85c618a80960058076011abfe0018d4602180fd029ca427a44097009801a01d80461909fa6025802e1e4878223982b2290800608781c9021c05a021835e060828d025c5fe7a8403b177a549009c0b602585ca009802e8bf8051009c096030801619180460458026a1086421e0803a18a81ee10a88fe0d38332aea403b0098096190a8420458016011862a10a819623f86461b38075009c096005864601d80468bf802618b84be029819603f803a23f40971918076011859a75a81268d4815a8bf864200987821e487721e8830e0fa837a07385ca0cf8095030c01601d8046016862a4b8835e048862a005805a8bf8642009802e1e4878e00686460309cb672e80ce2b98e420dfac721728a8634981a636c8091033c02e1e3a01a7a987922398c3e811402700686467e5802680b40c3030825291340c3017801a005862a9caa352913816e030ac5e08b879a75a84524d982f1030c8d208b402700686467e59e6e44b401b190801a00b87721e4858603e84122e48f4a077aa3a191841a3a7802649e89ce28d85c69798782a10804636b8d1623f8bfa733402700b87721e4930610687821e3a842005864601d8d3a90b822e00982c60688ccea538dbe10b8009025c6e601e403301d80460c08321006c62a05b80328c5816e03e8412005804636b8096063806a8e6a60a08b9ce62e9833a0b8801a73388fd025c16e159855e19180fa1049206011809603381260309191033c16e1578566025864603e841248180160118052045842a23f80c303e841219180760c280c24b3825a1d440c3346800a1289fbe7f18cae7f04097005804628d892e9e6815a0829cce7138052025865500ce2fe157864615a856601d864200c80260f283ce08b826a0d88fe100cc55a191a61a1718046030832200c82aa0b682c20b7808a10040c3157856a99a864600582122d88b6e2d582420338d120e1838a02c847a039a60a01d804606880c204d835a4644213159855a19180463438d1a73880b21b7420f7ba9ede0f19e8105cc77a01cab0d04bde9e7b383ae7c640d3aa3802d00ecbba00e40c305c80c214184ee82140c37ac84f27aa407f034812eb38863a04b805a034864619380c2062842a9ada0f601f8da6094820d066cd6235c80cd04bc0d219180c2193a2fe03e812e06682224e78246062808601a84e60844247191864e06680d28bf812e03e8222183a3f1088c53e8b7a829066cf063bc8eda3c28646030864e8bf812e18e8da636da8fa06680fe08185ba08884822eea00213ca1c5066c646834819a088832d038c5c216b8021034c64619380c28bf99f9030c0d200b87921e3824619386463c28f060988ef2158826618ea80a8fc80a6a10827208b80e203042738d48239099c6061604263034a842153425799f835d034cf0a0958646a8ea8420bf802e09180d20298da60f840d3193aa3aa108f4a03e8eae94b815aa098c2a03482a5095ea3a191864e00b878e8fc8611094c22e2358799091e84204bc12e191864e18ea3f108ac5b206d412f04b8ef23c189423c2863a17da28ea02820f083a0bd081c20686c4223117852a0d983720db9fc63819fcd081c4d20f183be860412f8d5812e0ba812e08182133c29281081cf0a04b82a619386460c2843a1288f0615d412f191864e01f820604b820f19386463c188fe065830a1288439081c12e82f41df157875d069c5160bc413b0858b2672740bf26f8279008c13a05d97e606997ee02f97ea5ec957a2559a3e5fc8022))))) (q (q (q (ReplayFast.packedGroup 6 0x11c01a67e4037006858100cc1ba12540230068651003c07e006800e018803206286ee8e38a722a08a920088046a19802701480260f0871d008c032003806200d8052038805a0084053006852601440230068036003806200c86eea7fa38e2e88b9e124802261897ce176a8fa18380fd00dc01a003806200c91f61bb40338bf801a00380621ba80fa8be806ea7f823eb1f814a12c800204980e293e8032618802217697cd003c07e3d2801a018800e0159d46752800200b8466078a52ea04879200580f68a6a30e00d8d2a0fea465015c59e16d8021003c00e01f805601a807b00690b6000406b038805a5ea40573d2801a01f8062015405b0388031003c07e006800e00b8a1201881c2028400f00b8be218d81c201e801612c841e0c5875e003810a941941601680220cd9a99016c06213a801a07080167a582fe16a809e0009d4a751a0aa2588d4e154a75a016406300683da03880620088032070806a00683da0388062008803216d808a1559a9901ac01a0f680e2018802200c85b606f807aab080c9018c01a0f6859e16a806201a808a06f85e9022c01a3ab8092394407b00bab16005406b0188eae070801aab0a506116801600b86361c2406300683da16785aa03897a9011c01a0c780da93e403f01184e1005c01a023801600f817682f4017006808a01a8e2601f808e0188bde0028bd205d8016284809272587821dc804201e80a6229a0ae066a29a08f800202597a212baca6026409705d85aa72f406b0068a1201fa45a382808e0228bde05d80621e0878e025806a01085ea3f8809d01ac78e1e08bde05d8a1202988e62359a3201a822a243857d029c00a05d8006226809e17a97ae5e397a228884ae27587fa251978a5c0979a055a3c5027c01a05d81ae035827d025c01a0228be20058a1201f8e560c7a45a2f7924e02380620028176028834a0c185ea1648b5e2c680ae96c85a5023c07e006809602380620228bde0028be205d801672587821dc8042027802216780027529d4601d823e4b8819e03daba21f28b26154409f006808e725809602281760188a1216d86e67529d4601d86263cc8101025c01a023808a2f781762848dde00f828a725877201e809616d8002751a29a08f409b1e387721e0a3a223681f2243abe6111a9161f28c620644097006808e0228bde00f828a1e080421e38772284a45a7258dde018800a2f48176005826e025845207c86b6a45408f00680620228bde00281760058a123ab83da020859e008938203ca45a377803e036808e1e08dae0c1408f006817602085e600183da1678022023985602584b208b81ca10f812e31d8b261cca915025c01a13086020a1408f006817602086d5022c01a05d806267e808e1938dde1ba8e520f6808a024c17606e85ea35a80ae06b9a99023c01a67e864e93e407b00689b2741811d018c01a2848ece03bad16941861601ead1a0ec806101ee50601e8ece03b8076185ad1682f8dda167818501ec01a3b38a12b4580ee725806201e808b020859e008407b941861603ba0bd01dc01a0788001017c01a7c883c60eb9f4aa889ed5016c01a5a0a00d014c07e0068176054404b006808e05640470069cb60eb9d45010c01a809a22a0eba13900cc09e13e402780f83ba86d401f006802600c99fa8cc80fa982801d00ccf06006817606e8e52010803291940430068e5205d81ba009a3560078d0a24e8b461ba83da16e804625c80e605882d691d8041011dd6aab6401f2db8b620078dba238807212a40330f6808216e82ad009c01a009803212d8d0633b8e5206e8176491812675a83dea61877e20f8fe2a308686097aada011849aa7f404700686ea04c83f20208f8a105863614d404316785ba25c80dd00cc01a00999fa05c8afe03e846e747818a982812675a8d7a097877e010836a0fd8472273857ab1240270068d0200792d636e99fa3f888e203ea289007cdb60078cea0c68d022d88b562db84be009402b81083c68a140270068e5218da5da00583f6039800200986ea04c85360588e6e00a402700681ba16e84b603ea9fe9b7868a2a4a3f60b5401f006831a67e80fa009801e94b845e0818db63948b6e00c81b9010c56eb12401f006831a009825e67eac3a007856e712401f0068db60c699fa03e8042009825e2d58b621a2846e7478e523678dba0078d120768872285a0c6043934e273844215e847ea7f401f0068db60c699fa03e80422d58b621a2846e747a52615e801e011404321681a9007c01a0c699fa747846e0078b6203e818a3678dba36d88720458d127388242132804202481ed011c01a285817d007cd9e2db8b56a7f9e96026801e04186c100cc01a40a8d4600c830a10e849e07480a900cc32657d4027006806a0c699fa2d58b6203e868a3678db61aba39a21c8d12090977634e401b8bf801a190805a00c812601d805e03a8026087800618a8016259870e192809500cc076006805e190805a03a8026087800605b88de259805201ea43a) (ReplayFast.packedGroup 4 0x868032011801aa478ca2023403300b8bd289a8015004c02201f800e180802602581ba06d84de123801200c85ea13f8035009c08a009402301f8021007c07e007403f00c806a0c8403716d81ae8678141007c01e00d803e1098176003a57a056403f00780221808041007c17600f80368bf80faa888126982811a94b839601c8002012801e4828a0a2368916051404b8bf803e05d8036a8884c20128025010c176003403f00d816aa88808204940378bf803600b8016018856201e800e1e487821e38052015803e0108636056929a28d82828aa8086686a81e14c8001014c03600ba2fe005805201ec0d200d406300d802e552800e8bf8016026805618d84b6018816601e409b00d802e552a2fe0058051018d3ee1e087922f38282a0984624404053016800e05986060a0a71601440378bf804618d809e018801e049954a026800e00da58e051409f8bf809d018e2fe01b804b049aa8e003805a059804a15080620c8409f0058125026c64e8bf805a000ace201b409703b860a00340931708475006c01a083408f0068201022c01a4484083006a4f901bc01a1ba4013006801101ac01a02040630068231016c01a0f640030068001015c01a72540530069479)) (q (ReplayFast.packedGroup 3 0x3858a82f401b007817600484b20098ba600884be1938b4607881ea07587ce000801a00a80920f9401b05d8012193801e078800207581ea12c80262e98b461f380fa00884be0c882aa0af801a0a482de019a39a23b9f45009c022007817600484be193803e01b4023007817600484be193800e00b856201d81d6044811600e80fe16ea0bd006c01e05d801212c84be0c882be006804e053401b007817600484be12c83220aa82be0a5814d004c00e00486060084013003802201f8602009801201685ba03f8012008807e0038602009806a025801e031800a0fb84fe08b8006) (ReplayFast.packedGroup 2 0x484b2006800200baa220054003006801e05d801212c864e003a26e0f58a0e078a44a000800600882920179ea5001c01a05d8012193800e89b8a0e007858a12c817a23f83d691281ea00184be002a0be0c28026072821a7cc95660fb824d009dea67a68cb67a4402305d805a16d864e))) (ReplayFast.packedGroup 1 0x8bf8176003a3c20078176)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z570:=zu 11 0 [10,15,3] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z583:=zu 11 0 [15,3,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z900:=zu 17 0 [21,25,1] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1378:=zu 26 0 [30,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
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
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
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
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1666:=zu 31 1 [29,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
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
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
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
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2073:=zl 39 0 [38,37,47,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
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
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2451:=zu 47 0 [45,63,15] (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2743:=zu 53 0 [52,61,21] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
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
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2966:=zu 57 0 [49,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3191:=zu 61 1 [60,57,29] (by decide)
  have Z3193:=zu 61 1 [60,53,29] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3198:=zu 61 1 [63,53,45] (by decide)
  have Z3199:=zu 61 1 [63,53,29] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3203:=zu 61 1 [57,45,29] (by decide)
  have Z3204:=zu 61 1 [53,45,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3216:=zu 62 0 [63,58,54] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3248:=zu 62 1 [60,58,54] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3290:=zl 63 0 [61,59,55,47,31] (by decide)
  have Z3291:=zu 63 1 [62,61,59] (by decide)
  have Z3293:=zu 63 1 [62,61,47] (by decide)
  have Z3294:=zu 63 1 [62,61,31] (by decide)
  have Z3295:=zu 63 1 [62,59,55] (by decide)
  have Z3296:=zu 63 1 [62,59,47] (by decide)
  have Z3297:=zu 63 1 [62,59,31] (by decide)
  have Z3298:=zu 63 1 [62,55,47] (by decide)
  have Z3299:=zu 63 1 [62,55,31] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3301:=zu 63 1 [61,59,55] (by decide)
  have Z3302:=zu 63 1 [61,59,47] (by decide)
  have Z3303:=zu 63 1 [61,59,31] (by decide)
  have Z3304:=zu 63 1 [61,55,47] (by decide)
  have Z3305:=zu 63 1 [61,55,31] (by decide)
  have Z3306:=zu 63 1 [61,47,31] (by decide)
  have Z3307:=zu 63 1 [59,55,47] (by decide)
  have Z3308:=zu 63 1 [59,55,31] (by decide)
  have Z3309:=zu 63 1 [59,47,31] (by decide)
  have Z3310:=zu 63 1 [55,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3390:=zb 6 5 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3455:=zb 13 3 (by decide)
  have Z3456:=zb 13 4 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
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
  have Z3527:=zb 21 0 (by decide)
  have Z3530:=zb 21 2 (by decide)
  have Z3531:=zb 21 3 (by decide)
  have Z3533:=zb 21 4 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3550:=zb 23 4 (by decide)
  have Z3563:=zb 25 0 (by decide)
  have Z3564:=zb 25 1 (by decide)
  have Z3566:=zb 25 2 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3570:=zb 25 5 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3579:=zb 26 5 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  intro h16 h22 h70 h78 h84 h86 h92 h96 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u91 := (R u124 (R u96 (R u92 (zu 27 1 [26,31,59] (by decide)) 92) 96) 124)
  have u90 := (R u124 (R u96 (R u92 (zu 27 1 [25,31,59] (by decide)) 92) 96) 124)
  have u76 := (R u124 (R u96 (R u92 (zu 27 1 [31,11,59] (by decide)) 92) 96) 124)
  have u32 := (R u96 (m.sepC 31 (by decide)) 96)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s33019 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 28 2 (by decide)),(zp false [17,29,53] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z1161,(zp true [55,61] [32] 0 1 (by decide)),Z1161,Z1161⟩,⟨Z2059,(R (zp true [13,35,47] [] 0 0 (by decide)) u78 78),Z2059,Z2059⟩,⟨Z2790,(zp true [38,41,61] [] 0 0 (by decide)),Z2790,Z2790⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(m.conC 3 (by decide)),(zp false [20,29,30] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨Z1326,(R (zp true [7,25,61] [] 0 0 (by decide)) u90 90),Z1326,Z1326⟩,⟨(R u43 Z2225 43),(zp true [14,38,62] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2885,(zp false [20,63] [40] 1 0 (by decide)),Z2885,Z2885⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [11,62] [32] 0 1 (by decide)) u76 76),(zp false [29,30,54] [] 0 0 (by decide)),bk65.2.2.2.1.2.1⟩,⟨(R u96 Z1600 96),(R (R (zp true [11,22,26] [] 0 0 (by decide)) u76 76) u91 91),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨bk109.2.1.2.2.2.2,(R (zp true [22,26,28] [] 0 0 (by decide)) u91 91),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3171,(zp false [3,29,63] [] 0 0 (by decide)),Z3171,Z3171⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [22,47] [16] 1 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1879,(R (R (zp true [13,14,25] [] 0 0 (by decide)) u78 78) u90 90),Z1879,Z1879⟩,⟨bk49.2.1.2.1.2.1,(R (zp true [26,28,61] [] 0 0 (by decide)) u91 91),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨(R u124 Z3307 124),(zp false [9,24,39] [] 0 0 (by decide)),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 35 3 (by decide)),(zp false [17,54,63] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨Z1184,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z1184,Z1184⟩,⟨Z2079,(R (zp true [13,41,55] [] 0 0 (by decide)) u78 78),Z2079,Z2079⟩,⟨Z2820,(zp true [47,61,62] [] 0 0 (by decide)),Z2820,Z2820⟩⟩,⟨⟨Z310,(zb 61 3 (by decide)),(zp false [20,53,57] [] 0 0 (by decide)),Z310⟩,⟨Z1487,(zp true [7,38,61] [] 0 0 (by decide)),Z1487,Z1487⟩,⟨Z2242,(R (zp true [19,22,47] [] 0 0 (by decide)) u84 84),Z2242,Z2242⟩,⟨Z2956,(zp false [29,54] [40] 1 0 (by decide)),Z2956,Z2956⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [13,41] [16] 0 0 (by decide)) u78 78),(zp false [29,53,57] [] 0 0 (by decide)),bk43.1.1.1.1.1⟩,⟨(R u96 (R u92 Z1662 92) 96),(R (R (zp true [11,25,47] [] 0 0 (by decide)) u76 76) u90 90),(R u96 (R u92 Z1662 92) 96),(R u96 (R u92 Z1662 92) 96)⟩,⟨(R u16 Z2455 16),(zp true [22,37,47] [] 0 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3202,(zp false [6,20,53] [] 0 0 (by decide)),Z3202,Z3202⟩⟩,⟨⟨(R Z985 u84 84),(R (zp true [25,62] [16] 1 0 (by decide)) u90 90),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1939,(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u84 84),Z1939,Z1939⟩,⟨(R Z2650 u60 60),(R (zp true [26,55,61] [] 0 0 (by decide)) u91 91),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3388,(zp false [9,39,63] [] 0 0 (by decide)),Z3388,Z3388⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 41 3 (by decide)),(zp false [18,24,54] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨Z1200,(R (zp true [7,14,25] [] 0 0 (by decide)) u90 90),Z1200,Z1200⟩,⟨Z2095,(R (zp true [14,19,61] [] 0 0 (by decide)) u84 84),Z2095,Z2095⟩,⟨Z2840,(zp false [17,23] [40] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨Z341,(zp true [7,22] [32] 0 1 (by decide)),(zp false [23,29,57] [] 0 0 (by decide)),Z341⟩,⟨Z1513,(R (R (zp true [11,13,37] [] 0 0 (by decide)) u76 76) u78 78),Z1513,Z1513⟩,⟨bk45.1.2.2.1.1,(R (zp true [19,28,55] [] 0 0 (by decide)) u84 84),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨(R u124 bk107.2.2.2.2.1.1 124),(zp false [3,17,30] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.1 124),(R u124 bk107.2.2.2.2.1.1 124)⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [14,25] [32] 0 1 (by decide)) u90 90),(zp false [39,54,63] [] 0 0 (by decide)),bk109.1.1.1.1.1⟩,⟨Z1769,(R (zp true [11,28,41] [] 0 0 (by decide)) u76 76),Z1769,Z1769⟩,⟨bk113.1.1.2.1.2.2,(zp true [22,55,62] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3237,(zp false [9,17,23] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨Z1068,(zp true [28,37] [32] 0 1 (by decide)),Z1068,Z1068⟩,⟨(R u70 Z1985 70),(R (zp true [13,22,61] [] 0 0 (by decide)) u78 78),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨bk49.2.2.1.2.1,(zp true [28,41,62] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,⟨Z3489,(zp false [17,20,23] [] 0 0 (by decide)),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z162,(zb 47 2 (by decide)),(zp false [18,51,54] [] 0 0 (by decide)),Z162⟩,⟨(R (R Z1250 u84 84) u86 86),(R (zp true [7,19,61] [] 0 0 (by decide)) u84 84),(R (R Z1250 u84 84) u86 86),(R (R Z1250 u84 84) u86 86)⟩,⟨Z2177,(zp true [14,28,37] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨Z2857,(zp false [18,23] [46] 0 1 (by decide)),Z2857,Z2857⟩⟩,⟨⟨(R u16 Z370 16),(R (R (zp true [11,25] [32] 0 1 (by decide)) u76 76) u90 90),(zp false [24,29,51] [] 0 0 (by decide)),(R u16 Z370 16)⟩,⟨(R u22 Z1539 22),(R (zp true [11,14,47] [] 0 0 (by decide)) u76 76),(R u22 Z1539 22),(R u22 Z1539 22)⟩,⟨bk109.1.2.1.2.1,(R (zp true [19,38,55] [] 0 0 (by decide)) u84 84),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3105,(zp false [3,20,29] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨(R u16 Z778 16),(R (R (zp true [19,26] [16] 1 0 (by decide)) u84 84) u91 91),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1833,(R (zp true [11,38,47] [] 0 0 (by decide)) u76 76),Z1833,Z1833⟩,⟨bk49.1.2.2.1.2.2,(R (zp true [25,37,55] [] 0 0 (by decide)) u90 90),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨(R (R Z3290 u32 32) u60 60),(zp false [9,20,29] [] 0 0 (by decide)),(R (R Z3290 u32 32) u60 60),(R (R Z3290 u32 32) u60 60)⟩⟩,⟨⟨(R u22 Z1110 22),(zp true [37,41] [16] 1 0 (by decide)),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z2041,(R (R (zp true [13,26,41] [] 0 0 (by decide)) u78 78) u91 91),Z2041,Z2041⟩,⟨(R u22 Z2754 22),(zp true [35,47,62] [] 0 0 (by decide)),(R u22 Z2754 22),(R u22 Z2754 22)⟩,⟨Z3540,(zp false [17,23,51] [] 0 0 (by decide)),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 30 3 (by decide)),(zp false [17,30,53] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z1167,(R (zp true [7,11,14] [] 0 0 (by decide)) u76 76),Z1167,Z1167⟩,⟨Z2064,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),Z2064,Z2064⟩,⟨Z2797,(zp true [38,47,62] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨(R u70 Z277 70),(zb 55 3 (by decide)),(zp false [20,29,53] [] 0 0 (by decide)),(R u70 Z277 70)⟩,⟨(R Z1333 u28 28),(R (zp true [7,26,62] [] 0 0 (by decide)) u91 91),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨bk107.2.1.1.1.1,(zp true [14,41,62] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z2890,(zp false [23,33] [40] 1 0 (by decide)),Z2890,Z2890⟩⟩,⟨⟨Z471,(R (R (zp true [13,19] [32] 0 1 (by decide)) u78 78) u84 84),(zp false [29,33,53] [] 0 0 (by decide)),Z471⟩,⟨(R u96 Z1607 96),(R (zp true [11,22,38] [] 0 0 (by decide)) u76 76),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨bk109.2.1.2.1.2,(R (zp true [22,26,62] [] 0 0 (by decide)) u91 91),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨Z3181,(zp false [3,51,54] [] 0 0 (by decide)),Z3181,Z3181⟩⟩,⟨⟨Z907,(zp true [22,61] [32] 0 1 (by decide)),Z907,Z907⟩,⟨Z1885,(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),Z1885,Z1885⟩,⟨bk113.2.1.2.1.2.2,(R (zp true [26,37,41] [] 0 0 (by decide)) u91 91),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3318,(zp false [9,29,51] [] 0 0 (by decide)),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 37 3 (by decide)),(zp false [18,20,29] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z1188,(R (R (zp true [7,13,26] [] 0 0 (by decide)) u78 78) u91 91),Z1188,Z1188⟩,⟨Z2083,(R (zp true [13,47,61] [] 0 0 (by decide)) u78 78),Z2083,Z2083⟩,⟨Z2827,(zp false [3,18] [46] 0 1 (by decide)),Z2827,Z2827⟩⟩,⟨⟨Z321,(m.conC 6 (by decide)),(zp false [23,24,30] [] 0 0 (by decide)),Z321⟩,⟨Z1491,(zp true [7,47,61] [] 0 0 (by decide)),Z1491,Z1491⟩,⟨bk43.2.1.2.2.2.1,(R (R (R (zp true [19,25,26] [] 0 0 (by decide)) u84 84) u90 90) u91 91),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z2971,(zp false [57,63] [40] 1 0 (by decide)),Z2971,Z2971⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [13,47] [16] 1 0 (by decide)) u78 78),(zp false [30,33,54] [] 0 0 (by decide)),bk107.1.1.1.2.1.2⟩,⟨(R u96 (R Z1675 u80 80) 96),(R (R (zp true [11,26,28] [] 0 0 (by decide)) u76 76) u91 91),(R u96 (R Z1675 u80 80) 96),(R u96 (R Z1675 u80 80) 96)⟩,⟨(R Z2484 u80 80),(zp true [22,38,47] [] 0 0 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3206,(zp false [6,29,33] [] 0 0 (by decide)),Z3206,Z3206⟩⟩,⟨⟨Z992,(R (zp true [26,38] [32] 0 1 (by decide)) u91 91),Z992,Z992⟩,⟨(R Z1965 u6 6),(R (R (zp true [13,19,55] [] 0 0 (by decide)) u78 78) u84 84),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R Z2654 u60 60),(zp true [28,35,55] [] 0 0 (by decide)),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3433,(zp false [9,57,63] [] 0 0 (by decide)),Z3433,Z3433⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 42 1 (by decide)),(zp false [18,29,33] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z1207,(zp true [7,14,37] [] 0 0 (by decide)),Z1207,Z1207⟩,⟨Z2100,(R (R (zp true [14,25,26] [] 0 0 (by decide)) u90 90) u91 91),Z2100,Z2100⟩,⟨Z2845,(zp false [17,24] [40] 1 0 (by decide)),Z2845,Z2845⟩⟩,⟨⟨Z347,(zp true [7,37] [32] 0 1 (by decide)),(zp false [23,30,53] [] 0 0 (by decide)),Z347⟩,⟨Z1517,(R (R (zp true [11,13,55] [] 0 0 (by decide)) u76 76) u78 78),Z1517,Z1517⟩,⟨bk45.2.1.1.2.2.2,(R (zp true [19,35,38] [] 0 0 (by decide)) u84 84),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨bk107.2.2.2.2.2.2,(zp false [3,17,54] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u16 Z683 16),(zp true [14,35] [32] 0 1 (by decide)),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1778,(R (zp true [11,28,62] [] 0 0 (by decide)) u76 76),Z1778,Z1778⟩,⟨bk113.1.2.1.1.1,(R (zp true [25,28,35] [] 0 0 (by decide)) u90 90),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3248,(zp false [9,17,39] [] 0 0 (by decide)),Z3248,Z3248⟩⟩,⟨⟨(R Z1090 u86 86),(zp true [28,55] [16] 1 0 (by decide)),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨(R u70 Z1989 70),(R (R (zp true [13,25,35] [] 0 0 (by decide)) u78 78) u90 90),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨bk113.2.2.1.1.1,(zp true [35,37,38] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,⟨Z3498,(zp false [17,20,33] [] 0 0 (by decide)),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z180,(zb 48 1 (by decide)),(zp false [20,23,30] [] 0 0 (by decide)),Z180⟩,⟨(R (R Z1302 u90 90) u91 91),(zp true [7,22,28] [] 0 0 (by decide)),(R (R Z1302 u90 90) u91 91),(R (R Z1302 u90 90) u91 91)⟩,⟨Z2201,(zp true [14,28,61] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨Z2864,(zp false [20,23] [40] 1 0 (by decide)),Z2864,Z2864⟩⟩,⟨⟨(R u70 Z380 70),(R (zp true [11,28] [32] 0 1 (by decide)) u76 76),(zp false [24,29,63] [] 0 0 (by decide)),(R u70 Z380 70)⟩,⟨Z1583,(R (R (zp true [11,19,22] [] 0 0 (by decide)) u76 76) u84 84),Z1583,Z1583⟩,⟨Z2329,(R (zp true [19,41,61] [] 0 0 (by decide)) u84 84),Z2329,Z2329⟩,⟨bk109.2.2.2.1.2.2,(zp false [3,23,30] [] 0 0 (by decide)),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩,⟨⟨(R u16 Z784 16),(R (zp true [19,47] [16] 1 0 (by decide)) u84 84),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1850,(R (zp true [11,41,47] [] 0 0 (by decide)) u76 76),Z1850,Z1850⟩,⟨bk49.1.2.1.1.2.2,(R (zp true [25,38,61] [] 0 0 (by decide)) u90 90),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨(R u124 Z3295 124),(zp false [9,20,57] [] 0 0 (by decide)),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z1148,(zp true [37,62] [32] 0 1 (by decide)),Z1148,Z1148⟩,⟨Z2047,(R (R (zp true [13,26,62] [] 0 0 (by decide)) u78 78) u91 91),Z2047,Z2047⟩,⟨Z2768,(zp true [37,38,55] [] 0 0 (by decide)),Z2768,Z2768⟩,⟨Z3563,(zp false [17,23,63] [] 0 0 (by decide)),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 33 1 (by decide)),(zp false [17,39,57] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z1176,(R (R (zp true [7,11,26] [] 0 0 (by decide)) u76 76) u91 91),Z1176,Z1176⟩,⟨Z2068,(R (zp true [13,37,61] [] 0 0 (by decide)) u78 78),Z2068,Z2068⟩,⟨Z2810,(zp true [41,47,55] [] 0 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),(m.conC 2 (by decide)),(zp false [20,30,39] [] 0 0 (by decide)),(R (R u70 Z296 70) u86 86)⟩,⟨(R Z1382 u28 28),(zp true [7,35,41] [] 0 0 (by decide)),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk107.1.2.2.1.1,(zp true [14,55,61] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk49.2.2.2.1.1,(zp false [23,57] [40] 1 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z484,(R (R (zp true [13,25] [32] 0 1 (by decide)) u78 78) u90 90),(zp false [29,39,53] [] 0 0 (by decide)),Z484⟩,⟨Z1614,(R (zp true [11,22,61] [] 0 0 (by decide)) u76 76),Z1614,Z1614⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp true [22,28,47] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3186,(zp false [6,17,23] [] 0 0 (by decide)),Z3186,Z3186⟩⟩,⟨⟨(R (R Z933 u84 84) u90 90),(R (zp true [25,28] [32] 0 1 (by decide)) u90 90),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨Z1889,(R (zp true [13,14,55] [] 0 0 (by decide)) u78 78),Z1889,Z1889⟩,⟨bk113.2.1.1.2.2.1,(R (zp true [26,38,55] [] 0 0 (by decide)) u91 91),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,⟨Z3339,(zp false [9,29,63] [] 0 0 (by decide)),Z3339,Z3339⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 38 1 (by decide)),(zp false [18,23,29] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z1192,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Z1192,Z1192⟩,⟨Z2087,(R (zp true [13,61,62] [] 0 0 (by decide)) u78 78),Z2087,Z2087⟩,⟨Z2832,(zp false [3,51] [40] 1 0 (by decide)),Z2832,Z2832⟩⟩,⟨⟨Z330,(zb 62 4 (by decide)),(zp false [23,24,57] [] 0 0 (by decide)),Z330⟩,⟨Z1498,(zp true [7,61,62] [] 0 0 (by decide)),Z1498,Z1498⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp true [19,25,55] [] 0 0 (by decide)) u84 84) u90 90),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z2978,(zp false [3,9,24] [] 0 0 (by decide)),Z2978,Z2978⟩⟩,⟨⟨(R u16 Z583 16),(R (zp true [13,55] [32] 0 1 (by decide)) u78 78),(zp false [30,39,63] [] 0 0 (by decide)),(R u16 Z583 16)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp true [11,26,41] [] 0 0 (by decide)) u76 76) u91 91),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.1.2.1.2.1,(zp true [22,41,47] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3210,(zp false [6,29,54] [] 0 0 (by decide)),Z3210,Z3210⟩⟩,⟨⟨Z999,(R (zp true [26,47] [32] 0 1 (by decide)) u91 91),Z999,Z999⟩,⟨Z1972,(R (R (zp true [13,22,26] [] 0 0 (by decide)) u78 78) u91 91),Z1972,Z1972⟩,⟨(R u124 Z2665 124),(zp true [28,37,47] [] 0 0 (by decide)),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3451,(zp false [17,18,29] [] 0 0 (by decide)),Z3451,Z3451⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 44 0 (by decide)),(zp false [18,29,54] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨(R u22 Z1214 22),(zp true [7,14,62] [] 0 0 (by decide)),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp true [14,25,47] [] 0 0 (by decide)) u90 90),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨Z2849,(zp false [17,29] [46] 0 1 (by decide)),Z2849,Z2849⟩⟩,⟨⟨Z352,(R (R (zp true [11,13] [32] 0 1 (by decide)) u76 76) u78 78),(zp false [23,33,39] [] 0 0 (by decide)),Z352⟩,⟨Z1525,(R (zp true [11,14,22] [] 0 0 (by decide)) u76 76),Z1525,Z1525⟩,⟨bk109.1.2.2.2.1,(R (zp true [19,35,61] [] 0 0 (by decide)) u84 84),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R u124 Z3089 124),(zp false [3,18,23] [] 0 0 (by decide)),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u16 Z732 16),(zp true [14,47] [32] 0 1 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1782,(R (zp true [11,35,61] [] 0 0 (by decide)) u76 76),Z1782,Z1782⟩,⟨bk113.1.2.1.1.2.1,(R (zp true [25,28,61] [] 0 0 (by decide)) u90 90),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3261,(zp false [9,17,57] [] 0 0 (by decide)),Z3261,Z3261⟩⟩,⟨⟨(R u22 Z1096 22),(zp true [28,62] [32] 0 1 (by decide)),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2015,(R (R (zp true [13,25,47] [] 0 0 (by decide)) u78 78) u90 90),Z2015,Z2015⟩,⟨bk113.2.1.2.2.2.2,(zp true [35,38,47] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,⟨Z3505,(zp false [17,20,54] [] 0 0 (by decide)),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(zb 51 2 (by decide)),(zp false [20,23,53] [] 0 0 (by decide)),(R (R Z191 u76 76) u84 84)⟩,⟨Z1312,(zp true [7,22,47] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨Z2205,(zp true [14,35,62] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨Z2870,(zp false [20,29] [46] 0 1 (by decide)),Z2870,Z2870⟩⟩,⟨⟨(R u70 Z391 70),(R (zp true [11,41] [16] 1 0 (by decide)) u76 76),(zp false [24,30,63] [] 0 0 (by decide)),(R u70 Z391 70)⟩,⟨Z1587,(R (R (zp true [11,19,35] [] 0 0 (by decide)) u76 76) u84 84),Z1587,Z1587⟩,⟨bk45.2.1.2.2.2.2,(R (zp true [19,55,61] [] 0 0 (by decide)) u84 84),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨bk109.2.2.2.2.2.2,(zp false [3,24,29] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R u16 Z792 16),(R (zp true [19,61] [32] 0 1 (by decide)) u84 84),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1858,(R (zp true [11,47,55] [] 0 0 (by decide)) u76 76),Z1858,Z1858⟩,⟨bk113.1.2.1.2.2.1,(R (zp true [25,41,62] [] 0 0 (by decide)) u90 90),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨(R u96 Z3299 96),(zp false [9,23,30] [] 0 0 (by decide)),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨Z1152,(zp true [41,47] [16] 1 0 (by decide)),Z1152,Z1152⟩,⟨Z2051,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z2051,Z2051⟩,⟨Z2777,(zp true [37,41,62] [] 0 0 (by decide)),Z2777,Z2777⟩,⟨Z3570,(zp false [17,24,39] [] 0 0 (by decide)),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 33 5 (by decide)),(zp false [17,51,63] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z1180,(R (zp true [7,11,47] [] 0 0 (by decide)) u76 76),Z1180,Z1180⟩,⟨Z2074,(R (zp true [13,38,55] [] 0 0 (by decide)) u78 78),Z2074,Z2074⟩,⟨Z2816,(zp true [41,55,62] [] 0 0 (by decide)),Z2816,Z2816⟩⟩,⟨⟨Z300,(zb 61 0 (by decide)),(zp false [20,33,63] [] 0 0 (by decide)),Z300⟩,⟨Z1467,(zp true [7,35,62] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk107.1.2.1.2.2.2,(R (R (zp true [19,22,26] [] 0 0 (by decide)) u84 84) u91 91),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk113.2.2.2.2.1.2,(zp false [29,53] [40] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),(zp false [29,51,54] [] 0 0 (by decide)),(R (R Z509 u76 76) u90 90)⟩,⟨(R u96 Z1655 96),(R (R (zp true [11,25,35] [] 0 0 (by decide)) u76 76) u90 90),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp true [22,35,61] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3195,(zp false [6,18,29] [] 0 0 (by decide)),Z3195,Z3195⟩⟩,⟨⟨Z959,(R (zp true [25,47] [16] 1 0 (by decide)) u90 90),Z959,Z959⟩,⟨bk109.1.1.2.1.1,(R (R (R (zp true [13,19,25] [] 0 0 (by decide)) u78 78) u84 84) u90 90),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2626,(R (zp true [26,41,62] [] 0 0 (by decide)) u91 91),Z2626,Z2626⟩,⟨Z3359,(zp false [9,30,57] [] 0 0 (by decide)),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 39 5 (by decide)),(zp false [18,23,54] [] 0 0 (by decide)),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z1196,(R (zp true [7,13,61] [] 0 0 (by decide)) u78 78),Z1196,Z1196⟩,⟨Z2091,(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),Z2091,Z2091⟩,⟨Z2836,(zp false [9,23] [40] 1 0 (by decide)),Z2836,Z2836⟩⟩,⟨⟨Z334,(R (zp true [7,11] [32] 0 1 (by decide)) u76 76),(zp false [23,29,39] [] 0 0 (by decide)),Z334⟩,⟨Z1506,(R (R (R (zp true [11,13,25] [] 0 0 (by decide)) u76 76) u78 78) u90 90),Z1506,Z1506⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(R (R (zp true [19,26,35] [] 0 0 (by decide)) u84 84) u91 91),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩,⟨Z2989,(zp false [3,17,20] [] 0 0 (by decide)),Z2989,Z2989⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),(zp false [30,53,63] [] 0 0 (by decide)),bk45.1.1.1.1.2.1⟩,⟨Z1754,(R (R (zp true [11,26,62] [] 0 0 (by decide)) u76 76) u91 91),Z1754,Z1754⟩,⟨bk113.1.1.1.2.2.1,(zp true [22,47,55] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3232,(zp false [6,53,54] [] 0 0 (by decide)),Z3232,Z3232⟩⟩,⟨⟨Z1008,(R (zp true [26,62] [16] 1 0 (by decide)) u91 91),Z1008,Z1008⟩,⟨(R u70 Z1979 70),(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R Z2677 u84 84),(zp true [28,38,55] [] 0 0 (by decide)),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3458,(zp false [17,18,53] [] 0 0 (by decide)),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z158,(zb 44 5 (by decide)),(zp false [18,30,57] [] 0 0 (by decide)),Z158⟩,⟨(R u96 Z1235 96),(R (zp true [7,19,37] [] 0 0 (by decide)) u84 84),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp true [14,26,37] [] 0 0 (by decide)) u91 91),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2853,(zp false [17,53] [46] 0 1 (by decide)),Z2853,Z2853⟩⟩,⟨⟨Z360,(R (R (zp true [11,19] [32] 0 1 (by decide)) u76 76) u84 84),(zp false [23,53,57] [] 0 0 (by decide)),Z360⟩,⟨Z1529,(R (zp true [11,14,35] [] 0 0 (by decide)) u76 76),Z1529,Z1529⟩,⟨bk109.2.1.1.1.2,(R (zp true [19,37,55] [] 0 0 (by decide)) u84 84),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨(R u124 (R u92 Z3094 92) 124),(zp false [3,18,51] [] 0 0 (by decide)),(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨(R Z773 u80 80),(zp true [14,62] [32] 0 1 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [11,37,55] [] 0 0 (by decide)) u76 76),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.1.2.1.2.2.2,(R (zp true [25,35,55] [] 0 0 (by decide)) u90 90),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3266,(zp false [9,18,57] [] 0 0 (by decide)),Z3266,Z3266⟩⟩,⟨⟨(R u22 Z1102 22),(zp true [35,55] [32] 0 1 (by decide)),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2021,(R (R (zp true [13,26,28] [] 0 0 (by decide)) u78 78) u91 91),Z2021,Z2021⟩,⟨(R u22 Z2743 22),(zp true [35,41,61] [] 0 0 (by decide)),(R u22 Z2743 22),(R u22 Z2743 22)⟩,⟨Z3527,(zp false [17,23,29] [] 0 0 (by decide)),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(zb 53 1 (by decide)),(zp false [20,24,29] [] 0 0 (by decide)),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨Z1316,(R (zp true [7,25,35] [] 0 0 (by decide)) u90 90),Z1316,Z1316⟩,⟨bk43.1.2.2.1.2.1,(zp true [14,37,62] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z2878,(zp false [20,51] [40] 1 0 (by decide)),Z2878,Z2878⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [11,55] [16] 1 0 (by decide)) u76 76),(zp false [24,53,63] [] 0 0 (by decide)),bk1.2.2.2.2.1.2⟩,⟨Z1591,(R (R (zp true [11,19,55] [] 0 0 (by decide)) u76 76) u84 84),Z1591,Z1591⟩,⟨bk45.2.1.2.1.2.1,(R (zp true [22,25,28] [] 0 0 (by decide)) u90 90),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨bk109.2.2.1.2.1,(zp false [3,29,51] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [22,28] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1866,(R (zp true [11,55,62] [] 0 0 (by decide)) u76 76),Z1866,Z1866⟩,⟨bk113.2.1.1.1.1,(R (zp true [25,55,61] [] 0 0 (by decide)) u90 90),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨(R u124 (R u96 Z3303 96) 124),(zp false [9,23,57] [] 0 0 (by decide)),(R u124 (R u96 Z3303 96) 124),(R u124 (R u96 Z3303 96) 124)⟩⟩,⟨⟨Z1156,(zp true [47,55] [16] 1 0 (by decide)),Z1156,Z1156⟩,⟨Z2055,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z2055,Z2055⟩,⟨(R Z2784 u86 86),(zp true [37,55,62] [] 0 0 (by decide)),(R Z2784 u86 86),(R Z2784 u86 86)⟩,⟨Z3578,(zp false [17,29,30] [] 0 0 (by decide)),Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 28 3 (by decide)),(zp false [17,29,54] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z1163,(zp true [55,62] [32] 0 1 (by decide)),Z1163,Z1163⟩,⟨Z2060,(R (zp true [13,35,55] [] 0 0 (by decide)) u78 78),Z2060,Z2060⟩,⟨Z2793,(zp true [38,41,62] [] 0 0 (by decide)),Z2793,Z2793⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 54 5 (by decide)),(zp false [20,29,33] [] 0 0 (by decide)),bk65.2.2.2.1.1⟩,⟨Z1327,(R (zp true [7,26,47] [] 0 0 (by decide)) u91 91),Z1327,Z1327⟩,⟨bk107.1.2.2.2.2.1,(zp true [14,41,47] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z2886,(zp false [20,63] [46] 0 1 (by decide)),Z2886,Z2886⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),(zp false [29,30,63] [] 0 0 (by decide)),bk65.2.2.2.2.1.1⟩,⟨(R u96 Z1601 96),(R (zp true [11,22,28] [] 0 0 (by decide)) u76 76),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨bk109.2.2.1.1.2,(R (zp true [22,26,41] [] 0 0 (by decide)) u91 91),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩,⟨Z3176,(zp false [3,30,33] [] 0 0 (by decide)),Z3176,Z3176⟩⟩,⟨⟨Z883,(zp true [22,47] [32] 0 1 (by decide)),Z883,Z883⟩,⟨Z1882,(R (R (zp true [13,14,26] [] 0 0 (by decide)) u78 78) u91 91),Z1882,Z1882⟩,⟨bk49.2.1.1.2.2.2,(R (zp true [26,35,47] [] 0 0 (by decide)) u91 91),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨(R u124 (R u96 Z3308 96) 124),(zp false [9,24,57] [] 0 0 (by decide)),(R u124 (R u96 Z3308 96) 124),(R u124 (R u96 Z3308 96) 124)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 37 0 (by decide)),(zp false [17,57,63] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z1185,(R (R (zp true [7,13,19] [] 0 0 (by decide)) u78 78) u84 84),Z1185,Z1185⟩,⟨Z2080,(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),Z2080,Z2080⟩,⟨Z2821,(zp true [55,61,62] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨Z315,(zb 61 4 (by decide)),(zp false [20,53,63] [] 0 0 (by decide)),Z315⟩,⟨Z1488,(zp true [7,38,62] [] 0 0 (by decide)),Z1488,Z1488⟩,⟨bk43.2.1.2.1.2.2,(R (zp true [19,22,55] [] 0 0 (by decide)) u84 84),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z2965,(zp false [29,63] [40] 1 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(zp false [29,53,63] [] 0 0 (by decide)),bk43.1.1.1.1.2.2⟩,⟨(R u96 (R u92 Z1664 92) 96),(R (R (zp true [11,25,55] [] 0 0 (by decide)) u76 76) u90 90),(R u96 (R u92 Z1664 92) 96),(R u96 (R u92 Z1664 92) 96)⟩,⟨Z2456,(zp true [22,37,55] [] 0 0 (by decide)),Z2456,Z2456⟩,⟨Z3203,(zp false [6,23,29] [] 0 0 (by decide)),Z3203,Z3203⟩⟩,⟨⟨(R (R Z986 u84 84) u91 91),(R (zp true [26,28] [16] 1 0 (by decide)) u91 91),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1943,(R (R (zp true [13,19,38] [] 0 0 (by decide)) u78 78) u84 84),Z1943,Z1943⟩,⟨Z2651,(zp true [28,35,38] [] 0 0 (by decide)),Z2651,Z2651⟩,⟨Z3390,(zp false [9,53,54] [] 0 0 (by decide)),Z3390,Z3390⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 41 4 (by decide)),(zp false [18,24,57] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨(R u22 Z1202 22),(R (zp true [7,14,26] [] 0 0 (by decide)) u91 91),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨Z2096,(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84),Z2096,Z2096⟩,⟨Z2841,(zp false [17,23] [40] 1 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨Z343,(R (zp true [7,25] [16] 1 0 (by decide)) u90 90),(zp false [23,29,63] [] 0 0 (by decide)),Z343⟩,⟨Z1514,(R (R (zp true [11,13,38] [] 0 0 (by decide)) u76 76) u78 78),Z1514,Z1514⟩,⟨bk45.1.2.2.1.2.1,(R (zp true [19,28,61] [] 0 0 (by decide)) u84 84),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨(R u124 bk107.2.2.2.2.1.2 124),(zp false [3,17,39] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.2 124),(R u124 bk107.2.2.2.2.1.2 124)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [14,26] [16] 1 0 (by decide)) u91 91),(zp false [53,54,63] [] 0 0 (by decide)),bk109.1.1.1.2.2.2⟩,⟨Z1771,(R (zp true [11,28,47] [] 0 0 (by decide)) u76 76),Z1771,Z1771⟩,⟨bk113.1.1.2.2.1,(zp true [22,61,62] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3239,(zp false [9,17,24] [] 0 0 (by decide)),Z3239,Z3239⟩⟩,⟨⟨Z1083,(zp true [28,41] [32] 0 1 (by decide)),Z1083,Z1083⟩,⟨Z1986,(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),Z1986,Z1986⟩,⟨bk113.2.2.1.2.1,(zp true [28,47,55] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,⟨Z3493,(zp false [17,20,24] [] 0 0 (by decide)),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z163,(zb 47 3 (by decide)),(zp false [18,53,54] [] 0 0 (by decide)),Z163⟩,⟨Z1255,(R (zp true [7,19,62] [] 0 0 (by decide)) u84 84),Z1255,Z1255⟩,⟨Z2178,(zp true [14,28,41] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨Z2858,(zp false [18,29] [40] 1 0 (by decide)),Z2858,Z2858⟩⟩,⟨⟨(R u16 Z371 16),(R (R (zp true [11,26] [16] 1 0 (by decide)) u76 76) u91 91),(zp false [24,29,53] [] 0 0 (by decide)),(R u16 Z371 16)⟩,⟨(R u96 Z1549 96),(R (zp true [11,14,55] [] 0 0 (by decide)) u76 76),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨bk109.1.2.1.1.2,(R (zp true [19,38,62] [] 0 0 (by decide)) u84 84),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨bk45.2.2.2.2.1.1,(zp false [3,20,30] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z779 16),(R (zp true [19,28] [16] 1 0 (by decide)) u84 84),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1837,(R (zp true [11,38,55] [] 0 0 (by decide)) u76 76),Z1837,Z1837⟩,⟨bk49.1.2.2.1.2.1,(R (zp true [25,37,61] [] 0 0 (by decide)) u90 90),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨(R u124 Z3291 124),(zp false [9,20,30] [] 0 0 (by decide)),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u22 Z1113 22),(zp true [37,41] [32] 0 1 (by decide)),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z2043,(R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u91 91),Z2043,Z2043⟩,⟨Z2755,(zp true [35,55,62] [] 0 0 (by decide)),Z2755,Z2755⟩,⟨Z3545,(zp false [17,23,53] [] 0 0 (by decide)),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(m.conC 5 (by decide)),(zp false [17,30,63] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z1168,(R (R (zp true [7,11,19] [] 0 0 (by decide)) u76 76) u84 84),Z1168,Z1168⟩,⟨Z2065,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),Z2065,Z2065⟩,⟨Z2801,(zp true [38,55,61] [] 0 0 (by decide)),Z2801,Z2801⟩⟩,⟨⟨(R u70 Z286 70),(m.conC 9 (by decide)),(zp false [20,29,54] [] 0 0 (by decide)),(R u70 Z286 70)⟩,⟨Z1371,(zp true [7,28,47] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk107.1.2.2.2.1.1,(zp true [14,47,55] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z2891,(zp false [23,51] [46] 0 1 (by decide)),Z2891,Z2891⟩⟩,⟨⟨Z472,(R (zp true [13,22] [16] 1 0 (by decide)) u78 78),(zp false [29,33,54] [] 0 0 (by decide)),Z472⟩,⟨(R u96 Z1608 96),(R (zp true [11,22,41] [] 0 0 (by decide)) u76 76),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z2381 u78 78),(zp true [22,28,35] [] 0 0 (by decide)),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3182,(zp false [6,9,30] [] 0 0 (by decide)),Z3182,Z3182⟩⟩,⟨⟨(R (R (R Z930 u84 84) u86 86) u90 90),(zp true [22,62] [32] 0 1 (by decide)),(R (R (R Z930 u84 84) u86 86) u90 90),(R (R (R Z930 u84 84) u86 86) u90 90)⟩,⟨Z1886,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z1886,Z1886⟩,⟨bk113.2.1.2.2.1,(R (zp true [26,37,47] [] 0 0 (by decide)) u91 91),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3322,(zp false [9,29,53] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 37 4 (by decide)),(zp false [18,20,30] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z1189,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),Z1189,Z1189⟩,⟨Z2084,(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),Z2084,Z2084⟩,⟨Z2828,(zp false [3,20] [40] 1 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨Z323,(zb 62 1 (by decide)),(zp false [23,24,51] [] 0 0 (by decide)),Z323⟩,⟨Z1493,(zp true [7,47,62] [] 0 0 (by decide)),Z1493,Z1493⟩,⟨bk43.2.1.2.2.1.2,(R (R (zp true [19,25,37] [] 0 0 (by decide)) u84 84) u90 90),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R Z2972 u60 60),(zp false [57,63] [46] 0 1 (by decide)),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),(zp false [30,39,51] [] 0 0 (by decide)),(R (R Z559 u76 76) u91 91)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [11,26,35] [] 0 0 (by decide)) u76 76) u91 91),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R Z2485 u80 80),(zp true [22,38,55] [] 0 0 (by decide)),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3207,(zp false [6,29,39] [] 0 0 (by decide)),Z3207,Z3207⟩⟩,⟨⟨Z993,(R (zp true [26,41] [16] 1 0 (by decide)) u91 91),Z993,Z993⟩,⟨(R Z1966 u6 6),(R (R (zp true [13,19,61] [] 0 0 (by decide)) u78 78) u84 84),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u124 Z2659 124),(zp true [28,35,61] [] 0 0 (by decide)),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3436,(zp false [17,18,20] [] 0 0 (by decide)),Z3436,Z3436⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 42 2 (by decide)),(zp false [18,29,39] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨Z1208,(zp true [7,14,47] [] 0 0 (by decide)),Z1208,Z1208⟩,⟨Z2101,(R (zp true [14,25,28] [] 0 0 (by decide)) u90 90),Z2101,Z2101⟩,⟨Z2846,(zp false [17,29] [40] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨Z349,(zp true [7,47] [16] 1 0 (by decide)),(zp false [23,30,54] [] 0 0 (by decide)),Z349⟩,⟨Z1518,(R (R (zp true [11,13,61] [] 0 0 (by decide)) u76 76) u78 78),Z1518,Z1518⟩,⟨(R u45 Z2312 45),(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3080 124),(zp false [3,17,57] [] 0 0 (by decide)),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z696 u6 6),(zp true [14,37] [32] 0 1 (by decide)),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1779,(R (zp true [11,35,41] [] 0 0 (by decide)) u76 76),Z1779,Z1779⟩,⟨bk113.1.1.2.2.2.2,(R (zp true [25,28,37] [] 0 0 (by decide)) u90 90),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3252,(zp false [9,17,51] [] 0 0 (by decide)),Z3252,Z3252⟩⟩,⟨⟨(R Z1091 u86 86),(zp true [28,55] [32] 0 1 (by decide)),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1990,(R (R (zp true [13,25,37] [] 0 0 (by decide)) u78 78) u90 90),Z1990,Z1990⟩,⟨bk113.2.2.2.1.1,(zp true [35,37,47] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,⟨Z3500,(zp false [17,20,39] [] 0 0 (by decide)),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(zb 48 4 (by decide)),(zp false [20,23,33] [] 0 0 (by decide)),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1304 u90 90) u91 91),(zp true [7,22,35] [] 0 0 (by decide)),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨Z2202,(zp true [14,35,41] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨Z2867,(zp false [20,23] [46] 0 1 (by decide)),Z2867,Z2867⟩⟩,⟨⟨(R u70 Z382 70),(R (zp true [11,35] [32] 0 1 (by decide)) u76 76),(zp false [24,30,39] [] 0 0 (by decide)),(R u70 Z382 70)⟩,⟨Z1584,(R (R (R (zp true [11,19,25] [] 0 0 (by decide)) u76 76) u84 84) u90 90),Z1584,Z1584⟩,⟨bk45.2.2.1.1.2.1,(R (zp true [19,47,55] [] 0 0 (by decide)) u84 84),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨bk109.2.2.2.1.2.1,(zp false [3,23,51] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z786 16),(R (zp true [19,47] [32] 0 1 (by decide)) u84 84),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1852,(R (zp true [11,41,55] [] 0 0 (by decide)) u76 76),Z1852,Z1852⟩,⟨bk113.1.2.2.1.1,(R (zp true [25,38,62] [] 0 0 (by decide)) u90 90),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨(R u124 Z3296 124),(zp false [9,20,63] [] 0 0 (by decide)),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z1149,(zp true [38,41] [32] 0 1 (by decide)),Z1149,Z1149⟩,⟨Z2048,(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),Z2048,Z2048⟩,⟨Z2771,(zp true [37,41,47] [] 0 0 (by decide)),Z2771,Z2771⟩,⟨Z3564,(zp false [17,24,29] [] 0 0 (by decide)),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 33 2 (by decide)),(zp false [17,39,63] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z1177,(R (zp true [7,11,28] [] 0 0 (by decide)) u76 76),Z1177,Z1177⟩,⟨Z2069,(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),Z2069,Z2069⟩,⟨Z2811,(zp true [41,47,61] [] 0 0 (by decide)),Z2811,Z2811⟩⟩,⟨⟨(R (R (R u70 Z297 70) u78 78) u86 86),(m.conC 8 (by decide)),(zp false [20,30,53] [] 0 0 (by decide)),(R (R (R u70 Z297 70) u78 78) u86 86)⟩,⟨(R Z1383 u28 28),(zp true [7,35,47] [] 0 0 (by decide)),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk107.2.1.1.1.2.2,(zp true [14,55,62] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨bk113.2.2.2.1.2.2,(zp false [24,63] [40] 1 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (zp true [13,26] [16] 1 0 (by decide)) u78 78) u91 91),(zp false [29,39,54] [] 0 0 (by decide)),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R Z1624 u91 91),(R (zp true [11,22,62] [] 0 0 (by decide)) u76 76),(R Z1624 u91 91),(R Z1624 u91 91)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp true [22,28,61] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3189,(zp false [6,17,29] [] 0 0 (by decide)),Z3189,Z3189⟩⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R (zp true [25,35] [16] 1 0 (by decide)) u90 90),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z1890,(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),Z1890,Z1890⟩,⟨bk113.2.1.1.2.1,(R (zp true [26,41,47] [] 0 0 (by decide)) u91 91),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3351,(zp false [9,30,51] [] 0 0 (by decide)),Z3351,Z3351⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 38 2 (by decide)),(zp false [18,23,30] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z1193,(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),Z1193,Z1193⟩,⟨Z2088,(R (zp true [14,19,22] [] 0 0 (by decide)) u84 84),Z2088,Z2088⟩,⟨Z2833,(zp false [3,51] [46] 0 1 (by decide)),Z2833,Z2833⟩⟩,⟨⟨Z331,(zb 62 5 (by decide)),(zp false [23,24,63] [] 0 0 (by decide)),Z331⟩,⟨Z1500,(R (R (zp true [11,13,14] [] 0 0 (by decide)) u76 76) u78 78),Z1500,Z1500⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(R (R (zp true [19,25,61] [] 0 0 (by decide)) u84 84) u90 90),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,⟨(R u124 Z2983 124),(zp false [3,9,29] [] 0 0 (by decide)),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z589 u28 28),(R (zp true [13,61] [16] 1 0 (by decide)) u78 78),(zp false [30,51,57] [] 0 0 (by decide)),(R Z589 u28 28)⟩,⟨Z1731,(R (R (zp true [11,26,47] [] 0 0 (by decide)) u76 76) u91 91),Z1731,Z1731⟩,⟨bk49.1.1.2.1.2.2,(zp true [22,41,55] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3211,(zp false [6,29,63] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨Z1001,(R (zp true [26,55] [32] 0 1 (by decide)) u91 91),Z1001,Z1001⟩,⟨(R u70 Z1973 70),(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2666,(zp true [28,37,61] [] 0 0 (by decide)),Z2666,Z2666⟩,⟨Z3454,(zp false [17,18,30] [] 0 0 (by decide)),Z3454,Z3454⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 44 1 (by decide)),(zp false [18,29,57] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨(R u22 Z1217 22),(R (zp true [7,19,22] [] 0 0 (by decide)) u84 84),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp true [14,25,55] [] 0 0 (by decide)) u90 90),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2850,(zp false [17,51] [40] 1 0 (by decide)),Z2850,Z2850⟩⟩,⟨⟨Z353,(R (zp true [11,14] [16] 1 0 (by decide)) u76 76),(zp false [23,33,63] [] 0 0 (by decide)),Z353⟩,⟨Z1526,(R (R (zp true [11,14,25] [] 0 0 (by decide)) u76 76) u90 90),Z1526,Z1526⟩,⟨bk109.2.1.1.1.1,(R (zp true [19,35,62] [] 0 0 (by decide)) u84 84),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨(R u124 (R u92 Z3091 92) 124),(zp false [3,18,29] [] 0 0 (by decide)),(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨Z750,(zp true [14,55] [32] 0 1 (by decide)),Z750,Z750⟩,⟨Z1784,(R (zp true [11,35,62] [] 0 0 (by decide)) u76 76),Z1784,Z1784⟩,⟨bk113.1.1.1.1.1,(R (zp true [25,28,62] [] 0 0 (by decide)) u90 90),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3262,(zp false [9,17,63] [] 0 0 (by decide)),Z3262,Z3262⟩⟩,⟨⟨(R u22 Z1097 22),(zp true [35,37] [32] 0 1 (by decide)),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z2017,(R (R (zp true [13,25,55] [] 0 0 (by decide)) u78 78) u90 90),Z2017,Z2017⟩,⟨bk113.2.1.2.2.2.1,(zp true [35,38,55] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,⟨Z3506,(zp false [17,20,57] [] 0 0 (by decide)),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(zb 51 3 (by decide)),(zp false [20,23,54] [] 0 0 (by decide)),(R (R Z192 u76 76) u84 84)⟩,⟨Z1313,(zp true [7,22,61] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨Z2206,(zp true [14,37,41] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨Z2872,(zp false [20,30] [40] 1 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨(R u70 Z392 70),(R (zp true [11,41] [32] 0 1 (by decide)) u76 76),(zp false [24,39,57] [] 0 0 (by decide)),(R u70 Z392 70)⟩,⟨Z1588,(R (R (zp true [11,19,38] [] 0 0 (by decide)) u76 76) u84 84),Z1588,Z1588⟩,⟨bk45.2.1.2.2.1,(R (zp true [19,55,62] [] 0 0 (by decide)) u84 84),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨bk109.2.2.2.2.2.1,(zp false [3,24,57] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R u16 Z795 16),(R (zp true [22,25] [16] 1 0 (by decide)) u90 90),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1859,(R (zp true [11,47,61] [] 0 0 (by decide)) u76 76),Z1859,Z1859⟩,⟨bk113.1.2.2.2.2.1,(R (zp true [25,47,55] [] 0 0 (by decide)) u90 90),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨(R u96 Z3300 96),(zp false [9,23,39] [] 0 0 (by decide)),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩,⟨⟨Z1153,(zp true [41,47] [32] 0 1 (by decide)),Z1153,Z1153⟩,⟨Z2052,(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),Z2052,Z2052⟩,⟨Z2781,(zp true [37,47,55] [] 0 0 (by decide)),Z2781,Z2781⟩,⟨Z3572,(zp false [17,24,53] [] 0 0 (by decide)),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 35 0 (by decide)),(zp false [17,53,54] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z1181,(R (zp true [7,11,55] [] 0 0 (by decide)) u76 76),Z1181,Z1181⟩,⟨Z2076,(R (zp true [13,38,61] [] 0 0 (by decide)) u78 78),Z2076,Z2076⟩,⟨Z2817,(zp true [41,61,62] [] 0 0 (by decide)),Z2817,Z2817⟩⟩,⟨⟨Z307,(zb 61 1 (by decide)),(zp false [20,39,57] [] 0 0 (by decide)),Z307⟩,⟨Z1468,(zp true [7,37,62] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk107.1.2.1.2.2.1,(R (zp true [19,22,28] [] 0 0 (by decide)) u84 84),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk113.2.2.2.2.2.2,(zp false [29,53] [40] 1 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(zp false [29,51,57] [] 0 0 (by decide)),(R (R Z510 u78 78) u90 90)⟩,⟨(R u96 (R u92 Z1656 92) 96),(R (R (zp true [11,25,37] [] 0 0 (by decide)) u76 76) u90 90),(R u96 (R u92 Z1656 92) 96),(R u96 (R u92 Z1656 92) 96)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp true [22,35,62] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3198,(zp false [6,18,53] [] 0 0 (by decide)),Z3198,Z3198⟩⟩,⟨⟨Z962,(R (zp true [25,47] [32] 0 1 (by decide)) u90 90),Z962,Z962⟩,⟨bk109.1.1.2.2.1,(R (R (R (zp true [13,19,26] [] 0 0 (by decide)) u78 78) u84 84) u91 91),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2628,(R (zp true [26,47,55] [] 0 0 (by decide)) u91 91),Z2628,Z2628⟩,⟨Z3382,(zp false [9,30,63] [] 0 0 (by decide)),Z3382,Z3382⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 41 0 (by decide)),(zp false [18,23,63] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z1197,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z1197,Z1197⟩,⟨Z2092,(R (zp true [14,19,37] [] 0 0 (by decide)) u84 84),Z2092,Z2092⟩,⟨Z2837,(zp false [17,18] [46] 0 1 (by decide)),Z2837,Z2837⟩⟩,⟨⟨Z335,(R (zp true [7,13] [16] 1 0 (by decide)) u78 78),(zp false [23,29,51] [] 0 0 (by decide)),Z335⟩,⟨Z1507,(R (R (R (zp true [11,13,26] [] 0 0 (by decide)) u76 76) u78 78) u91 91),Z1507,Z1507⟩,⟨bk45.1.2.2.2.1,(R (R (zp true [19,26,47] [] 0 0 (by decide)) u84 84) u91 91),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R Z2997 u90 90),(zp false [3,17,23] [] 0 0 (by decide)),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [14,22] [16] 1 0 (by decide)),(zp false [30,54,63] [] 0 0 (by decide)),bk45.1.1.1.2.2.1⟩,⟨Z1755,(R (zp true [11,28,35] [] 0 0 (by decide)) u76 76),Z1755,Z1755⟩,⟨bk113.1.1.1.2.2.2,(zp true [22,47,61] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3234,(zp false [6,53,63] [] 0 0 (by decide)),Z3234,Z3234⟩⟩,⟨⟨Z1042,(R (zp true [26,62] [32] 0 1 (by decide)) u91 91),Z1042,Z1042⟩,⟨Z1981,(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),Z1981,Z1981⟩,⟨Z2681,(zp true [28,41,47] [] 0 0 (by decide)),Z2681,Z2681⟩,⟨Z3464,(zp false [17,18,54] [] 0 0 (by decide)),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z159,(m.conC 4 (by decide)),(zp false [18,30,63] [] 0 0 (by decide)),Z159⟩,⟨(R u96 Z1236 96),(R (zp true [7,19,41] [] 0 0 (by decide)) u84 84),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2155,(R (zp true [14,26,41] [] 0 0 (by decide)) u91 91),Z2155,Z2155⟩,⟨Z2854,(zp false [17,63] [40] 1 0 (by decide)),Z2854,Z2854⟩⟩,⟨⟨(R u16 Z361 16),(R (zp true [11,22] [16] 1 0 (by decide)) u76 76),(zp false [23,53,63] [] 0 0 (by decide)),(R u16 Z361 16)⟩,⟨(R u22 Z1536 22),(R (zp true [11,14,37] [] 0 0 (by decide)) u76 76),(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨bk109.1.2.1.2.2.2,(R (zp true [19,37,61] [] 0 0 (by decide)) u84 84),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨(R u124 (R u92 Z3096 92) 124),(zp false [3,18,54] [] 0 0 (by decide)),(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨(R Z774 u80 80),(R (zp true [19,22] [16] 1 0 (by decide)) u84 84),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [11,37,61] [] 0 0 (by decide)) u76 76),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.1.2.2.1.1,(R (zp true [25,35,61] [] 0 0 (by decide)) u90 90),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3267,(zp false [9,18,63] [] 0 0 (by decide)),Z3267,Z3267⟩⟩,⟨⟨(R u22 Z1104 22),(zp true [35,61] [32] 0 1 (by decide)),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z2022,(R (R (zp true [13,26,35] [] 0 0 (by decide)) u78 78) u91 91),Z2022,Z2022⟩,⟨Z2748,(zp true [35,41,62] [] 0 0 (by decide)),Z2748,Z2748⟩,⟨Z3530,(zp false [17,23,30] [] 0 0 (by decide)),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(zb 53 4 (by decide)),(zp false [20,24,30] [] 0 0 (by decide)),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨Z1317,(R (zp true [7,25,38] [] 0 0 (by decide)) u90 90),Z1317,Z1317⟩,⟨bk43.1.2.1.2.2.2,(zp true [14,38,41] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z2879,(zp false [20,53] [40] 1 0 (by decide)),Z2879,Z2879⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [11,55] [32] 0 1 (by decide)) u76 76),(zp false [24,57,63] [] 0 0 (by decide)),bk65.2.2.2.2.2.1⟩,⟨Z1592,(R (R (zp true [11,19,61] [] 0 0 (by decide)) u76 76) u84 84),Z1592,Z1592⟩,⟨bk45.2.1.2.1.1,(R (zp true [22,25,35] [] 0 0 (by decide)) u90 90),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3153,(zp false [3,29,53] [] 0 0 (by decide)),Z3153,Z3153⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [22,35] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1873,(R (zp true [11,61,62] [] 0 0 (by decide)) u76 76),Z1873,Z1873⟩,⟨bk113.1.2.2.2.2.2,(R (zp true [25,55,62] [] 0 0 (by decide)) u90 90),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3304,(zp false [9,23,63] [] 0 0 (by decide)),Z3304,Z3304⟩⟩,⟨⟨Z1158,(zp true [47,61] [16] 1 0 (by decide)),Z1158,Z1158⟩,⟨Z2056,(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),Z2056,Z2056⟩,⟨(R Z2785 u86 86),(zp true [37,61,62] [] 0 0 (by decide)),(R Z2785 u86 86),(R Z2785 u86 86)⟩,⟨Z3579,(zp false [17,29,33] [] 0 0 (by decide)),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 28 4 (by decide)),(zp false [17,29,57] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z1164,(zp true [61,62] [32] 0 1 (by decide)),Z1164,Z1164⟩,⟨Z2061,(R (zp true [13,35,61] [] 0 0 (by decide)) u78 78),Z2061,Z2061⟩,⟨Z2795,(zp true [38,47,55] [] 0 0 (by decide)),Z2795,Z2795⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 55 0 (by decide)),(zp false [20,29,39] [] 0 0 (by decide)),bk65.2.1.2.2.2.2⟩,⟨(R Z1328 u28 28),(R (zp true [7,26,55] [] 0 0 (by decide)) u91 91),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨bk107.1.2.2.2.2.2,(zp true [14,41,55] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z2887,(zp false [23,29] [40] 1 0 (by decide)),Z2887,Z2887⟩⟩,⟨⟨Z455,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(zp false [29,33,39] [] 0 0 (by decide)),Z455⟩,⟨(R u96 Z1602 96),(R (zp true [11,22,35] [] 0 0 (by decide)) u76 76),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨bk109.2.1.2.2.1,(R (zp true [22,26,47] [] 0 0 (by decide)) u91 91),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3179,(zp false [3,30,63] [] 0 0 (by decide)),Z3179,Z3179⟩⟩,⟨⟨(R u22 Z894 22),(zp true [22,55] [32] 0 1 (by decide)),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1883,(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),Z1883,Z1883⟩,⟨bk49.2.1.1.1.2.2,(R (zp true [26,35,55] [] 0 0 (by decide)) u91 91),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩,⟨(R u124 (R u96 Z3309 96) 124),(zp false [9,24,63] [] 0 0 (by decide)),(R u124 (R u96 Z3309 96) 124),(R u124 (R u96 Z3309 96) 124)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 37 1 (by decide)),(zp false [18,20,23] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z1186,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),Z1186,Z1186⟩,⟨Z2081,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),Z2081,Z2081⟩,⟨Z2822,(zp false [3,17] [40] 1 0 (by decide)),Z2822,Z2822⟩⟩,⟨⟨Z318,(zb 61 5 (by decide)),(zp false [20,57,63] [] 0 0 (by decide)),Z318⟩,⟨Z1489,(zp true [7,41,47] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk43.2.1.2.1.2.1,(R (zp true [19,22,61] [] 0 0 (by decide)) u84 84),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z2966,(zp false [29,63] [46] 0 1 (by decide)),Z2966,Z2966⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [13,41] [32] 0 0 (by decide)) u78 78),(zp false [29,54,63] [] 0 0 (by decide)),bk43.1.1.1.2.2.1⟩,⟨(R u96 Z1666 96),(R (R (zp true [11,25,61] [] 0 0 (by decide)) u76 76) u90 90),(R u96 Z1666 96),(R u96 Z1666 96)⟩,⟨Z2482,(zp true [22,37,61] [] 0 0 (by decide)),Z2482,Z2482⟩,⟨Z3204,(zp false [6,24,29] [] 0 0 (by decide)),Z3204,Z3204⟩⟩,⟨⟨(R Z988 u91 91),(R (zp true [26,35] [32] 0 1 (by decide)) u91 91),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1955,(R (R (zp true [13,19,41] [] 0 0 (by decide)) u78 78) u84 84),Z1955,Z1955⟩,⟨(R Z2652 u60 60),(zp true [28,35,41] [] 0 0 (by decide)),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3418,(zp false [9,53,63] [] 0 0 (by decide)),Z3418,Z3418⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 41 5 (by decide)),(zp false [18,24,63] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨(R u22 Z1204 22),(zp true [7,14,28] [] 0 0 (by decide)),(R u22 Z1204 22),(R u22 Z1204 22)⟩,⟨Z2097,(R (zp true [14,22,25] [] 0 0 (by decide)) u90 90),Z2097,Z2097⟩,⟨Z2842,(zp false [17,23] [46] 0 0 (by decide)),Z2842,Z2842⟩⟩,⟨⟨Z344,(zp true [7,28] [16] 1 0 (by decide)),(zp false [23,30,39] [] 0 0 (by decide)),Z344⟩,⟨Z1515,(R (R (zp true [11,13,41] [] 0 0 (by decide)) u76 76) u78 78),Z1515,Z1515⟩,⟨bk45.1.2.1.2.2.1,(R (zp true [19,28,62] [] 0 0 (by decide)) u84 84),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R u124 bk107.2.2.2.1.2.2 124),(zp false [3,17,51] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.2 124),(R u124 bk107.2.2.2.1.2.2 124)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [14,26] [32] 0 1 (by decide)) u91 91),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1774,(R (zp true [11,28,55] [] 0 0 (by decide)) u76 76),Z1774,Z1774⟩,⟨bk113.1.1.2.1.2.1,(R (R (zp true [25,26,28] [] 0 0 (by decide)) u90 90) u91 91),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3241,(zp false [9,17,29] [] 0 0 (by decide)),Z3241,Z3241⟩⟩,⟨⟨Z1088,(zp true [28,47] [16] 1 0 (by decide)),Z1088,Z1088⟩,⟨(R u70 Z1987 70),(R (R (R (zp true [13,25,26] [] 0 0 (by decide)) u78 78) u90 90) u91 91),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨bk113.2.2.1.1.2.2,(zp true [28,47,61] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,⟨Z3495,(zp false [17,20,29] [] 0 0 (by decide)),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z164,(zb 47 4 (by decide)),(zp false [20,23,24] [] 0 0 (by decide)),Z164⟩,⟨Z1299,(R (zp true [7,22,25] [] 0 0 (by decide)) u90 90),Z1299,Z1299⟩,⟨Z2180,(zp true [14,28,47] [] 0 0 (by decide)),Z2180,Z2180⟩,⟨Z2859,(zp false [18,29] [46] 0 1 (by decide)),Z2859,Z2859⟩⟩,⟨⟨Z372,(R (R (zp true [11,26] [32] 0 1 (by decide)) u76 76) u91 91),(zp false [24,29,54] [] 0 0 (by decide)),Z372⟩,⟨(R (R (R Z1570 u78 78) u86 86) u90 90),(R (zp true [11,14,61] [] 0 0 (by decide)) u76 76),(R (R (R Z1570 u78 78) u86 86) u90 90),(R (R (R Z1570 u78 78) u86 86) u90 90)⟩,⟨bk109.2.1.2.1.1,(R (zp true [19,41,47] [] 0 0 (by decide)) u84 84),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨bk45.2.2.2.1.1,(zp false [3,20,53] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z781 16),(R (zp true [19,28] [32] 0 1 (by decide)) u84 84),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1841,(R (zp true [11,38,61] [] 0 0 (by decide)) u76 76),Z1841,Z1841⟩,⟨bk49.1.2.2.2.2.2,(R (zp true [25,38,47] [] 0 0 (by decide)) u90 90),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3293,(zp false [9,20,53] [] 0 0 (by decide)),Z3293,Z3293⟩⟩,⟨⟨(R u22 (R Z1119 u6 6) 22),(zp true [37,55] [32] 0 1 (by decide)),(R u22 (R Z1119 u6 6) 22),(R u22 (R Z1119 u6 6) 22)⟩,⟨Z2044,(R (R (zp true [13,26,55] [] 0 0 (by decide)) u78 78) u91 91),Z2044,Z2044⟩,⟨Z2762,(zp true [35,61,62] [] 0 0 (by decide)),Z2762,Z2762⟩,⟨Z3547,(zp false [17,23,54] [] 0 0 (by decide)),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(m.conC 11 (by decide)),(zp false [17,33,63] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z1170,(R (zp true [7,11,22] [] 0 0 (by decide)) u76 76),Z1170,Z1170⟩,⟨Z2066,(R (zp true [13,37,47] [] 0 0 (by decide)) u78 78),Z2066,Z2066⟩,⟨Z2807,(zp true [38,55,62] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨(R (R (R u70 Z294 70) u78 78) u86 86),(zb 57 3 (by decide)),(zp false [20,29,57] [] 0 0 (by decide)),(R (R (R u70 Z294 70) u78 78) u86 86)⟩,⟨Z1378,(zp true [7,28,61] [] 0 0 (by decide)),Z1378,Z1378⟩,⟨bk107.1.2.2.1.2.1,(zp true [14,47,61] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z2892,(zp false [23,53] [40] 1 0 (by decide)),Z2892,Z2892⟩⟩,⟨⟨Z475,(R (zp true [13,22] [32] 0 1 (by decide)) u78 78),(zp false [29,33,63] [] 0 0 (by decide)),Z475⟩,⟨Z1612,(R (zp true [11,22,47] [] 0 0 (by decide)) u76 76),Z1612,Z1612⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp true [22,28,37] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3183,(zp false [6,17,18] [] 0 0 (by decide)),Z3183,Z3183⟩⟩,⟨⟨(R (R (R Z931 u84 84) u86 86) u90 90),(R (R (zp true [25,26] [16] 1 0 (by decide)) u90 90) u91 91),(R (R (R Z931 u84 84) u86 86) u90 90),(R (R (R Z931 u84 84) u86 86) u90 90)⟩,⟨Z1887,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1887,Z1887⟩,⟨bk113.2.1.2.1.2.1,(R (zp true [26,37,55] [] 0 0 (by decide)) u91 91),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3325,(zp false [9,29,54] [] 0 0 (by decide)),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 37 5 (by decide)),(zp false [18,20,63] [] 0 0 (by decide)),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z1190,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),Z1190,Z1190⟩,⟨Z2085,(R (zp true [13,55,61] [] 0 0 (by decide)) u78 78),Z2085,Z2085⟩,⟨Z2830,(zp false [3,23] [46] 0 1 (by decide)),Z2830,Z2830⟩⟩,⟨⟨Z328,(zb 62 2 (by decide)),(zp false [23,24,53] [] 0 0 (by decide)),Z328⟩,⟨Z1494,(zp true [7,55,61] [] 0 0 (by decide)),Z1494,Z1494⟩,⟨bk43.2.1.1.2.2.1,(R (R (zp true [19,25,41] [] 0 0 (by decide)) u84 84) u90 90),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R u124 Z2973 124),(zp false [3,6,29] [] 0 0 (by decide)),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u16 Z570 16),(R (zp true [13,55] [16] 0 0 (by decide)) u78 78),(zp false [30,39,53] [] 0 0 (by decide)),(R u16 Z570 16)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [11,26,37] [] 0 0 (by decide)) u76 76) u91 91),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R Z2486 u80 80),(zp true [22,38,61] [] 0 0 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3208,(zp false [6,29,51] [] 0 0 (by decide)),Z3208,Z3208⟩⟩,⟨⟨Z995,(R (zp true [26,41] [32] 0 1 (by decide)) u91 91),Z995,Z995⟩,⟨(R Z1967 u6 6),(R (R (zp true [13,19,62] [] 0 0 (by decide)) u78 78) u84 84),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2660,(zp true [28,35,62] [] 0 0 (by decide)),Z2660,Z2660⟩,⟨Z3437,(zp false [17,18,23] [] 0 0 (by decide)),Z3437,Z3437⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 42 3 (by decide)),(zp false [18,29,51] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z1211,(zp true [7,14,55] [] 0 0 (by decide)),Z1211,Z1211⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp true [14,25,37] [] 0 0 (by decide)) u90 90),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2847,(zp false [17,29] [40] 1 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨Z350,(zp true [7,47] [32] 0 1 (by decide)),(zp false [23,30,57] [] 0 0 (by decide)),Z350⟩,⟨Z1519,(R (R (zp true [11,13,62] [] 0 0 (by decide)) u76 76) u78 78),Z1519,Z1519⟩,⟨bk109.1.2.2.2.2.2,(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨(R u124 (R u92 Z3082 92) 124),(zp false [3,17,63] [] 0 0 (by decide)),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨Z724,(zp true [14,41] [32] 0 1 (by decide)),Z724,Z724⟩,⟨Z1780,(R (zp true [11,35,47] [] 0 0 (by decide)) u76 76),Z1780,Z1780⟩,⟨bk113.1.1.2.2.2.1,(R (zp true [25,28,47] [] 0 0 (by decide)) u90 90),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3258,(zp false [9,17,53] [] 0 0 (by decide)),Z3258,Z3258⟩⟩,⟨⟨(R Z1093 u86 86),(zp true [28,61] [16] 1 0 (by decide)),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1996,(R (R (zp true [13,25,38] [] 0 0 (by decide)) u78 78) u90 90),Z1996,Z1996⟩,⟨bk113.2.2.1.2.2.2,(zp true [35,37,55] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,⟨Z3501,(zp false [17,20,51] [] 0 0 (by decide)),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(zb 51 0 (by decide)),(zp false [20,23,39] [] 0 0 (by decide)),(R Z189 u76 76)⟩,⟨(R Z1305 u90 90),(zp true [7,22,37] [] 0 0 (by decide)),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2203,(zp true [14,35,55] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨Z2868,(zp false [20,24] [40] 1 0 (by decide)),Z2868,Z2868⟩⟩,⟨⟨(R u70 Z383 70),(R (zp true [11,37] [32] 0 1 (by decide)) u76 76),(zp false [24,30,51] [] 0 0 (by decide)),(R u70 Z383 70)⟩,⟨Z1585,(R (R (R (zp true [11,19,26] [] 0 0 (by decide)) u76 76) u84 84) u91 91),Z1585,Z1585⟩,⟨bk45.2.2.1.1.1,(R (zp true [19,47,61] [] 0 0 (by decide)) u84 84),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨bk109.2.2.2.1.1,(zp false [3,23,53] [] 0 0 (by decide)),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z788 16),(R (zp true [19,55] [16] 1 0 (by decide)) u84 84),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1853,(R (zp true [11,41,61] [] 0 0 (by decide)) u76 76),Z1853,Z1853⟩,⟨bk113.1.2.2.1.2.1,(R (zp true [25,41,47] [] 0 0 (by decide)) u90 90),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨(R u124 (R u96 Z3297 96) 124),(zp false [9,23,24] [] 0 0 (by decide)),(R u124 (R u96 Z3297 96) 124),(R u124 (R u96 Z3297 96) 124)⟩⟩,⟨⟨Z1150,(zp true [38,47] [32] 0 1 (by decide)),Z1150,Z1150⟩,⟨Z2049,(R (zp true [13,28,37] [] 0 0 (by decide)) u78 78),Z2049,Z2049⟩,⟨Z2772,(zp true [37,41,55] [] 0 0 (by decide)),Z2772,Z2772⟩,⟨Z3566,(zp false [17,24,30] [] 0 0 (by decide)),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 33 3 (by decide)),(zp false [17,51,53] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z1178,(R (zp true [7,11,37] [] 0 0 (by decide)) u76 76),Z1178,Z1178⟩,⟨Z2072,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z2072,Z2072⟩,⟨Z2812,(zp true [41,47,62] [] 0 0 (by decide)),Z2812,Z2812⟩⟩,⟨⟨(R (R (R u70 Z298 70) u78 78) u86 86),(m.conC 0 (by decide)),(zp false [20,30,54] [] 0 0 (by decide)),(R (R (R u70 Z298 70) u78 78) u86 86)⟩,⟨(R Z1385 u28 28),(zp true [7,35,55] [] 0 0 (by decide)),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk107.2.1.1.2.1.1,(zp true [14,61,62] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨bk113.2.2.2.2.1.1,(zp false [24,63] [46] 0 1 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R (zp true [13,26] [32] 0 1 (by decide)) u78 78) u91 91),(zp false [29,39,63] [] 0 0 (by decide)),(R (R Z507 u76 76) u78 78)⟩,⟨(R u96 (R u92 Z1652 92) 96),(R (R (R (zp true [11,25,26] [] 0 0 (by decide)) u76 76) u90 90) u91 91),(R u96 (R u92 Z1652 92) 96),(R u96 (R u92 Z1652 92) 96)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp true [22,35,41] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3191,(zp false [6,17,53] [] 0 0 (by decide)),Z3191,Z3191⟩⟩,⟨⟨Z936,(R (zp true [25,38] [16] 1 0 (by decide)) u90 90),Z936,Z936⟩,⟨bk45.1.1.2.2.1,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.1.1.1.2.2,(R (zp true [26,41,55] [] 0 0 (by decide)) u91 91),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3353,(zp false [9,30,53] [] 0 0 (by decide)),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 38 3 (by decide)),(zp false [18,23,51] [] 0 0 (by decide)),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z1194,(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),Z1194,Z1194⟩,⟨Z2089,(R (R (zp true [14,19,25] [] 0 0 (by decide)) u84 84) u90 90),Z2089,Z2089⟩,⟨Z2834,(zp false [6,20] [40] 1 0 (by decide)),Z2834,Z2834⟩⟩,⟨⟨Z332,(zb 63 3 (by decide)),(zp false [23,29,30] [] 0 0 (by decide)),Z332⟩,⟨Z1501,(R (R (R (zp true [11,13,19] [] 0 0 (by decide)) u76 76) u78 78) u84 84),Z1501,Z1501⟩,⟨bk107.2.1.2.2.2.1,(R (R (zp true [19,25,62] [] 0 0 (by decide)) u84 84) u90 90),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R u124 Z2984 124),(zp false [3,9,57] [] 0 0 (by decide)),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z618,(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),(zp false [30,51,63] [] 0 0 (by decide)),Z618⟩,⟨Z1742,(R (R (zp true [11,26,55] [] 0 0 (by decide)) u76 76) u91 91),Z1742,Z1742⟩,⟨(R u49 Z2505 49),(zp true [22,41,61] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3216,(zp false [6,39,53] [] 0 0 (by decide)),Z3216,Z3216⟩⟩,⟨⟨Z1002,(R (zp true [26,61] [16] 1 0 (by decide)) u91 91),Z1002,Z1002⟩,⟨Z1975,(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),Z1975,Z1975⟩,⟨(R u124 Z2668 124),(zp true [28,38,41] [] 0 0 (by decide)),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3455,(zp false [17,18,39] [] 0 0 (by decide)),Z3455,Z3455⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 44 2 (by decide)),(zp false [18,29,63] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z1220,(R (R (zp true [7,19,25] [] 0 0 (by decide)) u84 84) u90 90),Z1220,Z1220⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp true [14,25,61] [] 0 0 (by decide)) u90 90),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2851,(zp false [17,51] [46] 0 1 (by decide)),Z2851,Z2851⟩⟩,⟨⟨(R u16 Z358 16),(R (zp true [11,14] [32] 0 1 (by decide)) u76 76),(zp false [23,39,57] [] 0 0 (by decide)),(R u16 Z358 16)⟩,⟨(R u22 Z1527 22),(R (R (zp true [11,14,26] [] 0 0 (by decide)) u76 76) u91 91),(R u22 Z1527 22),(R u22 Z1527 22)⟩,⟨bk109.1.2.2.1.2,(R (zp true [19,37,41] [] 0 0 (by decide)) u84 84),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R u124 Z3092 124),(zp false [3,18,30] [] 0 0 (by decide)),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z767,(zp true [14,61] [16] 1 0 (by decide)),Z767,Z767⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [11,37,41] [] 0 0 (by decide)) u76 76),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u113 Z2521 113),(R (zp true [25,35,38] [] 0 0 (by decide)) u90 90),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3263,(zp false [9,18,24] [] 0 0 (by decide)),Z3263,Z3263⟩⟩,⟨⟨(R u22 Z1099 22),(zp true [35,38] [32] 0 1 (by decide)),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2018,(R (R (zp true [13,25,61] [] 0 0 (by decide)) u78 78) u90 90),Z2018,Z2018⟩,⟨Z2731,(zp true [35,38,62] [] 0 0 (by decide)),Z2731,Z2731⟩,⟨Z3517,(zp false [17,20,63] [] 0 0 (by decide)),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(zb 51 4 (by decide)),(zp false [20,23,57] [] 0 0 (by decide)),(R (R Z193 u76 76) u84 84)⟩,⟨Z1314,(zp true [7,22,62] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨bk43.1.2.2.2.1.2,(zp true [14,37,55] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z2873,(zp false [20,33] [40] 1 0 (by decide)),Z2873,Z2873⟩⟩,⟨⟨(R u70 Z395 70),(R (zp true [11,47] [16] 1 0 (by decide)) u76 76),(zp false [24,39,63] [] 0 0 (by decide)),(R u70 Z395 70)⟩,⟨Z1589,(R (R (zp true [11,19,41] [] 0 0 (by decide)) u76 76) u84 84),Z1589,Z1589⟩,⟨bk45.2.1.2.2.2.1,(R (zp true [19,61,62] [] 0 0 (by decide)) u84 84),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨bk109.2.2.2.2.1,(zp false [3,29,33] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [22,26] [16] 1 0 (by decide)) u91 91),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1862,(R (zp true [11,47,62] [] 0 0 (by decide)) u76 76),Z1862,Z1862⟩,⟨bk113.1.2.2.2.1,(R (zp true [25,47,61] [] 0 0 (by decide)) u90 90),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨(R u124 Z3301 124),(zp false [9,23,53] [] 0 0 (by decide)),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨Z1154,(zp true [41,61] [32] 0 1 (by decide)),Z1154,Z1154⟩,⟨Z2053,(R (zp true [13,28,55] [] 0 0 (by decide)) u78 78),Z2053,Z2053⟩,⟨(R Z2782 u86 86),(zp true [37,47,61] [] 0 0 (by decide)),(R Z2782 u86 86),(R Z2782 u86 86)⟩,⟨Z3574,(zp false [17,24,57] [] 0 0 (by decide)),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zb 35 1 (by decide)),(zp false [17,53,57] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨Z1182,(R (zp true [7,11,61] [] 0 0 (by decide)) u76 76),Z1182,Z1182⟩,⟨Z2077,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z2077,Z2077⟩,⟨Z2818,(zp true [47,55,61] [] 0 0 (by decide)),Z2818,Z2818⟩⟩,⟨⟨Z308,(m.conC 7 (by decide)),(zp false [20,39,63] [] 0 0 (by decide)),Z308⟩,⟨Z1471,(zp true [7,38,47] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk107.2.1.1.2.1.2,(R (zp true [19,22,35] [] 0 0 (by decide)) u84 84),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z2942,(zp false [29,53] [46] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),(zp false [29,51,63] [] 0 0 (by decide)),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨(R u96 (R u92 Z1658 92) 96),(R (R (zp true [11,25,38] [] 0 0 (by decide)) u76 76) u90 90),(R u96 (R u92 Z1658 92) 96),(R u96 (R u92 Z1658 92) 96)⟩,⟨Z2435,(zp true [22,37,38] [] 0 0 (by decide)),Z2435,Z2435⟩,⟨Z3199,(zp false [6,20,23] [] 0 0 (by decide)),Z3199,Z3199⟩⟩,⟨⟨(R (R Z983 u84 84) u91 91),(R (zp true [25,55] [16] 1 0 (by decide)) u90 90),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨bk109.1.1.2.2.2.2,(R (R (zp true [13,19,28] [] 0 0 (by decide)) u78 78) u84 84),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2647,(R (zp true [26,47,61] [] 0 0 (by decide)) u91 91),Z2647,Z2647⟩,⟨Z3384,(zp false [9,33,57] [] 0 0 (by decide)),Z3384,Z3384⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 41 1 (by decide)),(zp false [18,24,29] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z1198,(R (zp true [7,14,19] [] 0 0 (by decide)) u84 84),Z1198,Z1198⟩,⟨Z2093,(R (zp true [14,19,47] [] 0 0 (by decide)) u84 84),Z2093,Z2093⟩,⟨Z2838,(zp false [17,20] [40] 1 0 (by decide)),Z2838,Z2838⟩⟩,⟨⟨Z336,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),(zp false [23,29,53] [] 0 0 (by decide)),Z336⟩,⟨Z1509,(R (R (zp true [11,13,28] [] 0 0 (by decide)) u76 76) u78 78),Z1509,Z1509⟩,⟨bk45.2.1.1.1.1,(R (R (zp true [19,26,62] [] 0 0 (by decide)) u84 84) u91 91),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z2999,(zp false [3,17,24] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [14,22] [32] 0 1 (by decide)),(zp false [33,53,54] [] 0 0 (by decide)),bk109.1.1.1.2.1⟩,⟨Z1756,(R (zp true [11,28,37] [] 0 0 (by decide)) u76 76),Z1756,Z1756⟩,⟨bk113.1.1.1.1.2.2,(zp true [22,47,62] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3235,(zp false [9,17,18] [] 0 0 (by decide)),Z3235,Z3235⟩⟩,⟨⟨(R u22 Z1044 22),(zp true [28,35] [16] 1 0 (by decide)),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨(R u70 Z1982 70),(R (zp true [13,22,47] [] 0 0 (by decide)) u78 78),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨bk49.2.2.1.1.2.2,(zp true [28,41,55] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,⟨Z3465,(zp false [17,18,57] [] 0 0 (by decide)),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z160,(zb 47 0 (by decide)),(zp false [18,39,51] [] 0 0 (by decide)),Z160⟩,⟨Z1237,(R (zp true [7,19,47] [] 0 0 (by decide)) u84 84),Z1237,Z1237⟩,⟨Z2175,(R (zp true [14,26,47] [] 0 0 (by decide)) u91 91),Z2175,Z2175⟩,⟨Z2855,(zp false [17,63] [46] 0 1 (by decide)),Z2855,Z2855⟩⟩,⟨⟨(R u16 Z362 16),(R (zp true [11,22] [32] 0 1 (by decide)) u76 76),(zp false [23,57,63] [] 0 0 (by decide)),(R u16 Z362 16)⟩,⟨(R u22 Z1537 22),(R (zp true [11,14,38] [] 0 0 (by decide)) u76 76),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨bk109.1.2.2.1.1,(R (zp true [19,37,62] [] 0 0 (by decide)) u84 84),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R u124 (R u92 Z3098 92) 124),(zp false [3,18,63] [] 0 0 (by decide)),(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨(R Z775 u80 80),(R (R (zp true [19,25] [16] 1 0 (by decide)) u84 84) u90 90),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [11,37,62] [] 0 0 (by decide)) u76 76),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.1.2.1.2.2.1,(R (zp true [25,35,62] [] 0 0 (by decide)) u90 90),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3272,(zp false [9,20,23] [] 0 0 (by decide)),Z3272,Z3272⟩⟩,⟨⟨(R u22 Z1106 22),(zp true [35,62] [32] 0 1 (by decide)),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z2032,(R (R (zp true [13,26,37] [] 0 0 (by decide)) u78 78) u91 91),Z2032,Z2032⟩,⟨(R u22 Z2749 22),(zp true [35,47,55] [] 0 0 (by decide)),(R u22 Z2749 22),(R u22 Z2749 22)⟩,⟨Z3531,(zp false [17,23,33] [] 0 0 (by decide)),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(zb 54 0 (by decide)),(zp false [20,24,53] [] 0 0 (by decide)),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨Z1324,(R (zp true [7,25,47] [] 0 0 (by decide)) u90 90),Z1324,Z1324⟩,⟨bk43.1.2.1.2.2.1,(zp true [14,38,47] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z2881,(zp false [20,53] [46] 0 1 (by decide)),Z2881,Z2881⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [11,61] [32] 0 1 (by decide)) u76 76),(zp false [29,30,39] [] 0 0 (by decide)),bk65.2.2.2.2.2.2⟩,⟨(R Z1594 u32 32),(R (R (zp true [11,19,62] [] 0 0 (by decide)) u76 76) u84 84),(R Z1594 u32 32),(R Z1594 u32 32)⟩,⟨bk45.2.2.1.2.1,(R (zp true [22,25,41] [] 0 0 (by decide)) u90 90),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,⟨Z3158,(zp false [3,29,54] [] 0 0 (by decide)),Z3158,Z3158⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [22,37] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1875,(R (R (zp true [13,14,19] [] 0 0 (by decide)) u78 78) u84 84),Z1875,Z1875⟩,⟨bk113.1.2.1.2.1,(R (zp true [25,61,62] [] 0 0 (by decide)) u90 90),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨(R u96 Z3305 96),(zp false [9,24,29] [] 0 0 (by decide)),(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨Z1159,(zp true [47,61] [32] 0 1 (by decide)),Z1159,Z1159⟩,⟨Z2057,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),Z2057,Z2057⟩,⟨(R Z2786 u86 86),(zp true [38,41,47] [] 0 0 (by decide)),(R Z2786 u86 86),(R Z2786 u86 86)⟩,⟨Z3589,(zp false [17,29,39] [] 0 0 (by decide)),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 28 5 (by decide)),(zp false [17,29,63] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨Z1166,(R (R (zp true [7,11,13] [] 0 0 (by decide)) u76 76) u78 78),Z1166,Z1166⟩,⟨Z2063,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z2063,Z2063⟩,⟨Z2796,(zp true [38,47,61] [] 0 0 (by decide)),Z2796,Z2796⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 55 1 (by decide)),(zp false [20,29,51] [] 0 0 (by decide)),bk65.2.2.1.1.1⟩,⟨(R Z1330 u28 28),(R (zp true [7,26,61] [] 0 0 (by decide)) u91 91),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨bk107.1.2.2.2.1.2,(zp true [14,41,61] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z2888,(zp false [23,29] [46] 0 1 (by decide)),Z2888,Z2888⟩⟩,⟨⟨Z459,(R (R (zp true [13,19] [16] 1 0 (by decide)) u78 78) u84 84),(zp false [29,33,51] [] 0 0 (by decide)),Z459⟩,⟨(R u96 Z1606 96),(R (zp true [11,22,37] [] 0 0 (by decide)) u76 76),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨bk109.2.1.2.2.2.1,(R (zp true [22,26,61] [] 0 0 (by decide)) u91 91),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨Z3180,(zp false [3,39,51] [] 0 0 (by decide)),Z3180,Z3180⟩⟩,⟨⟨(R u22 Z900 22),(zp true [22,61] [16] 1 0 (by decide)),(R u22 Z900 22),(R u22 Z900 22)⟩,⟨Z1884,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1884,Z1884⟩,⟨bk49.2.1.1.1.2.1,(R (zp true [26,35,61] [] 0 0 (by decide)) u91 91),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨(R u96 Z3310 96),(zp false [9,29,30] [] 0 0 (by decide)),(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 37 2 (by decide)),(zp false [18,20,24] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z1187,(R (R (zp true [7,13,25] [] 0 0 (by decide)) u78 78) u90 90),Z1187,Z1187⟩,⟨Z2082,(R (zp true [13,47,55] [] 0 0 (by decide)) u78 78),Z2082,Z2082⟩,⟨Z2823,(zp false [3,17] [46] 0 1 (by decide)),Z2823,Z2823⟩⟩,⟨⟨Z320,(zb 62 0 (by decide)),(zp false [23,24,29] [] 0 0 (by decide)),Z320⟩,⟨Z1490,(zp true [7,47,55] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk43.2.1.2.1.1,(R (zp true [19,22,62] [] 0 0 (by decide)) u84 84),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R Z2968 u60 60),(zp false [53,63] [40] 0 0 (by decide)),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),(zp false [29,57,63] [] 0 0 (by decide)),bk107.1.1.2.1.1⟩,⟨(R u96 (R u92 Z1669 92) 96),(R (R (zp true [11,25,62] [] 0 0 (by decide)) u76 76) u90 90),(R u96 (R u92 Z1669 92) 96),(R u96 (R u92 Z1669 92) 96)⟩,⟨(R Z2483 u80 80),(zp true [22,37,62] [] 0 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3205,(zp false [6,29,30] [] 0 0 (by decide)),Z3205,Z3205⟩⟩,⟨⟨Z990,(R (zp true [26,37] [32] 0 1 (by decide)) u91 91),Z990,Z990⟩,⟨Z1964,(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u84 84),Z1964,Z1964⟩,⟨(R Z2653 u60 60),(zp true [28,35,47] [] 0 0 (by decide)),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3432,(zp false [9,54,63] [] 0 0 (by decide)),Z3432,Z3432⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 42 0 (by decide)),(zp false [18,29,30] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨(R u22 Z1205 22),(zp true [7,14,35] [] 0 0 (by decide)),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨Z2099,(zp true [14,22,47] [] 0 0 (by decide)),Z2099,Z2099⟩,⟨Z2843,(zp false [17,23] [46] 0 1 (by decide)),Z2843,Z2843⟩⟩,⟨⟨Z346,(zp true [7,35] [32] 0 1 (by decide)),(zp false [23,30,51] [] 0 0 (by decide)),Z346⟩,⟨Z1516,(R (R (zp true [11,13,47] [] 0 0 (by decide)) u76 76) u78 78),Z1516,Z1516⟩,⟨bk45.1.2.1.2.1,(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨bk107.2.2.2.1.1,(zp false [3,17,53] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R Z665 u78 78),(zp true [14,28] [32] 0 1 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1775,(R (zp true [11,28,61] [] 0 0 (by decide)) u76 76),Z1775,Z1775⟩,⟨bk113.1.1.2.1.1,(R (R (zp true [25,26,47] [] 0 0 (by decide)) u90 90) u91 91),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3246,(zp false [9,17,30] [] 0 0 (by decide)),Z3246,Z3246⟩⟩,⟨⟨(R Z1089 u86 86),(zp true [28,47] [32] 0 1 (by decide)),(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨(R u70 Z1988 70),(R (R (zp true [13,25,28] [] 0 0 (by decide)) u78 78) u90 90),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨bk113.2.2.1.1.2.1,(zp true [28,47,62] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,⟨Z3496,(zp false [17,20,30] [] 0 0 (by decide)),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z165,(m.conC 10 (by decide)),(zp false [20,23,29] [] 0 0 (by decide)),Z165⟩,⟨(R (R Z1301 u90 90) u91 91),(R (zp true [7,22,26] [] 0 0 (by decide)) u91 91),(R (R Z1301 u90 90) u91 91),(R (R Z1301 u90 90) u91 91)⟩,⟨Z2200,(zp true [14,28,55] [] 0 0 (by decide)),Z2200,Z2200⟩,⟨Z2860,(zp false [18,51] [46] 0 1 (by decide)),Z2860,Z2860⟩⟩,⟨⟨(R u16 Z373 16),(R (zp true [11,28] [16] 1 0 (by decide)) u76 76),(zp false [24,29,57] [] 0 0 (by decide)),(R u16 Z373 16)⟩,⟨Z1572,(R (zp true [11,14,62] [] 0 0 (by decide)) u76 76),Z1572,Z1572⟩,⟨(R u109 Z2328 109),(R (zp true [19,41,55] [] 0 0 (by decide)) u84 84),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨bk45.2.2.2.2.1.2,(zp false [3,23,29] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R u16 Z782 16),(R (zp true [19,38] [32] 0 1 (by decide)) u84 84),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1849,(R (zp true [11,38,62] [] 0 0 (by decide)) u76 76),Z1849,Z1849⟩,⟨bk49.1.2.2.2.2.1,(R (zp true [25,38,55] [] 0 0 (by decide)) u90 90),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨(R u96 Z3294 96),(zp false [9,20,54] [] 0 0 (by decide)),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R u22 (R Z1121 u6 6) 22),(zp true [37,61] [32] 0 1 (by decide)),(R u22 (R Z1121 u6 6) 22),(R u22 (R Z1121 u6 6) 22)⟩,⟨Z2046,(R (R (zp true [13,26,61] [] 0 0 (by decide)) u78 78) u91 91),Z2046,Z2046⟩,⟨Z2763,(zp true [37,38,47] [] 0 0 (by decide)),Z2763,Z2763⟩,⟨Z3550,(zp false [17,23,57] [] 0 0 (by decide)),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 33 0 (by decide)),(zp false [17,39,51] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z1175,(R (R (zp true [7,11,25] [] 0 0 (by decide)) u76 76) u90 90),Z1175,Z1175⟩,⟨Z2067,(R (zp true [13,37,55] [] 0 0 (by decide)) u78 78),Z2067,Z2067⟩,⟨Z2809,(zp true [38,61,62] [] 0 0 (by decide)),Z2809,Z2809⟩⟩,⟨⟨(R (R u70 Z295 70) u78 78),(zb 57 4 (by decide)),(zp false [20,29,63] [] 0 0 (by decide)),(R (R u70 Z295 70) u78 78)⟩,⟨(R Z1381 u28 28),(zp true [7,35,38] [] 0 0 (by decide)),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk107.1.2.2.1.2.2,(zp true [14,47,62] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z2893,(zp false [23,53] [46] 0 1 (by decide)),Z2893,Z2893⟩⟩,⟨⟨Z478,(R (R (zp true [13,25] [16] 1 0 (by decide)) u78 78) u90 90),(zp false [29,39,51] [] 0 0 (by decide)),Z478⟩,⟨Z1613,(R (zp true [11,22,55] [] 0 0 (by decide)) u76 76),Z1613,Z1613⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp true [22,28,41] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3184,(zp false [6,17,20] [] 0 0 (by decide)),Z3184,Z3184⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R (zp true [25,28] [16] 1 0 (by decide)) u90 90),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1888,(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),Z1888,Z1888⟩,⟨bk113.2.1.2.1.1,(R (zp true [26,37,61] [] 0 0 (by decide)) u91 91),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3326,(zp false [9,29,57] [] 0 0 (by decide)),Z3326,Z3326⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 38 0 (by decide)),(zp false [18,23,24] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z1191,(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),Z1191,Z1191⟩,⟨Z2086,(R (zp true [13,55,62] [] 0 0 (by decide)) u78 78),Z2086,Z2086⟩,⟨Z2831,(zp false [3,29] [46] 0 1 (by decide)),Z2831,Z2831⟩⟩,⟨⟨Z329,(zb 62 3 (by decide)),(zp false [23,24,54] [] 0 0 (by decide)),Z329⟩,⟨Z1497,(zp true [7,55,62] [] 0 0 (by decide)),Z1497,Z1497⟩,⟨bk107.2.1.2.1.2.2,(R (R (zp true [19,25,47] [] 0 0 (by decide)) u84 84) u90 90),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨(R u124 Z2975 124),(zp false [3,9,17] [] 0 0 (by decide)),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u16 Z576 16),(R (zp true [13,55] [16] 1 0 (by decide)) u78 78),(zp false [30,39,54] [] 0 0 (by decide)),(R u16 Z576 16)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [11,26,38] [] 0 0 (by decide)) u76 76) u91 91),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.1.1.1.2.2,(zp true [22,38,62] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3209,(zp false [6,29,53] [] 0 0 (by decide)),Z3209,Z3209⟩⟩,⟨⟨Z996,(R (zp true [26,47] [16] 1 0 (by decide)) u91 91),Z996,Z996⟩,⟨(R Z1969 u6 6),(R (R (zp true [13,22,25] [] 0 0 (by decide)) u78 78) u90 90),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u124 Z2662 124),(zp true [28,37,41] [] 0 0 (by decide)),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3439,(zp false [17,18,24] [] 0 0 (by decide)),Z3439,Z3439⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 42 4 (by decide)),(zp false [18,29,53] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨(R u22 Z1213 22),(zp true [7,14,61] [] 0 0 (by decide)),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (zp true [14,25,38] [] 0 0 (by decide)) u90 90),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨Z2848,(zp false [17,29] [46] 0 0 (by decide)),Z2848,Z2848⟩⟩,⟨⟨Z351,(R (R (zp true [11,13] [16] 1 0 (by decide)) u76 76) u78 78),(zp false [23,30,63] [] 0 0 (by decide)),Z351⟩,⟨(R u22 Z1524 22),(R (R (zp true [11,14,19] [] 0 0 (by decide)) u76 76) u84 84),(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨bk109.1.2.2.2.2.1,(R (zp true [19,35,55] [] 0 0 (by decide)) u84 84),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R u124 (R u92 Z3087 92) 124),(zp false [3,18,20] [] 0 0 (by decide)),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨(R u16 Z729 16),(zp true [14,47] [16] 1 0 (by decide)),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1781,(R (zp true [11,35,55] [] 0 0 (by decide)) u76 76),Z1781,Z1781⟩,⟨bk113.1.2.1.1.2.2,(R (zp true [25,28,55] [] 0 0 (by decide)) u90 90),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3260,(zp false [9,17,54] [] 0 0 (by decide)),Z3260,Z3260⟩⟩,⟨⟨Z1094,(zp true [28,61] [32] 0 1 (by decide)),Z1094,Z1094⟩,⟨Z2006,(R (R (zp true [13,25,41] [] 0 0 (by decide)) u78 78) u90 90),Z2006,Z2006⟩,⟨bk113.2.2.1.2.2.1,(zp true [35,37,62] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,⟨Z3503,(zp false [17,20,53] [] 0 0 (by decide)),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(zb 51 1 (by decide)),(zp false [20,23,51] [] 0 0 (by decide)),(R Z190 u84 84)⟩,⟨(R Z1306 u91 91),(zp true [7,22,38] [] 0 0 (by decide)),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2204,(zp true [14,35,61] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨Z2869,(zp false [20,29] [40] 1 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨Z389,(R (zp true [11,38] [32] 0 1 (by decide)) u76 76),(zp false [24,30,53] [] 0 0 (by decide)),Z389⟩,⟨Z1586,(R (R (zp true [11,19,28] [] 0 0 (by decide)) u76 76) u84 84),Z1586,Z1586⟩,⟨bk45.2.2.1.1.2.2,(R (zp true [19,47,62] [] 0 0 (by decide)) u84 84),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨bk109.2.2.1.2.2.2,(zp false [3,23,63] [] 0 0 (by decide)),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩,⟨⟨(R u16 Z790 16),(R (zp true [19,55] [32] 0 1 (by decide)) u84 84),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1856,(R (zp true [11,41,62] [] 0 0 (by decide)) u76 76),Z1856,Z1856⟩,⟨bk113.1.2.1.2.2.2,(R (zp true [25,41,55] [] 0 0 (by decide)) u90 90),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3298,(zp false [9,23,29] [] 0 0 (by decide)),Z3298,Z3298⟩⟩,⟨⟨Z1151,(zp true [38,61] [32] 0 1 (by decide)),Z1151,Z1151⟩,⟨Z2050,(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),Z2050,Z2050⟩,⟨Z2774,(zp true [37,41,61] [] 0 0 (by decide)),Z2774,Z2774⟩,⟨Z3569,(zp false [17,24,33] [] 0 0 (by decide)),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 33 4 (by decide)),(zp false [17,51,54] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z1179,(R (zp true [7,11,41] [] 0 0 (by decide)) u76 76),Z1179,Z1179⟩,⟨Z2073,(R (zp true [13,38,47] [] 0 0 (by decide)) u78 78),Z2073,Z2073⟩,⟨Z2815,(zp true [41,55,61] [] 0 0 (by decide)),Z2815,Z2815⟩⟩,⟨⟨(R (R (R u70 Z299 70) u78 78) u86 86),(m.conC 1 (by decide)),(zp false [20,30,63] [] 0 0 (by decide)),(R (R (R u70 Z299 70) u78 78) u86 86)⟩,⟨Z1466,(zp true [7,35,61] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk107.2.1.1.1.2.1,(R (R (zp true [19,22,25] [] 0 0 (by decide)) u84 84) u90 90),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨bk113.2.2.2.1.2.1,(zp false [29,39] [40] 1 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),(zp false [29,51,53] [] 0 0 (by decide)),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R u96 Z1653 96),(R (R (zp true [11,25,28] [] 0 0 (by decide)) u76 76) u90 90),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp true [22,35,55] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3193,(zp false [6,18,20] [] 0 0 (by decide)),Z3193,Z3193⟩⟩,⟨⟨Z941,(R (zp true [25,38] [32] 0 1 (by decide)) u90 90),Z941,Z941⟩,⟨bk45.1.2.1.1.2.1,(R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u84 84),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨bk113.2.1.1.1.2.1,(R (zp true [26,41,61] [] 0 0 (by decide)) u91 91),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3357,(zp false [9,30,54] [] 0 0 (by decide)),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 39 2 (by decide)),(zp false [18,23,53] [] 0 0 (by decide)),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z1195,(R (zp true [7,13,55] [] 0 0 (by decide)) u78 78),Z1195,Z1195⟩,⟨Z2090,(R (R (zp true [14,19,26] [] 0 0 (by decide)) u84 84) u91 91),Z2090,Z2090⟩,⟨Z2835,(zp false [9,20] [40] 1 0 (by decide)),Z2835,Z2835⟩⟩,⟨⟨Z333,(R (zp true [7,11] [16] 1 0 (by decide)) u76 76),(zp false [23,29,33] [] 0 0 (by decide)),Z333⟩,⟨Z1503,(R (R (zp true [11,13,22] [] 0 0 (by decide)) u76 76) u78 78),Z1503,Z1503⟩,⟨(R u124 bk107.2.1.2.2.2.2 124),(R (R (zp true [19,26,28] [] 0 0 (by decide)) u84 84) u91 91),(R u124 bk107.2.1.2.2.2.2 124),(R u124 bk107.2.1.2.2.2.2 124)⟩,⟨(R u124 Z2986 124),(zp false [3,17,18] [] 0 0 (by decide)),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),(zp false [30,53,54] [] 0 0 (by decide)),bk45.1.1.1.1.1⟩,⟨Z1743,(R (R (zp true [11,26,61] [] 0 0 (by decide)) u76 76) u91 91),Z1743,Z1743⟩,⟨bk113.1.1.1.2.1,(zp true [22,41,62] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3220,(zp false [6,39,54] [] 0 0 (by decide)),Z3220,Z3220⟩⟩,⟨⟨Z1005,(R (zp true [26,61] [32] 0 1 (by decide)) u91 91),Z1005,Z1005⟩,⟨(R u70 Z1976 70),(R (zp true [13,22,37] [] 0 0 (by decide)) u78 78),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u124 Z2671 124),(zp true [28,38,47] [] 0 0 (by decide)),(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3456,(zp false [17,18,51] [] 0 0 (by decide)),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z141,(zb 44 4 (by decide)),(zp false [18,30,54] [] 0 0 (by decide)),Z141⟩,⟨(R Z1226 u32 32),(R (zp true [7,19,35] [] 0 0 (by decide)) u84 84),(R Z1226 u32 32),(R Z1226 u32 32)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp true [14,25,62] [] 0 0 (by decide)) u90 90),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2852,(zp false [17,53] [40] 1 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨Z359,(R (R (zp true [11,19] [16] 1 0 (by decide)) u76 76) u84 84),(zp false [23,51,53] [] 0 0 (by decide)),Z359⟩,⟨(R u22 Z1528 22),(R (zp true [11,14,28] [] 0 0 (by decide)) u76 76),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨bk109.2.1.1.2.2.2,(R (zp true [19,37,47] [] 0 0 (by decide)) u84 84),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨(R u124 (R u92 Z3093 92) 124),(zp false [3,18,39] [] 0 0 (by decide)),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨(R Z772 u80 80),(zp true [14,61] [32] 0 1 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [11,37,47] [] 0 0 (by decide)) u76 76),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2522,(R (zp true [25,35,47] [] 0 0 (by decide)) u90 90),Z2522,Z2522⟩,⟨Z3264,(zp false [9,18,29] [] 0 0 (by decide)),Z3264,Z3264⟩⟩,⟨⟨(R u22 Z1100 22),(zp true [35,41] [32] 0 1 (by decide)),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2020,(R (R (zp true [13,25,62] [] 0 0 (by decide)) u78 78) u90 90),Z2020,Z2020⟩,⟨Z2734,(zp true [35,41,55] [] 0 0 (by decide)),Z2734,Z2734⟩,⟨Z3519,(zp false [17,23,24] [] 0 0 (by decide)),Z3519,Z3519⟩⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(zb 51 5 (by decide)),(zp false [20,23,63] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨Z1315,(R (R (zp true [7,25,26] [] 0 0 (by decide)) u90 90) u91 91),Z1315,Z1315⟩,⟨bk43.2.1.1.1.1,(zp true [14,37,61] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2876,(zp false [20,39] [40] 1 0 (by decide)),Z2876,Z2876⟩⟩,⟨⟨(R Z404 u80 80),(R (zp true [11,47] [32] 0 1 (by decide)) u76 76),(zp false [24,51,63] [] 0 0 (by decide)),(R Z404 u80 80)⟩,⟨Z1590,(R (R (zp true [11,19,47] [] 0 0 (by decide)) u76 76) u84 84),Z1590,Z1590⟩,⟨bk45.2.1.2.1.2.2,(R (R (zp true [22,25,26] [] 0 0 (by decide)) u90 90) u91 91),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨bk109.2.2.1.2.2.1,(zp false [3,29,39] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [22,26] [32] 0 1 (by decide)) u91 91),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1863,(R (zp true [11,55,61] [] 0 0 (by decide)) u76 76),Z1863,Z1863⟩,⟨bk113.1.2.2.1.2.2,(R (zp true [25,47,62] [] 0 0 (by decide)) u90 90),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨(R u124 Z3302 124),(zp false [9,23,54] [] 0 0 (by decide)),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z1155,(zp true [41,62] [32] 0 1 (by decide)),Z1155,Z1155⟩,⟨Z2054,(R (zp true [13,28,61] [] 0 0 (by decide)) u78 78),Z2054,Z2054⟩,⟨(R Z2783 u86 86),(zp true [37,47,62] [] 0 0 (by decide)),(R Z2783 u86 86),(R Z2783 u86 86)⟩,⟨Z3575,(zp false [17,24,63] [] 0 0 (by decide)),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zb 35 2 (by decide)),(zp false [17,53,63] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z1183,(R (zp true [7,11,62] [] 0 0 (by decide)) u76 76),Z1183,Z1183⟩,⟨Z2078,(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),Z2078,Z2078⟩,⟨Z2819,(zp true [47,55,62] [] 0 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨Z309,(zb 61 2 (by decide)),(zp false [20,53,54] [] 0 0 (by decide)),Z309⟩,⟨Z1477,(zp true [7,38,55] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨(R u107 Z2241 107),(R (zp true [19,22,38] [] 0 0 (by decide)) u84 84),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2946,(zp false [29,53] [46] 0 1 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z512,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),(zp false [29,53,54] [] 0 0 (by decide)),Z512⟩,⟨(R u96 Z1660 96),(R (R (zp true [11,25,41] [] 0 0 (by decide)) u76 76) u90 90),(R u96 Z1660 96),(R u96 Z1660 96)⟩,⟨(R u16 Z2451 16),(zp true [22,37,41] [] 0 0 (by decide)),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3201,(zp false [6,20,29] [] 0 0 (by decide)),Z3201,Z3201⟩⟩,⟨⟨(R (R Z984 u84 84) u91 91),(R (zp true [25,61] [16] 1 0 (by decide)) u90 90),(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨bk109.1.1.2.2.2.1,(R (R (zp true [13,19,35] [] 0 0 (by decide)) u78 78) u84 84),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R Z2649 u60 60),(R (zp true [26,47,62] [] 0 0 (by decide)) u91 91),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3385,(zp false [9,39,57] [] 0 0 (by decide)),Z3385,Z3385⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 41 2 (by decide)),(zp false [18,24,30] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z1199,(zp true [7,14,22] [] 0 0 (by decide)),Z1199,Z1199⟩,⟨Z2094,(R (zp true [14,19,55] [] 0 0 (by decide)) u84 84),Z2094,Z2094⟩,⟨Z2839,(zp false [17,20] [46] 0 1 (by decide)),Z2839,Z2839⟩⟩,⟨⟨Z340,(zp true [7,14] [32] 0 1 (by decide)),(zp false [23,29,54] [] 0 0 (by decide)),Z340⟩,⟨Z1510,(R (R (zp true [11,13,35] [] 0 0 (by decide)) u76 76) u78 78),Z1510,Z1510⟩,⟨bk45.1.2.2.1.2.2,(R (zp true [19,28,47] [] 0 0 (by decide)) u84 84),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨bk43.2.2.2.2.2.1,(zp false [3,17,29] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [14,25] [16] 1 0 (by decide)) u90 90),(zp false [39,53,63] [] 0 0 (by decide)),bk109.1.1.1.1.2⟩,⟨Z1768,(R (zp true [11,28,38] [] 0 0 (by decide)) u76 76),Z1768,Z1768⟩,⟨bk113.1.1.1.1.2.1,(zp true [22,55,61] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3236,(zp false [9,17,20] [] 0 0 (by decide)),Z3236,Z3236⟩⟩,⟨⟨(R u22 Z1051 22),(zp true [28,35] [32] 0 1 (by decide)),(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨(R u70 Z1984 70),(R (zp true [13,22,55] [] 0 0 (by decide)) u78 78),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨bk49.2.1.2.2.2.2,(zp true [28,41,61] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,⟨Z3488,(zp false [17,18,63] [] 0 0 (by decide)),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z161,(zb 47 1 (by decide)),(zp false [18,39,63] [] 0 0 (by decide)),Z161⟩,⟨(R u96 Z1247 96),(R (zp true [7,19,55] [] 0 0 (by decide)) u84 84),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2176,(R (zp true [14,26,61] [] 0 0 (by decide)) u91 91),Z2176,Z2176⟩,⟨Z2856,(zp false [18,20] [40] 1 0 (by decide)),Z2856,Z2856⟩⟩,⟨⟨Z363,(R (R (zp true [11,25] [16] 1 0 (by decide)) u76 76) u90 90),(zp false [24,29,30] [] 0 0 (by decide)),Z363⟩,⟨Z1538,(R (zp true [11,14,41] [] 0 0 (by decide)) u76 76),Z1538,Z1538⟩,⟨bk109.1.2.1.2.2.1,(R (zp true [19,38,47] [] 0 0 (by decide)) u84 84),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R u124 Z3099 124),(zp false [3,20,23] [] 0 0 (by decide)),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z776,(R (R (zp true [19,25] [32] 0 1 (by decide)) u84 84) u90 90),Z776,Z776⟩,⟨bk107.1.2.1.1.1,(R (zp true [11,38,41] [] 0 0 (by decide)) u76 76),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk49.1.2.1.2.1,(R (zp true [25,37,47] [] 0 0 (by decide)) u90 90),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3278,(zp false [9,20,24] [] 0 0 (by decide)),Z3278,Z3278⟩⟩,⟨⟨(R u22 Z1108 22),(zp true [37,38] [32] 0 1 (by decide)),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2038,(R (R (zp true [13,26,38] [] 0 0 (by decide)) u78 78) u91 91),Z2038,Z2038⟩,⟨(R u22 Z2750 22),(zp true [35,47,61] [] 0 0 (by decide)),(R u22 Z2750 22),(R u22 Z2750 22)⟩,⟨Z3533,(zp false [17,23,39] [] 0 0 (by decide)),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zb 54 2 (by decide)),(zp false [20,24,57] [] 0 0 (by decide)),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨Z1325,(R (zp true [7,25,55] [] 0 0 (by decide)) u90 90),Z1325,Z1325⟩,⟨bk43.2.1.1.2.1.2,(zp true [14,38,61] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z2882,(zp false [20,57] [40] 1 0 (by decide)),Z2882,Z2882⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [11,62] [16] 1 0 (by decide)) u76 76),(zp false [29,30,53] [] 0 0 (by decide)),bk65.2.2.2.2.1.2⟩,⟨(R Z1596 u32 32),(R (R (zp true [11,22,25] [] 0 0 (by decide)) u76 76) u90 90),(R Z1596 u32 32),(R Z1596 u32 32)⟩,⟨bk109.2.2.1.1.1,(R (zp true [22,25,47] [] 0 0 (by decide)) u90 90),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3169,(zp false [3,29,57] [] 0 0 (by decide)),Z3169,Z3169⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [22,41] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1877,(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),Z1877,Z1877⟩,⟨Z2574,(R (zp true [26,28,47] [] 0 0 (by decide)) u91 91),Z2574,Z2574⟩,⟨(R u96 Z3306 96),(zp false [9,24,30] [] 0 0 (by decide)),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩,⟨⟨Z1160,(zp true [47,62] [32] 0 1 (by decide)),Z1160,Z1160⟩,⟨Z2058,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z2058,Z2058⟩,⟨Z2787,(zp true [38,41,55] [] 0 0 (by decide)),Z2787,Z2787⟩,⟨Z3591,(zp false [17,29,51] [] 0 0 (by decide)),Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
