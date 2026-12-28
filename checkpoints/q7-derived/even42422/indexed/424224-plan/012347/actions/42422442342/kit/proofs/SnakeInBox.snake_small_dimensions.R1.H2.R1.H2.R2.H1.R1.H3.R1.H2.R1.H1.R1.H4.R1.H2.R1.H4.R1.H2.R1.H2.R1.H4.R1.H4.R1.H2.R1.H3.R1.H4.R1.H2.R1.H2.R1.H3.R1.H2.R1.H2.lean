import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s34621 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 17347441249) (lf 8597241167111206) (lf 3589)) (node (lf 7663276553) (lf 14182432414774) (lf 7663276553) (lf 7663276553)) (node (lf 28642218693) (lf 7472853348814888) (lf 28642218693) (lf 28642218693)) (node (lf 118467) (lf 15972892200996) (lf 118467) (lf 118467))) (node (node (lf 27015844485) (lf 202021) (lf 8386823738390578) (lf 27015844485)) (node (lf 8737020433) (lf 17484863044704) (lf 8737020433) (lf 8737020433)) (node (lf 5984022775292528652) (lf 8741140557774892) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 32407669417) (lf 7329775102217224) (lf 32407669417) (lf 32407669417))) (node (node (lf 21242377) (lf 210267) (lf 21242377) (lf 21242377)) (node (lf 17068599) (lf 8738937776406544) (lf 17068599) (lf 17068599)) (node (lf 30253882001) (lf 8740317803096122) (lf 30253882001) (lf 30253882001)) (node (lf 15195755057) (lf 17615036634124) (lf 15195755057) (lf 15195755057))) (node (node (lf 25677344399) (lf 13426105548816) (lf 25677344399) (lf 25677344399)) (node (lf 96941) (lf 8949633572697118) (lf 96941) (lf 96941)) (node (lf 31769177) (lf 8742244364378188) (lf 31769177) (lf 31769177)) (node (lf 16271069753) (lf 6697694961102868) (lf 16271069753) (lf 16271069753)))) (node (node (node (lf 99979) (lf 34560930497) (lf 14316489170986) (lf 99979)) (node (lf 15967659052196) (lf 16518895689786) (lf 15967659052196) (lf 15967659052196)) (node (lf 60658375) (lf 8953345766645800) (lf 60658375) (lf 60658375)) (node (lf 64344805) (lf 16383600024618) (lf 64344805) (lf 64344805))) (node (node (lf 44906123) (lf 203057) (lf 8598068216757304) (lf 44906123)) (node (lf 16655125669538) (lf 8736601314180112) (lf 16655125669538) (lf 16655125669538)) (node (lf 6020685853350202382) (lf 8457467897872438) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 28087851) (lf 8597649457442824) (lf 28087851) (lf 28087851))) (node (node (lf 22293011) (lf 202089) (lf 22293011) (lf 22293011)) (node (lf 33470902967) (lf 7895887229528080) (lf 33470902967) (lf 33470902967)) (node (lf 109267) (lf 7473131447949376) (lf 109267) (lf 109267)) (node (lf 67494633) (lf 13081949796364) (lf 67494633) (lf 67494633))) (node (node (lf 18979) (lf 13422887981086) (lf 18979) (lf 18979)) (node (lf 25954184863) (lf 7473126884546590) (lf 25954184863) (lf 25954184863)) (node (lf 47643) (lf 8953901428043860) (lf 47643) (lf 47643)) (node (lf 34559349433) (lf 9018628733160484) (lf 34559349433) (lf 34559349433)))) (node (node (node (lf 51718789) (lf 199555) (lf 12668289180720) (lf 51718789)) (node (lf 8200149547) (lf 16518473614912) (lf 8200149547) (lf 8200149547)) (node (lf 28104298181) (lf 8457054238831660) (lf 28104298181) (lf 28104298181)) (node (lf 27037223) (lf 17622165946428) (lf 27037223) (lf 27037223))) (node (node (lf 21378702987) (lf 211265) (lf 8177093236006972) (lf 21378702987)) (node (lf 30702137) (lf 7048713514014736) (lf 30702137) (lf 30702137)) (node (lf 10892384785) (lf 8458842287417398) (lf 10892384785) (lf 10892384785)) (node (lf 63281837) (lf 9021511193108488) (lf 63281837) (lf 63281837))) (node (node (lf 12528190825606) (lf 214393) (lf 12528190825606) (lf 12528190825606)) (node (lf 5658706694147429402) (lf 7892865451577374) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 16796599297172) (lf 8952249476235328) (lf 16796599297172) (lf 16796599297172)) (node (lf 16271067733) (lf 14312731074574) (lf 16271067733) (lf 16271067733))) (node (node (lf 15690632610948) (lf 16518888349726) (lf 15690632610948) (lf 15690632610948)) (node (lf 8740696625) (lf 8953344424468510) (lf 8740696625) (lf 8740696625)) (node (lf 17209720673434) (lf 29975139340) (lf 17209720673434) (lf 17209720673434)) (node (lf 66975467) (lf 17614231330852) (lf 66975467) (lf 66975467)))) (node (node (node (lf 43855495) (lf 197903) (lf 16792815695920) (lf 43855495)) (node (lf 62740135) (lf 15420862808142) (lf 62740135) (lf 62740135)) (node (lf 8177644761352328) (lf 8950597524426796) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 16270021193) (lf 6624438387743752) (lf 16270021193) (lf 16270021193))) (node (node (lf 2285640201) (lf 213327) (lf 2285640201) (lf 2285640201)) (node (lf 5588619561984085014) (lf 8738250581634064) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 15192072721) (lf 8950049647657018) (lf 15192072721) (lf 15192072721)) (node (lf 34288819947) (lf 22024308748) (lf 34288819947) (lf 34288819947))) (node (node (lf 41760403) (lf 209281) (lf 41760403) (lf 41760403)) (node (lf 8809037429298330) (lf 6767927609027614) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 111255) (lf 8459669337063496) (lf 111255) (lf 111255)) (node (lf 33353271) (lf 6274520420209684) (lf 33353271) (lf 33353271))) (node (node (lf 6587436581) (lf 12804923349027) (lf 6587436581) (lf 6587436581)) (node (lf 34544646841) (lf 8738253802859560) (lf 34544646841) (lf 34544646841)) (node (lf 17622443339984) (lf 15346493835284) (lf 17622443339984) (lf 17622443339984)) (node (lf 17347440239) (lf 7331290688813092) (lf 17347440239) (lf 17347440239))))) (node (node (node (node (lf 4650039322884967428) (lf 17347428929) (lf 9019865952186406) (lf 4650039322884967428)) (node (lf 5335924988247821320) (lf 16518894641206) (lf 5335924988247821320) (lf 5335924988247821320)) (node (lf 8036632798268098) (lf 7895340694935592) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 120483) (lf 14522670142502) (lf 120483) (lf 120483))) (node (node (lf 13763258682500) (lf 200999) (lf 8600953629495346) (lf 13763258682500)) (node (lf 15179469329) (lf 17488084270200) (lf 15179469329) (lf 15179469329)) (node (lf 54893259) (lf 8953896059334700) (lf 54893259) (lf 54893259)) (node (lf 33483510441) (lf 7330049980126216) (lf 33483510441) (lf 33483510441))) (node (node (lf 27955371144) (lf 211297) (lf 27955371144) (lf 27955371144)) (node (lf 16257413687) (lf 7472850127589392) (lf 16257413687) (lf 16257413687)) (node (lf 32401363601) (lf 8952248670928954) (lf 32401363601) (lf 32401363601)) (node (lf 17343763025) (lf 25517645836) (lf 17343763025) (lf 17343763025))) (node (node (lf 15281266961550) (lf 14044983498768) (lf 15281266961550) (lf 15281266961550)) (node (lf 17062723131) (lf 7472302250819614) (lf 17062723131) (lf 17062723131)) (node (lf 62041) (lf 8740320487450702) (lf 62041) (lf 62041)) (node (lf 6777925770117427256) (lf 6697969839011860) (lf 6777925770117427256) (lf 6777925770117427256)))) (node (node (node (lf 3412485) (lf 67498737) (lf 6626916852327466) (lf 3412485)) (node (lf 87595) (lf 13770118172736) (lf 87595) (lf 87595)) (node (lf 102985) (lf 7049404466883628) (lf 102985) (lf 102985)) (node (lf 117445) (lf 28369254448) (lf 117445) (lf 117445))) (node (node (lf 9434636550935556) (lf 219445) (lf 9021517635559480) (lf 9434636550935556)) (node (lf 16020019) (lf 6766963657297936) (lf 16020019) (lf 16020019)) (node (lf 32132931215) (lf 8458017653690422) (lf 32132931215) (lf 32132931215)) (node (lf 120523) (lf 7331286930716680) (lf 120523) (lf 120523))) (node (node (lf 55913093) (lf 197999) (lf 55913093) (lf 55913093)) (node (lf 33336423094) (lf 8459661820870672) (lf 33336423094) (lf 33336423094)) (node (lf 109141) (lf 8950875086690368) (lf 109141) (lf 109141)) (node (lf 124531) (lf 16380497262604) (lf 124531) (lf 124531))) (node (node (lf 84643) (lf 13424767036446) (lf 84643) (lf 84643)) (node (lf 34276212383) (lf 8950870523287582) (lf 34276212383) (lf 34276212383)) (node (lf 63051) (lf 8953905186140272) (lf 63051) (lf 63051)) (node (lf 9024343486083256) (lf 6626366291203108) (lf 9024343486083256) (lf 9024343486083256)))) (node (node (node (lf 10228231) (lf 218023) (lf 12943973445680) (lf 10228231)) (node (lf 8199099917) (lf 17480559688768) (lf 8199099917) (lf 8199099917)) (node (lf 28104298121) (lf 7261197895761964) (lf 28104298121) (lf 28104298121)) (node (lf 61197991) (lf 17623358165075) (lf 61197991) (lf 61197991))) (node (node (lf 38084231) (lf 222127) (lf 8600954971672636) (lf 38084231)) (node (lf 16009749) (lf 7893138450438160) (lf 16009749) (lf 16009749)) (node (lf 15192072783) (lf 8741141899952182) (lf 15192072783) (lf 15192072783)) (node (lf 105133) (lf 12938336279564) (lf 105133) (lf 105133))) (node (node (lf 29205) (lf 221561) (lf 29205) (lf 29205)) (node (lf 5660817893911712794) (lf 6415396690745374) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 61017) (lf 7262026287585352) (lf 61017) (lf 61017)) (node (lf 13096848487663700) (lf 9020137608869902) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 10351222039006754) (lf 17480961031198) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 33849919) (lf 6767241756432424) (lf 33849919) (lf 33849919)) (node (lf 49759) (lf 29977240588) (lf 49759) (lf 49759)) (node (lf 67499765) (lf 8386134664569892) (lf 67499765) (lf 67499765)))) (node (node (node (lf 10752519) (lf 213273) (lf 15970863194160) (lf 10752519)) (node (lf 50155151) (lf 17070130262094) (lf 50155151) (lf 50155151)) (node (lf 20748875) (lf 8458291189422124) (lf 20748875) (lf 20748875)) (node (lf 6489413298765219912) (lf 7328538151626760) (lf 6489413298765219912) (lf 6489413298765219912))) (node (node (lf 4464137) (lf 206161) (lf 4464137) (lf 4464137)) (node (lf 33200369331) (lf 7190413076100112) (lf 33200369331) (lf 33200369331)) (node (lf 30253883085) (lf 8458018190561338) (lf 30253883085) (lf 30253883085)) (node (lf 34288819919) (lf 13078728558604) (lf 34288819919) (lf 34288819919))) (node (node (lf 49100427) (lf 10877022256144) (lf 49100427) (lf 49100427)) (node (lf 8740173357) (lf 7893827524258846) (lf 8740173357) (lf 8740173357)) (node (lf 114375) (lf 8953350061613128) (lf 114375) (lf 114375)) (node (lf 65400503) (lf 9018901463585812) (lf 65400503) (lf 65400503))) (node (node (lf 7663276583) (lf 15416273426467) (lf 7663276583) (lf 7663276583)) (node (lf 34410429624) (lf 8738528680768552) (lf 34410429624) (lf 34410429624)) (node (lf 17622443339984) (lf 15349178200084) (lf 17622443339984) (lf 17622443339984)) (node (lf 6886012574028577854) (lf 9020140561659940) (lf 6886012574028577854) (lf 6886012574028577854))))) (node (node (node (node (lf 83589) (lf 17343758913) (lf 8175715893671974) (lf 83589)) (node (lf 24874667657) (lf 13426116558906) (lf 24874667657) (lf 24874667657)) (node (lf 8036632797480068) (lf 7895890450753576) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 8530729332999330) (lf 29975142442) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 13766481744516) (lf 216361) (lf 6909080904955960) (lf 13766481744516)) (node (lf 10703754299201552) (lf 6555170228419600) (lf 10703754299201552) (lf 10703754299201552)) (node (lf 106063) (lf 7894105623393334) (lf 106063) (lf 106063)) (node (lf 8742248285587624) (lf 14311925768200) (lf 8742248285587624) (lf 8742248285587624))) (node (node (lf 54600328) (lf 218465) (lf 54600328) (lf 54600328)) (node (lf 33337) (lf 7473125005498384) (lf 33337) (lf 33337)) (node (lf 8458639374389392) (lf 7191381591232576) (lf 8458639374389392) (lf 8458639374389392)) (node (lf 12956660217204816) (lf 34393317388) (lf 12956660217204816) (lf 12956660217204816))) (node (node (lf 49695) (lf 15419373043728) (lf 49695) (lf 49695)) (node (lf 8471211551) (lf 8950045889560606) (lf 8471211551) (lf 8471211551)) (node (lf 59093705) (lf 8742244632813646) (lf 59093705) (lf 59093705)) (node (lf 33485089513) (lf 8175850916707348) (lf 33485089513) (lf 33485089513)))) (node (node (node (lf 18094597) (lf 67494593) (lf 8597654020845610) (lf 18094597)) (node (lf 10492234943190562) (lf 14594341644352) (lf 10492234943190562) (lf 10492234943190562)) (node (lf 14114132549) (lf 7893829403307052) (lf 14114132549) (lf 14114132549)) (node (lf 60132005) (lf 34418262064) (lf 60132005) (lf 60132005))) (node (node (lf 9434640309819908) (lf 214327) (lf 7331431348993084) (lf 9434640309819908)) (node (lf 16016933) (lf 7470651104317456) (lf 16016933) (lf 16016933)) (node (lf 7825252091006094) (lf 8458292531599414) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 61707947) (lf 7331424369671176) (lf 61707947) (lf 61707947))) (node (node (lf 11783) (lf 216433) (lf 11783) (lf 11783)) (node (lf 95803) (lf 8953342545420304) (lf 95803) (lf 95803)) (node (lf 6128983214411523140) (lf 8739906291539008) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 64349875) (lf 17618526308364) (lf 64349875) (lf 64349875))) (node (node (lf 84517) (lf 13765814292510) (lf 84517) (lf 84517)) (node (lf 50163359) (lf 7895889108576286) (lf 50163359) (lf 50163359)) (node (lf 128735) (lf 14527762571272) (lf 128735) (lf 128735)) (node (lf 128635) (lf 9018903611069476) (lf 128635) (lf 128635)))) (node (node (node (lf 18632199) (lf 200969) (lf 15967641956400) (lf 18632199)) (node (lf 8199096845) (lf 16519569137736) (lf 8199096845) (lf 8199096845)) (node (lf 31329718981) (lf 8738941534502956) (lf 31329718981) (lf 31329718981)) (node (lf 64868007) (lf 18266200072) (lf 64868007) (lf 64868007))) (node (node (lf 54338191) (lf 206151) (lf 7331843934292030) (lf 54338191)) (node (lf 10840917301282836) (lf 6556819495873552) (lf 10840917301282836) (lf 10840917301282836)) (node (lf 15187876425) (lf 8953897401511990) (lf 15187876425) (lf 15187876425)) (node (lf 17075330663) (lf 19876816908) (lf 17075330663) (lf 17075330663))) (node (node (lf 79387) (lf 210303) (lf 79387) (lf 79387)) (node (lf 25416259227) (lf 7189452882466846) (lf 25416259227) (lf 25416259227)) (node (lf 60999) (lf 8739769926326344) (lf 60999) (lf 60999)) (node (lf 65399525) (lf 6274108103346196) (lf 65399525) (lf 65399525))) (node (node (lf 60641959) (lf 14182428744744) (lf 60641959) (lf 60641959)) (node (lf 33849917) (lf 7470929203451944) (lf 33849917) (lf 33849917)) (node (lf 115423) (lf 29980392460) (lf 115423) (lf 115423)) (node (lf 65923773) (lf 6697697108586532) (lf 65923773) (lf 65923773)))) (node (node (node (lf 19145225) (lf 220441) (lf 6697698987634738) (lf 19145225)) (node (lf 25546017934) (lf 16521157978179) (lf 25546017934) (lf 25546017934)) (node (lf 54368971) (lf 7895478670761004) (lf 54368971) (lf 54368971)) (node (lf 6489413298765205544) (lf 6485212726839304) (lf 6489413298765205544) (lf 6489413298765205544))) (node (node (lf 10884489743) (lf 218453) (lf 10884489743) (lf 10884489743)) (node (lf 24878337687) (lf 8738525459543056) (lf 24878337687) (lf 24878337687)) (node (lf 28105872017) (lf 8739768047278138) (lf 28105872017) (lf 28105872017)) (node (lf 66969323) (lf 17614231324684) (lf 66969323) (lf 66969323))) (node (node (lf 96410) (lf 11839094937616) (lf 96410) (lf 96410)) (node (lf 25953662637) (lf 6768202486936606) (lf 25953662637) (lf 25953662637)) (node (lf 126615) (lf 8458432923343948) (lf 126615) (lf 126615)) (node (lf 66973367) (lf 13076581081108) (lf 66973367) (lf 66973367))) (node (node (lf 14107824679) (lf 16515802652716) (lf 14107824679) (lf 14107824679)) (node (lf 36419) (lf 7261197358891048) (lf 36419) (lf 36419)) (node (lf 6381115388755739682) (lf 15347303339044) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 34560925375) (lf 8177090014781476) (lf 34560925375) (lf 34560925375))))) (node (node (node (node (lf 83591) (lf 67501809) (lf 12254897004586) (lf 83591)) (node (lf 31321313957) (lf 14182433463354) (lf 31321313957) (lf 31321313957)) (node (lf 19172871) (lf 8459665042096168) (lf 19172871) (lf 19172871)) (node (lf 27576869) (lf 14525355555882) (lf 27576869) (lf 27576869))) (node (node (lf 11279883) (lf 207147) (lf 8597930777802808) (lf 11279883)) (node (lf 15494707) (lf 7258857675439120) (lf 15494707) (lf 15494707)) (node (lf 6020685853485732934) (lf 7050093003833398) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 8742248285049000) (lf 6627324605788168) (lf 8742248285049000) (lf 8742248285049000))) (node (node (lf 47000211) (lf 202083) (lf 47000211) (lf 47000211)) (node (lf 62009) (lf 8950868644239376) (lf 62009) (lf 62009)) (node (lf 108115) (lf 8458018995867712) (lf 108115) (lf 108115)) (node (lf 63299305) (lf 17616110380044) (lf 63299305) (lf 63299305))) (node (node (lf 33297) (lf 17061789074960) (lf 33297) (lf 33297)) (node (lf 25954186935) (lf 7895064474849310) (lf 25954186935) (lf 25954186935)) (node (lf 48733) (lf 8741145926484052) (lf 48733) (lf 48733)) (node (lf 33484559065) (lf 6485353923890212) (lf 33484559065) (lf 33484559065)))) (node (node (node (lf 39129733) (lf 34559345345) (lf 8175716430542890) (lf 39129733)) (node (lf 49108619) (lf 15418957792832) (lf 49108619) (lf 49108619)) (node (lf 5912387943877872708) (lf 6768204365984812) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 27577927) (lf 17622164897848) (lf 27577927) (lf 27577927))) (node (node (lf 10611334663) (lf 212283) (lf 7331843665856572) (lf 10611334663)) (node (lf 30696997) (lf 8948394743058448) (lf 30696997) (lf 30696997)) (node (lf 107089) (lf 8458429970553910) (lf 107089) (lf 107089)) (node (lf 123621) (lf 9020686559381512) (lf 123621) (lf 123621))) (node (node (lf 48049811) (lf 199029) (lf 48049811) (lf 48049811)) (node (lf 16524801579) (lf 6766965536346142) (lf 16524801579) (lf 16524801579)) (node (lf 32940337813) (lf 8740318608402496) (lf 32940337813) (lf 32940337813)) (node (lf 125557) (lf 6626088460504078) (lf 125557) (lf 125557))) (node (node (lf 23264053893) (lf 14594742986782) (lf 23264053893) (lf 23264053893)) (node (lf 8950050334534814) (lf 8459663699918878) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 108187) (lf 29969360908) (lf 108187) (lf 108187)) (node (lf 128755) (lf 13078728564772) (lf 128755) (lf 128755)))) (node (node (node (lf 52236935) (lf 198925) (lf 13494268229680) (lf 52236935)) (node (lf 49633957) (lf 16520106008652) (lf 49633957) (lf 49633957)) (node (lf 31327621769) (lf 7472853885685804) (lf 31327621769) (lf 31327621769)) (node (lf 16270021223) (lf 13487288883208) (lf 16270021223) (lf 16270021223))) (node (node (lf 54337159) (lf 216393) (lf 9023168513626180) (lf 54337159)) (node (lf 93751) (lf 7260506942893072) (lf 93751) (lf 93751)) (node (lf 15187876369) (lf 7472306008916026) (lf 15187876369) (lf 15187876369)) (node (lf 12885191691914318) (lf 13488899500044) (lf 12885191691914318) (lf 12885191691914318))) (node (node (lf 81563) (lf 217471) (lf 81563) (lf 81563)) (node (lf 6697975103968410) (lf 8456090287101982) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 111315) (lf 8739907365280840) (lf 111315) (lf 111315)) (node (lf 126583) (lf 9018489146722324) (lf 126583) (lf 126583))) (node (node (lf 48057991) (lf 17065021599784) (lf 48057991) (lf 48057991)) (node (lf 33849905) (lf 8948672842192936) (lf 33849905) (lf 33849905)) (node (lf 115297) (lf 34418262028) (lf 115297) (lf 115297)) (node (lf 131773) (lf 8597653215539236) (lf 131773) (lf 131773)))) (node (node (node (lf 22720877191) (lf 218399) (lf 8597655094587442) (lf 22720877191)) (node (lf 31993711758) (lf 16522790363232) (lf 31993711758) (lf 31993711758)) (node (lf 105037) (lf 8458840945240108) (lf 105037) (lf 105037)) (node (lf 33481412297) (lf 9018487536109576) (lf 33481412297) (lf 33481412297))) (node (node (lf 12853773) (lf 214359) (lf 12853773) (lf 12853773)) (node (lf 8668024526163094) (lf 7261194137665552) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 30253882057) (lf 8458430507424826) (lf 30253882057) (lf 30253882057)) (node (lf 66969295) (lf 12667215434764) (lf 66969295) (lf 66969295))) (node (node (lf 8138255) (lf 12801167619088) (lf 8138255) (lf 8138255)) (node (lf 96955) (lf 7471889933956126) (lf 96955) (lf 96955)) (node (lf 23374409) (lf 8951426453121100) (lf 23374409) (lf 23374409)) (node (lf 17345867381) (lf 6486176410133524) (lf 17345867381) (lf 17345867381))) (node (node (lf 14105727525) (lf 13425310200886) (lf 14105727525) (lf 14105727525)) (node (lf 100933) (lf 8738940997632040) (lf 100933) (lf 100933)) (node (lf 117443) (lf 15348377084964) (lf 117443) (lf 117443)) (node (lf 9024755801373886) (lf 12941557522470) (lf 9024755801373886) (lf 9024755801373886)))))) (node (node (node (node (node (lf 5639) (lf 17347441217) (lf 6627328632320038) (lf 5639)) (node (lf 14107828777) (lf 15417633194038) (lf 14107828777) (lf 14107828777)) (node (lf 30791799493) (lf 7895065817026600) (lf 30791799493) (lf 30791799493)) (node (lf 118435) (lf 16795915315236) (lf 118435) (lf 118435))) (node (node (lf 27022135941) (lf 207141) (lf 8597929972496434) (lf 27022135941)) (node (lf 15183667757) (lf 17074693664880) (lf 15183667757) (lf 15183667757)) (node (lf 11686719445829644) (lf 8952246791880748) (lf 11686719445829644) (lf 11686719445829644)) (node (lf 33481411241) (lf 8174200038640648) (lf 33481411241) (lf 33481411241))) (node (node (lf 10884489737) (lf 212315) (lf 10884489737) (lf 10884489737)) (node (lf 29239) (lf 8950044010512400) (lf 29239) (lf 29239)) (node (lf 32401365649) (lf 8951424037201978) (lf 32401365649) (lf 32401365649)) (node (lf 17343766097) (lf 23903887372) (lf 17343766097) (lf 17343766097))) (node (node (lf 15277104901262) (lf 13763241608720) (lf 15277104901262) (lf 15277104901262)) (node (lf 97855) (lf 7050089782607902) (lf 97855) (lf 97855)) (node (lf 49753) (lf 8953350598484044) (lf 49753) (lf 49753)) (node (lf 17345860153) (lf 8175438599843860) (lf 17345860153) (lf 17345860153)))) (node (node (node (lf 83603) (lf 34560926433) (lf 16790399770666) (lf 83603)) (node (lf 15965644998792) (lf 17067437518906) (lf 15965644998792) (lf 15965644998792)) (node (lf 52792967) (lf 8953895522463784) (lf 52792967) (lf 52792967)) (node (lf 61196997) (lf 16795916888106) (lf 61196997) (lf 61196997))) (node (node (lf 53302923) (lf 207153) (lf 9020280684969016) (lf 53302923)) (node (lf 16654588003474) (lf 8947707548285968) (lf 16654588003474) (lf 16654588003474)) (node (lf 32132931275) (lf 8738942876680246) (lf 32132931275) (lf 32132931275)) (node (lf 12745141264356394) (lf 9019861925654536) (lf 12745141264356394) (lf 12745141264356394))) (node (node (lf 22292997) (lf 207209) (lf 22292997) (lf 22292997)) (node (lf 33468804777) (lf 8458837187143696) (lf 33468804777) (lf 33468804777)) (node (lf 108227) (lf 7895343916161088) (lf 108227) (lf 108227)) (node (lf 63296209) (lf 13494268229644) (lf 63296209) (lf 63296209))) (node (node (lf 20003) (lf 11841668929566) (lf 20003) (lf 20003)) (node (lf 34276212407) (lf 7895339352758302) (lf 34276212407) (lf 34276212407)) (node (lf 42571) (lf 8742247048732768) (lf 42571) (lf 42571)) (node (lf 33481405113) (lf 11704335356964) (lf 33481405113) (lf 33481405113)))) (node (node (node (lf 51726981) (lf 201607) (lf 12943168136240) (lf 51726981)) (node (lf 6588487181) (lf 16518897262656) (lf 6588487181) (lf 6588487181)) (node (lf 31325523653) (lf 8949635451745324) (lf 31325523653) (lf 31325523653)) (node (lf 62771943) (lf 15971288404030) (lf 62771943) (lf 62771943))) (node (node (lf 38084235) (lf 213313) (lf 8388199470112828) (lf 38084235)) (node (lf 14961173) (lf 7189451003418640) (lf 14961173) (lf 14961173)) (node (lf 13040393801) (lf 8740317266225206) (lf 13040393801) (lf 13040393801)) (node (lf 117453) (lf 8389841758244872) (lf 117453) (lf 117453))) (node (node (lf 11785) (lf 215971) (lf 11785) (lf 11785)) (node (lf 5660817894048293930) (lf 8455815409192990) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 8599858840176788) (lf 8742242753765440) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 31779429) (lf 6909075267811342) (lf 31779429) (lf 31779429))) (node (node (lf 15691169481860) (lf 17064349200414) (lf 15691169481860) (lf 15691169481860)) (node (lf 17071673) (lf 8953894180286494) (lf 17071673) (lf 17071673)) (node (lf 25475669) (lf 55336972) (lf 25475669) (lf 25475669)) (node (lf 66975419) (lf 6486178557617188) (lf 66975419) (lf 66975419)))) (node (node (node (lf 52252295) (lf 206095) (lf 17617452562480) (lf 52252295)) (node (lf 50157199) (lf 16520374444110) (lf 50157199) (lf 50157199)) (node (lf 8177645701663880) (lf 7262022529488940) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 16270021161) (lf 7328125834763272) (lf 16270021161) (lf 16270021161))) (node (node (lf 4464141) (lf 215375) (lf 4464141) (lf 4464141)) (node (lf 25684176563) (lf 8949356815739920) (lf 25684176563) (lf 25684176563)) (node (lf 6056785156821782544) (lf 7261749530628154) (lf 6056785156821782544) (lf 6056785156821782544)) (node (lf 63299307) (lf 12254091692044) (lf 63299307) (lf 63299307))) (node (node (lf 41760395) (lf 21915272720) (lf 41760395) (lf 41760395)) (node (lf 8809174868251802) (lf 7049402587835422) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 108231) (lf 8741144315871304) (lf 108231) (lf 108231)) (node (lf 65400563) (lf 6485626654315540) (lf 65400563) (lf 65400563))) (node (node (lf 7661178405) (lf 12804925715500) (lf 7661178405) (lf 7661178405)) (node (lf 25953925304) (lf 6768203829113896) (lf 25953925304) (lf 25953925304)) (node (lf 30257295568) (lf 14522665423892) (lf 30257295568) (lf 30257295568)) (node (lf 17347436095) (lf 8175715625236516) (lf 17347436095) (lf 17347436095))))) (node (node (node (node (lf 69253) (lf 17345864289) (lf 6697972254930982) (lf 69253)) (node (lf 24874667685) (lf 17068650459190) (lf 24874667685) (lf 24874667685)) (node (lf 7473132551373956) (lf 8458290652551208) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 124611) (lf 15349719791654) (lf 124611) (lf 124611))) (node (node (lf 7048438653193348) (lf 202023) (lf 9023166097707058) (lf 7048438653193348)) (node (lf 10700453749739536) (lf 5921851526102032) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 53843653) (lf 6768205708162102) (lf 53843653) (lf 53843653)) (node (lf 32407655081) (lf 12662652035080) (lf 32407655081) (lf 32407655081))) (node (node (lf 27955371144) (lf 213345) (lf 27955371144) (lf 27955371144)) (node (lf 14970409) (lf 8458012553416720) (lf 14970409) (lf 14970409)) (node (lf 32405562001) (lf 8742241948459066) (lf 32405562001) (lf 32405562001)) (node (lf 17343762993) (lf 27938283532) (lf 17343762993) (lf 17343762993))) (node (node (lf 7824008685366414) (lf 15412515325456) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 8740695583) (lf 7894514719031326) (lf 8740695583) (lf 8740695583)) (node (lf 59093717) (lf 8951426721556558) (lf 59093717) (lf 59093717)) (node (lf 6777679273082794040) (lf 8597925945964564) (lf 6777679273082794040) (lf 6777679273082794040)))) (node (node (node (lf 9703941) (lf 67498721) (lf 8597241703982122) (lf 9703941)) (node (lf 7930664459) (lf 14044585826368) (lf 7930664459) (lf 7930664459)) (node (lf 14112034373) (lf 7190141956287532) (lf 14112034373) (lf 14112034373)) (node (lf 117413) (lf 29979867184) (lf 117413) (lf 117413))) (node (node (lf 4830535838627795972) (lf 220469) (lf 9023166903013432) (lf 4830535838627795972)) (node (lf 14968357) (lf 7048438636105744) (lf 14968357) (lf 14968357)) (node (lf 32132404879) (lf 8739492632498230) (lf 32132404879) (lf 32132404879)) (node (lf 120491) (lf 8175711867140104) (lf 120491) (lf 120491))) (node (node (lf 28493292676) (lf 209263) (lf 28493292676) (lf 28493292676)) (node (lf 33334586536) (lf 8741136799678480) (lf 33334586536) (lf 33334586536)) (node (lf 15727897157) (lf 7473268886903872) (lf 15727897157) (lf 15727897157)) (node (lf 30729779) (lf 16792815695884) (lf 30729779) (lf 30729779))) (node (node (lf 85667) (lf 13425303909406) (lf 85667) (lf 85667)) (node (lf 25684700831) (lf 7895476791712798) (lf 25684700831) (lf 25684700831)) (node (lf 63003) (lf 28364553770) (lf 63003) (lf 63003)) (node (lf 8777846451450040) (lf 6696735035905060) (lf 8777846451450040) (lf 8777846451450040)))) (node (node (node (lf 18616839) (lf 220075) (lf 13081412923440) (lf 18616839)) (node (lf 8200149541) (lf 17480969944128) (lf 8200149541) (lf 8200149541)) (node (lf 31325523593) (lf 7472304129867820) (lf 31325523593) (lf 31325523593)) (node (lf 64872167) (lf 17624188387438) (lf 64872167) (lf 64872167))) (node (node (lf 27821153927) (lf 198981) (lf 9023167439884348) (lf 27821153927)) (node (lf 30702117) (lf 8456088408053776) (lf 30702117) (lf 30702117)) (node (lf 13040393745) (lf 8952248134058038) (lf 13040393745) (lf 13040393745)) (node (lf 16524141238444) (lf 14312731057164) (lf 16524141238444) (lf 16524141238444))) (node (node (lf 14952969) (lf 199555) (lf 14952969) (lf 14952969)) (node (lf 25685227187) (lf 6556134180149278) (lf 25685227187) (lf 25685227187)) (node (lf 45591) (lf 7473132521691208) (lf 45591) (lf 45591)) (node (lf 65399539) (lf 8600948797657102) (lf 65399539) (lf 65399539))) (node (node (lf 10351220159693830) (lf 13423427475496) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 17070649) (lf 7048716735240232) (lf 17070649) (lf 17070649)) (node (lf 48719) (lf 28369254412) (lf 48719) (lf 48719)) (node (lf 131835) (lf 8597240898675748) (lf 131835) (lf 131835)))) (node (node (node (lf 19141127) (lf 214297) (lf 17623358165040) (lf 19141127)) (node (lf 62750375) (lf 17482447125582) (lf 62750375) (lf 62750375)) (node (lf 28088907) (lf 8739766168229932) (lf 28088907) (lf 28088907)) (node (lf 6489413298765219880) (lf 5851894024521736) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 6581132809) (lf 211285) (lf 6581132809) (lf 6581132809)) (node (lf 25684176551) (lf 7471888054907920) (lf 25684176551) (lf 25684176551)) (node (lf 28105874065) (lf 8739493169369146) (lf 28105874065) (lf 28105874065)) (node (lf 66970351) (lf 14315683858444) (lf 66970351) (lf 66970351))) (node (node (lf 49624725) (lf 13421542128656) (lf 49624725) (lf 49624725)) (node (lf 16021037) (lf 8456777481874462) (lf 16021037) (lf 16021037)) (node (lf 114327) (lf 8953899817431112) (lf 114327) (lf 114327)) (node (lf 66973427) (lf 12251944214548) (lf 66973427) (lf 66973427))) (node (node (lf 6587436553) (lf 15416291016748) (lf 6587436553) (lf 6587436553)) (node (lf 34410428600) (lf 8949634914874408) (lf 34410428600) (lf 34410428600)) (node (lf 52837) (lf 14525081352212) (lf 52837) (lf 52837)) (node (lf 6886012574026480702) (lf 8175853064191012) (lf 6886012574026480702) (lf 6886012574026480702))))) (node (node (node (node (lf 99973) (lf 13519680637550656) (lf 8386822127777830) (lf 99973)) (node (lf 31321313959) (lf 13768902611002) (lf 31321313959) (lf 31321313959)) (node (lf 101959) (lf 8458840408369192) (lf 101959) (lf 101959)) (node (lf 117349) (lf 14523744937002) (lf 117349) (lf 117349))) (node (node (lf 71179) (lf 197931) (lf 7331293373167672) (lf 71179)) (node (lf 10703754299199504) (lf 6766276462525456) (lf 10703754299199504) (lf 10703754299199504)) (node (lf 14919441935) (lf 8457055581008950) (lf 14919441935) (lf 14919441935)) (node (lf 8460291869348008) (lf 15961199501320) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 4938833749578622995) (lf 220075) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 31752761) (lf 7895337473710096) (lf 31752761) (lf 31752761)) (node (lf 8459670569719952) (lf 7261750335934528) (lf 8459670569719952) (lf 8459670569719952)) (node (lf 12956660217192496) (lf 12668289180684) (lf 12956660217192496) (lf 12956660217192496))) (node (node (lf 17055249) (lf 16514589712400) (lf 17055249) (lf 17055249)) (node (lf 17062196791) (lf 7191377027829790) (lf 17062196791) (lf 17062196791)) (node (lf 65389273) (lf 8953350866919502) (lf 65389273) (lf 65389273)) (node (lf 33485089465) (lf 8598063384919060) (lf 33485089465) (lf 33485089465)))) (node (node (node (lf 9710085) (lf 67486401) (lf 9019866489057322) (lf 9710085)) (node (lf 10492233063875594) (lf 14594751899712) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 10890807817) (lf 8456779360922668) (lf 10890807817) (lf 10890807817)) (node (lf 118375) (lf 14525089216562) (lf 118375) (lf 118375))) (node (node (lf 73231) (lf 217399) (lf 8175856285416508) (lf 73231)) (node (lf 16016917) (lf 7892863572529168) (lf 16016917) (lf 16016917)) (node (lf 8389164252632206) (lf 8739767510407222) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 123627) (lf 7331836686534664) (lf 123627) (lf 123627))) (node (node (lf 28183) (lf 218023) (lf 28183) (lf 28183)) (node (lf 8471737907) (lf 8953892301238288) (lf 8471737907) (lf 8471737907)) (node (lf 6128138514200037396) (lf 8951012525644864) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 64874163) (lf 17620136927244) (lf 64874163) (lf 64874163))) (node (node (lf 11817509) (lf 13770109259806) (lf 11817509) (lf 11817509)) (node (lf 66944695) (lf 8458839066191902) (lf 66944695) (lf 66944695)) (node (lf 114331) (lf 15352396292104) (lf 114331) (lf 114331)) (node (lf 33355371) (lf 12254091698212) (lf 33355371) (lf 33355371)))) (node (node (node (lf 37556871) (lf 201993) (lf 16792278822960) (lf 37556871)) (node (lf 25412589221) (lf 17069324955720) (lf 25412589221) (lf 25412589221)) (node (lf 29178038921) (lf 8950047768608812) (lf 29178038921) (lf 29178038921)) (node (lf 60657319) (lf 12662652016648) (lf 60657319) (lf 60657319))) (node (node (lf 41754251) (lf 211273) (lf 8177093504442430) (lf 41754251)) (node (lf 10844766130430996) (lf 6767925729979408) (lf 10844766130430996) (lf 10844766130430996)) (node (lf 10891858449) (lf 7050093540704314) (lf 10891858449) (lf 10891858449)) (node (lf 17075330639) (lf 12251944200204) (lf 17075330639) (lf 17075330639))) (node (node (lf 15482395) (lf 211867) (lf 15482395) (lf 15482395)) (node (lf 25684694683) (lf 7259821627168798) (lf 25684694683) (lf 25684694683)) (node (lf 36375) (lf 8950876160432200) (lf 36375) (lf 36375)) (node (lf 65399509) (lf 6485214337452052) (lf 65399509) (lf 65399509))) (node (node (lf 24606232199) (lf 15415754145832) (lf 24606232199) (lf 24606232199)) (node (lf 17068593) (lf 7893141671663656) (lf 17068593) (lf 17068593)) (node (lf 114383) (lf 32804497420) (lf 114383) (lf 114383)) (node (lf 128701) (lf 7331015810904100) (lf 128701) (lf 128701)))) (node (node (node (lf 9808650761) (lf 210207) (lf 7331017689952306) (lf 9808650761)) (node (lf 31993713830) (lf 16521179750484) (lf 31993713830) (lf 31993713830)) (node (lf 53843595) (lf 8739903607184428) (lf 53843595) (lf 53843595)) (node (lf 6489413298764681256) (lf 6625950216243208) (lf 6489413298764681256) (lf 6489413298764681256))) (node (node (lf 4463113) (lf 221525) (lf 4463113) (lf 4463113)) (node (lf 25683650215) (lf 8949631693648912) (lf 25683650215) (lf 25683650215)) (node (lf 32405562063) (lf 8950874281383994) (lf 32405562063) (lf 32405562063)) (node (lf 34288291535) (lf 12941557517324) (lf 34288291535) (lf 34288291535))) (node (node (lf 49362068) (lf 13423421184016) (lf 49362068) (lf 49362068)) (node (lf 50690747) (lf 7049677465744414) (lf 50690747) (lf 50690747)) (node (lf 8670640303869078) (lf 7895895282591820) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 64868023) (lf 13488899514388) (lf 64868023) (lf 64868023))) (node (node (lf 14103629321) (lf 16518892019756) (lf 14103629321) (lf 14103629321)) (node (lf 101059) (lf 7472303592996904) (lf 101059) (lf 101059)) (node (lf 118501) (lf 28362956836) (lf 118501) (lf 118501)) (node (lf 9024756340350174) (lf 9023988852385828) (lf 9024756340350174) (lf 9024756340350174))))) (node (node (node (node (lf 99975) (lf 67501793) (lf 12667215437866) (lf 99975)) (node (lf 31317117577) (lf 14594750326842) (lf 31317117577) (lf 31317117577)) (node (lf 20745735) (lf 8741140020903976) (lf 20745735) (lf 20745735)) (node (lf 30722597) (lf 14526160865322) (lf 30722597) (lf 30722597))) (node (node (lf 40705675) (lf 208171) (lf 9020143246014520) (lf 40705675)) (node (lf 15492627) (lf 7469963909544976) (lf 15492627) (lf 15492627)) (node (lf 6020121941324106766) (lf 7190830493237302) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 120427) (lf 6908799584595976) (lf 120427) (lf 120427))) (node (node (lf 47001235) (lf 207203) (lf 47001235) (lf 47001235)) (node (lf 31752761) (lf 7473262444452880) (lf 31752761) (lf 31752761)) (node (lf 43603) (lf 8739493974675520) (lf 43603) (lf 43603)) (node (lf 63299281) (lf 12943973445644) (lf 63299281) (lf 63299281))) (node (node (lf 49681) (lf 17068640497680) (lf 49681) (lf 49681)) (node (lf 50691771) (lf 8458014432464926) (lf 50691771) (lf 50691771)) (node (lf 47699) (lf 8952252160589908) (lf 47699) (lf 47699)) (node (lf 33484559033) (lf 6626091413294116) (lf 33484559033) (lf 33484559033)))) (node (node (node (lf 43324037) (lf 34557248193) (lf 8386822664648746) (lf 43324037)) (node (lf 8245948021818506) (lf 15419385626688) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 5911824443228325896) (lf 7049679344792620) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 27577895) (lf 17617452574268) (lf 27577895) (lf 27577895))) (node (node (lf 9501844199707654) (lf 198973) (lf 8176268602279996) (lf 9501844199707654)) (node (lf 30696981) (lf 6415394811697168) (lf 30696981) (lf 30696981)) (node (lf 10892384841) (lf 8739904949361718) (lf 10892384841) (lf 10892384841)) (node (lf 63294157) (lf 8177086256685064) (lf 63294157) (lf 63294157))) (node (node (lf 41758343) (lf 203659) (lf 41758343) (lf 41758343)) (node (lf 8471209515) (lf 7048440515153950) (lf 8471209515) (lf 8471209515)) (node (lf 32939281045) (lf 8951424842508352) (lf 32939281045) (lf 32939281045)) (node (lf 16271074901) (lf 6274519614903310) (lf 16271074901) (lf 16271074901))) (node (node (lf 11842341913732) (lf 15415081746462) (lf 11842341913732) (lf 11842341913732)) (node (lf 98881) (lf 8741138678726686) (lf 98881) (lf 98881)) (node (lf 128715) (lf 28362950668) (lf 128715) (lf 128715)) (node (lf 128747) (lf 14315683864612) (lf 128747) (lf 128747)))) (node (node (node (lf 39657095) (lf 199949) (lf 14318905096240) (lf 39657095)) (node (lf 25278370980) (lf 17069861826636) (lf 25278370980) (lf 25278370980)) (node (lf 8177645701663940) (lf 7895066353897516) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 16267923017) (lf 14311925749768) (lf 16267923017) (lf 16267923017))) (node (node (lf 54345359) (lf 212301) (lf 8389851421921360) (lf 54345359)) (node (lf 8470160935) (lf 7471613176998928) (lf 8470160935) (lf 8470160935)) (node (lf 15192072777) (lf 7894518477127738) (lf 15192072777) (lf 15192072777)) (node (lf 12886153900119118) (lf 16787446966284) (lf 12886153900119118) (lf 12886153900119118))) (node (node (lf 79507) (lf 219519) (lf 79507) (lf 79507)) (node (lf 8809175004832938) (lf 8737565265909790) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 114393) (lf 8458844703336520) (lf 114393) (lf 114393)) (node (lf 33354359) (lf 6274245542300692) (lf 33354359) (lf 33354359))) (node (node (lf 60649127) (lf 17068646789160) (lf 60649127) (lf 60649127)) (node (lf 5769115597764849712) (lf 6767928951204904) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 33866321) (lf 15346492262414) (lf 33866321) (lf 33866321)) (node (lf 125629) (lf 9019865683750948) (lf 125629) (lf 125629)))) (node (node (node (lf 27015844487) (lf 220447) (lf 9019867562799154) (lf 27015844487)) (node (lf 8737020457) (lf 17072537792608) (lf 8737020457) (lf 8737020457)) (node (lf 10354461197) (lf 8740315924047916) (lf 10354461197) (lf 10354461197)) (node (lf 33481412265) (lf 11425699351560) (lf 33481412265) (lf 33481412265))) (node (node (lf 21242381) (lf 217431) (lf 21242381) (lf 21242381)) (node (lf 8668436978551958) (lf 7472300371771408) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 32401365705) (lf 8739905486232634) (lf 32401365705) (lf 32401365705)) (node (lf 8953355324476622) (lf 12942094390284) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 16530959) (lf 13425300239376) (lf 16530959) (lf 16530959)) (node (lf 50690733) (lf 7894102402167838) (lf 50690733) (lf 50690733)) (node (lf 31765077) (lf 8459669873934412) (lf 31765077) (lf 31765077)) (node (lf 17345867369) (lf 6697282644239380) (lf 17345867369) (lf 17345867369))) (node (node (lf 7661177353) (lf 13218609922102) (lf 7661177353) (lf 7661177353)) (node (lf 11428729413) (lf 8950047231737896) (lf 11428729413) (lf 11428729413)) (node (lf 117411) (lf 15349182394404) (lf 117411) (lf 117411)) (node (lf 8989227831901374) (lf 14315952300070) (lf 8989227831901374) (lf 8989227831901374)))))) (node (node (node (node (node (lf 34311) (lf 17347437153) (lf 7331016079339558) (lf 34311)) (node (lf 14105727497) (lf 15419383005238) (lf 14105727497) (lf 14105727497)) (node (lf 28641168005) (lf 8739490753450024) (lf 28641168005) (lf 28641168005)) (node (lf 124651) (lf 16797525927972) (lf 124651) (lf 124651))) (node (node (lf 27022140041) (lf 208165) (lf 9020142440708146) (lf 27022140041)) (node (lf 15179471377) (lf 17487002139760) (lf 15179471377) (lf 15179471377)) (node (lf 11687544482993164) (lf 8742240069410860) (lf 11687544482993164) (lf 11687544482993164)) (node (lf 31332864681) (lf 9018624975064072) (lf 31332864681) (lf 31332864681))) (node (node (lf 28089589385) (lf 218459) (lf 28089589385) (lf 28089589385)) (node (lf 31748663) (lf 7191375148781584) (lf 31748663) (lf 31748663)) (node (lf 32405562057) (lf 8459667458015290) (lf 32405562057) (lf 32405562057)) (node (lf 17343766065) (lf 24710766604) (lf 17343766065) (lf 17343766065))) (node (node (lf 15281266963606) (lf 13770105589776) (lf 15281266963606) (lf 15281266963606)) (node (lf 8740697655) (lf 7190827272011806) (lf 8740697655) (lf 8740697655)) (node (lf 31765065) (lf 8953900354302028) (lf 31765065) (lf 31765065)) (node (lf 6777925770117435480) (lf 8597651068055572) (lf 6777925770117435480) (lf 6777925770117435480)))) (node (node (node (lf 99987) (lf 34560926401) (lf 17615036637226) (lf 99987)) (node (lf 15967659052168) (lf 17068651507770) (lf 15967659052168) (lf 15967659052168)) (node (lf 60661447) (lf 6556823253969964) (lf 60661447) (lf 60661447)) (node (lf 61196965) (lf 17620550615082) (lf 61196965) (lf 61196965))) (node (node (lf 10346570253) (lf 211253) (lf 9020693001832504) (lf 10346570253)) (node (lf 16655124874386) (lf 6063276210278416) (lf 16655124874386) (lf 16655124874386)) (node (lf 28105873039) (lf 8950049110786102) (lf 28105873039) (lf 28105873039)) (node (lf 122603) (lf 6697968228399112) (lf 122603) (lf 122603))) (node (node (lf 43541) (lf 209257) (lf 43541) (lf 43541)) (node (lf 33470902953) (lf 8740312165951504) (lf 33470902953) (lf 33470902953)) (node (lf 124627) (lf 8458293873776704) (lf 124627) (lf 124627)) (node (lf 34557252305) (lf 14318905096204) (lf 34557252305) (lf 34557252305))) (node (node (lf 22051) (lf 13423424854046) (lf 22051) (lf 22051)) (node (lf 50691743) (lf 8458289310373918) (lf 50691743) (lf 50691743)) (node (lf 63059) (lf 8953353282838624) (lf 63059) (lf 63059)) (node (lf 9024343486091480) (lf 6274522567693348) (lf 9024343486091480) (lf 9024343486091480)))) (node (node (node (lf 69127) (lf 203659) (lf 16791473513520) (lf 69127)) (node (lf 8199099941) (lf 17068242825280) (lf 8199099941) (lf 8199099941)) (node (lf 27030030985) (lf 7050091661656108) (lf 27030030985) (lf 27030030985)) (node (lf 64869095) (lf 15972899016766) (lf 64869095) (lf 64869095))) (node (node (lf 27821153931) (lf 215361) (lf 9021518172430396) (lf 27821153931)) (node (lf 30700069) (lf 7259819748120592) (lf 30700069) (lf 30700069)) (node (lf 15187877449) (lf 8951423500331062) (lf 15187877449) (lf 15187877449)) (node (lf 117421) (lf 9023160460562440) (lf 117421) (lf 117421))) (node (node (lf 29207) (lf 217465) (lf 29207) (lf 29207)) (node (lf 5660817894048293914) (lf 8737290388000798) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 16796195850388) (lf 8953348987871296) (lf 16796195850388) (lf 16796195850388)) (node (lf 31779413) (lf 7331287736023054) (lf 31779413) (lf 31779413))) (node (node (lf 85543) (lf 17068644167710) (lf 85543) (lf 85543)) (node (lf 17071665) (lf 6415398032922664) (lf 17071665) (lf 17071665)) (node (lf 25475661) (lf 58482700) (lf 25475661) (lf 25475661)) (node (lf 65922747) (lf 6626916047021092) (lf 65922747) (lf 65922747)))) (node (node (node (lf 6977933276680327) (lf 212243) (lf 14319173532720) (lf 6977933276680327)) (node (lf 62750379) (lf 17070110579747) (lf 62750379) (lf 62750379)) (node (lf 8177645701662856) (lf 7473128763594796) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 15194165801) (lf 6484113215203336) (lf 15194165801) (lf 15194165801))) (node (node (lf 6581132813) (lf 216399) (lf 6581132813) (lf 6581132813)) (node (lf 24878343847) (lf 6768200607888400) (lf 24878343847) (lf 24878343847)) (node (lf 6056785156821258256) (lf 7472855764734010) (lf 6056785156821258256) (lf 6056785156821258256)) (node (lf 34288819943) (lf 12666410125324) (lf 34288819943) (lf 34288819943))) (node (node (lf 49102491) (lf 26222821411) (lf 49102491) (lf 49102491)) (node (lf 96829) (lf 7190140077239326) (lf 96829) (lf 96829)) (node (lf 126675) (lf 8952250549977160) (lf 126675) (lf 126675)) (node (lf 66974455) (lf 6907839122527252) (lf 66974455) (lf 66974455))) (node (node (lf 5513169417) (lf 13217267744812) (lf 5513169417) (lf 5513169417)) (node (lf 17618139969720) (lf 7049678807921704) (lf 17618139969720) (lf 17618139969720)) (node (lf 34418834648) (lf 29969375252) (lf 34418834648) (lf 34418834648)) (node (lf 17076903487) (lf 8386821859342372) (lf 17076903487) (lf 17076903487))))) (node (node (node (node (lf 71301) (lf 17345864257) (lf 6909078489036838) (lf 71301)) (node (lf 22726658697) (lf 17480967322678) (lf 22726658697) (lf 22726658697)) (node (lf 8036082504795268) (lf 8739765631359016) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 124579) (lf 15349988228134) (lf 124579) (lf 124579))) (node (node (lf 13766479907972) (lf 207143) (lf 9023990731434034) (lf 13766479907972)) (node (lf 10703754299201576) (lf 6062589015505936) (lf 10703754299201576) (lf 10703754299201576)) (node (lf 54893253) (lf 7260786921075766) (lf 54893253) (lf 54893253)) (node (lf 33481396905) (lf 12937530990600) (lf 33481396905) (lf 33481396905))) (node (node (lf 54600334) (lf 215393) (lf 54600334) (lf 54600334)) (node (lf 16255315497) (lf 8739487532224528) (lf 16255315497) (lf 16255315497)) (node (lf 8459670569720008) (lf 8953348182564922) (lf 8459670569720008) (lf 8459670569720008)) (node (lf 15194169905) (lf 31165800460) (lf 15194169905) (lf 15194169905))) (node (node (lf 15889) (lf 15415078076432) (lf 15889) (lf 15889)) (node (lf 17062723127) (lf 8457464676646942) (lf 17062723127) (lf 17062723127)) (node (lf 56994505) (lf 8459670142369870) (lf 56994505) (lf 56994505)) (node (lf 6777925770114281528) (lf 9020138414176276) (lf 6777925770114281528) (lf 6777925770114281528)))) (node (node (node (lf 18092549) (lf 67498689) (lf 9019454172193834) (lf 18092549)) (node (lf 14376786475) (lf 14044996081728) (lf 14376786475) (lf 14376786475)) (node (lf 9816541705) (lf 7260510700989484) (lf 9816541705) (lf 9816541705)) (node (lf 64342725) (lf 32807643184) (lf 64342725) (lf 64342725))) (node (node (lf 9434640309819914) (lf 210231) (lf 9023991536740408) (lf 9434640309819914)) (node (lf 14968341) (lf 7189176125509648) (lf 14968341) (lf 14968341)) (node (lf 32132402831) (lf 8950598866604086) (lf 32132402831) (lf 32132402831)) (node (lf 65920747) (lf 8386818101245960) (lf 65920747) (lf 65920747))) (node (node (lf 77335) (lf 211313) (lf 77335) (lf 77335)) (node (lf 17068248624296) (lf 8952243033784336) (lf 17068248624296) (lf 17068248624296)) (node (lf 12504566293) (lf 7895481355115584) (lf 12504566293) (lf 12504566293)) (node (lf 6669628066400871474) (lf 17617452562444) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 87715) (lf 13216058474526) (lf 87715) (lf 87715)) (node (lf 50165407) (lf 8458426749328414) (lf 50165407) (lf 50165407)) (node (lf 6237280849675981850) (lf 14522662278152) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 9024343482937528) (lf 7330053738222628) (lf 9024343482937528) (lf 9024343482937528)))) (node (node (node (lf 10231303) (lf 222127) (lf 13493731356720) (lf 10231303)) (node (lf 6588484109) (lf 14045667956808) (lf 6588484109) (lf 6588484109)) (node (lf 31327621829) (lf 7894516598079532) (lf 31327621829) (lf 31327621829)) (node (lf 62770887) (lf 9776422983688) (lf 62770887) (lf 62770887))) (node (node (lf 41755279) (lf 200005) (lf 9023579756747836) (lf 41755279)) (node (lf 30702101) (lf 8737563386861584) (lf 30702101) (lf 30702101)) (node (lf 15187877393) (lf 8742241411588150) (lf 15187877393) (lf 15187877393)) (node (lf 122479) (lf 11289867855884) (lf 122479) (lf 122479))) (node (node (lf 29193) (lf 201607) (lf 29193) (lf 29193)) (node (lf 25416263339) (lf 6767240414255134) (lf 25416263339) (lf 25416263339)) (node (lf 42567) (lf 7895344989902920) (lf 42567) (lf 42567)) (node (lf 33484564181) (lf 5992633124538388) (lf 33484564181) (lf 33484564181))) (node (node (lf 48059047) (lf 13426111840296) (lf 48059047) (lf 48059047)) (node (lf 17070641) (lf 7189454224644136) (lf 17070641) (lf 17070641)) (node (lf 65119) (lf 29979867148) (lf 65119) (lf 65119)) (node (lf 67499709) (lf 9019453366887460) (lf 67499709) (lf 67499709)))) (node (node (node (lf 19141125) (lf 217369) (lf 17624968783920) (lf 19141125)) (node (lf 62738063) (lf 15421668114516) (lf 62738063) (lf 62738063)) (node (lf 20223499) (lf 8950872402335788) (lf 20223499) (lf 20223499)) (node (lf 6489131342348980264) (lf 11288260397064) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 10876100105) (lf 212309) (lf 10876100105) (lf 10876100105)) (node (lf 25684176535) (lf 7894100523119632) (lf 25684176535) (lf 25684176535)) (node (lf 30253883081) (lf 8950599403475002) (lf 30253883081) (lf 30253883081)) (node (lf 63299279) (lf 15964957591564) (lf 63299279) (lf 63299279))) (node (node (lf 78996) (lf 13422884311056) (lf 78996) (lf 78996)) (node (lf 17070637) (lf 8738252460682270) (lf 17070637) (lf 17070637)) (node (lf 126663) (lf 7473270497516620) (lf 126663) (lf 126663)) (node (lf 64874167) (lf 12664262647828) (lf 64874167) (lf 64874167))) (node (node (lf 14105727527) (lf 15416273438252) (lf 14105727527) (lf 14105727527)) (node (lf 99907) (lf 7050091124785192) (lf 99907) (lf 99907)) (node (lf 54885) (lf 15346766466084) (lf 54885) (lf 54885)) (node (lf 6886012573489609790) (lf 8598065532402724) (lf 6886012573489609790) (lf 6886012573489609790))))) (node (node (node (node (lf 71303) (lf 13519679830147136) (lf 9020140830095398) (lf 71303)) (node (lf 31317118601) (lf 13770116599866) (lf 31317118601) (lf 31317118601)) (node (lf 20746823) (lf 8740315387177000) (lf 20746823) (lf 20746823)) (node (lf 30724709) (lf 14524550246442) (lf 30724709) (lf 30724709))) (node (node (lf 3938827) (lf 199979) (lf 8175718309591096) (lf 3938827)) (node (lf 5480322201191206928) (lf 7047751441333264) (lf 5480322201191206928) (lf 5480322201191206928)) (node (lf 14918915599) (lf 8738530559816758) (lf 14918915599) (lf 14918915599)) (node (lf 8741766846058664) (lf 17610473234440) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 39660179) (lf 197987) (lf 39660179) (lf 39660179)) (node (lf 29225) (lf 8458287431325712) (lf 29225) (lf 29225)) (node (lf 8459670569717904) (lf 7472856570040384) (lf 8459670569717904) (lf 8459670569717904)) (node (lf 6633810031208865840) (lf 12943168136204) (lf 6633810031208865840) (lf 6633810031208865840))) (node (node (lf 25443857) (lf 16512031163920) (lf 25443857) (lf 25443857)) (node (lf 17062196767) (lf 7261745772531742) (lf 17062196767) (lf 17062196767)) (node (lf 65385161) (lf 8953900622737486) (lf 65385161) (lf 65385161)) (node (lf 34559356649) (lf 9020275853130772) (lf 34559356649) (lf 34559356649)))) (node (node (node (lf 18098693) (lf 34559353569) (lf 6909079025907754) (lf 18098693)) (node (lf 49109675) (lf 15418957791267) (lf 49109675) (lf 49109675)) (node (lf 14112033289) (lf 8738254339730476) (lf 14112033289) (lf 14112033289)) (node (lf 29151847) (lf 17616110396978) (lf 29151847) (lf 29151847))) (node (node (lf 10611335695) (lf 219447) (lf 8598068753628220) (lf 10611335695)) (node (lf 30702131) (lf 8455813530144784) (lf 30702131) (lf 30702131)) (node (lf 8389164252630158) (lf 8950873744513078) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 120525) (lf 8176261622958088) (lf 120525) (lf 120525))) (node (node (lf 14433815) (lf 219505) (lf 14433815) (lf 14433815)) (node (lf 8471737899) (lf 6063278089326622) (lf 8471737899) (lf 8471737899)) (node (lf 6128983214411523092) (lf 7895893671979072) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 65922739) (lf 17624968783884) (lf 65922739) (lf 65922739))) (node (node (lf 11815429) (lf 14044987168798) (lf 11815429) (lf 11815429)) (node (lf 34275683999) (lf 8740314044999710) (lf 34275683999) (lf 34275683999)) (node (lf 108235) (lf 17610473258504) (lf 108235) (lf 108235)) (node (lf 33355323) (lf 12666410131492) (lf 33355323) (lf 33355323)))) (node (node (node (lf 39654023) (lf 206089) (lf 17616915689520) (lf 39654023)) (node (lf 45438629) (lf 17481641819208) (lf 45438629) (lf 45438629)) (node (lf 31325522569) (lf 7191378906877996) (lf 31325522569) (lf 31325522569)) (node (lf 8671741968485542) (lf 12937530972168) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 41754247) (lf 213321) (lf 8600955240108094) (lf 41754247)) (node (lf 10844765591980052) (lf 7049400708787216) (lf 10844765591980052) (lf 10844765591980052)) (node (lf 15192072781) (lf 7190831030108218) (lf 15192072781) (lf 15192072781)) (node (lf 17074804303) (lf 12664262633484) (lf 17074804303) (lf 17074804303))) (node (node (lf 15480339) (lf 213375) (lf 15480339) (lf 15480339)) (node (lf 33738815147) (lf 7470927861274654) (lf 33738815147) (lf 33738815147)) (node (lf 60951) (lf 7895482428857416) (lf 60951) (lf 60951)) (node (lf 64342741) (lf 6625951826855956) (lf 64342741) (lf 64342741))) (node (node (lf 31052354215) (lf 15419379335208) (lf 31052354215) (lf 31052354215)) (node (lf 17331155505) (lf 8456091629279272) (lf 17331155505) (lf 17331155505)) (node (lf 130783) (lf 32807643148) (lf 130783) (lf 130783)) (node (lf 131829) (lf 8175440747327524) (lf 131829) (lf 131829)))) (node (node (node (lf 19157513) (lf 215327) (lf 8175442626375730) (lf 19157513)) (node (lf 31988468878) (lf 17070935568468) (lf 31988468878) (lf 31988468878)) (node (lf 61710027) (lf 8951009841290284) (lf 61710027) (lf 61710027)) (node (lf 33483510503) (lf 7329637663262728) (lf 33483510503) (lf 33483510503))) (node (node (lf 6581131785) (lf 210263) (lf 6581131785) (lf 6581131785)) (node (lf 6697699689188502) (lf 7050087903559696) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 30253883025) (lf 7473268081597498) (lf 30253883025) (lf 30253883025)) (node (lf 66969319) (lf 22829618188) (lf 66969319) (lf 66969319))) (node (node (lf 96404) (lf 12526289710096) (lf 96404) (lf 96404)) (node (lf 50690747) (lf 7190414955148318) (lf 50690747) (lf 50690747)) (node (lf 111193) (lf 8458845240207436) (lf 111193) (lf 111193)) (node (lf 8953906156129462) (lf 16787446980628) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 7663276581) (lf 17477875334188) (lf 7663276581) (lf 7663276581)) (node (lf 102083) (lf 7894516061208616) (lf 102083) (lf 102083)) (node (lf 120549) (lf 29973569572) (lf 120549) (lf 120549)) (node (lf 9024756340341950) (lf 6626366559638566) (lf 9024756340341950) (lf 9024756340341950))))) (node (node (node (node (lf 75403) (lf 67501761) (lf 12942094393386) (lf 75403)) (node (lf 31321313929) (lf 15418170064954) (lf 31321313929) (lf 31321313929)) (node (lf 5876288089845695494) (lf 8952246255009832) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 26511909) (lf 14527771484202) (lf 26511909) (lf 26511909))) (node (node (lf 44899979) (lf 198961) (lf 7331430812122168) (lf 44899979)) (node (lf 32664020627) (lf 7892176377756688) (lf 32664020627) (lf 32664020627)) (node (lf 6020685853485732878) (lf 7472305472045110) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 29152811) (lf 7331012052807688) (lf 29152811) (lf 29152811))) (node (node (lf 47003283) (lf 199017) (lf 47003283) (lf 47003283)) (node (lf 31748649) (lf 8458424870280208) (lf 31748649) (lf 31748649)) (node (lf 42563) (lf 8950600208781376) (lf 42563) (lf 42563)) (node (lf 34557255401) (lf 16792278822924) (lf 34557255401) (lf 34557255401))) (node (node (lf 49729) (lf 17474107508240) (lf 49729) (lf 49729)) (node (lf 34276212411) (lf 8739489411272734) (lf 34276212411) (lf 34276212411)) (node (lf 47691) (lf 8742245438120020) (lf 47691) (lf 47691)) (node (lf 33484550841) (lf 7329778860313636) (lf 33484550841) (lf 33484550841)))) (node (node (node (lf 51712645) (lf 9059871722946752) (lf 9020141366966314) (lf 51712645)) (node (lf 88621) (lf 16518473613347) (lf 88621) (lf 88621)) (node (lf 5912387943877872648) (lf 7260785578898476) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 29150791) (lf 17620555333692) (lf 29150791) (lf 29150791))) (node (node (lf 9505142734590982) (lf 199997) (lf 8387374836385852) (lf 9505142734590982)) (node (lf 16020005) (lf 6556132301101072) (lf 16020005) (lf 16020005)) (node (lf 13040393805) (lf 8951011183467574) (lf 13040393805) (lf 13040393805)) (node (lf 123597) (lf 8388192490790920) (lf 123597) (lf 123597))) (node (node (lf 48053911) (lf 211321) (lf 48053911) (lf 48053911)) (node (lf 8471205403) (lf 7189178004557854) (lf 8471205403) (lf 8471205403)) (node (lf 16796599297220) (lf 8459668263321664) (lf 16796599297220) (lf 16796599297220)) (node (lf 31779443) (lf 6626363338413070) (lf 31779443) (lf 31779443))) (node (node (lf 15691170269858) (lf 15419376713758) (lf 15691170269858) (lf 15691170269858)) (node (lf 8740698673) (lf 8952244912832542) (lf 8740698673) (lf 8740698673)) (node (lf 104091) (lf 29973563404) (lf 104091) (lf 104091)) (node (lf 128699) (lf 15964957597732) (lf 128699) (lf 128699)))) (node (node (node (lf 43851399) (lf 203021) (lf 15968178829360) (lf 43851399)) (node (lf 50157223) (lf 17482178690124) (lf 50157223) (lf 50157223)) (node (lf 7614145052117128) (lf 8458016311513132) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 16270021221) (lf 17610473216008) (lf 16270021221) (lf 16270021221))) (node (node (lf 7258857692533894) (lf 216397) (lf 9023582441102416) (lf 7258857692533894)) (node (lf 5588619561984091174) (lf 7893825645210640) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 13040390673) (lf 8457468434743354) (lf 13040390673) (lf 13040390673)) (node (lf 12886153900117070) (lf 17612083832844) (lf 12886153900117070) (lf 12886153900117070))) (node (node (lf 79499) (lf 221567) (lf 79499) (lf 79499)) (node (lf 8809175004832922) (lf 8948671500015646) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 111303) (lf 8740319682144328) (lf 111303) (lf 111303)) (node (lf 31780407) (lf 6696458010512404) (lf 31780407) (lf 31780407))) (node (node (lf 8104935117636742) (lf 17477338463272) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 25954187961) (lf 7893828866436136) (lf 25954187961) (lf 25954187961)) (node (lf 6345578553394901072) (lf 14522663851022) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 34425399484) (lf 6697971986495524) (lf 34425399484) (lf 34425399484)))) (node (node (node (lf 27022135943) (lf 198949) (lf 6697973865543730) (lf 27022135943)) (node (lf 6588486161) (lf 17072546181216) (lf 6588486161) (lf 6588486161)) (node (lf 10891856397) (lf 8951422158153772) (lf 10891856397) (lf 10891856397)) (node (lf 31333388969) (lf 6485350165793800) (lf 31333388969) (lf 31333388969))) (node (node (lf 10884489741) (lf 218455) (lf 10884489741) (lf 10884489741)) (node (lf 8668436843023510) (lf 7894512839983120) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 28105347729) (lf 7895892866672698) (lf 28105347729) (lf 28105347729)) (node (lf 123505) (lf 13079533868044) (lf 123505) (lf 123505))) (node (node (lf 5155429569463331854) (lf 13216054804496) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 50690733) (lf 8457052359783454) (lf 50690733) (lf 50690733)) (node (lf 45653) (lf 8741144852742220) (lf 45653) (lf 45653)) (node (lf 17345866345) (lf 9019451219403796) (lf 17345866345) (lf 17345866345))) (node (node (lf 14107824677) (lf 13426115510326) (lf 14107824677) (lf 14107824677)) (node (lf 5840188786643076100) (lf 7191378370007080) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 120551) (lf 14525085546532) (lf 120551) (lf 120551)) (node (lf 131713) (lf 15965226033190) (lf 131713) (lf 131713)))))) (node (node (node (node (node (lf 34315) (lf 17347437121) (lf 8175441015762982) (lf 34315)) (node (lf 14107824649) (lf 16517144830006) (lf 14107824649) (lf 14107824649)) (node (lf 28642216581) (lf 8950596987555880) (lf 28642216581) (lf 28642216581)) (node (lf 120515) (lf 17622159654948) (lf 120515) (lf 120515))) (node (node (lf 11564235426948) (lf 197927) (lf 8598067411450930) (lf 11564235426948)) (node (lf 15183667753) (lf 17487010528368) (lf 15183667753) (lf 15183667753)) (node (lf 11687544482990092) (lf 8953346303516716) (lf 11687544482990092) (lf 11687544482990092)) (node (lf 33483510473) (lf 6626362533106696) (lf 33483510473) (lf 33483510473))) (node (node (lf 38083720) (lf 207763) (lf 38083720) (lf 38083720)) (node (lf 17068599) (lf 7261743893483536) (lf 17068599) (lf 17068599)) (node (lf 30253879953) (lf 8741142436823098) (lf 30253879953) (lf 30253879953)) (node (lf 15195742769) (lf 25248686092) (lf 15195742769) (lf 15195742769))) (node (node (lf 15281266963598) (lf 14038120564240) (lf 15281266963598) (lf 15281266963598)) (node (lf 8740697631) (lf 7261196016713758) (lf 8740697631) (lf 8740697631)) (node (lf 45641) (lf 8458845508642894) (lf 45641) (lf 45641)) (node (lf 6777925770117435448) (lf 9019863536267284) (lf 6777925770117435448) (lf 6777925770117435448)))) (node (node (node (lf 6836920372497540) (lf 34560918209) (lf 6486179362923562) (lf 6836920372497540)) (node (lf 15967659051144) (lf 17480968371258) (lf 15967659051144) (lf 15967659051144)) (node (lf 8106588688450694) (lf 6767929488075820) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 125669) (lf 23912539184) (lf 125669) (lf 125669))) (node (node (lf 9432437527680004) (lf 212277) (lf 8177092699136056) (lf 9432437527680004)) (node (lf 8527424342803602) (lf 6555857423192080) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 28105870991) (lf 7472855227863094) (lf 28105870991) (lf 28105870991)) (node (lf 128747) (lf 6909074462504968) (lf 128747) (lf 128747))) (node (node (lf 55913107) (lf 216427) (lf 55913107) (lf 55913107)) (node (lf 25818393768) (lf 8951418400057360) (lf 25818393768) (lf 25818393768)) (node (lf 108179) (lf 8739768852584512) (lf 108179) (lf 108179)) (node (lf 17624595026128) (lf 15968178829324) (lf 17624595026128) (lf 17624595026128))) (node (node (lf 26147) (lf 12528863702046) (lf 26147) (lf 26147)) (node (lf 66945727) (lf 8739764289181726) (lf 66945727) (lf 66945727)) (node (lf 42523) (lf 8953903038656608) (lf 42523) (lf 42523)) (node (lf 9024343486091448) (lf 6485628801799204) (lf 9024343486091448) (lf 9024343486091448)))) (node (node (node (lf 3936775) (lf 206083) (lf 17616110380080) (lf 3936775)) (node (lf 6051088909) (lf 17068653080640) (lf 6051088909) (lf 6051088909)) (node (lf 31327621831) (lf 7190829151060012) (lf 31327621831) (lf 31327621831)) (node (lf 61198023) (lf 15971289976900) (lf 61198023) (lf 61198023))) (node (node (lf 21378702983) (lf 220481) (lf 8389848737566780) (lf 21378702983)) (node (lf 30700053) (lf 7470925982226448) (lf 30700053) (lf 30700053)) (node (lf 10892382737) (lf 8459666921144374) (lf 10892382737) (lf 10892382737)) (node (lf 60136109) (lf 19071507468) (lf 60136109) (lf 60136109))) (node (node (lf 10761) (lf 219513) (lf 10761) (lf 10761)) (node (lf 5660817894048289818) (lf 8948396622106654) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 48729) (lf 8953898743689280) (lf 48729) (lf 48729)) (node (lf 30722645) (lf 8175712672446478) (lf 30722645) (lf 30722645))) (node (node (lf 10347921624810502) (lf 17476666063902) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 17331158577) (lf 6556135522326568) (lf 17331158577) (lf 17331158577)) (node (lf 24422989) (lf 28366627852) (lf 24422989) (lf 24422989)) (node (lf 65918651) (lf 6697284791723044) (lf 65918651) (lf 65918651)))) (node (node (node (lf 70153) (lf 211225) (lf 16793084132400) (lf 70153)) (node (lf 62740111) (lf 17070110579779) (lf 62740111) (lf 62740111)) (node (lf 104011) (lf 7895341231806508) (lf 104011) (lf 104011)) (node (lf 16267907625) (lf 6695219449309192) (lf 16267907625) (lf 16267907625))) (node (node (lf 10876100109) (lf 218447) (lf 10876100109) (lf 10876100109)) (node (lf 24878343831) (lf 7049675586696208) (lf 24878343831) (lf 24878343831)) (node (lf 28105874121) (lf 7895068232945722) (lf 28105874121) (lf 28105874121)) (node (lf 63299303) (lf 12941289080844) (lf 63299303) (lf 63299303))) (node (node (lf 49100435) (lf 11222518873104) (lf 49100435) (lf 49100435)) (node (lf 17070651) (lf 7471615056047134) (lf 17070651) (lf 17070651)) (node (lf 108183) (lf 8742243827507272) (lf 108183) (lf 108183)) (node (lf 65400551) (lf 8596688995374100) (lf 65400551) (lf 65400551))) (node (node (lf 14103629349) (lf 13426112888876) (lf 14103629349) (lf 14103629349)) (node (lf 34410429628) (lf 7894103744345128) (lf 34410429628) (lf 34410429628)) (node (lf 34418834640) (lf 14523739169812) (lf 34418834640) (lf 34418834640)) (node (lf 6886012574028586078) (lf 8597928093448228) (lf 6886012574028586078) (lf 6886012574028586078))))) (node (node (node (node (lf 75397) (lf 17345856065) (lf 7331290957248550) (lf 75397)) (node (lf 31317118629) (lf 13219146793018) (lf 31317118629) (lf 31317118629)) (node (lf 8036632260609156) (lf 8739903070313512) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 100003) (lf 28364529706) (lf 100003) (lf 100003))) (node (node (lf 13766481744518) (lf 208167) (lf 6697974670850104) (lf 13766481744518)) (node (lf 10703752284622864) (lf 6414432739015696) (lf 10703752284622864) (lf 10703752284622864)) (node (lf 27971130564) (lf 7471893155181622) (lf 27971130564) (lf 27971130564)) (node (lf 8742248285587656) (lf 13074970468360) (lf 8742248285587656) (lf 8742248285587656))) (node (node (lf 27955371144) (lf 217441) (lf 27955371144) (lf 27955371144)) (node (lf 31748663) (lf 8950593766330384) (lf 31748663) (lf 31748663)) (node (lf 7895689420968080) (lf 8953897938382906) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 17343750705) (lf 32779558924) (lf 17343750705) (lf 17343750705))) (node (node (lf 33311) (lf 15412515341840) (lf 33311) (lf 33311)) (node (lf 17062723103) (lf 8738939655454750) (lf 17062723103) (lf 17062723103)) (node (lf 65385173) (lf 8741145121177678) (lf 65385173) (lf 65385173)) (node (lf 6777925769845846072) (lf 6909213512072212) (lf 6777925769845846072) (lf 6777925769845846072)))) (node (node (node (lf 9705989) (lf 67494625) (lf 6627329169190954) (lf 9705989)) (node (lf 10488934528992266) (lf 14182435036224) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 14112034313) (lf 7471616935095340) (lf 14112034313) (lf 14112034313)) (node (lf 64342693) (lf 34415116336) (lf 64342693) (lf 64342693))) (node (node (lf 9434640309031940) (lf 213303) (lf 6909218880781372) (lf 9434640309031940)) (node (lf 30700083) (lf 7259544870211600) (lf 30700083) (lf 30700083)) (node (lf 8389164252632262) (lf 7895342573983798) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 62772939) (lf 9020136803563528) (lf 62772939) (lf 62772939))) (node (node (lf 15895) (lf 215409) (lf 15895) (lf 15895)) (node (lf 33336423080) (lf 8742236311314448) (lf 33336423080) (lf 33336423080)) (node (lf 15725791765) (lf 8458431312731200) (lf 15725791765) (lf 15725791765)) (node (lf 64875251) (lf 14319173532684) (lf 64875251) (lf 64875251))) (node (node (lf 91811) (lf 13426109218846) (lf 91811) (lf 91811)) (node (lf 66944699) (lf 8739901728136222) (lf 66944699) (lf 66944699)) (node (lf 114379) (lf 15349980363784) (lf 114379) (lf 114379)) (node (lf 9024343214502072) (lf 8596691142857764) (lf 9024343214502072) (lf 9024343214502072)))) (node (node (node (lf 18619911) (lf 198921) (lf 14318368223280) (lf 18619911)) (node (lf 8200149517) (lf 15420057501768) (lf 8200149517) (lf 8200149517)) (node (lf 28104297097) (lf 8457466555695148) (lf 28104297097) (lf 28104297097)) (node (lf 62770855) (lf 11288257239048) (lf 62770855) (lf 62770855))) (node (node (lf 27824824975) (lf 202053) (lf 9023992073611324) (lf 27824824975)) (node (lf 30689813) (lf 8948669620967440) (lf 30689813) (lf 30689813)) (node (lf 13040392777) (lf 8953347645694006) (lf 13040392777) (lf 13040392777)) (node (lf 15195756111) (lf 11702186289164) (lf 15195756111) (lf 15195756111))) (node (node (lf 9857679020795912) (lf 213919) (lf 9857679020795912) (lf 9857679020795912)) (node (lf 25416263323) (lf 7048715393062942) (lf 25416263323) (lf 25416263323)) (node (lf 61011) (lf 8458294947518536) (lf 61011) (lf 61011)) (node (lf 64349909) (lf 11289871009812) (lf 64349909) (lf 64349909))) (node (node (lf 44387975) (lf 13770111881256) (lf 44387975) (lf 44387975)) (node (lf 17331157553) (lf 7259822969346088) (lf 17331157553) (lf 17331157553)) (node (lf 48671) (lf 28369779724) (lf 48671) (lf 48671)) (node (lf 128757) (lf 6627328363884580) (lf 128757) (lf 128757)))) (node (node (node (lf 10756617) (lf 218393) (lf 6627330242932786) (lf 10756617)) (node (lf 62750351) (lf 16521157978147) (lf 62750351) (lf 62750351)) (node (lf 28089931) (lf 7473266202549292) (lf 28089931) (lf 28089931)) (node (lf 6489412817325690920) (lf 6274106492733448) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 12853775) (lf 217429) (lf 12853775) (lf 12853775)) (node (lf 33201943223) (lf 8457050480735248) (lf 33201943223) (lf 33201943223)) (node (lf 32401366729) (lf 7895343110854714) (lf 32401366729) (lf 32401366729)) (node (lf 34288293583) (lf 16789594458124) (lf 34288293583) (lf 34288293583))) (node (node (lf 49362068) (lf 11839088903696) (lf 49362068) (lf 49362068)) (node (lf 21723960603692) (lf 8949358694788126) (lf 21723960603692) (lf 21723960603692)) (node (lf 102039) (lf 7895482965728332) (lf 102039) (lf 102039)) (node (lf 66973415) (lf 12939141603348) (lf 66973415) (lf 66973415))) (node (node (lf 7661178377) (lf 15419380383788) (lf 7661178377) (lf 7661178377)) (node (lf 35395) (lf 7190828614189096) (lf 35395) (lf 35395)) (node (lf 54887) (lf 14522669618212) (lf 54887) (lf 54887)) (node (lf 6885977045520137278) (lf 9020278000614436) (lf 6885977045520137278) (lf 6885977045520137278))))) (node (node (node (node (lf 75399) (lf 67501817) (lf 8177090283216934) (lf 75399)) (node (lf 24874666633) (lf 14044994508858) (lf 24874666633) (lf 24874666633)) (node (lf 27038279) (lf 8951421621282856) (lf 27038279) (lf 27038279)) (node (lf 27576901) (lf 14525087119402) (lf 27576901) (lf 27576901))) (node (node (lf 11278859) (lf 203051) (lf 8386824543696952) (lf 11278859)) (node (lf 91699) (lf 7188488930737168) (lf 91699) (lf 91699)) (node (lf 14918913551) (lf 8949636793922614) (lf 14918913551) (lf 14918913551)) (node (lf 8742248285573288) (lf 7330599735944200) (lf 8742248285573288) (lf 8742248285573288))) (node (node (lf 40708755) (lf 200035) (lf 40708755) (lf 40708755)) (node (lf 31748649) (lf 8739762410133520) (lf 31748649) (lf 31748649)) (node (lf 8459670569193616) (lf 7895069038252096) (lf 8459670569193616) (lf 8459670569193616)) (node (lf 12956660215619632) (lf 16791473513484) (lf 12956660215619632) (lf 12956660215619632))) (node (node (lf 25461279) (lf 16518884679696) (lf 25461279) (lf 25461279)) (node (lf 17062194719) (lf 7472852006637598) (lf 17062194719) (lf 17062194719)) (node (lf 17072551995592) (lf 8459670947676244) (lf 17072551995592) (lf 17072551995592)) (node (lf 33485083321) (lf 11429457447972) (lf 33485083321) (lf 33485083321)))) (node (node (node (lf 18106885) (lf 34559353537) (lf 7331291494119466) (lf 18106885)) (node (lf 45438603) (lf 15418975371328) (lf 45438603) (lf 45438603)) (node (lf 14114132489) (lf 8949360573836332) (lf 14114132489) (lf 14114132489)) (node (lf 31248999) (lf 15967641970232) (lf 31248999) (lf 31248999))) (node (node (lf 10611334667) (lf 220471) (lf 9020281221839932) (lf 10611334667)) (node (lf 13388309) (lf 8737288508952592) (lf 13388309) (lf 13388309)) (node (lf 8389164117101710) (lf 7473267544726582) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 120493) (lf 8387367857063944) (lf 120493) (lf 120493))) (node (node (lf 41758355) (lf 212339) (lf 41758355) (lf 41758355)) (node (lf 8202774059) (lf 6555859302240286) (lf 8202774059) (lf 8202774059)) (node (lf 6128982939130169364) (lf 8458843629594688) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 8813030826419378) (lf 6625951021549582) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 5263725831013024772) (lf 14182426123294) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 66944671) (lf 8951420279105566) (lf 66944671) (lf 66944671)) (node (lf 128723) (lf 28358748172) (lf 128723) (lf 128723)) (node (lf 130811) (lf 12941289087012) (lf 130811) (lf 130811)))) (node (node (node (lf 43848327) (lf 208137) (lf 13081949796400) (lf 43848327)) (node (lf 49633963) (lf 15420594372684) (lf 49633963) (lf 49633963)) (node (lf 31329723081) (lf 7261747651579948) (lf 31329723081) (lf 31329723081)) (node (lf 119401) (lf 13074970449928) (lf 119401) (lf 119401))) (node (node (lf 27824823943) (lf 214345) (lf 8177094309748804) (lf 27824823943)) (node (lf 10844766130423828) (lf 7190138198191120) (lf 10844766130423828) (lf 10844766130423828)) (node (lf 13040392721) (lf 7261199774810170) (lf 13040392721) (lf 13040392721)) (node (lf 12886153900119142) (lf 13076581066764) (lf 12886153900119142) (lf 12886153900119142))) (node (node (lf 15480331) (lf 215423) (lf 15480331) (lf 15480331)) (node (lf 25145726619) (lf 7893140329486366) (lf 25145726619) (lf 25145726619)) (node (lf 6165082517612825622) (lf 8458432386473032) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 17075377129684) (lf 8596276678510612) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 31048683143) (lf 16518890971176) (lf 31048683143) (lf 31048683143)) (node (lf 33849913) (lf 8737566608087080) (lf 33849913) (lf 33849913)) (node (lf 114335) (lf 34415116300) (lf 114335) (lf 114335)) (node (lf 67496637) (lf 8386546981433380) (lf 67496637) (lf 67496637)))) (node (node (node (lf 4758337232222555140) (lf 217375) (lf 8386548860481586) (lf 4758337232222555140)) (node (lf 31993713806) (lf 16522781974624) (lf 31993713806) (lf 31993713806)) (node (lf 8247326714725514) (lf 7895890987624492) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 32407670441) (lf 8174062599686152) (lf 32407670441) (lf 32407670441))) (node (node (lf 10876099081) (lf 213335) (lf 10876099081) (lf 10876099081)) (node (lf 8668436978558118) (lf 7190825392963600) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 32401366673) (lf 7895480549809210) (lf 32401366673) (lf 32401366673)) (node (lf 62770895) (lf 12254897001484) (lf 62770895) (lf 62770895))) (node (node (lf 81439) (lf 13424763366416) (lf 81439) (lf 81439)) (node (lf 49641133) (lf 7260783699850270) (lf 49641133) (lf 49641133)) (node (lf 25473621) (lf 8740320219015244) (lf 25473621) (lf 25473621)) (node (lf 127609) (lf 17612083847188) (lf 127609) (lf 127609))) (node (node (lf 6587435529) (lf 17480964701228) (lf 6587435529) (lf 6587435529)) (node (lf 104131) (lf 8457466018824232) (lf 104131) (lf 104131)) (node (lf 124645) (lf 14523743364132) (lf 124645) (lf 124645)) (node (lf 9024756338244798) (lf 12666678566950) (lf 9024756338244798) (lf 9024756338244798))))) (node (node (node (node (lf 83595) (lf 34560930545) (lf 13079533871146) (lf 83595)) (node (lf 12667110115464) (lf 15419384053818) (lf 12667110115464) (lf 12667110115464)) (node (lf 54366919) (lf 8742239532539944) (lf 54366919) (lf 54366919)) (node (lf 119525) (lf 15971283161130) (lf 119525) (lf 119525))) (node (node (lf 53288587) (lf 201009) (lf 8175855748545592) (lf 53288587)) (node (lf 12806297306258) (lf 8455126335372304) (lf 12806297306258) (lf 12806297306258)) (node (lf 6020685853485730830) (lf 7894517940256822) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 32298539) (lf 8175436989231112) (lf 32298539) (lf 32298539))) (node (node (lf 76309) (lf 201065) (lf 76309) (lf 76309)) (node (lf 25952612009) (lf 8739899849088016) (lf 25952612009) (lf 25952612009)) (node (lf 42515) (lf 7262025213843520) (lf 42515) (lf 42515)) (node (lf 32409244369) (lf 17616915689484) (lf 32409244369) (lf 32409244369))) (node (node (lf 25461265) (lf 17480957361168) (lf 25461265) (lf 25461265)) (node (lf 50691767) (lf 8950595645378590) (lf 50691767) (lf 50691767)) (node (lf 63069) (lf 8953351672225876) (lf 63069) (lf 63069)) (node (lf 34559349465) (lf 8174203796737060) (lf 34559349465) (lf 34559349465)))) (node (node (node (lf 43330181) (lf 197891) (lf 9023989657692202) (lf 43330181)) (node (lf 6588487205) (lf 16518487007296) (lf 6588487205) (lf 6588487205)) (node (lf 5912387943877871624) (lf 7894104281216044) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 29150759) (lf 17617452580412) (lf 29150759) (lf 29150759))) (node (node (lf 9505144613903882) (lf 209815) (lf 9020693538703420) (lf 9505144613903882)) (node (lf 16019989) (lf 6767238535206928) (lf 16019989) (lf 16019989)) (node (lf 15187877453) (lf 7895892329801782) (lf 15187877453) (lf 15187877453)) (node (lf 123565) (lf 8599298724896776) (lf 123565) (lf 123565))) (node (node (lf 48049799) (lf 213369) (lf 48049799) (lf 48049799)) (node (lf 7932237339) (lf 7259546749259806) (lf 7932237339) (lf 7932237339)) (node (lf 14872050501780) (lf 8741143242129472) (lf 14872050501780) (lf 14872050501780)) (node (lf 30729813) (lf 12938336296974) (lf 30729813) (lf 30729813))) (node (node (lf 8033879178167428) (lf 16514593382430) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 17071677) (lf 8742238190362654) (lf 17071677) (lf 17071677)) (node (lf 128667) (lf 28364526604) (lf 128667) (lf 128667)) (node (lf 66975475) (lf 16789594464292) (lf 66975475) (lf 66975475)))) (node (node (node (lf 52240007) (lf 206093) (lf 16380497262640) (lf 52240007)) (node (lf 44912271) (lf 14596229081166) (lf 44912271) (lf 44912271)) (node (lf 8177095005538440) (lf 8739491290320940) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 16267921993) (lf 9776431897608) (lf 16267921993) (lf 16267921993))) (node (node (lf 74257) (lf 210255) (lf 9023585662327912) (lf 74257)) (node (lf 5588619561984091158) (lf 8456775602826256) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 15187874321) (lf 8738943413551162) (lf 15187874321) (lf 15187874321)) (node (lf 12886153764588622) (lf 11704333781004) (lf 12886153764588622) (lf 12886153764588622))) (node (node (lf 95899) (lf 201089) (lf 95899) (lf 95899)) (node (lf 8809175004828826) (lf 6556821374921758) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 126681) (lf 8951425916250184) (lf 126681) (lf 126681)) (node (lf 33353331) (lf 11702187873300) (lf 33353331) (lf 33353331))) (node (node (lf 86569) (lf 17480963652648) (lf 86569) (lf 86569)) (node (lf 34544647865) (lf 8456778824051752) (lf 34544647865) (lf 34544647865)) (node (lf 34553049809) (lf 14521860114452) (lf 34553049809) (lf 34553049809)) (node (lf 130687) (lf 6909078220601380) (lf 130687) (lf 130687)))) (node (node (node (lf 22720877189) (lf 199973) (lf 8175717504284722) (lf 22720877189)) (node (lf 15179471401) (lf 17484854656096) (lf 15179471401) (lf 15179471401)) (node (lf 11687544482993220) (lf 8459665578967084) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 33483510501) (lf 6626087655197704) (lf 33483510501) (lf 33483510501))) (node (node (lf 12853769) (lf 221527) (lf 12853769) (lf 12853769)) (node (lf 94777) (lf 8457462797598736) (lf 94777) (lf 94777)) (node (lf 32405562061) (lf 8458842824288314) (lf 32405562061) (lf 32405562061)) (node (lf 17343766121) (lf 16790399767564) (lf 17343766121) (lf 17343766121))) (node (node (lf 25677346447) (lf 13213484482576) (lf 25677346447) (lf 25677346447)) (node (lf 99005) (lf 8738527338591262) (lf 99005) (lf 99005)) (node (lf 25473609) (lf 8952251086848076) (lf 25473609) (lf 25473609)) (node (lf 17345866297) (lf 6627326216400916) (lf 17345866297) (lf 17345866297))) (node (node (lf 14103628297) (lf 14044993460278) (lf 14103628297) (lf 14103628297)) (node (lf 5840189336398889988) (lf 7261747114709032) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 124647) (lf 15349719267364) (lf 124647) (lf 124647)) (node (lf 17347441265) (lf 17614499766310) (lf 17347441265) (lf 17347441265)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb482ce01350b74a690b58bad2a649e62e73de86c141fd07e00462df0728515873d27214950e30d4a1cd245c9162e0509b42690e10e0c35231283818b4c4d6758628331590870d483813cacc920ee8d2203080c63cf8f2a2b9508302f8ae5208c7e62084beb3218d250e1d0b60d3d29a44f400b0d4834e00286620e18bea3158382007908275fa29a12a84b274b9d1219b9d51420c3860d48c560e0807e7348bea166a2dd2fac3861abc3528b443870d3800a1988352420838674e8bea74b86ae75f858e8b946af0d4a2810e1d0820d3800a19883521ab8c5e0e1801e01fa29a7349d2e1598fb675446af4209d7e4219d2e1ab9d52166a2e27345087420835215d9cd201f90858b8c07e8b546af420834e00286620d4a2728b886ae8b9dcd201f82320e18bee15262e3420864610c9d760d49d124219d7e7489b62021807e72d9d667348a8a1218a5e63d8efa3ec9d8189cc35289c50830d3800a0d484aa744908274ba2e274ea2de198866a75885c6150853e398823275f859a73462e34209d2e0d3800a198835212c9d5215f85827349d7e8b6c2328a650830d384aa0029d1219b870275444a74a5910d0d3c3520d1834a0d39d027449d2e8b6841674ea2e21299d5215f85827349d7e08c90818b8c346740a2da1059d3a0d39d2e0d29d120d486ae734807e08c83862fb8c5e1529d7e1a6858275462db0d29d128b2c35231584aa0de400b0d4800a8b2847a8b4cc560de62cb0029d220d48c560de838212c84aa01f9d52744a2e673451170d480863188381420c46a8a6400b44584aa4459d128b49126420800a74ba2ca74884b2754856a8b89d7d8a1c1f205551170029d2e8b5807e73485668a1508b42291158b5c35242162cb11e8352421800a74b9d2201f9cb6734849e8a1c57648cdd5245dcfb675f512b0d4801a4214beb0d4855a1579cd275f807e3178385256c7ea02f895a326884d002c3522fa9cd201f800a421cc560e14f8b8a19d11002cbea734823201f83be0d484aa744a2da45d9d3a10584328b29d0275d85b28b48c76871912a44b8c163948e623e290864229d7e444923230a839689a800a0229cc62f8804e34e82d275e84b213786bd45dc4aa744847a8b49126420917612c9d52160a2d675f4d4f3538d522e062d78b59d218b4e2d274862db12a8bea73482320d4a29a14f9d7e16ca2ca74e85828b762cb8b69d1149cd10e4a591393a4c7ee2e04beb3a49d1212a86af0d486ae2fa8bee3179d7e1669d521a6854a00e84751abc3520e1801a00786ae1528c0a11d46af08f869a1ab82e53a4e2ca16ca2ea8bb9d7e1639d3a10c9d76315a2ee75f8c2a1669d5274883520e1801e021854672d9d66394a2ce297912642092723ec8e923be9d818bbc3523178e620e1801e15162eb11e9d2212c9d528b9dcb6166a2ce75f9126420a2e345da2d73ea86de1e79d818b2c3be748a2ca8b8a2d674e62e315fa2df12c9d518b2e2da74e858e8b29d7d8b6c3be748a2d710584327409d7631d8392444908644aa2d372da2cf04b848611762cb0ef9d220d48c5e398838600780261519cb604b8486117912a42191128b2839a74062cb0e48c6631f8c223529d798b1d29a44a62c30d4838589dc35289d62bf1f9808631888198aec7e60218c6220762b70d48c4a0de62b34a591258abcac217d62ab00b82558a9e21a0b950bf48390bd8a8cb1a2a0629f42e919f49d919d8a6ce6215262970d483758a4c3520218c620df46a71a98b818a3d276440628b358814611d62871a69d518a0cc5e398854a007838589fd12e34ea27b42292322f862771a5a27314f85420078bee0e1626f2c58bc589ac34a0268395439d2a643962672de891d898dcea7548592734625f0d782b60af8549896c09231d8395895d7ae33298bd894c62268d624f112843e3128d1d88dc2ba0518b81462d2824a19189425e23659d973a3319735424d28a4a3909242591b2437887a892caa60a762474a2a24349991b188fcba22c88a0e2f1623b063a20988de2365a28cc25a162373328cce5df4d333928d2f34c8be634b62332e88a422c58ae588bc3da0f09ced41acba22c9906a2f2622b2e889d22388961882c2b20c15ba32e9a209228c8a22218ae56e7db9e6e88ae5889cd5a37d4f8f3e38f8a30848cb0b1804d22fc8ca2ae88bd888c7e629d8c5a208621f0d48c620e14d5b3578d5a2e0621b0ad82ba01362174858ce74a791d9338cce62f58ce1884c8d224051cf42591cd883cba620f88e22738961882c83e25a62072e889f22f046b71c082e91a8c6a205084751acc6b62df86b1880cc4234761ff35a8d8630861fb35b8d8a30861f70b2830987cc6021c2a1ef14c85bd87ac266092829d879c5321b385a5878cb12877c61e3c461db876a1de5dd832659561df0cb833e55061db5c79a7e0ca9601875e1d65c7832269f61d70ce831e5dd4a8f28d8a8e2cc8a69874c2b20c25947188860665161cf01f8385872c34a19a8461871c23215161c30d0836d) (ReplayFast.packedGroup 6 0x49e63e720a91eb4a991ea2ab63e33b58ede30863638d897a62e88ffa2f28abe2f3979e1bfa31a59a831a552a3d62858a025ec8f6e3f9a3df3ee8d4a3138d958d8cffa5e7a26e5eb90025ec86fe1d387cd8d3cbaa8d387522b88fe98d6cba22828b222f0518f464918d5e7d7925e7831e59a579f8f8978a89b97ae5e486128d697a68f9979e8d863cf4ac91cb49991c95e7c2b22eba26e5eb978a3aea23e5e58b0a8f79cc62f197a22b08a36882819e099979e2e5882a2ab91ea4a9927a3c68cc28f363df89b97ae2c28bae25c8a1627a8a025ea979e5e68cc22e5882a2348f1a49e92a646f893624c8166369a3de0c363e78d697a62eb97922f28ac2882833206695498f8e26e5eb97923fe901a40797aa5e98ba22f38a168d863df1db97b18f6ceba182a1ed1cec73a1ba87cd8f5e26e5eb8ffa3ff97aa8f4ca162f363cf41797a98f2d0662f263c740d8bc98f0cb0a8efccc23c647331cca3bb1b987c58edc2b21d063b32bf89b62ee63af2928b818eacc9234963a788682e18e8cf723ee639f2e88b262f2639b27b896933fccfe8e5cd663086393068a20d43dd19243d638f2808bc58e2cb7e3ee63870aca3831bf82e18dfc5967e6637b16fa3774a19161435d28643563733b3a36f3b18c218dac24e01363673de86f23ee63630cc9549734dcd24a8635f066a2098d6c33a5e46357374895d8d4cbaa1d48fea2df83098d3cbaa1d4a1d18d2cf823df8c218d1ca4a3df8e6d8d0c19e258633f2908a818cec80229e633727588e224763332908a79488d2264885d132ea9d118cbcbaa1db8dd63fc41232118ae5047c11e00581218becc8630fa2f98cacde237a8c218c9c24a29a63233db8fe98b4cdc23728c2189be2d259aa26e8b4966a5e490720c897a58c7c23e0ba62d38b4a31b0ac82e18c5c60616f47432eb874209e830988ec27688e630f0b181820c1626f0cba26d45bd19245b630b2ca8d0e3d663070af82e141ccba22c990718c0d2128bdd2a64a862f32e68ec21c68fd18b6cb9a3b0872e3f462d31bf9792898833a5e9626f5e9a2632e89d11872c532169507341c8bc975fc87e75ed1da4a791a91d5c75609ea1f5759d1da4a790d1744cb267445d633218fe5748ce963a88c2143cd22643c5d134158bc9740d222489928d734d2a64605cc72e8a26d0dbcb1e3d4406f01b836d72dcb1a29f510f2008a7d427c0ee44392964274ca73298ca22b95b673b88fe948cc356329a2f508ecc0a304823a15250df48990dd48acc3e348517704c8175199dd620039d2e1999d520039d2e0029cea15c917529dc00e74b800a73a85721589231003d22a1bc800e74e800a29d9ce96d8c1422e0522b0039d3a0029cea161858a7349d7e449c35e8b6510334e8e653e2c2323cac35e14f4e6704c846529dc57a75444630d78e62151434f21088c5031c84601340671f78a5e1ff400f748800a73a800e0f09d020ef85ca0d783f275d8c920ee80c2031802e6d89b661518e662b98f46195400f748835e0029cea0d08f8a172a2d2198834e744847e3ca910229d83ba75484267599d760198e5211890fa4a5912648aa30e00381328bc9d79118c00a73a834272d40670029cea11f835e0d0a1c61189cd275e8066136836e73190fa04c9296449845d440c00a73a8bfe3278c9275e9d7630c84613cac66202ea2627318e628729d7d0d3dd223e2a2d2172835e0029cea6d89b6613084ba1a69d7a7589d52125834e37e8e023829d767608c3e1098f29118c35e0029cea0d0847e34e846244b9276440836e019a1c67346263172835e00b8545872c00a73a8c360d0847e04c845e44b92764409cb5003cd3a31a800d29dc00a73a847e29d90fa4a59126898813273184da1349d7a7588d3a87262d33e285ca0d7800a73a854214f8e6208c9d7e1679cd10d3ca761de90fe0d38519898c00a73a84960d084668c38d3a19aa2d275e4f8b748800a73a83423e2929643e8a76754a30a7599cb772d836d759c00a73a8c3645d4a770029cea1b284961659d7e0d78e628c0800a73a83426d89b66313a3060dba26230e8c328719d6675d85d21f9808229d88a220763070029cea72dc05e72d4f8b7409d228c18f898c4c12a072814d8c1d126443800a73a834216ca3060e38bde31f80060269d7a731a30a11984ce744630b0029cea1269cb53e2dd02748835e0029cea8c2853e1518e6275f8f8a0029cea19883428c49d121a685967546313449910e118845e2f780060e5630b4499d220d7800a73a8232734a30a8c48542398859e75f63130029cea8c48f8b125847e3e26313198800a73a8342118a3118c2c00a73a8232449910e7409d220d08bde0e580068c286628c3a313744869a898630f0d0847e117630b08c9cd20d785423989d7e002859e73a63070029cea0d085b21729d020f083918c0c5ce08d85458bfcb1a2b962fb38c8d258bdc0c60ee6223020a2218bcc4da7314f4f3d38abe3d7400f119800e2f845e7179a2758bbd142490d27649042d3)) (q (ReplayFast.packedGroup 6 0x48492a64a8902e629a4a60c3cbae9179872066875a0c3639727e819a08443172eb83153d7cffa4f293ce2ca8d0e2848f5a3d78ada3b38ec622d8c5a8e561d32eba1d1929d84e09e8756882a1d261c819e1c18f6a6248da63f560138049899914c25e099969a0de984d913c8422b9508f264a44e423644723488fd8ffc0728aa81198c9e44a21d60e70c896995e9c23e09297a5804c3220cd969a55f864e750cbae0ac827a0668305732cb2a4148d0e3d257972c18e723a9989628d8b868c94d330668a830b2875a29ecbae0c34377197837514fe3ea3c4437b2eaa0110ddd89a0de8ab62af8ac214f8b2e458988a03a98a2333863a0dda4a629e98a64009d4604783225a682b288ea4be0464a7b3db8fe637498922618e3238da14d0ddd16262280ea628863a4f293ce0c883365a6957e0aca23a0b8a4be8c3811a3eb804e0dd9ce2750824e1679cc914fd8a2626853e2c6a4ba625453f2c698966268ffa2e18a3645898a218e8b060928e8a29a91da4a7927e3c48f1e3ad8cc66299032627437b6268d320de9162628863a4f293ce5e598962908a82627907a3318baa0c883365a6957e0aca23a91482e292f827a09b86f23eb984e14f804e61c8a7a14c818283a908e226a0e52a0ca423fe863a2c18b924f293ce40c98a63ad83220cd969a55f8bae0aca23a28482e292f86f23eb98722a0a44608f824e4a8804e4a981828c390ce084825a033829d5e5d89a34c837a3fe9162628863a2c18a362e197966278cc60928e8a8ff57976268b8628d8ffa458863a2c190326298eb60928e8a5e564af2ff8d21804c27a1daa1d10ded162628863a4f2a4ba62597ae0dea4ae6278cc6405a1567ed8d22324a0120f0a0a992bd3ca92e98965eb837a458863a2c18b920c883365a6957e0aca4ae0b8a4b61bc9fb661ca4c64a992a292ca4473daa45e3f4984e09ea445931c63a49e8f1a0fca0a95ebca423aa97ad758cede75864c33aa8e9e8b464bb458863a2c18a362e183225a6824a3a28a6a476929e49fa4ae3c58f12331a4b662764af3ad8eba629984e71ccf6e6d94d33626a4ae625916262280ea6288cce18e9c720c883365a6957e2eb82b288ea4be0469d3e34c822171cd162628863a71c988a03a83220cd969a55f82b288ea4be046a4ba75164bf09482d992ee4a6628a4b7400a4b391b98a592bd16262280ea6288cce18e8b0628d8b860928e8a29a91da4a7927e4348f162aa829d92acd668f864a762891626228cce6278d2e405a15571ccbaa9049c71928cba620f8ae5927c58e1679f9d926c82a2348da621ea44a24c630f2eba30d225c8962b9649732b88b5920cba292064932e88da662489da2f1648f3128d25922dd7a21c51b34998aa246c8879921e3fa3c5418f060818e013648327c8bc5462d18a1ed647f3dd8f7230851af4a191ad91ecc227488ec63d2647735ca39591ccd9a139646f3db876e89b646b2e8905e2f264673c6927a918d2a62e692a23f4645f3da8b9a1c98ec23f457a75e998958f4cba28f4645b2ea8dd23f98ada068a3998d0cbae20f89e28d0461b186a4573ae8f19914cbae1db8309913c19e6245b672eb876a6d9644b90091a5299ca3629964472eb87060668311910ca7a8ce8806365643f2e88bc990eccc633398b990dc7f686c643320a887990bce2e90ad2824a1925d909c9722e7a35a27989fe8c8988a624988e469816a20a88d24a9a4058c8e35a279988a8c89891908cb1e5e9641f3b28f51423c9aa26d8992623988a8839891004c012483908d906cc3e3086417284821d904d002629635720fa355903e24243661f73c68da687d9289478d226478640b458811e0379d29901d1be24d64034a991bd8fcd05e8d6626f2eaa26d5e9ca425e9633b290a339443ca4244363233338b0a039882a263887989bd0323758fed87dce2a498d26649857b33b38cea3d257af2018a795eacbaa40b8eca3fa57a73a98a815e8cbae87d579b45692115e5ca6a5e4e3fa3c4566b2388b8117bccc221c45eb17a8ae217b554b3b88baa40ea3211d5cbae1d553972e890768f451638fc966a0c897a65ec8b165e891620c6954a88f97962e8831e5e4a26e5eb93961bf90662f38a1628097aa34b979a33087f686c88168f5c0820ba57b38fc966a0c897a62e8831e90051638fc966a0c897a62e8831a552831e5e491623fea3d62f297b22af87468c864038f297918ffcf1e29aa3fb339927d8fdd0621f563f32eb91628fbc27a0ac87620c26383189a3633a28f118a8ca428a8634f16f868a45791734a791715e7ca361fd8a61456d2a6456578f14ca0e15e2cde28f851635e786fe4588baa40e8f6e3eea34e313966a5e297a62f3a3ca2af8fe638d8d4a0c68d9628095495e2d78a5e7916240e8f6e8d3966a09a86fe3ee8e728d8a26e5eb8eba2c0a3820af978e1c8860a8f68f128bae2ea45651638d8978a89b97ae5eca3ee59a826a1cba3820af978e3daa2da4ab9286458a3d98e0e3825e763ef8e1979d8fae2f6) (ReplayFast.packedGroup 6 0x9046407626823e0c8a3b25a663cb09298958f1c8d224d63bf0af86f20b762172e4a21629a400f62693ca4f3a3960c8969a0ac9d2e00398969089d3b92f824e0138182086400f0c8969a0ac8b060c38a522e1824a00380fe0b6825609b819a0c1400f0c39d3a00397a619185726138a6a75992498ecc2b20b6639b75e88758e5c0ce088638f05989358d7cf6e3fb6357405a3bd8d1c0122f8633b3da8fd18c8c1a225a62cf20e8be1899d036899629b366839a13c628b88b8f0989bce72878621f021a21d899cee2896cf6e3fa622f2a8887187acdd2879cf6e3f952c39308fe54a9c8d224c529f02088194a6c9122e0529736989314a1cd1a22f5283311881149dd10642f81612a1c11a01c807a2a1526f01c807a29f526709f925702c8ae509cc2720135253290a441424cb0e424524f180a1e5492cafa87a459b166a49d48dc9de8d5522f2e9a3991ced03a1ce406f30e806d399c34639952270f5a22d464c3e68964bbb0d2a2cd0e3c3460e343970d183950e4c3460e444670d28465117c34a11747fb1f787f91ffc7de1ff4a6f28d8a6d24dcb9624d4a6b28d8a69298ca362984b932e48bb93f4cb9a3f442fb2e782f93f5cb9a3f54fcf2e68fcd3f7cb9a3f749432e5894124fcb9624f49332e5893124ecb9624e515746491552d6d2262d651a348991a1429d27642951ff4a691fd466d29a466517b4a6917943fd29a43f4d474998d4546ed26646e5123499912147bd28647b520f4a19281396d29e39651f74a791f5089d29e08951b74a791b5453d29e45351fb4a991f945fd17e4b0520b45f9255481d17e492483b4838839474d20e47450c748390c542ad20e42a507f4a5907d480d29649450c34a590c1396d26e3964d474938d452f8d2362f851ff48b8be12d6d20a2d651fb4808b5947dd2062d64aaf47d8aad47cd1fe2ab51ef47c8aad468d1fa2ab50cb47b8aad20ed1a220e4227432822588ecb928ec620b2c6a3393f6cb9a3f661e33aea1e1758cbaa75862072e8a38d871cf6e89b5cb72909cb5853cbaa8f160132e8a3c9440c34a4405d2f2eba23973acbae88257ab0d7a299204c7e6204481f1f9881d39bca4a39b46a30d686a10dfc3520df43bb0d583b92f3cba22f34bc72e88bc52a2ca422a24a7f2908a7d2a1ca422a148ef1fb88ed205c7e6205481b1f98819258cba62584bd32e88bd1213c7ea21344770d68475259cba6259495f2e9895d25acba625a496f2e9896d3fdcbaa3fd4fe72ea8fe53fbcbaa3fb57a70029ce9003c00e74b454b0d78549153c35e15345470d78545150c35e15057970d7a1c50c4cbae0c443072eb83050c2cbae0c24feb2ea8fe93fccbaa3fc554b2c8a481476cf6e5ea47471d1954946fced68d14bcb0d6a2890ddcb22881430f458830e2e883763fe91da62897968d6988a8f4957e2f28bce2b089728c889e627fa4264699892623969a4a98b9620a88d288291be05989355e5d1da6288b120dd8ffa458989e3318ffe6298f6e5e9957e03785125e58ffa6dacba22c88bc95e9cba288f8bca2f3988a2af8b1625c89ea28080ea3f99896624988e36687f62e5882a2348932912887d476c3763d7cffa8e743772e8916289898a20dd8bc255f80de8fc988a047905e6da8bce25ca32227989fe4699892623a40a4a9882a23481de9014bc32e88a164178bcd0dde2626288ba2458989e33183763d7957e03785129029d2a8358b2222c8bc13d7d8a2458989e3318ba24f38bca88f8bce2c5988a34b8a0262580ea762988e1fd91da86c437789898a2458989e331863a0dd957e03785123d797970478d2e7494f5f2c48ba22c890d24a092864978bc625c8e2a9248f5d434cf1a3ad8f5f40d98a50dde26262891626278cc688f8d2e0dd8aba2c58bbe88f988a3d79896458988a03a93ce75d90d262387f686b91db01e8815434c21a029811a01c807a89982d93d7c9a2262988e185d892068a2290ddd1626278ba20dda3c662943772e68ba22f189728e3a23e27a988e62298922c380ea332a4990c3d162626837680483220cd969a55f830e853a3ee61386164588f5e62280ea2eb984e4348ac28d750d30998ffa2c193ca4f397a60a790d24a791da5e58cff3d48f4e5ec8ec633f614f0c3989a0c8969a0cd957e458862a2eba23a0ac9162414a3968c2988a03aa14d8e5cbae2b8a35d854c23e0b6430f62683225a6989e0c3900a6298f3f3db876e5ea430f458862a627989a0cd957e0c8969a2eba23a0ac91628fb984e0c3988a03a8cca3cfa14f751811a4a8c0720b64f3f626833655f83225a6989e4238bae9298ac23cfa20a74f820a853430f62683225a6833655fa3ee613989e42382b22c18b922caa39685489fa6238b8a2ee921248592a64a792a2476830e6298eca5e58f518e5cb2a62683225a6a3ee613a39692963ef2eba3ed929d89a0c8969a0ac833655f8b06099902e62997a60a790ce4a992a20c36397626833655f83225a6989e42382b22eb8b062e480ce8e5988e2e28bba))) (q (q (ReplayFast.packedGroup 6 0x8a6c1668a6659f2818215966c01a04465971cf87c9964caf292c658f04e804d962c0ea458658745690cd26ec9ae26e98a9960d7960b9657f18f87c995ec8563c56577374895d95cc7f685c656f2b8831595ac3b201365678d28fe5958cffe641655f3ad8f11956ccc64584d0b33e8d0a30865570e7843d954d03a3db86fe3ee654f313a54b3528c21951e29e1fe65433468f5994fcafa2c198ed94ecffa90f65373448f4d377cde63778c2194ccc52206652f05a908d94aca62901890d884cb8e884a4062986527298a3fa3c26523468928d947cec247b92ad316cc5a204651b43d9291943cd7a35c8819940cada23164fb20f895d92accc618b8f1d924cd7292a63cb0ad82d98e6cb7e0b658a720a92a5628cb862bb899e1fda49d065c196013589f314881d33fd05233f41ab06981aa013589b40b8f6e625ceca3f9589324f81d638a4d073418c21623cc62208588b20f8a25613c7228f6569b37a8de2748557f3528d95434c7f239ca3310a2c76a0c2400f003957e434828a943a2628fc905e628988a90f8bce0388b1625c89fe625988e2e38e8a8e650d32c18b12626a262628428b627a4fa003957e943a262628828a2c5a43e3fe86320c6969a0aca3ca08fa5022c5a43e003957e0c6969a0aca3ca08f9cc689898a218c90d2623a14e6298eb63fea4fa276a49262488d2946984e059893a47091c647291b648390d64ac8f120a78fce39c81e62cfa3321fc8901940d88a038a501946c25a2a9830a24c8706945d1ca4ac8fd98f2e33e3eb82dd434e43e3fea262628a4fa003957e55289d262298920388cc220a90d289188790a2e50e89898a2627a4fa003957e625a3ca62280e2330831a5a6824a75f988e0a28ffa3ffa43e2f398a62af8ac22748f6e3f99cea6248d9a059882a946428b627a4fa625a50e8f2988a003957e038a2626288cc20c6969a0ac824a75f988e28da4c66298b9a3ad828a2b09cea059a51629d89d2624882a369a51b21ea44a24f651702992a34a881110a2c00e55f80e289898a22f1a43e274989220a887a469a24247a928a0a290d1931d0368538f6e9315d7f1fd8b8e75f8a658f2e262628a4fa5528b22623a14e2f1a43e2e398a62768ffa9249892234824a613816624e91c23398e8a29a584f003957e0c6969a0ac8eb68f29cea29e827a1c1984e3f6861e4ab92b243591ca0a781d224e65135e48a69943c00e55f8336626650b09986060a764fb25c800e55f89c226f989a93e9889941c9328f38fcd940ccc242490d18e6c9fe279988e62487f620aa39a29864ff3398a6993ecb222f164f73b8876a3fd64f303388c193bc01245164eb3468d0620664df0af86f23dea4dd939c0a604464d33ada4d1048c0b604864e391f8b81937cfba2e08c4e3548d95936cb06092a215935e4ce23064d33698fcd933cada3d664cb2d48fcd931cabe930c76e3fa64bb2aba24221e64b72c58bd18b6e2da8faa1e1915c072044645321f9d7b75e8a6141fd07e43e4d5b2a98875255cd5a25588ed882c61e91560e720f896161cd7b24f3e47e3ee53cb239891d423c82a24d461733591fe48f430f01e8815003c00e25c830e185988e88f8bce622905e268989d09cc27e09c46170c3800e25c8bce417a2062ae954a622989e262861535dcfaa882430f00389720c3989a35d988e267897a622989204298720874d770c3908e626800e25c93ca4f3a0e66228986624822203c80fe35d60e70c3800e25c810a088508f626800e627908e839636b3e98b8135de336886821a0b68d76062a36a2075873067a0e5003c00e61c8a022838a1627a988e622989e6248b0e20a88d292d98a2330a45292298962c5a14e90f98a63fe8eb63698932471920e46b8f1a0a6887992de26261c64b31fd8a6623fa40746e91dd61cc00e6268b060c8969a0aca40692c80ce082a3ca73a8a7a09e8706613a4b6628861e0a790ce0b8915a1bca3da61c64b762683225a6800e92c820a73a827a61382b229e870609b8ac28f2830e042988a03f80ce9018b060b682e209586f21818ea661c829e8cc853243390da1fc915a89085be2a88875885cb863a2a21592cd89a0c8969a066820d060c252093804e060820d929e38e73a649f2998ce64858b91922cb8e1fda48a2994b5b2d692b5926cb16853648324c8e224739269914c23e09298962c5a33e90f8fae0ba644309b804d909c0ce21d63cb096825e73a9699003c00e8f29d3a18c98a1902d1ee4ab8fdd8f2d89a00383225a686068fb984d003c00e73198962be9d3a628a40a8f2a23e2f3988a3fe905e40d989e6298cc23ad90923c663cb0039cc68f264138fe8a61902c00e73198962be9d3a6288a360a3828688f8bc62f3988a2ae8ffa417903662798a63308b9a3ad8f1a49e927e8bd91ea339885a20a8a666248b3e2e38fce6238d9a8e5c8e22575d3b2c98bc5003d3ca4f3989a00398a28e5a4060c8969a0ac9d2e902989674ea3b1902cb062e18e8a29a91e6339909a485829e2e4a452) (ReplayFast.packedGroup 6 0x28d8b9a2cb975e67d94ce53282a614c8f6a16f915e45aa37665e917208990de43c91a24ab8e8e39f869294282fa20b88323f78d3a04c80db036a3452cbcb9a25c882a47c8aae426916e472a50a16f80e214c95e26858a0236992a6678485720a85be45b91f1035c23e2f38b2e25c8f8a0ef8856035996e660998a6538da63ff8cc23f68a8f8fa8f19035c2662a380d66ad99ca3ffa68a8f640d72e6826647394e25d999fe5379b0e0a985328f68f6a20a915e45a91a245c90de43c8a3e71386920a782fa0c6852604c80d6036a4ed473cffe3308f1a49e915a8bda3da3f68da667a4a8f6819b3e6afa63e5db9b168f68b9e20a916a47391a22d19c6a7138e0a24c485708f8bce2cb991a0998856656a672099997a2168ce649f8f16330a3da686485b28d8a8e29b885a0a790ce42691ea4a4a579216c85a21aa5ed65eca36457916a33990de2a38a6e0a7885a468595b6768e8a8f6915e4538ce6872a67a6308d926a948570998bce25c823e2158ffe656997a3698fda4ab920e99c8f1165ed9c65ca8e8a994595b3ff8b9a28d8cc23c6909249e927e8bd91ea3398fd22168b3e29948572e6826628d997a215927a45691ea20aa3da67c48572e6826628d995a67c8e8a8f68f16457916a33991a22158a6d656d95a3a28f1565ec26667497363a2a3da457831a339961699e8a026a7595b2e68a3620a90ca47c91ee339909a4ab829e21a8a6e2998efa2cf8fd1646ca366568b9a64699525b599723a2882a09790ca47c91a2339909a4a38a6e0a7886a3c5591b3ffa36249ea2f63f48fda3da8da6646595b28d999e656997a5b78e8a20a8cc22e5825e97bd1ea49e8f152cbc9722a88eba97a8eb6667995a330a48a65a8a02880466f16e874a1d387be1c186fe97d823e192863e17f866e99f8b2e97b8eba97a8eb665ea62a264a4d997be66297ba6622cba6869a3c2660c8a3da5dba68b8dd92ae9176687998a68668166632c08e8a99866872cb8b029a192ae3f48f623ee832239ca6625bc66872c0920e3c48e8a9a0c3225bc667f2239e7667d9a166809a1e36989924028afa2e18ec28c0cfda8c08b9179dc26614c8e5e3b08f6a16fa3764ab9e763f4466f17f866e6649b466839b4e6c785323da8ec2099892f36985be96d8fdd19bc23e17fa5da99b8e722c4892e2cf866e3c4a51249e99fa456a61d19bc66e7378f6a3ff9a0924bcb12976a67e19b9cde2e68ffe6cb97726829b1a28d82660a9a3da45aa37643c91a24ab82fa24b8fdd737cb125de9b36684826a8f6915e4538ce6872a67a6418d92737667f9768f1249e915a8bd8fd25de9a12665826a8f6667b2e38a6999dcc8e3228ae599cce7299bcfba99acb7e0b845bb1bf85ba99066579958961999cb8629a61cb1b5a1c9998cb2e989665f2689d7d996cafa2c48b066cc6657137895d98be62e5dc63fb2e39e7b8fe8a69737de7a6bf9af66779cde5d166533daa2d996ee5ba592664f58b831a5d35cdf3da9cdd242d1b624264072e3890a9018a69986d956661a61a65966235b6a6030c695c197ecb3e944621797e96cd880ceb698096dd79ed992648866e9885e772cb8e5e40283225df4e5f0c897852cbd002405894f0c89781223c3225b646730c896b519bd9963ff998d16ec7be1bf864a01c807e0b88b7a2df8fba3138eae2ff85ba12e84ca1318446259896e223a20116ec6fe1ef82e22df8fba1928c4e3ab8e5e3028bfe39c8b7a2dc801e18f874a005828201f808201c8ba61d3a5f63e2823e12d8d96247a33625c89d22738b2e3478ae6111894e0e29e761c185fe885a5d298da5da19ba63a14c85ba457914e169848a19c96ae64198fe737cffe8b6466f19b9e6e7e2a64e739466f19b86d67719f6673781ea5645e77974a21698d9e7a1b59e7664198fe3ff9f6179ede7a8149d0e993c1d2992c53256e5e7715886d679d9dee0719591885e5d20c8a215991d002989621788590024059781885cb020cda21654d664309582b60b865bf1228496812637f96fa6428dfa109990c56a15c9fd196fdfe696fa19d98fd98a14c9a05918e4622e4663b5b4831a56e66375bd831a576663345b91e598bc31a594662b0c896d5989cb8694466239768f1249e915a8bda61e9448b3e2e38fd26bf661f65fa5d7099a3d9974e5d6974661b2e3a4b1985c23209566132bda60f3a28b8e944660b3de86b9981c7f629966033ae831a57165ff0c6964d97ec31a56d65f71b9a30597cdb320c8976997bc3225b365eb3ad8eba66265e70c896dd978cf12977dd022e465db3ad8eba66565d70cd831a5dd65d3550832259557970afa3663de86ba3989795973d7860c89b4d972c9ee08865c75e1831a599445f04c845d970c9e62f365bf158a11996ec31a5da47c31f0a43d96dd16e4ae51e34559291454d1e245465b327f8bcd96bc7268f6637b2df82dd8b1e45e3b087268de92ad72de2c644f480b202825272d65ab3758ff1918e462484636f73297b28db65a71879691968cb2a34388b5)) (q (ReplayFast.packedGroup 6 0x3c65f4b0f99f2d781de0683da11a3c0a115781de068448efe83a5e073c18efa83c5dc77d29dc611f9e057d2c48e1219f6577bddee80c849a7d254cf533a1c1994cb1690f664f22d843a22e633b3ada339991cb8a2e4663f2e289aa2e466330d58352111662b01f808629f490b2429215989cb168044b532d48931988d20e8f0661f4ac91ca6c3591f06d991d986c3a232a66033c4a3ea3f3510f2c6910d97ecd5223b65f309482e997bd20e3c6418f89f818d979c0f2064820d4b0cf6e92492c12abc9364728aad973cc3e11148cb0e784e1063c18e09de27e0c48a7a09d88c9971e3e23fc65bb0618192013657b0ae82b694ac0fe03c804d948c9fa08864ff8d2978b3fa978a3fb64ef067821992ec10a08764b3336a4874819109910c992918640b3daa4618f9e37a3ee63534908cd98b6c10a27e88bd532c10a53262c709aa2ab917a5b696b627f0b0826e0c262173b085bd814df8a11fa051880c6d67e2a05211fa085872c72209a984e0a9916a43c82f9811c6fe7d1c2b20b7515329a91528725e7733680ee77fd0aa4915deb2548a25770c8d224e5dbf5948ffe59642cf0b38545737c2769105b0f26888d24a5c82a4a55acb0668a796a9c9ea2f35a074139a052cccb326625a171d2819a0c45a0790f8abe2b0a35167ce5223c659eb2e5a3e5678cb222838bd1676cb9620aa4b9671c8728908aad662caf69218a69661ca022f3584f09a984d65ec82a67a596f3ee8c4e3ab995b3028d95653c2b6647c8ee2e0591b0ad8f295b2d0662f355b31bf87cd035c0d656bc6fe0ba55ab2e387f694a507f025907d538ce8a21645a729a915216954df787848e81154cf8a390b9532cd1628488bd4a4cac290f51cf47394ca4a4a03a1289de9532c47e126849677d5293122848e78351cf4739f6e77084927d151cf4739dbe1279f51473c4861209dcd397c47e1269dfd396c22a0a049f7005a2a9223c07e089cc5e8b040d71bf80d68c6822641987cd215d7363ff973d16ed77a0c6965916ac01a00e8255089c0d61bfa5f6192863e17f87ce3fe903a418822616a888e16e866f0c896fd16ece5e1c99e7516ad9926839b4e14c82668b142271bf80d61f3906240e8ffa97d864a18f85fe089863e97d823e17f885616aa5e62c08eb619b45ab2c08eba98985ba16a48572c085fe3a2a5ea16a85ba19bc32247345bb9a087269a345ab0c8976d089c23e16e82263a29b35089c66e08f82269768b123da85aa4aba3761c98e8a987466f3a2997d16ec2269768b123c4927a8bd85ba3da85a916ed99673787225de45ab3f4a45e1ca91cd089e5da2c4992267e96f66848e8a97ea2d9035c6fe97d863e17f87be1d3874a035822616e8b1299b8e721c1866e21585aa27da68267e49f7099823e27d8b9a991885a673a6362849291216ca3621691d64798ce647a909a49f829e2178f1527dda120c8970116ac26608f866e53294ce39685aa8f6915e65e8ce66b2a67a4a489f66bf4e5b099823e8f6915e65e8ce65cca67a4a489f65d145ab28d826608f82a63da8b9a8f68532457916a456a376396914e45c90f2468927a4aba1ca16a86920be87e23c58fde440834230c8c7289f54cf987915e453a1ca35f98ed532c2660c894ca5db90029a354cb8f68b8693f915d215c23e19b94ca21591cf5b496ce47396dd532d922647992e473ce8a99148571c183220a9997e3a2997e097823e0b882b635e8256657807299e91d698e90e608381660be466f3aea5da3ada5e516ec226035874a1d387be1c186fe18fa5f63e2823e17fa0122f38a0a8f4a5b29708aea25ca66e39c8e4635fa642005801a01c807e06e84460e285ba3aea20116ec5ba88591ce2e3866e56c885656a51cf5b2831a56b466f19b81c607981f272f466f19b81fe0779c9919bde06770856278345bb09985c245a90de0a785ba07981d207f9d8d16ed15e453826616ea1ca575997a57345bb563997a5604227035874a1d387be1bf863e19285fe089866e16ea0122baa66e8f4a5ba2f3897296c8a0a1c1823e39c8e46990807201f84460e291ce65d9966234a619473c26699385c298ca67916ec22619b85ba53291ce10ea5d23918221473c5fe473a65a099870608f8d7a35c8d7e53382568b0804601284460e283a2170a47e4578fba3398e7297c997a99e9aa1533c07e11184d2135820e2878e4d532d292284a5d14a4cd1635e8d722cb88be473c0729904b2f020882119be5c2376866e393843a97481a2087466f27ba5d1089c22616e8ec297345bb2239991089e3d29718ec298840d71d2874e1ef87061bf863e97d823e19285fe1dd85ba19ba0122f38aea2c880d608989722cb8ec26d09b2a6b5a5c6280892e6c24b2f25c997665596da661892e6598a02980492f2e38857234a4b1089c22665d995664a99a266696da6618b9620a8f6a369825e28da409089c26608997866879b426ca9ad62e7853228d8855089cb2e0899b12680892e6ce4b2f6759ace6ac892f14c8f6a24b4227) (ReplayFast.packedGroup 6 0x8b0a7e63008c0e37d93824e4936e3699eb59fec7e61bf82ea009804a095a6a68c6a6c28fd87c61c1a7e69fe680b083a8070428a19a00c96e28667fb3038c163078c022fc93827a8a7f99ffcb062be94d99fed36a4e0938a4e4937a4d58b8a26a8b129eb67f72c7a3319fccb168cc67ef1fb87ea27a81a225867eb1f987ea3008bf22c88a0e22d88ba0428d219f9c6fe5e5906674982e20a882ea08fa6c240e8ffa9f5825e0c894fa540943e2c48eb61ca8f6a3f492ae4ad90d643c82fa059820e03386320a767e32e9a7c99ebceb6902666b27e891d5e5c6fe99a97959a1e6523ab57975e5a6861bf80369b0804a01080263649c566618bf28b0832247393dd5e5c6fe5e5a6860b882a23ee8e7256b823e9f58026303804a2fc8d969f487ce17f8706095a65229c825e0c894fa53ca7b62c4a7ae3c7927a4a390e6437a7df0be829e059a7db033820d9a1c6fe9f58026305804a2fc9d269948eae095a3e5749c3220c693215e5c6fe0c882ea0098c160128bf2095a6525e55d079a194f1489dcda74992267cf83ee7414f2729187ea3ce8f262b967d700986fe1f9a6a601282560ba67d31be87d55e5d7961f9a6a61f5a203195a0531cf87cd7d4d43e53e93aa18b8026012804200d93de71586d60d99f527e79f8a19d86561cf9fb95e5c04a1f5863e5028546880979650fa0521b58d7e4f7605350f85328218d7e009804a01080368b093de715a0515e5c7365e562031f98a7e2ad8026012804200da7ca50f85321ada2c24f79c5688067cf19287d59f2c7ee291a7c70af8f7a2e067c33db8baa9efc7ee29182b22e067bb9ee901e40495119eed48e4009495968c7ee1faa575749dcda7499f7a0f29ff983bc7e61faa5a17a8dea24029022308a7b683b95ae308900a1f98026012a7b2544a6a609560ef83b9495840c32a4c060ef3db8baa1fb8a462e083220ac935d7a8cc227a89476403950251d9fcb3db8baa1fb8a462e082b27ebc31e4de5f931a585497addeb67e49fae158a12d7e4c5561549fc97addf9283b857a8405ea3308a7b653e802601280369ee864a190854642193aa0ee940a3fe87e6009804a9a994da095824a7a8853250f86eb1ba87361f35ea37b59ea20f09eb59eecffa1bf87d59edd01a4058ffe54094769ecc74e99c67af3bb87e61fa8cae331a686230810a4ea67ab51687f65194b5740f98951a1caee2e446831a18b561a04d0733d8d059e9c31a56467a30cd95199e7c9a668b4dc73738dc6308679b0c8935d9e2c0269e248ab22a891d9e5cffe5dc67930cd95459e3d5e61c895c59e2ccaa30866d313584491b0c35e0d686c1464c09a9b443470d191919e1c31e5a05c570d68476303804d6ffc31e5ab5b9b131820d128c4a26e29b9a1259b79128c4a26fa849e6ff44a312684a2715678331284369dfc0760df674b10aa7499ded0aa44167772fe8d959b9c4869b9677302ba76f32783b99dace4248a67671cf87c59d8cc920ee675f02b80a613a656b11ba5699c2e70a3ee675b5c487f65c16753551870e579673f2ea8bae9cfa7529caa7579c997219d4e73e2ea8bae5b0994a9d3c72a645674b32480ae0ee674722c820d705dbfe71583c270567432148a199cfcbae9cf96bf1c7871a1c496bd9cfcbaa2eba73e64b870e5b7673f2ea8bae1c287165c0673b2d98b622ea8bae1dc846a1b0673742f814d9ccc72a5fd672f1c4968d9cac72e1c996e19c3c0929c367271c899c19c8cd3a119671f3808c6a336671b026a70d9c5c97a91857d71c797d59c4cc862e98baa3528e3237d66cf001a6cd9c3cc7e0e566df04ca6dd9c2cd7e41e67070268c760e567035fa97e225e97dd9bfd20644766fb0c8831a5595cb772d85159bdc57e1619fcd9bccb2a04666ef01887fa8a781519bac05687064b331aa4b19b9c12e9b764b330ca4b29b8c05e87066df34e851e72ddcb611966d7026a6d59b6c51e0e181559b5cc769b4c51e9b3d2720e566cb04b84659b1c74a6b266c31bca3059afceb63ff8fcd9adcae23f984d63fa5ae39ad9a9e2619ae19aec9aa9ae5a9b25f898a6a666bb26489b66a466b725e899e6ab66b3257896e9abc20a28b66ab02aa6919a9cb1e3a9a3319a8c8aa311807a20755ab2bc95a99a7cc3e3138f4908bcafe2618b9104dc22e04d804d945cda66c38ec2945669b2bf89b6918669701e8c4622a881990ecd5631584aa36558073318cc2601494f2539b4973bceb698043f70fd9faa7cf83de73b43f790e83c60fd9d0590edd3e0f2a00d7d2d2624875cf72148d1d736dcda0fc83da1029cd5736dcda0ff83ce73d5cdb7d29cd9787df821289e21786df7e1289e1d776ddda7f19e4e126a0b9776e43a7868496776643b128849e7de6257458a43a89599099a4c072046668f0f383da7db668b38c92299a1d4fa330949d5a1c3225a1668300c80368f8667f78d8f06796667340e95b1998c9d22f4663798d83360c89521977c0d619561171219e25844ceaa314a33183ad1e645585ad80ce5de)))) (q (q (q (ReplayFast.packedGroup 6 0xe7a5ca92e99ee673882aa0d927a8828cae8b58445217c1be1878b1209a8eba16c8b9e3bb904a1f586560efa8ee613853245a915a45ba10a71aa08e437927a1b591f214a829e882a1e24508c2a31c885e8d468ef50f943aa3b68ff68485324188d7e84286d664152c30c892c1065c972088418b06281954b0c24656ba6c24b068d74ab80ce435829d8a8d11622f52c38a88eee4128746a1da55250294064b0a5dd8a8e2a298da2a2a35a8fda40cc5e42168ff2c490621bf85ba3ad8f6a0c6a81a4ab8632483a8de3c482520938e723ee8d7e35c8f728b0854a8df62a38a89922a3ec73e9f7d06256c62a30978b1208f82a61bfa87617fa8fa8a899961cfa7dda3ec7069f7d0621f362a33daa81a4ab92b643590f29f748db8a888d9a3de07a81284967d868f38a8881a2a268ef41892c2954626f1c8826a8f6915a89b85b9a3acdda0688965a39c63298368e311a84e5a37e60e59068db04e84f1a35d0621bf87061f368d31bd82e9a33ceb698368cb977a8771bfa3f59ebc24a3a2a67998bcf120a4a67995ac72a8ce61df13ca56a13b47a70c89691091c2468e1947e69e94862e28b021e99a322678b92484915a8779942099833657f9d2e9eb823e6289a6e094a3a606386f298b67af8ec824598bc7068f699b91e9c2468e19a7a521947e0ac8bae3bba62e6508eba187a3b20cd95fe74b86529839a6e202a8ba8e997ae9fe86f200390e266e8f8a14c9e2683d9f861e9848e813662f091a38669ea1df09e8b8a0cd87568749cea57f99ba067a1de25e9a5d877cb021c1876a9eb9a89839c2668aa588b230988a22f52530ed8ca9091c24669e83225c64b2f3148b2d253ceba87748db8af8a89091c6fe09188da4df93825dc833654f894e1d197823ad863298392525d9494f23696d6099a6c25bea2aa253a55299c8e721c1a1e28baa3d9236e8d22e782461bf87469b0825e9f9a62e0c8894e53b9a0a3ad82a61ca8f6a3f492aa4ad90f20be8166236a8626cb9253202a3a6299c27e03da875236c8ce234a0e66c6483303d88c520bcb1a4944247a3297725cd8b122e2899e2e49212486a2f648382465b5a1e239ca5525e0a45e9b096f9091e8ca2c497722e297362678b92486920e484a2f61bf8eee1d197823ad82465be8f6a3f487061f185fe18f90963c642471d197823ad8b123bb86323c6a8ce42542432998246090a86247b8a6223588da20c882e3a08e768d168cba32a8d39b083220979a0a663a2aa6139b4a456a26f954927a89b68cb1bf87469b086329f9894e98b8eb62c483226b094ee68297921ca8f6a6cb8fd297c92ae8e9920e3c68cae333a8ca60c662f0c8a62da33c63e1cc68cb18f80f20e98449a31c11e489a6f9a30c2be1bb82e14d4ce8a4d466d73308cc6555592f1c5870e64b56bf5afa6d65c0642f90b8f19a2fc54a17e68bb093825201368b72c486363c668b31d9a265949cb0a2e387f63a2a525a2bd03689668ab234882aa154d0333b8d028d268a757aa8a30c69705a27d6c20c695a5a26c2ba0b8689757c831a5c368931fa8a462b947a70ae81461e982da2e08a4216a594f00e8a4e653688f5c6831a57f688b5b8831a57268875c8a8830c69605a1fcb8a88e687b48a8c3e9dd687706483b203260eb83aa679a1cc7f6333a1b1825ceb65e44f9b2df8f9a0b747a72df8f9a0b8479782587961e9a0c5825e0aa1e6a1351e1e0961e587861e9a0ad825e872825879a84768731e2877e82440cb21180c99b5c70e9b5686f3db8dd640c8fe5a1ae86a0c9833e5d8686b54d832e59063632bda361a19d2aa45c8689a18ca362e391f587dceb687d5d7b75e88713c3cf0e2a48f1da17c9a23309d7d904d27a8bda6894d4cb8e2bd8cc21fda4123c7534f4d3935201357932c28b8e1fd8e8a5e4685b1d697a14a4d2920c464c33dba4c121fc9a221f60e7278a0e5a15ceb63da8da694142f32e788d220a8872469a40247a82f224d487f2e387f621f528b3db8fea5e28abe844487f2c4a3c2330927e4a28ce68908a660a3887da14e7fa1c0a389a13c6d214187b5a12cee23b58545a11cb222768bc5983cb12092a60da10caba2f1683f092a489891e33e29f8e721fc8f1e8918871a0ecda625f8e2592eca1292e68372e6a2f647aa8332d2a819a0bc9ea2f18aba2b089622de8305a0acb8e98166d71c287125b7665f0f6a6d58d5caf29974aff2bfa35575fcaf275f648b2bca4899cac71a9ca6827121a6c96b8e6ba6b85a9b2649a99a08c26e0c166f7163a6f5882cb12882483b1f88839492c606492668b401a8211a1cb861a15237321a6890a2c27a0a243432ea923501bc34201b4a7f2c58a7d5ebcb1a5eb68233da8712a06681f3698b523f5681b3ad8fd1a05e23a26d921e4988e2da04cede3b5a34a8b48fed8bfca428bf57935e48a61a03c98620a8931255cb8204f89559fec7020b85acb0ac9ac99b1c2b29b15eb71bf82ea009804a095a6269ec87e61bf80260128c169b0854a8c6a3f62fca7fa8cd8d92) (ReplayFast.packedGroup 6 0x5ffc89e226844e558c086623526b41995612d6e23e2c4955e37e88f23bb86fe41998222058bce1f39aa617f80d697d89721c18d2e235982e28d8b8e8f5926a2e797ca5ff8b5a603582f3bb8dfa34b8b1260b9abe6729802331980560bc25e3309c9260b825e2c48b9e3ad980665e99f160bccc22c4982e6c580ea676873e97a63d7330a435205e3d620563eb0a4829aa1760eb3ada8e567fc6324d4596f20588128af807a311844d558c2e22df996d557c8f23bb982203599fe1bfa012419a5f62c887ce0479f521c188d603585fe3bba3fa557a5c234ba8ca0c69ab6585555f3ad8b122e7955e0c6956228d8b8e83a95ce5838b5b0a98f6a2348b5aa065563575a3ea584555f09795620c68a362e79556557954e234882a0a98f6aa1890c98fee2ce97fa0ea0c6961d8b3c31a55c60eb1fd80ea75c5ad33a2824a83a5ab733380ea76259ff60880d617f88f23bb939688f906697d9f522359ad23ad8b128b3a60e67f9ab68faccce60162cf98398256b4ceee34b98426b4a8726cf5f533148811090cf6a1caa81a4aa92ae3398241608c6fe41987d5601ceb63da872a919485f75892291cce5f6174873217f8b121dd82ee21798063ad982298399f9608ceb603585fe3da872aa0692ae4838f1a331a60e60858071cc85d22c487760bb885e6018eee65fc73e9775807035a6726cd983a49ace8a092a3fa92a48d71d1a5dd1cec07e4214733235873a49a85d20bb8732946a5da0c6a8dd5e5c8b234b48d749a85d21dd82ee21786fe1f5903a235861e9bea639235c7c61c18b120bb85ba98d8eb60978b9e0a98f6aa06831a4aa92ae4ad96424c5931e339a86248390f228d88d2235a62e0be91ee3a08e76027887e3c68cb28b3526b17486fe1f1926aa34a7fa0ad825601f80726e684b549ac5d21bf87d640e825e9b0926a9d98e8a6cd99fa8aa997d49ad26a1bf87d640ea6fa18ca87a829a1321279e3949ac6fe3ea87d5312cc3e11345d398985d1304c23215245d39b0979639c8c12954a9125e58e721bf82ea0948c4a18fa28217487be171a37d174cc1267387760bb885e1bf82ea0948c4a18fa7e649a8edaa26a8ba09c8d8a0ec85d217e4edb3b98eda87e45d30ec82528a0824e37e8eee15285d22ff8d220b88b667a5a8c549ac2eaa48a7a5304e6c23128c125e58e72954a3ea1bfa5f29f9a3a63bba5e61954c13312979639c87760bb885e23c8c112a3ceb62a3a819304c63e1bfa5f217fa2820ba823e304a85212d87be0d6a7e68e983b206484f2086820e366897203380f66018e2249a90de8d44c131bf82ea093863e97ca28237e8eee656854a7d48c128e9802a1cf83b206484f21388d4a11d4c132fd8c123654c4b9b0979639ca552312a6faa4459cf0c69319312e5f623c86fe97c9eb61f187760bb885e37e8c4a9fe8b7a36299ce12d8352421a557979a3a5673e5f20d6a3a606484ca083821a02c80f69ac8a19312c6fe97c9eb667383528a5a2c28e980f2312a5c9673c8f25e58e721bf87d697c99ce7ada5529bea3ea8e9a556a48a87b61f98628b199058fad4fe50ea2c65014a8f3318a8d5e5e6265e5626f0ae847549bc89e49b88195e5e5f65e546e71b982e15e5e7b21dd82ee217979689ba87a18f85fe8fa687b5e5a6fa89bc2ee18c992289ba6358d4cb12097829d833c6fe1f15e97211a2fd656cbee6565797a4595ae09487760bb885e37e88f27a58f8a3bb865697699221bfa87a9fe82a2833a5e65e5a91a8e960cf17fa0ce10ba352083687b1bfa2d6833a37e3aa8d963048c0e3528d56a43a3a5833c7be3eaa10e85a85627f65e97a4595ae1dd82ee21788f218f86fe09382528a0a0ce12d835a1cf87ce3eaa7e63bba3a6064820e87780f648d980686a82f67a560cf18f86fe37e8eeea1ea052094a2821bf87be3eaa0cea4899061ca987da48c2528a082e247382ba956cd5611d60cf7f6a0ce85aa1aa125a559a45e91656b655703ca555a45deb61bf82521f58faa9be86323e2a13283ca9168a0a91f1589fb1a45e0a6a45a89a979a8baa46c3520d684b5a45e1320b89e3a97982ba12793d6a2e66fb1bfa765243cb1a8cc49072418b3a24363eb8fa82ee98d872a16e626f976a26e3daa81a4ab920e2c48f1189bc2ee89b9995648d9221ca87226655923684872e64863eb0bba63616ea6fa3da8cc6a06a3ea3c369130bba63a98da2c616e690f064a90b0e784e9a3ce092159a0818d4c1668d445f32af8ac217c59cf3ea99cea3c69078faa3c1a3fc94a2e0678f01f8255568e78e1ca872e56868ef029810da32c31a55a65cb0e78449946c61e98e63532c4825e3c4a51a0be5c6b3b88ff167bcab62e059cf3138c522a255630c695614b0c0a6061a8b9217c322217504b25ea645217e6c24b0824656b823e217861e3aea612673a26e41299f9673c26a8aaa635412e26ea3b9a11217c2464b086fe56b85b23bba8ca16c8f8a2c4826a3ae823e3bb8252217a8fe1cba2aa9f98d7ea1d943a8e9865603c8192)) (q (ReplayFast.packedGroup 6 0x21d65ef02e83b9903c29e903a43188ac16688a65eb0369a49978cb121878eba67c46a335586a1972cb7a0b865ab2dea21a203891d20cc0f608340c70318831240c9a22404187086822206180a60136557061820d627d89e247652f2809cc5944ca06944651b2818219944c2da95e8221298c7f629898a725d98a5926e32a46c648b2008b1a03180f622e518b4628f0d8b6c8028b65a9f10e82215fed7fa6a78cce60557fb3318cc25fe6483274a8428e564372748bc56adc80a6ada8b98fecb0297862cf37c91b13c7c9a23c7628b2c28e7b33085d118bc62e39e62471cba74d298e51229859d31fd8a613c7cb8e1fd8cc23c757cb5f28cc66744a632bd8b8e29861c73b9a44d84fcee23dba13b1d98fe93c7cb0a3c7548345694811bbc6ee0ba5fb39a29cd3734a84d7a5c7f68525ba3483a361520d27a8d8468b41789e692d45d33ad82a61ca8f6a601a81a4aa92ae45c920e3c285821578689036c5d200480d951ed08a42e4be32f0a8c22f84e271418e2551ac39a111535340d8f6e8538abe37c8fe5497d05e97050d32c889da2f44f1f29891de339a24249fa28939eccc63c34d6335888ed36ad1ae21c4cbf26988d294b4cb703384452f8d0368d98f863138ba2365a4de3528aca3f94b37330a20928fcb168cf40c71fa80c5240cb8e330a6069228ce62a8927e8f040139b0831e004417391fa435004c63200482ee24099c205ca889240c0120bb8eb698399b22c5a88a3ada23e2f099a62f199ba27aa3c266b927a9009b0d004c632004903605ca49a240831a6da95f64d495e9240cf6e40d82ee0c6a88e91aa5c22f395f62af95f225c8fe6366a51905ccf6e40d8b1288f946a6a9a43e9948bce2af89723f98d9a05c89029469352689490368a9a5633088d2497417369ba51a697401300482a60978b120bb831aa218eb68aa8f6a1ca9806983a89ea0695f64aa92ae4ac92b62c59cc646d920e435926243ca46a25c8f120bea88e39c8cc2331a3328cfa8a655487f2201823e094a846227a352a25839aa0e808e32b8446241a2c2014847a03ba31205bd0b6428401388f8bc2004816e05c9a2aa339a3905ccb12330980667f9a7505be23e2f080120978b1223c8b1673189ea05b9a3a6898eb68aa8f6a1ca98063699932a068cae331a6024ab97da39c90d60e6a3328cfa2be08f8446033a35105bdcc627a89722c5a23e2f080122c488f2330980669988d220a816e47189360598b162c49cc625c8cc227a9a6620aa246094a23e05c8f1e39c824394ca33105cc23e73189729f6909105bd20e46b8f1e4348871004c2a60978b122e7947a5209a326a282423ad8f6a1ca980669ba81a32f8cb62c59cc64aa92ae4ac92b625c89ea46d920e46b91ca43c9a5e3c482fa234882a39c8e7a05b817224c91a28cc8daa2cd8a3e1fc8be22408876014801146ccee21d98ff5090c7f62e38a360a9825e2c48b9e3ad8241436d1b24365b17411a5c12a6ca9a47d5abf3b88fe567ec2723b89e955ebc9ea731547311f9fd151ad0468f4509f30f8d1d3a1c8d2a1845370d1809242740db9b085d27ec80da18c825e174831e51b947664f8eba613a1ca8aa915a059831a6a0927a57ea20a11682468f08cc668b97ea042820d116e492a1b40db17480da7ec44572789ba1036c31e036421f1d9a1c5036c5d218c99fa23c80da3db8ee21d9a86e3fd82463668df237a9a5a25fa51a69a84566c587668b3821d115ceee19797ea84e8cc6286a13e5eb8d21087cee2a1b8f6e1d99abd036c25e2c482a61748eee6a08eb66018f6a983831aa069a6a57e92aa4ab92b645c920e43590f23c482fa39c80da091907a3318cc2a1497ea68b839a20297ae8b0a3f9036c16639e8e862c4947251a8d7e00386d61a2868e15d8536115845a0a780ce023821e2849a2e32d80d990dcfba3a7a1f967ed9fa90d62cf3db8ee23fd947651b88f28718f6e2eaa2cd90dc5d27ec59fb17486328f587063db8ee23fd8df2366a1c62ea8b121c3824669688d225fa51a67ea4360c695fa92097ea331925d920d47651b88f28b3c252290a2ce955643717487068f58f6e3b88ff6366863237c870e696a1c6091897e946a43667e525f388a4824978aa297b651b2348b129838e8a0928aa299e8932944d1ca47764371c185d28f5a1c61c38f6e3b89abf3fd8df26968baa0918d9a6af642b3c3a42a38863fb32b8cc2111810a68b5abf25f88d251d946e6af9a2e330882a92063d78f599b61c79a118f5c70e1ca9a818b3c2d62e08956083821a042894628659fb69a870e67e5fb30c799b5724c222254820d6c5c31a57e5abf20282da0aea21a6adc2727a5597b84c85927ec588f32983b93bacc023058eeaa24582f2fc8c02347580f0688a19235caf694447331d3a5a9174c5d22358731557c0d66084b5b03587d5235d55e23c8eee2d6a0124198b227d4982217f80d697d811e235831a3bb8dfa34b8b129b5a1b260b980e60187f6573582f8b39ab6587580f58495d63309805) (ReplayFast.packedGroup 5 0x6889a523308eb647899aa3dea3be0af823e18ca3c249ea40223994e269048e788f9a222e88a4273197ae2e0897268f88ce4a5480f0e9821e203a6c20c78b9e0978b122398bc288f8a028819a8a66e9a327318aba3ad82a61ca8f6a69ba81a28d92ae4ad91ee43c882a0bea22a69748e72c4825e9b0831e7c1832251b9a7a8f599b66a086329448a063da823e088a8d6a06480fa31831e97a43a7087a45a2f8a7da2f883a62c4825e0c78be29b08b9e18c832266d9a2e330928a64f880e69a824a3a2885a3c38aa249e927e4a3a40233990de29a8a6e8d48b3a1fc80ce8cda62e696480f51b94760978f6e2ea88e625c89d62039a594a2d84e8baa209203c766979928a203823ea2ea40e033a555203c2da0baa21a3eb880e2a248e751b947697988e52f8c31ea318bb240d8be2036a65269099aa18c9482a1ee8b264d65ab0e6843d916c31ea1ea8c60c88d7a69e615745c868d7c1cd7a52148e7290a5aa0b688e62e057df2619a5d39ecc522084d7740c8f6e91646c30af86c1087c21e0c786323bb865e37e8d762eca23e036a15640d97de280a2069b09cc62ba9f065fd97c639e97d97c1cdfa3bb8d2e33186323bb865e2e7825e92a980669d9a3a09280ea7c1a3fe74f64ab67099a666c8eb609294e15f7c63268897fa5f79a522c280ea0978eb61748f1a66a928e8ef90de08f829d855ceee34b99865fea155478cb121744d770c786323bb865e37ea8c6364a6c200383225fa99b60d98b1233186d6a338d7669a824a3a285ae478a4a935de88a35d8d2da22e12a7ea8faea2265eb2ec8bc297a6727891a726652421f0c786320878322a258bc288f97ee6a29a322c48cce9b0980666e68970c79a7a35ea8a5627e23e627421f0c7a87a087a896a278d7aa316897a328eee196a896a33e1361c0800e1ab9fb60c883665fa68cb18e861e5ed689740ca895087e87a0c7821da31c31e0c8a8a70369a45a27c246692a6c266e86d6364800d087c21ea25c32269e688b8a591160948a89a1ec31e2ec8bc240d998697a684313184b58c8c9ea8c8683b758909d627ca020b88b7a62767db40d9985239c8e6a2e674f482911d5f5c70e5f5453f189853d604c0da60464673ada4659bec07e8a566b337c8a19520ceba520984d98bc20e088816625c893564bc71e64b453f3a28eb614fa689983e14e2afa8ad948c3d69c343a7042a521032c3a60324e2b331850e38a660701fa901980c702a26522f0688dda48b65ff20a8976))) (q (ReplayFast.packedGroup 2 0x216927a49f928e2a8a40233990de29a8a6e8d48b3a1fc8866033a336084a38e6994be368e99a668a8eb61ca8f6a2f84a079b0831e28183228f599b66a09a6a3da8eb62f8e81a4ab920e18ca361281cb129b0831e0c899b66a085d232b8cc28b69a2d239c31e2e7825e2c4a8c688f8012) (ReplayFast.packedGroup 1 0x87e8123fa421308783a620388e69b0831e2e7825e2c48a0688f8a027318be2330863292a980669d8e8a0928f0e))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,14315832778760),(3,25814925356),(4,7929695071148575),(25,5840788570236004868),(27,20075359784997),(49,561963533549475467448880772),(50,3627344474259656839),(53,28504847017),(54,8812358572575),(71,26887659657),(72,4439367835581750919),(77,3500503850672786564),(91,137993),(92,2365334589792175872674),(96,1968078747975618465926),(97,7331702754583172),(98,3735817411837107844),(99,6838846670840452),(101,38080593),(106,6836922119429764),(132,13213634720287),(135,2365785725739809209506),(137,32928516740),(139,12393708111568457),(142,31590016667),(144,8599858838605956),(145,4331345753986341440),(156,6838365632402564),(157,6838846670838916),(162,34273574554),(179,16655259887259),(180,6838640511356036),(188,285798432680011038290380831),(190,10066995192540174),(193,21381065870),(194,25543128214),(195,14595962014345),(196,25543126158),(197,13078081645710),(208,17555867407561),(209,39487557129),(211,8178677569393288),(219,9024343486081720),(221,34418825929),(222,66940575),(223,15691170269828),(224,31316855428),(225,156429),(227,20210784423430),(228,20217230544935),(229,20217226874374),(238,15829951401606),(253,4185825808144715817),(277,16383071298190),(278,34288796834),(279,20486200251919),(280,32931145362),(281,20492642702858),(285,16105367230090),(296,29979920429),(297,199463),(333,1894047872303763972),(335,2310319751359136315),(336,32529542323),(337,32528492178),(338,32529540754),(339,16655125669522),(358,12944000739861),(361,1071571583011993445396),(362,55650955),(366,8952244917566560),(372,2310319753507403295),(377,6733227120217765),(378,13081444705446),(379,3027449752200130366532),(380,14936870577318),(389,290681581417453893118873634),(390,6777925768231022121),(395,13238136269234729),(409,7331424369669640),(411,8738527338611258),(412,8737565265936940),(416,11052161512006698),(417,24206461151824),(418,32405564111),(424,25412327067),(425,4511425016226477739),(427,45174949),(428,13081982624938),(429,88724),(432,33603810979),(441,50689690),(442,67207867),(443,49109652),(460,17626476176065),(462,30645766805),(464,25952075418),(465,66945719),(469,49114783),(481,25550745665),(485,17617467277377),(489,6415396702022700),(496,15490923985593),(510,11406618723912196),(511,11406619797654020),(514,55939717),(516,15696548434117),(517,14595962014396),(518,15695473642116),(519,15696547383940),(520,15696548432516),(523,8601510926979756),(524,27015847047),(526,14256690570497542),(531,15833181032070),(533,2347067000752829665310),(534,293118359199330689171336212),(535,4620675246528254632),(543,1182775522469694706232),(547,32928516757),(549,2273154701721233337481),(552,4439755275991616150),(554,8212279915549321),(559,15970888681608),(562,13079561968775),(565,1182775522676794748948),(566,16796194261652),(571,16108059989642),(576,605580976552881839960084),(577,22825623914508),(578,12426416296858636),(579,32805065412),(581,8811376985606810),(587,1588263248643527188),(588,11759150178276422),(589,11757088458443790),(590,11759150178276366),(591,11759150178274318),(592,11759150042745870),(595,13238136269221943),(597,4512023976262841487),(598,32130567823),(599,16383207118022),(600,14321487285390),(601,16383207117966),(602,16383207115918),(603,16383071587470),(622,3681986003142465553),(637,55650951),(655,32808217236),(664,2183831177381321289),(665,27025810055),(666,11970670340647444),(669,27952979976),(670,25543128206),(671,30254925972),(672,49102478),(673,4403127724820992646),(674,32805062804),(675,605636480077699451744297),(678,7516303143847104026),(683,285751209015182341434780686),(703,6777679272678298168),(715,28507736725),(716,1118157804030307627028),(717,13238136268427831),(724,11760047558270534),(725,17557086397166),(726,17620690892969),(740,12393708111573072),(750,20486201562637),(752,63292049),(753,59093200),(754,27295045803),(755,67224272),(756,34418831568),(762,8460704588861608),(772,32529540757),(786,15761500620936),(790,16864779538629),(809,8142874722520726),(813,15965644998665),(815,11757019470249489),(824,12674635349135400),(825,213845),(831,4494186806086561954),(832,4602519490029769378),(833,4494115958587740834),(834,4367733621030212258),(843,17074703667368),(844,49102481),(849,14961756705952810),(851,31599469722),(854,5911824443227778568),(856,14183645927050),(861,34288803473),(874,7587727005259697220),(881,8531211577296034),(887,4602202692574348450),(905,6633810031202566701),(906,3396511017660879766057),(918,12528190827142),(919,8596684682844709),(921,10492233063878159),(923,17212950832818),(926,28507736708),(929,7516303142908893722),(932,17209720669850),(950,16999797054114),(954,4584398230452530326),(967,2310108304884669001),(969,8777774769468054),(970,25012299410),(975,66974367),(979,17625670340792),(983,65389185),(994,25012299413),(995,8847113526539938),(998,67499668),(1011,13449243308649582),(1012,13449243308649534),(1013,13449243308645438),(1014,13449243307596862),(1015,13449173917031486),(1017,17626477227246),(1018,17626477227198),(1019,17626477223102),(1020,17626476174526),(1021,17557085609150),(1042,12393708110519885),(1050,65397473),(1052,65389249),(1055,2703729353600061149700),(1056,4439367835568381575),(1057,30645766788),(1058,203559),(1059,11757088458445326),(1060,6795092920142669832),(1061,4476028846138249758),(1062,221977),(1063,17074703682760),(1065,203529),(1066,207625),(1069,201485),(1071,207629),(1072,199439),(1073,207631),(1074,7498148007314492438),(1076,34418826953),(1077,215833),(1078,5066240080100758024),(1079,219929),(1080,30646815381),(1081,211743),(1084,219935),(1085,221983),(1087,201509),(1088,20493313791503),(1091,28642218644),(1093,51728549),(1096,217897),(1097,32932193941),(1098,45173387),(1107,213813),(1108,548644650502071925889556),(1109,222005),(1110,211767),(1112,23129511976),(1115,222007),(1116,213819),(1117,9502739432218118),(1118,201533),(1119,208769),(1122,605581031157650915618864),(1123,222017),(1124,1034856863838970322959),(1126,201541),(1127,203589),(1128,7732335187937758230),(1131,215881),(1132,34291178679),(1133,213837),(1134,217933),(1135,34289608370),(1138,217935),(1139,25277581357),(1140,207697),(1142,66974398),(1146,7444104811786046486),(1147,7588219999861902358),(1148,7786378383466204182),(1149,7516303143849202714),(1150,7444245549811274778),(1151,7083676930625537058),(1152,199535),(1153,208745),(1154,208751),(1155,215929),(1160,220001),(1161,15965241806889),(1162,17074703682728),(1163,32400837777),(1164,26757124263),(1165,33348768424),(1168,203625),(1170,37603274248),(1171,10844766802308628),(1172,8671741968485559),(1173,4439367835568378503),(1175,63292111),(1176,217969),(1177,4439367835577029255),(1178,2291727651861940238508),(1179,4114897349886708361),(1180,156455),(1181,10314249612040708),(1184,16040145817797),(1185,8775229330510472),(1188,17622434922126),(1190,8811376986659482),(1191,15695473642133),(1192,13764602696326),(1193,11759150178277958),(1200,3843903803296652937),(1235,1681505132091699915806),(1236,66962127),(1253,32405553809),(1266,27971127435),(1267,4620286841349306530),(1306,15967524833416),(1308,2364575727395786742315),(1310,151309),(1330,16588423123601),(1331,9471473955654148),(1335,8596684682582565),(1362,59087561),(1367,30254662313),(1368,28507736741),(1375,16524812327084),(1384,4582214040905596432),(1386,4087239075467788),(1387,98964),(1388,67207870),(1434,8811376986135194),(1441,8455815409222184),(1446,8989158978454690),(1455,4582214042785185310),(1458,59089089),(1506,4620675243831819426),(1507,3429221881669775415),(1508,2310108438563426872),(1509,8742248280051849),(1510,181047),(1511,6128983214411520585),(1512,25550470806),(1513,14311925762056),(1514,32932193938),(1515,30254931601),(1516,9024343216869080),(1522,2217218724401391112250),(1525,4582213068229726239),(1527,2217327018047162323520),(1534,4330647020657496652),(1535,3826420063579500713),(1537,1182883713795790499871),(1539,4331351331427132047),(1540,2069716193338273583135),(1544,59081400),(1547,17074703667395),(1564,1211226843260173083572386),(1570,1135511821040401456898184),(1571,2051487103507484191878),(1572,456370102411658609449678414345),(1573,17626477228782),(1574,66974446),(1575,7931079813046916),(1576,4510276845343252),(1577,22967089928777),(1606,25012299419),(1607,1182753896373262718934666),(1608,4583551327031819807),(1611,8949636777934367),(1617,17068247806009),(1619,8812203230206099),(1622,32677927084),(1627,7473132551368873),(1630,4402140564692168725),(1631,17070935080633),(1633,34418825873),(1634,1118157804029904973844),(1649,285798488128400087401924630),(1651,15415078076447),(1652,11971017158466121),(1654,558200063828146558086152),(1656,34418823825),(1658,7444104398663094806),(1659,17209049584794),(1660,310057506400483478959845398),(1662,617602501568634256439709316),(1663,4511929872980553),(1665,34284602015),(1669,25945779345),(1702,7895344994361935),(1703,16039603950225),(1705,34418826897),(1709,1163753587530411975191178),(1711,17626477223095),(1714,49888913),(1716,2182844295897182244),(1720,8458432946422353),(1731,11760322838567497),(1733,34288812751),(1752,8811376984807051),(1753,17626477194911),(1754,67224265),(1766,25680487048),(1767,4439155489700871180),(1768,14821433013742136),(1791,7893140329497132),(1797,7859056560601129),(1813,3356741605425482884),(1818,17626474052791),(1820,34426678943),(1828,32132375176),(1837,978832084474884268042),(1841,59091664),(1842,17144231355081),(1844,3534861313433741848621),(1846,11429480550953),(1847,6836922120737924),(1850,41757838),(1851,1182883750152165175352),(1853,8742248285587529),(1856,193377),(1857,4476030499710358112),(1860,66974433),(1864,8777776389260450),(1865,30115962911),(1867,41755271),(1870,65389264),(1872,48053905),(1880,17626477220583),(1881,174873),(1886,548755403131451269745732),(1887,1876493624525727752),(1903,2347067844215687135248),(1904,11759150178277902),(1905,12254091696683),(1910,15968194580525),(1914,4331880128472752271),(1915,6274522567694890),(1919,185097),(1921,4620286972878451250),(1926,8596272369131565),(1927,9018486444810285),(1949,271296174662301883736263684),(1950,13272492107934228),(1957,2364720546274667172408),(1960,2236279510273802961521),(1965,26223145105),(1985,14113715576896),(2001,49364628),(2002,189281),(2004,28507738309),(2020,16655798593170),(2027,15419376713793),(2028,605636461778523940220973),(2034,17553582506049),(2052,59093185),(2060,605581067188650991722552),(2065,50675348),(2068,34410428599),(2085,2310319750954390072),(2099,50691256),(2105,8813170423351),(2106,8813170436685),(2107,17143550808771),(2112,6874166049669151),(2116,60141781),(2117,3320915998990948907),(2126,17626477227191),(2127,67239607),(2131,66962136),(2132,78869),(2133,7516300940524934170),(2160,10280714513697284),(2161,4169151857939541654),(2162,8322989964814),(2163,10387094950400016),(2164,49888918),(2165,17072545414264),(2166,8741143252115576),(2167,1125715986284492532292740),(2168,25855734900791),(2169,34426711278),(2170,17626476176079),(2171,5588619562387009046),(2172,10915272985439766),(2173,310085868431978237435605040),(2174,16661034392226),(2175,16661037286562),(2176,9024267638370984),(2177,30255717009),(2178,25855734894647),(2179,27836912270),(2180,1071499419523797518348),(2181,5588936221332890646),(2182,13353362459780),(2183,51730597),(2184,32936921749),(2185,2347068377903649103002),(2187,5912916810046411332),(2188,16935246204054),(2189,17209720657547),(2190,12393710260369481),(2191,59085457),(2192,217929),(2193,3465321331036290591),(2194,9857681042974728),(2195,2291727826956476304520),(2196,8739493974675513),(2197,4476028846677742124),(2198,34426711230),(2199,63530651),(2200,127713),(2201,34284600503),(2202,10351220562611727),(2203,16105367230107),(2204,12806297311397),(2205,6733227524708517),(2206,7155734524663464994),(2207,49888915),(2208,44124804),(2209,4830536185983276036),(2210,2310319754711430687),(2211,203557),(2212,26486067365),(2213,23129574020),(2214,13081306783247),(2215,166669),(2216,8177094997658248),(2217,6838709228997764),(2218,4512343256755734),(2219,8670293210001062),(2220,199467),(2221,31317905573),(2222,28506688165),(2223,27432946341),(2224,30646815364),(2225,4512343256755743),(2226,44912805),(2227,34291162807),(2228,4602202831495201954),(2229,45173380),(2231,5478632319866641933),(2232,45173397),(2233,12944407090330),(2235,185137),(2236,13449243308622391),(2237,211839),(2238,32139219112),(2239,8670639898856598),(2240,605636407631978352910398),(2241,96443),(2242,9024343485289144),(2243,21380014731),(2244,9432784883685892),(2245,10915272581735446),(2246,96415),(2247,96277),(2248,16385488817297),(2249,6037925232794699784),(2250,8988677133927586),(2251,17626476176031),(2252,32805857988),(2253,27836909713),(2254,13449243308358715),(2255,32805857940),(2256,14252096437905),(2257,276136600307031751799606276),(2258,8989294401258658),(2259,295535712162958065967576086),(2260,9859946765887496),(2261,2039292057778137096),(2262,34423030473),(2263,34426707134),(2264,13238136269744696),(2265,67233979),(2266,15283962608282),(2267,620148143749420552611529890),(2268,8777913827689634),(2269,215863),(2270,65894548),(2271,9023992086743168),(2272,6777925770110085697),(2273,98975),(2274,34423797915),(2276,27836912273),(2277,16383207119558),(2278,128660),(2279,67236577),(2280,34423826108),(2281,13356853955716),(2282,8460291593556135),(2283,17212542391450),(2284,81556),(2285,50687647),(2286,25953924792),(2287,95892),(2288,6777925770116633144),(2289,11757088459230222),(2290,75923),(2291,196431),(2292,34423030417),(2293,4583551739885551135),(2294,10915478741216790),(2295,4620498636255623340),(2296,8989020060222626),(2297,34423797908),(2298,4265085752349241),(2299,93855),(2300,63292105),(2301,32397162680),(2302,1182775522677467684920),(2303,14595416730249),(2304,211791),(2305,1071499419523528271884),(2306,605636407174237379394619),(2307,491939214894156519843848),(2308,25924320133691),(2309,16588409740424),(2310,8530729736176802),(2311,9024756205596856),(2312,65383060),(2313,5913549028156804164),(2314,1182775452104313053240),(2315,605581067505790837878832),(2316,5912387943879447048),(2317,30255718093),(2318,32265819813),(2319,67224280),(2320,310085877745739546274864702),(2321,11687544483519044),(2322,171849),(2323,4439684908055106198),(2324,548755403131451269744648),(2325,13763931607686),(2327,26268053304887),(2328,605636479971047367548990),(2329,1182883750150548782136),(2330,63292120),(2331,66970271),(2332,25546017903),(2333,16662520235170),(2334,1211226662799667695289506),(2335,17279518606498),(2336,32002907853),(2337,185125),(2338,515986545802140491084009092),(2339,8460291861991589),(2340,17556681622690),(2341,7614145052117097),(2342,4602484373706075810),(2343,1182342260393806694420),(2344,8670227180917398),(2345,6022413736008782918),(2347,8742455384328360),(2348,1035020965675075127821),(2349,34418830032),(2350,16588416033422),(2351,55915653),(2352,34426711199),(2353,66962079),(2354,13449243307596875),(2355,9024341599686328),(2356,6886012574029374031),(2357,2365677004308444442760),(2358,8812358838864),(2359,4620145551691839148),(2360,2125490676725617083546),(2361,13763260256900),(2362,8776947720344196),(2363,27971632785),(2364,8177644761352201),(2365,17557083483807),(2366,16383207118025),(2367,4620673869442284706),(2368,8706511870202504),(2369,605636479971939107771462),(2370,19253279074312),(2371,32399002244),(2373,1182883430601354148919),(2374,32400286350),(2375,3534842632115397881366),(2376,20218437193225),(2377,2310108441115662921),(2378,3500750621911618697),(2379,30254930577),(2380,27432946308),(2381,9024343216844969),(2382,59093121),(2383,15421662081580),(2384,4620463861112598697),(2385,9471478259026436),(2386,8531072930383010),(2387,8636833413563554),(2388,66971841),(2390,25009673866),(2391,6777926182836940856),(2392,2346777783220318814252),(2393,2365785584796439774370),(2394,13449243308357151),(2395,16999253881998),(2396,1921998826287517700668),(2397,8988604248200390),(2398,6837403560780425),(2399,9020487664496297),(2400,16655394104986),(2401,159513),(2402,11842317735945),(2403,3500820990655270020),(2404,1660320842412233236),(2405,17618139443383),(2406,13763259208326),(2407,16588946611336),(2408,17555867672259),(2409,3284683114657634334),(2410,12668989950088),(2411,10915898976923158),(2412,34423030477),(2413,196407),(2414,6836920374337156),(2415,9018898761669157),(2416,34423030479),(2417,2365785303046307806370),(2418,104124),(2419,15759486568584),(2420,17072536494200),(2421,21319294416439),(2422,8952248132759136),(2423,17070935077558),(2424,1182775028582410907158),(2425,44376711),(2427,15829951401615),(2428,55933061),(2429,99003),(2430,27702433418),(2431,5911824375046506504),(2432,88715),(2433,32927468181),(2434,13081982624922),(2435,66962110),(2436,2310108438563418132),(2437,28501158532),(2438,8671741968485545),(2439,13484357070920265),(2440,7588573703043322424),(2441,59091649),(2442,29046950533),(2444,31182898824),(2445,15418168778810),(2446,7893827536863286),(2447,12393710260367437),(2448,28503517828),(2449,12393708110520397),(2450,4041638730349176336),(2451,3898442266683994793),(2452,67224277),(2453,14321487285439),(2454,33344825433),(2455,2021310365301481487),(2456,17622441762509),(2457,11970671011736084),(2458,14114657503377),(2459,67233980),(2460,66945726),(2461,8213862748890262),(2462,11970669802986004),(2463,4618313341031708684),(2464,17556679805063),(2465,9024274631870689),(2466,26267917517371),(2467,6625946055496231),(2468,13766483055238),(2469,31326309001),(2470,605636479972147551310398),(2471,17625670863576),(2472,31328406153),(2473,65383108),(2474,13766483585673),(2475,4331351331427131017),(2476,4602132323293829320),(2477,17626477186711),(2478,7262026296771153),(2479,13449173917819502),(2480,187),(2481,50675345),(2482,20492642702861),(2483,20973141118475),(2484,8425033531740808),(2485,3608800588281991696),(2486,529606906612591493387268),(2487,1035018993425958576143),(2488,10280714513697293),(2489,2021521471400058893),(2490,10280714513697289),(2491,1804118820294498826),(2492,8775843361131652),(2493,16792828277269),(2494,23129574037),(2495,185127),(2496,2069753493177038569512),(2497,20217629527567),(2498,2347248839510429104301),(2499,20218434833929),(2500,62771935),(2501,310085877745176252184828478),(2502,20218434833935),(2503,6489096157701104168),(2504,20493313791498),(2505,4582425427116588575),(2506,6768202503454263),(2507,2345768479916733255710),(2508,2346201177255962234911),(2509,14252696503849988),(2510,4023979417756329133),(2511,15350261967935),(2512,8459670569719881),(2513,16039742349966),(2514,31320526473),(2515,188199),(2516,2346092744527199895056),(2517,2346201817042747686455),(2518,1958964517782580133918),(2519,31988454023),(2520,16036109831814),(2521,25953398967),(2522,17694252715176),(2523,16448426692230),(2524,16448426692233),(2525,16523738585260),(2526,150281),(2527,15691170269833),(2528,31317904009),(2529,7892865451590184),(2530,595936515325344499736593541),(2531,28497488530),(2532,8947707548320286),(2533,2217650082123950112798),(2534,13426109235776),(2535,2069644977964768854033),(2536,6062589029406750),(2537,7893138450438175),(2538,3826243522003241536),(2539,23380885547597),(2540,130753),(2541,15419369124465),(2542,8953899163648609),(2543,33612727967),(2544,66946719),(2545,29851489467),(2546,58295995),(2547,17625656948905),(2548,34410426541),(2549,65373889),(2551,63275710),(2552,54363835),(2553,51216927),(2554,8742247204226705),(2555,30253352593),(2556,32808217284),(2557,33484286660),(2558,88730),(2559,30120445529),(2560,1135567161026332116225166),(2561,2217651881828673725065),(2562,2217651881828673725070),(2563,11759152459977801),(2565,2309826003128586800),(2566,13449243308651070),(2567,1807026913035714494762046),(2568,21381064334),(2569,20492644013581),(2570,11968745252885012),(2571,15489707090574),(2572,13449243308369470),(2573,1951520241139921339317270),(2574,4620675246528254664),(2575,3665026610401862),(2576,13150698424463),(2577,59088585),(2578,34290362002),(2579,2953788875111890972717),(2580,67233965),(2581,605636461779557018012731),(2582,49102486),(2583,2183723905202792456),(2584,7516303142908367898),(2585,6903811391202550810),(2586,7895889121159233),(2587,66972913),(2588,1211069177261213453947433),(2589,63275704),(2590,4601602148200906806),(2591,12393710260361801),(2592,8950044010512415),(2593,8950045894310976),(2595,8457464685060160),(2596,16934844335766),(2598,96395),(2600,7050089782607889),(2602,605636461779557018800699),(2603,34290123454),(2604,66962103),(2605,13238136269754433),(2606,7507624615810182),(2607,2273315703342694476946),(2608,95917),(2612,50682516),(2614,16380781743243),(2616,16380785941158),(2617,8812364343885),(2618,16589365548177),(2619,11564237001348),(2620,6627330241880085),(2621,4618312384736418346),(2622,63275703),(2623,4511425017170179215),(2624,32927468164),(2625,6904026559683007032),(2626,16378096852103),(2630,49371811),(2631,4401998446357409843)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s34621,get4 s34621 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s34621 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x91a925e41796222ac8abe2b0963625da1d273a8b9620a88d21c18166a51826624d964e47191ca40191ee4aca831959c93a484564309ea1d1575e56659395d65928eb635e9646a4995f640386360ce964255296128f0927a8bd9cd39a2a959575e5665938d7a591a92657d8d92563a2629c686f25759cd256da3eea1a5cd31c4900e1809cd2917671b898a9269c6695f3ee8f4e3d48c8a91f6927a49a95b9b095d5a49e92635e9646959964e3daa38654d83225909072552906659296122c48bce3ffa81a330897227492ae601963646b829b0a6a431a49e566593a5f657587261ca95368ed95b59e7c322590671b57da31aa1a6567959a7b257d65670c79536931a48b0ce96418e3e3e2879603330f8f4d75cc27a0c25b271469142422a7196c3c73611d4ff33b28ff160acc46207581f11e8d95178cac217880c14a5da5e6c690126c952334a5a926a4a90163ff9a81030d2320ee80c22b9519331f83c2464581b9e795f9602d01e74057d312aa7815f0c02a006810d5a2e0b27ef83c280648af3d188ae34b53cb016a03203b53b704c910205e90c644c510f0e580061194a7f374a3e295940f7088821a0b882ea04080f604d480327e880a44388024f2824e922a8b9060c18229f981e8e39d7260d4183060956e0cc97f28e3906660d53b31bda319433d0769704a7f29f93b26024a7f060956e0cc97f28e398360c6968a68198468ed97c23b082662e68b0e038882a29f91ea47b90ce4ab93b649298294edc18255b83325fc831a5a2a3b65f0a38e60d9a0661186e699497d23fea45d29fc18255b898e20a8a7e0cc97f28e398360c6968a681984628d8b4660a89329948da641d983d29fc18255b83325fca38e60d831a5a29a06611a3b65f08ec20998b9a47191ae43593b26028b0e038882a26391ee21d8a361fc982a29f823e94253b3060956e0cc97f28e398360bdcb2280441838e398360bd97f20c7968a88f819e602981ea56981aa57983e0608976234882a6c3893661181661db8a79060e38e60d82f65fca23e0c7968a74b82b24ed93b20b6a69208fa95a606980a4708ce6a05818260a695f8e38bc260d695b8e398360bd97f20c7968aa55e206a54cac2a53c19a73a42f71bfa38e60d82f67a5ca0262782e20ba8b7a020891d0bde38e60d939660fa23e602981aa5382f65f08656181a0124198b1660a88167a542f78e3983688f980a4e5983e8ed968a268a38e60da0124199d721d18b16607984660a82f609291d6a05694f8e3983688f980a2c38ffa6a9a652607982a8c7892d627e52e627638f0cd956e0c8968a0cea6c65fc42f78bda402369893a0bda38d75ce8464978d2e60f980a6a9a6522f3a43e047956e60a89d22b080e260687f67d49d7275a8dfe0c69d6e5a2895273a6153339a151a52c7ba19469473db89563f969431718f29a4fc3320c795197ffc3ca0fb9ffda4ec00e0cc833a564588ba4b988a28b664b99295d97bee93a7be9eb21599f997bec5921589ef9a4edfd27c6856e8426937757886a85f693321088c1a4bcb2a2c98a2d23ac8ea25b52974a5a92e40390226d3692f6d190126d4692ba499a8a4009a79a49d006406901e6d252974a59a7d1b8c7361b8692336989399decb8a74060339de806d740cb0280c4f0b2c08cc288e9d023c2691f01d8381a45ce621506153854a815a44c2a609a87220be690f023805207080eda36e84201fa28195bc95695b6133a368475841e1327e5a10615ea0f184ce90e7f3855684c690f154a91d9efcbae9ef68df1b585320d99f8924ee4028bd8939a35cb1218d8f11a33c3f29b868cb04a8155a31c09a0e568a702b841a046689f7da9faa0f69f3129ec2b229e68973db90363ee688b1dd8626651682f3b085c1932c2b29fe46e31b887c51b9c2b21b9493b24f893a2a8a4c9067c19ea0b682b3e18fe57c2c86a1fe5eff12aa2d57a9defe7c285967a968231d4a671a07da764029a6d6cfd0226cf65df02d8e5964be5de19456bf64b96bda05caf2a0a68130b0a821960e25e960485b2c38859624c99a624492f262892d9a6d00a9a667db97ca3a5914caf291462af8ab8f591ccceca4108731999ccf23d2662f2a88fdd933caba93365eb190a59595fd602408965d95de57640490225986577581900a57f655737b896d944ca4e09564ab1918f55916e28212d641f3b38f598fac04a00982558ebccf23d65e831a585f5765dd9607a9e818e3cfda2a8a81d40fd03e3b2a41e3d28d1219352976a3900a6a14be32f8929668c4be326d8be18bacaee8ba4e932918e91124c49281262eb39ca6658b6ccc2388622b2fc8c163ab615706889d679ec8e225948b734588b559acba659a584f0478d2e48949cf23889ce93e57df1d79789538c73e95f4f8f3088f8e8eb548327ba5754a5c9b65f7528f96e820d4a2ccc2a0551e385592a93c3cf6e46c4be32649a2529bcb7a0b64a0739c894d239cb022e18e8a79e862d21fd1be8b4461b3318619203e8b264c43a78fa887d) (ReplayFast.packedGroup 6 0x436a35156cc25e2e785fe3fe8ffe3ad885a56c831a560653f2c496ba5a78eb633380ea899d0923c558df3fe8bce25ca6522c4826e45885fe63e98b25aa8ffe33380ea09798f2903925e63761cb1cf93d1713d3d21bfa3b61d188063fe9b6a713a1ca899a53e4f7a7a628480f594fd3d220187468ed8ffa6da832289964bb9f79c4d899d6ba40096ad4f4c26e197480709b865e3fe93d2640832220153d389998e66a993d1899c74664493d24e5a2663699909899d9e2994998662f98f611898d5759dd660a755b38f498b94f4d59a0c688078ed96b51aecffa8f4426f09b86ba201863e191800e4f4a26656c900659096b956cd6425ad53db41f8b4d4f4c80618f831e00348072018f5e1ae507f406900e6444b4f642900664346bb1ae826e3fe8f6e3fa8ee2476880756c86511aed5b2003826e17fa542191833a003a5420ef8ffa4f693d264198629598b9a4038ec21c6826663f88061ae987e1b3a1f214c8f6a457916a8d3914e4378b4e0aa82ae49385a294291a230d805641fa6e91aecffa003831e5ab82ca3de86f28d986ba3a5a58156cc26e3fe95b18dbc33656661cb4f590024fa5c4f7139912640900a6425c4f71390169585c4f63f90026435bff63f98e30c896b1118c24a4a3426f872a262872864a003a4526ffa1ca191864a003a45261882663fe8b9a4038ec263f8d1220187b20c7a93a5ab8d320669cea61f821a92e8ac22b8826e14ca1f227b98b63d28462713916e638882a47c48072c3a53e62da6a62018d668db656708f824a90898ed8dbd3d64f78aea2c3a53e62d8ea68db64530ce800d872e452959a1ca003a542406901e63f93de4f58459872c7061ee863e035874a1d38736a5b93de4f5986264196ae61fa5da097a5ae0a9a1ca3da8532457a37605991724ab86923f7a7da1148d9aa42696f400a6ff0c896b9959d902959800e1d28671959d902950876e0cb96b5950e542644901e6416543401901264064f70cc9599914cffa935800e914900693d831e5ad64f71d88651935e65203564531dd86521d88766909c31e5ae5bff641876e6ff63db023886a03b9dfe33862271a5854101acb823dba225019c06a0195e2702a810d667cba22ea9079666cc769bf598f89782d9660c07a94c59738b888d9582c8fa582596b65a97521dd832e0c99afe58c8bc26509b0565ad9720ac86363bb877693298da1b69d420668d326b2996a1949cea6798706099826e14ca3da3ca9e2645782da453917208f868212385a165cc33258c59632caa4d5654cb2a3b4864695059434068211649cb1a04757bfa2ea4214a3d28ea0556d70a28b7e93d569b40680d956fdcde2b9541395986851c5c7161c899b9503ca42908a6a6020891694c528f475a4026294ef33fea651357cf4a3d48d061934a3f5a698990bcc2f2357998d0bcc2f26508ef20bc994228f999ea0c903666196d528fca3e9b0992528fe2626668eb60bc99424018b120ac862250394129a292ae0cc920e46b95bea35a2a288f819e39c9982654997228fa7f292f9cc620a824e1fc8972909928d5b5c33256f4ef30c796d5357c2f20ce994123bcd5e23b42f38e196d60bc832266342f3a5b95be8e196d62ec907288f999a6548b1241999869949aa62f39962660955e65c89722e380da1fd8a365ef8cce03a82f23bca451a5be3860c696d5892cb2a928509b1fd899ea0591de479a242426a24a21d696b2ca88c5a59d56a55c8ffe40281828989565a58cffe40098317c2cc2e7c2626b079814d443cc7e34e910d399c4a68aca26a2f78e659bfc3969bf8cd5a57d0063ad8fd90c5c76e06d8ff62dd8b7e25b8ade0c548d73a286322355b632f28d566d88475462ccc2462695b2928549a51cb8e23569274d780da51668ff54980da57b629f8a7815da1ac1d20719ca1a19c2b24d7935a886679f33296196a8da721fd9a355fed7fa0609b023329aa19c6c3560d684e9922dcbe0799d8d8a8ceb68d842ff0bfa8fd864d05e96c61472c7a95d7a9c23e8114f033c08f063bfa1913c0e19e3c0a19565ecc863529ea1217cf6e217459b7a9859a65e5f871659f857f7c56a8415f2b7ca855e1629f897cadf9e15ca0dd174cb0a3308ffe1745cd31fda451593ca12343a2a24895647109a761588e4028bd92a657dcaa23f34f0b4028eb63c255d7851a16e15e857e7f7873a7ca558f41da5b154dd646575958e57da3b641ca79e54d55d759195d63fe958e57d873e1bf958e1f395f5575d62254d8322575564b41687d5591d62254da79e56395f641c992e608563714ca8669175623563a38657d558f922958e0c79535575d64a57580da58856133448f4956dc9722f3558f56395b6584558f898964a9c6964640682b22c8a8462f1963625ca14e5939cd236992b24988e269fe958d56dd5d6898964a8fb95b69c6964640686123aea3c249ea2f6734964ea0cc2b22e8a14e40d8ab22af8ac2a519ce9929c82a234a4a59c6e262592a3f25848b0a0aca3ee56d8eba2e895d6)) (q (ReplayFast.packedGroup 6 0x9b096963da96aa89896b60bd88525aca5423ad82f62c380d218c8e8a9499cee5a88d9a369a4825a951778fba2625ad8eb60bd80d2804a46a00396b218da3c249ea2f69a2a6c25a543c70f1a0a1431d90a03698d141fcbb25468a8296c9595395ceb618da906a574e2b96d8cb933fca369784cbb09985328c54a9b0928e8a2164a830349586036959920de68a4ab920e189a2a11aeca9a4aa42f720d86ba62e82f600383322f095811aec8360bd800e2a088361ae98aa0bd800e034a206661a52e2b08b2662c98be18d99425a7819e62b90366308da632e8cbf4ab920e8a84cbba57a68a1c197a261d4b4f1db9ac91aec8360bd800e1ae8a830cc958124ec1b62a046bb20da26262f88f22ec80d2036969ea0c98c220d80d234c9d421ae48372d3954a2c882f60038bb288fa8462f18972898a14e0cc85c30349586562959a56780da3ad8da654685c28bd893a3f681661c18a79170d59e3ad800e18d80d249e925aa2da8d61708f6a9b09579170ccba32c800e5678da60348e2a5468eb623492e24b7a6be94192ae4ac8aa620da3764729dc20599cea29e827a1c1957617085be3958da6234a8c6444911a47f90c645d8d452d3c2f68fc800e88f833256542f70bd8bb2034907262f8cbe5608b4e5a780da62a90666614b4f41c98be0348b4d32fd07262f80d20c6969e2d3da068ed86e663086bb614a0e661d40d33fe8cfe1ae80d22d390063ff800e32fa35a4e595821bfa31a0c6a53d32fccfe03486ba9318ffa6da98dd2d3ccfe034a4c63fe9b6a63040d333f8ffa99480d21aea4c62f38b4e63e98ea27a89d2279959e32f990e038824aa174b4f0348cfe3fe86ba4018ffe00393da2d3a5c256286fe8c6831a5a94b4f1ae90060038ffe4f695961bfa31a0c696b1034c0d233f8ffa56d40d333f80d22d3907e63653db3fe8cfe2f3a65221486ba3bba4c68f4998656c86fe557a25692e4b4f0c68cfe3fea652038882a2e586ba2c28eee93193da47191ae21e88763bd8cc280393ea56c8b4e28d800e47ba3b609982f14faccfe3fea6521aea4c603493ea1fd9c4e63e600f33f8ffa99488521ae8eee5aaa5421fda5b25a853db20a86ba9318cfe03493da5ae9c4f40198db608800d4f6cffa33fa43e2b086ba3bba4c68749cea059893623493ea1d293d94fac6ba9318cfe0348ffa96c98da40193ea00353db4f6800d41fc6ba3bba4c633f907e4018b4e2f0959d32fc6ba9319c4d1aee3ca33f8ffa93186ba41f990a8f4a4f51aec00e8e1a3ca33f8ffa5ad86ba99498f51aec6ba642a4c6644900e803800d1aec6ba56683261ae959a33f8ffa003a43e8d690ce2f38aea56398be639897263580e220a8cbe1fda3251aec6ba33f59d347a91d6674656398a8225953e5a65ad64c79319871950d6b25ad8cc25a764c733fa3ca0348ffa931a43e88fa3d22afa60e661a1e6a2c8dea135a88a427957e9508c561106543034a2561eca0a1931ccfe931a93d94fd6b28fc969d905c3560d4844100fc03200f81ba9c663cb3d78cfd75ecaf21fd897620a9d7926ec9ba561899e560609f22c8a2d7e9e3ca827a00a0f09fa58f2e3ca7dd83d27ce63cb0f183ea7fd626b9538e4d826c73e1f45bff7459cfa0f09ce14fac74a1f44cff4faa00e0039bfe641900e63f8cfe63ba5420348ffa188a26a3d38d0e62d8d7a1ec9f5263387f6826626b6ffa00e003a5424fa99069598e720c796ae8c686f261fa26a096827a6188ec287c924e453915d89ae00e00393eaa4e831ea5396ad84ed15a87c53eb803a45133fdbfe95080d29a987e684e901240893ea33f990d84edbfe950a6a61f980d24f5990633f900e63f600f1bf80d23fe87d57fbc12a89a4cff2c78ea633f5f0b0c8a7a16ffd8720ce9bfe3fe9f0a6408eca9304dab4718efa36a5f0b6ffa822003901a91b98fd6ffd6ae0c798739ec800d593cee284e517f0169f09459c0360128282a2451230c696ad40ae00e0fc9fed201cb720b847a73ca8f8a8f2426f3b2a86d034c26e034880647687661d3864d1cbc07209540d33fe80d28e78805034c0d209b872e193800e0c7a3ee5ab472f91480d32018642034a3861e980d28e1a6fe034a3860cd880609b85fe3fe900a3b082662c191620c89bfe54686ea9f796961c1853216f916a437872e94280ce03a969e59384d2905472f08f824a90896a9104e6a63a98c5261c40d364180d28e196ad034c0d204ce6c261f40d32018642618872e0998ec21dd8eee09b916217f8f6a14c82a616f915e45a91668dd917243c91224ab8692a448fde1148132059831a366910244c9136431917e13a902a0e28dfe3828da610480d205e53b74ed8fdd201c80609b865592ed16263480ea4f4631f5a796a633399d9872c31a54d5c4f6368ffe63458df6308ffe62e55b363e8ffe63c53d325ca31e75f50db1fd9d69201d3d21bfa31e4f48746201a1ca92e48072018b1271393d28ed874609b916217f8ffa2f398de25c8e8a94f8b9e09795b26308cce03a885a) (ReplayFast.packedGroup 6 0x7dc9f561219dd14e8e1064e89f867ca53a384185827ca51ff0b58b8143dc32a4d750ef1f9a6a64dc507f41f82e124fd0f64ae90ee4728da61caa62e24f4fc30c993213d7c71250044f70ce84f63d793ea3058c1e2fc84f63038c0234c91fe3d79ea253c82b22e58a362bea7c254093a2527882a35e94ae118a1523f090ca099860d4e8e0ee28483324c851ff0c791fd4dbc3320c792d64de8bc24e044f70c784f647fe2624db44f74e8a26213d92ba917860f0ce860d13dc7e69a98d32898a7fe4e887122e5918e0cc833a4c893ea9328a364f784f6527882a517860f8fb940913dc6d21f98b2a47f940a18387b6a1384f653c94ca4ea545f099a51e917543391794020bc53a34e8a2620ce9501500cf6a3698fd54fac7e69a994d94e8c31e9f0833a74493794dbc33a4de4e9303893e934ccd325e894d536ec2be3a44d334e8945e5ae94c64e8945e56694321c48dba34c940136ed4c236e927a53193a251787e609e936e53486363ad8b123c48e729fca2a252f536f3b495b536ed4c253193a2517a2f6614936e56694323da87129a2a45e3f494d25008eb22c98db9566cf7a56658534e8831e51754c34e894c251754c74e8945e53194c30ce94c1531d3a251797a2535900e40194c641a94d15e8d3a2517a7c25aec31e4db56a70389cb1588c2be1dc559b2eb82ca3a453a34e88f7a9ef95994f9cba29f253a350c93a252f93e658894014f9d3e6534a7e64dba82253590c63fe900299494c14e8c04a305854a50c93e653480263008bf200d8a523a2a22a5889402182853283c80d64e883ba421a0027e583c282256238ed959956dcba22c9a89156cc436a4753e74f9804a00982569f9a0464db559b9f9936d47fced236ecbae09ea891040c1020884db736d849a123a03d36dde1211f9df9367cdb62f78db9351c70e6864cb3610901660e406730a886a01948df10ba90120ec23e8ba467f3ffa33a4ab920e2bd861a28da3764ac92aa3da8b9a099861e878a20aa0b85be47b8e8239d8cb20288396444911a47f883a2378d9e351867ea185597624a431561caf2759a815560e9023d254137829dca11f9df14fac82a1fd88d297fa44a24d441310493e71f9a6a54f8e7da03553db3be8871104cb1e1044a8f3da8a8d4b8dce60f59f3545dcda6588507f3e9a7bd38ac992369941134ccec238a45c30bd85c234c90ce41f4e2b38aa45d433c0d2431e45e4aba3761c98ec232e507f9b082f62a0987d34cc2f67508a826184aaf27ba4ed2a0e6c691445c3641a31a1bfa4510bdc0d22a0907e1708bc20bda26243390c62ab990a64393e24f99d2ea5598d218c82665e4a2aa63c98821bca7d92abe95689890ce43182f60678bc24b890660038d322ab871a6444d331848d32034a3c249e915a6b2870645d8cba62152e3a54a43d45dcb0a034a3c2330927a919a4028bd8f6a2d498792abc0d2644990a639a516635493b330a465170ca8241f8aae0bd90660039036417a26203485c20cc959a56795961c68e563668da69209589170e26241982f640d905e2ec800e18380d22c38332566959e56595861c68cc2268a4661708f6a24e95792abca8241f8aae8e1800d2abe2620348332566a43e0998eba2c482f69948bce2b0953673a8a360598aae5658cc245d89d25628b9620aa5e145de43e2b09cea2f39b6a06d8a212abe65254d8a362f389720bd925e96c958a5618b9620a88d22ab50c73b08eba644507f2a0917641f800e431833255d50c7898986a0bd80d22f0819e619985a431986e433d036661a831431c6362628cc22c28da687d878a395507f2a09176419a262681986e2e6986a3ad986a994985e0bd9b6a0348e8a092863264b885a9849f0e0a198560ac89f675199864a84cff3a98fb92a0ca8289891762ec80d233f969261a82124199986036985533fca8241f8cfe2f082f6214a2620c7800e4199aa69948bce66198e663d955e25c98d620aa256a0f4cff2f0a2620bd8bb203482124199aa699499864318cc209a8b9e03490ce63198ca20a8cfd433c0d2036507f2f0a2620bd80d25ad96b23ae907e0039066433507f89896b63ae8bc25ac82f6034907e5ae9036433e65266196aa0e996a141fc2660348eba184a3c249ea2f69008b0a1c68e562d4a83636696a6209a3212a0d17689882f62ec80d2a4f800e419a43e9948bce2ba90ce566951a2a0957641f95363ae861e2e7825e2748cc228d99f220a9589433d0661bfa2622f3897290f8aea99482f621480d2038831a95396b65aa96923ae8a3609992e2433a5b28c788165a891621fda4d685252e328d96b625c885203496b295083a667696a227496a5496cf6ea0e517745da3ee496800ea2ca4252d4c82a2628da62d4a6bd45dd1760c7800e496d0661bfa051431c0d243151772e6a3ee0bda2622c391762c596aa28da6c25a58f6a4968dfa4178bc2497a5b241f8bce5a996a203889722348b8e1fda5fe4b791a608f91fa0a882d94b7cb8e234a591496e3ee45d8b16))) (q (q (ReplayFast.packedGroup 6 0x9fa91651f6e43e3e4a7bd19fc33a53e422f13d816a08b867e60b833a7419fca1f64e933038c163078c022fc9ea2541901e53c47db3058c1e2fc8c0e30094f27a88d325408df641e8da686f4753099a5e119fd04208b816a19f831e4e0467f05a84f62a98c0e08b8c0219f8df613d982e05a8d3240687524d993922628cc29a28da6a2a92ae4aca1b64da91ae472926228087da4b547530c7816919fc16a19fa7c20c7936519fc16a08b867e13d8bf240da43e99499862afa1e655fa22aa14467f9f084f60098036044982e40d831e4e292d64e080e24068cc2762422f05a8dfa08b8bb219f8bc23a4936e41187513a4d05e3a451670cc93353a4cdfa96c8bb24db8b0e13d8d328fba43e2f3a6522b0897273a816645994b64cd8e9253a51672c3882a2e5916624d8b4623494ba4ff9006517516747292b29a283324cf4aa70c7938919fc22e19f8bc24c2467f0cc816908bc16a13d8d3208b867e529949e2c0831e4d9a7c252aa68a4ad92224128d7a526467f19f898f0ce81691f4c32e0cf92d519fc67e35e94ad19fc4f634c822e19f81691ccc976929467f25d88d253e882a0c7937a19f9cea059893647292b29a2873119fd4fa096827a502a7c28aa950108bc16a13d867e08b901e40187339f0950119fc16a13d867e05a901e7eb467f53e832e4e2422f4a494f905ac4f634c87e60098c022fc8036523822e4e687324c08aa61f48ffa05a94520458d2a2638cce0399d7675a867e45994764a4e7c29ee516727fa6529ea467f1cc867e4c0416b2a9a7c205a507f04388b905ac7d21cc930213d816a9eea3f251d47d31f494761cc83364c047d341f822e4e687324c080de13d948e18e8036009810e2a98c022fc87d20de9486348865a3319d3d41fc7324c0822e4e684f652387e63008bf205aa3f291a945234a8d7a4178b16333a7aa86c4aa71cc93020c6935d1ccc22e13d873251d8aa640d939a52387e60098c022fc80366789986994945234a811a9ea8cce03a9d692a9cd3213d948e1cc9476525822e4e680263038c022fc80362f094869fa8d2237d8cc6369945204680ea761473313d948e2a9a7ba1cc90430ac907d2a9c4f69f0948e2a994862eca7b61cc4aa791ba7991ccc2124d7422f1cc930213d8d322a9948608b8bc251d422f5219f06516a79a2e2948e2c487e65329452261948e1988c0e010a7c293294969ee84763ad822d2a9c7324c084f65238d323038c163078c022fc8dfa2a9935e0848ffa7a88ffe9fa9496514a43e9948abe661946687994c65164aa713d948e45993fa18782663ae8aa637e8b121cc930234c8b96410982e514882a06692a64a499f21949c6d4a4cc0e3058c1e3008bf23fe92927a852a71c1876e5258f6a3ffa465410e7c241051671cc930213d948e750935e45994963ff8211459d35e3038c163078c022fc8212a2c9ea1410cd3213d8dfa9fa94762648c0e523a7b6300949637d907a3da8da69afa1ba4ad89fa488a6465164aa737e87324c084f65238d321f987ea32b8cc2514a7ea04294769ed88c22648b1a93694651ccd04219fc16a2ea87ee2918f6e2e0802600d873105acf265218d3213d948e5258ffe3698f6a9af92ae46b92b247292621f694524ad90f226691662a9867e0a9872a05a82f919fcd3213d948e5258ffe3698f6a9af92ae46b92b247292621f694524d7a7be8fb954a4fe867e51651674a9954a51647db2668b0a330882a565467f1c98ffe3ad899a4b287e61f6a8aa5149b6a3e4a7f219f9465410c02600d8f2622d831aa19a7fa003945206f87e6009803691a8d7a2c5945a044a7aa05296a53c9c33651d422f3daa46208b87061c992124fea2f60e6a4723f348b71f987ea2c88a0a22d47d3411831a4d7875390f8abe8cb47330c6a865153e3b6431940913dc04a898802615393ea294825689884f651da0469f99379153c33645994be8988662305804a3c993224cf87d2190864a15392ee4b685324ef90423038c163078c022fc87521cc932e1f39ea21bda08e13f92e51f4d16652f8f264cf904289893ee4b587521f453ef0c893214efc3224b54f2745994be8988f265409eb61988026305804a2fc8642192854e50693be42194d24fb86fea3754d31bd82e20c882b24e44f272ea804a00d87469549eb69f082823c9516752fa26213d8c0e3058c1e3008bf252591667c19ea21f98026012a6a640b8d9251982568b5800e0929dba7ac849a7bb516713d91665148d321f9945a9a9989a51994c73668461459cb2a45954c31f987ee99a51673b28baa476a7c21d9916552fc4f652f94c24d7802600da86641f54c313d94be898832251d54bf009804a01080369f994be530a6c64d386427ad54c34bba3b64b554bf9f994be530a3864b554c31c98ec22c18f6a8988d32531a3863038c163078c022fc93825308b8643b54c78e186620128c1616c854e0098bf27ad86fe1928d7e4d09086a379349530dea291054bf9f9a2624c8a6c64de53ab190a09936dcdb6) (ReplayFast.packedGroup 6 0x3cd9c2615c9c45271c0560fb879a43e84a65089c2a9489c121098c92250cc3e3918d25055c0560fb879a442920644191d242a90be43e84a62ec877a11e942270a9b5628c8a422ac9c3a2f482060989c3e3d08942214886670d8c4620488f26df8e4242781563198c92001839670449435089c2a3d0820601583ee1e6910642a80ee0249c121098c929da426308183ee0158c32386886e50a8cda33889c603b89ca31a8c7231b8b12234826247b91c6250541b290885221a9c362469f511e6c77a11e942270aa1c230d8c32711879a70f4fe3321943538ed432310ca42293872d1e6ca4a2908c423cd8ead1dedc1e1de941a707877a2928a4e15c9c261bc85491dec77a70f83f270b8496290942270a9162035879a003477b70b84960349c4a5089c2a2928a423d0944e70483c2458843a0359b5a00380561de9c3238e9c42948911243fa1c21658c263ab9c4538ece3a3f882f641e544f70b84965089c2a10991620fb9b5a9d285ca1589c2550dca4a2918c3e95254332dc82d950ac08e07580ed508c57a1629c2e506cfb671154132928a4e7e4540b2ac99ed4ffd0b605453fb1aa9a514fcca422e053ef2bc979d1aad96a6c2459b16686aa9bd9eaa1629f154e8d3a27caa1054e8dfde4e853eb3108ead1aac59a9bd857a1609ead1a9c6aa1a953e701481ee03b53df50493de7da84867d353df126848e80d53d319185414efd0362f3539f0389d693e6c86a1ff45e32b885e13e1cf865f748e740588e5080c2023e6441341484113e4cffe3e4539b2e39d794e0d0621ba536f126a8cd200d4c2200536b1efa4d54d9c5c6889534301da8a509fd03287a40cb09f80c9237e7ee05a46a301d88dd12bc4ae1a84d630518d614cfe5a205a53139c6a1dd4c2cb0e90349032bd89014bdcffea15492f2bc892d4a2d0164a252ef5ff996d4b9cb8e96440cb03e80c94b2c71e89152b77af848e76852a71e385194a4dfaa0f99f3149cc3d60f49bfd488e43e28a502b40a92227dd83da7f852230f383c2834502b80b9ff60fc9f390f1d02a0f1a89e0f483e27de502b488902a0fa83fa7fe52237cc9f2e1019f3d0f1c3c20f383c546bddaa76d855e769507f183983d3e6c1fe0799e153c4c3c20778516450a28e4228e578708bd6a314e2744f85190e4c51a49c839134ccbee92b431737c83152d4cf6e40c8fed22dcaf628d8b9620a99d113dc0da52b416b9b08169096e10251d422f2afa1e505ac16a096822e0c79421096e7e608bc4f69ef8f6e08b816a2d4907e508863613d88b650fa7be3d88b1234c87e61fa944e4018f122b0825a09ea43e91a93f23e694421c6a2f208f8da691992ae3958cae4358e2650a4f1313d816a22d8b5250f822e41f942218d944e401a7be3d8a1d21c1a81a4ab920e1f98b123ad8f1239ca7f28a8943541fe38613d4b5356684f5242d1c64ab8b5122dc4f624288b5282ceba09991e9242d59a05a83369b192f522dc4f605a959a28244f713d822e41f816a4d58d324de88b64de890a418904b0ce935d242d1ae4de8b02400a7ca1bc8d7a7208d7e4da934a71888d22e2904a127890913dd29234c907e4e08c0e08ba7b605a935630084f64e48df636992214a4c16a4d5907e08b8eee13da5f641e507f05a93e64d54fdb369900e3f6422f08b907e05aa6c250f422f898822d41fd07e4a4833a05aa3865085293566907d1cdc7368ee5223725a7c941fc16a9b0907d46bc4f64e4507f0c89355185cc2e1854dbb2ca88c1282c33a50844f73e18baa36e422f05aa6c2512416b13d822e05a8a0a8e193893e4cf6a9344cb332c8cc233393ad32cd4a2331939d282e7e605a422f05aa7e608b48b725e8d7a4da463b3058bf23aba55108bc16a9ec822e2c4863a05a8d324e48f6a3ad88b635e8bc29f7936a4de87062e290029c548b74b588b6263c3364de48b74b590621bf88b6989958e6088bce4d993724daa4d6038934233393d119fe06e81084967d6463b05aa3864e084f605a867e4199b6a60b863a935982118ed0666da9366330802600d9342046863a03a9d8a74f8ffe4e48746195467f34c822e4de938226490162c0867e4e48f6a369a6be4ac92b647292224128b920cd936a2ce92d6530a80e4d9467f9ec8169183e96232c422f8e1816b05a833213d816a08b867e183898e46b8d323e4901a282a7ea4a492d64bb86121c2a7c29fa92ee0998b129ef8f626da8b221f987ea4cf94323e6a4664ab823e32b90d6389e4f20a74a0b3e4901a4de932241f897e9f095029a28da64ac92623898a0946bc32646b52939faa3ee4b551af3e4969a41fa7ea552931141fd32253094ad3e4d32e9fa94f1282c2b29faa7fa4f7460f05a833a3e485b208b816a282831e18393793e4c67e08b816a2638a0a50286361c283324c88a123e4831e4de8b121f987ea7f2a7be540a94e3d8a4662b0a4953e4d0067f29501282e23e22dc7e600987ea00d8b2222d8a0a41f467f13d816a3e4867d3d7d00e3d74f9305a84f608ba3f2)) (q (ReplayFast.packedGroup 6 0x39680726239225317d8be2d691ce03482f635e8c5e0c898ce0369901317e8faa1d90620b8992e62a86560ad8d6635c82ba8c6a7de62f8b5a47398da4d1934a94a98fa1114b5b2d68c5e8b0807600986ae0d498da4188d661f58222035841638d98aa60a8c222ae8abe32a58fb63e83a23084b5b887a2e22d6590b016a3d92d6c6ae4188a8a2d658fb1fa87ee05a89ee995586b1fb986963de2ee14958f3743a07663ae5227fa58e772a9e529489de5637c41e6374483120a07a1279e01120c4861209e59636ce46a3ea3f6636822208680a60baa6923438655637cc9297b58db8fd8e466a758d719f84827dd58d381b847e82d5473a3d98d251ca0c5634e5be1209f81632c7ea1fb895e05a58bf1bf98bd631c42e1f553834e08475630d8aa30858bf41887ce35f8d6662edb0e05082e162cde42784849677453ef2e393ed62bd8ae7e7a05e11fa09162bd8ae80d84967d358af12284827da58ab3dc8e9e3ee586b1fa986a05a58936249e1e125849e77858937969fd2126a0c5371cdda05a8dc53a1cb963a1588733ba47d15fd88615f9ed9621e8f215fd88615f855a82158877b785527b5588361ba2d561ec3225a358772ff8ee6a2f586f01d820d619cfb63e9986561ac9ee258586739ba475617c0768b5427706a82753d4e3723d44b932c08b91616c0769e082263d3582b8879829615c4867b59eea1579ed9614d8527b1a06215da04d614d8527b3855a8155853163855e7b0582f4388bee304582b958a331609c952474580b11f849a78058037e0a04a1239e215ffddde1219f5d5f7dde27e084867d857a333a9d215e7c4867a6578f1679eda11f9ec55aee1427c0859e7e856a71219e3d59dc41e8ad55b701da295566c5423ca8c0a00e8475565c2060759d9508bc22e90f558f038967538bc9c238b554f6da8a2153ac0da06054db1838181535e652095460b182978d161e11e7ee94d6162858685a91267c454d78479fba155a0f9534ceca3fa54c7531983e60d900a99c9845531e672183418f06394bf0aca4bd52ecb3e73b54af2748bcd52ac5561579fe5525d49652a83360c6971552ac33252554a72b2a56d526d49a529a08a1559f7d529c58a1579f65526e0a67da85728205497525833a0c79539525d5fa0c895254ffd3fe428547b2f9a775513c3e614d54376b087f66cb54333a58e6d508cd921b145370148535506cb1e2b952a779981e676051d305aa4fe37d44b331584b24384f8312f820d3dfcf7e3e0a32a971467785b867684251b30d5835a13951973df8f828b4a5c519dc67681e45f70ea85f544dc53264f4c731818c712d0cb428d350fb12d91ce034409b0269999213cc9a2134fcb01f83813abcc569734e7b74683e682e4e4b805a0ae0f083da0f59fba8599d4a01d89c538eca4ea564d239f8816931cc5328374c6f227830d0e1c3861474c6742f81f20584c470d68a4a2918d569064a5f0f6a7051a8c3da51ea705151cd3a9c88e0231a91364828dad02ecd3a119913242fa285019c0ba6f7806656c80ba6f7806601d854610ba281151c54602e8c566f7454702e9bde20180661a89c4670a8076421841a151855e70946a32928a422b28ab231786a23ab8fae3d64a3320189cb12ca21d019c0ba6f788062729c2a019843212ca2b5019c0ba6f7880612c9c3e02e9bde2018ac62aca21e2308fb68b89c466f19b5a02e9bde2729c2a8879c3621a9c1e1028a422978066600919610584a60d19c11272db5a02e9bde1e682966f145472928a4e2b28ace1529e8215149c710c83811e6ca42293a78d1deca4294446c701e8e79055cc320f38c7633640bb38e9c1e6d680561de847a0fb879a43f913e02e9c3a08181567108263383851d055db5a02e9c3a08180560fb879a43f913e442920644191d242a877a11e9b5628c815670f8e1a098833a14a41576d680ba70e820601583ee1e6910642a8a4232194360d58022704809203b8852219982a70d40bb6d680ba214941a70f815638f9c3e32194222729c29055db5a02e941a70f88522719c4102edb5a01583ee1e6910642a942270a942a6ee9b7e07a80ee0249c1231b84da70f9c4202e8c3e39184263248e0a3488f4271240bb70f89726d680560fb879a43f913e43e84a6055877a11e942270a8b6e2909c429488c667049c4a10980ba5918e4a3d0982617591b260c984260f8b8670c851a3f29809055db5a70781561b19c3e5068c4531bdc1e1de847a6df84da7108e0292c4c476d6805670783ee1e6910642a90be1de847a6df81ea1f0c0ee001814d1b1dc1e05580560fb879a44190aa43e84a61de942270a83622dc8b6e2ac8c4650a9bba31b9c429489c121098c9202e83ba17585ca46c9c321b18c722839b7e12d81ea1f0955255c87125534c732719c1d31bc3ee015879a44190aa50a9bba1369c1202481fe03b4c472148c45319c0560fb879a43f913e43e84a61de847a94892a670484d270c4c4770781565089c2a2719c423218e3e272d436427835e) (ReplayFast.packedGroup 6 0x39c8ea669a824a2bea679143d7165bd97725de871285b8772831850e5a08646188a1354dacf123db989a3ee8d4a3a58ea23659343a4691493c4d4963c493425c596f65dc977a5dd87129a286363ad92ae4ae920e463a8d6a138e72a1496ad3c4d4963c49343084a1d53c4cf6e59397165dd8636194a13513fc4fe89884fe9ec9b6a90f8b16205936a3c49342538831a34b811e865a9365fe80da5864f135b28f1296554335d4976e1fd973d4dadb6a90f8b1620596ca50c93420c695a285b98224da88ae5f3811e865a93658557cf4da88ae047a196a4da6d65865343608934283157bb036963150cd6ca6088f1390f9b6a93588ae67944ff9ec9c2a97a84fe6d29a0a43182f113fdc2a97a9c32648a16e1dd943283187d619297ce13f8f1261f543370aa5ea70c992285b87760a99c3683187d619294325ee84fe6d58f13a34a8529818f1150cc2a650c5c3b0a9943298e5c3797a999683187d6192853260ea10a13fa916a14990570cd6f65de9c2f43196d170adc2a1f3873e70b9b4e68390c66645c2f0369afe67790c66575c2b5bd977a431a0525b45c27137820d0c9c0da08496260c99a45707c33254b5c13525a6527049bdf6da88166f75c137019aa39949b6a2059d1285f80da6a85c070c695ed678d9e2994a43e2058b2685f9a3669387f669c5bf31c495216f7d5f685f4d477019bf23519a89679d096865470f6f79a521c399e5701d71a5e087125be5bf31c7872a66e5bdf1c7872a66a534398980d6678a43e41c8bce22ba19642597fa036818210283f20f69d5e7f4934280a4f13796a0c611e9fd212d805e13184ba7a48f1280a5bc70c7977157de75a5c251c32348da625f91c13e4cf6a3a192aa3e451c32e691f647092aa57d89316eec3d67d05b7f68c87f6692495b36989595f6d7da55480ea57a57db03880de5f646bb25f86b96d9c6fa8fd5b5b41da6513b9d5b275745f73b985f56d5d86250c987d6cfcd3a36bc09231f83969d38dad36aca6236a98a5668c82a58e597b35ba1fa342a931259c8ce259563741790365e0555f2c587e605aa3323eaa661423c98a20a908e8a6893136ccc7e36c54333da96353e6cc2e3e645e32b385e14dbe626557422f40d822d374cec650c4dcb30c936d370cdca3708dd205a8c2165dcea6851493f3da893d426caee42642ff2e982fd659cc3e65e56371c99635282cb1228248d709288d5655c76e3df592b0bc996665d99566689b2e64a5b37599900e5975b2f9878f5d687d012687578b1fa87ee6354f7f3df97896c2e65254d5267943a6a52a1c6963e246bf29092662a146b31dc96be85b42cf1ac82ce1af58db9a987e69088ea635998d92d5cdd22d55af325881696bbccea3935aeb1c6871264a5ae705aa5b96b6c7f685f5a9f2dfa7096a5c7aa84749670598965185cc6a1f78615690cac22b88f49414c64694d4c9b4148d0e2ca9cca2318e4e3a58c9a89a5a1b5b987f65ba59f31d89d71666c82a25da4028f147831fd97390c5d99a2d4431385b878284d4107041844509dc76e0c4a27e05a82750c4c76e0c581b62b8831167bc48283159db3db8ff5674e1e635ba3e1666cdd205a524f0ce9321452cdf205aa3292a5e34a6254a9314c924e169914a2a58a9284e596f2ca8f494a3d7364a397595b5c7f65cd49f36cc90066cd46bb3da8b9a1ae495b25f9dc10a2c76a09e8ee22ea89f20a296d60c48b722df895a6d98bbe2b9596b0f09fc1650df4a8b649ef27ba8e964fc9a629d57ab25b91972dd8fb9087d19608757435eaa19d500d05a4ea52f75d092f64009a713fbd4023fb58d725b81695d0d0124bd5403404a81d4bdda764079b413fbdb3e69d4b473fb8b468e197412d1cb460c89ae53fbcb466b9833a6904b4b375876e3fb4b474bd97420c79a422d19aea2d6a1c92d1d2f65d0831e690906609794026bc8b9a63595366a990726789ada90f9aee6a58da6262882a2ba8eb63ff890a47b8b4a2d158d74bd831a5d052f74bd86326359aea2f095368e19941635d4026bc8ffe3ad993e635953564fd4026bc8ffe3ad993e6a58b2280499430cc9a4164fccc226f80e28f083324249ea669058d7067a23e6b69a969888909500e7b2690831ea0c97414bde2626bb43cf0f39cf92d1cb469414f931ca94011aecf9223486ba4bd58d32ca81115edc0768a0487f060887e63453bb18886065ed53a74ee90124e958d35fc97ea40097f521fd01e4019839127d9c266d900266f4497127887e125849a795487f786a0c1127dfce7df849e777467f21fa38d122c67e635848a63458d76359fc152ad4aa83d9f9a162a119644c59e822579f766979e7a7590f6ef9bee15d9c0563edbf26f085767024b5b35f86fe2d654ab52a9fb615ca159526ddc677b45574f7855652658db35c8d7a9a9a3720209cca94c4557155855e5ff58bf0248c7679d4c5f30a8efa0264b5b0ba98be2d691ce41898da35ea8faa1d82e28c68b722d98b7e0ad8fba8888c5e9a9864a3ce89f60959162)))) (q (q (q (ReplayFast.packedGroup 6 0x8668e0234e8c6a9c8854644b9242467a27a9c78cd21ff8ebe1018e768fe445f30b812e01a88f62e2806271d9c7e8c490ba42c908a467a2b229787fe119a722117a02a1a18d3e866921213591fa19ea16d277cc5601d835290e84aa277837e05a80fa8e950af8319e5a86281fa42b847a67ba78290ea19639396d6133812a7a450af23e81fa01890ae0588bda30b90b2865a2b25f4910b9b2a07930ec006796806206588520a48bb27f48c3a831989242ba18a22ca19637283f2441910a42f92068c4a71e7a4a19a08293cb38d9de942bc06207e88fa951816101ac0628a787f9001c7f206588527969d5e83193ca00199ee90e8dfa5fe98be22f40077968196214a0c675781ea018806a865840a30b992242ea3120539e92001812e03ba07a42b84ce481a71e86659231029242429a71e03b942a8668d430249e92136a02901ade5a065a0c62149d5e4f2992225c81ea3158352018829271e9c7671f9c8232b8e4690ea07a04b814e42e90b2467a2b29b2a7222f68d3e350a19a1fe87fe3218b8a2bb8686484921648791fa33992620a88e220b9823e29a8e723ee8b7691f806a278932d648c85275781ea01887f286288be23e816242e90b2467a2b21fe8bda9b2a07a90e98bf345a2c94f2de5a83181ea0189fd262483ee01b93ca44180069cd432f01f82e9065de5a83181960cba17e8af807a9a59fd2624a1960178dca44190be8c498be7a4a18a3c4c20a939432f065a0c6796832e64880763c4910311ea2d53c4c07637e8f128628e4638da196866997e42c90be8ac914607c91027a480a6678820a04559e30ef851d440cc56440a07a14784aa0ef837d65fcc6a01d80628c49e92029820a04583be106a02a07c814e9b3851d3c4c0623c498be42e90b2467a2b265fa19630b88621fe597f38c97d2866995381e812e9c859230cb8dfa7968062065a0c67f49892604910643f90be44f98be8628e4686583f207c851d604dfd201b8dca0ef83ea0f0a19684da02a30fa74a3248d2a1728f368df432f7968062065a0c60a48bb2604a43a81e848204b99228628a2e28681be08289220539e920ba82e242c90be2df90c2451817e3ee832e98183be8b7592304b806207e98be5b590b2865a2b21bba7228665813796806283182922ec9fd2624981244190be8c49e9262fa6ae86258bf07e8f12058581301b8dca0ef83c2865a02a4dacc3e8ea46ef32184369234197065936a85f4197065a18a757a0c679686ee37e97fb3918e3686589ba86646ef796a0c6757819686286ee01481ea0a48bb228689225fea43a81e848204b814e42ca2b2430a72286689527a4808e05e57fb7969d5e014a0c67f498920fb8c3a870910642fa3120689e91533de5a014a0c607a9fd262483ee30e94ce058419706586ed5d0c0064f946ef8319e5a75781ea0a48bb21bba18a28b8e4638d8dfa865a19a10289ba85fa2be7f49892582d7fa37249bb10281ea9b9a07a014886a30ba71e62f924680a90aaa4384be7a446ef8319e5a07a960a85fa2be314a5327f498924a7801e26e86ee7c6859e5d09ef9582c86658257fb43f913e14756d721888fa30ba6ed563c88e99b536b7d4a5f294c4f1323e998285f4c83189a251028cc8202883953b9e6fa0ba42938c18291316da4669a87f668b478b997a02916ecda611844576a69aaa2689add0a4e31a11585ba0a446b3037958d0c9dafe0369b4d0a4c2928f4a3f2994906a205a17e0c996d657d4327994881685f831e0cc97f90a4c32660486b21e2831e1ac878a8f5a16e83182926548646316a5350a4ced25fa8ee684da30a0a484020f48f127c6478b83197161e5878a191a16e3b996811acc6b24da9715604c26e0c9513744d99b53c4dd5e80a80ae9a44ee71758ee680a43273c483268754f133c497165de97765bd86b21c4a68a3ada16e4ab920e1e585c6842a8d639c85768df9f1a01f93ab35fa2d53c4cf120c994f653e84593c4d37a4dd845916ee7b21158f1260490724ea8b5a98d9c3a16e581341c96f65de93aa70b4f133c4a43e2c587d665f87cd3c4c456648a0c62d698123c459231158b5a831953a604c1f2796418360481813b9c3da0f083d68658ee67f44f1359584ff0369625115c4fe115a2623c4536b1dca72685b4f1313f84563c4936a0c796d70c696d667896015b5c0da08495ed4dad36a90fa6526da8aea7d4a17e50c99e61e08636648974a5b597651e0d74e1e09769679da1a5bc59231c4a68a3daa4664ab8cc2483a2a25cb57fb70795361fd95295f3d70e43497054dae6526f74f1313f84563c4831e13f84563c49aa270482126934f13a258c4e08ba6529839b6a55f9f52496a17e86595f642583321439aa69fe816aa46a57a709450f54a9542330953d115d4963c4936a143a3d685b831e69e946e51d99b66a08f6a83197ce8668da63809a5a86581a21158c3e3168fbaa14947a91f4c5b68b9a463a98c5a6b69a695f3da4636684ca3f592aa33997cea14800e55f8c5651c57cf) (ReplayFast.packedGroup 6 0x188f279681fa02ea07a04b815a42c90be8ac91462ee851e0ef83da101a02a84d80ae9db84d6172867502ecc5601d84aa133837e7a4841a1e2408f05b805f6249fd2831805e865806a862800623c808d017dfd2624a0c60018056028811680a83c201aa18a23c80ba81e9e5a01781fa05890ba42ca28e8aca1c22f6a825045ce323218c3e352835610aa2fa13689b902ec0a201aa18a831800623c9e5a01781fa05890ba8a3908a1339e92130a02a0f08e55028c056028847a6179891028c06a862a0c6866800623c80a281e9e5a07e812e02ea721028c0a201580767bf40bb05d9131028c06a862a0c600188f27f480a27f4806a862a0c68668e0e02e9e920788116464a029045c06a862a0c67f480ba7a481e28668e0e015a74a045815613b83ea175a135045e19a8319e9201aa18a24981e2383800623c84ba85b9e5a04a815a42c90be4309202451817e367871e14840bb01aa18a831a19a383800623c80ba80a83c2796805e07e838605840bb866a0c600188f212fa07a796805e02e406b015817a01d910205e8c5601580760019e5a246a17e018a0c623c81268668e3635281528658c2e098a07a04b815e01a90ba214908a045a02a2978f127a4411701d835202b841a327811613589d64744263015817a049a19a054a19631580760019e5a246a17e018a0c612a84ce0df9e92106a3121a8a029049c17a315805601d8006796891a85f8062244a0c623c9c7a72080ba81e8d565f484aa865837e38083be10b82621a9847613181267a481ca9b640bb04b80b905ec0066249fd2796891a85f806283188f20a5a19605e8dc90a5c0066249e5a246a17e018805683188f222c981205ecc66441417742f815905bd5b2015415322c845d028e196023de5a07e805e49d8dc9015e0c600188f2757805605b808e86282067968482028a196102886e0549e9212f853680a4153014812a4ffa90d028dd5e001a0c6015816e11e808e8629e5a014848208188f271d9c7e32b967680a80920f581768668e321339e92085812a05490ba42c908a42990c2028838e4f9817a1d4898a261965e74e965105dc3d60248006796805208188f2383a522444911a12990b642a913a05493e6149812a2199e9285f84c68a484320c4408f11e8c560d4800623c891a85f9e5a120805a07a8d5605da19a38d84ce7a4808e04a815242e90b246790c245fa196321817a24884ca47441770019e5a07a891a85f805a23c86ee8658e4659da02a02483d6948911244690b642a815203b8126214a55a3de8fba2239f1a0a5a13610c8f3634b416f0159d5e831800623c81768628206796805205890ba42c908a429a2b21fe8396865840a21b93e605b8d410e5c006015a0c67578176796805223ca18a081816242e908a42ca2b21fe87fe81ea6ca2f789de80a80920f58395277ce323218d4a3158352136841e8be89bb88388f713591d11ffc006015a0c67578176796805223ca18a081816242e908a42ca2b21fe90c212a84ce7a48216130808e04aa02a0bd83d6564816e26181791fede5a757a0c6866a52280a9952866a0c6757a18a08184aa12f9e920859e7a249958905dc00623c891a85f9e5a01681ea05890ba42c90be422919e8ac914645fa1961fea02a02483d6948a19a05da07a9b28bde0e547fb796891a85f88f2324841e25088521fe8bda9b2a2ca81e417743081ea1339e92023812a130a02a0f585160c78175098e0c60c487ca0034057757a0c600188f27f480560fb9e5a62494ce07aa17e058891a42e90b242fa18a8a3908a8ac91469ba8bd62f68262866910a13384c27a4a8c680a426307a82611f0d8aa87e46ef38089b91a1cc560d498c1119c89a8af445f38f86ed055e0c681e94729b7400330c8c76055923a48f84a643f8396000a1c10a4ce4682741970168c2e50a9dfe9c7408b948a74e36c40077968196214800685f808a227807a9a5a18a86582927bfa07a04ba0c607e8e1a23d99ee147914244e92428ac84662f68bde33642937f49892001a17e022a6968659e5a065889e862a0c607e83f23869609053e21a3e3408b001a17e11780868319efe1209e5a065800685f845e0219efe81e812e757a0c623d81ea0d480521f988520a4a18a226a19605390ba429992203b8c2a022a19e888a2a50a4dd5e117800685f8086558a0c623d9e5a07a81962c6835201487e6214829225c86861ff9146491a19623187c2386884642e8ce28a990a688893e63c0a282024a136105a02923dc3be8a047ff7579e5a83181ea001a17e1178086014819621482921a191461f090ba42993e6024a282107a0291f0c16226a851d117de5a7578052001a17e06588527f4a0c662481ea0fb845e7f4a1c230da19e8889efa398a25e0b9468701490be42a9742053416f0149fee05b942919ec47a887445f44190be42a87c1001c00630e80764408196001885230e9e5a83190ae22ca19630b897201887de0a48bb2277a07a0d2812e01a8b8a1179e9208293ca)) (q (ReplayFast.packedGroup 6 0x82f8dfe82e408b05d812e0228fbe058834605f84ea531a1e63ef90fa3158352068816a430a3e236b80d105dc08a1d3812e0228fbe058834605f942a45194c605d81ea743852a75541637fca03a82f9d1a82e83ca37f9b3d022c12e50a90fa0d492321dd808a06f816205f85260c483473828e16863431305f83463e3417f0f2817d058c4ea48c9ff20f294da0688192112816a4f8408b50a923204b90fa31583524428e7a0ef844a03598aa0e3889605d8e0a0228d9235a982a8b58aba2afa78904bd42a43e816204b86a2217412f43e942a04b8162101831206f83523898f6e10c9d628938922278816a1ec90c203485271498e0a81d848679444070ef885d0c4c16204b81be50a9ff282f9d1a783885e0efa70e44690aa01488524278c8a879416350a90fa48c81621a894d9058d0fa31583be101412f04b90fa1a8950904bca5e3ef90fa54284320ef942a31583523dba1e67588ed60c481623829ea281d9e5284b817634d812e12187aa72d416345194c607a9d0e74c84861ea8161248e1e62b68abe0d498ca22e90c288743137fca03a82f9d1a4438c7e9c38d3a3819ea2447a0b635a920a289892236f41770c49e51022d2321dd910a289892202281ea05d8161297d0fa50a950a10c8a5d542d42a43e885e39ed10a48c838e1dd8e7a442889613e85120348d92289892207c8089422c7d610b8405151d56e43e417f05f9cfd14ac12e12185450d1c52a0589142422950a8098346863556f3158405542e6e663a4527149914242298e612198f1074c1d273fa0061009ff1022de527799df672a8d3a02254cf56c838f0e39d1a78381ee82d4daf1218d367faa07636b9d0d531de527799df66cf9ca9443d10e7fc54731ab90f950ad3e643e541b0828e4d3e3de0e3e39de54ffc1fe72a53e735f93cb31590e20ba532735f86ad4b8da2e25d9a59443e03a82f9b3e746474f1d384e5340e3e2340510b443910949dd242381ce06387a0bd490e0b6382a18505dc1760528e9948ec0220118255481cd6a361a1fe8dc816f05b8ca9480e576594519f8c69495464ce968e8514757f965e407965144cccaa7484ebf55a8ebe559512f924a1e5444cc4e80c4ebf402957139ecebe39e40ef01c80ed22ad79622a510f05d900a4059665442ddbe595510733a97a24f3478f82d996a807412b1e39ff29a3a0b9024c09204a9ff1430cd8a674486748c886639889a66b08cf242fdd224f34e2738990be406902260d50bf60c901e60f4e0f38390be408900e60e50bf60c901261050b3594932642c50bb3cda66d42cd9d295d50af2718016591415f057a0ba824840e74641570559f6e74683fe82e442710987d52f7dd1a79fa09282ca0ba3c19909015c0562f79d19429e6f2560508310e87d541fdb0e1f34d033408fe53e3e1ce72aa52279448972259d192f7cbde82d4f332148a2d3c8c0aa4954f0301da90139ed7ee3c0907d225c1e678343df82185b682b43d33c88f32225811d0f2ce7a0f683d675541d307483d60f49d31074dd1a0f7a091024c12a0f29f6d014c09201441c70719d920749ca93c4dea24eb4f031d394c53afc60e611900a60d4e9b6c09af64009b05398db0669290126bd4e576949a464009a4d38fd602581900257e4e275fb97ea40597f1383d7ee5fa900a5fd4477a4b8476622486753b947e4049509218c8622194db33c0994521bcbae525427709d9495219c86e753486321888667554d9f7649e727a38d3e79b4d4330f9885071c1c60799cc134fcc7630c8cd6921a6e1336ca425064a1f25b8dba2874cd32128a1d319c4ca3df4c3b1309ff29a380990f2c3ca7464c37106841626e4bdf0769e7d2f6de0e2f5c1c679f411b00a801a046436f3a6836d0e3c7fe0e34bbb7a886a5297c7d648c478f1e383c20f69fc51e3df360fca021000dfba859800280547171e387165c649f785d9e86997a019277cbae56f49d77379ce926ee6d21f2492713787cd1bbc5b61bb47ff08181ea79247fb13287cd015c05675481e2730478b7cd9e6e7f18c5e7f346ef31d83911a9d486543901253c46a310c87d519de7ba540947640194f905ec1ba05e908114dcaca2db8fe5148c9f69bc40ef27d810d014c05203b44a71d99c6911de2223d244071ce82e90fad56e55c9002559439721792310e3dcaa07e80090e1caba25b431307a9d590a5c2b609542631e39a95075db6a0474197748a3723d68aba32a417f10283d6808417b02d81b905dd6525979002598416f2ae8f49058dd0e7569cfe146914244e908a8ac910d057c15e755840284a415f102840674c415b12e87cd055c156739840a7f141570fc83ee755412b4b883ee0f09cfd049c852288411710887d502ecc6a31fa021028c7aa389408f1fa98d501ac852206405f21a8195015c2060759e89001e0c6015806a86280a20178076315808e8658e1a001847a0df83be106842e80a9e5a12081fa1339e9229784a644e85261328311001e0c601aa18a023a196386805e0288056) (ReplayFast.packedGroup 6 0x63181c502ec00201b808a0d68162111844203580ba03c814608298ca9f64147000816201b844211180ba03c80d6022835a5e2a7d902ec1461498002058806e110864a03598aa04b863e0bc808a1dd910a065847a04a846a131854207280ba7799e4216d9e29072c3de7fc4197051800201b847a1dd812e11d843d058c06e149812e0008146022812a0d68d564eb94da058892204a860e04b983211e8776367843e0728ebe6859685051c0020228d5606540ef04e907d000c08a02881461499232022835a355806e04b86a603b889619183be1118cee3648e620d1820a11e846a06884c60669296351800225da1610d1c46a13ca4ca1dc409b776812e3098c4e12583460e49ff20269e7d0e4c49a1e24147022835a355806e04b85261a9923203b8896217814610b86a1051c526022835a355806e04b86a648c80ee2258162111839204e80a622a8d8a364a3722f5a92e0519d223d24bd7355835a362a3720ba97be91594222caa64e3d2884274848ab04e878e9564393149885e022806e04b88960efa92a22a847a36781ca7799dce7938c3202641cb07283912b7de0e0789e4922ac52648c9192034808a01b835a355812e1a9889621783be13c84a21ff9dda27392063e788aa6d849cf0348d963988c4e05289430d1849522ac75a5254897383812a05f84aa56d41632b88161224c64a03bd11203b485f480a57657e900e59640a312a8c567bf90e200680a11e3e85a52546ef39593fa40190126be46a3225885e4ff451b00aa5990e4c12a7fc9f6e34fa0b902ec51a450a28e02e8dca7cd9fba1bb9f8902ee18e808a16683f80ba16d839111dc1f22f543477798c5e764419762e87cd058cac22b791323d2414732a889233441435549572404956503bc1963d3406f022806e03b8d7a05086a28b2414312a8c3e48c8a5e33da2c903bc08a01b97d290e8e46088808a01ba43a35584aa03ba2ca10c87ca44a9b0d03bd7d239187b203b8d12046ce3e0589006407965903bc4aa30f837e006807e028e3be956406f0d1806e42080a236480a20d1806e14980ee046847622c8a1a08289421f58c8e3cd97a9046e6965e5927604640ef0d1a696149806e0a49276046a6a61f58f3603ba3e5046d4da3a68d361e388fa5a240a30d1806e420852630f808a3558d960d1806e03487fe128835a27380a2051814293888aa33c811922ac8aa34b49cf300816a2738d25219c1fa0729e89149cd7e33b44771f3a842086443f7839e527798d366c99d91028cd5641f406f0d18c3e0228d560d6843e01b80a233d85260828475149ccf630f98ca42f40a301b83461498cee364a69630f8e0e5a28d3602888b2286820a3498c8e25b8b7a9fe40a349d878e23e8e6101bc3461498cee364a696022847a30f8d560a498ca49d9202219878e7f0a0b685c8e0e01b843a43f80a2849486739889ae2194cef0228c8b3558c470b8a6c289b4527149843f02292323228cee311923235f80d2128843d34dde0e77983c27734c8b21f9c1648c8d7e034808a1ff843f99ba6c23e79b610d1c43e0d190ba1f547ff6fe9c521269b9510fc7fe024834630f808a355835a3838cf610f8c7f3058bb910fc08a30f87fe0d180923838cf610f8f360d693cd297cd560d68d964648bba87f47ff0d185270228d560d68e466328c3e4414347022834614987fe44281c6248c4c61f347ff6e687cd149c34630f808a355835a39198ca1498cee10f8c2262a80d51ecc7b2248a0b61ff9d51248c1ee07e9d19217c1f2225452702483460228b5a35f83ea14987cd1ecde0e1ff9ca9149cd566c3813a0714347022835a48c8676024887e33b8d42311923235f80d2128a6c26d841635999012595412f0d1812d022c08a058a7ce15144775e290bd0f2cec63c4a371089c076429416302290fa315835262681620f280764ea97b610b8f4e3a5822635b81963008bb90f2d0fa02281626268c5650a817e383844a19183ca11d84e6626a4ca8c1877111dc4ea43884e6066a3be1dc43cb50a90fa02281626268c560d484060f28d9235b988a1f995628dc847690843cb43e808a626816250a840605f8e0e1128c560d491928b5a21e00983ca35a920687fa3723ce8caaa4c884a48844070e3927648043cb626947a6229286101417f0f2817e7fc4163022989a43e816213a852636487b210d8d1a33d885e60390fa022989a05885261ec84363468cf6088885f3648c561018a2e305838e49d90b11ecd0fa56c8162022989a38390fa31581d21ce8f368f9452705884ea022989a43e8c560d480d29e0919251c83be10c8d1a33d840606f81a205a997687f956228692762868e6214a874e14984861eaa05d1d3e0b223ea0b514aca1a7919e4a6b89435101cc560d484063819ea235a8a2e49044070d492021a9838e87f8a2d058c08a43e8d124c9408b43e808a05898c6151416305890fa022807650aa2d60c4e1e63b78ed6315835235b90c205ddea23a49485058d0fa022942a315908a48c412f))) (q (q (ReplayFast.packedGroup 6 0xe48281074c00201880920a5957ea468d4a32181d2000806202482960e38df2289438f00080620b4821a024812a0e380ef0e580ee389438f024806200082960b4838d0a5cd8636486ae0a590f90e3c0020188f6e8f7800201880920e38d4a362a91a37c93423a583c90e3e7468be42d337c8dea13784ce022c08a43e429737c816a0d68c65074c14642f41976b89ac26bd89766c6409304a80620008df237a81d206582920a58a26024808e13780890a5cdea37c8d4a361829602291d20d690f90a5cd9213784ca11a81c50a4d1460a4901695f429357e901a5954197000806237c816a37a8f6e35282920a58fea0228ed643e835a13391d287e8c3e31380d20e081950a5c4de0864293000806237a8df2352829243e835a13291d2361a8063ab4293000806237c8dea02284de6208d92a0241d3000806237c816a37a8d4a47684ca43e835205fcc5642f412b9ec8061041ceca65b409343e84ce023408b352835231591d1018c092018808a0418002088842e04a8106086808b07480920188106000808a04280fe10b90fa352817e3648c4505fd0fa35299829a98c469fe82961ad408b07480920188292111a6323ab808a0008d4a0b4895237d8bfe0e38d9205f438f05a8d4a55f83ca2868f3a3a9956265e42d30838105018c08a0e3829204181d20248002352911211284423d3a41603c810a03f8f9e3a98e968ae985a7bf847211e8d923258f5a2ac8ab62b084360e08e620f78c0206f83be37b851e14a913a44f90b601884de066895617d83460b487160bc406327d88fa0189e8910dc08a0e38292024844a11081d23d3985a364800235291129058e9611c81060428dee286438f074a7ce024429307480929f3829108dc2363ca429302280023528c8602481d230f838e10d90fa0d682910e3c08a00081063528c867248df50a4d192115410707480929f381d2024808a0008d4a217810613390fa0d48c560a480a610b807610d8f4e3a5847232598d23d64293352838e2549dea37d8a2a2468c862caa931041c08a21781d20008d4a071808e0418d8a364a91a0a4a92e2898dee31fa479041c08a217808e07181d2024800235280d2464845e10e842e43e87fe128835a1228d8624484723008dee3258a2a04180fa2ca8f4a3e78b820b49b61122c092022885e0718002074808e117842e034843a77683be35289ce1428bd9117d112117985a110445f3218d1a1178a5e43e44777488f5111ccbba42f44572ee8d05074c1d202292322498001074c08a48c809211598c602281d248c445702281c6083910905fd58e0ba4093000809224980920228002383812a11597b605f44573528c8637d81a225494ce217412b13390f9024c09204a986e8a0412b022812a0748e0d0e0c3823878e1282e412b04a80ed0f4e47e39ba1f90f2c16a286a37265b438382d8e1686041539ae845504ac09204a808a0008d4a30f8c868be8df68e489e255f8146a4690bd024c08a05480923af97b607140930548c560248391054c152074c1d200042830f28f4a3a58f1274841d31fe90f9024c15204a808a0008d4a9c48c868be8df62ca883e88394020f4847207480923cb835290e83823f884e2005801e928874a0a044730008d4a04aa712321808a37da2fa20fa20e0f481c63af43d330f829205189622da8b7642f8fba0089e260f441530228e0e03b808a217800211c81c6054808d11cc002352808a3218df68bea20e2178e0e0248292023412b000923602294da03bd56e04a4063018a8ca23ea06e399a01d023c0ee219808d0e4c12a05f8076421408b35f808a6178471065ddda473812a06584960e48efa30a8c3a79f447300080d24738d4a311441381c8486793408b104800238c808a31583524c9844a03598aa37144130008e32111817e034808a38d8d4a35c8d7a2d691ce77687b20d692da0fa955a104a37254d8c9a7d49556218a571022c00202284ce50a446b61790f910fc35242f43df1d39e0d0d1e16279088fa85741cb1bb87f64bd8c59022d3e60008e360518089065c12a2509dd9058c2b2588414f11fa069051c7ea1fb9af1022cd7e35e8d720008e3202284461108e363528dda37390fa0d68d62371a47e05186468dc9d223748f4a5668ac211c878e14ea529051ca4a35c835a91f8d7e0348d7a111814603f80f2128835a0539b61051c6ee034811a05280ef2b79d91026cd7235290bd022c00238c812a0228dda05a8d72352835a21f8dce42f408b0008e3204a8d7e0348d7a35c887e38d8d4a1228dda373816a9c093a642f4003000a7b200085362ea808a02684aa8d78f6e1d79b61026c002022a35e131800202280ee0ef978a355835a87990c28f880d230f8c4e0269dd903bc526000989a0e5812a389409b0268efa12540bb30f8d01023de7e073a0b501bc35a44b8b521fb84c602340030228d5600080ba12a80ee01b808a02e84aa620406f02280ba00084aa35580ee02280ba00085268b2806e355835a5e288928b2910a) (ReplayFast.packedGroup 6 0x12f98de43e406f13487cd017d2ee62240570008356017805602380c2071808a01b8d7a35f810e034887e1bb84fa0529e0d01bc00248c806e315a77e35b83820c440c3046810e0a4408f00080c2022808d030c0ee0228056030805e071a7b235f81560fa40ef000808a015a7b2017910a071808f5ed8159022c00201580c20178356022841a10880ee35e8d7e04380d204587ca04686ee05287ca0239dda62c9e0e38da67e1408282794411712e90f903bc002022841a01580ee48c90fa13084ba8d740ef0008116022c00201580c2017835603b808a04381c6046410f375978a44b408b3598d7e35e83a20d5808a10580d643e98aa130978a91d408b07180d237e83a20ef844e26e87ca5e28e4e12e86864bb808903bc0560178426015805e9ec81c6442409b444a3728c24057000805e026805602b810e01c82e9015c0c2026805603b8146071978a01780020d58d7e44b8142055c6ae055414703b809a000932605640ef015805e07481c601580c204b809a017956a59481568b284ee1d2832254f405702680c2017800232784c203b8e363758146015815e05081563158d4a10f415f000a5ea0ee80168a090f903bc0023278d4a026835603b80362fc83ba0e0a5ea31f40ef00084c23278d4a0d5817e43e409b0008356030809a057978a10883a210680ed057c41a13090f903bc09235590f9026c0020d5805e03083a203b809a393978a35c8d7a35998da057a47a2ae8b2a7d48a1d026c0ee00083a20d58e36051809903be7ce01780ee074d89a0e540ef00084d69f3805e4768395030c05e00083563248c3e0e380c238c978a074829634a80ee0fc4297030800238c978a0a541d3030838e000a05230f8d6635fa762005802a0df938243e40c30e38002324922a30f8d26017835603081d25e28a9603b885d074cc9248a8c3e3498b2a0d58d4a3f8a7120e084d64748c7e8dca4a217881d1030c0020e38c9248aa5ea030a76200d8c9248a8c3e10483de42b90f9030e76200d8c9248a8c3e3498b2a0d58d4a3f8a7128dc80c10e3c05e000835610a83920e38e323918d125e280560fcd12e046438f0e4800210a805e0e383f2109c1c60a443f35e2800210a8c3e324805e0d58a960e5c1c6217438f0e4800230f8c920d58d4a0e3439310980010a5cc3e0d58d66441415f748919501bcbaa000a7b23dba6b601b8536129989a8798e260e58abe05580ae623406f3dba7b20008d4a13583824768fea30f8e263b8a772055405f017815e1ab806d089cd66024415f35f815d056c15a43e41d30d58c923498b2a11d415f0e482960178002057a35e12984ba43e989a0c4a296879801632883b9057c3920a5978a01780020d59232383815e10d812e0898d568b2919219383b63b49d22308a1fe9a791960748b2a25b8a1a0fc4227000805e0a5978a0e49232057843643e84ee175820e02b83ba328822510dc3563248c3e3cd93cd057c3920178e0e48c82965e280020d591121048f4e05780ae3c090fa355a3723d6a6f201c86b632243f30fc896a0654413444978a0d58c923498b2a11d8d6e355967643e4393000815a0e443f382d9fc20fca1810f7cd560d58c9242f92290e4c05e151429701780020a58e3608584c25ed90f90a5c0021308c9e352835643e8c560a5838f0e0923231f90bd0a5c00213587cd017c05e0a58001098d2e2267897a689414f7ef814e82c405f0e38002017841a01bc0d2018cc8a473405f01780620e387d6034986a37e83be06f82169678e46284844e8af8bde022806e355a2be00083560e884ba1a1809209881ca85ea176848a15e3c182833f19a8d022cbde104808a0a08f061ea98f60e441cb31681ca0f2da3a4009a350e4cc2e3388cd621a8c6a756408b0229e450e3cd7e017428384b9e369b9a05d022e17a9b9a069016c05a3e6406300084c243e805e0008e361068215017c06202280028d784ba017812b10590f9017c12a0008062022a1e632883565e28ed687f90c20348ada2af8f6e6afa35e62681be12e828236588ea43e83be000841e106a21e04b88c22f781962869d5285c9e8a860805e86142833158c3e31382810e0cc9e0d58df223d408b02280610b4db7e69b408b0008c9e37c84c213580890a0cdb262b412b9ec806300083a204a80620b483565e29232464a1fe0a090fa3558a5e7488d0631491120749196108896e0858dba28642830d5978a464a1fe315841e10684163088216354a21e0a042d300080625e2839e0d593e21f54283658a4cea00406300084c201890f9074caba2b6a69d04ac0020e8835604a90fa35584c212e978a07492320a080920a5c422083428310a820d074c7ca1f080d504ac002106820d024dd223d34063105841e31583a20d58d4a30d92323d38e9611c40030188002375809103bc08e22c81c5024c09204a80ee01880020b4800201891da0748c5613290f9074c00201880920a5838e55fa91a074828202383820e495690a0c06202480023528a26a4b8de6)) (q (ReplayFast.packedGroup 3 0x17822600993a9017c0021078f4e01584da04b84d23fc806e02283a20d586a63a98e9687f805e101406f000806e015408b000805612f812a02240938d79231022c00201584be02381a205a84d20d5808a3df8c56312408b000805612f808e022806e48c80924f9844d024c002015806e12f808e02283560e881a205a923291d98aa35f80d235e839a13498de34592820538786072408f10690f9022c08a000805612f8129022c00201584d21368ff201b81a205a819a0e8839a12f8356444a47e022812e1138f4e08980923a58d6a35b82ce8878e6235199622868345022c39a) (ReplayFast.packedGroup 2 0x1784be151405f015800212f808e000805612f812a015800213684d201b805e02283a212f90fa0ef80021078c560248dfa00083562d48d7a35f8d6619d811a1bb80d230886860528e525589df67939e46794a67e0d28d3a185405f000805612f812a000805612f90fa00083560e8841e))))) (ReplayFast.packedGroup 1 0x24c31e5e1408f0cc808b0c7954101bd70e0049a3d017d60268d89a6693405703780ea586400700180030008056))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,17622300164668),(1,34418554940),(15,16382927125648),(20,4758337235311401481),(21,8739487532208649),(22,22279225379337),(23,2291078252523834876480),(24,25278105645),(25,55399466),(26,15695472822345),(27,1064436154988832521231424),(34,8736601314198032),(35,17063674441793),(36,8953894180286529),(38,2365677322204743299234),(40,87717),(46,1211282129344060166066850),(50,13837221043335),(52,45154860),(61,7332188096906385),(64,27970052741),(65,9024756205605065),(70,4584398364656861712),(73,8458639374360649),(76,15416273433644),(84,7895482993009233),(88,17480567057563),(90,105667),(91,2365677498818774552230),(93,307595385369844083147812193409),(94,1163753641891088125992586),(96,2291438679580091633695),(99,7507628377325201),(101,4331351125268684881),(103,30253334161),(117,17622429147273),(128,54534665),(135,4620674625356528802),(139,66968801),(141,25012299415),(150,7894725453447199),(152,4042487016460687936),(155,66974449),(157,8987433857785988),(159,34290131663),(162,8987504870256287),(164,4476030498623259152),(166,5912387943879447097),(180,2217435532710757042752),(188,32260022326),(189,59070508),(191,4511002735713009295),(197,34288797374),(201,2347211963526798688287),(203,49367685),(219,9024343485819576),(225,16384415077518),(233,2310108442323622473),(241,15967658264617),(242,2347211118277361438784),(243,1700095637231528856072),(244,2273353142402294569634),(280,7570571696713),(281,16039743163045),(288,9020141366960685),(292,4617676165975398925),(295,2347211962709950365754),(299,49632923),(300,49629845),(317,4042416295539687455),(319,2069715348913343446544),(323,2291726768533710060560),(326,26881365641),(328,4493234828721066628),(333,34426707155),(339,2069554945492241924155),(341,4401999415704839725),(351,12944004425776),(353,3429363185316035644),(358,16792833575060),(366,4476191985408585),(368,17477874295340),(372,4476745497736735),(386,3429221889589409335),(390,6777925769438981673),(398,17556808238785),(413,8953903056781441),(414,51726893),(415,1211282183492808139695266),(426,8953900354279489),(428,7048440504132105),(430,1173551973067065161242),(431,1163956664373882904203401),(433,28507736713),(440,25953136813),(441,50689695),(443,4584398366280057420),(451,4582848052438531615),(459,28493292681),(460,11762526827878985),(461,50689720),(468,2310107477700021303),(478,55388804),(480,2291222509001033943582),(486,55397013),(489,48852147),(492,14318919776273),(500,13421542163009),(502,16866527512223),(512,14664815953041),(513,108220),(515,4601601873321951286),(525,4512343263576635),(526,23397544542805),(531,16451656322694),(534,572496795310984978770964),(535,4584116889680151056),(539,30123327632),(555,8460290119529128),(557,1118157802722487996950),(565,8812364347477),(567,59082385),(569,4265087365042708),(571,16451657373322),(576,1182775344622614114324),(578,14786179920862793),(587,3981685824983572),(590,605636480077699454630968),(591,2649399584530247728654),(598,11760322838567438),(601,16383207052815),(611,15419376679953),(625,31321311876),(626,51739301),(629,6836922118378628),(631,1163698193149439382459524),(635,32400839825),(636,2347211964076680849473),(641,13246177388834871),(642,14539473367370807),(652,55413413),(655,17556951106722),(667,104084),(670,49888910),(671,1211282129203047132136610),(672,11841128677932),(673,13150835009173),(675,605636461780104488185897),(676,548644595755258078064148),(678,2183900446612287510),(681,17068644167745),(683,32400817809),(720,295535998123555396150649878),(721,28507678796),(722,17626477224607),(723,66928273),(725,17557086397135),(726,63275665),(740,12393711334111312),(760,4330717392616596032),(784,55388809),(785,31456319659),(791,2327981689942330895),(795,14596634151561),(796,6627330242934327),(800,8739493962089017),(812,8458019413226089),(814,21318891763255),(815,13484427680459320),(822,8777843493670038),(831,17625805859516),(840,100027),(844,17075108172456),(855,317515859072250731080326409378),(856,27702433451),(874,159987345389664694688725371972),(877,13079560617005),(878,8776878598490248),(880,8988677405264034),(881,16662522611874),(884,33619830450),(899,4584116889686442536),(906,2310319202811289102),(907,6633810030401708049),(910,55407795),(914,3429363114153900073),(929,14680278366460442),(939,30780247176),(953,25278107813),(956,59091585),(962,2292093906378340425),(963,66968759),(968,8670640303837831),(969,15419385610257),(972,8459670569164873),(983,13449172698825275),(992,22995083912),(993,9024753373902498),(996,605636316679137531805210),(1008,7894718998413855),(1010,31316855445),(1014,6885976769963000382),(1016,32139224738),(1019,4584116065042481748),(1034,8177090298945577),(1039,4602449328523542710),(1040,99999),(1042,13426109235742),(1044,9024343216844457),(1059,3084035446395167872073),(1062,1750392628259596296),(1072,9024754716072610),(1073,17213191735),(1075,11836811144748),(1078,2143357926891024847368),(1083,17137363626014),(1085,6874167928717329),(1086,25277581441),(1088,43321389),(1090,4584399468463456784),(1092,34425129656),(1096,7893140329486353),(1099,9024755130270882),(1101,4041993471840518195),(1106,17556010027170),(1113,17068640497729),(1117,3811562971044455161421),(1119,22279223282185),(1122,310057488115128536786825264),(1127,30115199120),(1131,8597655102957580),(1132,62487715),(1136,605636479794780565183002),(1144,6903811391202546714),(1151,8811376984816277),(1164,8953905211867265),(1166,55658133),(1171,15419373027856),(1174,9024756070339272),(1177,17143552118916),(1180,3320501219772092967),(1186,4265087366894128),(1187,581259048435123706471398420),(1188,2143142813759340562441),(1193,9021511193108497),(1197,5991520191924756),(1202,6768205724679711),(1207,2996179809112596),(1209,2996179539890708),(1213,4584397540019192404),(1218,960674628303094032392),(1220,2198664035711895280772),(1231,34288804035),(1241,16655798596275),(1242,16523999662247),(1243,59081385),(1254,4088545417140809),(1255,4186245950955882513),(1256,16792833582244),(1260,50682527),(1261,473200739383673498811662081542),(1262,13218611229224),(1263,66962128),(1266,49371301),(1268,8777563776575145),(1270,1550128205238847148428356),(1271,12667243753517),(1274,17075377132244),(1275,23380213668425),(1276,17209721459866),(1278,8953900371606604),(1280,65372855),(1282,33611420826),(1283,8813234024190106),(1284,28370107059),(1286,4620181838512856713),(1292,2346562741222164171294),(1299,3699312110344713),(1303,1182882762717430052407),(1312,8988604112669841),(1317,30115183760),(1318,12254926890029),(1321,2310300989993619373722),(1322,9023991549872256),(1323,34418826957),(1326,1182883714623385940024),(1327,55918213),(1328,27567425169),(1332,17626477228734),(1333,17622424167556),(1336,17618139442857),(1338,4473490613860585503),(1357,28491950096),(1363,4620145757716584592),(1367,30254930627),(1377,1533938094000580616),(1381,14312722932233),(1382,12806297311403),(1388,61164169),(1389,23129574025),(1397,2365297222269683171390),(1405,1959036859198928617502),(1412,4620463864881197225),(1421,9057866748583966),(1424,49901215),(1426,33470904504),(1427,34426713271),(1434,17208109275802),(1446,4265087228740127),(1449,4618168746513816107),(1454,4402210933444738104),(1455,8949636802314815),(1506,62490254),(1507,3320640855200520741),(1511,5992633125324820),(1517,44124809),(1518,1201365253130068170915344),(1520,22586398345),(1523,2365243247367062323230),(1526,7050091143659529),(1527,9018903611071012),(1535,4401505865145014820),(1536,9018903611072557),(1538,9018898758523429),(1542,2069644981265318058560),(1543,16524141238317),(1545,620105596207973013533574287),(1547,12805892819605),(1555,2291726769223873142825),(1556,8597655108790314),(1557,2253823699313075431437),(1558,9024335145683593),(1561,4440037298573501602),(1564,34270642220),(1565,4168023892815326354),(1566,8948396622135848),(1575,15489446257284),(1578,34423548604),(1590,33483500194),(1592,8456090287129132),(1598,8600335166810148),(1603,8599510533089316),(1604,8597225580022293),(1609,14940758941833),(1610,315037532456667961178600800822),(1611,33341665974),(1615,7327705597223432),(1616,6363594603726676041),(1621,9024753373889695),(1625,4367909545969255025),(1628,16796194265253),(1632,27432946313),(1635,63530644),(1638,28391767314958),(1639,17694254546624),(1640,4330713533582183952),(1654,34290130110),(1659,9020141366966317),(1660,48053914),(1671,2347210621365617197626),(1680,17625670340759),(1703,2347212668597236226715),(1721,7259132839403140),(1722,4474127647581962815),(1723,9024342813429456),(1730,17622422824976),(1739,2291809883942847035),(1741,2347212522353716134416),(1750,32405564097),(1752,8811376980613291),(1753,32397160621),(1774,2364179410627099641865),(1777,8459663699918913),(1788,1718398549105181473808),(1791,3320501219773927944),(1793,7190825392963615),(1799,7188488930755102),(1844,1071787896534285455880),(1856,1182775521852833964088),(1893,7328118302055433),(1957,30252824721),(1982,9020142450190464),(1983,44911236),(1986,11840994198060),(2025,7331016101371945),(2047,9018623878515209),(2124,4295673070035752614),(2133,31998188177),(2148,63292109),(2186,33350330563),(2194,8777841881485974),(2201,293118359379474330668771336),(2219,2365677497987685772966),(2267,8737563386888748),(2283,4620463863129805496),(2298,55674517),(2311,9024341603627192),(2326,12942525943940),(2338,9776431899150),(2346,4494257383142420137),(2354,88735),(2355,17625667178168),(2357,17622435721897),(2384,2291726769497661790238),(2389,15902035250318),(2400,32530066611),(2423,12528190827151),(2450,4041782085629797904),(2457,4620463864878575817),(2470,1173570164832963957310),(2495,8948671500042796),(2526,1182775521852830816824),(2535,2291004219652992946704),(2543,65635999),(2550,14663336150150),(2564,41756302),(2565,23376050819604),(2568,66945695),(2570,17626476174523),(2572,34284607647),(2585,6766068979761182),(2586,18266202639),(2597,34289599164),(2614,6733157594376847),(2623,965136501286810178060304),(2628,19661703626254),(2629,32932195507),(2632,7444458926604590606),(2633,1885087469502053269568),(2638,15418977755180),(2640,13150433142418),(2641,1182775522675853127700),(2642,17068115456694),(2643,41757841),(2645,30252809873),(2649,4584113034943025168),(2650,8776879538801800)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc7952d017c08a3ec806e05186f21bf805e88fa3d290f9aa69948ac205093fa6d0817e6b541430509a724039b39050c1c688f824a050900e17881ef24b9a61050e23e6a1831ea538141071da4e4039b01017cfb2022805e01b86fe051962e5809b368fc961a6c29b36092853aa058bce90f91d62798ac2900873258f417f0929b5224b9b29051cfb21b2808a01b814688fa3d290f9aa69948ac22f389721bc87021bf82f605f93fa6d09b2a6b5824a4b7417f88f817e0719a726ae9b3a6c49b2e68041c788f817e09281c607ba8164b991d62349a620c781fa14641ef88f9a3632085060c7822614641c76a1a94e074417f6939b0207b86221418225051c05e01b96661bc86fe11a96020c7a3ee550406f1bf805e0228fb20a186f21c082f601b814688fa3d26a9a65205f93fa0719a766a29a3a699824a24b41c7406828105fceb64018ffe5c69a6e6929a32697825e3a288b5051cfb2022805e0a186f21c082f601ba65205195460c79605051d5362e68eb640195260ee84426da825e092885a57a406f051a23e8f49aa6994821201b93fa05f978101bc1c601b97121299719071ceb618884da9a281564ab9ba25d941472eca8fe9948b1218c9536051824a3a28eb6a5181c50a1cfb290f82b22b083060668fb290f8ac20ac8306059830a1c18b220228b162ba8bce01786ca54d86f20a193fa58195e61898b8e0928e8a2a4a3ee571428754d82864018ffe57b95ea57f81ca27991d666695f10a1c286110841d0a1d536071a0ea54d41c714f95d1050c51a5df405f1bf8fb299483320508fb26da9a3606f808a0179a4e69c87f61c0800e092814aa0591de46e8905050cfb29948b120cc808a3ec81426949a7618c81ca09291de8909b6a68e80e226987f63569585050c3321c081421bc808a3ec8eb63ff81c66da8286269828a66c9a6e0c6a43e97097122b09a568749cea234882a1c1816624d91c68fba37632e99390a2cfb202286f20cc81423ff81c61c09b6a0a189a60388eb62e68b121fd86320728e8a09291de216a24235642870038b1268a99a618c8e8a0928b8e45499320c6a3ee5c141c73ad8b9a11d8b466928e8a092a3f2688885a099825e64da3ee5c241430cc86f206f808a3ec81421c0a6520a19a7690f8b220719a390a1ceb610da8e68fb83f1071c00e05281c5050c08a3ec8bb24fe99aa3ad814290f82b22b08b160c28b461c1a33a4ab920e11da361071c0e21fd9cba0c39e61022cfb266186fe022415f0c6977d022cfb28e781c60228fb20dd95ea2c396020a2844257c8b9620a815e15195360ee824a96c95fe2628cc208b8d9a0fa887a0a1885a3aea8b2569415f0dd95ea5818eb696c95fe2428ffe988408b3eca39e0718526057808a406852a147415f14981c602281c6057854654d8a36149828a3ec837614a831e54a95321438b9620a8752a2c951d057c1c6149815e14ec1464018089057c7020bd86f214a851e023863605741c73ec81c60cc85260a2854616da26226f80e20c68b0e5c7970e10f97123308e8a09285390fad1a646aa40233983e9178da3a3ff9a3516dc376a2845273ec8ba22f3a43e0ac8ab216d43eb14989310a2cfb252b41c7071852a0cca88d07fd6be0fa41c73ec83762f3a43e27f89d22c58b26071828a0bc82660cc9a8668c9a5e69b81fe3ae8b962a641c73eca43e2c98b162f389fe0dd83326a19a8a68c9a6e07f8eb62e6824a3a2885a09981c516dc9128da45473eca65114ed30a4248aaa3c544a718c8da63ff84a514acfb296c45272ce8a69147c31e54f451b5bf973a5d79b2e5d3450b3da868d140db861239be513ecdee98644db5b996ea5e496f1057c31e05744d702a80b288c44c38b593dd12ec2b212e80364a844bb0ac92a2146801600c80a627544a72c48eb62358e8a52e449701ca6150d1c3465d3448b0a98f9111dc63269344732e6945d11ad5e243195c1117c63265144575fc821259c444318c960110fc6325c741ff18c9a8507cc31a5c741df077a86a92241df07f81de07c9c99030c0c26a344370c697125c7a0ea5c2414369381425c2442b07a820679741e707981f207f9cad109d6729cc97c5079de120799d1d107d606572960254d8cbe8ce43930e481f207f9ca5106e8fe58044133da91e1101dc065c243f366c90c664e43eb0d2a75665243df04b96050eed6023a295350e6c2a624f82f904bc12e54943975c4872a66c434b4b283490e4dd160799e090e3c9be33080e2424a3c10e0cb0a24e434b9ca96c10d1d75e1e0a4450c4c31e5bf42cf1c79bf1045c31e04542970c797490a0c31e5e0417f05f9785089c19e88fa95607e91821ed87065909ae907ee2f68fb992a6ba8ec29178fda67d41ef0c7974d074c31e5df41cb2c4a7ad071e3ee0bc417f5db99fe5cf415f5518156548415b0c7833254f41571c49fb1053ceba099a1ed051c31e55141430369c0504bc72a572412b0928859045c332551410f07881fa72640ef07b9d8d030d7220369a51) (ReplayFast.packedGroup 6 0x95a65a01c820e088816606884be25c9cda09197766cc9b1e6d1848a6be42473ad8f1a601927a5dca9225d541d70c99779037c6f6015a8d2a26a91a9fe903a9b08d8a1ce84b641987be3fe8d920a8823e2d6a4ca17f877619580de97c8072083822205981a212f89720c881d65da9786183977d075c09e075824659b967a5a386ba59f41d7736853e5e088e65db40df9fe82b62d9a4ca17f82560618eda96e9ab6086841e25c8d9a07580de61e8eb60c890969de9679075cb060c890965d3977e3889f4a991418700d87e605a890e068a69208340df2c1a7fa0ad8b669328eda96e9ab6086841e25c8d9a0618eb603741870c8973e5e09752650a87d050ce5a3ba40df0378f6a3f392ae4838f1a0c89095037c6160c89d022e296e9015c6f68c68d7e015409f2e28b862d140571bda6c29ec8056190864a41c905a364809e0378a522c78ea69a9a42262a90ee314808220680ea4dd83364b340df07585f65de968254e96d25d881860378ec2050924917dc1d69e4833654785f643141d71e39521027c056364905a41c86429ec86f69b0847a0278b1e3a9a6a690898aa1f98c52020881a03a832267340eb35ba1fa8dca665027c31a2e795365688a360c89626576965a56e82a63da825e2be8ec21a48cba457916a8dd8e8643c91a24aba91202793b5015e7b29b08056035863e364a62603a81d698d83365de867e1a1d0c61f241d7548954644290c654740eb0c684fd015e7b2364805603aa62680496ca4198b2222b81d67d490961a186b27629d6a50c87823ff88565d287f65d946875519516550953e54b95361c5952903ac056364a7b217f80ea1a1977a5dd97725d1968219f8eb61448cc62c489b290b468717fa7b236480560cd80e914fceb674040eb54e9546545954254f952e17d8eb633189aa9de40570c6a7b29b085fe1fe8bb2989a0125b2906636495362ba8b2222b89720759f521f08056556a96653a405703a965e015874903ac0ea3a2873103ac53e1a18ffe58c961e09280ea75f468760186851f0d5e657895de1f095d11fee7b236484ff0c884fe59547ab26a87a91f2c2f25b49996664995e1f0cffe036475f8b1832513fd10a13f95391c7da0a1c7875d1eacb8a902478f0cd96f51e2e6525da475f68396f603699dd1a4cf6a14c8ec21a48cb91d4c31a5be474f27e80f51d2d53658b961a14f90d91ccd62a5858cce03a82cd1c7da0e3ff9a111c5cffea1c46170ef86151a4d15e45c86911a9cd324fa46a3020a5310f0c3c21a89ffe6ee43c31a89cf20f09d091a8dd2a7ff9f811a3cafa29a41830609681091c24660546875ee954519fd7769e59779185ccce5f2460f065975d17dd53e40295450bfc16a4cf82fe5e245b72659a5d151cf42489453f9b5a79d14ee8da083452b3b3a44d149c9b63309d01147c97e45d42cf2e39cd105fc97605f41573ff815504bc2ce04b451b40c912d0f6d26e31b41974028e29054c152065438b0f683890dbcec60db4507017989d136c05e0ba44773dc8dd111ac05ea2544371b38a91107d78a4c443f32eb94a50fac58a5e3438b3858c5d0ddce5e5ff43470e2927106ac1b605a81a90c3e55a47340033fe80010c2d0323ed8d72359867d0a5d00a5c8428b26795e90a1d47e4059489061c7261ca96d1040ca1204081850a0c31e5d142274f193c289e41ef600980a5f7414f3278e4d051c33a0c89721040ca12040408b2c78f4901bc3224d6405f1bf8fb2994806e1c082f61bc805e3ec808a089a262a0c82820a1828a6da81465809a7268d9a866a9824a07b41470979b6a2e7801218c81460a59aa62f3a60e08b89721c18d9a0c29a5668a99b262991c6a2ca37605399390c2c6322c4825e2e7824a3a281ca477a2420c287f6330a22e216430b2e399a6454880d0a5c63257a95360ee89a23308b8e092a83e2a89989051c63257f9a6e0519a326a98e8a2169a5e3bd93990a2d5265c6971e5c4a23e6a98e8a5c1970e33093990a1e83257b970a6938b4611da23e2e7825e0928e8a688885a3aea8790a0e8320a1831a052971a5c7971226c8b120928e8a90195aa23497cd089c06e1c082f6017808aa0c8bb22f09b168fca26208995ea57b95f2549953610683ba580825e0a09399089c286052831a0a1970e5c1971e5c495f62608b0e08942870c6970901bcfb2994806d089ce8a884406f0cc8226898831e3ec805e01b925a02287020bda8320a1976a5cb97664068cc2141a0d50a1cfb2022805ea0c87020bd806e1b28286188824a2f3a60e08b89721c18d9a0a59aa64a3828a46185061ed901a5ce892e5d74297550952a54f901a67f428b2e391b633981ca0d14287a0c8b460a585068e7a60e1c1831e188974e5c98e8a406918901bc05e022a8323ec8bc26c5953601ba2623db831e28d954254c952a3a281ca2e5882a29891d62828d9a6af951d0a0cef622d42273ec9b6907ec31a57a41c70cc952905fc7f62bc882a36a41470929a6d050e58632e405f3eca39e017406f)) (q (ReplayFast.packedGroup 6 0x7a8816a3fe861652b85c252d901a516461705a8c0e2fc80562f389d2365460f3fe85c205a8c0e3058c1e3008bf223c86167a890d23479aa618f860e186463f3008c1e3058bf23039ea205a8ffa6a985c24069165186c02600d811217087e65239466514930233087f64e7461723c86163fe816a53c94e643494a21fd8bf230085c234795063fe816a1f9802600d9aa64cb81120389d6a3c18cb274da4d60cc9485185c5c23038bf22ec8176183c05636545c31708702183853e1858c0e2fc8d95185c60e1fa922e05a460f898a7d6183924e4c0460f9f583323c94493749898e4b54483120849278845c31f9a6a68fa82e9166c05e0b845531e78001151c70204c45277d99f7e15d9e9d0cfc5264b5833e4de45271f48fc1145c7a200044134c090f651d41773038c163078c022fc817504cc552003c516003813210483365674413a088411145c546104c41204c833a61c4413003a6fe04c42f72ea99f9089c59a08340df191a5a9034cf6e40b8cfd003c4123ef85c2145800e97d81320c896960bd96b63ad93464d28516003822603780d21bf8b5a9f696b218c90c65a4860e5a88b8a1498a665a7460f04c83220bd96b608980de18c85160038b5a5ac93464d286fe9f68eb620082ea5a7a54208f89b62bf9092979a5890bdc5160bd800d104c1320cd8322145800e034951a0ac87421b9841255d4227089855300385170ce8131144ceb68e042f750082f5089c60e0bd82268ed851254642270bda3b6089969e4d180d21bf940215496b683a96a10bde6c20bd45130cd81310bdc1320bd86160bd8fbe18385c25a442f743381321bf82f655e832a8c696950bdcfbe04c85c20c89695089e5f6144822604c8b8603482f688e92128bd861a917957a8e18515186c132185d5760caa3865a445138ed82260bd8a52183873e1449162035a0cd144d51a04c8b86034a23a48792621448cca38b45170ca9695089c22604c8b8603482f688e8fbe17086721bf92163398a5204c80d2416a6c21f580d619086ae14aa37e20e9ef9089c1322e180d20bd8eb614985fe1bf87c604c8b8603482f688e921a4838eb614985fe3c28e763a081be26d87762bb87069a6a40a8c08f66368873e1cd822661291424a2861a14542f704c80d20bd8eb610742f70bd8132034861618f906e19282b21d0833655d90c61ba9579192df0a04c463f185a36e04c46172d682f5183c32204c42f704ca38663841330bd813117de27e06a8a79104d0c655e43b3017a31904cc5f65ab831e00383b2104986203490c604c441317d96ae0c7800e5009902183986217d96ae0c7800e104959203480da633a5f661f93d61bf8b5a1d198fe641a28a15498b5183c5f65ab831e00380d297d987e0978b123ae87228aa8cba641915a954927a28145f71049592151cb4e17043c315183c1104c41206fa939104c4128ed9121104d8629b0987e03490c6641a82244843b39ec9905091dfa2165a141075c72a104a33903ddd2e9f640df03782f663b40df0c896aa0cd8a8254d409f0179e95015c1d62d6805617d8056183a8c203d809e1be80561f5a4ca40e8d929d980dd03dc056419a7d1027c6fa07580567ad87d6416a8c21f186169d98706a468ffa9328d920c8809e19b90c65b6409f0b882b63ad863203d841e027a5f29f6859a979821a42583b103dc2e20ad80f625ca4da18f809f02782465b343b325c83b118fe5f29f6859a20c46171be80561f1a8c21f5903a416a7661c18ffa9328d922c183225e197825c096de5d4a5d65e6a63d183d05a9f445f73fea7d1166c1a26b94553530874d14fc7e68cd816914ae9168e8854113fdf127bd85527c0432755396c9075c6fa0c98ffa075441f2e188d50c9c6fa015964a01598220c986fa8c686fa015a7661be80566d981d640e86e236480dd0c9c3360c943b33ad8b027408b3e91943270c980560ec93b260895390ecc3b20c980566d986fa9d993b21b887c6364951e550953e55195221c1952e3ae8b021ea43b31be903a07543271be832641681d50c9c0561bea76601598220c982ee974432701598229ec82ee0159b660ec832636487c90c9c32a0c943b30c9a7b20ca80daa308d921d799dd0c9c6fa0c9906607543279ec80563649b660bb84fd091ceba43188d65bc41d701587d5061d3a23e28599060ccf690741432ca8529033cece2caa3ad015c6f6015a8d29fe82b6033864a416a8521f38ea61cb8539033c0569fe8b661bda91aa34a4ca03380d618f8182a148a729eca5e6050a7d9060e6c21bd80ce18f80560358d924db8b5a3fe903a93280de97ca7fa0ada91aa26a5e69f683224e4934e4319355037c71e1a181d5033c6f68808faa40e90661ef8ffa0158d929fe82b62d9a8d208f86f6a46a89a2d6a4ca9b085fe362873a12d80de1c781820758f6a195824697c81863b6a21a96e9ab60ec820e1078d2e1af80ce3668aea0c997766d19ac61ca8cca392a1aa1659fd50c9ceb63f392ae48390d63c6a3524254247) (ReplayFast.packedGroup 6 0x3a410300981010c2c0260c243d300983d102ec02602e409b0098099146c02614646b700989dd1acc026275469300999551a2c0264304687009986519fc0268dc421f009821d19dc02691d418b009818919cc0263e1466f0098a7d19ac0269264657009a579192c0266ad445b0098459190c0264b0463f0098ed918ec026a2e42730098271186c02634141370098135185c0269f6460f0098d09181c02628f45fb0098ddd170c02691f45bf0099d2116cc0268f84587009a219160c02687f457b009a1f9155c026308404f009804d153d0720279396989805e015926914fc0563b94507824a0a61659f6913dc62a4ee41879b08185124c85234942471618246160857a7f644832f89a2e696898a69e441318c86225fc43770dd9b790c5d8520c5835d0fadc0e6ec849a71843870199c5e1219bad0ddc4866fa431716385760c5435f61591ad0d0db826f8849a708433f4f78fb601b83ea163979d0c9de9a1219d990c5e116820429f15594990a1e43e0e18325096c05e3ee41770098142748406f0dd94de7df4047009802235740330099d2e8c3a8b9008c04609683160a194622bb80324d6806e4fd81765078532008948a0d7923a181824a7bc864e3cf93f6099860650785320d483565248ec21c990c616f900a45a947e4378d1232d829d0a1c25a0c5804605d941e01b93f60cf9492431828640286d60bf947d0cfc25a0c580225228b1e3a9806e40f81110a1c5322ec835a0d4835e43180021c0949a04c406f0c5825a008948a3b483560d780324d6827a1d885f900cc32201140230c58046096806e0c5825a01182860c58032008825a011833e0c8a8664d681763bb83520d799f219494aa3ec81850cfc3160968176507804639c834201b825a0c586320118b020d683560cf94923ad8f6a9579cee49e8d9a8bd8fd21c184e50d0ce72096831618c80462c08eee0d6835e4fd86522538532813927a83d915a3eba5d619aa0dd0a1ceee400828691b94910c5c33a01142ff35f813109fe4ca04c411390880d20b5811105dc6f205d404709f80460bf831650184820cfcee20d5835e1da827a17e431709f834209682fe3db831650e80460cf86220d785b214c841204c8702194a0dd104c27e0bf8f6e0c5943a14c835e0d6835252643430bf804609f831e3cf937509fc2fe40d827e11a404709683424be946e0bf831a0968046008935a05a90365354343096946e0d083b24d64343096946e0bf802214183425159d123fe84110d0c05e0d082e10cfc6ca1b3817650e43171bc86c10bfc33e53f8316124825a51b835a0d480220d7a6c20bf943a1c08fb23ed871204c81ee36d949a401900e14c94f653b9406177923a7329265124c33e096946e0b682b2120c31e4dd441303694890d0c05e09fa3890c5c3160cfc05e0bf431709683520d7946e53f86220c5870235f93a253b8faa40387950c5c35a00884c204c42ff0d68352a4691ce04c425b1bf825909fcc1a2fda2629a1425b015800e0d6835247341773de86c105ac05e7d141132ea8f6e29080d23a9940e353870220b404b1ad8131010c0260d6a58d00dc00285b40270448026012804200d8d2205a80561bf9c5605d8d7a12041772fc816a0158c0e05d853e365417741081762ec849105ad04205d816a9e6417705a8d2204481769f08316540943e153947505dc16a05d937a9f9947505dc16a05d8112096955e0bfa92505acd2205d825a05a833a09f943e1a2955e0c5944250b969a4d5427f05d86362c4833a044816a1fb83320c7827e9f0a7be3d883164c895028d08aae1c4949e24e94f10c5c25a1f98b161f6a7f109fc25a05a937a5eb92d505dc25a17087e605d94fa2c5a7f20bf948e1f68aa505dc5c205d833a523417717081769ec951105dc5c2348944a09f94168ed817509fc11243141779f99389044c3161708176348944a044805618f800d044c1761708c023078c162fc8c0e0c59ea2541816a00987ee1fa8036523861a18894820d0827e3b8933604486520e443173fe831505dcffa05d831799482590bfe62609641771708c0e3058c1e3008bf27a882fe05d94f2400a7b254342ff05a87ee3058a4630787ea2fc86161868f6e5208dc20c582fe124425b09684f60cf84120c69301104c31e096c4f634890420968412170938a4d793724d588364e444f71bf8d220108026015800e2fca2c20c34483015800e3038bf23659062120433f3038bf214f833e0158b5a365433f14f904210488de0cf425b18e860e104a7c2096853e0cfc64213d425b3db816a2e98a461fb8b829f0863a183802600d833e096a865190c6420849049190c5c20c89389120c48267b44f717094fa13d937918ec5c288a8469183c5c218e44131838ffa05aa5c2185861a9f0860e185861a05a8d760cf8411186c5c219d4617348802601280422fc803601586fe715a2c243e460f3fe85c2183861652c8d22364944204c861a05d863f1bf86d6000461b52b8169185cc023078c162fc8c0e))) (q (q (ReplayFast.packedGroup 6 0x1aec0221ae451340185110e0cffe0e0481b06488c91d4c9764b7442f10b87511bec0561be480f47384511fec5862e0439b1ca83990f4c4b60f44777015877510dc60210d444f3dc8675023c44e401905e8f4906a023444f0cc905e8f49b0a0c7905e864906a8f483b254ba0ea550408f0ec808d073c70a473414f324814d010c0a601040ef03b800a1fe81ce72f40e7039993d043c0ee29d81ce0439cbd070d46a194844d03bc1c203b480399d85551ffdeca1219db11fec10e5658009016d19a016410f565810d1dad2f669a442f10b87691fbc94623b441318a84111fac33669f47e77219c8a2b947db18187710a3c64e3d3420716ca829078cbae0a341db9a4a6aa49541cf07881ce72841c307681c103bdd9608180ed02ece3239080b9149c5261f69ed615c9ee91f6c56e644418b286818a08347d32689a2d1a7c69e64647cf137982513bc6961dc44c313084ed1f2d29e22983d90b0d80e28b420b40a820a489403b2eb8e3a3ca803a0b0991ea04428b60689ae0a245b71ef85b657f47c701796820c797e91f0c32259f47bf1ef9a5a26695f91efc9c226495f1120c05e120831e1ef800e5cd89865d647bf01787be1ea898a5cc47bf26d89925ca47ab01797560c79a591d3c05e54e831e57e469b1a6874d1dbc05e1bf94951d6c32200346b70c89a451a4c33a5d845d71c282d90fccf6e1dba4c21a4a35e36183f113ac33a5bd41eb07a9dad130c5d613a40bf0948a4218e86b202f86b50c0c47601141c35659d960709e150b2c2ca1d6a609090c67e336419b78c9dba15d9e69063deee8238576836403300882b252f819a2ab8bae0b680322b0827a0638a120c093f23e882410c0cd621518a122d692661178652130418f008818e0ac82da00c8302086419b066a5191e8df5a77584867dd479f16182e111ecec63b38285096c6da1b599b903ad05603a4133096813100dc47a00d478f98081310c3c47a0c3417305c813114ec53a04c40570158131130c47a13043d30f481311e0c47a31147776a781311a2c68a04c476b11e95b51d7c47a60b475311e98591d3c47a566474b11e9b611d0c47a956473f11ea2b51cdc47a65c473311e957d1c8e8e204c471f11ea1311c5e45a04c470b11ea2e11c1c47a656463f18f81311c0e85204c46fb9ce81311abc47a1ab46f711e888d179c47a17946eb11e8bc91b8c47a89d460b11ea27115ecd6e04c43730dc813112ac4aa04c446f11b81310dfc47a0df454f3608131142cd8e04c44b73628131114c4b604c429b3648131096cf723e786e103ae4b62c5805e9088ea69a998aa074825a0208f76246a53203a882d0a3c27a871428715e8131074cc523aaa7f1057c15e00381ca0748ffa8e783b25df971a4019781074c1d20c79a89074c1d257f9006898965d074cffa8e7809e88fa6526a98ffa2f3897201782ea08f81d24019b026b39b3a4b79b21074da4a68c9a5e4b79a6d072c00e898815e00381ca57f805e0c7a31a54f41cb003815e0729a860ec81d1072c05e072a31a084a23e01796364df971a18d82865d986165c6a6c297996fa197909634b86ce84a42873ad8636027974a88f97925cd41cb084809e88f83b207297365c6974a5e0863682541cb99483b25d9415f0039072153805e8c681ca057965d072c00e017854e9b0a31a072875257741cb0a1800e072828e017854e98996ca804a31a2ba966254d953e28d8eb62e6800e036825e95a962a4ab89d266891ed0a1c286003428f4199b6a153828658541cb00381ca0a1c31a11441cb11496ca8048aea2ac90666daa62641c854e0158ba2598965e54d96163ad825e28d828e937962a5778b8e3da82a61ca828647581c90a1cb9e41990e68bd91fa0be8fde233816636682850a3ca360978eb62e78972274a6c258e95de20a99ea3da82a61ca91ee432927a46990ea4ab82fa3f7892a47d850a0a68f06216828e29688750a6c29a3c5450b29593d9114d6ca25ca0122ba90666daa62641c854e01783b254f97825df97665cd8b9a3ad86323a2824a038885a09982f2538909689941d7000a13500de132139400f182805600386fe1ba9a0a1b58002114a38699c97726d2872a0a980364169b46075a0ae1219e41114c60a1bf805600386ea68286d60008706001905a40e9b466d2a33a4aa91721bd86fa114850a0a9a3865dc46fb1bf8056473800d1bdc6fe01593c91bae5f618246e336280e9182da7a6f1860a09f46c39fe8131182c60a1b886c11afc71a885460b18286e28c69771182c6be0bc9a0a14c9a7a1c286021b286e25dc82b2099860a6d28ec287c915e45391721a084520cc9652a5382360b6823e1688362526460b69e82f21af9a0a1c2847a18086e25dc8f3e1db9b46194860a3e2a91689c96b91afc6e25dc9a7a1d69aca1af46e30c79a791b0e3ee5dc46bf0cc96511aec67e3d542f711e93c9018c2f61bf8056018800d14fd7c21ac42f71bf853d009c0260bd418f009818d03dc02603d4173009817103ac026) (ReplayFast.packedGroup 6 0xb2c05e123405b6f2859e716405321a82ca0148e8a01690a113ac4ea5b8452f1a49711144c7c60c8833a59c411f9cb966d026c09a047450316182d9136c4da162859e6f444db6f0858e6fd443310c873d11fc59e4ad4473126847e1679d9d0c9c06e149949a15c85760c942cb21a8c760b28cdd110c00e1d6833a5c6441f2e8886d0f7cfaa0f743e313184ce67643df00886060ddcf6e593865104ac20e077812a0c78375098d89613794d1019c066140847e1219b7507cc26204cc6b65c2409704c8fb9024cdfa48c83de02483e26a39a4e02780960ec81f10f8c09237e92320f7900e1aa809e107409337e92320f780920f8441f0cc9b35024d00e0ec80910f8cdfa48c83de3fe9a8e9949b6a69c85e210783e26a985ba698441f3fea65269c87f690f8ac223c805e6da88162f38dfa06f831a0388a225c7816a12e9cea08f89528d58dfe75b43df37e8eee48c901a3ff83de4fe83b25c8a88237e8eee48c805e4068ffe3fea23e6a9a6520ba85e26999a7608f87510f7ceee4068dfa48c8ffe0ec809ea21426b09a9fda15a9f8d09ac596158a10d094c3de580826a57e82923db825240c83222d2952509ad5a60a492fa09a845a57f441b35285b10f7c2927448f3e52542930b1841a2ec847254982920f7441b11c94950f8c41a58082522ec83b20f8441b58082520a483b254943df89884190a4c2c6581a19255295fe57aa2625808eb62c28292330920e1108f190a4cba20b196064ab890a95a95f257288e290d8ab29f1427735285bd09ac26a08f84d909ac46a39c90363ae861e0999b6a99495ea54d8cc22cc8859094ceee57e829209a96060f795a63ae841e54d848e09492fa09d448f8ec94950f7c26a0f7447304aa3190f7c2aa581412f04ba7520f7440f2af8aba49443e30b184190eec31e5cf42c70259605069c2c60698305052c12a0179a7e35e9a4e05289ae77543878169ed215da07d04ac12a581437704a95450dad0125e143670f8840e73542cb21a923e491919a42a917e05280510abc2ae0b29bce1649bed0b2c5661589bbd0abdc666fe856e6f5426b09a94950aac37a525426b8c6812b1bc826a04a82aa1bf833a56942ab0aa809643142ab04a833a1bf95c90a2e412144426b8fb86fe04a826a0ce952509ac32204ac05e02586f257686fe1d3a3ee43195b9025cfbe09a805604a811a217828a40493164c682aa56e871a0ab800215186f2992860257698da54d8f6a3b08afa0998b4202542af1b682fd0aac12a0a28fbe015885e0aa86f20bf86da00042ab015812a0a2901257686ce000874e0ac99f21d3428b015812a4be8fbe217811a63680563ef812a217811a3fe953609282aa0ab82ca94d955218a82890b2cfb60abc05604a919d0aac05654d824a04a95fa2e18b064be8fbe217811a0aa8e723a583221a3952647991560ab800220b82fe1b595ca1d582b296087828b942af17f86ca15186f216985ae57285320d995a619195510aacffa015812a3ef811a217953609285fe0a282c9025c24a28d8b9a3b0872614c82664548cba8d38e8e39f915e45aa3760aa82ae453917243791a24ab85a21a0a50a3f7836a34e809631ea3450a2d5fa4be8d7235e8d663e995ee19f9cca57a828a4b9909a52588ce5f682b250296110b2cffa00082fe1b5a366572412b8988bb23ef82ca04a815d0b2c0564038ffe580412b02380560ec952609796023ada3f257a8b9a18c8ef254d83ba04a426b0b2832209a42cb0b292fe0ce82690b2e3864b4426b4c7826a898933109ad31e09a92fe0e1933a4018b9a0dd92ea3ae86120178a3a1f882662c4847247c92f245b86be14b831e0b292d10e1c3763bb931e4b1846a40d8c4e19c92f24c7826a4bf90364ba805e194852a1b38c710ddc26a4bf831e8fb92d109ad31e1f78a3a1f8826a4ba90728ed93324b480622e7932a41996ca1d19b6a25c8b124ce93060978eb633099c509ad31e1f78a3a1f890724cc80624caa62654d8af609a933a681904e4b49b6a2f38b9e282930625c91a617b426b4c790724cca62654d8af6018932a3ae8a3a1f88b9a3ff83764b4826a03691ea4c3927a5528b364c1437741c9332018932a3ffa62654d8af628e87e21b984724bc435f4bd89f21da42e720189ca0b98076440835d0b9cab22b188c21e683762dc82e60d7873e3458d1a1bf805e0d48b6e2b28fe290e8fb23f992320e1437f6db9ba615d9b8d0ddc35e0d48a4a2b18ab244086ae01d88c235a860d0d7cb7215182e601f8b721de82e5015c6fe0df8055073e37a8ef82e62dc8749015c6fe01581ce56b43170c598520d78376121a08a156a0a50ddc3161f59e390d0c3420dd848e11f9b8920ec6ae3eda5351f5c31646b855a78b42373d18ae617382350dfc83601540d7315807e0df406341d805e1f59b5a035806120dcd561e048331ab880d053c8321138cea373814e05b48333a58ea219d8dc66bb482f2fe882d113c44e3ee482f302867520acf6e40b86063ee416f3b3816d)) (q (ReplayFast.packedGroup 6 0x3ec803a20e8d12414867e10586f21828686373816d00ecd7a017805606386ee00c854619e870a3ed8a8a0d7810205286ae011811a53283ca1fd803a041806d052c102015805e69f8d7a151803206386320e24103063810607b901e040410700c85461c2a3b1040c31e017818e00c85461c290068ec9779011c1be0158032151870a0b2403b00c854619e870a00687fe7b94033011801a00c85463ed832500cc1068978bee0ad803a0afa9421a785ca173987608e810200c801a0088fb2088820e1398e361f3413b05882d9041c0460b64103040876d01bc06e07c4103011a3b101bc18e09292f5019c18e07c824a3fb40471bf82d6011854600c8106006805e3e9812a01983425258b82088813e4a6894a97e4047040803a01b87ba0b58bae00c8fb23ed813a2a1864e11d814a0698ace2b88d4e01141a72eb854600c801a008830613480663ab84463538801052cac23d18306134844504ec76201b410300e813a01bc6fe2eb82d68748ace3538ae22b0a27e590803a3ec827a1bc8f2a3ed830100cc01a151834204086fe06d8106063805e48c81a635e8d663e9806e2ab8032653872d01bc05e06381061bf81b600e85463ed801a01b923235c8fa6197843a19481a60088fb2076814a1778e6e371941a13041db1bf810200e81b6006805e8758e8a063865e10881a60088db61e481f619084e106dc6fe069803a0408c42041801a3ec82d61bc854606d8fb60d08d4e076843a1919a42a5381fe1dc8db5076cc423ec864e0808ed29a78f4a0768d0e607420301c852106dc10206d849611d872e08a86fe15182d60698c4200680223ed8fa635e858259a834201b949a4a6814215c87a2a53848106dc54604082d6310801a9a98fa60d08915069c6fe040803a31080720088fb2017838652582d610e8bae12e8fb68da85f667c8a8604e84766909cea05081a606d858297e41033ed86fe0b2810215141f3017824a07c9a6907dc05e11c41f30c7818e0179762404976d07bc31e063805e0da9775040c01a0c9810600e818e008805e1bc82da8ec8b7a0ad869e195814a172851236d879216e844213885b627b810235e81f2082414b041803a17184ed044c02235e830a171869605241071bf810600e8fb20dd4107151801a041803a47687ba01982d63ec8f6e00886f207d811216a83f23ec98962ea805e52581ee4a6826208641ef2e089561fb8219041cfb200e91da1ee85463db98963b28baa00680221bc8fb607d820208d85c6504a9421a7864e59a929a00b806e07b83f20fe810612087a108dc5463ed801a0c9420300e91da1518f6e1bc81f63ed801a1c193660c941f73ec989635291da2ea80222d58d7a0c2994ea5041ef346884e08d419b0fb83467cc414b2ea80223ec85423ca8bee2ff8c0a39a866e653409b0d983f602683ce738409b0ff929100ec5463ed801a0d080664f786f2063805e0a7806e1638efe16286fe3e9833e47f8c1223387ae00e809a052923269f8d7a2ed9a4e1e88a1268d92e61da8032875414b2fb91fe35482d63ec836e3d384960888e464a6981d026c6f2006829e0cf8f8a3e98fb2593403b00686f21bf833e0a78f8a01782aa006829e1bc86fe0cf8c124f7806e16280660d08fa647f82d606387ae06687063548efe3ec82c600e8e461e8820205281f6727a536026403b3ec805e3d3803a876419b0068fa6019805e35e966a244855a1e8409b0088fb2026418f1bf8546063801a3ec8fb681f9e6a121a0d9063cfb206385460fa81ee066858e5a9a0a9066cfb20fa9eee121819907bc5461c281ed0fac6f20068fb2819858e162855e7b49f621d7a059063c1ee12c854607b8e7219e8a8a06386f207b805e18286ae171864609e94968758e8a084852d09ee1d209e8651063c01a3ec818d07bc01a3ec81ee1514387008805e525a8ee14f419b3ec9dba1639e3d063c3860668486063403b00e82b20068fb217581ed00ec05e0468332017811a1fa805e04683361bc8fb23598d7a3ed8fa68fb803a19485690e2c05e1bb8fb62c486ca0d887366b48769006c01a151437f3b4a2ad04ec762a52405b3eca84aa508fe9006cfb63ec86f21ba8d5612b87423e9801a04e9efe180837e2e083ea149869a15b805a6ed9c0a6fa84da17185ca1c79bda9c4838a700405b126805915bdb726ea859e6de452714998fa1269b7215b9b910dfce3a643837e1268525180c6fe1bc86ea12b874204e85aa3e9940a017a33e4fca3328448bae2ea812a525821a24687c9155cdc619fa61a155456b15a9e05095c2561cb808236e45ff2afa501060c64606045ef017832e16fe6420ba418306085bd014cc2a01445e32fb8bfe34945232c7852116ec7920a583228f542970a5971516dce3213941eb73381ea7b845a73a78eaa15545770e78575168d562552a2b915de75e112418b062822111fc3225c3447314b832269a43fb11c847d0d9c3f60fe836515ac05e44d455b16d87be00345333b4a6a62c7a4aa445448f26a87d1) (ReplayFast.packedGroup 6 0x3ce8aba98680220c0404b0088ec63b3867500dc0563448f4a191826e00882fe0198d663a586760e8a3be04e803500ec0560149a2d00acb1a00a400b0158ffa00e800a48c829a3db816e01280c61bd801d012c0563fe803a48c800a3618d6a00885b287984ca896403b002829a0b991da62684ca0bd80c5002c03a012800a405805601d400b015805e3fe80623db816e313800a6268e961cc80220a1830e0334063015804a0c8805a0a58441012c056002806248c8b2a51b8ffa01f80963a98e960a186c20128cf221082b6095407f09680633fe80623db816e31387323fe80563db816e313946e35285b2896804a1328dea05c814a01f8019018c0560229a7e3fe800e51b8536018408b0158ffa3db816e3138baa3ef800e51b800a0008eee476989a0348e9609d9026352873265980ce21092be45e86de19882ae05d85da09f8309002c056022805e015800a40580770168441002c056003803a0229a7e51b800a3db8ffa05b925a313811269a8a42087914a018c0563fe8f6e05b8c4e2ea80760188689044c0563db816e39c9a2e3308b0a691848e2ea8a522e387f64e693ee7d4a1ae7239a5a477a24246e887223f88262338b8237c8045022c05600e800a3fe989a0348d9a0449a4669a9a2e02284626964113015803a05481120168131054c05600e805a0144113015800a034803a044832204082b25c44113015800a3fe808a00e989a3668462016847d022d89a3db816e3138e9600885f9002e6c201582e648c8ffa008800a044816e15e8f721868f4e191808a09f8771022c0560b9800a04492323fe802205b8f7215e861a3d393d212d867e0228002054820a09a4153015923200281123fe802205b8f720b9857a1868f4e191827e07f411301582e600892323fe8e960a18bfa002827e0e881121dc8182191832617c4113015800a0b9802248c8ffa3a582863b38cf63a9827a04481520e8827e0a781fe191837d0a7c0567d4a1a6832a1a238582ea0b4427b015923200282e60088e960a18cf63b38112286420b0dc8019002c05600882e648c8ffa0b1800a286820a1c08e960a18ece2128dee32a420b30f8bea0b9800a3498c8e1b080472868b7a0b0896d002c0560b18e0e48c8ffa0cf800a178829e0d895b23f297a6011827a8978f3608283d6100a0090a7c05648c8e0e0b1833e002829e3cd9fa50a7cffa0a78101002c2da40a97b6002433f01582c638382e648c81520cf84b6012873a1a892269a9a3fd0cfcc3e3498bea32382d625742db0b683d6102a02d0b6e0d20f99ff50b1c05600882e648c80023fe936a09f82c611d82da0cf864d0b6c05611d8f4e0a183b613d877207fa0e215885667e8a6060b6433f00883b60a1432f015864d0b1c2c61728f4e3a58327449998d0b9c0021b6825b9b0805609680010abca4e0b98e3a09582ad096c25a1b599c240299b50c5c056525430f3fe8f6e05b80560f7430b3db8ffa15e802205b8c4e16ca25a9b0805600887da875401b00685bd075c01a07542af00682ad025c01a02541cf00681cd053c01a05342f700682f50c1c01a20c4303006844d0bac01a15442e3006a899061c01a06140d300680d10b7c01a141424700682450b6c01a13f40f700680f50b5c01a97242cb006830d0b1c01a14a417300681710aac01a14e429f006a389000c01a000427b006a3e5098c01a1e0423b00687b108dc01a1dd421f00698a9082c01a15f42070068c71080c01a20141f700695d507cc01a1c541ef006879507ac01a1e141db00684a106dc01a1be41a70068615063c01a97c416f0068fb9052c01a114412b2ca8cf20d3411f18a811b10997d6047411321284f9041cb7e040c01a0b840c7006880d001c01a00140bb006802220a4063006800240586d666d403f018803d01dc2be353820500fc3b200f8292023811500fc3b26c58dd600f851901bc01a1e7406700686f620d880d017e1d6016c01a8c640530c8970500ac01a185824e00a80c5011c01a0b7403b006851500cc01a0cb401f0ba801b00c805e011803a06386fe1518fb648c867a9fd8fb210b86f21c286ae0ef801a10c8416191810607f80661dc9f2676b9f227339f1e7ae81ea014401b00e805e011818e1bf85461bc8032440801e1c2801a3ed831615287063028fb248c8f4e1ab8cf6315867a10b80220b68b7a0ac891e04a87ce016a156525405b011818e00e805e1bf923200c85463ec8fb61bc9102007870a0068316152870619e82da2de891e0ac842e04a816625c805a110805e011818e1bf90220c88295016c6fe011803a063805e00387aa01682964039779016c0461bf803a017800e1bc831e0979a820e699b5011cfb284f85463ed8f6e00c9102007804601691be19e870a2a28c560088fb2452989664b405b3eca84a0168696896404700c85461c28fb6440801e0068fb20c5a84a896a13e1b8403b00c80223ec85464408c561ab8076359803a0c2821e02e85e6044844900ecd6600c85463ed86ae3158022)))) (q (q (q (ReplayFast.packedGroup 6 0x39c056011809a04080d60a682fe2dca6c22d980b208882c2064801e00881a606880c635584b602a823a05e8066016867e039a5de1e9814205d83d1039c11a17a9126039411b02681660f0811a9e1987a1f0968606583220e2411b09a825a09b832606582ad039c0e60468245039c0e60478245039dbfe06682dd02cc02201580c604080d69b08d5612d804602680aa007823a016803e07983ca07f40ab16c83e1026c20e039404704080d612d80c6355829a0bf8b722d98056008801e01c858602980aa02c813a02685b23c8801a8bf9926086a6b2011413b040801e01c858602c80aa2d98242006409b0408022007807216180d612d82fe01580662d98b72016a6c208d81ce026863e3c88a72006409b04e81fe05881f5015c59a035805612d8099077c3c607b8375026c59a00780720ad801a5358b16731829a3ea83da8cc405716680d60af826603182ba0ec8bb2007805605e823a07781be088820e88f8a16133a26208b81da34b815e07a809a0248375077c0c600f81de07981ba133925ea11a26208b984e046423b0aa84c6039417b3e084be039c1de00f405700580563138c520944057008859a03582b600582260998b720af8b7e0ec82ba00794d600f80c62e881de13181e606c84ce35580220a0817a3fd8b222ef829a046803a08e80e61df80550a0e68218f81fd099c01e00ca606421803231882539fc8019035c2be0ae801e03582c904cc2820b9412f2ec833a04c411773185a1032c31a054403f9b0805a0c5811600f8022032411702e803d009c80a1e3802606940cb09483a100fc03e016831500fc2920c78292045826600f805a547403f01683ea0a4a2620b486362c48bb200f815e024812e4b395220f3a68a3da92b24ae838291991ca463803a1eda8465528e0238695327079dc20a2816654d80ca06943eb0a4805a1b395210f9e84600e42670a48266045c05a0454267016826689882d22ec803e05780928aa95210f7c0fa00e43d720f80390f3c29240695165518a8e54843cb8fb83150efe24a00e43bb2c88039094c3b200f8766094815a0b4863611a8e720ec903600f901a0c7822e6da8bce1438d9a25ca4290b4c3ba0b483b255042d30c782d10eec05a97443b713380c50e8c46a3139036a2b841a8d7405701584050e6c056107411f015811d0e5c05613a438b015852d0e1c0561104133015813104bc05604b42930158291024c056024425301582510dfc05610443770158455051c056051434b015834907fc05607f411b01581190dcc05610f436f015845d030c056030436b0158395058c0560584367015870d0d7c0561274347015999d004c0560044343015a73d0cfc05651f432701597e90c3c0564d6430b015946d0c1c056694430301597090bac05669342e70159a450b6c05651542d301596010b1c05669842b30159a650abc0565f8429f01599ad0a5c0565c3428f0159a5909fc05666c427b0159a6909dc05669c426f01597ed09ac0565f9425b01597f5095c05666f421f0159915084c05666a420b01599b507ec05650741db015865d073c05641e41c7015a1d5070c0565c741af0159715067c0565c6418301596c1055c0565c4415301596e1053c0565c8413b015865903dc0561dc40cf0159a7d02fc0566a0409f0158651022e33e1e380bd01fcaee927407722f8039019c2fe002406393e803b00e80ce022a6c25b9403b015866201f8062019803a053807674486521e986ce081407f00e807e01980ce0ec96c5018c03a01883ba022c14e0ec8075019c06201980ce016973d019e8b20538075018c05600e806606f8fbe05380762f0815e403a2629b0808a50999d608496e606780f601884a6672408b015814e01d806600e81be3ef8bc2057900e898808a3ad82129a292ae483809e4d88636a2d815632b90961b082b6195822600c81c1027c08a053807601981be3ef8bc2057803a09f8626055408b053807689880ce0224067053807689880660279619019e6c200e813a0198b1200e809e0a29535019c14e01d8fbe00e8b1691a80660cc815d019e6c200e806604ec3325734067027802205380762c5a46a731a26200e961a0638626055813a1e381a601981ae1ac414f0ce803904ec03a07180cf0c78039027c33200ec05600e805a5c1403b02782ee00e409f89880560279a220ec970668d80123fe831a90fa6522f395ea2af8a1668c80ce08ba8ae044c4ca17b80c5033c0560279a220ec970668d8092004409f01583b25c1809e07e408b016973901fc33a01dc076016973101dc0560c79a2d019c3b228a40630159a260188332583406301580626aa9a26027a2622f09a926ac9aae5a683b25ca4063015833a689405f00898d9012d0362f4403700d82fe1ab82fe00d804a0c181da073404b0bf80220128cea0198301012c2fe019803600883023738049014c46e031404b01597b2103828d00dc02200d8e360534037344802200da4ce94d91123448d663a5855500dcd120128036) (ReplayFast.packedGroup 6 0xb824e140402b0228029021c086003412b022819900fc12a00f4153020801901dc91a01a403b00e807611181125584137042803d047c17206440cb0f5812204d408f02381aa0ce81bd023e262032805a0c4805a032811e023815200380ca411833205d4153032831e023815211a8e7240d80ca406808a01696ea0cca6520348f1e5bc415306d80cb0238256032816a05f815206f80da022821105fc08e0de80c905ac16a09f8ffa0009c720548ee2022a1e60848d9a90f8bce0ee817e0a7818b0c6818505acffa9948001032c0e606f8086095808e06a816a0eea53a06a825606283b2032416b003821e1878eba072818a0e3831a08f816a05441cb0038cc207e8ffa11a808a03b8e720848df237a829e072939a09f408f07481aa02381bd074c08e09581d2003809207583b205441d7039831a062cbb2016815200782d6036818a08441d30ec905e054831a05d408f0758002024800e0ec808e074417705d8bcd075c33a06a81d60cc805a039831200782d6062823e034805a023800e18d8eb60c7a3c25ba920e240890a5bc96ee0619cc5075c05a074c31e5c041cb40d81d205741bf016832205441bb058809906dc05a04741ab016811e082416f40b8f6e05b41a301c80f2013418b0629cc62f1891e0ee850a0208139003c05a003412706f8125067c1be3cc419b06f8a25065c1be06e403f088803d064c21a00f412b04a803d048c12200f410b042803d062ca0200f418727a803d05dca1600f40ff03f803d05cc1a200f40f303c803d058c19200f407f2e1807d057c0e605c415b0398235052c0e615e414303984b504fc852204413b214881d00ec8c600e413722e803904cc89a00e412f227803904ac9fa00e41232788039045c88600e410b0428039044cb1a00e40b32118039019cb2a00e400f003806602c832205740b302c833e0e190360e8a65204480ed019c1be01940f7212a55502cc31e003c0b2003833a06740b3039829a5d280b25d98b8e03d40b302c8fbe58da65103dc0b29b096fa06780f6a2c82f103dc46a39c824a10d40b35e080f63fe80028e780b103dc19e0cc833a07240ef039868903ac03206b80020d48362007823e039a6c204080ea5bd85861b380ee16b914e49f82fe003862e979968103bc1020ad802a03980320d48e723a282fe5d8a282243865606240eb00f833206b40d300ea23e00f408b0398299021c0e60bf405f39c846900ac02603983520218a32558a2be0229116271841600a8ea6908847a14ca6c23e2847603e884232a805e1338099017c416271884232a812a3a985329088f8a017835203a80d22c680ee0508116016812e03d8819045ddea02640fb039828503bc8520398ad62b48ba60d081b6a5a8a267069b5e1f981be5139b9d00ac08a558a2be04c80e60bf809e0d488da03b8b5e2d88b6600a40ef039863e1e38649025c1522c48f6a73b408b55880968af808a44583520398cfa3a78285025c08a1198086318a2be558835200980e6445a4ea3458cfa05c857a03b80fa16c809503ec086445a4ea8af8d1631895620d480e633e81720d185c22368b1a28c88a2048822a013813e1fe409704581cd022d562318835200980e6025817204c816e2d89562236a2be2c68a320d4911611283aa32883ae329808a396409704c835231895628af8b1a03e802602585fe0d480e615e82fe18f85b20738a0e00f836e0e440970098086558a2be2368f960d48b1a03e80e60bf834602580e62c683520d388c60f4884608c804e0ae93f204f80ef03b80b7085803d025c0e60bf956202188da0d4a2be2c680fa220a2fe08a813602d80960134137009809903ec0e63a9847a3d5409704d813e00ac16e0d193f1009d982222889e01e80e61b1857a04ea69600880263eaa2223a985a692d800200a80960db80f9025e4b60008b1a29081e2025810a0df80fb0759fb61649f0d025e4b60c5402b3eaa4b6039857a00885a63a98b1a29081da027810a0788315009c0260258b1a8cf802200a409700880e6025863e0e6a2fe1e38271025cb1a8cf802229080e612d857a027832e025810a03e8f960e6824208a814a01340270098185052e236052412f8cf805a396402703984b62c6857a056812e042837e88f80020099fb60758596856402700880e688f82fe00981cd04bc022039863e2c68a420e6812d04ec07a03995628af84aa07c80fa04e415b3a986b904ec3520694133888801d04bcf2206940e70bd80e603140b35df9006067406700f815a0c6819d00dd0e68bd8fd63f48d9a2aa8a9e0be896647e400b2768039000cffa00280369b0800201986d600280b2116943a07e901e51140b3019800202c86d60d740b301980021b480b1047c31e0e5411b04b8131039cd5609840d7434803902cc0b26879a0d02cd0064079a11015c09a00881aa015404701180328a040ab00880570898315011c10203584b60318d560bf8056019805a008804605e809a02a80b206481a6039823607381da1a981dd)) (q (ReplayFast.packedGroup 6 0xf404f18d8001012c33a00040431b3800100dc62200040331c48001009c10e000401b002811d004c31e000400b0cc800300280ba000400b000a26200480be004805a051400300780020068ba6011800a0b581060408b72008832a0038172026400f03c80721fe400b00082ee006801202b93520094003000805a070400300f800a000801a004805a02b814e2e2812a2e48f6e486920e93681568b380e6004814e060a1e206f8e72044a33237c800d002c0122ec800a0168025002c00a3fea65200680320ec81c100ccffa035803203880360ec815500dc03e045813201782cd00cc1862f3400b00f83b2070800a2c583ba010805e06d400b00f801a070830e11a9036012814239c800a05a81b6010401b00683b20068bb20048026983a14e4ef822e0ee84de01a802204f402702480c1006c01201680ae0068322053401b01681c601680ae006805600f80de01680ae04a80022e28b92486920e0088f6e2ea801a06fa20a32b806e031809e04082d6011802600c8b7215d87f9009cde22ea8f6e0658046042809a02a80320ed401b0068322029401b004801a0ac837a0a5401b00f800204d805a06b81c20cd801a01e80760c380120538f0e3788dea936808a055401b00f813600081ae2e28b92484a402004814e234876602d81ce01140173fe80ea000401300f8fbe2e680160068092009805a040803a00780420a88f6a08f8a362e381ea00481c20b1872a0f9a816475818a00d401300f8fbe0068092005802601680422e38a3604082a200e8f6a07a80123ad829606683e5010c03e09d8012055402700f8fbe00680920058026033a0ea09e402700f8fbe006809204a8016996a6464858ce60168102007815a0c8823e39ca67a055401b00f80160b8a262000805a00e8f6a0208202006804e1ca80423b481ae2be824a04aa64601f98a248487f201981e20a583be09c801e01c8026032401b8988062005827a016803a06b824a097801e00680b201c802600f8002075828e02391d6a05812d023c2a643982fa0598099018c03e898805a005803a3da800204a8b0699183224848156092a2f607898a23f5829636682d60098061020c30a0c8830d015c32206040270cd8095005c0a2005a2620cd831a01681ad005c01602880220b882d6007814218e8026731a65201d8faa020402700f8fbe024812600992a6057805606c80f5005c0a200882e2005a6a6016803a007823e18e80da3ef8092731a7f21358e723ac831a070837202381de064800a0a540a300882e2007863a02880f201140a30b8802200781ba18e403f016811a00f80a204e80fe05f83a208b8122137809903fc03e02880d2898815200e805a0798179028c0a20ec803e03f40a3028803f016833a0c7816200fa26205d403f0c7833a058810e18d8332034803a045803e063c46a4ef822e39c897236681a900fc18e00f81a33da81d904fc122026412f01980c9048c59a00780460ae82b606840ff0cd813d028c31a05e40838cca7f20208111018c122018406f028804603f80f20d6806d028c0a232b812d03ae39e024408b04485a68cc403f1c4803e063408702280e9020c08a020808501ec086022807901ac0860228069015c056021411b0228119024c09202141eb4708085079c5d202141e31478085077c38e02140c302280c1076c382021403f022803d075c48a02141d32568085073d08e02141cb3d7808506fcb3602141b73c7808506ae42a021419f2408085066c3a60214197022994d064cda6021418f022975105fc08a0c1417b022830105dc08a5d341630229745054c08a0ba413f02282e504ec08a0b6413725f808504cc9a2021412b26a8085049c9b202141173308085009c026021410f4068085037c05a036c33602b40b704d804502bc1ae029c08a00082e603680cd025c31a06b408f1988095020cdfa067407b37ea74101acdfa049405737e8129014c6621e9404f1988349010c6620da403f198836500ee6c2023402f198912500ac662150402737e81cd005c08a009400f02b803a139800e46c84f2011802a111807a010802e02c400f31480ae00e84e646c84f211b800e058801e020863a2cba6a204e803d003c05a02b803a139846e13c91b201d800e015811605480763148a6e2578196005804d003c02a01680ae00e872202384e611b84f201d8c5201a813e9a8813a014854e0208ada323800e73d84928e68ff626f80de19981fe10aa0c901ac07602b803a13c91b2015dcc606381a600b80a6015405304f813a8e58016065403b00e80b6314807a013c08a208403b02d807a00a805201d8c52008802e013808a9a5806a00e804502dc02a031807613180b502bc02a01d80ae01e80c612f80b502bc35601d802a03184be04c850202b80b704380b504cc02a0148356011839e18e80b104bc17a05d407701d812e00a813205e80c504cc02a01d812e04c8177111804501dc01e0208c5201d416b0578de603b40b3054801d00ec0b20f7839e00e402f) (ReplayFast.packedGroup 3 0x4efa652061976a00f975d000c006002a2625e18006898803a0038022059975e017a3ce0004007016801200e804a001977a002802a5d580024ac91ca011805d00ac00a008c1720034007002803a008902e00140230088c062ff8be600e805a3db804a19a8042004809e00a82065b4402300b803a3db8022050814a03e85b239b8faa001c042001402f0148ee200e805a007802e05b804a004977600d80c60f8800d00dc03602140530148039011c166003c1022d98b720b581060078022011800e0264067008812100fc75200f4063118803d017c1d200f40030728001015c19e))) (ReplayFast.packedGroup 2 0x5a0008016001800e006800a061400f001800e0008ffa0048026744938603b8d9a5d780621e2400f001800a0344003004800600280d2007823e00e80020138116015818e003938e5db81a601981b9003c0320684003001800a898801e08f80d20009036)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z149:=zu 3 0 [2,11,19] (by decide)
  have Z150:=zu 3 0 [2,11,35] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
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
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z519:=zu 10 0 [11,14,42] (by decide)
  have Z521:=zu 10 0 [11,2,42] (by decide)
  have Z522:=zu 10 0 [11,26,42] (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z570:=zu 11 0 [10,15,3] (by decide)
  have Z571:=zu 11 0 [10,15,27] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z900:=zu 17 0 [21,25,1] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1050:=zu 20 0 [21,28,4] (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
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
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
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
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1331:=zl 25 0 [24,27,17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1480:=zu 28 0 [30,20,12] (by decide)
  have Z1483:=zu 28 0 [24,20,12] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1555:=zu 29 1 [28,13,61] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1561:=zu 29 1 [31,13,61] (by decide)
  have Z1565:=zu 29 1 [21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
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
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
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
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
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
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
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
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2172:=zu 41 0 [45,33,57] (by decide)
  have Z2173:=zu 41 0 [45,33,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2246:=zu 43 0 [42,41,11] (by decide)
  have Z2249:=zu 43 0 [42,47,11] (by decide)
  have Z2251:=zu 43 0 [42,35,11] (by decide)
  have Z2252:=zu 43 0 [42,59,11] (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2636:=zu 51 0 [50,59,35] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2642:=zu 51 0 [49,59,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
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
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2705:=zl 52 0 [53,54,60,36,20] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2792:=zu 54 0 [55,50,62] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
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
  have Z2840:=m.sepC 55 (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2950:=zu 57 0 [56,59,25] (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2961:=zu 57 0 [59,49,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2966:=zu 57 0 [49,41,25] (by decide)
  have Z2967:=zl 57 0 [56,59,61,49,41] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3053:=zu 59 0 [58,57,63] (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3185:=zu 61 1 [60,63,57] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3188:=zu 61 1 [60,63,29] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3191:=zu 61 1 [60,57,29] (by decide)
  have Z3193:=zu 61 1 [60,53,29] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3197:=zu 61 1 [63,57,29] (by decide)
  have Z3199:=zu 61 1 [63,53,29] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3216:=zu 62 0 [63,58,54] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3229:=zu 62 0 [58,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  intro h12 h16 h26 h70 h76 h78 h87 h88 h90 h118 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u109 (R u78 (zu 45 1 [44,61,13] (by decide)) 78) 109) 126)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u54 := (R u118 (m.sepC 53 (by decide)) 118)
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s34621 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zu 63 0 [62,59,47] (by decide)),(zp false [18,24,57] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z1006,(zp true [26,38] [32] 0 1 (by decide)),Z1006,Z1006⟩,⟨Z1768,(zp true [19,35,41] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk113.1.1.2.1.2.1,(zp false [17,51] [46] 0 1 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z180,(zb 17 2 (by decide)),(zp false [24,29,54] [] 0 0 (by decide)),Z180⟩,⟨Z1215,(zp true [47,62] [32] 0 1 (by decide)),Z1215,Z1215⟩,⟨Z1965,(zp true [21,47,59] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨Z2667,(zp false [3,18,39] [] 0 0 (by decide)),Z2667,Z2667⟩⟩,⟨⟨(R u16 Z371 16),(zb 44 0 (by decide)),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u26 Z1414 26),(zp true [7,31,59] [] 0 0 (by decide)),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2090,(zp true [28,41,59] [] 0 0 (by decide)),Z2090,Z2090⟩,⟨Z2847,(R (zp false [5,20,63] [] 0 0 (by decide)) u70 70),Z2847,Z2847⟩⟩,⟨⟨Z767,(zp true [7,31] [32] 0 1 (by decide)),Z767,Z767⟩,⟨(R u126 (R u78 Z1565 78) 126),(zp true [14,28,62] [] 0 0 (by decide)),(R u126 (R u78 Z1565 78) 126),(R u126 (R u78 Z1565 78) 126)⟩,⟨bk43.2.1.2.2.2.2,(zp true [37,55,59] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3067,(zp false [9,27,30] [] 0 0 (by decide)),Z3067,Z3067⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zu 63 1 [62,59,31] (by decide)),(R (zp false [20,23,39] [] 0 0 (by decide)) u88 88),bk65.1.1.2.2.1.2⟩,⟨(R Z1037 u88 88),(zp true [28,55] [32] 0 1 (by decide)),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨bk107.1.1.2.2.1.2,(zp true [19,55,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.2.2.1.2.1,(zp false [20,54] [40] 1 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 23 2 (by decide)),(zp false [27,30,57] [] 0 0 (by decide)),bk65.2.1.2.2.2.2⟩,⟨(R Z1302 u90 90),(zp true [7,14,59] [] 0 0 (by decide)),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2022,(zp true [26,31,55] [] 0 0 (by decide)),Z2022,Z2022⟩,⟨bk49.2.1.2.2.1,(zp false [3,27,57] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨(R u12 Z463 12),(zb 51 2 (by decide)),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1446,(zp true [7,41,47] [] 0 0 (by decide)),Z1446,Z1446⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [31,37,41] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u118 Z2877 118),(R (zp false [5,29,30] [] 0 0 (by decide)) u70 70),(R u118 Z2877 118),(R u118 Z2877 118)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [14,19] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1604,(zp true [14,37,41] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk45.1.2.2.1.2.2,(zp true [41,59,62] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3096,(zp false [17,18,63] [] 0 0 (by decide)),Z3096,Z3096⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(m.conC 0 (by decide)),(R (zp false [23,24,27] [] 0 0 (by decide)) u88 88),bk65.1.2.2.2.1.1⟩,⟨Z1097,(zp true [31,55] [32] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1864,(zp true [21,28,55] [] 0 0 (by decide)),Z1864,Z1864⟩,⟨bk49.2.1.1.1.1,(zp false [29,63] [46] 0 1 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨Z328,(zb 31 0 (by decide)),(zp false [29,39,51] [] 0 0 (by decide)),Z328⟩,⟨(R u26 Z1320 26),(zp true [7,21,35] [] 0 0 (by decide)),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2053,(zp true [26,41,55] [] 0 0 (by decide)),Z2053,Z2053⟩,⟨(R u118 Z2776 118),(zp false [3,39,63] [] 0 0 (by decide)),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R Z559 u76 76),(zb 59 2 (by decide)),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1487,(zp true [14,19,47] [] 0 0 (by decide)),Z1487,Z1487⟩,⟨(R Z2204 u110 110),(zp true [31,47,62] [] 0 0 (by decide)),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2960,(R (zp false [6,23,39] [] 0 0 (by decide)) u88 88),Z2960,Z2960⟩⟩,⟨⟨(R Z933 u90 90),(zp true [14,55] [32] 0 1 (by decide)),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1630,(zp true [14,55,62] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨(R (R u109 Z2328 109) u110 110),(R (zp false [5,20] [46] 0 1 (by decide)) u70 70),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [17,23,63] [] 0 0 (by decide)) u88 88),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 6 0 (by decide)),(R (zp false [23,29,57] [] 0 0 (by decide)) u88 88),bk65.2.1.1.1.2.1⟩,⟨(R u87 Z1187 87),(zp true [38,47] [32] 0 1 (by decide)),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1887,(zp true [21,35,62] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨Z2645,(zp false [3,6,29] [] 0 0 (by decide)),Z2645,Z2645⟩⟩,⟨⟨Z354,(zb 38 1 (by decide)),Z354,Z354⟩,⟨Z1385,(zp true [7,26,59] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨Z2069,(zp true [28,31,62] [] 0 0 (by decide)),Z2069,Z2069⟩,⟨Z2815,(R (R (zp false [5,17,23] [] 0 0 (by decide)) u70 70) u88 88),Z2815,Z2815⟩⟩,⟨⟨bk109.1.1.1.2.1,(zb 63 5 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1517,(zp true [14,26,31] [] 0 0 (by decide)),Z1517,Z1517⟩,⟨bk107.1.2.2.2.1.1,(zp true [35,47,55] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk43.2.2.2.2.2.1,(zp false [9,20,24] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z990,(zp true [21,28] [16] 0 0 (by decide)),Z990,Z990⟩,⟨Z1664,(zp true [19,26,59] [] 0 0 (by decide)),Z1664,Z1664⟩,⟨(R Z2482 u110 110),(zp false [9,17] [46] 0 1 (by decide)),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3216,(zp false [17,29,39] [] 0 0 (by decide)),Z3216,Z3216⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zu 63 0 [62,47,31] (by decide)),(zp false [18,27,63] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z1014,(zp true [26,55] [32] 0 1 (by decide)),Z1014,Z1014⟩,⟨Z1778,(zp true [19,37,47] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk113.1.1.2.2.2.1,(zp false [18,20] [40] 1 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨(R Z189 u76 76),(zb 18 1 (by decide)),(zp false [24,51,57] [] 0 0 (by decide)),(R Z189 u76 76)⟩,⟨Z1220,(zp true [59,62] [32] 0 1 (by decide)),Z1220,Z1220⟩,⟨(R u118 Z1972 118),(zp true [21,59,62] [] 0 0 (by decide)),(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨Z2672,(zp false [3,20,39] [] 0 0 (by decide)),Z2672,Z2672⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(zb 47 0 (by decide)),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1420,(zp true [7,35,41] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨Z2094,(zp true [28,47,62] [] 0 0 (by decide)),Z2094,Z2094⟩,⟨Z2857,(R (R (zp false [5,23,30] [] 0 0 (by decide)) u70 70) u88 88),Z2857,Z2857⟩⟩,⟨⟨(R Z775 u80 80),(zp true [7,37] [32] 0 1 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1576,(zp true [14,31,41] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨(R u43 (R u12 Z2252 12) 43),(zp true [38,41,59] [] 0 0 (by decide)),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z3075,(zp false [9,29,30] [] 0 0 (by decide)),Z3075,Z3075⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R u126 (zu 63 1 [61,59,55] (by decide)) 126),(zp false [20,24,29] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨Z1042,(zp true [31,35] [32] 0 1 (by decide)),Z1042,Z1042⟩,⟨Z1837,(zp true [21,26,35] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨(R u118 bk113.1.2.2.2.1 118),(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),(R u118 bk113.1.2.2.2.1 118),(R u118 bk113.1.2.2.2.1 118)⟩⟩,⟨⟨(R Z269 u14 14),(zb 25 4 (by decide)),(zp false [27,39,63] [] 0 0 (by decide)),(R Z269 u14 14)⟩,⟨(R u26 Z1308 26),(zp true [7,19,31] [] 0 0 (by decide)),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2032,(zp true [26,35,55] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨(R u118 bk113.2.2.1.1.2.1 118),(zp false [3,29,39] [] 0 0 (by decide)),(R u118 bk113.2.2.1.1.2.1 118),(R u118 bk113.2.2.1.1.2.1 118)⟩⟩,⟨⟨(R u78 Z503 78),(zb 54 0 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R Z1462 u76 76) u90 90),(zp true [7,47,55] [] 0 0 (by decide)),(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,⟨Z2155,(zp true [31,37,62] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨Z2893,(R (zp false [5,29,54] [] 0 0 (by decide)) u70 70),Z2893,Z2893⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [14,26] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1608,(zp true [14,37,62] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨bk45.1.2.1.2.2.1,(zp true [55,59,62] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3101,(zp false [17,20,29] [] 0 0 (by decide)),Z3101,Z3101⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(m.conC 9 (by decide)),(R (zp false [23,27,29] [] 0 0 (by decide)) u88 88),bk1.2.1.2.1.1⟩,⟨Z1103,(zp true [31,62] [16] 1 0 (by decide)),Z1103,Z1103⟩,⟨Z1870,(zp true [21,31,38] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨bk113.2.1.2.1.1,(zp false [51,63] [40] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R u87 Z332 87),(m.conC 11 (by decide)),(zp false [29,51,57] [] 0 0 (by decide)),(R u87 Z332 87)⟩,⟨(R u26 Z1324 26),(zp true [7,21,47] [] 0 0 (by decide)),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2057,(zp true [26,47,59] [] 0 0 (by decide)),Z2057,Z2057⟩,⟨(R u126 (R u118 Z2780 118) 126),(R (zp false [5,6,29] [] 0 0 (by decide)) u70 70),(R u126 (R u118 Z2780 118) 126),(R u126 (R u118 Z2780 118) 126)⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),(zb 59 5 (by decide)),(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨Z1492,(zp true [14,21,26] [] 0 0 (by decide)),Z1492,Z1492⟩,⟨bk43.2.1.1.1.1,(zp true [35,37,38] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R Z2967 u62 62),(zp false [6,29,63] [] 0 0 (by decide)),(R Z2967 u62 62),(R Z2967 u62 62)⟩⟩,⟨⟨(R Z958 u23 23),(zp true [14,62] [32] 0 1 (by decide)),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u16 Z1635 16),(zp true [19,21,31] [] 0 0 (by decide)),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [5,24] [46] 0 1 (by decide)) u70 70),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨(R u126 Z3185 126),(zp false [17,24,54] [] 0 0 (by decide)),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),(zb 11 1 (by decide)),(R (zp false [23,39,51] [] 0 0 (by decide)) u88 88),(R u12 Z149 12)⟩,⟨(R u87 Z1191 87),(zp true [38,59] [32] 0 1 (by decide)),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨bk45.1.1.2.2.1,(zp true [21,37,55] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2649,(zp false [3,9,39] [] 0 0 (by decide)),Z2649,Z2649⟩⟩,⟨⟨(R u16 Z358 16),(zb 39 4 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1390,(zp true [7,28,37] [] 0 0 (by decide)),Z1390,Z1390⟩,⟨Z2077,(zp true [28,35,55] [] 0 0 (by decide)),Z2077,Z2077⟩,⟨Z2821,(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),Z2821,Z2821⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [7,14] [32] 0 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1521,(zp true [14,26,47] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk107.2.1.1.1.2.2,(zp true [35,55,62] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨bk107.2.2.2.1.2.1,(zp false [9,20,63] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z994,(zp true [21,47] [16] 0 0 (by decide)),Z994,Z994⟩,⟨(R (R Z1676 u80 80) u88 88),(zp true [19,28,59] [] 0 0 (by decide)),(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,⟨(R Z2486 u80 80),(zp false [9,27] [46] 0 1 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3234,(zp false [17,29,63] [] 0 0 (by decide)),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zu 63 0 [55,47,31] (by decide)),(zp false [18,29,51] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z1023,(zp true [28,31] [32] 0 1 (by decide)),Z1023,Z1023⟩,⟨Z1782,(zp true [19,41,47] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨(R u113 Z2521 113),(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z193 u76 76),(zb 19 3 (by decide)),(zp false [27,29,33] [] 0 0 (by decide)),(R Z193 u76 76)⟩,⟨(R Z1225 u23 23),(zp true [7,14,28] [] 0 0 (by decide)),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨Z1996,(zp true [26,28,47] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨Z2676,(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),Z2676,Z2676⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),(zb 47 4 (by decide)),(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨(R u26 (R u12 Z1425 12) 26),(zp true [7,37,41] [] 0 0 (by decide)),(R u26 (R u12 Z1425 12) 26),(R u26 (R u12 Z1425 12) 26)⟩,⟨Z2098,(zp true [31,35,37] [] 0 0 (by decide)),Z2098,Z2098⟩,⟨(R Z2861 u54 54),(R (R (zp false [5,23,63] [] 0 0 (by decide)) u70 70) u88 88),(R Z2861 u54 54),(R Z2861 u54 54)⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),(zp true [7,47] [32] 0 1 (by decide)),(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨Z1584,(zp true [14,31,62] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk107.2.1.2.2.2.1,(zp true [38,55,59] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3080,(zp false [9,30,51] [] 0 0 (by decide)),Z3080,Z3080⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R u126 (zu 63 1 [61,55,31] (by decide)) 126),(zp false [20,27,57] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨(R Z1064 u23 23),(zp true [31,41] [16] 1 0 (by decide)),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1849,(zp true [21,26,47] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨bk113.1.2.1.2.1,(R (zp false [23,63] [46] 0 1 (by decide)) u88 88),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R Z273 u14 14),(zb 26 2 (by decide)),(zp false [29,30,39] [] 0 0 (by decide)),(R Z273 u14 14)⟩,⟨(R u26 Z1312 26),(zp true [7,19,41] [] 0 0 (by decide)),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2044,(zp true [26,37,55] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨bk113.2.1.2.2.2.1,(zp false [3,30,39] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),(zb 55 3 (by decide)),(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨Z1466,(zp true [7,55,62] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨Z2176,(zp true [31,38,59] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [5,33,63] [] 0 0 (by decide)) u70 70),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z883,(zp true [14,35] [16] 1 0 (by decide)),Z883,Z883⟩,⟨(R u87 Z1615 87),(zp true [14,41,47] [] 0 0 (by decide)),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨bk109.2.1.1.2.2.2,(zp false [3,39] [40] 1 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3105,(zp false [17,20,63] [] 0 0 (by decide)),Z3105,Z3105⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 3 1 (by decide)),(R (zp false [23,27,51] [] 0 0 (by decide)) u88 88),bk1.2.1.1.1.2.2⟩,⟨Z1112,(zp true [35,55] [32] 0 1 (by decide)),Z1112,Z1112⟩,⟨Z1877,(zp true [21,31,59] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨bk113.2.1.1.2.2.2,(R (R (zp false [3,5,23] [] 0 0 (by decide)) u70 70) u88 88),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R u87 Z336 87),(zb 34 4 (by decide)),(zp false [30,33,39] [] 0 0 (by decide)),(R u87 Z336 87)⟩,⟨(R u26 Z1328 26),(zp true [7,26,28] [] 0 0 (by decide)),(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨Z2061,(zp true [26,59,62] [] 0 0 (by decide)),Z2061,Z2061⟩,⟨Z2792,(R (R (zp false [5,9,23] [] 0 0 (by decide)) u70 70) u88 88),Z2792,Z2792⟩⟩,⟨⟨Z618,(zb 62 0 (by decide)),Z618,Z618⟩,⟨Z1500,(zp true [14,21,37] [] 0 0 (by decide)),Z1500,Z1500⟩,⟨bk43.1.2.1.2.2.2,(zp true [35,37,59] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R u126 Z2983 126),(zp false [9,17,24] [] 0 0 (by decide)),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u87 Z969 87),(zp true [19,38] [32] 0 1 (by decide)),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u16 Z1641 16),(zp true [19,21,41] [] 0 0 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [5,30] [46] 0 1 (by decide)) u70 70),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨(R u126 Z3191 126),(zp false [17,27,30] [] 0 0 (by decide)),(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(zb 11 5 (by decide)),(zp false [24,27,30] [] 0 0 (by decide)),(R u12 Z159 12)⟩,⟨(R (R u87 Z1195 87) u88 88),(zp true [41,55] [32] 0 0 (by decide)),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨bk109.1.1.2.1.1,(zp true [21,38,47] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2653,(zp false [3,17,27] [] 0 0 (by decide)),Z2653,Z2653⟩⟩,⟨⟨Z363,(zb 41 4 (by decide)),Z363,Z363⟩,⟨Z1394,(zp true [7,28,59] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨Z2082,(zp true [28,37,59] [] 0 0 (by decide)),Z2082,Z2082⟩,⟨(R u87 Z2828 87),(R (zp false [5,17,63] [] 0 0 (by decide)) u70 70),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110),(zp true [7,21] [32] 0 0 (by decide)),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110)⟩,⟨Z1547,(zp true [14,28,31] [] 0 0 (by decide)),Z1547,Z1547⟩,⟨bk107.2.1.1.2.1.2,(zp true [37,38,55] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [9,23,30] [] 0 0 (by decide)) u88 88),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z998,(zp true [21,55] [16] 1 0 (by decide)),Z998,Z998⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [19,31,38] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨(R u49 Z2505 49),(zp false [17,20] [46] 0 1 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3246,(zp false [17,39,51] [] 0 0 (by decide)),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R u126 (zu 63 1 [62,61,55] (by decide)) 126),(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),bk65.1.1.1.2.2.2⟩,⟨Z1030,(zp true [28,38] [32] 0 1 (by decide)),Z1030,Z1030⟩,⟨bk43.1.1.2.2.1.1,(zp true [19,47,55] [] 0 0 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk49.1.2.1.2.1,(zp false [20,30] [40] 1 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 20 4 (by decide)),(zp false [27,29,57] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨(R u26 Z1255 26),(zp true [7,14,38] [] 0 0 (by decide)),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2017,(zp true [26,31,35] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨Z2680,(zp false [3,27,29] [] 0 0 (by decide)),Z2680,Z2680⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 48 2 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u26 (R u12 Z1429 12) 26),(zp true [7,37,62] [] 0 0 (by decide)),(R u26 (R u12 Z1429 12) 26),(R u26 (R u12 Z1429 12) 26)⟩,⟨Z2102,(zp true [31,35,55] [] 0 0 (by decide)),Z2102,Z2102⟩,⟨(R u118 Z2867 118),(R (zp false [5,24,63] [] 0 0 (by decide)) u70 70),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),(zp true [7,59] [32] 0 0 (by decide)),(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨Z1599,(zp true [14,35,47] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨bk45.1.2.2.2.2.2,(zp true [41,47,59] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z3092,(zp false [17,18,27] [] 0 0 (by decide)),Z3092,Z3092⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zu 63 1 [59,47,31] (by decide)),(zp false [20,29,51] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨(R u87 Z1082 87),(zp true [31,47] [32] 0 0 (by decide)),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1858,(zp true [21,28,31] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨bk49.2.1.2.1.1,(zp false [27,63] [46] 0 1 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩⟩,⟨⟨Z318,(zb 28 1 (by decide)),(zp false [29,33,39] [] 0 0 (by decide)),Z318⟩,⟨(R u26 Z1316 26),(zp true [7,19,62] [] 0 0 (by decide)),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2049,(zp true [26,38,55] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨(R u126 (R u118 Z2771 118) 126),(zp false [3,33,63] [] 0 0 (by decide)),(R u126 (R u118 Z2771 118) 126),(R u126 (R u118 Z2771 118) 126)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zb 57 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1475,(zp true [14,19,31] [] 0 0 (by decide)),Z1475,Z1475⟩,⟨Z2197,(zp true [31,41,59] [] 0 0 (by decide)),Z2197,Z2197⟩,⟨Z2946,(zp false [6,18,29] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z921,(zp true [14,41] [32] 0 1 (by decide)),Z921,Z921⟩,⟨Z1621,(zp true [14,47,55] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [5,9] [46] 0 1 (by decide)) u70 70),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 5 0 (by decide)),(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),bk65.2.1.2.1.2.1⟩,⟨(R u118 Z1139 118),(zp true [37,55] [32] 0 1 (by decide)),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1882,(zp true [21,35,41] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨Z2633,(R (zp false [3,5,33] [] 0 0 (by decide)) u70 70),Z2633,Z2633⟩⟩,⟨⟨(R u87 Z345 87),(zb 35 3 (by decide)),(zp false [33,51,63] [] 0 0 (by decide)),(R u87 Z345 87)⟩,⟨Z1360,(zp true [7,26,38] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨Z2065,(zp true [28,31,41] [] 0 0 (by decide)),Z2065,Z2065⟩,⟨(R Z2810 u23 23),(R (zp false [5,9,33] [] 0 0 (by decide)) u70 70),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zb 62 3 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1513,(zp true [14,21,55] [] 0 0 (by decide)),Z1513,Z1513⟩,⟨bk107.1.2.2.2.2.1,(zp true [35,38,59] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z2999,(zp false [9,17,63] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R u87 Z979 87),(zp true [19,59] [16] 1 0 (by decide)),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u16 Z1645 16),(zp true [19,21,62] [] 0 0 (by decide)),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨Z2435,(R (zp false [5,63] [46] 0 1 (by decide)) u70 70),Z2435,Z2435⟩,⟨(R u126 (R u118 Z3199 118) 126),(zp false [17,27,57] [] 0 0 (by decide)),(R u126 (R u118 Z3199 118) 126),(R u126 (R u118 Z3199 118) 126)⟩⟩⟩,⟨⟨⟨Z173,(zb 14 4 (by decide)),(zp false [24,27,57] [] 0 0 (by decide)),Z173⟩,⟨(R (R u87 Z1199 87) u88 88),(zp true [47,55] [32] 0 1 (by decide)),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z1943,(zp true [21,41,55] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨Z2662,(zp false [3,17,63] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨(R u16 Z367 16),(zb 42 2 (by decide)),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1410,(zp true [7,31,38] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨Z2086,(zp true [28,38,55] [] 0 0 (by decide)),Z2086,Z2086⟩,⟨(R u87 Z2833 87),(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u16 Z729 16),(zp true [7,28] [32] 0 0 (by decide)),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u126 (R u78 Z1555 78) 126),(zp true [14,28,41] [] 0 0 (by decide)),(R u126 (R u78 Z1555 78) 126),(R u126 (R u78 Z1555 78) 126)⟩,⟨bk43.2.1.2.1.2.1,(zp true [37,41,62] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3053,(zp false [9,24,27] [] 0 0 (by decide)),Z3053,Z3053⟩⟩,⟨⟨Z1002,(zp true [26,28] [32] 0 1 (by decide)),Z1002,Z1002⟩,⟨Z1731,(zp true [19,31,59] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.1.1.1.1.2.2,(zp false [17,24] [46] 0 1 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3262,(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),Z3262,Z3262⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zu 63 0 [62,59,31] (by decide)),(zp false [18,27,29] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z1007,(zp true [26,47] [16] 1 0 (by decide)),Z1007,Z1007⟩,⟨Z1771,(zp true [19,35,47] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨bk113.1.1.2.1.1,(zp false [17,57] [40] 1 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z183,(zb 17 4 (by decide)),(zp false [24,29,57] [] 0 0 (by decide)),Z183⟩,⟨Z1216,(zp true [55,59] [32] 0 1 (by decide)),Z1216,Z1216⟩,⟨(R Z1966 u54 54),(zp true [21,47,62] [] 0 0 (by decide)),(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨Z2669,(zp false [3,18,51] [] 0 0 (by decide)),Z2669,Z2669⟩⟩,⟨⟨Z372,(zb 44 1 (by decide)),Z372,Z372⟩,⟨(R u26 (R u12 Z1416 12) 26),(zp true [7,31,62] [] 0 0 (by decide)),(R u26 (R u12 Z1416 12) 26),(R u26 (R u12 Z1416 12) 26)⟩,⟨Z2091,(zp true [28,41,62] [] 0 0 (by decide)),Z2091,Z2091⟩,⟨Z2848,(R (R (zp false [5,23,24] [] 0 0 (by decide)) u70 70) u88 88),Z2848,Z2848⟩⟩,⟨⟨(R Z772 u80 80),(zp true [7,35] [32] 0 0 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1572,(zp true [14,31,35] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨(R u43 (R u12 Z2249 12) 43),(zp true [37,55,62] [] 0 0 (by decide)),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z3070,(zp false [9,27,51] [] 0 0 (by decide)),Z3070,Z3070⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zu 63 1 [62,55,47] (by decide)),(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),bk65.1.1.2.2.2.2⟩,⟨(R Z1038 u88 88),(zp true [28,59] [16] 1 0 (by decide)),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨bk107.1.1.2.2.1.1,(zp true [19,59,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.2.1.2.2.2,(zp false [20,57] [40] 1 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 23 4 (by decide)),(zp false [27,30,63] [] 0 0 (by decide)),bk65.2.2.1.1.1⟩,⟨(R Z1304 u90 90),(zp true [7,14,62] [] 0 0 (by decide)),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2025,(zp true [26,31,59] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨(R Z2705 u54 54),(zp false [3,27,63] [] 0 0 (by decide)),(R Z2705 u54 54),(R Z2705 u54 54)⟩⟩,⟨⟨(R u12 Z474 12),(zb 51 4 (by decide)),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1448,(zp true [7,41,55] [] 0 0 (by decide)),Z1448,Z1448⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp true [31,37,47] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u118 Z2878 118),(R (zp false [5,29,33] [] 0 0 (by decide)) u70 70),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [14,21] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1605,(zp true [14,37,47] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨bk45.1.2.2.1.1,(zp true [47,55,59] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3098,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),Z3098,Z3098⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(m.conC 1 (by decide)),(R (zp false [23,24,29] [] 0 0 (by decide)) u88 88),bk65.1.2.1.1.2.1⟩,⟨Z1098,(zp true [31,55] [32] 0 1 (by decide)),Z1098,Z1098⟩,⟨Z1866,(zp true [21,28,62] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨bk113.2.1.2.1.2.2,(zp false [30,51] [40] 1 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R u87 Z329 87),(zb 31 1 (by decide)),(zp false [29,39,54] [] 0 0 (by decide)),(R u87 Z329 87)⟩,⟨(R u26 Z1321 26),(zp true [7,21,37] [] 0 0 (by decide)),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2054,(zp true [26,41,59] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨(R u126 (R u118 Z2777 118) 126),(zp false [3,51,54] [] 0 0 (by decide)),(R u126 (R u118 Z2777 118) 126),(R u126 (R u118 Z2777 118) 126)⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),(m.conC 8 (by decide)),(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,⟨Z1488,(zp true [14,19,55] [] 0 0 (by decide)),Z1488,Z1488⟩,⟨Z2205,(zp true [31,55,59] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨(R u26 Z2961 26),(zp false [6,29,33] [] 0 0 (by decide)),(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨(R Z934 u90 90),(zp true [14,59] [16] 1 0 (by decide)),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u16 Z1631 16),(zp true [14,59,62] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk45.2.2.1.1.2.1,(R (R (zp false [5,23] [40] 1 0 (by decide)) u70 70) u88 88),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨bk109.2.2.2.2.1,(zp false [17,24,27] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 6 4 (by decide)),(R (zp false [23,29,63] [] 0 0 (by decide)) u88 88),bk65.2.1.1.1.2.2⟩,⟨(R u87 Z1188 87),(zp true [38,55] [32] 0 1 (by decide)),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1888,(zp true [21,37,38] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨Z2646,(zp false [3,6,39] [] 0 0 (by decide)),Z2646,Z2646⟩⟩,⟨⟨(R u16 Z355 16),(zb 38 2 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1387,(zp true [7,26,62] [] 0 0 (by decide)),Z1387,Z1387⟩,⟨Z2074,(zp true [28,35,38] [] 0 0 (by decide)),Z2074,Z2074⟩,⟨(R u87 Z2817 87),(R (zp false [5,17,24] [] 0 0 (by decide)) u70 70),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7] [16,32] 1 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1518,(zp true [14,26,35] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk107.1.2.2.1.2.1,(zp true [35,47,59] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk107.2.2.2.2.1.1,(zp false [9,20,27] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z991,(zp true [21,28] [32] 0 0 (by decide)),Z991,Z991⟩,⟨(R (R Z1672 u80 80) u88 88),(zp true [19,28,31] [] 0 0 (by decide)),(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,⟨(R (R Z2483 u80 80) u110 110),(zp false [9,20] [40] 1 0 (by decide)),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3220,(zp false [17,29,51] [] 0 0 (by decide)),Z3220,Z3220⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zu 63 0 [59,55,47] (by decide)),(zp false [18,29,30] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z1017,(zp true [26,59] [32] 0 1 (by decide)),Z1017,Z1017⟩,⟨Z1779,(zp true [19,37,55] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.1.2.1.1.2.2,(zp false [18,29] [46] 0 1 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z190,(zb 18 2 (by decide)),(zp false [24,51,63] [] 0 0 (by decide)),Z190⟩,⟨(R Z1222 u23 23),(zp true [7,14,19] [] 0 0 (by decide)),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u118 Z1975 118),(zp true [26,28,31] [] 0 0 (by decide)),(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨Z2673,(R (zp false [3,23,27] [] 0 0 (by decide)) u88 88),Z2673,Z2673⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(zb 47 1 (by decide)),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u12 Z1421 12),(zp true [7,35,55] [] 0 0 (by decide)),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2095,(zp true [28,55,59] [] 0 0 (by decide)),Z2095,Z2095⟩,⟨Z2858,(R (R (zp false [5,23,39] [] 0 0 (by decide)) u70 70) u88 88),Z2858,Z2858⟩⟩,⟨⟨Z776,(zp true [7,47] [16] 0 0 (by decide)),Z776,Z776⟩,⟨Z1578,(zp true [14,31,47] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk107.2.1.2.1.2.2,(zp true [38,41,62] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3076,(zp false [9,29,57] [] 0 0 (by decide)),Z3076,Z3076⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R u126 (zu 63 1 [61,59,47] (by decide)) 126),(zp false [20,24,57] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z1050,(zp true [31,37] [16] 1 0 (by decide)),Z1050,Z1050⟩,⟨Z1840,(zp true [21,26,37] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨(R u118 bk113.1.2.2.1.2.2 118),(R (zp false [23,29] [46] 0 1 (by decide)) u88 88),(R u118 bk113.1.2.2.1.2.2 118),(R u118 bk113.1.2.2.1.2.2 118)⟩⟩,⟨⟨Z270,(zb 25 5 (by decide)),(zp false [27,51,63] [] 0 0 (by decide)),Z270⟩,⟨(R u26 Z1309 26),(zp true [7,19,35] [] 0 0 (by decide)),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2038,(zp true [26,35,59] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨(R u118 bk113.2.2.1.1.1 118),(zp false [3,29,51] [] 0 0 (by decide)),(R u118 bk113.2.2.1.1.1 118),(R u118 bk113.2.2.1.1.1 118)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(zb 54 5 (by decide)),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R Z1463 u76 76) u90 90),(zp true [7,47,59] [] 0 0 (by decide)),(R (R Z1463 u76 76) u90 90),(R (R Z1463 u76 76) u90 90)⟩,⟨Z2172,(zp true [31,38,41] [] 0 0 (by decide)),Z2172,Z2172⟩,⟨bk49.2.2.2.1.1,(R (zp false [5,29,57] [] 0 0 (by decide)) u70 70),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [14,28] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1610,(zp true [14,38,47] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk45.2.1.1.2.2.2,(zp false [20] [40,46] 1 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3102,(zp false [17,20,30] [] 0 0 (by decide)),Z3102,Z3102⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(m.conC 10 (by decide)),(R (zp false [23,27,30] [] 0 0 (by decide)) u88 88),bk1.2.1.2.1.2.1⟩,⟨Z1106,(zp true [31,62] [32] 0 1 (by decide)),Z1106,Z1106⟩,⟨Z1873,(zp true [21,31,41] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨bk113.2.1.1.2.2.1,(zp false [54,63] [46] 0 1 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z333,(zb 33 0 (by decide)),(zp false [29,51,63] [] 0 0 (by decide)),Z333⟩,⟨(R u26 Z1325 26),(zp true [7,21,55] [] 0 0 (by decide)),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2058,(zp true [26,47,62] [] 0 0 (by decide)),Z2058,Z2058⟩,⟨(R u118 Z2783 118),(R (zp false [5,6,39] [] 0 0 (by decide)) u70 70),(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R u12 Z579 12),(m.conC 0 (by decide)),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1493,(zp true [14,21,28] [] 0 0 (by decide)),Z1493,Z1493⟩,⟨bk43.1.2.2.2.1.1,(zp true [35,37,41] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R u126 Z2973 126),(zp false [6,51,57] [] 0 0 (by decide)),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R Z959 u23 23),(zp true [19,21] [32] 0 1 (by decide)),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u16 Z1637 16),(zp true [19,21,35] [] 0 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [5,29] [40] 1 0 (by decide)) u70 70),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨(R u126 (R u118 Z3186 118) 126),(zp false [17,24,57] [] 0 0 (by decide)),(R u126 (R u118 Z3186 118) 126),(R u126 (R u118 Z3186 118) 126)⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),(zb 11 2 (by decide)),(R (zp false [23,51,63] [] 0 0 (by decide)) u88 88),(R u12 Z150 12)⟩,⟨(R u87 Z1192 87),(zp true [38,62] [32] 0 1 (by decide)),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨bk45.1.1.2.2.2.2,(zp true [21,37,59] [] 0 0 (by decide)),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨Z2650,(zp false [3,17,18] [] 0 0 (by decide)),Z2650,Z2650⟩⟩,⟨⟨Z359,(zb 41 0 (by decide)),Z359,Z359⟩,⟨Z1391,(zp true [7,28,41] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨Z2079,(zp true [28,35,59] [] 0 0 (by decide)),Z2079,Z2079⟩,⟨(R u87 Z2822 87),(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u78 Z703 78),(zp true [7,14] [32] 0 1 (by decide)),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u26 Z1524 26),(zp true [14,26,55] [] 0 0 (by decide)),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨bk107.2.1.1.1.2.1,(zp true [35,59,62] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨bk107.2.2.2.1.1,(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z995,(zp true [21,47] [16] 1 0 (by decide)),Z995,Z995⟩,⟨(R (R Z1677 u80 80) u88 88),(zp true [19,28,62] [] 0 0 (by decide)),(R (R Z1677 u80 80) u88 88),(R (R Z1677 u80 80) u88 88)⟩,⟨bk49.1.1.1.1.2.2,(zp false [9,29] [40] 1 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3235,(zp false [17,30,51] [] 0 0 (by decide)),Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (zl 63 0 [62,61,59,47,31] (by decide)) u62 62),(zp false [18,29,54] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z1024,(zp true [28,35] [16] 1 0 (by decide)),Z1024,Z1024⟩,⟨Z1784,(zp true [19,41,55] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨Z2522,(zp false [20,24] [40] 1 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨Z194,(zb 20 0 (by decide)),(zp false [27,29,39] [] 0 0 (by decide)),Z194⟩,⟨(R Z1226 u23 23),(zp true [7,14,31] [] 0 0 (by decide)),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2006,(zp true [26,28,55] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨Z2677,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),Z2677,Z2677⟩⟩,⟨⟨Z429,(m.conC 10 (by decide)),Z429,Z429⟩,⟨(R u26 Z1426 26),(zp true [7,37,47] [] 0 0 (by decide)),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨Z2099,(zp true [31,35,38] [] 0 0 (by decide)),Z2099,Z2099⟩,⟨(R Z2864 u54 54),(R (zp false [5,24,27] [] 0 0 (by decide)) u70 70),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R u16 Z785 16),(zp true [7,55] [16] 1 0 (by decide)),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1585,(zp true [14,35,37] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk107.2.1.2.2.2.2,(zp true [38,55,62] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3082,(zp false [9,30,57] [] 0 0 (by decide)),Z3082,Z3082⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R u126 (zu 63 1 [61,47,31] (by decide)) 126),(zp false [20,27,63] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨(R Z1065 u23 23),(zp true [31,41] [32] 0 1 (by decide)),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1850,(zp true [21,26,55] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨Z2575,(zp false [24,29] [40] 1 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z300,(zb 26 3 (by decide)),(zp false [29,30,51] [] 0 0 (by decide)),Z300⟩,⟨(R u26 Z1313 26),(zp true [7,19,47] [] 0 0 (by decide)),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2046,(zp true [26,37,59] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨(R u126 (R u118 Z2762 118) 126),(zp false [3,33,39] [] 0 0 (by decide)),(R u126 (R u118 Z2762 118) 126),(R u126 (R u118 Z2762 118) 126)⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(m.conC 9 (by decide)),(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1467,(zp true [7,59,62] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨Z2177,(zp true [31,38,62] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [5,39,63] [] 0 0 (by decide)) u70 70),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u26 Z894 26),(zp true [14,35] [32] 0 1 (by decide)),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u87 Z1616 87),(zp true [14,41,55] [] 0 0 (by decide)),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨bk109.2.1.1.1.2,(zp false [3,39] [46] 0 1 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨bk45.2.2.2.2.2.1,(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 3 2 (by decide)),(R (zp false [23,27,57] [] 0 0 (by decide)) u88 88),bk65.2.1.2.1.2.2⟩,⟨Z1126,(zp true [35,59] [32] 0 1 (by decide)),Z1126,Z1126⟩,⟨Z1878,(zp true [21,31,62] [] 0 0 (by decide)),Z1878,Z1878⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [3,5,27] [] 0 0 (by decide)) u70 70),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R u87 Z340 87),(zb 35 0 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),(R u87 Z340 87)⟩,⟨(R u26 Z1330 26),(zp true [7,26,31] [] 0 0 (by decide)),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2062,(zp true [28,31,35] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨Z2795,(R (zp false [5,9,24] [] 0 0 (by decide)) u70 70),Z2795,Z2795⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(m.conC 6 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1506,(zp true [14,21,38] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk43.1.2.1.2.2.1,(zp true [35,37,62] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R u126 Z2984 126),(zp false [9,17,27] [] 0 0 (by decide)),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z970,(zp true [19,47] [16] 1 0 (by decide)),Z970,Z970⟩,⟨(R u16 Z1642 16),(zp true [19,21,47] [] 0 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [5,57] [40] 1 0 (by decide)) u70 70),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨(R u126 (R u118 Z3193 118) 126),(zp false [17,27,39] [] 0 0 (by decide)),(R u126 (R u118 Z3193 118) 126),(R u126 (R u118 Z3193 118) 126)⟩⟩⟩,⟨⟨⟨Z160,(zb 14 0 (by decide)),(zp false [24,27,39] [] 0 0 (by decide)),Z160⟩,⟨(R (R u87 Z1196 87) u88 88),(zp true [41,55] [32] 0 1 (by decide)),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨bk109.1.1.2.1.2,(zp true [21,38,59] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2654,(zp false [3,17,29] [] 0 0 (by decide)),Z2654,Z2654⟩⟩,⟨⟨(R u16 Z364 16),(zb 41 5 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1397,(zp true [7,28,62] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨Z2083,(zp true [28,37,62] [] 0 0 (by decide)),Z2083,Z2083⟩,⟨Z2830,(R (zp false [5,18,29] [] 0 0 (by decide)) u70 70),Z2830,Z2830⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u110 110),(zp true [7,21] [32] 0 1 (by decide)),(R (R u78 (R Z722 u70 70) 78) u110 110),(R (R u78 (R Z722 u70 70) 78) u110 110)⟩,⟨(R u78 Z1548 78),(zp true [14,28,35] [] 0 0 (by decide)),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u107 Z2241 107),(zp true [37,41,47] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [9,23,33] [] 0 0 (by decide)) u88 88),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z999,(zp true [21,55] [32] 0 1 (by decide)),Z999,Z999⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [19,31,41] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.1.2.1,(R (zp false [17,23] [40] 1 0 (by decide)) u88 88),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3258,(zp false [17,57,63] [] 0 0 (by decide)),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R u126 (zu 63 1 [62,61,47] (by decide)) 126),(R (zp false [20,23,27] [] 0 0 (by decide)) u88 88),bk65.1.1.2.1.1⟩,⟨Z1031,(zp true [28,41] [32] 0 1 (by decide)),Z1031,Z1031⟩,⟨bk43.1.1.2.2.2.1,(zp true [19,47,59] [] 0 0 (by decide)),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk49.1.2.2.2.2.1,(zp false [20,33] [40] 1 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 20 5 (by decide)),(zp false [27,29,63] [] 0 0 (by decide)),bk65.2.2.1.2.2.1⟩,⟨(R u26 Z1260 26),(zp true [7,14,41] [] 0 0 (by decide)),(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨Z2018,(zp true [26,31,37] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨Z2681,(zp false [3,27,33] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 48 4 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u12 Z1432 12),(zp true [7,38,41] [] 0 0 (by decide)),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [31,35,59] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u118 Z2869 118),(R (zp false [5,27,29] [] 0 0 (by decide)) u70 70),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),(zp true [7,59] [32] 0 1 (by decide)),(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨(R u87 Z1600 87),(zp true [14,35,55] [] 0 0 (by decide)),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨bk45.1.2.2.2.2.1,(zp true [41,47,62] [] 0 0 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨Z3093,(zp false [17,18,29] [] 0 0 (by decide)),Z3093,Z3093⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zu 63 1 [55,47,31] (by decide)),(zp false [20,29,54] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z1093,(zp true [31,47] [32] 0 1 (by decide)),Z1093,Z1093⟩,⟨Z1859,(zp true [21,28,35] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨bk49.2.1.1.2.2.2,(zp false [29,63] [40] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R Z321 u23 23),(zb 29 0 (by decide)),(zp false [29,33,51] [] 0 0 (by decide)),(R Z321 u23 23)⟩,⟨(R u26 Z1317 26),(zp true [7,21,26] [] 0 0 (by decide)),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2050,(zp true [26,38,59] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨(R u118 Z2772 118),(zp false [3,39,51] [] 0 0 (by decide)),(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(m.conC 2 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1477,(zp true [14,19,35] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨Z2201,(zp true [31,41,62] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨Z2949,(zp false [6,20,24] [] 0 0 (by decide)),Z2949,Z2949⟩⟩,⟨⟨(R Z930 u90 90),(zp true [14,47] [16] 1 0 (by decide)),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1625,(zp true [14,47,59] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk109.1.2.1.2.1,(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨(R u126 bk109.2.2.2.1.1 126),(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 5 1 (by decide)),(R (zp false [23,29,39] [] 0 0 (by decide)) u88 88),bk65.2.1.1.2.1.1⟩,⟨(R (R Z1142 u70 70) u88 88),(zp true [37,59] [32] 0 1 (by decide)),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z1884,(zp true [21,35,47] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨Z2636,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),Z2636,Z2636⟩⟩,⟨⟨(R u87 Z346 87),(zb 37 1 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),(R u87 Z346 87)⟩,⟨Z1371,(zp true [7,26,41] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨Z2066,(zp true [28,31,47] [] 0 0 (by decide)),Z2066,Z2066⟩,⟨(R Z2811 u23 23),(R (zp false [5,9,57] [] 0 0 (by decide)) u70 70),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zb 62 4 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1514,(zp true [14,21,59] [] 0 0 (by decide)),Z1514,Z1514⟩,⟨bk107.1.2.2.2.2.2,(zp true [35,41,55] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk43.2.2.2.2.1.2,(zp false [9,18,24] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R u87 Z980 87),(zp true [19,59] [32] 0 1 (by decide)),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1647,(zp true [19,26,31] [] 0 0 (by decide)),Z1647,Z1647⟩,⟨(R u16 Z2455 16),(zp false [6,17] [46] 0 1 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R u126 (R u118 Z3202 118) 126),(zp false [17,27,63] [] 0 0 (by decide)),(R u126 (R u118 Z3202 118) 126),(R u126 (R u118 Z3202 118) 126)⟩⟩⟩,⟨⟨⟨Z174,(zb 14 5 (by decide)),(zp false [24,27,63] [] 0 0 (by decide)),Z174⟩,⟨Z1212,(zp true [47,59] [16] 1 0 (by decide)),Z1212,Z1212⟩,⟨Z1950,(zp true [21,41,59] [] 0 0 (by decide)),Z1950,Z1950⟩,⟨Z2663,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),Z2663,Z2663⟩⟩,⟨⟨(R u16 Z368 16),(zb 42 3 (by decide)),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1411,(zp true [7,31,41] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨Z2087,(zp true [28,38,59] [] 0 0 (by decide)),Z2087,Z2087⟩,⟨Z2834,(R (zp false [5,20,29] [] 0 0 (by decide)) u70 70),Z2834,Z2834⟩⟩,⟨⟨(R u16 Z732 16),(zp true [7,28] [32] 0 1 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u78 Z1559 78),(zp true [14,28,47] [] 0 0 (by decide)),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨bk43.2.1.2.2.1.1,(zp true [37,47,55] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3057,(zp false [9,24,30] [] 0 0 (by decide)),Z3057,Z3057⟩⟩,⟨⟨Z1003,(zp true [26,31] [16] 1 0 (by decide)),Z1003,Z1003⟩,⟨Z1742,(zp true [19,31,62] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk113.1.1.1.1.2.1,(zp false [17,27] [46] 0 1 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3263,(R (zp false [18,23,39] [] 0 0 (by decide)) u88 88),Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.1,(zu 63 0 [62,55,47] (by decide)),(zp false [18,27,39] [] 0 0 (by decide)),bk1.1.1.2.1.1⟩,⟨Z1008,(zp true [26,47] [32] 0 1 (by decide)),Z1008,Z1008⟩,⟨Z1772,(zp true [19,35,59] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk113.1.2.1.1.1,(zp false [17,57] [46] 0 1 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z186,(zb 17 5 (by decide)),(zp false [24,29,63] [] 0 0 (by decide)),Z186⟩,⟨Z1217,(zp true [55,62] [16] 1 0 (by decide)),Z1217,Z1217⟩,⟨(R Z1967 u54 54),(zp true [21,55,59] [] 0 0 (by decide)),(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨Z2670,(zp false [3,18,63] [] 0 0 (by decide)),Z2670,Z2670⟩⟩,⟨⟨Z386,(zb 44 4 (by decide)),Z386,Z386⟩,⟨(R u26 Z1417 26),(zp true [7,35,37] [] 0 0 (by decide)),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨Z2092,(zp true [28,47,55] [] 0 0 (by decide)),Z2092,Z2092⟩,⟨Z2849,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u70 70) u88 88),Z2849,Z2849⟩⟩,⟨⟨(R Z773 u80 80),(zp true [7,35] [32] 0 1 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1573,(zp true [14,31,37] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk43.2.1.1.2.2.2,(zp true [37,59,62] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3073,(zp false [9,27,57] [] 0 0 (by decide)),Z3073,Z3073⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zu 63 1 [62,55,31] (by decide)),(R (zp false [20,23,63] [] 0 0 (by decide)) u88 88),bk65.1.2.1.1.1⟩,⟨(R Z1040 u88 88),(zp true [28,59] [32] 0 1 (by decide)),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨bk107.1.1.2.2.2.2,(zp true [21,26,28] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.2.1.2.2.1,(zp false [20,63] [40] 1 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z263,(zb 25 0 (by decide)),(zp false [27,33,63] [] 0 0 (by decide)),Z263⟩,⟨(R Z1305 u90 90),(zp true [7,19,21] [] 0 0 (by decide)),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2026,(zp true [26,31,62] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨(R u118 bk113.2.2.1.2.1 118),(zp false [3,29,30] [] 0 0 (by decide)),(R u118 bk113.2.2.1.2.1 118),(R u118 bk113.2.2.1.2.1 118)⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),(zb 51 5 (by decide)),(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨Z1457,(zp true [7,41,59] [] 0 0 (by decide)),Z1457,Z1457⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [31,37,55] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2883,(R (zp false [5,29,39] [] 0 0 (by decide)) u70 70),Z2883,Z2883⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [14,21] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u87 Z1606 87),(zp true [14,37,55] [] 0 0 (by decide)),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨bk45.1.2.2.1.2.1,(zp true [47,55,62] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3099,(zp false [17,20,24] [] 0 0 (by decide)),Z3099,Z3099⟩⟩⟩,⟨⟨⟨Z88,(m.conC 2 (by decide)),(R (zp false [23,24,57] [] 0 0 (by decide)) u88 88),Z88⟩,⟨Z1100,(zp true [31,59] [16] 1 0 (by decide)),Z1100,Z1100⟩,⟨Z1867,(zp true [21,31,35] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨bk113.2.1.2.2.1,(zp false [30,51] [46] 0 1 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z330,(zb 31 2 (by decide)),(zp false [29,39,63] [] 0 0 (by decide)),Z330⟩,⟨(R u26 Z1322 26),(zp true [7,21,38] [] 0 0 (by decide)),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2055,(zp true [26,41,62] [] 0 0 (by decide)),Z2055,Z2055⟩,⟨(R u126 (R u118 Z2778 118) 126),(zp false [3,51,63] [] 0 0 (by decide)),(R u126 (R u118 Z2778 118) 126),(R u126 (R u118 Z2778 118) 126)⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),(zb 59 3 (by decide)),(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨Z1489,(zp true [14,19,59] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨(R Z2206 u110 110),(zp true [31,55,62] [] 0 0 (by decide)),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u26 Z2962 26),(zp false [6,29,39] [] 0 0 (by decide)),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z936,(zp true [14,59] [32] 0 1 (by decide)),Z936,Z936⟩,⟨(R u16 Z1633 16),(zp true [19,21,26] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk45.2.2.1.1.1,(R (R (zp false [5,23] [46] 0 1 (by decide)) u70 70) u88 88),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨bk109.2.2.1.2.2.1,(zp false [17,24,29] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨Z139,(zb 8 1 (by decide)),(R (zp false [23,30,39] [] 0 0 (by decide)) u88 88),Z139⟩,⟨(R u87 Z1189 87),(zp true [38,59] [16] 0 0 (by decide)),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1889,(zp true [21,37,41] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨Z2647,(zp false [3,9,27] [] 0 0 (by decide)),Z2647,Z2647⟩⟩,⟨⟨Z356,(zb 38 3 (by decide)),Z356,Z356⟩,⟨Z1388,(zp true [7,28,31] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨Z2075,(zp true [28,35,41] [] 0 0 (by decide)),Z2075,Z2075⟩,⟨Z2818,(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),Z2818,Z2818⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [31] [16,32] 0 1 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1519,(zp true [14,26,37] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk107.1.2.2.1.2.2,(zp true [35,47,62] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk107.2.2.2.2.1.2,(zp false [9,20,33] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z992,(zp true [21,31] [16] 1 0 (by decide)),Z992,Z992⟩,⟨(R Z1673 u88 88),(zp true [19,28,35] [] 0 0 (by decide)),(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R (R Z2484 u80 80) u110 110),(R (zp false [9,23] [46] 0 1 (by decide)) u88 88),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3229,(zp false [17,29,54] [] 0 0 (by decide)),Z3229,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zu 63 0 [59,55,31] (by decide)),(zp false [18,29,33] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨Z1018,(zp true [26,62] [32] 0 1 (by decide)),Z1018,Z1018⟩,⟨Z1780,(zp true [19,37,59] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.1.2.1.1.2.1,(zp false [18,30] [46] 0 1 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨(R Z191 u76 76),(zb 18 4 (by decide)),(zp false [24,57,63] [] 0 0 (by decide)),(R Z191 u76 76)⟩,⟨(R Z1223 u23 23),(zp true [7,14,21] [] 0 0 (by decide)),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u118 Z1981 118),(zp true [26,28,38] [] 0 0 (by decide)),(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨Z2674,(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),Z2674,Z2674⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(zb 47 2 (by decide)),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1422,(zp true [7,35,59] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨Z2096,(zp true [28,55,62] [] 0 0 (by decide)),Z2096,Z2096⟩,⟨Z2859,(R (R (zp false [5,23,51] [] 0 0 (by decide)) u70 70) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u16 (R u12 Z782 12) 16),(zp true [7,47] [16] 1 0 (by decide)),(R u16 (R u12 Z782 12) 16),(R u16 (R u12 Z782 12) 16)⟩,⟨Z1579,(zp true [14,31,55] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk107.2.1.2.1.2.1,(zp true [38,47,55] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3077,(zp false [9,29,63] [] 0 0 (by decide)),Z3077,Z3077⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R u126 (zu 63 1 [61,59,31] (by decide)) 126),(zp false [20,24,63] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z1051,(zp true [31,37] [32] 0 1 (by decide)),Z1051,Z1051⟩,⟨Z1841,(zp true [21,26,38] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨bk113.2.1.1.1.1,(R (zp false [23,57] [46] 0 1 (by decide)) u88 88),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R Z271 u14 14),(zb 26 0 (by decide)),(zp false [27,57,63] [] 0 0 (by decide)),(R Z271 u14 14)⟩,⟨(R u26 Z1310 26),(zp true [7,19,37] [] 0 0 (by decide)),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2041,(zp true [26,35,62] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨bk113.2.2.2.1.1,(zp false [3,29,54] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z512,(zb 55 0 (by decide)),Z512,Z512⟩,⟨(R Z1464 u76 76),(zp true [7,47,62] [] 0 0 (by decide)),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2173,(zp true [31,38,47] [] 0 0 (by decide)),Z2173,Z2173⟩,⟨Z2916,(R (zp false [5,29,63] [] 0 0 (by decide)) u70 70),Z2916,Z2916⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [14,31] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u87 Z1612 87),(zp true [14,38,55] [] 0 0 (by decide)),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2312 45),(zp false [3,20] [40] 1 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3103,(zp false [17,20,39] [] 0 0 (by decide)),Z3103,Z3103⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(m.conC 11 (by decide)),(R (zp false [23,27,33] [] 0 0 (by decide)) u88 88),bk1.2.1.1.2.1.2⟩,⟨Z1107,(zp true [35,37] [32] 0 1 (by decide)),Z1107,Z1107⟩,⟨Z1875,(zp true [21,31,47] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨bk113.2.1.1.2.1,(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨(R u87 Z334 87),(zb 33 1 (by decide)),(zp false [29,54,63] [] 0 0 (by decide)),(R u87 Z334 87)⟩,⟨(R u26 Z1326 26),(zp true [7,21,59] [] 0 0 (by decide)),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2059,(zp true [26,55,59] [] 0 0 (by decide)),Z2059,Z2059⟩,⟨Z2787,(R (zp false [5,9,17] [] 0 0 (by decide)) u70 70),Z2787,Z2787⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),(m.conC 1 (by decide)),(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨Z1497,(zp true [14,21,31] [] 0 0 (by decide)),Z1497,Z1497⟩,⟨bk43.1.2.2.1.2.1,(zp true [35,37,47] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z2975,(zp false [9,17,20] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨(R u87 Z967 87),(zp true [19,31] [32] 0 1 (by decide)),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u16 Z1639 16),(zp true [19,21,37] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [5,29] [46] 0 1 (by decide)) u70 70),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨(R u126 Z3188 126),(zp false [17,24,63] [] 0 0 (by decide)),(R u126 Z3188 126),(R u126 Z3188 126)⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(zb 11 3 (by decide)),(R (zp false [23,57,63] [] 0 0 (by decide)) u88 88),(R u12 Z156 12)⟩,⟨(R u87 Z1193 87),(zp true [41,47] [32] 0 1 (by decide)),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨bk45.1.1.2.2.2.1,(zp true [21,37,62] [] 0 0 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨Z2651,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),Z2651,Z2651⟩⟩,⟨⟨Z360,(zb 41 1 (by decide)),Z360,Z360⟩,⟨Z1392,(zp true [7,28,47] [] 0 0 (by decide)),Z1392,Z1392⟩,⟨Z2080,(zp true [28,35,62] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨(R u87 Z2823 87),(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),(zp true [7,19] [32] 0 1 (by decide)),(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110)⟩,⟨(R u26 Z1530 26),(zp true [14,26,59] [] 0 0 (by decide)),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨bk107.1.2.1.2.2.2,(zp true [37,38,41] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [9,23,27] [] 0 0 (by decide)) u88 88),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z996,(zp true [21,47] [32] 0 0 (by decide)),Z996,Z996⟩,⟨Z1678,(zp true [19,31,35] [] 0 0 (by decide)),Z1678,Z1678⟩,⟨bk49.1.1.1.2.1,(zp false [17,18] [46] 0 1 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3236,(zp false [17,30,57] [] 0 0 (by decide)),Z3236,Z3236⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (zl 63 0 [61,59,55,47,31] (by decide)) u62 62),(zp false [18,29,63] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z1025,(zp true [28,35] [32] 0 1 (by decide)),Z1025,Z1025⟩,⟨bk43.1.1.2.1.2.2,(zp true [19,41,59] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.1.2.2.1.1,(zp false [20,27] [40] 1 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 20 1 (by decide)),(zp false [27,29,51] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨Z1227,(zp true [7,14,35] [] 0 0 (by decide)),Z1227,Z1227⟩,⟨Z2012,(zp true [26,28,59] [] 0 0 (by decide)),Z2012,Z2012⟩,⟨Z2678,(R (zp false [3,23,63] [] 0 0 (by decide)) u88 88),Z2678,Z2678⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 48 0 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u26 (R u12 Z1427 12) 26),(zp true [7,37,55] [] 0 0 (by decide)),(R u26 (R u12 Z1427 12) 26),(R u26 (R u12 Z1427 12) 26)⟩,⟨Z2100,(zp true [31,35,41] [] 0 0 (by decide)),Z2100,Z2100⟩,⟨Z2865,(R (zp false [5,24,29] [] 0 0 (by decide)) u70 70),Z2865,Z2865⟩⟩,⟨⟨(R u16 Z786 16),(zp true [7,55] [32] 0 0 (by decide)),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1588,(zp true [14,35,38] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk107.2.1.1.2.2.2,(zp true [38,59,62] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3083,(zp false [9,30,63] [] 0 0 (by decide)),Z3083,Z3083⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zu 63 1 [59,55,47] (by decide)),(zp false [20,29,33] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨(R u87 Z1070 87),(zp true [31,47] [16] 0 0 (by decide)),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1853,(zp true [21,26,59] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨bk49.2.1.2.1.2.1,(zp false [24,63] [40] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z309,(zb 26 4 (by decide)),(zp false [29,30,57] [] 0 0 (by decide)),Z309⟩,⟨(R u26 Z1314 26),(zp true [7,19,55] [] 0 0 (by decide)),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2047,(zp true [26,37,62] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨(R u126 (R u118 Z2768 118) 126),(zp false [3,33,51] [] 0 0 (by decide)),(R u126 (R u118 Z2768 118) 126),(R u126 (R u118 Z2768 118) 126)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zb 55 4 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1468,(zp true [14,19,21] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨Z2178,(zp true [31,41,47] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [5,57,63] [] 0 0 (by decide)) u70 70),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u26 Z900 26),(zp true [14,37] [32] 0 1 (by decide)),(R u26 Z900 26),(R u26 Z900 26)⟩,⟨Z1617,(zp true [14,41,59] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,63] [46] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [17,23,27] [] 0 0 (by decide)) u88 88),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 3 4 (by decide)),(R (zp false [23,27,63] [] 0 0 (by decide)) u88 88),bk65.2.1.1.2.2.2⟩,⟨(R u118 Z1128 118),(zp true [35,62] [32] 0 1 (by decide)),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1879,(zp true [21,35,37] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨Z2626,(R (zp false [3,5,29] [] 0 0 (by decide)) u70 70),Z2626,Z2626⟩⟩,⟨⟨(R u87 Z343 87),(zb 35 1 (by decide)),(zp false [30,51,57] [] 0 0 (by decide)),(R u87 Z343 87)⟩,⟨(R u26 Z1331 26),(zp true [7,26,35] [] 0 0 (by decide)),(R u26 Z1331 26),(R u26 Z1331 26)⟩,⟨Z2063,(zp true [28,31,37] [] 0 0 (by decide)),Z2063,Z2063⟩,⟨Z2801,(R (zp false [5,9,27] [] 0 0 (by decide)) u70 70),Z2801,Z2801⟩⟩,⟨⟨bk45.1.1.2.1.2.2,(zb 62 1 (by decide)),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨Z1507,(zp true [14,21,41] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk43.2.1.1.2.1.2,(zp true [35,38,47] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R u126 Z2989 126),(zp false [9,17,29] [] 0 0 (by decide)),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z971,(zp true [19,47] [32] 0 1 (by decide)),Z971,Z971⟩,⟨Z1643,(zp true [19,21,55] [] 0 0 (by decide)),Z1643,Z1643⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [5,57] [46] 0 1 (by decide)) u70 70),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨(R u126 (R u118 Z3195 118) 126),(zp false [17,27,51] [] 0 0 (by decide)),(R u126 (R u118 Z3195 118) 126),(R u126 (R u118 Z3195 118) 126)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(zb 14 2 (by decide)),(zp false [24,27,51] [] 0 0 (by decide)),(R u12 Z161 12)⟩,⟨(R (R u87 Z1197 87) u88 88),(zp true [41,59] [32] 0 1 (by decide)),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨bk109.1.1.2.2.2.2,(zp true [21,38,62] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2659,(zp false [3,17,39] [] 0 0 (by decide)),Z2659,Z2659⟩⟩,⟨⟨Z365,(zb 42 0 (by decide)),Z365,Z365⟩,⟨Z1407,(zp true [7,31,35] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨Z2084,(zp true [28,38,41] [] 0 0 (by decide)),Z2084,Z2084⟩,⟨(R u87 Z2831 87),(R (R (zp false [5,20,23] [] 0 0 (by decide)) u70 70) u88 88),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110),(zp true [7,26] [32] 0 0 (by decide)),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110)⟩,⟨(R u126 Z1549 126),(zp true [14,28,37] [] 0 0 (by decide)),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨Z2242,(zp true [37,41,55] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z3047,(R (zp false [9,23,57] [] 0 0 (by decide)) u88 88),Z3047,Z3047⟩⟩,⟨⟨Z1000,(zp true [21,62] [16] 1 0 (by decide)),Z1000,Z1000⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [19,31,47] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3260,(zp false [18,20,29] [] 0 0 (by decide)),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R u126 (zu 63 1 [62,61,31] (by decide)) 126),(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),bk65.1.1.2.2.2.1⟩,⟨Z1035,(zp true [28,47] [16] 1 0 (by decide)),Z1035,Z1035⟩,⟨Z1807,(zp true [19,47,62] [] 0 0 (by decide)),Z1807,Z1807⟩,⟨bk49.1.2.1.1.2.2,(zp false [20,39] [40] 1 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 23 0 (by decide)),(zp false [27,30,39] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨Z1299,(zp true [7,14,47] [] 0 0 (by decide)),Z1299,Z1299⟩,⟨Z2020,(zp true [26,31,41] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨bk49.2.2.1.2.1,(zp false [3,27,39] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 51 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u12 Z1433 12),(zp true [7,38,55] [] 0 0 (by decide)),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u45 bk43.1.2.1.1.2.2 45),(zp true [31,35,62] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.2 45),(R u45 bk43.1.2.1.1.2.2 45)⟩,⟨Z2871,(R (zp false [5,27,57] [] 0 0 (by decide)) u70 70),Z2871,Z2871⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),(zp true [7,62] [32] 0 0 (by decide)),(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨Z1602,(zp true [14,35,59] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨bk45.1.2.2.2.1,(zp true [41,55,59] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3094,(zp false [17,18,39] [] 0 0 (by decide)),Z3094,Z3094⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zl 63 1 [62,59,55,47,31] (by decide)),(zp false [20,29,63] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z1095,(zp true [31,55] [16] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1862,(zp true [21,28,38] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨bk49.2.1.1.1.2.2,(zp false [29,63] [40] 1 0 (by decide)),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩⟩,⟨⟨(R Z323 u23 23),(zb 29 1 (by decide)),(zp false [29,33,54] [] 0 0 (by decide)),(R Z323 u23 23)⟩,⟨(R u26 Z1318 26),(zp true [7,21,28] [] 0 0 (by decide)),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2051,(zp true [26,38,62] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨(R u126 (R u118 Z2774 118) 126),(zp false [3,39,54] [] 0 0 (by decide)),(R u126 (R u118 Z2774 118) 126),(R u126 (R u118 Z2774 118) 126)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zb 59 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1480,(zp true [14,19,37] [] 0 0 (by decide)),Z1480,Z1480⟩,⟨(R Z2202 u110 110),(zp true [31,47,55] [] 0 0 (by decide)),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u26 Z2950 26),(zp false [6,20,29] [] 0 0 (by decide)),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R Z931 u90 90),(zp true [14,47] [32] 0 1 (by decide)),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1627,(zp true [14,47,62] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨bk109.1.2.1.1.2,(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 5 2 (by decide)),(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),bk65.2.1.1.2.1.2⟩,⟨(R u87 Z1185 87),(zp true [37,62] [32] 0 1 (by decide)),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1885,(zp true [21,35,55] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨Z2639,(R (zp false [3,5,63] [] 0 0 (by decide)) u70 70),Z2639,Z2639⟩⟩,⟨⟨Z348,(zb 37 3 (by decide)),(zp false [39,54,63] [] 0 0 (by decide)),Z348⟩,⟨Z1382,(zp true [7,26,47] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨Z2067,(zp true [28,31,55] [] 0 0 (by decide)),Z2067,Z2067⟩,⟨(R Z2812 u23 23),(R (zp false [5,9,63] [] 0 0 (by decide)) u70 70),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zb 62 5 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1515,(zp true [14,21,62] [] 0 0 (by decide)),Z1515,Z1515⟩,⟨bk107.1.2.2.2.1.2,(zp true [35,41,59] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk43.2.2.2.1.2.1,(zp false [9,18,30] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z986,(zp true [19,62] [16] 1 0 (by decide)),Z986,Z986⟩,⟨Z1652,(zp true [19,26,47] [] 0 0 (by decide)),Z1652,Z1652⟩,⟨Z2456,(zp false [6,20] [40] 1 0 (by decide)),Z2456,Z2456⟩,⟨(R u126 (R Z3207 u110 110) 126),(zp false [17,29,30] [] 0 0 (by decide)),(R u126 (R Z3207 u110 110) 126),(R u126 (R Z3207 u110 110) 126)⟩⟩⟩,⟨⟨⟨Z177,(zb 17 0 (by decide)),(zp false [24,29,30] [] 0 0 (by decide)),Z177⟩,⟨Z1213,(zp true [47,59] [32] 0 1 (by decide)),Z1213,Z1213⟩,⟨Z1956,(zp true [21,41,62] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨Z2664,(zp false [3,18,27] [] 0 0 (by decide)),Z2664,Z2664⟩⟩,⟨⟨Z369,(zb 42 4 (by decide)),Z369,Z369⟩,⟨Z1412,(zp true [7,31,47] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨Z2088,(zp true [28,41,47] [] 0 0 (by decide)),Z2088,Z2088⟩,⟨Z2840,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),Z2840,Z2840⟩⟩,⟨⟨Z750,(zp true [7,31] [16] 1 0 (by decide)),Z750,Z750⟩,⟨(R u126 Z1560 126),(zp true [14,28,55] [] 0 0 (by decide)),(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u43 (R u12 Z2246 12) 43),(zp true [37,47,59] [] 0 0 (by decide)),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z3063,(zp false [9,24,63] [] 0 0 (by decide)),Z3063,Z3063⟩⟩,⟨⟨Z1004,(zp true [26,31] [32] 0 1 (by decide)),Z1004,Z1004⟩,⟨Z1754,(zp true [19,35,37] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk113.1.1.2.1.2.2,(zp false [17,29] [40] 1 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3264,(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zu 63 0 [62,55,31] (by decide)),(zp false [18,27,51] [] 0 0 (by decide)),bk1.1.1.2.2.1.2⟩,⟨Z1009,(zp true [26,55] [16] 1 0 (by decide)),Z1009,Z1009⟩,⟨Z1775,(zp true [19,35,62] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk113.1.1.2.2.2.2,(zp false [17,63] [46] 0 1 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨(R Z188 u76 76),(zb 18 0 (by decide)),(zp false [24,30,57] [] 0 0 (by decide)),(R Z188 u76 76)⟩,⟨Z1219,(zp true [55,62] [32] 0 1 (by decide)),Z1219,Z1219⟩,⟨(R Z1969 u54 54),(zp true [21,55,62] [] 0 0 (by decide)),(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨Z2671,(zp false [3,20,29] [] 0 0 (by decide)),Z2671,Z2671⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(m.conC 4 (by decide)),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u12 Z1419 12),(zp true [7,35,38] [] 0 0 (by decide)),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2093,(zp true [28,47,59] [] 0 0 (by decide)),Z2093,Z2093⟩,⟨Z2850,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u70 70) u88 88),Z2850,Z2850⟩⟩,⟨⟨(R Z774 u80 80),(zp true [7,37] [32] 0 0 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1575,(zp true [14,31,38] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨(R u43 (R u12 Z2251 12) 43),(zp true [38,41,55] [] 0 0 (by decide)),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z3074,(zp false [9,27,63] [] 0 0 (by decide)),Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zu 63 1 [62,47,31] (by decide)),(zp false [20,24,27] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨(R Z1041 u88 88),(zp true [28,62] [32] 0 1 (by decide)),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1833,(zp true [21,26,31] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨(R u118 bk113.1.2.2.2.2.1 118),(R (zp false [23,24] [40] 0 0 (by decide)) u88 88),(R u118 bk113.1.2.2.2.2.1 118),(R u118 bk113.1.2.2.2.2.1 118)⟩⟩,⟨⟨(R Z268 u14 14),(zb 25 1 (by decide)),(zp false [27,39,51] [] 0 0 (by decide)),(R Z268 u14 14)⟩,⟨Z1306,(zp true [7,19,28] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2029,(zp true [26,35,41] [] 0 0 (by decide)),Z2029,Z2029⟩,⟨(R u118 bk113.2.2.1.1.2.2 118),(zp false [3,29,33] [] 0 0 (by decide)),(R u118 bk113.2.2.1.1.2.2 118),(R u118 bk113.2.2.1.1.2.2 118)⟩⟩,⟨⟨(R u78 Z492 78),(zb 52 3 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R Z1460 u76 76) u90 90),(zp true [7,41,62] [] 0 0 (by decide)),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp true [31,37,59] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R Z2891 u88 88),(R (zp false [5,29,51] [] 0 0 (by decide)) u70 70),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [14,26] [16] 1 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u87 Z1607 87),(zp true [14,37,59] [] 0 0 (by decide)),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨bk45.1.2.1.2.2.2,(zp true [47,59,62] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3100,(zp false [17,20,27] [] 0 0 (by decide)),Z3100,Z3100⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 0 4 (by decide)),(R (zp false [23,24,63] [] 0 0 (by decide)) u88 88),bk1.2.1.2.1.2.2⟩,⟨Z1101,(zp true [31,59] [32] 0 1 (by decide)),Z1101,Z1101⟩,⟨Z1869,(zp true [21,31,37] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨bk113.2.1.2.1.2.1,(zp false [33,51] [40] 1 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z331,(zb 31 5 (by decide)),(zp false [29,51,54] [] 0 0 (by decide)),Z331⟩,⟨(R u26 Z1323 26),(zp true [7,21,41] [] 0 0 (by decide)),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2056,(zp true [26,47,55] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨(R u118 Z2779 118),(R (R (zp false [5,6,23] [] 0 0 (by decide)) u70 70) u88 88),(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),(zb 59 4 (by decide)),(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨Z1490,(zp true [14,19,62] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk43.1.2.2.2.2.2,(zp true [31,59,62] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨(R u26 Z2966 26),(zp false [6,29,51] [] 0 0 (by decide)),(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨(R Z957 u23 23),(zp true [14,62] [16] 1 0 (by decide)),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1634,(zp true [19,21,28] [] 0 0 (by decide)),Z1634,Z1634⟩,⟨bk45.2.1.2.2.1,(R (zp false [5,24] [40] 1 0 (by decide)) u70 70),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨bk109.2.2.1.2.1,(zp false [17,24,30] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨Z141,(zb 11 0 (by decide)),(R (zp false [23,30,57] [] 0 0 (by decide)) u88 88),Z141⟩,⟨(R u87 Z1190 87),(zp true [38,59] [32] 0 0 (by decide)),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1890,(zp true [21,37,47] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨Z2648,(zp false [3,9,30] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z357,(zb 38 4 (by decide)),Z357,Z357⟩,⟨Z1389,(zp true [7,28,35] [] 0 0 (by decide)),Z1389,Z1389⟩,⟨Z2076,(zp true [28,35,47] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨(R u87 Z2820 87),(R (zp false [5,17,29] [] 0 0 (by decide)) u70 70),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [7,14] [16] 1 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R u26 Z1520 26),(zp true [14,26,41] [] 0 0 (by decide)),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨bk107.1.2.2.1.1,(zp true [35,55,59] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk107.2.2.2.1.2.2,(zp false [9,20,57] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z993,(zp true [21,31] [32] 0 1 (by decide)),Z993,Z993⟩,⟨(R (R Z1675 u80 80) u88 88),(zp true [19,28,47] [] 0 0 (by decide)),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R (R Z2485 u80 80) u110 110),(zp false [9,24] [40] 1 0 (by decide)),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3232,(zp false [17,29,57] [] 0 0 (by decide)),Z3232,Z3232⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zu 63 0 [59,47,31] (by decide)),(zp false [18,29,39] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z1019,(zp true [28,31] [16] 1 0 (by decide)),Z1019,Z1019⟩,⟨Z1781,(zp true [19,38,59] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk113.1.1.1.1.1,(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨(R Z192 u76 76),(zb 18 5 (by decide)),(zp false [27,29,30] [] 0 0 (by decide)),(R Z192 u76 76)⟩,⟨(R Z1224 u23 23),(zp true [7,14,26] [] 0 0 (by decide)),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R (R Z1991 u70 70) u110 110),(zp true [26,28,41] [] 0 0 (by decide)),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨Z2675,(R (zp false [3,23,30] [] 0 0 (by decide)) u88 88),Z2675,Z2675⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(zb 47 3 (by decide)),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u12 Z1423 12),(zp true [7,35,62] [] 0 0 (by decide)),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨Z2097,(zp true [28,59,62] [] 0 0 (by decide)),Z2097,Z2097⟩,⟨Z2860,(R (R (zp false [5,23,57] [] 0 0 (by decide)) u70 70) u88 88),Z2860,Z2860⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),(zp true [7,47] [32] 0 0 (by decide)),(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨Z1582,(zp true [14,31,59] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk107.2.1.2.2.1.1,(zp true [38,47,59] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3078,(zp false [9,30,33] [] 0 0 (by decide)),Z3078,Z3078⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R u126 (zu 63 1 [61,55,47] (by decide)) 126),(zp false [20,27,29] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨(R Z1063 u23 23),(zp true [31,38] [32] 0 1 (by decide)),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1847,(zp true [21,26,41] [] 0 0 (by decide)),Z1847,Z1847⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [23,63] [40] 1 0 (by decide)) u88 88),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨(R Z272 u14 14),(zb 26 1 (by decide)),(zp false [29,30,33] [] 0 0 (by decide)),(R Z272 u14 14)⟩,⟨(R u26 Z1311 26),(zp true [7,19,38] [] 0 0 (by decide)),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2043,(zp true [26,37,47] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨bk113.2.2.1.2.2.2,(zp false [3,29,63] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(zb 55 2 (by decide)),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R (R Z1465 u76 76) u90 90),(zp true [7,55,59] [] 0 0 (by decide)),(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨Z2175,(zp true [31,38,55] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [5,30,39] [] 0 0 (by decide)) u70 70),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [14,31] [32] 0 1 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u87 Z1613 87),(zp true [14,38,59] [] 0 0 (by decide)),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨bk109.2.1.1.2.1,(zp false [3,30] [46] 0 1 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3104,(zp false [17,20,57] [] 0 0 (by decide)),Z3104,Z3104⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 3 0 (by decide)),(R (zp false [23,27,39] [] 0 0 (by decide)) u88 88),bk1.2.1.1.2.2.1⟩,⟨Z1109,(zp true [35,47] [32] 0 1 (by decide)),Z1109,Z1109⟩,⟨Z1876,(zp true [21,31,55] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [3,5,17] [] 0 0 (by decide)) u70 70),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z335,(zb 33 2 (by decide)),(zp false [29,57,63] [] 0 0 (by decide)),Z335⟩,⟨(R u26 Z1327 26),(zp true [7,21,62] [] 0 0 (by decide)),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2060,(zp true [26,55,62] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨Z2790,(R (zp false [5,9,20] [] 0 0 (by decide)) u70 70),Z2790,Z2790⟩⟩,⟨⟨(R u12 Z589 12),(m.conC 7 (by decide)),(R u12 Z589 12),(R u12 Z589 12)⟩,⟨Z1498,(zp true [14,21,35] [] 0 0 (by decide)),Z1498,Z1498⟩,⟨bk43.1.2.2.1.2.2,(zp true [35,37,55] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨(R u126 Z2978 126),(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u87 Z968 87),(zp true [19,35] [32] 0 1 (by decide)),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1640,(zp true [19,21,38] [] 0 0 (by decide)),Z1640,Z1640⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [5,30] [40] 1 0 (by decide)) u70 70),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨(R u126 (R u118 Z3189 118) 126),(zp false [17,27,29] [] 0 0 (by decide)),(R u126 (R u118 Z3189 118) 126),(R u126 (R u118 Z3189 118) 126)⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(zb 11 4 (by decide)),(zp false [24,27,29] [] 0 0 (by decide)),(R u12 Z158 12)⟩,⟨(R u87 Z1194 87),(zp true [41,55] [16] 0 0 (by decide)),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨bk45.1.2.1.1.2.1,(zp true [21,38,41] [] 0 0 (by decide)),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨Z2652,(zp false [3,17,24] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨(R u16 Z361 16),(zb 41 3 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1393,(zp true [7,28,55] [] 0 0 (by decide)),Z1393,Z1393⟩,⟨Z2081,(zp true [28,37,47] [] 0 0 (by decide)),Z2081,Z2081⟩,⟨Z2827,(R (zp false [5,17,57] [] 0 0 (by decide)) u70 70),Z2827,Z2827⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),(zp true [7,21] [16] 0 0 (by decide)),(R (R (R u78 Z720 78) u80 80) u110 110),(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨(R (R Z1543 u14 14) u62 62),(zp true [14,26,62] [] 0 0 (by decide)),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨bk107.1.2.1.2.2.1,(zp true [37,38,47] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z997,(zp true [21,47] [32] 0 1 (by decide)),Z997,Z997⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [19,31,37] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.1.2.1.2.1,(zp false [17,20] [40] 1 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3237,(zp false [17,30,63] [] 0 0 (by decide)),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R u126 (zu 63 1 [62,61,59] (by decide)) 126),(zp false [18,39,51] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z1029,(zp true [28,37] [32] 0 1 (by decide)),Z1029,Z1029⟩,⟨bk43.1.1.2.2.1.2,(zp true [19,41,62] [] 0 0 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk49.1.2.1.2.2.1,(zp false [20,29] [40] 1 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 20 2 (by decide)),(zp false [27,29,54] [] 0 0 (by decide)),bk1.2.2.1.1.2.2⟩,⟨Z1254,(zp true [7,14,37] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2015,(zp true [26,28,62] [] 0 0 (by decide)),Z2015,Z2015⟩,⟨Z2679,(zp false [3,24,39] [] 0 0 (by decide)),Z2679,Z2679⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 48 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u26 Z1428 26),(zp true [7,37,59] [] 0 0 (by decide)),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨Z2101,(zp true [31,35,47] [] 0 0 (by decide)),Z2101,Z2101⟩,⟨(R Z2866 u54 54),(R (zp false [5,24,57] [] 0 0 (by decide)) u70 70),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R u16 Z787 16),(zp true [7,55] [32] 0 1 (by decide)),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1591,(zp true [14,35,41] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨(R Z2294 u76 76),(zp true [41,47,55] [] 0 0 (by decide)),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3087,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),Z3087,Z3087⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zu 63 1 [59,55,31] (by decide)),(zp false [20,29,39] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨(R u87 Z1071 87),(zp true [31,47] [16] 1 0 (by decide)),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1856,(zp true [21,26,62] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨bk49.2.1.2.1.2.2,(zp false [27,51] [40] 0 0 (by decide)),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩⟩,⟨⟨Z315,(zb 26 5 (by decide)),(zp false [29,30,63] [] 0 0 (by decide)),Z315⟩,⟨(R u26 Z1315 26),(zp true [7,19,59] [] 0 0 (by decide)),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2048,(zp true [26,38,41] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨(R u126 (R u118 Z2769 118) 126),(zp false [3,33,54] [] 0 0 (by decide)),(R u126 (R u118 Z2769 118) 126),(R u126 (R u118 Z2769 118) 126)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zb 56 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1471,(zp true [14,19,28] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨Z2179,(zp true [31,41,55] [] 0 0 (by decide)),Z2179,Z2179⟩,⟨Z2942,(zp false [6,17,29] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z906,(zp true [14,38] [32] 0 1 (by decide)),Z906,Z906⟩,⟨(R u87 Z1618 87),(zp true [14,41,62] [] 0 0 (by decide)),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨bk109.1.2.2.1.1,(R (zp false [5,9] [40] 1 0 (by decide)) u70 70),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R u126 bk109.2.2.2.1.2.2 126),(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),(R u126 bk109.2.2.2.1.2.2 126),(R u126 bk109.2.2.2.1.2.2 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 3 5 (by decide)),(R (zp false [23,29,30] [] 0 0 (by decide)) u88 88),bk65.2.1.2.1.1⟩,⟨(R u118 Z1130 118),(zp true [37,47] [32] 0 1 (by decide)),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1880,(zp true [21,35,38] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨Z2628,(R (zp false [3,5,30] [] 0 0 (by decide)) u70 70),Z2628,Z2628⟩⟩,⟨⟨Z344,(zb 35 2 (by decide)),(zp false [33,39,51] [] 0 0 (by decide)),Z344⟩,⟨(R u26 Z1333 26),(zp true [7,26,37] [] 0 0 (by decide)),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2064,(zp true [28,31,38] [] 0 0 (by decide)),Z2064,Z2064⟩,⟨(R Z2809 u23 23),(R (zp false [5,9,30] [] 0 0 (by decide)) u70 70),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨bk45.1.1.2.1.2.1,(zb 62 2 (by decide)),bk45.1.1.2.1.2.1,bk45.1.1.2.1.2.1⟩,⟨Z1509,(zp true [14,21,47] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨(R u43 Z2225 43),(zp true [35,38,55] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2996 u90 90),(zp false [9,17,57] [] 0 0 (by decide)),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z972,(zp true [19,55] [32] 0 1 (by decide)),Z972,Z972⟩,⟨(R u16 Z1644 16),(zp true [19,21,59] [] 0 0 (by decide)),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [5,63] [40] 1 0 (by decide)) u70 70),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨(R u126 Z3197 126),(zp false [17,27,54] [] 0 0 (by decide)),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩,⟨⟨⟨Z164,(zb 14 3 (by decide)),(zp false [24,27,54] [] 0 0 (by decide)),Z164⟩,⟨(R (R u87 Z1198 87) u88 88),(zp true [47,55] [16] 1 0 (by decide)),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z1939,(zp true [21,41,47] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨Z2661,(zp false [3,17,51] [] 0 0 (by decide)),Z2661,Z2661⟩⟩,⟨⟨Z366,(zb 42 1 (by decide)),Z366,Z366⟩,⟨Z1408,(zp true [7,31,37] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨Z2085,(zp true [28,38,47] [] 0 0 (by decide)),Z2085,Z2085⟩,⟨(R u87 Z2832 87),(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z724,(zp true [7,26] [32] 0 1 (by decide)),Z724,Z724⟩,⟨(R u78 Z1553 78),(zp true [14,28,38] [] 0 0 (by decide)),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨bk43.2.1.2.1.2.2,(zp true [37,41,59] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3052,(R (zp false [9,23,63] [] 0 0 (by decide)) u88 88),Z3052,Z3052⟩⟩,⟨⟨Z1001,(zp true [21,62] [32] 0 1 (by decide)),Z1001,Z1001⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [19,31,55] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.1.2.2.2,(zp false [17,24] [40] 1 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3261,(R (zp false [18,23,27] [] 0 0 (by decide)) u88 88),Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zu 63 1 [62,59,55] (by decide)),(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),bk65.1.1.2.2.1.1⟩,⟨(R Z1036 u88 88),(zp true [28,47] [32] 0 1 (by decide)),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨bk107.1.1.2.1.2.2,(zp true [19,55,59] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u118 bk113.1.2.2.1.1 118),(zp false [20,51] [40] 1 0 (by decide)),(R u118 bk113.1.2.2.1.1 118),(R u118 bk113.1.2.2.1.1 118)⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 23 1 (by decide)),(zp false [27,30,51] [] 0 0 (by decide)),bk65.2.2.2.1.1⟩,⟨(R Z1301 u90 90),(zp true [7,14,55] [] 0 0 (by decide)),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2021,(zp true [26,31,47] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨bk49.2.1.2.2.2.1,(zp false [3,27,51] [] 0 0 (by decide)),bk49.2.1.2.2.2.1,bk49.2.1.2.2.2.1⟩⟩,⟨⟨Z459,(zb 51 1 (by decide)),Z459,Z459⟩,⟨Z1444,(zp true [7,38,59] [] 0 0 (by decide)),Z1444,Z1444⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp true [31,37,38] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨Z2872,(R (zp false [5,27,63] [] 0 0 (by decide)) u70 70),Z2872,Z2872⟩⟩,⟨⟨(R u16 Z797 16),(zp true [7,62] [32] 0 1 (by decide)),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u87 Z1603 87),(zp true [14,35,62] [] 0 0 (by decide)),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨bk45.2.1.1.1.1,(zp true [41,55,62] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3095,(zp false [17,18,51] [] 0 0 (by decide)),Z3095,Z3095⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 0 0 (by decide)),(zp false [20,57,63] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z1096,(zp true [31,55] [16] 1 0 (by decide)),Z1096,Z1096⟩,⟨Z1863,(zp true [21,28,47] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨bk49.2.1.1.1.2.1,(zp false [29,63] [46] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R Z324 u23 23),(m.conC 5 (by decide)),(zp false [29,33,63] [] 0 0 (by decide)),(R Z324 u23 23)⟩,⟨(R u26 Z1319 26),(zp true [7,21,31] [] 0 0 (by decide)),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2052,(zp true [26,41,47] [] 0 0 (by decide)),Z2052,Z2052⟩,⟨(R u126 (R u118 Z2775 118) 126),(zp false [3,39,57] [] 0 0 (by decide)),(R u126 (R u118 Z2775 118) 126),(R u126 (R u118 Z2775 118) 126)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zb 59 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1483,(zp true [14,19,38] [] 0 0 (by decide)),Z1483,Z1483⟩,⟨(R Z2203 u110 110),(zp true [31,47,59] [] 0 0 (by decide)),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u26 Z2956 26),(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨Z932,(zp true [14,55] [16] 1 0 (by decide)),Z932,Z932⟩,⟨(R u16 Z1628 16),(zp true [14,55,59] [] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk109.2.1.2.1.1,(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 5 4 (by decide)),(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),bk65.2.1.1.2.2.1⟩,⟨(R u87 Z1186 87),(zp true [38,41] [32] 0 1 (by decide)),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1886,(zp true [21,35,59] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨Z2642,(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),Z2642,Z2642⟩⟩,⟨⟨Z353,(zb 38 0 (by decide)),(zp false [51,54,63] [] 0 0 (by decide)),Z353⟩,⟨Z1383,(zp true [7,26,55] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨Z2068,(zp true [28,31,59] [] 0 0 (by decide)),Z2068,Z2068⟩,⟨(R Z2813 u23 23),(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zb 63 1 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1516,(zp true [14,26,28] [] 0 0 (by decide)),Z1516,Z1516⟩,⟨bk107.2.1.1.1.1,(zp true [35,41,62] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk43.2.2.2.1.1,(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨Z989,(zp true [19,62] [32] 0 1 (by decide)),Z989,Z989⟩,⟨Z1658,(zp true [19,26,55] [] 0 0 (by decide)),Z1658,Z1658⟩,⟨Z2478,(zp false [9,17] [40] 1 0 (by decide)),Z2478,Z2478⟩,⟨Z3211,(zp false [17,29,33] [] 0 0 (by decide)),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z179,(zb 17 1 (by decide)),(zp false [24,29,51] [] 0 0 (by decide)),Z179⟩,⟨Z1214,(zp true [47,62] [16] 1 0 (by decide)),Z1214,Z1214⟩,⟨(R Z1964 u54 54),(zp true [21,47,55] [] 0 0 (by decide)),(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨Z2665,(zp false [3,18,29] [] 0 0 (by decide)),Z2665,Z2665⟩⟩,⟨⟨(R u16 Z370 16),(zb 42 5 (by decide)),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1413,(zp true [7,31,55] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨Z2089,(zp true [28,41,55] [] 0 0 (by decide)),Z2089,Z2089⟩,⟨Z2845,(R (zp false [5,20,57] [] 0 0 (by decide)) u70 70),Z2845,Z2845⟩⟩,⟨⟨Z764,(zp true [7,31] [32] 0 0 (by decide)),Z764,Z764⟩,⟨(R u126 (R u78 Z1561 78) 126),(zp true [14,28,59] [] 0 0 (by decide)),(R u126 (R u78 Z1561 78) 126),(R u126 (R u78 Z1561 78) 126)⟩,⟨bk43.2.1.2.2.2.1,(zp true [37,47,62] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3065,(zp false [9,27,29] [] 0 0 (by decide)),Z3065,Z3065⟩⟩,⟨⟨Z1005,(zp true [26,37] [32] 0 1 (by decide)),Z1005,Z1005⟩,⟨Z1755,(zp true [19,35,38] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.1.1.2.2.1,(zp false [17,29] [46] 0 1 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3269,(R (zp false [18,23,63] [] 0 0 (by decide)) u88 88),Z3269,Z3269⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
