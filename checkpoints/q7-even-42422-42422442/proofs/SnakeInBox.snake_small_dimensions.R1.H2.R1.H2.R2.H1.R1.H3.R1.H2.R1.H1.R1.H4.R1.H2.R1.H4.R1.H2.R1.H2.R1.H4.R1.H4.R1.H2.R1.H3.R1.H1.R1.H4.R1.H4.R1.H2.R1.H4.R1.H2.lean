import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1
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
private def s15952 : Store4 := (node (node (node (node (node (lf 155655) (lf 101717107875993) (lf 7315726437) (lf 3441021)) (node (lf 630797) (lf 128106595131529) (lf 16175194343) (lf 100066161770526)) (node (lf 10330573028832560988180) (lf 132506252353743) (lf 9445854496202495295672) (lf 136354475212896)) (node (lf 101716168319113) (lf 16711884953) (lf 3359035) (lf 7674584201973245181964))) (node (node (lf 9463472261) (lf 8523341855) (lf 15638257863) (lf 1597608)) (node (lf 5435940877) (lf 8634004080183119200394) (lf 1153054011731837160) (lf 954849990743326750)) (node (lf 10671579283) (lf 102762974726248130400632852) (lf 14093884496544902398014) (lf 116009215262728)) (node (lf 7315218469) (lf 9224371956932425629850) (lf 3457357) (lf 1062937482520002574))) (node (node (lf 13355786375) (lf 125907840344261) (lf 132506789388457) (lf 15033983072)) (node (lf 10268876947) (lf 8117504253868195217548) (lf 16443662549) (lf 123157516910646)) (node (lf 10551960982613777367054) (lf 1777875) (lf 141304291786976) (lf 8707502788712033533960)) (node (lf 1071961176328683662) (lf 778271) (lf 3391835) (lf 855785095008075832))) (node (node (lf 900812293645844612) (lf 15503794375) (lf 15772246187) (lf 9150296712871999160344)) (node (lf 3691241495) (lf 1712209) (lf 17114783975) (lf 16107798604)) (node (lf 1368227) (lf 5973385241) (lf 3277077) (lf 1153029265873731592)) (node (lf 2007205) (lf 9445746397716005191840) (lf 3285391) (lf 1153051257985663012)))) (node (node (node (lf 1335429) (lf 16711622825) (lf 7852564549) (lf 3383707)) (node (lf 1171471) (lf 8560262138234951729288) (lf 140203773485263) (lf 116558836432926)) (node (lf 7969714099905612644488) (lf 132506252353737) (lf 1007723) (lf 1966204)) (node (lf 1044936279962468516) (lf 680011) (lf 3350935) (lf 8707628891700623392780))) (node (node (lf 10000375941) (lf 140200551833759) (lf 1908841) (lf 13087719478)) (node (lf 663565) (lf 100344237589254090412032012) (lf 7852679219) (lf 13423149128)) (node (lf 1269901) (lf 9003002017000365523092) (lf 141304358985919) (lf 17181597856)) (node (lf 892941) (lf 6241820749) (lf 3440975) (lf 1062937482922655764))) (node (node (lf 1677795335) (lf 117111747289221) (lf 136905372803241) (lf 16644595832)) (node (lf 10268876933) (lf 8707854109071898083468) (lf 1117027414004498644) (lf 139650191573046)) (node (lf 8191210140627843104910) (lf 1777815) (lf 3260675) (lf 882793497022201864)) (node (lf 16308953267) (lf 1826975) (lf 3408225) (lf 1062957274937262148))) (node (node (lf 9597722763) (lf 8486430125394151096454) (lf 132507057873101) (lf 100065759117336)) (node (lf 12282175639) (lf 53331750412361) (lf 66528306077753) (lf 116562057658446)) (node (lf 15369281669) (lf 8120901705) (lf 3424537) (lf 720654015100207116)) (node (lf 93696104730989123407855638) (lf 106994141370981130044981282) (lf 3342709) (lf 8707800044979138199594)))) (node (node (node (lf 1597575) (lf 4228210715) (lf 15638241445) (lf 3506559)) (node (lf 10671480971) (lf 5302231115) (lf 17114718415) (lf 10604216350)) (node (lf 7969822190145161560200) (lf 1745107) (lf 14020088513050675347548) (lf 17046683772)) (node (lf 1400875) (lf 1007643) (lf 3260741) (lf 1153025967607234572))) (node (node (lf 13221666949) (lf 1614019) (lf 1621353597059760200) (lf 13691805772)) (node (lf 7748434236364146507923) (lf 100344827939109294114897932) (lf 66528306159701) (lf 1966248)) (node (lf 1810593) (lf 729111) (lf 9445881518900173848766) (lf 720652915320127496)) (node (lf 16040419471) (lf 15101305037) (lf 3391829) (lf 765703206855852070))) (node (node (lf 92919001325703) (lf 8412634141899923931268) (lf 8855486620552901755048) (lf 1597564)) (node (lf 14295408773) (lf 100949364644900102929465358) (lf 8523800679) (lf 123158724870216)) (node (lf 15100813471) (lf 2023623) (lf 3326211) (lf 140748226887688)) (node (lf 1466517) (lf 1585320401457348696) (lf 3539297) (lf 7010528450110397169700))) (node (node (lf 10403045515) (lf 99135754527527676485877828) (lf 130307833233612) (lf 116558433779736)) (node (lf 12282224791) (lf 5436448841) (lf 141303956299961) (lf 13825441870)) (node (lf 12282306727) (lf 14564368585) (lf 3408159) (lf 1152999579327774732)) (node (lf 9076626847213796245654) (lf 1876131) (lf 3449251) (lf 1153035866567475262)))) (node (node (node (lf 7158066364012550996100) (lf 1414197357364723738) (lf 16443547845) (lf 1144021517937393688)) (node (lf 13892837519) (lf 15772262603) (lf 141303419347177) (lf 918821193724297246)) (node (lf 221195) (lf 1744981) (lf 14020088513050675347548) (lf 9371900865823608832078)) (node (lf 352293) (lf 2056403) (lf 3408201) (lf 1153051256375050252))) (node (node (lf 2617368583) (lf 46734412161093) (lf 132506789404841) (lf 14228676692)) (node (lf 1243006692703223812) (lf 130306155323533) (lf 68727329300565) (lf 109963377180726)) (node (lf 1302559) (lf 974919) (lf 141304358904033) (lf 9002641686692668473352)) (node (lf 130854635782310) (lf 1810637) (lf 3359063) (lf 1044928582776586282))) (node (node (lf 110511187370117) (lf 5302198343) (lf 15906726059) (lf 1144030866671910996)) (node (lf 2080579607) (lf 8191291231262545068174) (lf 16712130791) (lf 139651399532616)) (node (lf 319523) (lf 1777753) (lf 3457291) (lf 1153014972222357512)) (node (lf 1515685) (lf 141302345441441) (lf 3342691) (lf 8707718976887310499876))) (node (node (lf 1155085) (lf 99135754527527676485861384) (lf 140203907735787) (lf 10201563160)) (node (lf 31337759301641) (lf 123709085573325) (lf 9445854497302812360888) (lf 136353669906516)) (node (lf 8486322021408760414342) (lf 16711950553) (lf 3522847) (lf 828750301762093068)) (node (lf 66524279136281) (lf 1925315) (lf 3219847) (lf 66524279136281))))) (node (node (node (node (lf 77978150488493595035746308) (lf 136901614297257) (lf 7852597349) (lf 3506557)) (node (lf 13758472331) (lf 128107132035209) (lf 140203907735759) (lf 109961766567966)) (node (lf 10330573028832560988168) (lf 123709085556937) (lf 8523849851) (lf 15033401440)) (node (lf 128105521160357) (lf 761931) (lf 3391803) (lf 8707601870102859120652))) (node (node (lf 10000343173) (lf 69823216672799) (lf 16040911015) (lf 12214255651)) (node (lf 122889) (lf 1679437) (lf 1085498367919587536) (lf 1117024659587399710)) (node (lf 10671579275) (lf 9003002018649834406084) (lf 14093884496544365527102) (lf 950373879711924232)) (node (lf 7315218445) (lf 6510321749) (lf 3490125) (lf 8707601871202370748430))) (node (node (lf 10134610055) (lf 112713432342661) (lf 136904835899593) (lf 1966243)) (node (lf 1220755) (lf 8707800064226900869260) (lf 16712114405) (lf 16107618358)) (node (lf 86441664369572064459407374) (lf 1827033) (lf 141303889133792) (lf 7674512142180183867400)) (node (lf 1466419) (lf 1843423) (lf 3490139) (lf 1062950677867495480))) (node (node (lf 900812294652502150) (lf 13490512007) (lf 1941613) (lf 711652312329994264)) (node (lf 10268893331) (lf 44535523156041) (lf 17114783927) (lf 136353133035596)) (node (lf 1400995) (lf 6510288969) (lf 3293461) (lf 8707800026287440527368)) (node (lf 2007189) (lf 9445746397716005126304) (lf 3482023) (lf 1153022671085568042)))) (node (node (node (lf 1597573) (lf 16711622809) (lf 15906709733) (lf 3408255)) (node (lf 5301723147) (lf 8560262142083443769480) (lf 17114718443) (lf 123155906297886)) (node (lf 7969822190145161576596) (lf 1080978823360118984) (lf 17114816755) (lf 17047617662)) (node (lf 8560118005452542083208) (lf 679963) (lf 3547567) (lf 1153014972490792972))) (node (node (lf 11074117765) (lf 17114325151) (lf 66527500755017) (lf 13423108168)) (node (lf 663561) (lf 100344827885064449117683724) (lf 16846332147) (lf 13691584588)) (node (lf 10805747853) (lf 729171) (lf 9445881521099734106334) (lf 17181696160)) (node (lf 7315169293) (lf 8389369941) (lf 3457359) (lf 1153014973027663892))) (node (node (lf 1677795333) (lf 125907840311429) (lf 132506789159081) (lf 1015843)) (node (lf 117108257235077) (lf 61028197556239) (lf 2023543) (lf 112163608428616)) (node (lf 8191210140627843072142) (lf 1728711) (lf 3285391) (lf 936836692550746120)) (node (lf 1089971177395601554) (lf 1843297) (lf 3440993) (lf 1062977066146562152))) (node (node (lf 10403029131) (lf 1646665) (lf 132507057823949) (lf 109961363914776)) (node (lf 10671546515) (lf 5436465225) (lf 13872496543863466164312) (lf 123159127523406)) (node (lf 1026913085091496068) (lf 5973286937) (lf 3473689) (lf 6051171644292049518604)) (node (lf 7010591510958326464662) (lf 1925349) (lf 3375481) (lf 1153035865225297962)))) (node (node (node (lf 1204363) (lf 1414164371210584090) (lf 16443613413) (lf 3539327)) (node (lf 13892706443) (lf 7181295691) (lf 9372026984762366017742) (lf 139648580960286)) (node (lf 1269787) (lf 1728707) (lf 1711436586065756268) (lf 9371873840927309676616)) (node (lf 352267) (lf 104576584825608356753915930) (lf 3293509) (lf 1153029266142167052))) (node (node (lf 13221798021) (lf 1630403) (lf 1621361843598311496) (lf 13825761358)) (node (lf 1220629) (lf 112713566560397) (lf 68727329415253) (lf 16644374648)) (node (lf 1220749) (lf 680007) (lf 9408965512754617893054) (lf 6272523563778688778248)) (node (lf 16040386703) (lf 1843421) (lf 3424597) (lf 801734202898137130))) (node (node (lf 110511187370119) (lf 8412670170696942895236) (lf 16040960235) (lf 17046986878)) (node (lf 1745045) (lf 100949364644900102929432590) (lf 8523800631) (lf 16107765832)) (node (lf 123705863954585) (lf 1630359) (lf 3350935) (lf 7674584199774221926408)) (node (lf 2007219) (lf 1585320401457348688) (lf 3162467) (lf 8707628904894762926116))) (node (node (lf 11476787339) (lf 99135164195684672269221896) (lf 131957302001868) (lf 123155503644696)) (node (lf 12282159239) (lf 6510223437) (lf 141303956283625) (lf 139651802185806)) (node (lf 15503532199) (lf 16711885013) (lf 3440927) (lf 1153002877862707212)) (node (lf 9076653869361651826838) (lf 1990887) (lf 3506553) (lf 1153051260938453072)))) (node (node (node (lf 1409359877) (lf 1564735) (lf 15369543845) (lf 10940039198)) (node (lf 927828394254614662) (lf 13758980235) (lf 141303419347153) (lf 9150512888952648220702)) (node (lf 1302683) (lf 64327135043605) (lf 1711436585663037532) (lf 1117005965608026190)) (node (lf 352269) (lf 2056395) (lf 3424585) (lf 765699907113009166))) (node (node (lf 9597689991) (lf 97926681115941660810297348) (lf 136904835915977) (lf 15033172003)) (node (lf 10182981044251920580612) (lf 130305886822541) (lf 13724918087124272316500) (lf 112162400469046)) (node (lf 10551960965571011592206) (lf 581655) (lf 141303956250849) (lf 1152998479547695112)) (node (lf 130853293572238) (lf 794719) (lf 3408215) (lf 1062942981286101034))) (node (node (lf 110512261243017) (lf 6912860231) (lf 16846282987) (lf 1144037463741677664)) (node (lf 3691192343) (lf 8781650092566125297806) (lf 16712130743) (lf 113263388508236)) (node (lf 352291) (lf 6510288981) (lf 3522833) (lf 7674647250169005228040)) (node (lf 1515669) (lf 141302345375905) (lf 3178857) (lf 8707800041680603316260))) (node (node (lf 106507) (lf 110514274869385) (lf 16175194347) (lf 139648178307096)) (node (lf 31337759285257) (lf 132505178595533) (lf 9445854497302812229816) (lf 14228095060)) (node (lf 101716168335525) (lf 15101272217) (lf 3162407) (lf 1062937482385784844)) (node (lf 12416639145) (lf 1925283) (lf 3375485) (lf 12416639145))))) (node (node (node (node (lf 1106053) (lf 136901614297241) (lf 7852630117) (lf 3539325)) (node (lf 13758472325) (lf 8560262142083443769540) (lf 17114734831) (lf 112160789856286)) (node (lf 10330573028832560971784) (lf 132505178579145) (lf 1024123) (lf 139653010145376)) (node (lf 128104447385737) (lf 1007709) (lf 3506491) (lf 1153011673955860492))) (node (node (lf 11074084997) (lf 12819292319) (lf 16577781927) (lf 12215148598)) (node (lf 663567) (lf 59928551710789) (lf 1153054011731837136) (lf 1116979577328959518)) (node (lf 10805797005) (lf 8117540287063797563540) (lf 141304358985975) (lf 1004417075240370184)) (node (lf 303117) (lf 6510321741) (lf 3359055) (lf 1153035863346249742))) (node (node (lf 13355835527) (lf 117111478853765) (lf 136904835899561) (lf 1966275)) (node (lf 1253525) (lf 8707854109071898132620) (lf 16712114389) (lf 136351656640566)) (node (lf 8191075032088930599054) (lf 1777863) (lf 3162371) (lf 765699906710355976)) (node (lf 11289920813158002606098) (lf 1827023) (lf 3318163) (lf 1062953976402378814))) (node (node (lf 900812294652502148) (lf 15503843527) (lf 8389501035) (lf 11275534360)) (node (lf 10671562903) (lf 53331750412365) (lf 2039929) (lf 13691224140)) (node (lf 1466531) (lf 8120967257) (lf 3326229) (lf 9002947931467330224136)) (node (lf 1098979476094877844) (lf 843877) (lf 3277173) (lf 8707718980185845383210)))) (node (node (node (lf 1138823) (lf 136901614182553) (lf 16443580645) (lf 3441023)) (node (lf 5301723143) (lf 8560262142083443753096) (lf 140203773452495) (lf 16107421726)) (node (lf 7969822186296669536392) (lf 1080987069898670280) (lf 17114816747) (lf 16644014200)) (node (lf 1044936279962468488) (lf 1007691) (lf 3178821) (lf 1153019370537369612))) (node (node (lf 13221601413) (lf 139650796011678) (lf 13282196222757368004680) (lf 13423370312)) (node (lf 1225023080049508360) (lf 100344827939109294114947084) (lf 9224480056519836713138) (lf 14228455508)) (node (lf 1319061) (lf 729159) (lf 9445881521099733975230) (lf 140751447679056)) (node (lf 11476983951) (lf 8389369933) (lf 3539279) (lf 765702107344224292))) (node (node (lf 4899151881) (lf 8412670172896167502018) (lf 136904835670185) (lf 1335420)) (node (lf 14295441557) (lf 100949364644900102929465414) (lf 8523817079) (lf 113263120072776)) (node (lf 8191210140077751713934) (lf 2023635) (lf 3293443) (lf 1062937482117349384)) (node (lf 1515699) (lf 12986944728738600517712) (lf 3490145) (lf 1099008062188847212))) (node (node (lf 11476770955) (lf 57729259970569) (lf 131957302051044) (lf 112160387203096)) (node (lf 12282159251) (lf 6510223439) (lf 13872496543863466033208) (lf 16107814990)) (node (lf 1324114368157466630) (lf 8120901657) (lf 3490073) (lf 7674485122781442850828)) (node (lf 9076653869361651925158) (lf 1990885) (lf 3408249) (lf 9003074050948594499626)))) (node (node (node (lf 1335435) (lf 1414197357364789290) (lf 15906676933) (lf 10939990040)) (node (lf 10671480967) (lf 5302214667) (lf 141303419363565) (lf 9150485867354883948574)) (node (lf 253979) (lf 1990867) (lf 1711436586065756252) (lf 1117002667073142856)) (node (lf 876587) (lf 1810635) (lf 3342661) (lf 8707800028486463782924))) (node (node (lf 7231862348606289805445) (lf 1663171) (lf 1621361843598295112) (lf 13826023502)) (node (lf 46730922074131) (lf 130305886871693) (lf 68727597867093) (lf 1376380)) (node (lf 1810573) (lf 974931) (lf 141304358969585) (lf 7674476113383164837896)) (node (lf 16040583311) (lf 14832804045) (lf 3473749) (lf 828755800662409258))) (node (node (lf 110512261111943) (lf 8412670172895966150788) (lf 16846266603) (lf 17047249022)) (node (lf 14295408773) (lf 131405666967755) (lf 16712130803) (lf 136352864600136)) (node (lf 15100813465) (lf 2023575) (lf 3178761) (lf 6789167505832317108232)) (node (lf 16443138213) (lf 1585320401457315920) (lf 3195235) (lf 9002776810074652622884))) (node (node (lf 11476885643) (lf 99135754527523827993837576) (lf 1957999) (lf 16107372568)) (node (lf 1253401) (lf 6510223433) (lf 141303956283577) (lf 123159530176596)) (node (lf 12282290311) (lf 14564368537) (lf 3473695) (lf 738678309214519308)) (node (lf 9076653868811560468630) (lf 1892515) (lf 3539321) (lf 1153055658985029712)))) (node (node (node (lf 1409392645) (lf 4228309023) (lf 7047274535) (lf 13087522846)) (node (lf 1006739465) (lf 15772278987) (lf 141303419314385) (lf 927828392979054622)) (node (lf 1269907) (lf 102762974726248130400632900) (lf 2089087) (lf 1144027563506499662)) (node (lf 892971) (lf 1663131) (lf 3457353) (lf 828750301896310798))) (node (node (lf 10134560903) (lf 97926681115943859833552900) (lf 136904835915945) (lf 15033720928)) (node (lf 1243039678052057092) (lf 130306960629901) (lf 13724936101522781798484) (lf 113261912113206)) (node (lf 10551960982613777399830) (lf 974871) (lf 141304291852528) (lf 720654014831771656)) (node (lf 130854635782286) (lf 778319) (lf 3424599) (lf 1098971778305130538))) (node (node (lf 756688309476966532) (lf 5302181895) (lf 16040943819) (lf 139651063988348)) (node (lf 2080563219) (lf 8781650092566125265038) (lf 17114783987) (lf 116561923440716)) (node (lf 417827) (lf 5973385289) (lf 3178773) (lf 7674674271766769500168)) (node (lf 2007225) (lf 9445746397716005191888) (lf 3211625) (lf 1153035864822644772))) (node (node (lf 5167489035) (lf 114912455614601) (lf 140203907735783) (lf 1116976278794076184)) (node (lf 10330428896601853558792) (lf 123709085573321) (lf 9187586568371679461560) (lf 139652204838996)) (node (lf 92919941079177) (lf 16711885001) (lf 3162419) (lf 140748226920460)) (node (lf 12416639129) (lf 1990851) (lf 3391869) (lf 12416639129))))) (node (node (node (node (lf 1138821) (lf 12416524441) (lf 7315693637) (lf 3359103)) (node (lf 112159649513604) (lf 8560226109437932765320) (lf 16175194319) (lf 113260301500446)) (node (lf 6789122479188201341064) (lf 132506252353741) (lf 1040507) (lf 16644964472)) (node (lf 828755251310133384) (lf 761883) (lf 3522875) (lf 7674611223571009454092))) (node (node (lf 13221568645) (lf 17114325175) (lf 15503777959) (lf 12214362166)) (node (lf 106505) (lf 100344827939109294114947140) (lf 1153054011731804368) (lf 12215189558)) (node (lf 1319067) (lf 9003002018649834406036) (lf 141304358985967) (lf 122606285078542)) (node (lf 892965) (lf 8389402717) (lf 3408207) (lf 765699907515662356))) (node (node (lf 1122313) (lf 125908377247941) (lf 136905372803273) (lf 16644333688)) (node (lf 14295441557) (lf 8707854107422429315212) (lf 16443547861) (lf 12214829110)) (node (lf 8191210140627843104918) (lf 2023641) (lf 3187075) (lf 828750301493657608)) (node (lf 12282388627) (lf 2089183) (lf 3375457) (lf 140750240350270))) (node (node (lf 80396297311661228071944203) (lf 13893165191) (lf 8389501005) (lf 900812294651969560)) (node (lf 10268893319) (lf 5436465229) (lf 66528440295481) (lf 139651667968076)) (node (lf 11342749829) (lf 6510288921) (lf 3375385) (lf 1153035862943596552)) (node (lf 31339772796967) (lf 942183) (lf 3309941) (lf 8560226092389193351210)))) (node (node (node (lf 1335431) (lf 4228276267) (lf 15638241477) (lf 3473791)) (node (lf 5301854223) (lf 1663051) (lf 17114718439) (lf 136350046027806)) (node (lf 7969822190145161576584) (lf 696403) (lf 139654823035114) (lf 139654620758136)) (node (lf 1044936279962452104) (lf 614427) (lf 3195205) (lf 7674674273965792755724))) (node (node (lf 11074183301) (lf 565315) (lf 1621361843598311524) (lf 13691543628)) (node (lf 3422724115) (lf 100344827939107644646129676) (lf 2007157) (lf 15033761888)) (node (lf 1319053) (lf 974937) (lf 9445881521099197104318) (lf 5239505895649074839560)) (node (lf 12819193999) (lf 15101305045) (lf 3375445) (lf 1062939682751217700))) (node (node (lf 9740205143286557491204) (lf 7822338331541218279556) (lf 9150666052579048063176) (lf 1015875)) (node (lf 1220741) (lf 100948774286038799349235726) (lf 8121147447) (lf 116561655005256)) (node (lf 10805829785) (lf 1728663) (lf 3318163) (lf 1098966279136378888)) (node (lf 1466533) (lf 12986944728738600517712) (lf 3514795) (lf 140753327358060))) (node (node (lf 13624254603) (lf 57729796874249) (lf 131957302051020) (lf 113259898847256)) (node (lf 10671546503) (lf 53331750395977) (lf 13872496543862660726840) (lf 136353267253326)) (node (lf 10847144912192639614982) (lf 15101272277) (lf 3359007) (lf 8707502790911056789516)) (node (lf 9076653869361651925142) (lf 1876163) (lf 3424633) (lf 8707746012778725933118)))) (node (node (node (lf 1597579) (lf 1414197357364789274) (lf 15906676901) (lf 13087473688)) (node (lf 13892706439) (lf 13893214411) (lf 132507192074449) (lf 900806795214782494)) (node (lf 221203) (lf 1728659) (lf 1711436586065690716) (lf 1117004866096398412)) (node (lf 128654337392778) (lf 2056413) (lf 3375433) (lf 1153035863212032012))) (node (node (lf 2617319431) (lf 1613893) (lf 136905372803303) (lf 14228414548)) (node (lf 46730922074117) (lf 114912724033677) (lf 66528306045013) (lf 17047027838)) (node (lf 990879889287708812) (lf 679959) (lf 141304358969569) (lf 8707493781512778776584)) (node (lf 104465014505614) (lf 1810645) (lf 3490133) (lf 882798996190953514))) (node (node (lf 92919001325701) (lf 1630279) (lf 15906726091) (lf 1144026468625399884)) (node (lf 1237015) (lf 8781650092566125297862) (lf 17114800375) (lf 13422788680)) (node (lf 123156108132504) (lf 9076798002143725928598) (lf 3293449) (lf 7674611221371986198536)) (node (lf 16443138197) (lf 123709622460577) (lf 3309923) (lf 1153014974101405732))) (node (node (lf 13624500363) (lf 99135754527527676485877768) (lf 69826438291535) (lf 136349643374616)) (node (lf 31337759301653) (lf 114912858317001) (lf 9445854497302812360920) (lf 16107864148)) (node (lf 15503646887) (lf 15101272265) (lf 3490079) (lf 765699906978791436)) (node (lf 1515577) (lf 1990891) (lf 3187075) (lf 1515577)))) (node (node (node (lf 4630683653) (lf 8523341879) (lf 16577798375) (lf 1144021518340046878)) (node (lf 122893) (lf 13893197963) (lf 9445818464107210014928) (lf 9150539910550412492830)) (node (lf 1269899) (lf 102762089264516544363790356) (lf 14093884496544902529118) (lf 1117009264142909524)) (node (lf 2885984269) (lf 2056347) (lf 3391821) (lf 936836692953399310))) (node (node (lf 11208302727) (lf 117111747322053) (lf 136905372803301) (lf 15033172035)) (node (lf 10268876947) (lf 8707854109071898132676) (lf 16712114419) (lf 116560447045686)) (node (lf 10551960982613777399822) (lf 103367511432038938879508502) (lf 141304291852512) (lf 7674485120582419595272)) (node (lf 130854635749518) (lf 1040479) (lf 3359067) (lf 1062947379332612146))) (node (node (lf 900803497552822404) (lf 13893181639) (lf 16846250155) (lf 86871619387416)) (node (lf 2080563207) (lf 8781650092016033906830) (lf 16577880247) (lf 123158993305676)) (node (lf 1351843) (lf 8120901717) (lf 3195157) (lf 7674728314962298044424)) (node (lf 1351829) (lf 8302034753247350751392) (lf 3309929) (lf 9003074047650059616292))) (node (node (lf 5167489029) (lf 114912455598217) (lf 132507192058063) (lf 11275583518)) (node (lf 10330573011789929414664) (lf 132505178595529) (lf 9445854497302006923448) (lf 16107962464)) (node (lf 128104447402149) (lf 14564270233) (lf 3424567) (lf 6272631652368769122316)) (node (lf 16711622839) (lf 8929278100447367282850) (lf 3416479) (lf 16711622839))))))
set_option maxRecDepth 524288 in
private def p15952 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x5840bc43e387860f8a1f0c3c307c10f7e1e183de87bb0f0c1ee432986220ca2192c31106490a8611a82a0849f08c412742518462094216cc3c505b109a61198268832f058c0cb42db878a0b6a16bc3c505ad0b761e282dc85bf0f1416f4533878e14ca295c3c70a5514be1e3852e839705940e5480381d2200a0a5c3c902951fde1e487f6828f0f240a3414987920522296c3c70a5914c61e38530906b0ddc44344dd89ba20d203bc16300ed201e1bb880690570df422384fc88fb02cc09b43738a1a142c23e843710560aea0a6c3c902990c9e1b983b70622034c193488f82760e3c1674327898a0c9a037c3670776040c41e806e911b0a5c162488b878a097c1ab451d8a3a140c2a08515088e12bc27e48898b0615c2443c3c307620c0c1ef48858c06168e2e785a2910716943014845878621122ccc259102a09cc2cc859e9103135c105887f89f613fc25f843687a30eec1e8486781b2219a43ec5ed09d5217e0fe885e90f70f0406c813c90f30ba4435459b8be2166a43bc4750371181e30483bf0c0e1482414c3c7105121d628383bf043e134c29045e98bd221ce198832f022120be231882e90e3133c277486f879208ac0a3486d820a165a18fc30f063d21ae12c82768a9b000c2e2854c8e870f043a1486981b204023b1c25f0ec516de1a981088b4b173c2db455b8b16156a082c6090b4903f6082833101f90c8e1888322884f0c4421348678a0a133443145fd89da07b60f685fc90cb12444054863844204461df811090c312142a1484d87760e9c281884c83db17fc2f641eb83d60d540f64111822204f242fc0c701d221761ba810a90b70c3c25a832090b30dec424c0e903fa212242bc5b1026d1c8e26687228b270eec1b283a70b25208e18888228b0717fc2c14855861e08e418e448b891613822f5c75b0bd516e630485b9067d138626e84e107fd2086188882090a70c440638375064d21461e1830906ee0f722d5c5e30b55213e0268102909b14843ae83d0909701ac00c4849818a042a423c5030ea521161d8830707b9210e19d80fe9083013407f483f86c60bd41e747438e8603642e8813d0af3162c2bc457f8be215fa41ec5cb0ad317c42b4483b876620c241cc5ff0bfa145a3b1c48305ad15be3b1856e906f143428583fe906b0c5428584ac90670c441da832690630c441934323847e0c8a417c28f058d201618883228b9b173c2e6443f900a0402131c3c704561214298406584c60d5a031c063000a019221bc43f086d20b621481f709fd123e245848f07fd20ae25f84c307fd20a6242852a902f141428a47658702042a2f4c3bf0bd11d8e30485c68bd30f442e386090ade181c2f4473f877e1cfa3afc37d088e13fa3aec5c70eb7182430347578b8e1fe23a9c3bf09a6088c290474386ce0f4239fc3a70ada1c8c2fe832f0bfe17241e8473588f21452392c5ff0bf916662ff85988b6717c42d94723877e140c2b685210be717f42ff860a8bd304f419e85208bcb039408545938a2a0f4423cc8170bf910de26b83c7086e0ffc28684790a5515de2e785768b2317342e785f28adb140c28a4473878611ca2a9c371076e0c92213c3b5047e0c92212c427084a0d5a27cc01d0ea606640d381a50eae1d8c39a816309f1153e2f985458b9e15b222ac1630b210ad622a82b487af0d141a383d68a030df422684fc857b17142c942b5856a0af41d0423b845e0c6c11d44f980da153a238c37106ad105e2a985e8857713e41a3850084ab1514001401d82be105c0af87230e4a077c3a18255003a007c39a875f05761d8c0ce85e485770aec238425582be1c8c39282550ec606a40ce87350bcb1d5c09ac06d026a04a403b819708be0e8212ac1df0e86179439a802b03c2073c0ec87650eb61d7412a847105460aec3af84090bcf151c11e44718e461c9409a812908ae11c212ac31906361d7c11882bb04a908f61178409063608f22f2c19b0eae057c22c819700e6027c39f441787d6105c3b181a9033a1cd43ab859180da065a2bec5f70af9163625e80bd05930b242f34045808a0d5a2a5c23104a9151e05784a902ba16342c885470a9615f42b085e5038a12ec0fc80ba8af717dc2bd45d987d2154c2ec445788aa115c1d04827846200cc20d8250904b0fdc2364563846200cc20d82528a9f11640cb42c98a9e158a146c15d03ce0a3400081c485870b241ca82c290470dc4410c3b7064d11860af8033083605aa03bc46100ee065a239c3af06de0f7a237c46f07d611ca40fc6090add0f5e1e183d907ae14ac1cd82d68b3b178c2ce481d87860c441b7835690370f0c17c829705b1051608d814488bb116c249412182420534091c12300310a3620e816e850f0a341a2828688b7117422d83a090330dfc08645b1823a047c00c44358b9210ce2ff85b087cb10d41f28432902f17fc2e4481585220aa2409c29f05bd20461e383570a4a0e82407c207019a0432406c3c504be0a5c17b82d890170f0c17e825f05b9202612f83c305fa0b62403c3c306060ec41ee48058ade18242b34803840a0e04087480187820454283813f022314842bb85cf0c21041e0888349020d01d603a8196824303ac090814c8fff103422747fd80b60a223fdc36d03f213b23fcc3bb06b60e8c1e847f78236051a1e6c3a507760bcc037c367079901ae035806f0741) (q (ReplayFast.packedGroup 6 0x4424a3c0c502ad05be1d185e882b300dc0b74039807205624a2c1fb08f923ee1ad88fa92870ce429049418076026a23fc37b07c1099623f826505ad0a06140840f004e094a49fc155117516861ae85a0927b0d8c17483ce884f0d8c213493b86c605b249cc66b064619b22b7c32d06760f3c2b7813c926f031c192491386b6244a3efc2f907b91f563ea819d0fbd1f863c281a90fc101d603a83a0926b0ebc1b783e092670d941e8493187060f3a497c34704c524b61d283ce8b7b0d9c17a804d02da20f444d40338b7a10c2017c02f00660c9221fc505087d109e1d383ce871315d42d585730782023c12c833f07120b3a0a4c36d0201048e1b88426805300a4016832481df03ac0a5814901de048a495c4e10a6114be1db87f701d6046c1a480ef029204dc1928069005a0062245c52d091614ba1c6c51101020e32494c36707a1249e283860691ef15c4465489191ee22423e8c1a70fa12496269884c81d703ac3fb4923873614ba43fc0ef10fd245e1d889168b430ea411c85a092430e4c30141b1832e06c42868532887f119c28b442181b210fc43d441f8842107c1ab46078c0e0f3a48fc239063d2476441856c8fdf119c11c87ee923717341e7459189da16441e748e9847223a248cc30107c5245e18383e28ed30ddc1f045eb8ff6154e2f58874848b1da4053873c81a309140688552922b018c39d46078c0e171a489c56f11f5244625a84ec86e7135c29683730a61243e3928570921b001c02f490b8e4a1452484c5d90092000a483c4e31201241617d82da920708d41d04901890a14c247fc31d11fb08dc16048fb87460f3a47cc48305ad23de2b787f891eb12d42a748f386aa0532478c7f911df087408a85c7103e22422f4c1150442141c2f4447d82e206220c6c44d03190ad6047813a8533045423e412585320ee416082bf024a0ad2246c44905751226246848907fd16b6295852d08ea086c2d682d28223038408848ed8bf61442475c08f112d168618e85a1056123a61d488150b420c722a8c7250aa1239e28285948b5b16b42bc813e91cb134c19f860c919b233409d4605843617e22c3c2170b0e18122fac5790be9238e103810691c3039c030418b82e2062a46fc25f05ad20ce02880e7021109c61da8833064a12bc11b8270871b0e3415648dd805a093a46dc35502152366047813e841b0e04224820d09fd235e0a680958122025400c48d585f60a5c44748d38a6a234626b84fe8ba7135c2e948cf89a620fa2a5c41b0a95043e072810e919b0cec16748c7818a231a465c21d022a22421a6c34d0741232616982d106760e3c09d48c78416041a462c03f0311230e1a882de914f08a40a342b386220e841928137005a0acc4534023804604da460c08f0b8111f6110887a80f301e423e48bf852e121c16b48bd8ad2173a16cc2ff05b122ee18483b306ee0f7a45cc11b01e208940a348b784b2023c2e7859b04ed210e2cd827284f309e413b831b1085228e1b584af065208dc13c88a304e522d61cd82c69167009c02f4111822a0442458c03b00bd22be2d5857480cb010c03248ad867a13b2455c29907fd137e11285f8862b137c0e4831491530e3428f48a780d6021a2ebc36f0bad229628184cd0a3d1ffe18e82570ffd0a2e187828b050e095c11b855108660c72407c02300bd1ffe11b828487e710343ff83f3099103b6076880e8537020c14d45cf8ae616a42e7454f9136153c3fd48a3867613a408148a18042021c006805e913f141c266852090e307e443842d984be0b6244ec08300310a6e14d82c09137036c0fc810291331334426489784b20b3a44ac42f0b7b16f42ee45d5804e093a079c0f30ba9223e24382da91030e8c25a87f9086b10d418e475d8eba0f422d0c5a10b69215e1d9885690ff03ac00c4867899a20fe2818520901f071c0584801883209423b1c29705ad18261d983de8223141c10e81108bff0e3c16745f982e207ca138c27109d506360b8818c84e30ce413842cd85220b322fbc28f08c60b122f8c17103d517be01180270649178e07985e180820d5a2ebc3af07b9175607680188ba714d443f45cf877a223a2e2c381110104861e481208b87045443344378a6a10da2e0c2211001162e17f876287ab0eec41f41c586ea203a09fc3c1027d05b61dd83d482bb05740e2415982b205b2167c3bd059d0c861878320863b0c3c18e43d387760f4a290c3bf0a41050e1e0814282770f0409d414187820502291c3bf0a45147e1df851e85a70ef416942cd877a0b32168c3bd05a1161e2c585868727173c1c945bd8bf216f22c7c5f90b1d157e2fc855e80cf178c03345a18bc6168219fc5f1067d16ee2f885ee8ab317fc2ac459f8bfe167a2cac6090b75160630485808b1316242ca45578b8a155a2b0c5e10ac10fa62fb83e884ab17dc12a43e98ba60fa22dfc5d707d116f62ea83e88727170c1c945bb8b7e0e4a2acc5c107250cfe2de833e8aa316ec19f40678ab2019a001c551000515262a4800291271334431c507022a218a0b7c15902dd2246070813d878204f2443c367079f0eec1e7432386e20ed419148598236053c07281468ff7133c3fd481382aa21622a9c3110aa508f600f823c828b0f240a244ad878a204a126c2310499094e1188252862b0c54256407582c601d2058c317016105ae0af816a82f3) (ReplayFast.packedGroup 6 0x2632404c8090a0a0ddc1d680d909ca045444982d90dfa1bcc15282fd0ae20f7409d853d0112121c4054809875a03641b6889312ea1bf436c8603096a08e442d42af92b60abc4b342d9878224b2157c237095e0dbc1d982d908ce08dc1b783ad01b20ecc08a850512ea17ec301881f0b4604ec04489a310c2020404782af051e202437649a388ce08dc257808113460b8417883dd0a721b4a16cc467075a036427285050a2202042fd86031346207c2d182e105e20b9c15783dd071e0a3c29e887b0276022411086d905b21bca496c291011e0b9c4c7813b066615642b848618a7221422b0c44b094515262a48561017109be13786728a5b034c27644ef896a1452137c70304de07e436086af03ee04e427281710b861c1411381eb02ae089c15181d1125a119c2a189a089db131c41042a78a5a2184299426f8e06170c3828505022a0eb406c836d08ce10fc2fd86030c02207c2a285bb027604040818089016609bc14782910dd6124416f804d04be1b42137c5a3022a0f041c9830f066a1bd427684ef076e12bc41183290da208dc13782a68b6b16ac2da495f84421c12496c4851259113e1fe83f9046a257a20fc41f089d0fc61f883f502c2057c22781889363038c00c42a58782045428282a4935f01343a849ad80c61d4202ac11d00aa063a4d5c36f1076200410a425184fe17bc12842b188b2065a155c2ab07060ac22fac7fb0bea232a4d4c347069207ba4d3c08f059d1f0e4d387c287ef0fac1fb84c8934f1ea407d874c81e703b427180f3003205d40f949a581b20ad24d1c3ad0562221428848ed8a0a239c47649a188de1f3a496c4e30a6614344c0817108aa06e2473c3c111cd0b96172892c933b0edc413c823104d099e13382de9333154c27542ef851e0bba4cbc4cd10c526561788259131d231628188c510cd25d61d6843e8127024c16e80970031249e1db8328918b268c305411d823a063a42dc5a506390476462805e81db047407644358442227a1e6c4b5132d0e36233808105590bbe17f897480df0f3403786ff018a21641d282f3124e1b0c2678365079e172c2dd814f0e12268427681f70d6217944b883750da610d437b406f8cea1bfc42d86d3009a01bc37b80d3074a1b4c1b282ef079e172c2b4859b0b92013403786f7076e228c1c6870880df0d941d282ef079e172c2b4859b086a08e413c827309d20cec037485b8dfe0e941b283d10b9210cc4ca80b301a61bdc42d8708932b1bfc1b289990dee208c25789950e1126664cc8708924f0d9410d8229124e1c2a4ccc4b513321bfa4cac3a51329265e281899c879b0f3438448ef81120b7a1e6c3cd0dfe0d941d2868d054613942a189a111de1b0c07489970da610d437b83b706ea031c4c285ef021a08043584997932e1c2c4d0850306ca0e941e885c913471c944ce499786fe03a43228643078e138c08a8997062224dc4b784711116106412b82610dda20dc172808f0b59265e4cb86f6934312d44d083750ded268625784b512de1bda477c6ff074a1a3437f836511de0f421e6c6750e121bfc1d283cd0b921c9421f499f807e0182152c72508660eb41af84b5063a0a944bb443585de08e421a83ce932f0eb41b283d1061e220425a8996933b119c288499b82ee20da4ccc3ad06ca26561e889950b91265e2e487250b8e0f041d681150a0a1654152c2a50a212656179838c932712d41c6c7250b3e0eb4233838c904f209c194499186ea25ba41ec83d1251218e06c8862931f0a44047813b115e0b3a4b3c3b306de259a036c16310ae01b400c498d890a089c0df498b899e13343644971818a25c24c4c08f0d11261e119831306ad261649b8375100225ba3f6c341069e04223eac7d5034e06643f640b181c602c24c1c341069e042a46dc34711b526061cb839f026d25fe0b2816103e116de1a285b692e70edc1ba897292fb00ec010806092f7031449b83b706ea25bc20c82510bde25e60ee810692ef0c3c1d4855892eb121c46f48e7822a239a2fcc22709c603a410085f88127024c2564973926e031c4b78419026e00a4128497180b6238a4b7c0c7104125b60628207021525ae1bb82fd07bd256e1d9895a92cb0d141ef495b86de034c41844938752247a1fdc3f502c2058c1fd8493037106c603981b08a9f0db42a745c58a6a171209ac163026922061ad888090e30db4438489b86da226a4a2c3c712c91f7e1d887de85370ee414d48a781e2229a2c5c3c70b1508561b782148b0b05544a24577842e16142c185770c16256a238c31108e117f626685fd0ad917960a785e492d308c41db896781a60c924b2c31304660e0426b835692c7246c3014937876e24da4b0c36f075e20124afc50f0741249e266892692bb0e8c303495b822a25661108521067a04f23fec37f046208cc22587fc92af0f1c18982331227138c48948d98442236249bc375126d255611a823311f1254e08a851a92a30e04189823309b6244e07483568a37244c09e451381e207ca10ac3af0649084e10a839104250e1628983850a3525161d9847e8aa710a44a2448186da154c438447b890211ec1ff494f8d661ab425a86b4929b023c3794411815e006c254858c82d71044015816a8847045443d418588220614012816a82f3108c0bc494b878e0f2432a82210c391c9e047872692930874349411189a6))) (q (q (ReplayFast.packedGroup 6 0x23e41dc85c70eb610d4079882f04e2172c2cd836505ea07142fc86ac838b138c1e3826b03fa03a4062831106ea24dc0e2810d0492178c03042718a0a171c3ad8435074e172c2cd85bb0b921c94062836509ca0f2c38586530caa14fc37e82f513220dd427684c1095e09c423d8511085209ea079c50503fa031404180850b2612bc25a89910c7218dc07986fc838b0c441ba8937038a0d5c11b804704ae09ca13dc463094101f648580c506ca01f412f87f90dae048c37d407d8b8e1d6c47c890b03fa0314076843504f603a41dc87090dae1944326807d0e2109ee2e3875b086a03a41dc8505122223f441786f70c6e18e436786fd00fb0c141bf881900a6016403e8809003216c41cc839b102209ec14d482f8a0a0e9c2e487250b8e0c3c25a888111ce144411b882e922314140748083010a247c271859312fe12bc25a89910c722444367491f8db2194c32a89119032014c00c490b879604e40ab44118ff21042482c4790a2d23fe14b82fb058923e609c83cb02ae03141b288ff0d8e23e44658123103e1b5c2e388f691ff04e41e5815706ca097c2e3881f1196141447f88df0d7d23fe28288fd932212bc2c948f98d8e23c437d48f785ea05b245fc2fb117d23be04488eb852e24120eac17103aa07aa46fc4b50b25075625781d5133100be042802e82570ee4059812b11fa0c7a466c08f119103b606180ec85ef0a5c17b88de837f138c0b881bf118b06c40dc48ad8aea207c2d585c712620b3a44ec2ed074a0f3c2e3881f020a0a4404788cc85d30a5c17d88f8853b0ba414e893c80af081c02b484b869e039c425489381c60304084486991961b0a41ec06f0dc120c64cb870a8837106c1294421884221a41c3883c864b0c944008830911705940b081f49113016c372484784b20b8c139446d8796016a20ac41508d91d0e10e874289d718342dd84ea8e870e9c3a1484391ce0a3c162483b911208622dac1fb0b5103261af89108163227442b405187720314103810700ae01442d881370162227202bc0570192041a2d9c4b5102d0a9e2718227054d091e2638247065114ae1d8830707bd0f5e08a88d8878312441e040f3844e03ca017c2490bde00bc01a439587ae120c1808395072e0b5c1a8852a8b5305c4271822703e516461b2825e8b170adc09b4521847e24da270c3070a7912262d2828f11fd11c61a583a0879b0eac40b43c187620be44b2876287270be41ef42dd848e258214fc2f512750a7642185ca84bf0e9c1e840df86ca164203ec48510b5019619888ac80b7037c02d806506f6031c0aa82a3126e0ecc1ef883b083209444bc406580ca037c02d81550766045440986bf043a0384267837b07be01f436783690dee0b8409c83010dd226241c4814280fb055445d86f680cb037c02d837b076605541ef858509ca01f4409853d13160c0403282210782045428385210c160a944bb82910de1019638884b506120c0436c86f304720cdc2da806481bb08e4032407d80b6037c2c2853900fa12d4384407d80b6037c2c2853906f60ecc0aa83df05c21c2435889710102119c2d086d280cb0d7c1d4831c80b71c0c06f807d00b61b041c980650dea0a9447b406586fe25bc26080c509da034418883c701c20eb4320863d022a141446582d90aea1bac2d5825f09121bfc2c582ff053a0a7c16e84e100ca26c406e439380b61b0438183ad0e0a211c305872507260f3437a43938e06016c36087050446037c03e837f075a25bc25788c480b7037c03e80c500b61aba100c0c5072624da06ec31108e2222c12b80dd0dd501f638183ad0c7e18ec06f80f507821b441b482010d82133c07085a90dea0c3c11c84b500fa0c7437585af0eb616e437f884704ae1c14241881f01c2045410e88e702860a3c47745a98d820dd44b784af0a0a232c4858570840308043574549876e0dd44c285ef0219080606f86d106d21c0c1d682a304021bd411c84b5063a16cc30089750e0508061db8375018e26142f7820087270f1c07484e303fa11c413d881885df1054126420181d20804086405b81d2016c100881884df03a40fe810c81bf0bbc13740dd8522023c1c9407f899a230203ec3a906be0c3c17382910782096411c83370b4e16a42cf8433067e0aa448f80dd01be01fc03e854885fb0ddc17e83dc8847138c113842290c312bc40b42ef855e0bbc33a439385ce0b3a177c2af05de19e219bc2f1052223aa177c2af075a0ecc1e081150a0a24b4430867b099a088443388930b82184419b808f07260bbc337492d855e19ac17882af0102119c4ba86030b460aac11b823912ce19c248cc36f107500a61b7802913552196040879890b7138c11385329013138c11389008127097c049418782e207ec0c344238a722402157c0d907660abc08a88930e22108c40486d6884703641d98422901321843844423932a1bc41eb8708855f0ecc157880908460ecc43083ad01b2045428282d910b60a942b8813b01122194376485b81b20eb4282811505b21ba442d8571120f1c944ba485b822a036409d808910c90f5e29c8483060224641eb83dc8847045406c89750bf6207c465813b0112108c25a885b0ded108e08a80d912ea17ec40f813b0112108c10d88cb0c0616941d6836d120e1bdc18e82390da5241e29c885b063a08e448386b890b71ab435f880b82e2) (ReplayFast.packedGroup 6 0x264427a80c685ef0bdc0da880c87e305940b081ea87df053c0a2433b80fa016a16fc22b013214cc1cd839f05be0d4c0a640e3875612d439140c181c6030419d43dd812a06bc07543a1928a195216ac17110161214462407580ee116403a4207841212320a1c11b114d01ae26780e1043a0da4047811500330e240a140138b0a14e40aa83dd078e031400989810031015e02d8706803303140aa837b0d62081c4b8896d00ae0fc432282d4802703142c2853906f6055400988330d61004e1bd81550b0a0f4c1d985390026031440983dd078e1ac4103897112da015c288898307e2038c22d8019126e0fbc1fe83f9046a13240e5845503ca04a40be83a10a52149c0dc4013802625c4358401380d2020c08f8017002a004c00380c5078e0c2c2bb84ad0a4e01ac42585310fd915de06283530b6e14c64b682d28a23031447142a1875a0e32035c3c70a4e01ac15083a089d70f1c48944bd8236187430d85b08927039c2f0448384561fda038c0710236026a22dc2b704fe25ec12742d58766055407382d510ad06ee0b0816303750ae615c846e85ab038c42542a188b60b5415042cd899a13ac21a4105820a1d6c16683390a3d11c607481ee87270ec41c9446b88e2180a22fc507022a08842bb443b86ca2262212c4af03c9104e1d9815107c10f9e28285870a290f7629b858487af08ac42c43d386f618221c1c0e506e7031419dc20b0ec90b2611282c88203036c0fc8100866303c42da432d91e614ca192c46b07fd0a761b1825905390c362f7832485f70ebc2f789aa85b712a4057858c85a70034003806083cf0034003805c82b3079c0ac42d186d6213a03cc59f086601e2164c0f10132094608d814c8217042c4708106818f264449b8419018e0edc1ba8155020e094423942a9844a216214dc0af063612a405d82c90979057600a8009010d05662bd857d02b20f9c0ae40798472124c03c82a884ef0454070821d028503e61b5833b01f209da134c45f032d09861e4811b0d5908fe1b2816c827f04143ad813e842f0de41d983dc841b0e0427d41d783521dd20d9c3a505e60f4a09fc2d305a20ce4454413d82a222ea095c1510fed03ce1bc853707c1025e26b85350419009e013890b053e1fe404b85e9074e1fe4288812a812f1b6429086fc804f00fc2e3881f03ae03cc26b890b119604f409f80e9040a06cc1c08957040a03a426b8297077212442fc822710b6025c0f9850b0a1a03140bb810d07fe01840108027058e130c20584fc827f00fc2e3881f03ae0454079813f10d1025e04b8266827f135c24185e30a6a14c4044821b027d04f631280e909b604f2079c5c7103e045448581d7007e0e1c07980e909b60814385829705f6121c16d8089027e181435b41b3901a0bdc0d981b503e5075e48585c7103e01f446586c5105e01f41c3870e807f2064485803f05da0bd436686ed0a42111c14d87570702207c46586bd040a234c464413d840a25fa01fc03f065a242c40c81d7027a171c47d88d8827b045426b881f0b02232c09e86bd01ae081411381ef0de2070c282821683af086c10e86bd040a18cc31a83730dd900fe440890b007e04ae47d83d3053e0e9c11f86fa807f2064196821b043a045404784d712160e041dc85c70b92207c08288c3107a10cc09d84750a6a035c198833b0a662514167839907360e7c1c18811064e1bdc01f82610d8608144bf81ef07aa20dc27e824103ae104c086827d057d00fe10d821d07960c3409586c309ae0f1c1c0820503e6043401f842504d10f56221843b106d0cb6485832d07ae233447d88730e32148438e83d50e2521ce08a850710e605b246cc6e90a421bc41ea86cc919b0cb42e388c9870e1bca1ebc2210de50cb640c83d711f60cb411083270df90f5e047890b1032171c40f82a50436045446583d702761b2406b84db040a07cc0b886b69187041440f88cc915f074c27e483d811e207c08282a5043614c423a88c8903301f440c82ed0ddd206603e86ef11022064485807d043a1b14417c5f90d65206640c807d0ddd206603e882f103220f2456c2ed11030a9441ec5c7065920be110870e9033207c1eb870e89270d74249427986d609e2159c3b705650e2617583888bff0d7c47a43738a6a0dca2ccc2e30b31105620a82c087ab0e9c1ea456f918614c22a4c221022a023c17688d90ade22b21c3c1150eb6207c2838958865b023c176854902da0e1c1c1832d027e22bc4d345bf8502009c129841909f9152617683d3054a171a28ec49d09320b0a25cc5030a2d11c62e6825e84cf0a5c133443f8ebe0df428e43c5816e03fa17fc4b3097216fa152c105103e023c0a0c141027e0cec2ff427b878a0a5c17d84710ec50716059882281e7232c364407d80fa0f2c09c894680fb04e41e5815700fa0f2c41e83651032171c40f88cb0b9203cc13d81c50d8d09ee4658725074e10fc28286bb105e237c36e40f386ca20642e3875b086a207c46585c9022a09ec38886550dce1b2444e82a501d203b40fe86f301e6121c2a480d105fe024a417c1fd01d208042a4481984be0f441d286e48d5b0c4c48145e3890623aa288c6fb05ea08fe49b823f0dad13b617a86d285370bb4374427b886a194a138c3a70ad903ce21a86fc80fb0d9403e88f711f2242c07985c70eb610d438881c58bf21ad2079c07d1216)) (q (ReplayFast.packedGroup 6 0xed401742d583521e02167c3eb000e065a15bc2e707190a263cb81a90fe50a1e34882778d1212d4347426b89220b7a07ec22b0922026407e82df0a4a0cb2130c313089d08c626780db0b7102b62e8855b0159080e25a807e8283089c27182d4820b034c49340178c42005c32240af86de25a203fc5150e4a21f200bc0af0c9218d40a08655002e01fc1d983c300160c4c00884bd089d005e3248655099a19041b282ed0caa141c1fc8017040618c41d282e50c0e171c10d821f020a18a423a8171032e06e2101c65507f20ff41dc82030ffa185c287886304c21872101c3f9002e065c176862d0406141c303893d0436087c2e386290eb605c443b851e8283050432085390c6a002c00885850766185c428862d00be0bac02682310c620c1c3b342318c6a14e41d988510c5a0bac12c85850c2e08c430e892f082508c608a80d9131d0506057863505da080c0a087fd0c5a194432482310a0a109c2e48725126e13bc31c4141840618d417680af0c9208c41198617110e05042e48047009a18b42258289050e0dc418286390c62264c3284203874e19420a0c6170c6a0bb40578649002e004444385cb0ad2226c31481fb0b5203c404d880a815f050413582cf0ca20e9c31086170c6a0bb444385c7103e02bc31488cb0c3a098c32240af840616a405780d70c3a045415a426b85b618d4167827702820adc1fc83fd0c62194428783a70bd209ac30e42db859e18d417683a50282185c44385c70eb609dc15b83670a92187443a862903fe02bc31042cf84ee190215bc6190cb60bb41fc83fd064e196447d85c7103e143c32e82b70cae0ee4130861f057b04544d242b785da23ec2e4859f07460e32135c3b904c105060a082770c6a08c432082ed04d6187407283a10a0e134c10f89370c720d6c4ae426b8c820bb410e888082830e0413b8635062608cc00b80110c8218a407484eb12a209ac1d0894b0c3a026c28387270282009c3184141874a0a4417683bd022a023c0a0889d0656156213bc63505b60af432883c312a218a404782770aea16ac2b881150a0a0b3c318829105ce0eb415b42db85b60af615e861c85b718d416d8651022a185c28283ad05b3036416c42db8c620b3e1518644857b0de41e483130766046c2098537089d0ade1de85590666269a151c3790a76211214dc0db11ca21d2146c203015d098e26b853504c509b606484b5079a17b2135c4db079203c44c3423d86c621e201bc0d9006d08ee1bc853709ed08be15b8526813f027c398401f91ba007c09b41bb84b208e4148884710da0b3a0c1c0cd10b9060612f832f107d05fe04c830a82fb026446a417b89b6112410184fe82d714e41ca401b92da006a0acc535101102f62628918817703941f740b9927e1162019c4b7096200ca057c0f109b6137a00cc08f003101a61c4833f07160ad2027c36b108100e604782eb04b2036445e82d0806f0dac02688b6802b003c00a809b037500c617a851a805708e42cc401f8062093a00dc0e5029e051408d84f5021100060ce80010f6e101c015826b034e1eb401c81df003e1e9a000c02b04d6069c3d6846100361ed40008745030a05f43dc87b10802107421885db03c2073c2bd857d0f7a1ecc254828c8003006c3da81a70f5a00040f087bc8037069c0ec87ac8003069c3d68461005609ac01b87b102fe1ee427483e503be17742ef87a70abe155c00d80fb000100de0d387ad005609ac01b80690f4e006c07d804f0aaa05ec057815880d3069c0ef87ac8073077c0f087a70f7a0c6c11d81cf03b21ecc2a387b4805700e43a281a70f5a118c2b78531005605ac23087b90f6e077c0ec826d0f4e1ed408380fb0ccd00ae231856f0a6204cc0d387ad08c615bc298802b03c21ef420280390e8a1e9c00d80690f6e106c18c81cf03b21ecc3da80af095203ec05d855d0aca056420b87b1097605fc05e40698036069c3d681e10f7a101418d8069057a177c05c87b50a8e05ee0e787b2817305ec0c187b10f721074136843080d3006c0d387ad03c21ef4202823b047a09b423387b903061ed40e780fb05361eca01cc1a70f5a118c01281850f7210042b7853103c21ef405c817d03021ec43da841d09d210bc2ed85dd0af6163c01c879b007601a402f899102660a8c20d87a7047a1eda05cc1e10f7a11843db81cf03be07643d987a70f6a007c18d8547047a0a8c0344001809e000405c419584721d220adc1df104d02f627487b8810f021c3bb81990ee9021e0d2819b0f5901a62b7853105b61eec0ad81990f5e04cc01587a9010e078403487cd133a073c3d0854b0f7e1f2405784a9045e102418d801f017a028c2ae85650e9a162420b8185047612ec3e5819508560fa216dc1a7033a1eb401581330f4e07844ce87bd080a073c3d982db08ce07643da854b0f6e0c6c00f85e685b71e9c4ce87bd05b6152c3db42db8636007c16d456f8352066c3dd45318ef606743bb4121812a04821e6c7250799149e4c2824e87a705541e941418b4e15c40a0451180962422155c80f00be008409b42238102119c155401981c2134c1118018871b0a441c644f592fa04da264c8850a2d03fe11b827281fb248c2b740f9914602cc07e80ff09d203e2256c38104160432246c369096a23a2061c0cf018602521c1c14f0705116e069882088b31614009853c818f) (ReplayFast.packedGroup 6 0x1b9c0a8813d02361b6419180290df9039e388830701ce1a4c0a884730dfa12d41d588170c0216ec3fd88b90d91039e183871101c61bf4239812d1232048c25786d9009a153c35b86c903c2061a071c30f096a0eac40b85fb103e239c147811501b204ec04482bd111e1bca032c53b00ca0f4c0aa83070602126c2478155017225ec1e580dd002e05541bd80b9018a224c1458109020e1fb425a80e703ba07640cd87d481bb2224348406580ca14e4071818f06da046c09e815103aa080c17083010052140c1df8265051622e406e428b8dba1ba413dc975110a0ada06ec4b50916180c30085a50b7603743fd86ba84cb1b2c36786cd075a119c0408975061e0a4415689208407140c0a8848d08e6086c433860b0e4a122c4ba86dc83ab1b5c372804d05e2020427c83010de200ac01486fa80570ea4015418f8cf219b423382bf0bf6180c3ad85a310ce0adc10d866f06021232071c151060e1234239821b01c60c1c246821b02a214ac1a28473027a063c28188670c161c9424586cf009a0c1c14e83f909f1063e36b804d060e0a7427c82eb0de10326460866e80cb14ec1e580650842063c348868508ce0afc2fd86030c021d6c2d185a50b76219c15b821b0d0e0c0410f8681019222ec239868305ce1a22064c4cd06da14ec1ec80c908b6075433f40c98d220db42668689050e0c8417380c90d0603dc101418f8796265c2104065860e063c32f8065117614ac3418345009a0a7427c82eb0d0d019630e861b060e0ecc29d83d9025e049c09680650d06013427c82eb0d0e0a5c24388ff04ca09ec19284ab12320a1c145406586da1a4428181230d120a1c1908203091603dc032418f860e14e40c784730961063e266853907b204b425b84b108b612bc0f081dd10c619ac1b482cd0852063c33244b1899a12c225bc4cd024612c643184a98442038a145c4f901521ce2101c4cd077e0eac14584290405105619b85a70b3e0ada03cc41500f2169a191c32312e900a61d980d3005204da0cdc3c3026a066c01a806c89470eb436e432186be12d41d5832081c719ec33c80e30ce1128643385f309151266349805b0dcd1086210865e8927218c348448f86f608d40ed810e891b0ecc0a8812b06920f7a245c3ab09dd11fe3378687055e1b6a23dc6d505e21b8a238c2eb0ddd11a636786d90daa1b5c22ac3ab096a0d7c2fe444f86be080a225c67303f21b02217c00d12190e5e1cb88b4885700844cf41c1817608b40e0409b90fe0512039c563058d011620483450fbd010e039809b008601120ddc08f0375018603080630702124a021c0430135109e31e86410b89015e02b86e0884319b402d8676857f0eb425c42538d1a0884385415b83c2056a016c077057e0b14016825307d611521f6c3ed1049080e26685030405107e35885f10d850f761c385fa865719c425a86768647220c17342e38e12119c370422988ce1e620f6c04d0d51059e0b3855281df03c411484e301dd01960f68064849f0ed4429415382a60dec127414b86be12d419040ef829603ba127c3b10a5614f4127422f805a08ba119c1a9065506c60d781b081970dd406540f986d203e203cc3a900f1024e119809284630db4118424585c61232051c16307b900de1758036813f0914051809e8307214c0ee818283c7048c0f18322883b0bac27c43fd8852118c1fe42cf859e107a20dc22b067d07460e881d312310b7626382dc882f076c20b402f81aa00ba20bc1dd123110561488414867f0cfc245441585c6225a065c0cb005d103e113885b07e21002206c4db03fe13f20ddc35d05c606ea14ec4870811071e18d829c82eb136c2384121844a07bc0f981c702ea0482120c2c3058a0904455440985f21d8a190c91d064107d617c888c829707340fa40ef89c608a428940eb8456052c075801701dd052e115826b01320d540a544078e6a097a200c491002e123a1fec4a307b612821fcc2eb0dd10fbe2fd84b8814b1dc40528796841b023c12c82eb0b59081610284db04190f96000883887c7013414e432588d20c921e6c3050ac10e961aa83490412112427e42d7876605441f1423586f6054c0728108846708cc11a82d7002d0c4e1d4831283af121c00b847a81df025407741a583ae1ebc0d2877a8743045441d88ca83330e843ec81990fc90e860ce87d0834f1f840d381a50f310e561d983e2871f0f7c1f183790a7902b605688fa83031d6c2e68180871b04b43fb438b81e2089446b43638ebe0df40ee84f6855b0e3c1c884c905590cfe285850d091e24aa199c16102c606e216ac1150e850b3e207840d1009093e0a9847e849b1054237419b849e0b3c12640a184fe175200ec499093a066c0508333034e007416a80a50ed5007624e8185067e1db4051801c867f061405280ab0e5d028624c849d033606940d4833f0f4602843ed433f893a061424c80a709f202943a043338f2a02943b7419b835e0cb40c2819b06661ccc0ce873686670ccc0ce80ab0f0d0cce0558794833706a40cd80a90fd10cb619681a50352066c3e9432d86561e0c0cc8788865706740d3877e86270d7442a430b8f561d6407d87e285f70ecc3b442e7896a0372080c36d02010ade1d682b685cb0dbc17d423b89ae08ea16fc955002d07560fd81d480ab001402a42db86ce1082014c3af0051075e0d381d6805f)))) (q (q (q (ReplayFast.packedGroup 6 0x1a0a00ec3db07b20e1c34782870d1201fc18980a6802300a407a80c10a7214ec1d9804700820dbc069895b12ce17bc084841703a2078c00884af03c222cc458812f00c60d44265881b003a1c3c36c86930de60db415e80d907110076431853b01ea1a3c2a786810be2007402a4041860e14e40918505005203d4060853b01c6010445d852b085e0d1414e80f71282170c36a81870ddd0106091853b0a7200a407a80c1060e038c28283b307b204bc0c2804102fe03de1df868f0d061a24343836d099a0c8422a848b061e096407b855081c71c3c37e80e30d250616282807f02ff01e42e186f880f30c3c03c41798be205c40e7818880ff0efc34782870d120db4266830f064211541d5848b01ee01fc2fd86030b7210a42d287fe82c31c1c418868c8247048c384415d85f20ecc0ae413d8766054441a8004824714e4388853b0e1a133407a80290182124a008c5ef0246004402f411f82fe02ea060c3b302a204f400240b18a0e086204ec1e1030a13f2036c15506f60dcc060820b08de0d54036809d09f901c60aa8835002e14f41bd83b300520f0c1b98813018a0c9c060820b069e0d5401e822d0b7e01c40108129010604d4058894107ea058422e81c080e314f41b9803d0182031409b839d023e01c416382b107da072c00b83fb037a06dc0288178831b1a9438a87170e3606ec38f40bf81ca0c5c05f835709e217920aec12f024e05720c3c08f05d61e7a020c297030e0b0402088b2830f07d424a840880770f4c1bd83b30052264449b85ef04fe1384400401b8d421a5c34c869d06be02040154011807a010440e40058236001400882aa801f046c0a883b300520f0c29e8261117600141bd80e5018a006a002c11b055610bc002800f0076026a084c36f08e614ac1d7815b06de00a42f78309093a042208ec6750a7619da084c2e500c6076c08e409d83c20662021c5ef0622018c02f811d007a0b3a014c029008605443468709013a1b8419d87070a6e02f6084870a813b00a4384804302aa19d40a8868d024e04bc1ed83b3013a07dc0ae86ed0a0a0af42b88725017a14dc38381f9031a122c11386f703a2107a05ec02900860544346812f024e0ecc1ed815d0dda023c38481550cea04b429e870b017a170437b833500f104ce282830f0756122c0998463108617ea099c505061e0eac25a848b11da122430140ab8dce1a1437282e70db9010e04e81f7030e02ac02180290dc219d404081f705c611bc3e181330ef5062e08a82d8830f010c1d9802907960b8c23787090dc21a3402d87070a6e1c2c28182bf0bf6180c3ad85a30ea60adc36186ed032a25ac33a81870da5054e06e870c8087062c29b802906f20e4c41a8327118e010c33a870b0dee1b4c376830f06c209640a981d5877e0a6a021c8c7064e0ecc1c782e106f20e4c41a83c30e121a3433a82530e161bdc36986ed0756013404782a510c61c8439e85fb0996010c0d7c0010971062e04e81f7005214f40f5818b05ba07544ad839f0982103a0c5c02903d611640d78835013a07dc38486750dee1b4c25a804d0d621d3c0f083f3031507ae014809d035e11640c6c18d0ce906be0148706831b07e4361412b933607aa087c8750cd1039e07485a881570dec087409d813a14dc01480ab02a2050c38487070d86133c13686f70187046c0a881d501cd02ae014868d00520f2c04e85370e0e016c37080130cea1c241d9850501560f6c0978127025a057437682bd007215c436987250246122c37b40ab906a1b4c01c83c10dd9029e365833b0d05027601480a7013a04cc0a883b30a7a0e3c15c818d046a19d40a887c302a2190c32282e3010a020c41a809b10fe1b4c095804d035e06743aa409d814e046c0a883b3026e00a40ed811b02a20ecc09b86430c8a030c04e40a78052029c099812f0a7a02ac0c6c2090d6102ae12987c1020e08b433a8747009a1ac40c686d2814f00a429e868d0e16029c08881ff0d85029e15983db02aa0e1c33a856701b2218c1978103014e02aa191c4990e1d0bc634289970dc5006608a8018813b1d1c3bc809d0f390b9e1c383ab07dd0ace3a380a70ef10ab610f86688543080c4a486c885231c44110869084eb088434442038442080a055c0ab0f1d093602686948407087c34040e782360ecc1e180af06de034c15980e7026d07561d980d312ce162c239415d87860a5c0fa824d08a6057422b4079875601e20cdc5a3044506560aa8802830f01343a6415d86961d8a0a9c8b90d85039e294815d0a5d019619186d8805314ec03280e70d1e0544014848f0ced00a6032853b0a72039c3478153027a1b5408d81510766013401486e30daa1be400f819482a704f436a830702a619dc026841d02fa1bba073c53b00ca1c34073867707a602e4170830706021b5437186ef05220cdc2d3859f0541039e29d853900ca1c3c38680e70dc604261ee897481cf1c34323830701ce1be4239812d1232085409184af083208dc36a836b009a130443183870672165c2fd8275070a075c1fe40e7860e0ecc18783ab00f222ec36a852b068a0c1c026874b053a11c203cc11504420efc281812f10f60e1c2b885fb0ab217dc25c4065876614e429d83cb00ca039c33d83d301720554170830706021b6424c86e70de6046c05d829112e6022403c86fc81cf1c441e580e70932) (ReplayFast.packedGroup 6 0x1b2c22686aa8073007c0028011001e00e436e836f0b0a02bc4ad852d095e19b4371862f0bea008c35d4039803e004400785850cda16141d986e50d960bf418c805502721414371847f09de243c15e401f802205443424015892e0052002c039003e010c007800506f20ecc1f0812f00220102021c005001e085c18083b310a20de420985850cf219ac32f84150cdd00ee366818b0d0500e600f800f000a0de41d983e1025e104c00883270072010c237803b0e21010e07a88510db2010c37e4039801e004401c804188de0b8c432403b810208a201cc00f000a0de44288081007205ec101822d0f2100e607a81ed1229007e00f80110dc200141bc8011001e161410b8413060219b437386850db61b2c43184cb0075007e007801f00221b8200fc3b310a1001600785850022003c00f86770e1e141c01c847b0daa0134002836b126a0544096868f042a0a6411082370ae615e42cd8613128609ca002c01f001e00e4387870d00221b8c37c86d5047219dc026847b000a1a3c14c85710b3e088a01cc3b310a21c1a00fc0390cf600441e58421031e19d2002c3b302a2046c002801f0e9100e601c8011001e0f2c02085d7126a0b840a8812d01ba246410a80458a0a0eb425782370a2a066c301404180720abc008800f0796011402083230e22104c1bb8064808b0ecc344841302a20ddc00289af0d9d010601c82af0022003c1d4804500861b5c341804108ce05444d0404587660ddc42884130d19010e11c804d010200dc45088dd0ec101061d988510dae11a4341814b01f6054406087508073004400786e705e2141c209815102360d241b781470dba086c44f860b0e4a122c3724037809a08e439d85d50f25004600785850021007601186c28023004400e82a30ce900760078807002219ac1d88675060e245c42285d705ae04bc1a3865f003a19bc01b867905d620f42fd85af0ce219dc1b4832b07560c7411b82c105860e6c231820d0722146201bc0110cf6003c33a830705ae197c2eb84a90ced00a608d834910dd008e113833e8043135c1bc800f0476077427f4011801e201c010802300521b4c34680110dda00e4009803703ee1c1c214837911a100460078010807700e441680368053003c010802305460c1c48b812f100e003c2eb816b005200ec026803d00821bbc37485ff08461af2020c08f05d61d9c3d2842f128100ee36b86d50d9a1b3c28282bd121e122a014c687050e1a0c17587f5009a1e5c3b383f703c210bc0cb87dd033e1faa011c0230546008419380410e11008e0108161001e201c48b884500520d1414e803b045a049c1d883c304c20c1c2eb8023009a010c36c4023801e21141a483470682245c09783070bae201c1e1802300c605c40fd81f112fe07240e7847d08721104140812507fd010e28180f700f21b3a01dc03d0dad00a601d800f122e04bc18385d70762201c00e802901c6140c13a807901ed00a60148790807b1c3437880130d2100ee00788070dae01340078917025e0c1c403801d004610bc4a080a5052200a605487f080471d9c054873a8043003c4038151027a0b5c183800f0ea20134369401d801e1f7c1a2829c8027096417583bd06da03640478039006e173c273806880231244022400f803a00441d980290796003c29b8013084218540a8811b01d60084011400f803a00f400780c70075003e01e83d302aa0dec00e800f0a76010c08f8849054208b423782e30f89010e1e18029003a00f41bd83d302aa003c29d8059076625ac141827d0086005c0298813018a08b4150806c8087005c05d80bf0c86025200cc867119e1b12007c03d07a6116424d8301017200a400e80a105c20f2c007881302a60c8c11682a10a0a0a2c1df826506ba1fbc36d868500321aea01ec011007a139408e403d803a00441e5800f08410076008801d007a004c33a403d808604e400e80110a7a13941bc803d00e20472021c0110052011c0098042808f04f432f4043803a00a429e868d070604f200ec011076600a429d8539060e003c1e986770cbe19ec30a84cd09520dbc4ad89670a5a17bc0f184c11166075c45882670191004600e80110796010c193853d0186015c34640438246004400e80430a6e011c09c82e3017a02aa023c1230a0a004400e82e300aa145c07a8047005101561d584a2808f180c2d183b30d1a1b840a88005056e25ac37640438246004400e8029079614f402b80470dee1c1c34685ff02a2050c361401d805203d409e80110246007429b832700831a34282870b04a61bdc14c8115070e0eac2b885fb0b06145c0ce80b0807b05741c9401d802203d41d98029078600741b7895b082e078c0f08042803b0044383804107b600a407a801d00aa018c09180110a7a0ecc02383c300fe0d3c01e82ab1166017c1ce839f025200941638075010d010601480f5003a01540318123002214f41d9804700820f7c1a4807f8dee0db406c83ab096a17fc40b86030a8a040c0fb85a90d85010600881230766010202ac01102460ecc41a8303008304bc1b681330ded007601480f5027a1a34008c02901ea030429c853b02460ecc1e5801106460bc423382bf0bf6180c3ad85a30b4a0adc1c3861b0d1e1a1c44f88a506020a8423a80ed003a0dbc06985ef01260c3200ec3cb0a7614e41918505003a22ec14386890626)) (q (ReplayFast.packedGroup 6 0xf61d388170cea12bc009401d874e0d9c00e84af006f11ac40b4033889214d4253401d864e135c104850100260d9c1d3825f0b92172c3928569102e1bdc36986c305aa036c346826b00761bb2009c535040d003e272800e800f001c386800f801e001c00983d70cf1004e00380050e06003c08d83bb0c9e192c07e86f105da08fc2e385cb0b7615a400986c70b7a1fec438810111361b5c25784030166012c02488230df60c3c1d180b50462096c21880330bb61424149825502321652009c00706621ad2007c007000a1c0c348807d001e19e400980370d8d004e0028703022a087446588ad1122207c38486f10df6171c01581b306a60ba4372400f800a1c0c009800f0d8d004e08a821d03f216f42fa889105b61b5c25781c50df5003e38481410d69001e00e83d7000e141400e801302861b140028701074e19dc1b380db07a217242e587070e4a15a44ba88170a2e1b8c359811b01fa003c377401d800e1a3c00e83a70026001401f86c5007a00dc33b403f8a0a232c10e83a10ae206441f2403d822a0e9c06c89290b8e1724383881f0e4a0af409d89750dde02242f186e2803b0014003870080270074098812f029e001c00287010cee0e9c282836707a217242e587070e4a15a44ba88170a2e1b8c23188ff0dde004c36280db0d66003e23184af000a1c04242800f079a1be436a803b809a071c027401d800e0074098812f000a1c0434783a700761be44c884af102e17ec301881f0b9a232c14f86c504021b5201dc505074e1fe42e487070e4a25d428b86e308c623fc01f401d800a055a003c00707ae00f4003801d074e16442e385c9103e1c9400f8041119600ec35f40418b22172439283a70b6500561d3801f002a1a0a01ec007007a001401b403d800e053c00e85910b921c941d3800700fa007a01dc8611321007e4ba8817003e1a1200ec00707ae0072015c3b703050076015801d000d00de06282a71092138c07481fd044e17e44c0837f020e10ac0f9401d818a001431e86410d16016c08a86df003a1b0410e80370dea0dd44c88521019607740e98051021500de00280210c8218f41d583e703860144357402b800e053c0978131000e0014345802100b6141436f801d0d82232c2b8872509160e1437a84630a421bfc36888ff00d61baa00ec0050bf21aba009c11b01fa005c1158005054e138c07680f101de222c0a681ad02ee025441b8169046500461d385910022164c2e58467095e12d42cd85690cda1b741db80d31046004c36540078076001c00e8037090a141401583a70022164c23184af096a003c01e832a801f121408d80fd002e08ac069845b020a003c1a383490a66051c0a6812f03620ccc11981b9106e05cc230403d8d7e16f436783cd129d00de08d80fd002e08ac27180f1111600da00ec505000e00ec01580050a86046c07e80170b2612d432186f70836034c0074007805600142c885c90e4a171c2c0815700760ee41d38505102e004424584af0002058c00e84850082001c01e832a808306441e3831101a6116c09a8981026e0d1c08985330436086201ec28705aa1afa006c0010e5204d40d4877c800f0f1c00282a709c60e6413481b1026a0034003880b00ba027a00ec5430d1a191433a86f705aa034c007801c807700ac01d811b01fa0d941d38505007a25d430185cd05e60f3a01ec3a70cda1b6c2c984af096a1b740698105104608dc1f186ca807700140ab85910b921c941d383c70a0a25d4008848b08c6000436e8311076e056c09a81a480730774082402b8052001433986410c7a00ac08d80fd0dd609ec36f80370d82112c267826d0dea078c368825905d6013406d836d05a2153c2b584af0b3a03fc08240378236001415380ed028603bc1c5850b025e05dc192883704960e5a015c485000a1414339868b022a036402d86df005615c42b987250ad2122c37a86af03c600dc368844b05a100de11381be80570ad409d88ef0dd500a600286fe804312bc25a89910de9007e257824f050d006e066800e802b180c17a891a8027013417a80f8802324142c8400f876a091a002c013000a1c24233801108de003c3e78011001e04bc0204005801e0ecc009801507c20d6400280f3126a21440b5858500360eb400f86f90dde1b5433b8239009a02042cc401f88ce003c00a839505c20ecc00280f3126a21440b585850796020400f803b00b609dc2d086888037003c009801507660014079893510a205ac2c28011003e006c23680470e29007e007801f002b00140b58017001e054401483790042085c00a8042805300e4007802b005204bc00783b310a21614008833b0daa020437c80370ced00ee1d6866b0a0a00ea014c039001e00a4015c5d712b6259c17080448053003c2c283b310a2054401c8683000a05ac01486610d361a7c040824d06d600aa014c68900521a1a01cc151000a05ac00783b310a21614348803d0071011e0c6804d0cf900f601e86788037198c34b86a5009a006a01cc33b0e2900a60408244803f00a40024013800a0044007801f00720ecc07982fb00261b2a014c3b300520f8201cc00f07660f841a480050022120c342401f80720014008800f003e004c008800500420de4318862f00861b82009c5850cda1b8c00986db02d61b82021c5d3086e07740e684dc8073004400280390042) (ReplayFast.packedGroup 6 0x14001853f0002002405d885901ca086c01581b5074e006430586110e4a173425c8463094a0b841e788fb06ca1be2006c003000221241ac837f001a0e9c2f48014801b0aa4000400380020314004800707060c9c001812f001a1a4c37e87f9004e172448386e6801b0e9c2f4800d0d02087c492835b0d1100361d385e90702082c26d826f0d1200341ad803309f500361d385e90d120d6c3fc80430b920a0428e872512ea1a12001c00107020c9c1c180071092000c34981150dfa0a8444886c88007000410580c511b6011c00383830702212411683a7000617a43404003818a082c1d3821f10ea182c2c1872504e212e4257846303ca070c10981910331000600380030002003c1b3800904be171c2e4881f0e4a25d4006811501b204ec373808911aa2532006c0070d2500060078367000a001c004800302360f2428283a704be01042e484af0e4a25d428b846300221b9c1dc817d04c20004097800d0a7e1b24379870f05da16f414483050db10036003800900060e9c282800f06ce097c2e487250a2e0104257897500221b9c1e4811b07720984000812f02fa118c2e58569064e194c36486f30dfa036c35b820900761b64280830509aa13641204001801a058c000401182360024003800501e222e411280ed059209441c68131025e005c009853f0039003e003867b00070e9c00880030bd2008c1b3825f0b8e1d6c43a8680800700241d38505002200941b38041095e097c2e3875b10ea172439289750972119420285cb0ad20eec31286290c46189c35d817d0d7a0034096812f00521afc187848b09661b14007808901160234016825104362134291833d09a20b2c2ec8559022e14441e28002805b12bc1d286a6801f0bb4232840508c60d9c12f85cb0b36171c0ce813f08ee003a014c105104608dc1f186b8801f0bb41dc86270c46139419386bf09660fa42ed800f0d7210b418284470fce01dc162400f809a225411e400d8236002400380050002003400780a30a7e026c0a283a50106079c04f402580220e9c00482ad004a09c44ba84af021e19b4308817d0b9a19bc176893d11f624e433840258bf606043014011800a00440ab83a7004a0d9c00280090022097c2e487250972118c4ba8505008212bc003800100ee00a41dc800d0a7e0c9c26d81ff087e00b424e840d06820d0c09a807303490036395800c805317a434240258022008e1d385e90cbd00460768505074e00240038005023603c4008836711720894164812d026204bc128801704be010400985c9095e14fc39284b9003b00740d180290f210076231801d03b2069a00ec091044a03c41e4801d004a008c04a4029841e06840d1878d039e1e12012c077035a09a41a681f280471e2c18581ab004a1f5a008c0f102360f2407685050012001c45c82250262094413080130c2a19dc04a8593002212bc19582490209004e078822504a222e4097812d064e136c0ff828d12fe07cc0f78121035a05dc0e981cf039220ac1968063064a0bbc01a400f819e0ee401e4009801200a2005c6790d22265c2f4870d07460c9c37d40098e12001c00283a70012002c07685410026003c01f80e90045004e00280070a820024076800b074e004c018803f84a610ec2f486a2806303c4011c503000a190c322870700de10ec2c986e1043612bc25a83b9071a094437b832904920252009c1ff064e136c28186750dee0d9c3fc80410b9612bc2cd856909f60aec1be84290da613b40268278801f07f410284af03a61cfc10d81748017001c3854009800e002c19386c30dee00243fc400b8016001c150870b08761c1a005c00700161b0c3588505074e1c2c33a8707043e134c0a7897106ca13b4303400b8d860d9c003825f0013171c3ad88750e15001e009800f000a008c00384270e01001e0118013000e135c29a88290732135c10585350ebe00241938383012e0e0406283c71202086c030810d01ae135c10585350ebe002c2e2861b0c6e18ac08a803080170b7c30e863905c2254a004c00900161712011c013008a03a40fe83c7018a001c1c0895106e612b409780e709c60274113802303e613f40bb803f08a20b4c1f5840b032e0cb2022c0050dfe001c19380450d1a1bdc47886c2808f0e040ef809d020d01161eb801280870e0427e8033895e00da009c033000e05640094041874e101a01bc3a7006d004e00986b0804707fc11383f10986074c0958022807f07fc11383f108860f54011c1ff004500ce009800500661aba01ec085026d00ce00384d7064e00f43348671007e197c0708115043a19d429a8033006219aa01fc007007a098c33a403d800e135c009803d007e14d4019800503da055c4d6403f8d6a1b0c16a868c807b001c00982630d6100ce2238362803b05940af81e48027004c00e800703f6138c2da82270be20d244574023881e12fc18a401d802607ec0038445089200cc00e8645004500ce11383f0803b001c2798449088a10f400981fb0c8a20dc18a840e8027007400780050e021c0c36083270dea0eac00984af102e17ec40f803304c600a2009c005001e1c0400986fe8067232c345401d803a1b1c00383270df60e8c33c836707a2171c40f88cb0d22098c384401d800e0e9c193801d0c2a19c41ad803d0c0617341e782e1007e12fc2618401006619d201fc0130ce9))) (q (q (ReplayFast.packedGroup 4 0x56007800d00020014380868b0b8619ca007c00d0002003c0728859029e00ac10d80118a06001438084a10de9003e002800d00021c04339800f0d82112c2f580db10ea1154257860d0dea116c2b4837105a21b42007c0050c8218f408d80ed00221bd41db822507160b24375827b0dbe003c12480388023140c00283ab0916115422785fb03ee10a43ad86af113e086c0bc400f81aa00bc12489a903a60ca2006c001001e003400286c102221a2a006c4db001a082c1c080c504de02741938001001e001434586f508be0e1c1d581c30bf610942b6400f8706003600680010012001433986c1064e1bd41b083ab061e140c002887503aa182c307825708661c944ba856d0a2e1b7c232800f117e1baa007c25706c20eac31d863f04b2096c12e86d105fe111c1be8305050a08dc18f80b7016a1534045811900f6064c14a8066801b00041938009000e001432086730dea004c1d5815700061a2c08a82990ae2160c39280b1032206ba001c95f0d1500060038001000600340a7800f0d2601f4387400f874e17a41d3868f003e11e4499400d800e000c000800d001e004428280bb01ca00ac04c83a70dfa1c3c379835b09160bb44b1400f90be21241ac86fd0e1e12d401b400d800600340078011800e08b4002853f05421f1a007c00d000e) (ReplayFast.packedGroup 3 0x433c80030d8e0d9c19386fb07461d7443a40038002002c000867906ce141c326865101da0eec0048007000a046c45c822501e2004c128838d071604c4097870d0a7e0b2404484cd0de20bb40b685c70b921d6c2cf889f00061b5c06886fb074600343728081102a1dcc056831b01f6037a006c30504861cb4160828f00ee156410887ea80070d9c176816d0b96166c02686b502ce21aa000c0030002001c0028704800700540078007000a003429f8001001218f4380868b0042000c02d8115086a004436f860b126e264400d81e30b061c940f084c10da202c41c281d706d2118c0d181a1059a1e14214822f093d)) (q (ReplayFast.packedGroup 2 0x1f421a86110b9a22b40d9829f0f8e1bc437282f70dad002600080030d220c9c0b786fa8007000428380030706039405d8859029e1c3410d802b099a0d9437d83a30c0e0bb404c86f08007000433c80030d8e036c269821f00121c340fc84810bd6227c201860d0c2215a42bf85cd03d20524208889a8013) (ReplayFast.packedGroup 1 0x2001438180030002001c38840038002001c00280030d220a44004870d0a7e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15952 : (runProg 6 (evenMask 217) (s15952,get4 s15952 0) p15952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h24 h29 h64 h78 h87 h90 h94 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u88 := (R u24 Z1201 24)
  have u20 := (R u24 (R u22 (R u8 Z1213 8) 22) 24)
  have u32 := (R u24 (R u22 (R u8 Z1215 8) 22) 24)
  have u56 := (R u24 (R u22 (R u8 Z1217 8) 22) 24)
  have u26 := (R u90 Z1307 90)
  have u93 := (R u29 Z1466 29)
  have u30 := (R u94 Z1519 94)
  have u96 := (R u94 (R u90 (R u78 Z1557 78) 90) 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s15952 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1447,(R u49 Z2523 49),Z3876⟩,⟨(R u22 (R u8 Z263 8) 22),Z1879,(R u87 Z2820 87),(R (R Z5248 u32 32) u96 96)⟩,⟨(R Z588 u16 16),Z2083,Z3104,(R (R Z5780 u32 32) u96 96)⟩,⟨Z1029,(R u107 Z2278 107),Z3589,Z6940⟩⟩,⟨⟨(R u65 Z62 65),(R u29 Z1588 29),(R u113 Z2604 113),(R (R (R Z4276 u20 20) u32 32) u96 96)⟩,⟨(R u8 Z357 8),Z1939,(R Z2888 u88 88),(R Z5301 u126 126)⟩,⟨(R u109 Z657 109),Z2178,(R Z3234 u64 64),(R Z5966 u16 16)⟩,⟨(R u22 Z1102 22),(R u109 Z2328 109),Z3675,(R Z7064 u16 16)⟩⟩,⟨⟨(R u65 Z118 65),Z1769,Z2667,(R (R Z4572 u32 32) u96 96)⟩,⟨(R u90 Z488 90),Z1991,(R u90 Z2982 90),(R (R Z5667 u32 32) u96 96)⟩,⟨(R Z749 u16 16),(R u107 Z2226 107),(R (R Z3314 u96 96) u126 126),Z6744⟩,⟨(R u87 Z1200 87),(R u45 (R u43 Z2395 43) 45),Z3735,(R Z7354 u16 16)⟩⟩,⟨⟨(R Z190 u72 72),(R u107 Z1818 107),(R u113 Z2726 113),Z4934⟩,⟨(R u43 Z531 43),Z2049,(R u107 Z3042 107),(R (R (R Z5764 u32 32) u56 56) u96 96)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u43 Z2246 43),Z3417,(R Z6868 u64 64)⟩,⟨(R u94 (R u90 Z1351 90) 94),Z2484,Z3823,(R Z7485 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u90 Z1454 90),(R u49 Z2530 49),Z3881⟩,⟨Z300,Z1887,Z2827,(R (R Z5271 u32 32) u96 96)⟩,⟨Z613,Z2092,(R u45 (R u29 Z3125 29) 45),(R (R (R (R Z5784 u32 32) u56 56) u96 96) u126 126)⟩,⟨(R Z1037 u88 88),(R u45 Z2306 45),Z3613,Z6967⟩⟩,⟨⟨(R u65 Z66 65),Z1617,Z2628,(R (R Z4476 u32 32) u96 96)⟩,⟨(R u24 (R u8 Z369 8) 24),Z1965,(R u49 Z2902 49),(R (R (R Z5373 u20 20) u32 32) u96 96)⟩,⟨(R u94 (R u78 Z705 78) 94),Z2206,Z3241,(R (R Z6290 u16 16) u64 64)⟩,⟨(R u24 (R u22 Z1111 22) 24),(R u45 Z2334 45),Z3683,(R Z7184 u16 16)⟩⟩,⟨⟨(R u8 Z146 8),Z1775,Z2672,(R (R Z4580 u32 32) u96 96)⟩,⟨(R u90 Z499 90),Z1995,(R Z2993 u126 126),(R (R Z5671 u32 32) u96 96)⟩,⟨Z774,(R u107 Z2230 107),Z3323,(R Z6772 u16 16)⟩,⟨(R u90 Z1284 90),(R u109 (R u107 Z2421 107) 109),Z3759,(R Z7379 u16 16)⟩⟩,⟨⟨(R u65 Z221 65),Z1833,Z2763,(R (R Z4992 u32 32) u96 96)⟩,⟨(R u107 Z548 107),Z2054,Z3067,(R (R Z5768 u32 32) u96 96)⟩,⟨(R u90 Z929 90),(R u43 Z2250 43),Z3434,(R Z6885 u16 16)⟩,⟨Z1383,(R u49 Z2505 49),Z3849,Z7619⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u29 Z1480 29),(R u113 Z2552 113),Z3885⟩,⟨(R u87 Z340 87),(R u45 Z1892 45),(R u87 Z2833 87),(R (R (R Z5275 u32 32) u96 96) u126 126)⟩,⟨Z617,(R u109 (R u107 Z2129 107) 109),(R Z3179 u64 64),(R (R (R Z5788 u32 32) u96 96) u126 126)⟩,⟨Z1042,(R u45 Z2311 45),Z3637,(R Z7015 u64 64)⟩⟩,⟨⟨(R u65 Z70 65),(R u113 (R u65 Z1714 65) 113),(R (R Z2651 u20 20) u56 56),(R (R Z4560 u32 32) u96 96)⟩,⟨Z455,Z1969,Z2949,(R (R (R (R Z5378 u20 20) u32 32) u56 56) u96 96)⟩,⟨(R u94 (R u78 Z713 78) 94),(R u43 Z2214 43),Z3262,(R Z6715 u16 16)⟩,⟨(R u87 Z1190 87),(R u109 Z2357 109),Z3708,(R Z7307 u16 16)⟩⟩,⟨⟨Z175,Z1780,Z2677,(R (R (R Z4584 u32 32) u96 96) u126 126)⟩,⟨(R u78 Z503 78),Z2020,(R u43 Z3016 43),(R (R Z5756 u32 32) u96 96)⟩,⟨(R u78 Z807 78),(R u107 Z2238 107),Z3327,(R (R Z6778 u16 16) u64 64)⟩,⟨(R u94 (R u90 Z1339 90) 94),(R (R Z2458 u16 16) u64 64),Z3764,Z7415⟩⟩,⟨⟨(R u65 Z231 65),Z1858,(R (R Z2785 u86 86) u126 126),(R (R Z5015 u32 32) u96 96)⟩,⟨(R u107 Z557 107),(R u8 Z2062 8),Z3085,(R (R (R Z5772 u32 32) u96 96) u126 126)⟩,⟨(R u87 Z967 87),(R u107 Z2270 107),Z3462,(R Z6900 u64 64)⟩,⟨Z1410,(R u113 Z2510 113),Z3861,(R Z7807 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R u29 Z1490 29) u30 30),(R u113 Z2556 113),Z4120⟩,⟨(R u87 Z346 87),(R u109 Z1924 109),Z2877,(R Z5290 u126 126)⟩,⟨(R u45 (R u29 Z638 29) 45),Z2155,(R Z3183 u30 30),Z5842⟩,⟨(R u24 (R u22 Z1096 22) 24),(R u109 Z2323 109),Z3653,(R Z7033 u64 64)⟩⟩,⟨⟨(R u1 Z100 1),Z1742,Z2661,(R (R Z4568 u32 32) u96 96)⟩,⟨(R (R Z480 u14 14) u26 26),Z1985,Z2963,(R (R Z5663 u32 32) u96 96)⟩,⟨Z724,(R u43 Z2222 43),Z3298,Z6729⟩,⟨(R (R u87 Z1196 87) u88 88),(R u109 (R u78 Z2364 78) 109),Z3716,(R Z7327 u16 16)⟩⟩,⟨⟨Z182,(R u43 Z1789 43),(R u113 Z2714 113),Z4692⟩,⟨(R u43 Z519 43),Z2044,(R u107 Z3033 107),(R (R Z5760 u32 32) u96 96)⟩,⟨(R u49 (R u1 Z846 1) 49),Z2242,Z3366,(R Z6817 u64 64)⟩,⟨(R u94 (R u90 Z1344 90) 94),Z2480,Z3774,Z7464⟩⟩,⟨⟨Z247,Z1863,Z2815,(R (R (R Z5019 u32 32) u96 96) u126 126)⟩,⟨Z573,Z2077,Z3100,(R (R Z5776 u32 32) u96 96)⟩,⟨Z986,(R u107 Z2274 107),Z3467,(R Z6922 u16 16)⟩,⟨Z1423,(R u113 Z2516 113),Z3868,Z1423⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z1448,(R u49 Z2524 49),Z3878⟩,⟨(R u78 Z282 78),Z1882,Z2821,(R (R Z5268 u32 32) u96 96)⟩,⟨(R Z590 u16 16),Z2086,(R u45 Z3108 45),(R (R (R Z5781 u32 32) u96 96) u126 126)⟩,⟨Z1030,(R u45 Z2299 45),Z3591,Z6942⟩⟩,⟨⟨(R u65 Z63 65),Z1591,(R u113 Z2614 113),(R (R Z4473 u32 32) u96 96)⟩,⟨(R u24 (R u8 Z359 8) 24),Z1943,(R Z2889 u88 88),(R Z5307 u56 56)⟩,⟨(R u109 Z659 109),Z2202,(R Z3235 u64 64),Z6006⟩,⟨(R u22 Z1105 22),(R u45 Z2330 45),Z3677,Z7078⟩⟩,⟨⟨(R u65 Z125 65),Z1770,Z2668,(R (R (R Z4574 u32 32) u56 56) u96 96)⟩,⟨(R u90 (R u78 Z491 78) 90),Z1992,(R u90 Z2987 90),(R (R (R Z5668 u32 32) u56 56) u96 96)⟩,⟨Z750,(R u107 Z2227 107),(R (R Z3316 u96 96) u126 126),Z6758⟩,⟨Z1254,(R u109 (R u107 Z2409 107) 109),Z3739,(R Z7358 u16 16)⟩⟩,⟨⟨(R Z192 u72 72),(R u107 Z1819 107),Z2734,(R Z4935 u126 126)⟩,⟨(R u107 Z542 107),Z2050,(R u107 Z3044 107),(R (R Z5765 u32 32) u96 96)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u43 Z2247 43),Z3418,Z6870⟩,⟨(R u94 (R u90 Z1352 90) 94),Z2485,Z3830,(R Z7596 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u90 Z1455 90),(R u113 Z2549 113),Z3882⟩,⟨(R u8 Z304 8),Z1888,(R u87 Z2828 87),(R (R Z5272 u32 32) u96 96)⟩,⟨Z614,(R Z2098 u72 72),(R u109 Z3143 109),(R (R (R Z5785 u32 32) u56 56) u96 96)⟩,⟨Z1039,(R u45 Z2308 45),Z3620,(R Z6970 u64 64)⟩⟩,⟨⟨(R u65 Z67 65),(R u87 Z1618 87),Z2636,(R (R Z4554 u32 32) u96 96)⟩,⟨(R u24 (R u8 Z372 8) 24),Z1966,(R u113 Z2924 113),(R (R (R Z5374 u20 20) u32 32) u96 96)⟩,⟨(R u78 Z708 78),(R u43 Z2210 43),Z3258,(R (R Z6292 u16 16) u64 64)⟩,⟨(R u22 Z1114 22),(R u45 Z2335 45),Z3684,(R Z7226 u64 64)⟩⟩,⟨⟨(R u8 Z152 8),Z1776,Z2673,(R (R (R Z4581 u32 32) u96 96) u126 126)⟩,⟨Z500,Z2012,Z2999,(R (R Z5753 u32 32) u96 96)⟩,⟨Z775,(R u107 Z2232 107),Z3324,(R Z6773 u16 16)⟩,⟨(R Z1306 u93 93),Z2435,Z3760,(R Z7388 u16 16)⟩⟩,⟨⟨(R u65 Z225 65),Z1837,Z2772,(R (R Z5012 u32 32) u96 96)⟩,⟨(R u107 Z551 107),(R u8 Z2056 8),(R Z3073 u64 64),(R (R Z5769 u32 32) u96 96)⟩,⟨(R Z932 u86 86),(R u43 Z2251 43),Z3436,Z6886⟩,⟨Z1407,(R u113 Z2507 113),Z3858,(R Z7622 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R u29 Z1487 29) u30 30),(R u113 Z2553 113),Z3886⟩,⟨(R u87 Z342 87),(R u45 Z1904 45),Z2834,(R (R Z5276 u32 32) u96 96)⟩,⟨Z618,(R u109 (R u107 Z2139 107) 109),(R (R Z3180 u30 30) u64 64),Z5801⟩,⟨(R u29 (R u22 Z1050 22) 29),(R u45 Z2312 45),Z3639,(R Z7021 u64 64)⟩⟩,⟨⟨(R u65 Z71 65),(R u113 (R u65 Z1720 65) 113),(R (R Z2653 u20 20) u56 56),(R (R Z4562 u32 32) u96 96)⟩,⟨Z459,Z1976,Z2952,(R (R (R Z5379 u20 20) u32 32) u96 96)⟩,⟨(R u94 (R u78 Z714 78) 94),(R u43 Z2216 43),Z3263,Z6718⟩,⟨(R u87 Z1193 87),(R u109 (R u78 Z2359 78) 109),Z3710,(R Z7321 u16 16)⟩⟩,⟨⟨Z176,Z1781,(R u113 Z2708 113),(R (R Z4586 u32 32) u96 96)⟩,⟨(R u90 (R u78 Z504 78) 90),Z2021,(R u43 Z3018 43),(R (R (R Z5757 u32 32) u56 56) u96 96)⟩,⟨Z810,(R u107 Z2239 107),Z3328,Z6787⟩,⟨(R u94 (R u90 Z1340 90) 94),(R (R Z2459 u16 16) u64 64),Z3765,Z7419⟩⟩,⟨⟨(R u65 Z232 65),Z1859,(R (R Z2786 u86 86) u126 126),(R (R Z5016 u32 32) u96 96)⟩,⟨(R u107 Z558 107),(R u8 Z2064 8),Z3089,(R (R Z5773 u32 32) u96 96)⟩,⟨(R u87 Z969 87),(R u107 Z2271 107),Z3463,(R Z6916 u64 64)⟩,⟨Z1411,(R u113 Z2512 113),Z3863,(R Z7839 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1572,(R u113 Z2558 113),(R (R Z4214 u32 32) u96 96)⟩,⟨(R Z348 u72 72),(R u109 Z1925 109),Z2880,Z5295⟩,⟨(R u109 (R u78 Z648 78) 109),Z2175,(R (R Z3184 u30 30) u64 64),(R Z5850 u126 126)⟩,⟨(R u24 (R u22 Z1098 22) 24),(R u109 Z2325 109),Z3654,(R Z7055 u16 16)⟩⟩,⟨⟨(R u65 Z115 65),Z1755,Z2662,(R (R Z4569 u32 32) u96 96)⟩,⟨(R Z483 u26 26),Z1988,(R Z2970 u26 26),(R (R Z5664 u32 32) u96 96)⟩,⟨(R Z746 u16 16),(R u43 Z2223 43),Z3307,(R Z6730 u64 64)⟩,⟨(R (R u87 Z1197 87) u88 88),(R u45 (R u43 Z2383 43) 45),Z3718,(R Z7328 u16 16)⟩⟩,⟨⟨Z187,(R u43 Z1801 43),(R u113 Z2718 113),Z4708⟩,⟨(R u43 Z522 43),Z2046,(R u107 Z3035 107),(R (R Z5761 u32 32) u96 96)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u43 Z2243 43),Z3399,Z6833⟩,⟨(R u94 (R u90 Z1345 90) 94),Z2481,Z3793,Z7475⟩⟩,⟨⟨(R u22 (R u8 Z250 8) 22),Z1867,(R u87 Z2817 87),(R (R Z5020 u32 32) u96 96)⟩,⟨Z579,Z2078,Z3101,(R (R (R Z5777 u32 32) u96 96) u126 126)⟩,⟨Z1017,(R u107 Z2275 107),Z3498,(R Z6928 u16 16)⟩,⟨(R u90 Z1441 90),(R u113 Z2517 113),Z3873,(R u90 Z1441 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1449,(R u49 Z2527 49),Z3879⟩,⟨(R u78 Z291 78),Z1884,(R u87 Z2822 87),(R (R Z5269 u32 32) u96 96)⟩,⟨(R Z591 u16 16),Z2087,(R u45 (R u29 Z3115 29) 45),(R (R Z5782 u32 32) u96 96)⟩,⟨Z1031,(R u45 Z2300 45),Z3595,(R Z6945 u64 64)⟩⟩,⟨⟨(R u65 Z64 65),(R u87 Z1615 87),(R u113 Z2616 113),(R (R Z4474 u32 32) u96 96)⟩,⟨(R u24 (R u8 Z363 8) 24),Z1949,(R Z2890 u88 88),(R Z5310 u126 126)⟩,⟨(R u78 Z699 78),Z2203,Z3238,Z6008⟩,⟨(R u24 (R u22 Z1107 22) 24),(R u45 Z2331 45),Z3680,(R Z7162 u64 64)⟩⟩,⟨⟨(R u65 Z127 65),Z1772,Z2669,(R (R (R Z4576 u32 32) u56 56) u96 96)⟩,⟨(R u90 (R u78 Z497 78) 90),Z1993,(R u90 Z2988 90),(R (R Z5669 u32 32) u96 96)⟩,⟨Z772,(R u107 Z2228 107),Z3317,(R Z6766 u16 16)⟩,⟨(R Z1278 u26 26),(R u109 (R u107 Z2419 107) 109),Z3756,(R Z7373 u16 16)⟩⟩,⟨⟨(R Z193 u72 72),(R u107 Z1827 107),(R u22 Z2743 22),(R (R (R Z4942 u20 20) u32 32) u96 96)⟩,⟨(R u107 Z545 107),Z2051,Z3052,(R (R (R Z5766 u32 32) u96 96) u126 126)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u43 Z2248 43),Z3420,Z6872⟩,⟨(R u90 Z1357 90),(R u49 Z2490 49),Z3847,Z7608⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1459,(R u113 Z2550 113),Z3883⟩,⟨(R u8 Z307 8),Z1889,Z2830,(R (R (R Z5273 u32 32) u56 56) u96 96)⟩,⟨Z615,(R Z2100 u72 72),(R u109 Z3145 109),(R (R (R Z5786 u32 32) u96 96) u126 126)⟩,⟨(R Z1040 u88 88),(R u45 Z2309 45),Z3632,(R Z6991 u64 64)⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1621 u93 93) u96 96),(R Z2649 u56 56),(R (R Z4556 u32 32) u96 96)⟩,⟨(R (R u8 Z375 8) u16 16),Z1967,Z2942,(R (R (R Z5376 u20 20) u32 32) u96 96)⟩,⟨(R u94 (R u78 Z709 78) 94),(R u43 Z2212 43),Z3260,(R Z6669 u64 64)⟩,⟨(R u87 Z1186 87),(R u45 Z2337 45),Z3688,(R Z7294 u16 16)⟩⟩,⟨⟨(R u8 Z159 8),Z1778,Z2674,(R (R (R Z4582 u32 32) u96 96) u126 126)⟩,⟨(R u90 Z501 90),Z2017,(R u43 Z3005 43),(R (R Z5754 u32 32) u96 96)⟩,⟨Z776,(R u107 Z2233 107),Z3325,(R Z6775 u16 16)⟩,⟨(R u94 (R u90 Z1334 90) 94),(R Z2456 u64 64),Z3762,(R Z7393 u16 16)⟩⟩,⟨⟨(R u65 Z226 65),Z1853,(R (R Z2782 u86 86) u126 126),(R (R Z5013 u32 32) u96 96)⟩,⟨(R u107 Z554 107),(R u8 Z2058 8),(R Z3075 u64 64),(R (R (R Z5770 u32 32) u56 56) u96 96)⟩,⟨(R (R Z959 u20 20) u23 23),(R u43 Z2252 43),Z3437,Z6895⟩,⟨Z1408,(R u113 Z2508 113),Z3859,Z7628⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R u29 Z1488 29) u30 30),(R u113 Z2554 113),(R (R Z4082 u32 32) u96 96)⟩,⟨(R u87 Z343 87),(R u45 Z1905 45),Z2868,Z5282⟩,⟨(R u45 (R u29 Z634 29) 45),(R u109 (R u107 Z2140 107) 109),(R (R Z3181 u30 30) u64 64),(R Z5814 u126 126)⟩,⟨(R u29 (R u22 Z1051 22) 29),(R u109 Z2315 109),Z3641,Z7023⟩⟩,⟨⟨Z87,(R u113 (R u65 Z1723 65) 113),(R (R Z2654 u20 20) u56 56),(R (R Z4564 u32 32) u96 96)⟩,⟨Z463,Z1979,Z2958,(R (R (R (R Z5380 u20 20) u32 32) u96 96) u126 126)⟩,⟨(R u94 (R u78 Z717 78) 94),(R u43 Z2217 43),Z3295,Z6725⟩,⟨(R u87 Z1194 87),(R u109 Z2360 109),Z3712,(R Z7322 u16 16)⟩⟩,⟨⟨Z177,Z1782,(R u113 Z2712 113),(R (R Z4588 u32 32) u96 96)⟩,⟨(R u90 Z505 90),Z2025,(R u107 Z3028 107),(R (R Z5758 u32 32) u96 96)⟩,⟨(R u78 Z816 78),(R u107 Z2240 107),Z3351,Z6808⟩,⟨(R u90 Z1342 90),(R (R Z2460 u16 16) u64 64),Z3767,Z7421⟩⟩,⟨⟨(R u65 Z237 65),Z1861,Z2787,(R (R (R Z5017 u32 32) u56 56) u96 96)⟩,⟨Z565,(R u8 Z2067 8),Z3091,(R (R Z5774 u32 32) u96 96)⟩,⟨(R u87 Z979 87),(R u107 Z2272 107),Z3464,(R Z6917 u16 16)⟩,⟨Z1412,(R u113 Z2514 113),Z3864,(R Z7842 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u29 Z1584 29),(R u49 Z2579 49),(R (R Z4216 u32 32) u96 96)⟩,⟨(R u8 Z354 8),(R u109 Z1930 109),Z2883,(R Z5296 u126 126)⟩,⟨(R u109 (R u78 Z651 78) 109),Z2176,Z3211,(R Z5852 u126 126)⟩,⟨(R u24 (R u22 Z1099 22) 24),(R u109 Z2326 109),Z3656,(R Z7058 u16 16)⟩⟩,⟨⟨(R u65 Z116 65),Z1756,Z2663,(R (R Z4570 u32 32) u96 96)⟩,⟨(R (R Z484 u14 14) u26 26),Z1989,(R Z2971 u26 26),(R (R Z5665 u32 32) u96 96)⟩,⟨(R Z747 u16 16),(R u43 Z2224 43),(R (R Z3312 u96 96) u126 126),(R Z6732 u16 16)⟩,⟨(R (R u87 Z1198 87) u88 88),(R u45 (R u43 Z2393 43) 45),Z3719,(R Z7330 u16 16)⟩⟩,⟨⟨(R Z188 u72 72),(R u43 Z1802 43),(R u113 Z2719 113),(R Z4732 u126 126)⟩,⟨(R u43 Z525 43),Z2047,(R u107 Z3037 107),(R (R Z5762 u32 32) u96 96)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u43 Z2244 43),Z3412,Z6842⟩,⟨(R u94 (R u90 Z1346 90) 94),Z2482,Z3794,(R Z7478 u64 64)⟩⟩,⟨⟨(R u8 Z251 8),Z1870,Z2818,(R Z5054 u126 126)⟩,⟨(R Z586 u16 16),Z2080,Z3102,(R (R Z5778 u32 32) u96 96)⟩,⟨Z1018,(R u107 Z2276 107),Z3553,(R (R Z6931 u16 16) u64 64)⟩,⟨(R u90 Z1442 90),(R u113 Z2518 113),Z3874,(R u90 Z1442 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u90 Z1453 90),(R u49 Z2528 49),Z3880⟩,⟨(R (R Z296 u72 72) u86 86),Z1886,(R u87 Z2823 87),(R (R Z5270 u32 32) u96 96)⟩,⟨Z612,Z2089,(R u45 (R u29 Z3121 29) 45),(R (R (R Z5783 u32 32) u56 56) u96 96)⟩,⟨(R Z1036 u88 88),(R u45 Z2301 45),Z3596,Z6965⟩⟩,⟨⟨(R u65 Z65 65),(R u87 Z1616 87),(R u113 Z2617 113),(R (R Z4475 u32 32) u96 96)⟩,⟨(R u24 (R u8 Z365 8) 24),Z1964,(R Z2891 u88 88),(R (R (R Z5353 u20 20) u32 32) u96 96)⟩,⟨(R u94 (R u78 Z700 78) 94),Z2204,Z3239,(R Z6108 u16 16)⟩,⟨(R u24 (R u22 Z1108 22) 24),(R u45 Z2332 45),Z3682,(R Z7175 u16 16)⟩⟩,⟨⟨Z141,Z1774,Z2671,(R (R Z4578 u32 32) u96 96)⟩,⟨(R u78 Z498 78),Z1994,(R u90 Z2992 90),(R (R (R Z5670 u32 32) u96 96) u126 126)⟩,⟨Z773,(R u107 Z2229 107),Z3318,(R Z6769 u16 16)⟩,⟨(R u90 Z1283 90),(R u109 (R u107 Z2420 107) 109),Z3758,(R (R Z7376 u16 16) u64 64)⟩⟩,⟨⟨Z218,(R u107 Z1828 107),(R u22 Z2754 22),(R Z4943 u20 20)⟩,⟨(R u107 Z547 107),(R u8 Z2053 8),Z3061,(R (R Z5767 u32 32) u96 96)⟩,⟨(R u90 Z923 90),(R u43 Z2249 43),Z3432,(R Z6873 u64 64)⟩,⟨Z1362,(R u49 Z2496 49),Z3848,Z7618⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u29 Z1477 29),(R u113 Z2551 113),Z3884⟩,⟨(R u8 Z309 8),Z1890,(R u87 Z2831 87),(R (R Z5274 u32 32) u96 96)⟩,⟨Z616,(R u45 (R u43 Z2103 43) 45),(R (R Z3153 u93 93) u126 126),(R (R Z5787 u32 32) u96 96)⟩,⟨(R Z1041 u88 88),(R u45 Z2310 45),Z3633,Z6995⟩⟩,⟨⟨(R u65 Z69 65),(R u49 (R u1 Z1688 1) 49),(R (R Z2650 u20 20) u56 56),(R (R Z4558 u32 32) u96 96)⟩,⟨(R u1 Z414 1),Z1968,Z2946,(R (R (R Z5377 u20 20) u32 32) u96 96)⟩,⟨(R u94 (R u78 Z711 78) 94),(R u43 Z2213 43),Z3261,Z6713⟩,⟨(R u87 Z1188 87),(R u109 Z2356 109),Z3707,(R Z7303 u16 16)⟩⟩,⟨⟨(R Z165 u20 20),Z1779,Z2675,(R (R (R Z4583 u32 32) u96 96) u126 126)⟩,⟨(R u90 (R u78 Z502 78) 90),Z2018,(R u43 Z3009 43),(R (R Z5755 u32 32) u96 96)⟩,⟨(R u78 Z804 78),(R u107 Z2234 107),Z3326,(R Z6777 u16 16)⟩,⟨(R u94 (R u90 Z1338 90) 94),(R Z2457 u16 16),Z3763,(R (R Z7394 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z227 65),Z1856,(R (R Z2784 u86 86) u126 126),(R (R Z5014 u32 32) u96 96)⟩,⟨(R u107 Z556 107),Z2060,(R Z3077 u64 64),(R (R Z5771 u32 32) u96 96)⟩,⟨(R Z960 u20 20),(R u107 Z2269 107),Z3460,Z6897⟩,⟨Z1409,(R u113 Z2509 113),Z3860,Z7799⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R u29 Z1489 29) u30 30),(R u113 Z2555 113),(R (R Z4084 u32 32) u96 96)⟩,⟨(R u87 Z345 87),(R u109 Z1918 109),Z2872,(R Z5283 u126 126)⟩,⟨(R u45 (R u29 Z637 29) 45),(R u109 (R u107 Z2141 107) 109),(R (R Z3182 u30 30) u64 64),(R Z5835 u126 126)⟩,⟨(R (R Z1093 u86 86) u93 93),(R u109 Z2316 109),Z3652,(R Z7026 u64 64)⟩⟩,⟨⟨(R u1 Z91 1),Z1731,Z2659,(R (R Z4566 u32 32) u96 96)⟩,⟨Z474,Z1982,Z2960,(R (R (R Z5381 u20 20) u32 32) u96 96)⟩,⟨(R u78 Z719 78),(R u43 Z2218 43),Z3296,Z6727⟩,⟨(R (R u87 Z1195 87) u88 88),(R u109 (R u78 Z2362 78) 109),Z3713,(R Z7325 u16 16)⟩⟩,⟨⟨Z181,Z1784,(R u113 Z2713 113),Z4648⟩,⟨Z512,Z2043,(R u107 Z3031 107),(R (R (R Z5759 u32 32) u96 96) u126 126)⟩,⟨(R (R Z828 u72 72) u96 96),(R u107 Z2241 107),Z3357,Z6812⟩,⟨(R u90 Z1343 90),Z2479,Z3773,(R Z7422 u64 64)⟩⟩,⟨⟨(R u65 Z239 65),Z1862,Z2804,(R (R Z5018 u32 32) u96 96)⟩,⟨Z568,Z2076,Z3099,(R (R (R Z5775 u32 32) u56 56) u96 96)⟩,⟨(R u87 Z980 87),(R u107 Z2273 107),Z3465,(R Z6919 u16 16)⟩,⟨Z1413,(R u113 Z2515 113),Z3866,Z1413⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u29 Z1585 29),(R u113 Z2603 113),Z4252⟩,⟨(R u24 (R u8 Z356 8) 24),(R u109 Z1931 109),Z2887,Z5300⟩,⟨(R u109 (R u78 Z653 78) 109),Z2177,(R Z3232 u64 64),(R Z5860 u126 126)⟩,⟨(R u22 Z1101 22),(R u109 Z2327 109),Z3672,(R Z7062 u16 16)⟩⟩,⟨⟨(R u65 Z117 65),Z1768,Z2665,(R (R Z4571 u32 32) u96 96)⟩,⟨(R u78 Z486 78),Z1990,(R u90 Z2976 90),(R (R Z5666 u32 32) u96 96)⟩,⟨(R Z748 u16 16),(R u43 Z2225 43),(R (R Z3313 u96 96) u126 126),Z6742⟩,⟨(R (R u87 Z1199 87) u88 88),(R u45 (R u43 Z2394 43) 45),Z3733,(R Z7349 u16 16)⟩⟩,⟨⟨(R Z189 u72 72),(R u107 Z1815 107),(R u113 Z2725 113),(R (R Z4927 u32 32) u96 96)⟩,⟨(R u43 Z530 43),Z2048,(R u107 Z3041 107),(R (R Z5763 u32 32) u96 96)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u43 Z2245 43),Z3413,Z6863⟩,⟨(R u94 (R u90 Z1350 90) 94),Z2483,Z3799,Z7484⟩⟩,⟨⟨(R u8 Z260 8),Z1876,Z2819,(R (R (R Z5198 u20 20) u32 32) u96 96)⟩,⟨(R Z587 u16 16),Z2081,Z3103,(R (R (R Z5779 u32 32) u56 56) u96 96)⟩,⟨Z1019,(R u107 Z2277 107),Z3575,Z6933⟩,⟨(R u90 Z1443 90),(R u113 Z2521 113),Z3875,(R u90 Z1443 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15952 ok15952)
